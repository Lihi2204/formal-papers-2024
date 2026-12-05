module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anne Bertrand Mathis, "Democratic
   sequences", arXiv:2401.03866, https://arxiv.org/abs/2401.03866. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2401_03866.Basic

import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Topology.Algebra.InfiniteSum.Group
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Topology.Order.Real

/-!
# Democratic Sequences: Convergence and Deterministic Construction

This module formalizes `Proposition 2`, `Proposition 3`, `Theorem 1`, and the deterministic
democratic sequence construction (for general countable alphabets and finite nonempty alphabets
`Fin p`) from Anne Bertrand Mathis, *"Democratic sequences"* (`arXiv:2401.03866`), in Lean with
standard axioms.

## Main declarations

- `prop2_exists_occurrence_gt`, `prop2_exists_occurrence`, `prop2_frequently_occurrence`:
  every letter of the alphabet appears after step `k`, at least once from step `1`, and infinitely
  often (`Proposition 2`).
- `prop3_le_liminf_empFreq`: every letter has lower asymptotic frequency at least its assigned
  weight (`Proposition 3`).
- `theorem1_tendsto_empFreq`, `theorem1_tendsto_empFreq_noJoker`, `theorem1_tendsto_deficit_zero`:
  convergence of empirical frequencies to the prescribed weights and vanishing of deficits
  (`Theorem 1`).
- `democraticStep`, `democraticSeq`, `democraticSeq_isStrictDemocraticRule`,
  `democraticSeq_tendsto`, `IsStrictDemocraticRule.eq_of_prefix_agree`: deterministic smallest-index
  choice rule, recursive sequence construction, uniqueness from a prefix, and convergence.
- `democraticFinSeq`, `isStrictDemocraticRule_democraticFinSeq`, `democraticFinSeq_tendsto`:
  finite-alphabet specialization on `Fin p` starting at `u 1 = a₀`.

## Source correspondence

- Deterministic construction method and Joker option: Section 1 (`main.tex` lines 60–85, 110–114).
- Theorem 1: Section 1 (`main.tex` lines 87–108).
- Proposition 2: Section 1 (`main.tex` lines 247–304).
- Proposition 3: Section 1 (`main.tex` lines 312–409).
- Finite-alphabet specialization: Section 2.1 (`main.tex` lines 476–480).

## Formalization Notes

- **Proposition 2 proof (`main.tex` lines 292–296)**: the balance identity equates the sum of
  excesses of `a_1, …, a_{i-1}` to the sum of their deficits plus those of `a_{i+1}, …`, omitting
  the deficit `D_M(a_i) = λ(a_i)` of `a_i` itself; here `prop2_exists_occurrence_gt` instead splits
  `tsum_deficit_sub_tsum_excess` over the finite set `{b | λ(a) / 2 ≤ λ(b)}` and its complement,
  handling both finite and infinite alphabets and arbitrary Joker prefixes uniformly.
- **Proposition 3 proof (`main.tex` lines 339–362, 394)**: line 340 writes
  `max_{a ∈ P} \underline{λ}(a)` where `λ(a) - \underline{λ}(a)` is intended (lines 341, 349);
  lines 354–360 apply Lemma 4 at step `N_i` rather than `N_i - 1` (`lemma4_pre_step`); line 355
  requires `λ(a_i) < b / 2`, which fails when `P = ∅` (`b = 0`); and line 394 writes
  `∑_{a ∈ R} λ(a) < 1`, which becomes `≤ 1` on a finite alphabet (`R = α`). Setting `b` over
  `{a ∉ R | c / 2 ≤ λ(a) - \underline{λ}(a)}` guarantees `0 < c / 2 ≤ b < c`, and the finite-
  alphabet case follows directly from Proposition 1 and `tsum_deficit_sub_tsum_excess`.
-/

@[expose] public section

namespace Papers.arxiv_2401_03866

open Filter Finset Function Topology

section Helpers

variable {α γ : Type*}

/-- A democratic rule starting at step `k` remains a democratic rule starting at any `k' ≥ k`. -/
theorem IsDemocraticRule.of_le {ι : α → γ} {w : α → ℝ} {u : ℕ → γ} {k k' : ℕ}
    (hd : IsDemocraticRule ι w u k) (hk : k ≤ k') :
    IsDemocraticRule ι w u k' :=
  ⟨hd.1.trans hk, fun M hM ↦ hd.2.1 M (hk.trans hM),
    fun M hM hlat ↦ hd.2.2 M (hk.trans hM) hlat⟩

private theorem jokerCount_le_of_democratic {ι : α → γ} {w : α → ℝ} {u : ℕ → γ} {k M : ℕ}
    (hd : IsDemocraticRule ι w u k) :
    jokerCount ι u M ≤ k := by
  classical
  rw [jokerCount_def]
  calc
    ((Finset.Icc 1 M).filter fun n ↦ u n ∉ Set.range ι).card
      ≤ (Finset.Icc 1 k).card := by
        refine Finset.card_le_card fun n hn ↦ ?_
        rw [Finset.mem_filter, Finset.mem_Icc] at hn
        rw [Finset.mem_Icc]
        refine ⟨hn.1.1, ?_⟩
        by_contra hlt
        have hk_le : k ≤ n - 1 := by omega
        have hmem : u ((n - 1) + 1) ∈ Set.range ι := hd.2.1 (n - 1) hk_le
        have heq : (n - 1) + 1 = n := by omega
        rw [heq] at hmem
        exact hn.2 hmem
    _ = k := by simp

private theorem empFreq_isBoundedUnder_le (u : ℕ → γ) (x : γ) :
    Filter.IsBoundedUnder (· ≤ ·) Filter.atTop (fun N ↦ empFreq u N x) :=
  Filter.isBoundedUnder_of ⟨1, fun N ↦ empFreq_le_one u N x⟩

private theorem empFreq_isBoundedUnder_ge (u : ℕ → γ) (x : γ) :
    Filter.IsBoundedUnder (· ≥ ·) Filter.atTop (fun N ↦ empFreq u N x) :=
  Filter.isBoundedUnder_of ⟨0, fun N ↦ empFreq_nonneg u N x⟩

private theorem empFreq_isCoboundedUnder_ge (u : ℕ → γ) (x : γ) :
    Filter.IsCoboundedUnder (· ≥ ·) Filter.atTop (fun N ↦ empFreq u N x) :=
  (empFreq_isBoundedUnder_le u x).isCoboundedUnder_ge

end Helpers

section Proposition2

variable {α γ : Type*}

/-- Every letter of the alphabet appears in `u` strictly after the prefix length `k`. -/
theorem prop2_exists_occurrence_gt {w : α → ℝ} (hw : IsWeightFamily w)
    {ι : α → γ} (hι : Injective ι) {u : ℕ → γ} {k : ℕ}
    (hd : IsDemocraticRule ι w u k) :
    ∀ a : α, ∃ n, k < n ∧ u n = ι a := by
  classical
  intro a
  by_contra hnone
  push Not at hnone
  have hocc_le : ∀ M, occCount u M (ι a) ≤ k := by
    intro M
    rw [occCount_eq_card_filter]
    calc
      ((Finset.Icc 1 M).filter fun n ↦ u n = ι a).card ≤ (Finset.Icc 1 k).card := by
        refine Finset.card_le_card fun n hn ↦ ?_
        rw [Finset.mem_filter, Finset.mem_Icc] at hn
        rw [Finset.mem_Icc]
        refine ⟨hn.1.1, ?_⟩
        by_contra hlt
        exact hnone n (Nat.lt_of_not_le hlt) hn.2
      _ = k := by simp
  have hwa_half : 0 < w a / 2 := half_pos (hw.pos a)
  obtain ⟨N₁, hN₁⟩ := exists_nat_gt ((k : ℝ) / (w a / 2))
  let M₁ : ℕ := max (max k 1) N₁
  have hkM₁ : k ≤ M₁ := le_trans (le_max_left _ _) (le_max_left _ _)
  have h1M₁ : 1 ≤ M₁ := le_trans (le_max_right _ _) (le_max_left _ _)
  have hdef_ge : ∀ M, M₁ ≤ M → w a / 2 ≤ deficit ι w u M a := by
    intro M hM
    have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le h1M₁ hM)
    have hN₁M : (N₁ : ℝ) ≤ (M : ℝ) := by exact_mod_cast (le_max_right _ _).trans hM
    have hk_div : (k : ℝ) / (M : ℝ) ≤ w a / 2 := by
      rw [div_le_iff₀ hMpos]
      have hklt : (k : ℝ) < (N₁ : ℝ) * (w a / 2) := (div_lt_iff₀ hwa_half).mp hN₁
      nlinarith [hwa_half]
    have hfreq_le : empFreq u M (ι a) ≤ w a / 2 := by
      rw [empFreq_def]
      calc
        (occCount u M (ι a) : ℝ) / (M : ℝ) ≤ (k : ℝ) / (M : ℝ) :=
          div_le_div_of_nonneg_right (by exact_mod_cast hocc_le M) hMpos.le
        _ ≤ w a / 2 := hk_div
    rw [deficit_def]
    exact le_trans (by linarith) (le_max_left _ _)
  let F : Finset α := (hw.finite_ge hwa_half).toFinset
  have hF_iff : ∀ b, b ∈ F ↔ w a / 2 ≤ w b := by
    intro b
    simp [F, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
  have hno_pass : ∀ M, M₁ ≤ M → ∀ b ∉ F, u (M + 1) ≠ ι b := by
    intro M hM b hbF
    have hwb : w b < w a / 2 := lt_of_not_ge (by simpa [hF_iff] using hbF)
    exact lemma3_no_pass_of_weight_lt hι hd (hkM₁.trans hM) (hdef_ge M hM) hwb (hw.nonneg b)
  have hocc_compl_le : ∀ M, M₁ ≤ M → ∀ b ∉ F, occCount u M (ι b) ≤ occCount u M₁ (ι b) := by
    intro M hM b hbF
    simp only [occCount_eq_card_filter]
    refine Finset.card_le_card fun n hn ↦ ?_
    rw [Finset.mem_filter, Finset.mem_Icc] at hn ⊢
    refine ⟨⟨hn.1.1, ?_⟩, hn.2⟩
    by_contra hlt
    have hm : M₁ ≤ n - 1 := by omega
    have heq : (n - 1) + 1 = n := by omega
    exact hno_pass (n - 1) hm b hbF (heq ▸ hn.2)
  have htsum_compl_le : ∀ M, M₁ ≤ M →
      ∑' b : {b // b ∉ F}, excess ι w u M b.1 ≤ (M₁ : ℝ) / (M : ℝ) := by
    intro M hM
    have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le h1M₁ hM)
    have hE := summable_excess hw hι u M
    have hO := (hasSum_occCount_of_inj hι u M₁).summable
    have hterm : ∀ b : {b // b ∉ F},
        excess ι w u M b.1 ≤ (occCount u M₁ (ι b.1) : ℝ) / (M : ℝ) := by
      intro b
      calc
        excess ι w u M b.1 ≤ empFreq u M (ι b.1) := excess_le_empFreq (hw.nonneg b.1)
        _ = (occCount u M (ι b.1) : ℝ) / (M : ℝ) := empFreq_def _ _ _
        _ ≤ (occCount u M₁ (ι b.1) : ℝ) / (M : ℝ) :=
          div_le_div_of_nonneg_right (by exact_mod_cast hocc_compl_le M hM b.1 b.2) hMpos.le
    have hle1 : ∑' b : {b // b ∉ F}, excess ι w u M b.1 ≤
        ∑' b : {b // b ∉ F}, (occCount u M₁ (ι b.1) : ℝ) / (M : ℝ) :=
      (hE.subtype _).tsum_le_tsum hterm ((hO.subtype _).div_const (M : ℝ))
    have hsplit := hO.sum_add_tsum_subtype_compl F
    have hsumF_nonneg : 0 ≤ ∑ b ∈ F, (occCount u M₁ (ι b) : ℝ) :=
      Finset.sum_nonneg fun b _ ↦ Nat.cast_nonneg _
    have htsum_O_le : ∑' b : {b // b ∉ F}, (occCount u M₁ (ι b.1) : ℝ) ≤ (M₁ : ℝ) := by
      have htsum_eq := (hasSum_occCount_of_inj hι u M₁).tsum_eq
      have hj0 : 0 ≤ (jokerCount ι u M₁ : ℝ) := Nat.cast_nonneg _
      linarith
    calc
      ∑' b : {b // b ∉ F}, excess ι w u M b.1
        ≤ ∑' b : {b // b ∉ F}, (occCount u M₁ (ι b.1) : ℝ) / (M : ℝ) := hle1
      _ = (∑' b : {b // b ∉ F}, (occCount u M₁ (ι b.1) : ℝ)) / (M : ℝ) := tsum_div_const
      _ ≤ (M₁ : ℝ) / (M : ℝ) := div_le_div_of_nonneg_right htsum_O_le hMpos.le
  have hbound : ∀ M, M₁ ≤ M →
      w a / 2 ≤ (∑ b ∈ F, excess ι w u M b) + ((M₁ : ℝ) + (k : ℝ)) / (M : ℝ) := by
    intro M hM
    have h1M : 1 ≤ M := h1M₁.trans hM
    have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr h1M
    have hD := summable_deficit hw ι u M
    have hE := summable_excess hw hι u M
    have hbal := tsum_deficit_sub_tsum_excess hw hι u h1M
    have hj_le : (jokerCount ι u M : ℝ) / (M : ℝ) ≤ (k : ℝ) / (M : ℝ) :=
      div_le_div_of_nonneg_right
        (by exact_mod_cast jokerCount_le_of_democratic hd) hMpos.le
    calc
      w a / 2 ≤ deficit ι w u M a := hdef_ge M hM
      _ ≤ ∑' b, deficit ι w u M b := hD.le_tsum a (fun b _ ↦ deficit_nonneg ι w u M b)
      _ = (∑' b, excess ι w u M b) + (jokerCount ι u M : ℝ) / (M : ℝ) := by linarith
      _ = (∑ b ∈ F, excess ι w u M b) + (∑' b : {b // b ∉ F}, excess ι w u M b.1) +
            (jokerCount ι u M : ℝ) / (M : ℝ) := by rw [hE.sum_add_tsum_subtype_compl F]
      _ ≤ (∑ b ∈ F, excess ι w u M b) + (M₁ : ℝ) / (M : ℝ) + (k : ℝ) / (M : ℝ) := by
        linarith [htsum_compl_le M hM]
      _ = (∑ b ∈ F, excess ι w u M b) + ((M₁ : ℝ) + (k : ℝ)) / (M : ℝ) := by ring
  have htendF : Tendsto (fun M ↦ ∑ b ∈ F, excess ι w u M b) atTop (𝓝 0) := by
    simpa only [Finset.sum_const_zero] using
      tendsto_finsetSum F fun b _ ↦ tendsto_excess_zero hw hι hd b
  have htendTail : Tendsto (fun M : ℕ ↦ ((M₁ : ℝ) + (k : ℝ)) / (M : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have htendRHS : Tendsto
      (fun M ↦ (∑ b ∈ F, excess ι w u M b) + ((M₁ : ℝ) + (k : ℝ)) / (M : ℝ)) atTop (𝓝 0) := by
    simpa only [add_zero] using htendF.add htendTail
  have hev : ∀ᶠ M in atTop,
      (∑ b ∈ F, excess ι w u M b) + ((M₁ : ℝ) + (k : ℝ)) / (M : ℝ) < w a / 2 :=
    htendRHS.eventually_lt_const hwa_half
  obtain ⟨M, hMlt, hMge⟩ := (hev.and (eventually_ge_atTop M₁)).exists
  exact absurd (hbound M hMge) (not_le_of_gt hMlt)

/-- Every letter of the alphabet appears at least once in `u` at some index `n ≥ 1`. -/
theorem prop2_exists_occurrence {w : α → ℝ} (hw : IsWeightFamily w)
    {ι : α → γ} (hι : Injective ι) {u : ℕ → γ} {k : ℕ}
    (hd : IsDemocraticRule ι w u k) :
    ∀ a : α, ∃ n, 1 ≤ n ∧ u n = ι a := by
  intro a
  obtain ⟨n, hkn, hun⟩ := prop2_exists_occurrence_gt hw hι hd a
  exact ⟨n, le_trans hd.1 hkn.le, hun⟩

/-- Every letter of the alphabet appears infinitely often in `u`. -/
theorem prop2_frequently_occurrence {w : α → ℝ} (hw : IsWeightFamily w)
    {ι : α → γ} (hι : Injective ι) {u : ℕ → γ} {k : ℕ}
    (hd : IsDemocraticRule ι w u k) :
    ∀ a : α, ∃ᶠ n in Filter.atTop, u n = ι a := by
  intro a
  rw [Filter.frequently_atTop]
  intro N
  obtain ⟨n, hn, hun⟩ := prop2_exists_occurrence_gt hw hι (hd.of_le (le_max_left k N)) a
  exact ⟨n, (le_max_right k N).trans hn.le, hun⟩

end Proposition2

section Proposition3

variable {α γ : Type*}

private theorem eventually_deficit_lt_of_max_gap_lt {ι : α → γ} {w : α → ℝ} {u : ℕ → γ}
    {a : α} {y : ℝ}
    (hy : max (w a - Filter.liminf (fun N ↦ empFreq u N (ι a)) Filter.atTop) 0 < y) :
    ∀ᶠ N in Filter.atTop, deficit ι w u N a < y := by
  rw [max_lt_iff] at hy
  have hlt : w a - y < Filter.liminf (fun N ↦ empFreq u N (ι a)) Filter.atTop := by linarith
  have hev := Filter.eventually_lt_of_lt_liminf hlt (empFreq_isBoundedUnder_ge u (ι a))
  refine hev.mono fun N hN ↦ ?_
  rw [deficit_def, max_lt_iff]
  exact ⟨by linarith, hy.2⟩

private theorem frequently_lt_deficit_of_lt_gap {ι : α → γ} {w : α → ℝ} {u : ℕ → γ}
    {a : α} {y : ℝ}
    (hy : y < w a - Filter.liminf (fun N ↦ empFreq u N (ι a)) Filter.atTop) :
    ∃ᶠ N in Filter.atTop, y < deficit ι w u N a := by
  have hlt : Filter.liminf (fun N ↦ empFreq u N (ι a)) Filter.atTop < w a - y := by linarith
  have hfreq := Filter.frequently_lt_of_liminf_lt (empFreq_isCoboundedUnder_ge u (ι a)) hlt
  refine hfreq.mono fun N hN ↦ ?_
  rw [deficit_def, lt_max_iff]
  exact Or.inl (by linarith)

private theorem deficit_le_of_forall_not_chosen {ι : α → γ} {w : α → ℝ} {u : ℕ → γ}
    {M N : ℕ} {a : α} (hMN : M ≤ N)
    (hno : ∀ t ∈ Finset.Ico M N, u (t + 1) ≠ ι a) :
    deficit ι w u M a ≤ deficit ι w u N a := by
  have haux : ∀ d, M + d ≤ N → deficit ι w u M a ≤ deficit ι w u (M + d) a := by
    intro d
    induction d with
    | zero =>
      intro _
      simp
    | succ d ih =>
      intro hd
      have hMd : M + d ≤ N := by omega
      have hnot : u (M + d + 1) ≠ ι a :=
        hno (M + d) (Finset.mem_Ico.mpr ⟨Nat.le_add_right M d, by omega⟩)
      exact (ih hMd).trans (deficit_le_of_not_chosen hnot)
  have heq : M + (N - M) = N := Nat.add_sub_cancel' hMN
  simpa only [heq] using haux (N - M) (by omega)

private theorem prop3_finite_case [Finite α] {w : α → ℝ} (hw : IsWeightFamily w)
    {ι : α → γ} (hι : Injective ι) {u : ℕ → γ} {k : ℕ}
    (hd : IsDemocraticRule ι w u k) (a : α) :
    w a ≤ Filter.liminf (fun N ↦ empFreq u N (ι a)) Filter.atTop := by
  let _ : Fintype α := Fintype.ofFinite α
  have htendE : Tendsto (fun M ↦ ∑' b, excess ι w u M b) atTop (𝓝 0) := by
    have hsum : Tendsto (fun M ↦ ∑ b : α, excess ι w u M b) atTop (𝓝 0) := by
      simpa only [Finset.sum_const_zero] using
        tendsto_finsetSum Finset.univ fun b _ ↦ tendsto_excess_zero hw hι hd b
    simpa only [tsum_fintype] using hsum
  have htendJ : Tendsto (fun M ↦ (jokerCount ι u M : ℝ) / (M : ℝ)) atTop (𝓝 0) := by
    have hle : ∀ᶠ M in atTop, (jokerCount ι u M : ℝ) / (M : ℝ) ≤ (k : ℝ) / (M : ℝ) := by
      refine (eventually_ge_atTop (max k 1)).mono fun M hM ↦ ?_
      have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le (le_max_right k 1) hM)
      exact div_le_div_of_nonneg_right
        (by exact_mod_cast jokerCount_le_of_democratic hd) hMpos.le
    have h0 : ∀ᶠ M in atTop, (0 : ℝ) ≤ (jokerCount ι u M : ℝ) / (M : ℝ) :=
      Eventually.of_forall fun M ↦ by positivity
    have htendK : Tendsto (fun M : ℕ ↦ (k : ℝ) / (M : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htendK h0 hle
  have htendSumD : Tendsto (fun M ↦ ∑' b, deficit ι w u M b) atTop (𝓝 0) := by
    have hev : ∀ᶠ M in atTop,
        ∑' b, deficit ι w u M b =
          (∑' b, excess ι w u M b) + (jokerCount ι u M : ℝ) / (M : ℝ) := by
      refine (eventually_ge_atTop 1).mono fun M hM ↦ ?_
      linarith [tsum_deficit_sub_tsum_excess hw hι u hM]
    have htendAdd : Tendsto
        (fun M ↦ (∑' b, excess ι w u M b) + (jokerCount ι u M : ℝ) / (M : ℝ)) atTop (𝓝 0) := by
      simpa only [add_zero] using htendE.add htendJ
    exact htendAdd.congr' (hev.mono fun _ h ↦ h.symm)
  have htendDa : Tendsto (fun M ↦ deficit ι w u M a) atTop (𝓝 0) := by
    have h0 : ∀ᶠ M in atTop, (0 : ℝ) ≤ deficit ι w u M a :=
      Eventually.of_forall fun M ↦ deficit_nonneg ι w u M a
    have hle : ∀ᶠ M in atTop, deficit ι w u M a ≤ ∑' b, deficit ι w u M b :=
      Eventually.of_forall fun M ↦
        (summable_deficit hw ι u M).le_tsum a (fun b _ ↦ deficit_nonneg ι w u M b)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htendSumD h0 hle
  by_contra hlt
  have hpos : 0 < w a - Filter.liminf (fun N ↦ empFreq u N (ι a)) Filter.atTop :=
    sub_pos.mpr (not_le.mp hlt)
  have hev := htendDa.eventually_lt_const (half_pos hpos)
  have hfreq := frequently_lt_deficit_of_lt_gap (half_lt_self hpos)
  obtain ⟨N, h1, h2⟩ := (hfreq.and_eventually hev).exists
  linarith

private theorem prop3_step_choice {ι : α → γ} {w : α → ℝ} {u : ℕ → γ} {k t : ℕ}
    {R : Finset α} {m : ℝ}
    (hd : IsDemocraticRule ι w u k) (hkt : k ≤ t) (hm : 0 < m)
    (hR : ∃ r ∈ R, m ≤ deficit ι w u t r)
    (hnotR : ∀ x ∉ R, deficit ι w u t x < m) :
    ∃ r ∈ R, u (t + 1) = ι r ∧ m ≤ deficit ι w u t r ∧
      ∀ x, deficit ι w u t x ≤ deficit ι w u t r := by
  obtain ⟨r₀, _, hr₀⟩ := hR
  have hpos : 0 < deficit ι w u t r₀ := hm.trans_le hr₀
  obtain ⟨r, hur, hmax⟩ := hd.2.2 t hkt ⟨r₀, hpos⟩
  have hmr : m ≤ deficit ι w u t r := hr₀.trans (hmax r₀)
  have hrR : r ∈ R := by
    by_contra hnr
    exact absurd (hnotR r hnr) (not_lt_of_ge hmr)
  exact ⟨r, hrR, hur, hmr, hmax⟩

private theorem prop3_step_sum_R_le {w : α → ℝ} (hw : IsWeightFamily w)
    {ι : α → γ} (hι : Injective ι) {u : ℕ → γ} {t : ℕ}
    {R : Finset α} {r : α} {m δ : ℝ}
    (ht1 : 1 ≤ t) (hδ_lt_m : δ < m)
    (hstep_inv : 1 / ((t + 1 : ℕ) : ℝ) ≤ δ)
    (hrR : r ∈ R) (hur : u (t + 1) = ι r) (hmr : m ≤ deficit ι w u t r) :
    ∑ x ∈ R, deficit ι w u (t + 1) x ≤ ∑ x ∈ R, deficit ι w u t x := by
  classical
  have hm_pos : 0 < m := by
    have : 0 ≤ deficit ι w u t r := deficit_nonneg ι w u t r
    have : 0 ≤ 1 / ((t + 1 : ℕ) : ℝ) := by positivity
    linarith
  have hex_le : ∀ x, excess ι w u (t + 1) x ≤ excess ι w u t x := by
    intro x
    by_cases hxr : x = r
    · subst hxr
      have hpos_def : 0 < deficit ι w u t x := hm_pos.trans_le hmr
      have hext0 : excess ι w u t x = 0 := excess_eq_zero_of_pos_deficit hpos_def
      have hdef_eq : w x - empFreq u t (ι x) = deficit ι w u t x := by
        rw [deficit_def]
        exact (max_eq_left (by
          by_contra hle
          rw [deficit_def, max_eq_right (le_of_not_ge hle)] at hpos_def
          exact lt_irrefl 0 hpos_def)).symm
      have habs := (abs_le.mp (abs_empFreq_succ_sub_le u ht1 (ι x))).2
      have hex1 : empFreq u (t + 1) (ι x) - w x < 0 := by linarith
      rw [hext0, excess_def, max_eq_right hex1.le]
    · have hne : u (t + 1) ≠ ι x := by
        rw [hur]
        exact fun h ↦ hxr (hι h).symm
      exact excess_antitone_of_not_chosen hne
  have hj_le : (jokerCount ι u (t + 1) : ℝ) / ((t + 1 : ℕ) : ℝ) ≤
      (jokerCount ι u t : ℝ) / (t : ℝ) := by
    rw [jokerCount_succ_of_mem ⟨r, hur.symm⟩]
    exact div_le_div_of_nonneg_left (Nat.cast_nonneg _)
      (Nat.cast_pos.mpr ht1) (by exact_mod_cast Nat.le_succ t)
  have htsum_D_le : ∑' x, deficit ι w u (t + 1) x ≤ ∑' x, deficit ι w u t x := by
    have hE1 := summable_excess hw hι u (t + 1)
    have hE0 := summable_excess hw hι u t
    have hbal1 := tsum_deficit_sub_tsum_excess hw hι u (Nat.le_succ_of_le ht1)
    have hbal0 := tsum_deficit_sub_tsum_excess hw hι u ht1
    have htsum_E : ∑' x, excess ι w u (t + 1) x ≤ ∑' x, excess ι w u t x :=
      hE1.tsum_le_tsum hex_le hE0
    linarith
  have hcompl_le : ∑' x : {x // x ∉ R}, deficit ι w u t x.1 ≤
      ∑' x : {x // x ∉ R}, deficit ι w u (t + 1) x.1 := by
    have hD0 := (summable_deficit hw ι u t).subtype (fun x ↦ x ∉ R)
    have hD1 := (summable_deficit hw ι u (t + 1)).subtype (fun x ↦ x ∉ R)
    refine hD0.tsum_le_tsum (fun x ↦ ?_) hD1
    have hne : u (t + 1) ≠ ι x.1 := by
      rw [hur]
      exact fun h ↦ x.2 (by rwa [← hι h])
    exact deficit_le_of_not_chosen hne
  have hsp0 := (summable_deficit hw ι u t).sum_add_tsum_subtype_compl R
  have hsp1 := (summable_deficit hw ι u (t + 1)).sum_add_tsum_subtype_compl R
  linarith

private theorem prop3_infinite_case [Infinite α] {w : α → ℝ} (hw : IsWeightFamily w)
    {ι : α → γ} (hι : Injective ι) {u : ℕ → γ} {k : ℕ}
    (hd : IsDemocraticRule ι w u k) :
    ∀ a : α, w a ≤ Filter.liminf (fun N ↦ empFreq u N (ι a)) Filter.atTop := by
  classical
  by_contra hnot
  push Not at hnot
  obtain ⟨a₀, ha₀⟩ := hnot
  let gap : α → ℝ := fun x ↦ w x - Filter.liminf (fun N ↦ empFreq u N (ι x)) Filter.atTop
  have hliminf_nonneg : ∀ x : α, 0 ≤ Filter.liminf (fun N ↦ empFreq u N (ι x)) Filter.atTop :=
    fun x ↦ Filter.le_liminf_of_le (empFreq_isCoboundedUnder_ge u (ι x))
      (Eventually.of_forall fun N ↦ empFreq_nonneg u N (ι x))
  have hgap_le_w : ∀ x : α, gap x ≤ w x := fun x ↦ sub_le_self _ (hliminf_nonneg x)
  set c₀ : ℝ := gap a₀
  have hc₀ : 0 < c₀ := sub_pos.mpr ha₀
  let F₀ : Finset α := (hw.finite_ge hc₀).toFinset.filter (fun x ↦ c₀ ≤ gap x)
  have ha₀F₀ : a₀ ∈ F₀ := by
    refine Finset.mem_filter.mpr ⟨?_, le_rfl⟩
    simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
    exact hgap_le_w a₀
  obtain ⟨ac₀, hac₀F₀, hmax_gap⟩ := Finset.exists_max_image F₀ gap ⟨a₀, ha₀F₀⟩
  set c : ℝ := gap ac₀
  have hc₀_le_c : c₀ ≤ c := hmax_gap a₀ ha₀F₀
  have hc : 0 < c := hc₀.trans_le hc₀_le_c
  have hgap_le_c : ∀ x : α, gap x ≤ c := by
    intro x
    by_cases hx : c₀ ≤ gap x
    · refine hmax_gap x (Finset.mem_filter.mpr ⟨?_, hx⟩)
      simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
      exact hx.trans (hgap_le_w x)
    · exact (le_of_not_ge hx).trans hc₀_le_c
  let R : Finset α := F₀.filter (fun x ↦ gap x = c)
  have hR_iff : ∀ x, x ∈ R ↔ gap x = c := by
    intro x
    constructor
    · intro hx
      exact (Finset.mem_filter.mp hx).2
    · intro hx
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨?_, ?_⟩, hx⟩
      · simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
        exact (hx ▸ hc₀_le_c).trans (hgap_le_w x)
      · exact hx ▸ hc₀_le_c
  have hac₀R : ac₀ ∈ R := (hR_iff ac₀).mpr rfl
  let P₀ : Finset α := (hw.finite_ge (half_pos hc)).toFinset.filter (fun x ↦ x ∉ R ∧ c / 2 ≤ gap x)
  have hb_ex : ∃ b : ℝ, c / 2 ≤ b ∧ b < c ∧ ∀ x ∉ R, gap x ≤ b := by
    by_cases hP₀ : P₀.Nonempty
    · obtain ⟨ab, habP₀, hmax_P₀⟩ := Finset.exists_max_image P₀ gap hP₀
      have hab' := Finset.mem_filter.mp habP₀
      have hne : gap ab ≠ c := fun h ↦ hab'.2.1 ((hR_iff ab).mpr h)
      refine ⟨gap ab, hab'.2.2, lt_of_le_of_ne (hgap_le_c ab) hne, fun x hxR ↦ ?_⟩
      by_cases hxc : c / 2 ≤ gap x
      · refine hmax_P₀ x (Finset.mem_filter.mpr ⟨?_, hxR, hxc⟩)
        simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
        exact hxc.trans (hgap_le_w x)
      · exact (le_of_not_ge hxc).trans hab'.2.2
    · rw [Finset.not_nonempty_iff_eq_empty] at hP₀
      refine ⟨c / 2, le_rfl, half_lt_self hc, fun x hxR ↦ ?_⟩
      by_contra hgt
      have hxc : c / 2 ≤ gap x := (lt_of_not_ge hgt).le
      have hxP₀ : x ∈ P₀ := by
        refine Finset.mem_filter.mpr ⟨?_, hxR, hxc⟩
        simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
        exact hxc.trans (hgap_le_w x)
      rw [hP₀] at hxP₀
      simp at hxP₀
  obtain ⟨b, hcb, hbc, hgap_notR⟩ := hb_ex
  set m : ℝ := (b + c) / 2
  have hm_pos : 0 < m := by dsimp only [m]; linarith
  have hbm : b < m := by dsimp only [m]; linarith
  have hmc : m < c := by dsimp only [m]; linarith
  have hcm_lt_m : c - m < m := by dsimp only [m]; linarith
  let Q : Finset α := (hw.finite_ge hm_pos).toFinset.filter (fun x ↦ x ∉ R)
  have hevQ : ∀ᶠ N in Filter.atTop, ∀ x ∈ Q, deficit ι w u N x < m := by
    rw [Filter.eventually_all_finset]
    intro x hxQ
    have hxR : x ∉ R := (Finset.mem_filter.mp hxQ).2
    have hmax_lt : max (gap x) 0 < m := max_lt ((hgap_notR x hxR).trans_lt hbm) hm_pos
    exact eventually_deficit_lt_of_max_gap_lt hmax_lt
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp ((eventually_ge_atTop (max k 1)).and hevQ)
  have hN₀_ge : max k 1 ≤ N₀ := (hN₀ N₀ le_rfl).1
  have hnotR_lt_m : ∀ N, N₀ ≤ N → ∀ x ∉ R, deficit ι w u N x < m := by
    intro N hN x hxR
    by_cases hwx : m ≤ w x
    · exact (hN₀ N hN).2 x (Finset.mem_filter.mpr
        ⟨by simp [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, hwx], hxR⟩)
    · exact (lemma2_deficit_le (hw.nonneg x)).trans_lt (not_le.mp hwx)
  set δ : ℝ := ((c - m) / 4) / (2 * (R.card : ℝ) + 3)
  have hRdenom_pos : 0 < 2 * (R.card : ℝ) + 3 := by positivity
  have hδ_pos : 0 < δ := by positivity
  have hδ_bound : (2 * (R.card : ℝ) + 3) * δ < (c - m) / 2 := by
    have heq : (2 * (R.card : ℝ) + 3) * δ = (c - m) / 4 := by
      dsimp only [δ]
      field_simp
    linarith
  have hδ_lt_m : δ < m := by
    have h3 : 3 * δ ≤ (2 * (R.card : ℝ) + 3) * δ := by
      have : 0 ≤ (R.card : ℝ) := Nat.cast_nonneg _
      nlinarith
    linarith
  obtain ⟨K₁, hK₁⟩ := exists_nat_one_div_lt hδ_pos
  let N₁ : ℕ := max N₀ K₁
  have hN₀N₁ : N₀ ≤ N₁ := le_max_left _ _
  have hstep_δ : ∀ t, N₁ ≤ t → 1 / ((t + 1 : ℕ) : ℝ) ≤ δ := by
    intro t ht
    have hK₁t : (K₁ : ℝ) + 1 ≤ ((t + 1 : ℕ) : ℝ) := by
      push_cast
      have hK₁_le : K₁ ≤ t := (le_max_right N₀ K₁).trans ht
      exact_mod_cast Nat.succ_le_succ hK₁_le
    have hdiv : 1 / ((t + 1 : ℕ) : ℝ) ≤ 1 / ((K₁ : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) hK₁t
    exact hdiv.trans hK₁.le
  let img : Finset γ := ((Finset.Icc 1 N₁).image u).filter fun y ↦ y ∈ Set.range ι
  let T : Finset α := img.preimage ι hι.injOn
  let avoid : Finset α := (hw.finite_ge hm_pos).toFinset ∪ T
  obtain ⟨ai, hai⟩ := Infinite.exists_notMem_finset avoid
  have hwai_lt_m : w ai < m := by
    have hai1 : ai ∉ (hw.finite_ge hm_pos).toFinset := fun h ↦ hai (Finset.mem_union_left _ h)
    simpa [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] using hai1
  have hai_not_init : ∀ n ∈ Finset.Icc 1 N₁, u n ≠ ι ai := by
    intro n hn heq
    apply hai (Finset.mem_union_right _ ?_)
    refine Finset.mem_preimage.mpr (Finset.mem_filter.mpr ⟨?_, ⟨ai, rfl⟩⟩)
    exact Finset.mem_image.mpr ⟨n, hn, heq⟩
  have hex_ai : ∃ n, 1 ≤ n ∧ u n = ι ai := prop2_exists_occurrence hw hι hd ai
  let Ni : ℕ := Nat.find hex_ai
  have hNi_spec : 1 ≤ Ni ∧ u Ni = ι ai := Nat.find_spec hex_ai
  have hNi_min : ∀ n, n < Ni → ¬ (1 ≤ n ∧ u n = ι ai) := fun n hn ↦ Nat.find_min hex_ai hn
  have hN₁_lt_Ni : N₁ < Ni := by
    by_contra hle
    have hNi_le : Ni ≤ N₁ := not_lt.mp hle
    exact hai_not_init Ni (Finset.mem_Icc.mpr ⟨hNi_spec.1, hNi_le⟩) hNi_spec.2
  let M₀ : ℕ := Ni - 1
  have hN₁_le_M₀ : N₁ ≤ M₀ := by omega
  have hM₀_ge_N₀ : N₀ ≤ M₀ := hN₀N₁.trans hN₁_le_M₀
  have hM₀_ge_k : k ≤ M₀ := le_trans ((le_max_left k 1).trans hN₀_ge) hM₀_ge_N₀
  have hM₀_ge_1 : 1 ≤ M₀ := le_trans ((le_max_right k 1).trans hN₀_ge) hM₀_ge_N₀
  have hfirst_ai : ∀ n ∈ Finset.Icc 1 M₀, u n ≠ ι ai := by
    intro n hn heq
    have hn_lt : n < Ni := by
      have hn_le : n ≤ Ni - 1 := (Finset.mem_Icc.mp hn).2
      omega
    exact hNi_min n hn_lt ⟨(Finset.mem_Icc.mp hn).1, heq⟩
  have hpre_M₀ : ∀ x, deficit ι w u M₀ x < m := by
    have hle := lemma4_pre_step hι hd (hw.pos ai) (by omega) hNi_spec.2 hfirst_ai
    intro x
    exact (hle x).trans_lt hwai_lt_m
  have hfreq_ac : ∃ᶠ M in Filter.atTop, c - δ < deficit ι w u M ac₀ :=
    frequently_lt_deficit_of_lt_gap (by rw [← (hR_iff ac₀).mp hac₀R]; linarith)
  obtain ⟨Mstar, hMstar_def, hMstar_gt⟩ :=
    (hfreq_ac.and_eventually (Filter.eventually_ge_atTop (M₀ + 1))).exists
  let good : Finset ℕ := (Finset.Icc M₀ Mstar).filter fun t ↦ ∀ r ∈ R, deficit ι w u t r < m
  have hM₀_good : M₀ ∈ good :=
    Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩, fun r _ ↦ hpre_M₀ r⟩
  let M₁ : ℕ := good.max' ⟨M₀, hM₀_good⟩
  have hM₁_mem : M₁ ∈ good := Finset.max'_mem good ⟨M₀, hM₀_good⟩
  have hM₀_le_M₁ : M₀ ≤ M₁ := (Finset.mem_Icc.mp (Finset.mem_filter.mp hM₁_mem).1).1
  have hM₁_le_Mstar : M₁ ≤ Mstar := (Finset.mem_Icc.mp (Finset.mem_filter.mp hM₁_mem).1).2
  have hM₁_lt_Mstar : M₁ < Mstar := by
    refine lt_of_le_of_ne hM₁_le_Mstar ?_
    intro hEq
    rw [hEq] at hM₁_mem
    have hlt_m := (Finset.mem_filter.mp hM₁_mem).2 ac₀ hac₀R
    have hδ_small : 2 * δ < c - m := by
      have : 2 * δ ≤ (2 * (R.card : ℝ) + 3) * δ := by
        have : 0 ≤ (R.card : ℝ) := Nat.cast_nonneg _
        nlinarith
      linarith
    linarith
  have hM₁_lt_m : ∀ r ∈ R, deficit ι w u M₁ r < m := (Finset.mem_filter.mp hM₁_mem).2
  have hge_m_after : ∀ t, M₁ < t → t ≤ Mstar → ∃ r ∈ R, m ≤ deficit ι w u t r := by
    intro t ht1 ht2
    by_contra hno
    push Not at hno
    have ht_good : t ∈ good :=
      Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hM₀_le_M₁.trans ht1.le, ht2⟩, hno⟩
    exact absurd (Finset.le_max' good t ht_good) (not_le_of_gt ht1)
  have hN₁_le_M₁ : N₁ ≤ M₁ := hN₁_le_M₀.trans hM₀_le_M₁
  have hk_le_M₁ : k ≤ M₁ := hM₀_ge_k.trans hM₀_le_M₁
  have h1_le_M₁ : 1 ≤ M₁ := hM₀_ge_1.trans hM₀_le_M₁
  have hstep_all : ∀ t ∈ Finset.Ico (M₁ + 1) Mstar,
      ∃ r ∈ R, u (t + 1) = ι r ∧ m ≤ deficit ι w u t r ∧
        (∀ x, deficit ι w u t x ≤ deficit ι w u t r) ∧
        ∑ x ∈ R, deficit ι w u (t + 1) x ≤ ∑ x ∈ R, deficit ι w u t x := by
    intro t ht
    rw [Finset.mem_Ico] at ht
    have hR_t := hge_m_after t (by omega) (by omega)
    have hnotR_t := hnotR_lt_m t (hM₀_ge_N₀.trans (hM₀_le_M₁.trans (by omega)))
    obtain ⟨r, hrR, hur, hmr, hmax⟩ :=
      prop3_step_choice hd (hk_le_M₁.trans (by omega)) hm_pos hR_t hnotR_t
    have hsum_le := prop3_step_sum_R_le hw hι (h1_le_M₁.trans (by omega)) hδ_lt_m
      (hstep_δ t (hN₁_le_M₁.trans (by omega))) hrR hur hmr
    exact ⟨r, hrR, hur, hmr, hmax, hsum_le⟩
  have hM₁_succ_lt : ∀ r ∈ R, deficit ι w u (M₁ + 1) r < m + δ := by
    intro r hrR
    have hstep := (abs_le.mp (lemma5_abs_deficit_succ_sub_le ι w u h1_le_M₁ r)).2
    have hinv := hstep_δ M₁ hN₁_le_M₁
    linarith [hM₁_lt_m r hrR]
  have hsum_R_Mstar_le : ∑ x ∈ R, deficit ι w u Mstar x ≤ ∑ x ∈ R, deficit ι w u (M₁ + 1) x := by
    have haux : ∀ d, M₁ + 1 + d ≤ Mstar →
        ∑ x ∈ R, deficit ι w u (M₁ + 1 + d) x ≤ ∑ x ∈ R, deficit ι w u (M₁ + 1) x := by
      intro d
      induction d with
      | zero =>
        intro _
        simp
      | succ d ih =>
        intro hd
        have hstep := hstep_all (M₁ + 1 + d) (Finset.mem_Ico.mpr ⟨Nat.le_add_right _ _, by omega⟩)
        rcases hstep with ⟨_, _, _, _, _, hle⟩
        exact hle.trans (ih (by omega))
    have heq : M₁ + 1 + (Mstar - (M₁ + 1)) = Mstar := Nat.add_sub_cancel' hM₁_lt_Mstar
    simpa only [heq] using haux (Mstar - (M₁ + 1)) (by omega)
  let S : Finset α := R.filter fun r ↦ ∃ t : ℕ, M₁ + 1 ≤ t ∧ t < Mstar ∧ u (t + 1) = ι r
  have hSR : S ⊆ R := Finset.filter_subset _ _
  have hR_sdiff_le : ∀ r ∈ R \ S, deficit ι w u (M₁ + 1) r ≤ deficit ι w u Mstar r := by
    intro r hr
    rw [Finset.mem_sdiff] at hr
    refine deficit_le_of_forall_not_chosen hM₁_lt_Mstar fun t ht heq ↦ ?_
    rw [Finset.mem_Ico] at ht
    exact hr.2 (Finset.mem_filter.mpr ⟨hr.1, ⟨t, ht.1, ht.2, heq⟩⟩)
  have hsum_S_le : ∑ r ∈ S, deficit ι w u Mstar r ≤ ∑ r ∈ S, deficit ι w u (M₁ + 1) r := by
    have hsplit1 := Finset.sum_sdiff hSR (f := fun r ↦ deficit ι w u Mstar r)
    have hsplit2 := Finset.sum_sdiff hSR (f := fun r ↦ deficit ι w u (M₁ + 1) r)
    have hsdiff_sum : ∑ r ∈ R \ S, deficit ι w u (M₁ + 1) r ≤
        ∑ r ∈ R \ S, deficit ι w u Mstar r :=
      Finset.sum_le_sum hR_sdiff_le
    linarith
  have hsum_S_upper : ∑ r ∈ S, deficit ι w u Mstar r ≤ (S.card : ℝ) * (m + δ) := by
    calc
      ∑ r ∈ S, deficit ι w u Mstar r ≤ ∑ r ∈ S, deficit ι w u (M₁ + 1) r := hsum_S_le
      _ ≤ ∑ _r ∈ S, (m + δ) := Finset.sum_le_sum fun r hr ↦ (hM₁_succ_lt r (hSR hr)).le
      _ = (S.card : ℝ) * (m + δ) := by rw [Finset.sum_const, nsmul_eq_mul]
  have hS_lower : ∀ r ∈ S, m - δ ≤ deficit ι w u Mstar r := by
    intro r hr
    have hr_ex : ∃ t : ℕ, M₁ + 1 ≤ t ∧ t < Mstar ∧ u (t + 1) = ι r :=
      (Finset.mem_filter.mp hr).2
    let hits : Finset ℕ := (Finset.Ico (M₁ + 1) Mstar).filter fun t ↦ u (t + 1) = ι r
    have hhits_ne : hits.Nonempty := by
      obtain ⟨t, ht1, ht2, hut⟩ := hr_ex
      exact ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨ht1, ht2⟩, hut⟩⟩
    let tr : ℕ := hits.max' hhits_ne
    have htr_mem : tr ∈ hits := Finset.max'_mem hits hhits_ne
    have htr_ico : tr ∈ Finset.Ico (M₁ + 1) Mstar := (Finset.mem_filter.mp htr_mem).1
    have hutr : u (tr + 1) = ι r := (Finset.mem_filter.mp htr_mem).2
    have htr_ge : M₁ + 1 ≤ tr := (Finset.mem_Ico.mp htr_ico).1
    have htr_lt : tr < Mstar := (Finset.mem_Ico.mp htr_ico).2
    obtain ⟨r', _, hur', hmr', _, _⟩ := hstep_all tr htr_ico
    have hr_eq : r' = r := hι (hur'.symm.trans hutr)
    subst hr_eq
    have htr1 : 1 ≤ tr := h1_le_M₁.trans (by omega)
    have hstep5 := (abs_le.mp (lemma5_abs_deficit_succ_sub_le ι w u htr1 r')).1
    have hinv := hstep_δ tr (hN₁_le_M₁.trans (by omega))
    have htail : deficit ι w u (tr + 1) r' ≤ deficit ι w u Mstar r' := by
      refine deficit_le_of_forall_not_chosen (by omega) fun s hs heq ↦ ?_
      rw [Finset.mem_Ico] at hs
      have hs_hits : s ∈ hits :=
        Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, hs.2⟩, heq⟩
      have hs_le : s ≤ tr := Finset.le_max' hits s hs_hits
      omega
    linarith
  have hS_pointwise : ∀ r₀ ∈ S, deficit ι w u Mstar r₀ ≤ m + (2 * (S.card : ℝ) - 1) * δ := by
    intro r₀ hr₀
    have hsplit : ∑ r ∈ S, deficit ι w u Mstar r =
        deficit ι w u Mstar r₀ + ∑ r ∈ S.erase r₀, deficit ι w u Mstar r :=
      (Finset.add_sum_erase S (fun r ↦ deficit ι w u Mstar r) hr₀).symm
    have herase_lower : ((S.card : ℝ) - 1) * (m - δ) ≤
        ∑ r ∈ S.erase r₀, deficit ι w u Mstar r := by
      have hcard : ((S.erase r₀).card : ℝ) = (S.card : ℝ) - 1 := by
        rw [Finset.card_erase_of_mem hr₀]
        have hpos : 1 ≤ S.card := Finset.card_pos.mpr ⟨r₀, hr₀⟩
        rw [Nat.cast_sub hpos, Nat.cast_one]
      calc
        ((S.card : ℝ) - 1) * (m - δ) = ∑ _r ∈ S.erase r₀, (m - δ) := by
          rw [Finset.sum_const, nsmul_eq_mul, hcard]
        _ ≤ ∑ r ∈ S.erase r₀, deficit ι w u Mstar r :=
          Finset.sum_le_sum fun r hr ↦ hS_lower r (Finset.erase_subset _ _ hr)
    linarith
  have hMstar_ac_le : deficit ι w u Mstar ac₀ ≤ m + (2 * (R.card : ℝ) + 1) * δ := by
    have hSR_card : (S.card : ℝ) ≤ (R.card : ℝ) := by exact_mod_cast Finset.card_le_card hSR
    by_cases hMstar_eq : Mstar = M₁ + 1
    · rw [hMstar_eq]
      have hlt := hM₁_succ_lt ac₀ hac₀R
      have hnonneg : 0 ≤ (R.card : ℝ) := Nat.cast_nonneg _
      nlinarith
    · have hM₁_succ_lt_Mstar : M₁ + 1 < Mstar := lt_of_le_of_ne hM₁_lt_Mstar (Ne.symm hMstar_eq)
      by_cases hacS : ac₀ ∈ S
      · have hle := hS_pointwise ac₀ hacS
        nlinarith
      · have hlast_ico : Mstar - 1 ∈ Finset.Ico (M₁ + 1) Mstar :=
          Finset.mem_Ico.mpr ⟨by omega, by omega⟩
        obtain ⟨r', hr'R, hur', _, hmax', _⟩ := hstep_all (Mstar - 1) hlast_ico
        have hr'S : r' ∈ S := Finset.mem_filter.mpr
          ⟨hr'R, ⟨Mstar - 1, (Finset.mem_Ico.mp hlast_ico).1,
            (Finset.mem_Ico.mp hlast_ico).2, hur'⟩⟩
        have hMstar_1_ge_1 : 1 ≤ Mstar - 1 := h1_le_M₁.trans (by omega)
        have hstep_ac := (abs_le.mp (lemma5_abs_deficit_succ_sub_le ι w u hMstar_1_ge_1 ac₀)).2
        have hstep_r' := (abs_le.mp (lemma5_abs_deficit_succ_sub_le ι w u hMstar_1_ge_1 r')).1
        have hinv := hstep_δ (Mstar - 1) (hN₁_le_M₁.trans (by omega))
        have heq_Mstar : (Mstar - 1) + 1 = Mstar := by omega
        rw [heq_Mstar] at hstep_ac hstep_r' hinv
        have hmax_ac : deficit ι w u (Mstar - 1) ac₀ ≤ deficit ι w u (Mstar - 1) r' := hmax' ac₀
        have hr'le := hS_pointwise r' hr'S
        nlinarith
  linarith

/-- Every letter's lower asymptotic frequency is at least its assigned weight. -/
theorem prop3_le_liminf_empFreq {w : α → ℝ} (hw : IsWeightFamily w)
    {ι : α → γ} (hι : Injective ι) {u : ℕ → γ} {k : ℕ}
    (hd : IsDemocraticRule ι w u k) :
    ∀ a : α, w a ≤ Filter.liminf (fun N ↦ empFreq u N (ι a)) Filter.atTop := by
  rcases finite_or_infinite α with hfin | hinf
  · have : Finite α := hfin
    exact prop3_finite_case hw hι hd
  · have : Infinite α := hinf
    exact prop3_infinite_case hw hι hd

end Proposition3

section Theorem1

variable {α γ : Type*}

/-- Every letter `a : α` appears in a democratic sequence with asymptotic frequency `w a`. -/
theorem theorem1_tendsto_empFreq {w : α → ℝ} (hw : IsWeightFamily w)
    {ι : α → γ} (hι : Injective ι) {u : ℕ → γ} {k : ℕ}
    (hd : IsDemocraticRule ι w u k) :
    ∀ a : α, Filter.Tendsto (fun N ↦ empFreq u N (ι a)) Filter.atTop (𝓝 (w a)) := by
  intro a
  exact tendsto_of_le_liminf_of_limsup_le
    (prop3_le_liminf_empFreq hw hι hd a)
    (prop1_limsup_empFreq_le hw hι hd a)
    (empFreq_isBoundedUnder_le u (ι a))
    (empFreq_isBoundedUnder_ge u (ι a))

/-- Joker-free specialization of frequency convergence (`γ = α`, `ι = id`). -/
theorem theorem1_tendsto_empFreq_noJoker {w : α → ℝ} (hw : IsWeightFamily w)
    {u : ℕ → α} {k : ℕ} (hd : IsDemocraticRule id w u k) :
    ∀ a : α, Filter.Tendsto (fun N ↦ empFreq u N a) Filter.atTop (𝓝 (w a)) :=
  theorem1_tendsto_empFreq hw injective_id hd

/-- Every letter's `M`-deficit tends to `0` along a democratic sequence. -/
theorem theorem1_tendsto_deficit_zero {w : α → ℝ} (hw : IsWeightFamily w)
    {ι : α → γ} (hι : Injective ι) {u : ℕ → γ} {k : ℕ}
    (hd : IsDemocraticRule ι w u k) :
    ∀ a : α, Filter.Tendsto (fun N ↦ deficit ι w u N a) Filter.atTop (𝓝 0) := by
  intro a
  have ht := ((tendsto_const_nhds (x := w a)).sub
    (theorem1_tendsto_empFreq hw hι hd a)).max (tendsto_const_nhds (x := (0 : ℝ)))
  simpa only [sub_self, max_self, deficit_def] using ht

end Theorem1

section Construction

variable {α γ : Type*}

/-- One deterministic democratic choice step from prefix `u : ℕ → γ` at stage `M`: if at least
one letter has strictly positive `M`-deficit, choose a letter maximizing `deficit ι w u M ·` with
minimum `idx`; otherwise choose `ι a₀`. -/
noncomputable def democraticStep (ι : α → γ) (w : α → ℝ) (hw : IsWeightFamily w)
    (idx : α → ℕ) (a₀ : α) (u : ℕ → γ) (M : ℕ) : γ := by
  classical
  exact if hlat : ∃ a, 0 < deficit ι w u M a then
    let a₁ := Classical.choose hlat
    let S : Finset α := (hw.finite_ge (Classical.choose_spec hlat)).toFinset
    have hSne : S.Nonempty := ⟨a₁, by
      simp only [S, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
      exact deficit_le_weight (hw.nonneg a₁)⟩
    let aMax := Classical.choose (Finset.exists_max_image S (fun a ↦ deficit ι w u M a) hSne)
    let Mset : Finset α := S.filter fun a ↦ deficit ι w u M a = deficit ι w u M aMax
    have hMne : Mset.Nonempty := ⟨aMax, Finset.mem_filter.mpr
      ⟨(Classical.choose_spec (Finset.exists_max_image S (fun a ↦ deficit ι w u M a) hSne)).1,
        rfl⟩⟩
    ι (Classical.choose (Finset.exists_min_image Mset idx hMne))
  else
    ι a₀

theorem democraticStep_def (ι : α → γ) (w : α → ℝ) (hw : IsWeightFamily w)
    (idx : α → ℕ) (a₀ : α) (u : ℕ → γ) (M : ℕ) :
    democraticStep ι w hw idx a₀ u M = by
      classical
      exact if hlat : ∃ a, 0 < deficit ι w u M a then
        let a₁ := Classical.choose hlat
        let S : Finset α := (hw.finite_ge (Classical.choose_spec hlat)).toFinset
        have hSne : S.Nonempty := ⟨a₁, by
          simp only [S, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
          exact deficit_le_weight (hw.nonneg a₁)⟩
        let aMax := Classical.choose (Finset.exists_max_image S (fun a ↦ deficit ι w u M a) hSne)
        let Mset : Finset α := S.filter fun a ↦ deficit ι w u M a = deficit ι w u M aMax
        have hMne : Mset.Nonempty := ⟨aMax, Finset.mem_filter.mpr
          ⟨(Classical.choose_spec
            (Finset.exists_max_image S (fun a ↦ deficit ι w u M a) hSne)).1, rfl⟩⟩
        ι (Classical.choose (Finset.exists_min_image Mset idx hMne))
      else
        ι a₀ :=
  rfl

theorem democraticStep_of_exists_pos {ι : α → γ} {w : α → ℝ} (hw : IsWeightFamily w)
    {idx : α → ℕ} {a₀ : α} {u : ℕ → γ} {M : ℕ}
    (hlat : ∃ a, 0 < deficit ι w u M a) :
    ∃ a, democraticStep ι w hw idx a₀ u M = ι a ∧
      (∀ b, deficit ι w u M b ≤ deficit ι w u M a) ∧
      (∀ b, deficit ι w u M b = deficit ι w u M a → idx a ≤ idx b) := by
  classical
  let a₁ := Classical.choose hlat
  have ha₁ : 0 < deficit ι w u M a₁ := Classical.choose_spec hlat
  let S : Finset α := (hw.finite_ge ha₁).toFinset
  have hS_iff : ∀ b, b ∈ S ↔ deficit ι w u M a₁ ≤ w b := by
    intro b
    simp [S, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
  have hSne : S.Nonempty := ⟨a₁, (hS_iff a₁).mpr (deficit_le_weight (hw.nonneg a₁))⟩
  let hmax := Finset.exists_max_image S (fun a ↦ deficit ι w u M a) hSne
  let aMax := Classical.choose hmax
  have haMax_spec : aMax ∈ S ∧ ∀ b ∈ S, deficit ι w u M b ≤ deficit ι w u M aMax :=
    Classical.choose_spec hmax
  let Mset : Finset α := S.filter fun a ↦ deficit ι w u M a = deficit ι w u M aMax
  have hMne : Mset.Nonempty := ⟨aMax, Finset.mem_filter.mpr ⟨haMax_spec.1, rfl⟩⟩
  let hmin := Finset.exists_min_image Mset idx hMne
  let a := Classical.choose hmin
  have ha_spec : a ∈ Mset ∧ ∀ b ∈ Mset, idx a ≤ idx b := Classical.choose_spec hmin
  have ha_def : deficit ι w u M a = deficit ι w u M aMax := (Finset.mem_filter.mp ha_spec.1).2
  have ha₁_le_aMax : deficit ι w u M a₁ ≤ deficit ι w u M aMax :=
    haMax_spec.2 a₁ ((hS_iff a₁).mpr (deficit_le_weight (hw.nonneg a₁)))
  refine ⟨a, ?_, ?_, ?_⟩
  · rw [democraticStep_def]
    split_ifs
    rfl
  · intro b
    rw [ha_def]
    by_cases hbS : b ∈ S
    · exact haMax_spec.2 b hbS
    · have hwb : w b < deficit ι w u M a₁ := lt_of_not_ge (by simpa [hS_iff] using hbS)
      exact ((deficit_le_weight (hw.nonneg b)).trans_lt hwb).le.trans ha₁_le_aMax
  · intro b hbd
    refine ha_spec.2 b (Finset.mem_filter.mpr ⟨(hS_iff b).mpr ?_, hbd.trans ha_def⟩)
    calc
      deficit ι w u M a₁ ≤ deficit ι w u M aMax := ha₁_le_aMax
      _ = deficit ι w u M a := ha_def.symm
      _ = deficit ι w u M b := hbd.symm
      _ ≤ w b := deficit_le_weight (hw.nonneg b)

theorem democraticStep_of_forall_zero {ι : α → γ} {w : α → ℝ} (hw : IsWeightFamily w)
    {idx : α → ℕ} {a₀ : α} {u : ℕ → γ} {M : ℕ}
    (hzero : ∀ a, deficit ι w u M a = 0) :
    democraticStep ι w hw idx a₀ u M = ι a₀ := by
  classical
  rw [democraticStep_def]
  have hnot : ¬ ∃ a, 0 < deficit ι w u M a := by
    rintro ⟨a, ha⟩
    linarith [hzero a]
  split_ifs
  rfl

theorem democraticStep_congr {ι : α → γ} {w : α → ℝ} (hw : IsWeightFamily w)
    {idx : α → ℕ} {a₀ : α} {u v : ℕ → γ} {M : ℕ}
    (hagree : ∀ n ∈ Finset.Icc 1 M, u n = v n) :
    democraticStep ι w hw idx a₀ u M = democraticStep ι w hw idx a₀ v M := by
  classical
  have hdef : deficit ι w u M = deficit ι w v M := by
    ext a
    have hocc : occCount u M (ι a) = occCount v M (ι a) := by
      simp only [occCount_eq_card_filter]
      congr 1
      exact Finset.filter_congr fun n hn ↦ by rw [hagree n hn]
    simp only [deficit_def, empFreq_def, hocc]
  rw [democraticStep_def, democraticStep_def]
  have hgen : ∀ (d₁ d₂ : α → ℝ) (hd₁ : ∀ a, d₁ a ≤ w a) (hd₂ : ∀ a, d₂ a ≤ w a), d₁ = d₂ →
      (if hlat : ∃ a, 0 < d₁ a then
        let a₁ := Classical.choose hlat
        let S : Finset α := (hw.finite_ge (Classical.choose_spec hlat)).toFinset
        have hSne : S.Nonempty := ⟨a₁, by
          simp only [S, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
          exact hd₁ a₁⟩
        let aMax := Classical.choose (Finset.exists_max_image S (fun a ↦ d₁ a) hSne)
        let Mset : Finset α := S.filter fun a ↦ d₁ a = d₁ aMax
        have hMne : Mset.Nonempty := ⟨aMax, Finset.mem_filter.mpr
          ⟨(Classical.choose_spec (Finset.exists_max_image S (fun a ↦ d₁ a) hSne)).1, rfl⟩⟩
        ι (Classical.choose (Finset.exists_min_image Mset idx hMne))
      else ι a₀) =
      (if hlat : ∃ a, 0 < d₂ a then
        let a₁ := Classical.choose hlat
        let S : Finset α := (hw.finite_ge (Classical.choose_spec hlat)).toFinset
        have hSne : S.Nonempty := ⟨a₁, by
          simp only [S, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
          exact hd₂ a₁⟩
        let aMax := Classical.choose (Finset.exists_max_image S (fun a ↦ d₂ a) hSne)
        let Mset : Finset α := S.filter fun a ↦ d₂ a = d₂ aMax
        have hMne : Mset.Nonempty := ⟨aMax, Finset.mem_filter.mpr
          ⟨(Classical.choose_spec (Finset.exists_max_image S (fun a ↦ d₂ a) hSne)).1, rfl⟩⟩
        ι (Classical.choose (Finset.exists_min_image Mset idx hMne))
      else ι a₀) := by
    rintro d _ hd₁ hd₂ rfl
    rfl
  exact hgen (deficit ι w u M) (deficit ι w v M)
    (fun a ↦ deficit_le_weight (hw.nonneg a)) (fun a ↦ deficit_le_weight (hw.nonneg a)) hdef

/-- Deterministic democratic sequence agreeing with prefix `p` on `n ≤ k` and following
`democraticStep` at every step `M + 1` with `k ≤ M`. -/
noncomputable def democraticSeq (ι : α → γ) (w : α → ℝ) (hw : IsWeightFamily w)
    (idx : α → ℕ) (a₀ : α) (k : ℕ) (p : ℕ → γ) : ℕ → γ
  | 0 => p 0
  | M + 1 =>
    if M < k then p (M + 1)
    else democraticStep ι w hw idx a₀
      (fun n ↦ if _ : n ≤ M then democraticSeq ι w hw idx a₀ k p n else p 0) M

@[simp]
theorem democraticSeq_zero (ι : α → γ) (w : α → ℝ) (hw : IsWeightFamily w)
    (idx : α → ℕ) (a₀ : α) (k : ℕ) (p : ℕ → γ) :
    democraticSeq ι w hw idx a₀ k p 0 = p 0 := by
  simp [democraticSeq]

theorem democraticSeq_of_le (ι : α → γ) (w : α → ℝ) (hw : IsWeightFamily w)
    (idx : α → ℕ) (a₀ : α) {k n : ℕ} (p : ℕ → γ) (hn : n ≤ k) :
    democraticSeq ι w hw idx a₀ k p n = p n := by
  cases n with
  | zero => exact democraticSeq_zero ι w hw idx a₀ k p
  | succ m =>
    rw [democraticSeq]
    split_ifs with hlt
    · rfl
    · exact absurd (Nat.lt_of_succ_le hn) hlt

theorem democraticSeq_succ_of_ge (ι : α → γ) (w : α → ℝ) (hw : IsWeightFamily w)
    (idx : α → ℕ) (a₀ : α) {k M : ℕ} (p : ℕ → γ) (hM : k ≤ M) :
    democraticSeq ι w hw idx a₀ k p (M + 1) =
      democraticStep ι w hw idx a₀ (democraticSeq ι w hw idx a₀ k p) M := by
  rw [democraticSeq]
  split_ifs with hlt
  · exact absurd hlt (not_lt_of_ge hM)
  · refine democraticStep_congr hw fun n hn ↦ ?_
    have hnM : n ≤ M := (Finset.mem_Icc.mp hn).2
    split_ifs
    rfl

/-- The recursively constructed `democraticSeq` satisfies `IsStrictDemocraticRule` whenever
`1 ≤ k` and `idx` is injective. -/
theorem democraticSeq_isStrictDemocraticRule {ι : α → γ} {w : α → ℝ} (hw : IsWeightFamily w)
    {idx : α → ℕ} (hidx : Injective idx) (a₀ : α) {k : ℕ} (hk : 1 ≤ k) (p : ℕ → γ) :
    IsStrictDemocraticRule ι w (democraticSeq ι w hw idx a₀ k p) k idx a₀ := by
  refine ⟨hk, hidx, ?_, ?_⟩
  · intro M hM hlat
    rw [democraticSeq_succ_of_ge ι w hw idx a₀ p hM]
    exact democraticStep_of_exists_pos hw hlat
  · intro M hM hzero
    rw [democraticSeq_succ_of_ge ι w hw idx a₀ p hM]
    exact democraticStep_of_forall_zero hw hzero

/-- Every letter's empirical frequency in `democraticSeq` converges to its prescribed weight. -/
theorem democraticSeq_tendsto {ι : α → γ} (hι : Injective ι) {w : α → ℝ} (hw : IsWeightFamily w)
    {idx : α → ℕ} (hidx : Injective idx) (a₀ : α) {k : ℕ} (hk : 1 ≤ k) (p : ℕ → γ) :
    ∀ a : α, Filter.Tendsto
      (fun N ↦ empFreq (democraticSeq ι w hw idx a₀ k p) N (ι a)) Filter.atTop (𝓝 (w a)) :=
  theorem1_tendsto_empFreq hw hι
    (democraticSeq_isStrictDemocraticRule hw hidx a₀ hk p).isDemocraticRule

/-- Two sequences satisfying the same `IsStrictDemocraticRule` and agreeing on `1, …, k` agree
at every index `n ≥ 1`. -/
theorem IsStrictDemocraticRule.eq_of_prefix_agree {ι : α → γ} {w : α → ℝ}
    {u v : ℕ → γ} {k : ℕ} {idx : α → ℕ} {a₀ : α}
    (hu : IsStrictDemocraticRule ι w u k idx a₀)
    (hv : IsStrictDemocraticRule ι w v k idx a₀)
    (hprefix : ∀ n ∈ Finset.Icc 1 k, u n = v n) :
    ∀ n, 1 ≤ n → u n = v n := by
  have hinterval : ∀ d, ∀ n ∈ Finset.Icc 1 (k + d), u n = v n := by
    intro d
    induction d with
    | zero =>
      simpa only [add_zero] using hprefix
    | succ d ih =>
      intro n hn
      rw [Finset.mem_Icc] at hn
      rcases eq_or_lt_of_le hn.2 with rfl | hlt
      · exact hu.next_eq_of_agree hv (Nat.le_add_right k d) ih
      · exact ih n (Finset.mem_Icc.mpr ⟨hn.1, Nat.lt_succ_iff.mp hlt⟩)
  intro n hn
  rcases le_or_gt n k with hnk | hkn
  · exact hprefix n (Finset.mem_Icc.mpr ⟨hn, hnk⟩)
  · exact hinterval (n - k) n (Finset.mem_Icc.mpr ⟨hn, by omega⟩)

/-- Any sequence obeying `IsStrictDemocraticRule` with prefix `p` on `1, …, k` agrees with
`democraticSeq` at every `n ≥ 1`. -/
theorem democraticSeq_unique {ι : α → γ} {w : α → ℝ} (hw : IsWeightFamily w)
    {idx : α → ℕ} (hidx : Injective idx) {a₀ : α} {k : ℕ} {p v : ℕ → γ}
    (hv : IsStrictDemocraticRule ι w v k idx a₀)
    (hprefix : ∀ n ∈ Finset.Icc 1 k, v n = p n) :
    ∀ n, 1 ≤ n → v n = democraticSeq ι w hw idx a₀ k p n := by
  have hseq := democraticSeq_isStrictDemocraticRule (ι := ι) hw hidx a₀ hv.1 p
  refine hv.eq_of_prefix_agree hseq fun n hn ↦ ?_
  rw [hprefix n hn, democraticSeq_of_le ι w hw idx a₀ p (Finset.mem_Icc.mp hn).2]

/-- Deterministic democratic sequence on a finite nonempty alphabet `Fin p`, starting at
`u 1 = a₀` with canonical tie-breaking index `Fin.val`. -/
noncomputable def democraticFinSeq {p : ℕ} (w : Fin p → ℝ) (hw : IsWeightFamily w)
    (a₀ : Fin p) : ℕ → Fin p :=
  democraticSeq id w hw Fin.val a₀ 1 (fun _ ↦ a₀)

theorem democraticFinSeq_def {p : ℕ} (w : Fin p → ℝ) (hw : IsWeightFamily w) (a₀ : Fin p) :
    democraticFinSeq w hw a₀ = democraticSeq id w hw Fin.val a₀ 1 (fun _ ↦ a₀) :=
  rfl

@[simp]
theorem democraticFinSeq_one {p : ℕ} (w : Fin p → ℝ) (hw : IsWeightFamily w) (a₀ : Fin p) :
    democraticFinSeq w hw a₀ 1 = a₀ :=
  democraticSeq_of_le id w hw Fin.val a₀ (fun _ ↦ a₀) le_rfl

/-- `democraticFinSeq` satisfies `IsStrictDemocraticRule` on `Fin p` from step `1` with tie-breaker
`Fin.val` and fallback `a₀`. -/
theorem isStrictDemocraticRule_democraticFinSeq {p : ℕ} (w : Fin p → ℝ)
    (hw : IsWeightFamily w) (a₀ : Fin p) :
    IsStrictDemocraticRule id w (democraticFinSeq w hw a₀) 1 Fin.val a₀ :=
  democraticSeq_isStrictDemocraticRule hw Fin.val_injective a₀ le_rfl (fun _ ↦ a₀)

/-- Every letter `a : Fin p` appears in `democraticFinSeq w hw a₀` with frequency `w a`. -/
theorem democraticFinSeq_tendsto {p : ℕ} (w : Fin p → ℝ) (hw : IsWeightFamily w)
    (a₀ : Fin p) :
    ∀ a : Fin p, Filter.Tendsto (fun N ↦ empFreq (democraticFinSeq w hw a₀) N a)
      Filter.atTop (𝓝 (w a)) :=
  democraticSeq_tendsto injective_id hw Fin.val_injective a₀ le_rfl (fun _ ↦ a₀)

end Construction

end Papers.arxiv_2401_03866
