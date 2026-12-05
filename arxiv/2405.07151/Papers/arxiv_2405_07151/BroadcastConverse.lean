module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sina Eghbal, Badri N. Vellambi, Lawrence
   Ong, Parastoo Sadeghi, "Group Complete-$\{s\}$ Pliable Index Coding", arXiv:2405.07151 (v1),
   https://arxiv.org/abs/2405.07151v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_07151.Achievability
public import Papers.arxiv_2405_07151.CriticalRegimes
public import Papers.arxiv_2405_07151.Defs
public import Papers.arxiv_2405_07151.GraphTools

/-!
# Broadcast-Code Converse and Joint Non-Vacuity for Group Complete-`{s}` PICOD

This module formalizes Theorem 5 (`thm:restrictedconverse`, `arXiv:2405.07151`
`main.tex`, lines 364--369 and 696--708) and joint non-vacuity checks across Theorems 1--5 over
`ZMod 2` under standard Lean axioms:

1. **Broadcast-code rate lower bound**: `broadcastedMessages` and the zero-error finite-field
   injectivity bound `card_sdiff_broadcastedMessages_le_rate`, showing that every broadcast code
   `C` satisfies `|(⋃ r', D r') \ M_r| ≤ C.rate` for every receiver `r`.
2. **Combinatorial group-count balancing**: `exists_balanced_groupCounts`, balancing any
   group-count vector `a : Fin m → ℕ` whose `(m - s)`-subset sums lie in `[t, R₀]` with
   `R₀ < f * (m - s)` into a vector `α : Fin m → ℕ` satisfying `∀ i, α i ≤ f` while preserving
   all `(m - s)`-subset bounds.
3. **Reduction to `f`-group `MAIS` bounds**: `exists_fGroup_decodingChoice_maisSize_le`,
   constructing a valid `f`-group decoding choice `D_f` with `maisSize D_f ≤ R₀`.
4. **Theorem 5** (`theorem5_restrictedConverse`): proves
   $R'(m,s,g,t) = \min\{s + t, f(m - s)\}$ for $(f - 1)(m - s) < t < f(m - s)$ ($1 \le f \le g$)
   from `theorem1_optimalBroadcastRate_le` and the `f`-group `MAIS` lower bounds in
   `CriticalRegimes`.
5. **Joint non-vacuity** (`main_regimes_nonvacuous`, `theorem5_nonvacuous_instances`): explicit
   jointly satisfiable regimes over `ZMod 2` instantiating Theorems 1--5 directly.

## Main declarations

- `Papers.arxiv_2405_07151.broadcastedMessages`,
  `Papers.arxiv_2405_07151.card_sdiff_broadcastedMessages_le_rate`
- `Papers.arxiv_2405_07151.exists_balanced_groupCounts`
- `Papers.arxiv_2405_07151.exists_fGroup_decodingChoice_maisSize_le`
- `Papers.arxiv_2405_07151.theorem5_restrictedConverse`
- `Papers.arxiv_2405_07151.main_regimes_nonvacuous`,
  `Papers.arxiv_2405_07151.theorem5_nonvacuous_instances`

## Source correspondence

- `main.tex` (`arXiv:2405.07151v1`), Section IV, Theorem 5
  (`\label{thm:restrictedconverse}`, lines 364--369) and Appendix (lines 696--708).
-/

public section

namespace Papers.arxiv_2405_07151

open Finset Function

/-! ### 1. Broadcast-code rate lower bound -/

/-- The set of all messages `j ∈ Fin (m * g)` conveyed to at least one receiver under `D`. -/
def broadcastedMessages {m s g : ℕ} (D : Receiver m s → Finset (Fin (m * g))) :
    Finset (Fin (m * g)) :=
  univ.biUnion D

/-- Definitional unfolding of `broadcastedMessages`. -/
theorem broadcastedMessages_def {m s g : ℕ} (D : Receiver m s → Finset (Fin (m * g))) :
    broadcastedMessages D = univ.biUnion D := by
  unfold broadcastedMessages; rfl

/-- Membership characterization of `broadcastedMessages`. -/
@[simp, grind =]
theorem mem_broadcastedMessages_iff {m s g : ℕ} {D : Receiver m s → Finset (Fin (m * g))}
    {j : Fin (m * g)} :
    j ∈ broadcastedMessages D ↔ ∃ r : Receiver m s, j ∈ D r := by
  rw [broadcastedMessages_def]
  simp

/-- Zero-error finite-field injectivity bound for broadcast pliable index codes: for every
receiver `r`, the messages conveyed globally outside `r`'s side information require at least
`|(⋃ r', D r') \ M_r| * C.blockLen ≤ C.codeLen` broadcast symbols. -/
theorem card_sdiff_broadcastedMessages_mul_le_codeLen {F : Type*} [Field F] [Finite F]
    {m s g : ℕ} {D : Receiver m s → Finset (Fin (m * g))}
    (C : PliableIndexCode F m s g D) (hB : C.IsBroadcastCode) (r : Receiver m s) :
    (broadcastedMessages D \ sideInfoMessages g r).card * C.blockLen ≤ C.codeLen := by
  classical
  have := Fintype.ofFinite F
  let K : Finset (Fin (m * g)) := broadcastedMessages D \ sideInfoMessages g r
  let embed : (K → Fin C.blockLen → F) → (Fin (m * g) → Fin C.blockLen → F) :=
    fun z u ↦ if hu : u ∈ K then z ⟨u, hu⟩ else 0
  have hinj : Injective (fun z : K → Fin C.blockLen → F ↦ C.encode (embed z)) := by
    intro z₁ z₂ henc
    ext j b
    have hjK : j.1 ∈ broadcastedMessages D ∧ j.1 ∉ sideInfoMessages g r := mem_sdiff.mp j.2
    obtain ⟨r', hjD⟩ := mem_broadcastedMessages_iff.mp hjK.1
    obtain ⟨dec, hdec⟩ := (PliableIndexCode.isBroadcastCode_def C ▸ hB) r' r j.1 hjD hjK.2
    have hside : (fun u : sideInfoMessages g r ↦ embed z₁ u.1) =
        (fun u : sideInfoMessages g r ↦ embed z₂ u.1) := by
      ext u b'
      have huK : u.1 ∉ K := fun hu ↦ (mem_sdiff.mp hu).2 u.2
      simp only [embed, huK, ↓reduceDIte]
    have henc' : C.encode (embed z₁) = C.encode (embed z₂) := henc
    have h1 := hdec (embed z₁)
    have h2 := hdec (embed z₂)
    have hdec_eq : embed z₁ j.1 = embed z₂ j.1 := by
      rw [← h1, ← h2, henc', hside]
    have h1j : embed z₁ j.1 = z₁ j := by simp only [embed, j.2, ↓reduceDIte]
    have h2j : embed z₂ j.1 = z₂ j := by simp only [embed, j.2, ↓reduceDIte]
    rw [← h1j, ← h2j]
    exact congrFun hdec_eq b
  have hcard_le := Fintype.card_le_of_injective _ hinj
  simp only [Fintype.card_fun, Fintype.card_coe, Fintype.card_fin, ← pow_mul] at hcard_le
  have hq : 1 < Fintype.card F := Fintype.one_lt_card
  have hmul : C.blockLen * K.card ≤ C.codeLen :=
    (Nat.pow_le_pow_iff_right hq).mp (by simpa [mul_comm] using hcard_le)
  simpa [K, mul_comm] using hmul

/-- Rate lower bound for broadcast pliable index codes: for every receiver `r`,
`|(⋃ r', D r') \ M_r| ≤ C.rate`. -/
theorem card_sdiff_broadcastedMessages_le_rate {F : Type*} [Field F] [Finite F]
    {m s g : ℕ} {D : Receiver m s → Finset (Fin (m * g))}
    (C : PliableIndexCode F m s g D) (hB : C.IsBroadcastCode) (r : Receiver m s) :
    ((broadcastedMessages D \ sideInfoMessages g r).card : ℝ) ≤ C.rate := by
  rw [PliableIndexCode.rate_def]
  have hLpos : (0 : ℝ) < (C.blockLen : ℝ) := Nat.cast_pos.mpr C.blockLen_pos
  rw [le_div_iff₀ hLpos]
  exact_mod_cast card_sdiff_broadcastedMessages_mul_le_codeLen C hB r

/-! ### 2. Combinatorial group-count balancing lemma -/

private theorem sum_balanceStep_bounds {m s t R₀ : ℕ} {a : Fin m → ℕ}
    (ha : ∀ U : Finset (Fin m), U.card = m - s → t ≤ ∑ i ∈ U, a i ∧ ∑ i ∈ U, a i ≤ R₀)
    {i_max i_min : Fin m} (hgap : a i_min + 2 ≤ a i_max) :
    let b : Fin m → ℕ := fun i ↦
      if i = i_max then a i - 1 else if i = i_min then a i + 1 else a i
    ∀ U : Finset (Fin m), U.card = m - s → t ≤ ∑ i ∈ U, b i ∧ ∑ i ∈ U, b i ≤ R₀ := by
  intro b U hU
  have hne : i_max ≠ i_min := fun heq ↦ by rw [heq] at hgap; omega
  by_cases hmax : i_max ∈ U <;> by_cases hmin : i_min ∈ U
  · have heq_sum : ∑ i ∈ U, b i = ∑ i ∈ U, a i := by
      have hmin_er : i_min ∈ U.erase i_max := mem_erase.mpr ⟨hne.symm, hmin⟩
      rw [← add_sum_erase U b hmax, ← add_sum_erase (U.erase i_max) b hmin_er]
      rw [← add_sum_erase U a hmax, ← add_sum_erase (U.erase i_max) a hmin_er]
      have hrest : ∑ i ∈ (U.erase i_max).erase i_min, b i =
          ∑ i ∈ (U.erase i_max).erase i_min, a i := by
        refine sum_congr rfl fun i hi ↦ ?_
        have hi1 : i ≠ i_min := (mem_erase.mp hi).1
        have hi2 : i ≠ i_max := (mem_erase.mp (mem_erase.mp hi).2).1
        simp [b, hi1, hi2]
      have hbmax : b i_max = a i_max - 1 := by simp [b]
      have hbmin : b i_min = a i_min + 1 := by simp [b, hne.symm]
      rw [hrest, hbmax, hbmin]
      omega
    rw [heq_sum]
    exact ha U hU
  · have hsum_b : ∑ i ∈ U, b i = (a i_max - 1) + ∑ i ∈ U.erase i_max, a i := by
      rw [← add_sum_erase U b hmax]
      have hbmax : b i_max = a i_max - 1 := by simp [b]
      have hrest : ∑ i ∈ U.erase i_max, b i = ∑ i ∈ U.erase i_max, a i := by
        refine sum_congr rfl fun i hi ↦ ?_
        have hi1 : i ≠ i_max := (mem_erase.mp hi).1
        have hi2 : i ≠ i_min := fun heq ↦ hmin (heq ▸ erase_subset _ _ hi)
        simp [b, hi1, hi2]
      rw [hbmax, hrest]
    have hsum_a : ∑ i ∈ U, a i = a i_max + ∑ i ∈ U.erase i_max, a i :=
      (add_sum_erase U a hmax).symm
    let U' : Finset (Fin m) := insert i_min (U.erase i_max)
    have hU'_card : U'.card = m - s := by
      have hnot : i_min ∉ U.erase i_max := fun h ↦ hmin (erase_subset _ _ h)
      rw [card_insert_of_notMem hnot, card_erase_of_mem hmax, hU]
      have hpos : 1 ≤ m - s := hU ▸ card_pos.mpr ⟨i_max, hmax⟩
      omega
    have hsum_U' : ∑ i ∈ U', a i = a i_min + ∑ i ∈ U.erase i_max, a i := by
      have hnot : i_min ∉ U.erase i_max := fun h ↦ hmin (erase_subset _ _ h)
      exact sum_insert hnot
    have h1 := (ha U' hU'_card).1
    have h2 := (ha U hU).2
    omega
  · have hsum_b : ∑ i ∈ U, b i = (a i_min + 1) + ∑ i ∈ U.erase i_min, a i := by
      rw [← add_sum_erase U b hmin]
      have hbmin : b i_min = a i_min + 1 := by simp [b, hne.symm]
      have hrest : ∑ i ∈ U.erase i_min, b i = ∑ i ∈ U.erase i_min, a i := by
        refine sum_congr rfl fun i hi ↦ ?_
        have hi1 : i ≠ i_min := (mem_erase.mp hi).1
        have hi2 : i ≠ i_max := fun heq ↦ hmax (heq ▸ erase_subset _ _ hi)
        simp [b, hi1, hi2]
      rw [hbmin, hrest]
    have hsum_a : ∑ i ∈ U, a i = a i_min + ∑ i ∈ U.erase i_min, a i :=
      (add_sum_erase U a hmin).symm
    let U' : Finset (Fin m) := insert i_max (U.erase i_min)
    have hU'_card : U'.card = m - s := by
      have hnot : i_max ∉ U.erase i_min := fun h ↦ hmax (erase_subset _ _ h)
      rw [card_insert_of_notMem hnot, card_erase_of_mem hmin, hU]
      have hpos : 1 ≤ m - s := hU ▸ card_pos.mpr ⟨i_min, hmin⟩
      omega
    have hsum_U' : ∑ i ∈ U', a i = a i_max + ∑ i ∈ U.erase i_min, a i := by
      have hnot : i_max ∉ U.erase i_min := fun h ↦ hmax (erase_subset _ _ h)
      exact sum_insert hnot
    have h1 := (ha U hU).1
    have h2 := (ha U' hU'_card).2
    omega
  · have heq_sum : ∑ i ∈ U, b i = ∑ i ∈ U, a i := by
      refine sum_congr rfl fun i hi ↦ ?_
      have hi1 : i ≠ i_max := fun heq ↦ hmax (heq ▸ hi)
      have hi2 : i ≠ i_min := fun heq ↦ hmin (heq ▸ hi)
      simp [b, hi1, hi2]
    rw [heq_sum]
    exact ha U hU

private theorem sum_sq_balanceStep_lt {m : ℕ} (a : Fin m → ℕ)
    {i_max i_min : Fin m} (hgap : a i_min + 2 ≤ a i_max) :
    let b : Fin m → ℕ := fun i ↦
      if i = i_max then a i - 1 else if i = i_min then a i + 1 else a i
    ∑ i : Fin m, b i ^ 2 < ∑ i : Fin m, a i ^ 2 := by
  intro b
  have hne : i_max ≠ i_min := fun heq ↦ by rw [heq] at hgap; omega
  have hmin_er : i_min ∈ (univ : Finset (Fin m)).erase i_max :=
    mem_erase.mpr ⟨hne.symm, mem_univ _⟩
  rw [← add_sum_erase (univ : Finset (Fin m)) (fun i ↦ b i ^ 2) (mem_univ i_max)]
  rw [← add_sum_erase ((univ : Finset (Fin m)).erase i_max) (fun i ↦ b i ^ 2) hmin_er]
  rw [← add_sum_erase (univ : Finset (Fin m)) (fun i ↦ a i ^ 2) (mem_univ i_max)]
  rw [← add_sum_erase ((univ : Finset (Fin m)).erase i_max) (fun i ↦ a i ^ 2) hmin_er]
  have hrest : ∑ i ∈ ((univ : Finset (Fin m)).erase i_max).erase i_min, b i ^ 2 =
      ∑ i ∈ ((univ : Finset (Fin m)).erase i_max).erase i_min, a i ^ 2 := by
    refine sum_congr rfl fun i hi ↦ ?_
    have hi1 : i ≠ i_min := (mem_erase.mp hi).1
    have hi2 : i ≠ i_max := (mem_erase.mp (mem_erase.mp hi).2).1
    simp [b, hi1, hi2]
  have hbmax : b i_max = a i_max - 1 := by simp [b]
  have hbmin : b i_min = a i_min + 1 := by simp [b, hne.symm]
  rw [hrest, hbmax, hbmin]
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hgap
  have hpair : (a i_max - 1) ^ 2 + (a i_min + 1) ^ 2 < a i_max ^ 2 + a i_min ^ 2 := by
    rw [hd, show a i_min + 2 + d - 1 = a i_min + 1 + d by omega]
    nlinarith
  omega

/-- Combinatorial balancing lemma (`main.tex`, proof of Theorem 5): given `a : Fin m → ℕ`
whose `(m - s)`-subset sums lie in `[t, R₀]` with `R₀ < f * (m - s)`, iterative unit
transfer from `a i_max` to `a i_min` yields `α : Fin m → ℕ` with `∀ i, α i ≤ f` and
the same `(m - s)`-subset sum bounds `[t, R₀]`. -/
theorem exists_balanced_groupCounts {m s t R₀ f : ℕ}
    (hR0 : R₀ < f * (m - s)) (a : Fin m → ℕ)
    (ha : ∀ U : Finset (Fin m), U.card = m - s → t ≤ ∑ i ∈ U, a i ∧ ∑ i ∈ U, a i ≤ R₀) :
    ∃ α : Fin m → ℕ, (∀ i : Fin m, α i ≤ f) ∧
      (∀ U : Finset (Fin m), U.card = m - s → t ≤ ∑ i ∈ U, α i ∧ ∑ i ∈ U, α i ≤ R₀) := by
  suffices hmain : ∀ E : ℕ, ∀ a' : Fin m → ℕ, (∑ i : Fin m, a' i ^ 2 = E) →
      (∀ U : Finset (Fin m), U.card = m - s → t ≤ ∑ i ∈ U, a' i ∧ ∑ i ∈ U, a' i ≤ R₀) →
      ∃ α : Fin m → ℕ, (∀ i : Fin m, α i ≤ f) ∧
        (∀ U : Finset (Fin m), U.card = m - s → t ≤ ∑ i ∈ U, α i ∧ ∑ i ∈ U, α i ≤ R₀) from
    hmain (∑ i : Fin m, a i ^ 2) a rfl ha
  intro E
  induction E using Nat.strong_induction_on with
  | ind E ih =>
    intro a' hE ha'_bnd
    by_cases himb : ∃ i_max i_min : Fin m, a' i_min + 2 ≤ a' i_max
    · obtain ⟨i_max, i_min, hgap⟩ := himb
      let b : Fin m → ℕ := fun i ↦
        if i = i_max then a' i - 1 else if i = i_min then a' i + 1 else a' i
      have hb_bnd := sum_balanceStep_bounds ha'_bnd hgap
      have hE_lt : ∑ i : Fin m, b i ^ 2 < E := hE ▸ sum_sq_balanceStep_lt a' hgap
      exact ih _ hE_lt b rfl hb_bnd
    · push Not at himb
      refine ⟨a', fun i ↦ ?_, ha'_bnd⟩
      by_contra hgt
      push Not at hgt
      have hge_f : ∀ j : Fin m, f ≤ a' j := fun j ↦ by
        have hlt := himb i j
        omega
      obtain ⟨U, _, hU_card⟩ :=
        exists_subset_card_eq (s := (univ : Finset (Fin m))) (n := m - s)
          (by rw [card_fin]; exact Nat.sub_le m s)
      have hsum_ge : f * (m - s) ≤ ∑ j ∈ U, a' j := by
        calc f * (m - s) = U.card * f := by rw [hU_card, mul_comm]
          _ = ∑ _j ∈ U, f := by rw [sum_const, smul_eq_mul]
          _ ≤ ∑ j ∈ U, a' j := sum_le_sum fun j _ ↦ hge_f j
      have hsum_le := (ha'_bnd U hU_card).2
      omega

/-! ### 3. Reduction to `f`-group `MAIS` bounds -/

private theorem card_filter_lt_self {f k : ℕ} (hk : k ≤ f) :
    (univ.filter fun u : Fin f ↦ u.1 < k).card = k := by
  have heq : univ.filter (fun u : Fin f ↦ u.1 < k) =
      (univ : Finset (Fin k)).map (Fin.castLEEmb hk) := by
    ext u
    simp only [mem_filter, mem_univ, true_and, mem_map, Fin.castLEEmb_apply]
    exact ⟨fun hu ↦ ⟨⟨u.1, hu⟩, rfl⟩, fun ⟨v, hv⟩ ↦ hv ▸ v.2⟩
  rw [heq, card_map, card_fin]

/-- Given `α : Fin m → ℕ` with `∀ i, α i ≤ f` and all `(m - s)`-subset sums in `[t, R₀]`,
restricting to `α i` messages in each `f`-group yields a decoding choice `D_f` over `f`-message
groups satisfying `IsDecodingChoice m s f t D_f` and `maisSize D_f ≤ R₀`. -/
theorem exists_fGroup_decodingChoice_maisSize_le {m s t R₀ f : ℕ}
    (α : Fin m → ℕ) (hα : ∀ i : Fin m, α i ≤ f)
    (hU : ∀ U : Finset (Fin m), U.card = m - s → t ≤ ∑ i ∈ U, α i ∧ ∑ i ∈ U, α i ≤ R₀) :
    ∃ D_f : Receiver m s → Finset (Fin (m * f)),
      IsDecodingChoice m s f t D_f ∧ maisSize D_f ≤ R₀ := by
  classical
  let grpSlice : Fin m → Finset (Fin (m * f)) := fun i ↦
    (univ.filter fun u : Fin f ↦ u.1 < α i).image (mkMsg i)
  let Sα : Finset (Fin (m * f)) := univ.biUnion grpSlice
  have hgrp_card : ∀ i : Fin m, (grpSlice i).card = α i := fun i ↦ by
    rw [card_image_of_injective _ fun u₁ u₂ h ↦ (mkMsg_inj.mp h).2,
      card_filter_lt_self (hα i)]
  have hgrp_disj : ∀ i₁ i₂ : Fin m, i₁ ≠ i₂ → Disjoint (grpSlice i₁) (grpSlice i₂) := by
    intro i₁ i₂ hne
    rw [disjoint_left]
    intro j h₁ h₂
    simp only [grpSlice, mem_image] at h₁ h₂
    rcases h₁ with ⟨u₁, _, rfl⟩
    rcases h₂ with ⟨u₂, _, heq⟩
    exact hne (mkMsg_inj.mp heq).1.symm
  have hsdiff_eq : ∀ r : Receiver m s,
      Sα \ sideInfoMessages f r = r.groupsᶜ.biUnion grpSlice := by
    intro r
    ext j
    simp only [Sα, grpSlice, mem_sdiff, mem_biUnion, mem_univ, true_and, mem_image,
      mem_filter, mem_sideInfoMessages_iff, mem_compl]
    constructor
    · rintro ⟨⟨i, u, hu, rfl⟩, hnot⟩
      rw [msgGroup_mkMsg] at hnot
      exact ⟨i, hnot, u, hu, rfl⟩
    · rintro ⟨i, hi, u, hu, rfl⟩
      rw [msgGroup_mkMsg]
      exact ⟨⟨i, u, hu, rfl⟩, hi⟩
  have hcard_bnd : ∀ r : Receiver m s,
      t ≤ (Sα \ sideInfoMessages f r).card ∧ (Sα \ sideInfoMessages f r).card ≤ R₀ := by
    intro r
    have hcard_eq : (Sα \ sideInfoMessages f r).card = ∑ i ∈ r.groupsᶜ, α i := by
      rw [hsdiff_eq r, card_biUnion (fun i₁ _ i₂ _ hne ↦ hgrp_disj i₁ i₂ hne)]
      exact sum_congr rfl fun i _ ↦ hgrp_card i
    have hcomp_card : r.groupsᶜ.card = m - s := by
      rw [Finset.card_compl, Fintype.card_fin, r.card_groups]
    rw [hcard_eq]
    exact hU r.groupsᶜ hcomp_card
  have hex : ∀ r : Receiver m s, ∃ Dr : Finset (Fin (m * f)),
      Dr ⊆ Sα \ sideInfoMessages f r ∧ Dr.card = t := fun r ↦
    exists_subset_card_eq (hcard_bnd r).1
  choose D_f hD_sub hD_card using hex
  have hD_f : IsDecodingChoice m s f t D_f := by
    rw [isDecodingChoice_iff]
    intro r
    exact ⟨disjoint_sdiff_self_left.mono_left (hD_sub r), hD_card r⟩
  refine ⟨D_f, hD_f, ?_⟩
  obtain ⟨G, hG⟩ := exists_isMAIS D_f
  obtain ⟨hG_dla, hG_card⟩ := isMAIS_iff.mp hG
  rw [← hG_card]
  by_cases hG_ne : G.Nonempty
  · have : Nonempty G := (Finset.coe_nonempty.mpr hG_ne).to_subtype
    obtain ⟨vsink, hvsink⟩ := (isDistinctLabelAcyclic_iff.mp hG_dla).1.exists_isSink
    have hdisj := disjoint_nodeMessages_sideInfoMessages_of_isSink hvsink
    have hsub_sdiff : nodeMessages G ⊆ Sα \ sideInfoMessages f vsink.1.rcvr := by
      intro j hj
      obtain ⟨v, _, rfl⟩ := mem_nodeMessages_iff.mp hj
      exact mem_sdiff.mpr ⟨sdiff_subset (hD_sub v.rcvr v.mem_choice),
        disjoint_left.mp hdisj hj⟩
    rw [← hG_dla.card_nodeMessages]
    exact (card_le_card hsub_sdiff).trans (hcard_bnd vsink.1.rcvr).2
  · rw [not_nonempty_iff_eq_empty.mp hG_ne, card_empty]
    exact Nat.zero_le R₀

/-! ### 4. Theorem 5 broadcast-code restricted converse -/

private theorem theorem5_restrictedConverse_of_mais (F : Type*) [Field F] [Finite F]
    {m s g t f : ℕ} (hf1 : 1 ≤ f) (hfg : f ≤ g)
    (ht_gt : (f - 1) * (m - s) < t) (ht_lt : t < f * (m - s))
    (hBelow : ∀ D' : Receiver m s → Finset (Fin (m * f)),
      IsDecodingChoice m s f t D' → s + t ≤ f * (m - s) → s + t ≤ maisSize D')
    (hAbove : ∀ D' : Receiver m s → Finset (Fin (m * f)),
      IsDecodingChoice m s f t D' → f * (m - s) < s + t → f * (m - s) ≤ maisSize D') :
    optimalBroadcastRate F m s g t =
      min ((s : ℝ) + t) ((f : ℝ) * ((m - s : ℕ) : ℝ)) := by
  have hfd_pos : 0 < f * (m - s) := Nat.zero_lt_of_lt ht_lt
  have hd_pos : 0 < m - s := Nat.pos_of_mul_pos_left hfd_pos
  have hsm : s ≤ m := by omega
  have ht : t ≤ g * (m - s) := ht_lt.le.trans (Nat.mul_le_mul_right (m - s) hfg)
  have hupper : optimalBroadcastRate F m s g t ≤
      min ((s : ℝ) + t) ((f : ℝ) * ((m - s : ℕ) : ℝ)) := by
    have hceil : ⌈(t : ℝ) / ((m - s : ℕ) : ℝ)⌉₊ = f := by
      rw [Nat.ceil_eq_iff (by omega : f ≠ 0)]
      have hR_pos : (0 : ℝ) < ((m - s : ℕ) : ℝ) := Nat.cast_pos.mpr hd_pos
      refine ⟨(lt_div_iff₀ hR_pos).mpr ?_, (div_le_iff₀ hR_pos).mpr ?_⟩
      · exact_mod_cast ht_gt
      · exact_mod_cast ht_lt.le
    have h1 := theorem1_optimalBroadcastRate_le F hsm ht
    rwa [← Nat.cast_sub hsm, hceil] at h1
  have hlower : min ((s : ℝ) + t) ((f : ℝ) * ((m - s : ℕ) : ℝ)) ≤
      optimalBroadcastRate F m s g t := by
    rw [le_optimalBroadcastRate_iff ht]
    intro D hD C hB
    by_contra hlt
    push Not at hlt
    let R₀ : ℕ := Nat.floor C.rate
    have hR0_le : (R₀ : ℝ) ≤ C.rate := Nat.floor_le C.rate_nonneg
    have hR0_lt_st : R₀ < s + t := by
      have h1 : (R₀ : ℝ) < ((s + t : ℕ) : ℝ) := by
        push_cast
        exact lt_of_le_of_lt hR0_le (lt_of_lt_of_le hlt (min_le_left _ _))
      exact Nat.cast_lt.mp h1
    have hR0_lt_fd : R₀ < f * (m - s) := by
      have h1 : (R₀ : ℝ) < ((f * (m - s) : ℕ) : ℝ) := by
        push_cast
        exact lt_of_le_of_lt hR0_le (lt_of_lt_of_le hlt (min_le_right _ _))
      exact Nat.cast_lt.mp h1
    let a : Fin m → ℕ := fun i ↦ (broadcastedMessages D ∩ groupMessages m g i).card
    have ha_bnd : ∀ U : Finset (Fin m), U.card = m - s →
        t ≤ ∑ i ∈ U, a i ∧ ∑ i ∈ U, a i ≤ R₀ := by
      intro U hU_card
      have hUc_card : Uᶜ.card = s := by
        rw [Finset.card_compl, Fintype.card_fin, hU_card]
        omega
      let r : Receiver m s := ⟨Uᶜ, hUc_card⟩
      have hsdiff_eq : broadcastedMessages D \ sideInfoMessages g r =
          U.biUnion fun i ↦ broadcastedMessages D ∩ groupMessages m g i := by
        ext j
        simp only [mem_sdiff, mem_sideInfoMessages_iff, r, mem_compl, not_not,
          mem_biUnion, mem_inter, mem_groupMessages_iff]
        exact ⟨fun ⟨hjD, hjU⟩ ↦ ⟨msgGroup j, hjU, hjD, rfl⟩,
          fun ⟨i, hiU, hjD, hij⟩ ↦ ⟨hjD, hij ▸ hiU⟩⟩
      have hdisj_grp : ∀ i₁ ∈ U, ∀ i₂ ∈ U, i₁ ≠ i₂ →
          Disjoint (broadcastedMessages D ∩ groupMessages m g i₁)
            (broadcastedMessages D ∩ groupMessages m g i₂) :=
        fun _ _ _ _ hne ↦ (disjoint_groupMessages hne).mono inter_subset_right inter_subset_right
      have hcard_sum : (broadcastedMessages D \ sideInfoMessages g r).card = ∑ i ∈ U, a i := by
        rw [hsdiff_eq, card_biUnion hdisj_grp]
      have hDr := isDecodingChoice_iff.mp hD r
      have hDr_sub : D r ⊆ broadcastedMessages D \ sideInfoMessages g r := fun j hj ↦
        mem_sdiff.mpr ⟨mem_broadcastedMessages_iff.mpr ⟨r, hj⟩,
          disjoint_left.mp hDr.1 hj⟩
      have hle_t : t ≤ ∑ i ∈ U, a i := by
        rw [← hDr.2, ← hcard_sum]
        exact card_le_card hDr_sub
      have hrate_bnd : ((∑ i ∈ U, a i : ℕ) : ℝ) ≤ C.rate := by
        rw [← hcard_sum]
        exact card_sdiff_broadcastedMessages_le_rate C hB r
      exact ⟨hle_t, Nat.le_floor hrate_bnd⟩
    obtain ⟨α, hα, hα_bnd⟩ := exists_balanced_groupCounts hR0_lt_fd a ha_bnd
    obtain ⟨D_f, hD_f, hmais⟩ := exists_fGroup_decodingChoice_maisSize_le α hα hα_bnd
    rcases le_or_gt (s + t) (f * (m - s)) with hle | hgt
    · have := hBelow D_f hD_f hle
      omega
    · have := hAbove D_f hD_f hgt
      omega
  exact le_antisymm hupper hlower

/-- **Theorem 5 (Broadcast-Code Restricted Converse)** (`\label{thm:restrictedconverse}`,
`main.tex`, lines 364--369 and Appendix lines 696--708): for any finite field `F`, any `1 ≤ f ≤ g`,
and `(f - 1) * (m - s) < t < f * (m - s)`, the optimal rate among broadcast pliable index codes
is `R'(m,s,g,t) = min {s + t, f(m - s)}`. -/
theorem theorem5_restrictedConverse (F : Type*) [Field F] [Finite F]
    {m s g t f : ℕ} (hf1 : 1 ≤ f) (hfg : f ≤ g)
    (ht_gt : (f - 1) * (m - s) < t) (ht_lt : t < f * (m - s)) :
    optimalBroadcastRate F m s g t =
      min ((s : ℝ) + t) ((f : ℝ) * ((m - s : ℕ) : ℝ)) := by
  have hd_pos : 0 < m - s := Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt ht_lt)
  have hsm : s ≤ m := by omega
  exact theorem5_restrictedConverse_of_mais F hf1 hfg ht_gt ht_lt
    (fun _ hD' hle ↦ le_maisSize_of_le_mul_sub hsm ht_gt hle hD')
    (fun _ hD' hgt ↦ le_maisSize_of_aboveLastCriticalPoint hsm ht_gt ht_lt.le hgt hD')

/-! ### 5. Joint non-vacuity checks across Theorems 1--5 -/

/-- Concrete instantiations of `theorem5_restrictedConverse` over `ZMod 2` in both the
`s + t ≤ f * (m - s)` branch `(3, 1, 2, 1, 1)` and the `f * (m - s) < s + t` branch
`(4, 2, 3, 1, 1)`. -/
theorem theorem5_nonvacuous_instances :
    optimalBroadcastRate (ZMod 2) 3 1 2 1 = 2 ∧
      optimalBroadcastRate (ZMod 2) 4 2 3 1 = 2 := by
  have h1 : optimalBroadcastRate (ZMod 2) 3 1 2 1 = 2 := by
    have h := theorem5_restrictedConverse (ZMod 2) (m := 3) (s := 1) (g := 2)
      (t := 1) (f := 1) (by decide) (by decide) (by decide) (by decide)
    norm_num at h
    exact h
  have h2 : optimalBroadcastRate (ZMod 2) 4 2 3 1 = 2 := by
    have h := theorem5_restrictedConverse (ZMod 2) (m := 4) (s := 2) (g := 3)
      (t := 1) (f := 1) (by decide) (by decide) (by decide) (by decide)
    norm_num at h
    exact h
  exact ⟨h1, h2⟩

/-- Joint non-vacuity checks over `ZMod 2` witnessing concrete parameter tuples and objects
(`Receiver`, `IsDecodingChoice`, `PliableIndexCode`, `IsBroadcastCode`, `optimalRate`, and
`optimalBroadcastRate`) that jointly satisfy all hypotheses and conclusions of Theorems 1--5. -/
theorem main_regimes_nonvacuous :
    (1 ≤ 3 ∧ 1 ∈ Icc 1 ((5 * 3 - 7) / 3) ∧ 1 < 5 ∧ 7 ≤ 3 * (5 - 1) ∧
      Nonempty (Receiver 5 1) ∧
      ∃ (D : Receiver 5 1 → Finset (Fin (5 * 3))) (_ : IsDecodingChoice 5 1 3 7 D)
        (C : PliableIndexCode (ZMod 2) 5 1 3 D),
        C.IsBroadcastCode ∧ C.rate = 8 ∧ optimalRate (ZMod 2) 5 1 3 7 ≤ 8) ∧
    (1 ≤ 2 ∧ 1 ∈ Icc 1 ((5 * 2 - 7) / 2) ∧ 1 ≤ 5 ∧ (2 - 1) * (5 - 1) < 7 ∧
      1 + 7 = 2 * (5 - 1) ∧ Nonempty (Receiver 5 1) ∧
      optimalRate (ZMod 2) 5 1 2 7 = 8) ∧
    (1 ≤ 2 ∧ 2 ∈ Icc 1 ((6 * 2 - 5) / 2) ∧ 2 ≤ 6 ∧ (2 - 1) * (6 - 2) < 5 ∧
      2 + 5 < 2 * (6 - 2) ∧ Nonempty (Receiver 6 2) ∧
      optimalRate (ZMod 2) 6 2 2 5 = 7) ∧
    (1 ≤ 2 ∧ 2 ∈ Icc 1 ((4 * 2 - 4) / 2) ∧ 2 < 4 ∧ 2 * (4 - 2) < 2 + 4 ∧
      (2 - 1) * (4 - 2) < 4 ∧ 4 ≤ 2 * (4 - 2) ∧ Nonempty (Receiver 4 2) ∧
      optimalRate (ZMod 2) 4 2 2 4 = 4) ∧
    (1 ≤ 2 ∧ 2 ≤ 3 ∧ 1 ∈ Icc 1 ((5 * 3 - 7) / 3) ∧
      (2 - 1) * (5 - 1) < 7 ∧ 7 < 2 * (5 - 1) ∧ 1 + 7 ≤ 2 * (5 - 1) ∧
      optimalBroadcastRate (ZMod 2) 5 1 3 7 = 8) ∧
    (1 ≤ 2 ∧ 2 ≤ 3 ∧ 2 ∈ Icc 1 ((6 * 3 - 5) / 3) ∧
      (2 - 1) * (6 - 2) < 5 ∧ 5 < 2 * (6 - 2) ∧ 2 + 5 < 2 * (6 - 2) ∧
      optimalBroadcastRate (ZMod 2) 6 2 3 5 = 7) ∧
    (1 ≤ 2 ∧ 2 ≤ 3 ∧ 2 ∈ Icc 1 ((4 * 3 - 3) / 3) ∧
      (2 - 1) * (4 - 2) < 3 ∧ 3 < 2 * (4 - 2) ∧ 2 * (4 - 2) < 2 + 3 ∧
      optimalBroadcastRate (ZMod 2) 4 2 3 3 = 4) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨by decide, by decide, by decide, by decide, receiver_nonempty (by decide), ?_⟩
    obtain ⟨D, hD, C, hB, hrate⟩ :=
      exists_achievable_broadcastCode (ZMod 2) (m := 5) (s := 1) (g := 3) (t := 7)
        (by decide) (by decide)
    have hceil : ⌈((7 : ℕ) : ℝ) / ((5 - 1 : ℕ) : ℝ)⌉₊ = 2 := by
      rw [Nat.ceil_eq_iff (by decide : 2 ≠ 0)]
      norm_num
    refine ⟨D, hD, C, hB, ?_, ?_⟩
    · rw [hrate, hceil]
      norm_num
    · have hopt := optimalRate_le_rate hD C
      rw [hrate, hceil] at hopt
      norm_num at hopt
      exact hopt
  · refine ⟨by decide, by decide, by decide, by decide, by decide,
      receiver_nonempty (by decide), ?_⟩
    have h := theorem2_lastCriticalPoint (ZMod 2) (m := 5) (s := 1) (g := 2) (t := 7)
      (by decide) (by decide) (by decide)
    norm_num at h
    exact h
  · refine ⟨by decide, by decide, by decide, by decide, by decide,
      receiver_nonempty (by decide), ?_⟩
    have h := theorem3_belowLastCriticalPoint (ZMod 2) (m := 6) (s := 2) (g := 2) (t := 5)
      (by decide) (by decide) (by decide)
    norm_num at h
    exact h
  · refine ⟨by decide, by decide, by decide, by decide, by decide, by decide,
      receiver_nonempty (by decide), ?_⟩
    have h := theorem4_aboveLastCriticalPoint (ZMod 2) (m := 4) (s := 2) (g := 2) (t := 4)
      (by decide) (by decide) (by decide) (by decide)
    norm_num at h
    exact h
  · refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, ?_⟩
    have h := theorem5_restrictedConverse (ZMod 2) (m := 5) (s := 1) (g := 3) (t := 7) (f := 2)
      (by decide) (by decide) (by decide) (by decide)
    norm_num at h
    exact h
  · refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, ?_⟩
    have h := theorem5_restrictedConverse (ZMod 2) (m := 6) (s := 2) (g := 3) (t := 5) (f := 2)
      (by decide) (by decide) (by decide) (by decide)
    norm_num at h
    exact h
  · refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, ?_⟩
    have h := theorem5_restrictedConverse (ZMod 2) (m := 4) (s := 2) (g := 3) (t := 3) (f := 2)
      (by decide) (by decide) (by decide) (by decide)
    norm_num at h
    exact h

end Papers.arxiv_2405_07151
