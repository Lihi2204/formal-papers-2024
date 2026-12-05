module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Junyao Pan, "A note on the Cuntz algebra
   automorphisms", arXiv:2412.20318v1, https://arxiv.org/abs/2412.20318v1, DOI:
   https://doi.org/10.1007/s11856-025-2851-x. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2412_20318.DoubleTranspositions
public import Mathlib.Order.Interval.Set.Basic

/-!
# Characterization of Rank-1 Stable Fibered Double Transpositions (`arXiv:2412.20318v1`)

This module completes the proof of Conjecture 1.1 (`\label{pan1-1}`, Brenti–Conti Conjecture 12.2)
and Theorem 1.2 of Junyao Pan, *"A note on the Cuntz algebra automorphisms"*
(`arXiv:2412.20318v1`).

Combining the sufficiency proof (for `(i)` `Disjoint {a₁, a₂} {b₁, b₂, b₃, b₄}` and `(ii)`
`{a₁, a₂} = {b₁, b₂, b₃, b₄}`) with the set-theoretic dichotomy on `{a₁, a₂} ∩ {b₁, b₂, b₃, b₄}`
and the contradiction obstructions from Lemma 2.2 (`not_isStableOfRank_one_of_card_inter_eq_one`)
and Lemma 2.3 (`not_isStableOfRank_one_of_ssubset`), we prove:

* **Theorem 1.2 / Conjecture 1.1**:
  For four distinct elements `(a₁, b₁), (a₁, b₂), (a₂, b₃), (a₂, b₄)` in `α²` with `a₁ ≠ a₂`,
  the involution `u := ((a₁, b₁), (a₁, b₂)) ((a₂, b₃), (a₂, b₄))` is stable of rank `1` if and
  only if either `(i)` `{a₁, a₂} ∩ {b₁, b₂, b₃, b₄} = ∅` (equivalently `Disjoint`) or
  `(ii)` `{a₁, a₂} = {b₁, b₂, b₃, b₄}`.

We provide:
1. The general alphabet formulation over any `[DecidableEq α]` (both with `a₁ ≠ a₂, b₁ ≠ b₂,
   b₃ ≠ b₄` and with the literal 4-element `List.Nodup` hypothesis, as well as the literal
   `({a₁, a₂} ∩ {b₁, b₂, b₃, b₄} = ∅) ∨ ({a₁, a₂} = {b₁, b₂, b₃, b₄})` conclusion).
2. Direct `[n]` specializations for both `Fin n` (`2 ≤ n`) and `Set.Icc 1 n` (`[n] = {1, …, n}`
   as defined on line 157 of `arXiv:2412.20318v1`).
3. Concrete intended-domain non-vacuity and sharpness witnesses on `Fin 2`, `Fin 3`, and `Fin 6`
   instantiating branch `(i)` (with $6$ distinct parameters $a_1, a_2, b_1, b_2, b_3, b_4$ on
   `Fin 6`, realizing the "$6$ degrees of freedom" family noted in the abstract and line 185),
   branch `(ii)` on `Fin 2`, and both failure branches (Lemmas 2.2 and 2.3), together with
   parametric `[n] = Set.Icc 1 n` witnesses for all `n ≥ 6` and `n ≥ 2`.

## Main declarations

* `Papers.arxiv_2412_20318.isStableOfRank_one_of_disjoint`: sufficiency of condition `(i)`.
* `Papers.arxiv_2412_20318.isStableOfRank_one_of_eq`: sufficiency of condition `(ii)`.
* `Papers.arxiv_2412_20318.pair_finset_dichotomy`: four-branch set-theoretic dichotomy on
  `{a₁, a₂}` and `B`.
* `Papers.arxiv_2412_20318.isStableOfRank_one_panInvolution_iff`: Theorem 1.2
  / resolving Conjecture 1.1 in `Disjoint ∨ =` form.
* `Papers.arxiv_2412_20318.isStableOfRank_one_panInvolution_iff_nodup`: literal `List.Nodup` +
  `∩ = ∅ ∨ =` statement of Conjecture 1.1 and Theorem 1.2.
* `Papers.arxiv_2412_20318.isStableOfRank_one_panInvolution_fin_iff`,
  `Papers.arxiv_2412_20318.isStableOfRank_one_panInvolution_icc_iff`,
  `Papers.arxiv_2412_20318.isStableOfRank_one_panProdInvolution_fin_iff`,
  `Papers.arxiv_2412_20318.isStableOfRank_one_panProdInvolution_icc_iff`,
  `Papers.arxiv_2412_20318.two_le_of_ne_fin`,
  `Papers.arxiv_2412_20318.two_le_of_ne_icc`: `[n]` specializations on `Fin n` and
  `Set.Icc 1 n` (`2 ≤ n`).
* `Papers.arxiv_2412_20318.sixParameterWitness_fin_six`,
  `Papers.arxiv_2412_20318.equalSetWitness_fin_two`,
  `Papers.arxiv_2412_20318.sixParameterFamily_icc`,
  `Papers.arxiv_2412_20318.exists_sixParameterWitness_icc`,
  `Papers.arxiv_2412_20318.exists_equalSetWitness_icc`: concrete and parametric non-vacuity
  witnesses for branches `(i)` (6 distinct parameters) and `(ii)`.

## Source correspondence

* Conjecture 1.1 (`\label{pan1-1}`, lines 177–183): `isStableOfRank_one_panInvolution_iff_nodup`.
* Theorem 1.2 (`\label{pan1-2}`, lines 187–191) & main proof (lines 205, 257):
  `isStableOfRank_one_panInvolution_iff`, `isStableOfRank_one_panInvolution_iff_nodup`,
  `isStableOfRank_one_panInvolution_fin_iff`, `isStableOfRank_one_panInvolution_icc_iff`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2412_20318

open Finset

section Sufficiency

variable {α : Type*} [DecidableEq α]

/-- **Sufficiency of Condition `(i)`**:
If `{a₁, a₂}` and `{b₁, b₂, b₃, b₄}` are disjoint and `a₁ ≠ a₂`, then
`panInvolution a₁ b₁ b₂ a₂ b₃ b₄` is stable of rank `1`. -/
theorem isStableOfRank_one_of_disjoint {a₁ b₁ b₂ a₂ b₃ b₄ : α}
    (ha : a₁ ≠ a₂)
    (hdisj : Disjoint ({a₁, a₂} : Finset α) {b₁, b₂, b₃, b₄}) :
    (panInvolution a₁ b₁ b₂ a₂ b₃ b₄).IsStableOfRank 1 := by
  rw [isStableOfRank_one_panInvolution_iff_fiber ha]
  intro x y
  have not_a_of_b : ∀ z ∈ ({b₁, b₂, b₃, b₄} : Finset α), z ≠ a₁ ∧ z ≠ a₂ := by
    intro z hz
    refine ⟨fun h1 ↦ ?_, fun h2 ↦ ?_⟩
    · exact Finset.disjoint_left.mp hdisj (by simp [h1]) hz
    · exact Finset.disjoint_left.mp hdisj (by simp [h2]) hz
  by_cases hx1 : x = a₁
  · subst hx1
    rw [panFiberMap_first]
    by_cases hy1 : y = b₁
    · subst hy1
      rcases not_a_of_b y (by simp) with ⟨hy_a1, hy_a2⟩
      rcases not_a_of_b b₂ (by simp) with ⟨hb2_a1, hb2_a2⟩
      rw [Equiv.swap_apply_left, panFiberMap_other hb2_a1 hb2_a2, panFiberMap_other hy_a1 hy_a2]
    · by_cases hy2 : y = b₂
      · subst hy2
        rcases not_a_of_b b₁ (by simp) with ⟨hb1_a1, hb1_a2⟩
        rcases not_a_of_b y (by simp) with ⟨hy_a1, hy_a2⟩
        rw [Equiv.swap_apply_right, panFiberMap_other hb1_a1 hb1_a2, panFiberMap_other hy_a1 hy_a2]
      · rw [Equiv.swap_apply_of_ne_of_ne hy1 hy2]
  · by_cases hx2 : x = a₂
    · subst hx2
      rw [panFiberMap_second ha]
      by_cases hy3 : y = b₃
      · subst hy3
        rcases not_a_of_b y (by simp) with ⟨hy_a1, hy_a2⟩
        rcases not_a_of_b b₄ (by simp) with ⟨hb4_a1, hb4_a2⟩
        rw [Equiv.swap_apply_left, panFiberMap_other hb4_a1 hb4_a2, panFiberMap_other hy_a1 hy_a2]
      · by_cases hy4 : y = b₄
        · subst hy4
          rcases not_a_of_b b₃ (by simp) with ⟨hb3_a1, hb3_a2⟩
          rcases not_a_of_b y (by simp) with ⟨hy_a1, hy_a2⟩
          rw [Equiv.swap_apply_right, panFiberMap_other hb3_a1 hb3_a2,
            panFiberMap_other hy_a1 hy_a2]
        · rw [Equiv.swap_apply_of_ne_of_ne hy3 hy4]
    · rw [panFiberMap_other hx1 hx2, Equiv.Perm.one_apply]

/-- **Sufficiency of Condition `(ii)`**:
If `a₁ ≠ a₂`, `b₁ ≠ b₂`, `b₃ ≠ b₄`, and `{a₁, a₂} = {b₁, b₂, b₃, b₄}`, then
`panInvolution a₁ b₁ b₂ a₂ b₃ b₄` is stable of rank `1`. -/
theorem isStableOfRank_one_of_eq {a₁ b₁ b₂ a₂ b₃ b₄ : α}
    (ha : a₁ ≠ a₂) (hb₁₂ : b₁ ≠ b₂) (hb₃₄ : b₃ ≠ b₄)
    (heq : ({a₁, a₂} : Finset α) = {b₁, b₂, b₃, b₄}) :
    (panInvolution a₁ b₁ b₂ a₂ b₃ b₄).IsStableOfRank 1 := by
  have hsub12 : ({b₁, b₂} : Finset α) ⊆ {a₁, a₂} := by
    rw [heq]; intro z hz; simp only [mem_insert, mem_singleton] at hz ⊢; tauto
  have hsub34 : ({b₃, b₄} : Finset α) ⊆ {a₁, a₂} := by
    rw [heq]; intro z hz; simp only [mem_insert, mem_singleton] at hz ⊢; tauto
  have heq12 : ({b₁, b₂} : Finset α) = {a₁, a₂} :=
    eq_of_subset_of_card_le hsub12 (by rw [card_pair ha, card_pair hb₁₂])
  have heq34 : ({b₃, b₄} : Finset α) = {a₁, a₂} :=
    eq_of_subset_of_card_le hsub34 (by rw [card_pair ha, card_pair hb₃₄])
  have swap_eq : ∀ {u v : α}, u ≠ v → ({u, v} : Finset α) = {a₁, a₂} →
      Equiv.swap u v = Equiv.swap a₁ a₂ := by
    intro u v huv hset
    have hu : u ∈ ({a₁, a₂} : Finset α) := by rw [← hset]; simp
    have hv : v ∈ ({a₁, a₂} : Finset α) := by rw [← hset]; simp
    simp only [mem_insert, mem_singleton] at hu hv
    rcases hu with hu | hu <;> rcases hv with hv | hv
    · exact False.elim (huv (hu.trans hv.symm))
    · rw [hu, hv]
    · rw [hu, hv, Equiv.swap_comm]
    · exact False.elim (huv (hu.trans hv.symm))
  have hsw12 : Equiv.swap b₁ b₂ = Equiv.swap a₁ a₂ := swap_eq hb₁₂ heq12
  have hsw34 : Equiv.swap b₃ b₄ = Equiv.swap a₁ a₂ := swap_eq hb₃₄ heq34
  have hf_eval : ∀ z : α, panFiberMap a₁ b₁ b₂ a₂ b₃ b₄ z =
      if z = a₁ ∨ z = a₂ then Equiv.swap a₁ a₂ else 1 := by
    intro z
    by_cases hz1 : z = a₁
    · subst hz1; simp [hsw12]
    · by_cases hz2 : z = a₂
      · subst hz2; simp [panFiberMap_def, hz1, hsw34]
      · simp [panFiberMap_def, hz1, hz2]
  rw [isStableOfRank_one_panInvolution_iff_fiber ha]
  intro x y
  by_cases hx : x = a₁ ∨ x = a₂
  · have hfx : panFiberMap a₁ b₁ b₂ a₂ b₃ b₄ x = Equiv.swap a₁ a₂ := by rw [hf_eval]; simp [hx]
    rw [hfx, hf_eval (Equiv.swap a₁ a₂ y), hf_eval y]
    by_cases hy1 : y = a₁
    · subst hy1; simp
    · by_cases hy2 : y = a₂
      · subst hy2; simp
      · rw [Equiv.swap_apply_of_ne_of_ne hy1 hy2]
  · have hfx : panFiberMap a₁ b₁ b₂ a₂ b₃ b₄ x = 1 := by rw [hf_eval]; simp [hx]
    rw [hfx, Equiv.Perm.one_apply]

end Sufficiency

/-! ### Rank-1 stability characterization -/

section MainTheorem

variable {α : Type*} [DecidableEq α]

/-- Set-theoretic exhaustion for a pair `{a₁, a₂}` (`a₁ ≠ a₂`) and any finite set `B : Finset α`:
either `Disjoint {a₁, a₂} B`, or `{a₁, a₂} = B`, or `({a₁, a₂} ∩ B).card = 1`, or
`{a₁, a₂} ⊂ B`. -/
theorem pair_finset_dichotomy {a₁ a₂ : α} (ha : a₁ ≠ a₂) (B : Finset α) :
    Disjoint ({a₁, a₂} : Finset α) B ∨
      ({a₁, a₂} : Finset α) = B ∨
      (({a₁, a₂} : Finset α) ∩ B).card = 1 ∨
      ({a₁, a₂} : Finset α) ⊂ B := by
  have hle : (({a₁, a₂} : Finset α) ∩ B).card ≤ 2 := by
    calc
      (({a₁, a₂} : Finset α) ∩ B).card ≤ ({a₁, a₂} : Finset α).card :=
        card_le_card inter_subset_left
      _ = 2 := card_pair ha
  rcases Nat.lt_trichotomy (({a₁, a₂} : Finset α) ∩ B).card 1 with h0 | h1 | h2
  · have hc0 : (({a₁, a₂} : Finset α) ∩ B).card = 0 := by omega
    exact Or.inl (disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp hc0))
  · exact Or.inr (Or.inr (Or.inl h1))
  · have hc2 : (({a₁, a₂} : Finset α) ∩ B).card = 2 := by omega
    have heq_inter : ({a₁, a₂} : Finset α) ∩ B = {a₁, a₂} :=
      eq_of_subset_of_card_le inter_subset_left (by rw [card_pair ha, hc2])
    have hsub : ({a₁, a₂} : Finset α) ⊆ B := by
      rw [← heq_inter]; exact inter_subset_right
    by_cases heqB : ({a₁, a₂} : Finset α) = B
    · exact Or.inr (Or.inl heqB)
    · exact Or.inr (Or.inr (Or.inr (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, heqB⟩)))

/-- Let `(a₁, b₁), (a₁, b₂), (a₂, b₃), (a₂, b₄)` be four distinct elements in `α²` with `a₁ ≠ a₂`
(equivalently `a₁ ≠ a₂`, `b₁ ≠ b₂`, and `b₃ ≠ b₄`). Then the involution
`u := ((a₁, b₁), (a₁, b₂)) ((a₂, b₃), (a₂, b₄)) ∈ S(α²)` is stable of rank `1` if and only if
either `(i)` `Disjoint {a₁, a₂} {b₁, b₂, b₃, b₄}` or `(ii)` `{a₁, a₂} = {b₁, b₂, b₃, b₄}`. -/
theorem isStableOfRank_one_panInvolution_iff {a₁ b₁ b₂ a₂ b₃ b₄ : α}
    (ha : a₁ ≠ a₂) (hb₁₂ : b₁ ≠ b₂) (hb₃₄ : b₃ ≠ b₄) :
    (panInvolution a₁ b₁ b₂ a₂ b₃ b₄).IsStableOfRank 1 ↔
      Disjoint ({a₁, a₂} : Finset α) {b₁, b₂, b₃, b₄} ∨
        ({a₁, a₂} : Finset α) = {b₁, b₂, b₃, b₄} := by
  constructor
  · intro hst
    rcases pair_finset_dichotomy ha ({b₁, b₂, b₃, b₄} : Finset α) with
      hdisj | heq | hcard1 | hssub
    · exact Or.inl hdisj
    · exact Or.inr heq
    · exact False.elim (not_isStableOfRank_one_of_card_inter_eq_one ha hb₁₂ hb₃₄ hcard1 hst)
    · exact False.elim (not_isStableOfRank_one_of_ssubset ha hb₁₂ hb₃₄ hssub hst)
  · rintro (hdisj | heq)
    · exact isStableOfRank_one_of_disjoint ha hdisj
    · exact isStableOfRank_one_of_eq ha hb₁₂ hb₃₄ heq

/-- Four-distinct-pairs characterization of rank-`1` stability for fibered double transpositions:
for four distinct elements `![a₁, b₁], ![a₁, b₂], ![a₂, b₃], ![a₂, b₄]` in `Fin 2 → α` with
`a₁ ≠ a₂`, the involution `((a₁, b₁), (a₁, b₂)) ((a₂, b₃), (a₂, b₄))` is stable of rank `1` if
and only if `(i)` `{a₁, a₂} ∩ {b₁, b₂, b₃, b₄} = ∅` or `(ii)` `{a₁, a₂} = {b₁, b₂, b₃, b₄}`. -/
theorem isStableOfRank_one_panInvolution_iff_nodup {a₁ b₁ b₂ a₂ b₃ b₄ : α}
    (hdist : ([![a₁, b₁], ![a₁, b₂], ![a₂, b₃], ![a₂, b₄]] : List (Fin 2 → α)).Nodup)
    (ha : a₁ ≠ a₂) :
    (panInvolution a₁ b₁ b₂ a₂ b₃ b₄).IsStableOfRank 1 ↔
      ({a₁, a₂} : Finset α) ∩ {b₁, b₂, b₃, b₄} = ∅ ∨
        ({a₁, a₂} : Finset α) = {b₁, b₂, b₃, b₄} := by
  rcases nodup_four_pairs_iff.mp ⟨hdist, ha⟩ with ⟨_, hb₁₂, hb₃₄⟩
  rw [isStableOfRank_one_panInvolution_iff ha hb₁₂ hb₃₄, disjoint_iff_inter_eq_empty]

/-- Ordered-pair (`α × α`) transport of the rank-`1` stability characterization: for four distinct
ordered pairs `(a₁, b₁), (a₁, b₂), (a₂, b₃), (a₂, b₄) : α × α` with `a₁ ≠ a₂`, the tuple transport
`((finTwoArrowEquiv α).symm.permCongr (panProdInvolution a₁ b₁ b₂ a₂ b₃ b₄))` is stable of rank
`1` if and only if `(i)` `{a₁, a₂} ∩ {b₁, b₂, b₃, b₄} = ∅` or `(ii)` `{a₁, a₂} = {b₁, b₂, b₃, b₄}`.
-/
theorem isStableOfRank_one_panProdInvolution_iff {a₁ b₁ b₂ a₂ b₃ b₄ : α}
    (hdist : ([(a₁, b₁), (a₁, b₂), (a₂, b₃), (a₂, b₄)] : List (α × α)).Nodup)
    (ha : a₁ ≠ a₂) :
    ((finTwoArrowEquiv α).symm.permCongr
        (panProdInvolution a₁ b₁ b₂ a₂ b₃ b₄)).IsStableOfRank 1 ↔
      ({a₁, a₂} : Finset α) ∩ {b₁, b₂, b₃, b₄} = ∅ ∨
        ({a₁, a₂} : Finset α) = {b₁, b₂, b₃, b₄} := by
  rcases nodup_four_prod_pairs_iff.mp ⟨hdist, ha⟩ with ⟨_, hb₁₂, hb₃₄⟩
  have hcongr :
      (finTwoArrowEquiv α).symm.permCongr (panProdInvolution a₁ b₁ b₂ a₂ b₃ b₄) =
        panInvolution a₁ b₁ b₂ a₂ b₃ b₄ := by
    rw [← permCongr_panInvolution]
    exact (finTwoArrowEquiv α).permCongr.symm_apply_apply _
  rw [hcongr, isStableOfRank_one_panInvolution_iff ha hb₁₂ hb₃₄, disjoint_iff_inter_eq_empty]

/-- Existence of two distinct elements `a₁ ≠ a₂` in `Fin n` automatically forces `2 ≤ n`. -/
theorem two_le_of_ne_fin {n : ℕ} {a₁ a₂ : Fin n} (ha : a₁ ≠ a₂) : 2 ≤ n := by
  have hval : a₁.1 ≠ a₂.1 := fun h ↦ ha (Fin.ext h)
  omega

/-- Existence of two distinct elements `a₁ ≠ a₂` in `Set.Icc 1 n` automatically forces `2 ≤ n`. -/
theorem two_le_of_ne_icc {n : ℕ} {a₁ a₂ : Set.Icc 1 n} (ha : a₁ ≠ a₂) : 2 ≤ n := by
  have hval : a₁.1 ≠ a₂.1 := fun h ↦ ha (Subtype.ext h)
  have h1 := a₁.2
  have h2 := a₂.2
  simp only [Set.mem_Icc] at h1 h2
  omega

/-- Specialization of the rank-`1` stability characterization to `Fin n` (note `ha : a₁ ≠ a₂`
automatically implies `2 ≤ n` via `two_le_of_ne_fin`). -/
theorem isStableOfRank_one_panInvolution_fin_iff {n : ℕ}
    {a₁ b₁ b₂ a₂ b₃ b₄ : Fin n}
    (hdist : ([![a₁, b₁], ![a₁, b₂], ![a₂, b₃], ![a₂, b₄]] : List (Fin 2 → Fin n)).Nodup)
    (ha : a₁ ≠ a₂) :
    (panInvolution a₁ b₁ b₂ a₂ b₃ b₄).IsStableOfRank 1 ↔
      ({a₁, a₂} : Finset (Fin n)) ∩ {b₁, b₂, b₃, b₄} = ∅ ∨
        ({a₁, a₂} : Finset (Fin n)) = {b₁, b₂, b₃, b₄} :=
  isStableOfRank_one_panInvolution_iff_nodup hdist ha

/-- Specialization of the rank-`1` stability characterization to the interval carrier
`[n] = Set.Icc 1 n = {k : ℕ | 1 ≤ k ∧ k ≤ n}` (note `ha : a₁ ≠ a₂` automatically implies
`2 ≤ n` via `two_le_of_ne_icc`). -/
theorem isStableOfRank_one_panInvolution_icc_iff {n : ℕ}
    {a₁ b₁ b₂ a₂ b₃ b₄ : Set.Icc 1 n}
    (hdist :
      ([![a₁, b₁], ![a₁, b₂], ![a₂, b₃], ![a₂, b₄]] : List (Fin 2 → Set.Icc 1 n)).Nodup)
    (ha : a₁ ≠ a₂) :
    (panInvolution a₁ b₁ b₂ a₂ b₃ b₄).IsStableOfRank 1 ↔
      ({a₁, a₂} : Finset (Set.Icc 1 n)) ∩ {b₁, b₂, b₃, b₄} = ∅ ∨
        ({a₁, a₂} : Finset (Set.Icc 1 n)) = {b₁, b₂, b₃, b₄} :=
  isStableOfRank_one_panInvolution_iff_nodup hdist ha

/-- Cartesian-product (`Fin n × Fin n`) specialization of the rank-`1` stability
characterization. -/
theorem isStableOfRank_one_panProdInvolution_fin_iff {n : ℕ}
    {a₁ b₁ b₂ a₂ b₃ b₄ : Fin n}
    (hdist : ([(a₁, b₁), (a₁, b₂), (a₂, b₃), (a₂, b₄)] : List (Fin n × Fin n)).Nodup)
    (ha : a₁ ≠ a₂) :
    ((finTwoArrowEquiv (Fin n)).symm.permCongr
        (panProdInvolution a₁ b₁ b₂ a₂ b₃ b₄)).IsStableOfRank 1 ↔
      ({a₁, a₂} : Finset (Fin n)) ∩ {b₁, b₂, b₃, b₄} = ∅ ∨
        ({a₁, a₂} : Finset (Fin n)) = {b₁, b₂, b₃, b₄} :=
  isStableOfRank_one_panProdInvolution_iff hdist ha

/-- Cartesian-product (`Set.Icc 1 n × Set.Icc 1 n`) specialization of the rank-`1` stability
characterization on `[n]^2`. -/
theorem isStableOfRank_one_panProdInvolution_icc_iff {n : ℕ}
    {a₁ b₁ b₂ a₂ b₃ b₄ : Set.Icc 1 n}
    (hdist :
      ([(a₁, b₁), (a₁, b₂), (a₂, b₃), (a₂, b₄)] : List (Set.Icc 1 n × Set.Icc 1 n)).Nodup)
    (ha : a₁ ≠ a₂) :
    ((finTwoArrowEquiv (Set.Icc 1 n)).symm.permCongr
        (panProdInvolution a₁ b₁ b₂ a₂ b₃ b₄)).IsStableOfRank 1 ↔
      ({a₁, a₂} : Finset (Set.Icc 1 n)) ∩ {b₁, b₂, b₃, b₄} = ∅ ∨
        ({a₁, a₂} : Finset (Set.Icc 1 n)) = {b₁, b₂, b₃, b₄} :=
  isStableOfRank_one_panProdInvolution_iff hdist ha

end MainTheorem

/-! ### Intended-domain non-vacuity and sharpness witnesses -/

section NonVacuityWitnesses

/-- Concrete non-vacuity witness for **Condition `(i)` with $6$ pairwise distinct parameters**
(realizing the "$6$ degrees of freedom" disjoint family):
on `Fin 6`, taking `a₁ = 0, a₂ = 1, b₁ = 2, b₂ = 3, b₃ = 4, b₄ = 5` yields a genuine double
transposition (`IsDoubleTransposition`) that is stable of rank `1`. -/
theorem sixParameterWitness_fin_six :
    let u := panInvolution (0 : Fin 6) 2 3 1 4 5
    ([![(0 : Fin 6), 2], ![0, 3], ![1, 4], ![1, 5]] : List (Fin 2 → Fin 6)).Nodup ∧
      (0 : Fin 6) ≠ 1 ∧
      ({(0 : Fin 6), 1} : Finset (Fin 6)) ∩ {2, 3, 4, 5} = ∅ ∧
      u.IsDoubleTransposition ∧
      u.IsStableOfRank 1 := by
  have hdist : ([![(0 : Fin 6), 2], ![0, 3], ![1, 4], ![1, 5]] : List (Fin 2 → Fin 6)).Nodup :=
    (nodup_four_pairs_iff.mpr ⟨by decide, by decide, by decide⟩).1
  refine ⟨hdist, by decide, by decide,
    isDoubleTransposition_panInvolution (by decide) (by decide) (by decide),
    (isStableOfRank_one_panInvolution_iff_nodup hdist (by decide)).mpr (Or.inl (by decide))⟩

/-- Concrete non-vacuity witness for **Condition `(ii)`** on `Fin 2` (`n = 2`, the smallest Cuntz
parameter `n ≥ 2`): taking `a₁ = 0, a₂ = 1, b₁ = 0, b₂ = 1, b₃ = 0, b₄ = 1` gives four distinct
pairs in `(Fin 2)²` whose double transposition is stable of rank `1` via `{0, 1} = {0, 1, 0, 1}`. -/
theorem equalSetWitness_fin_two :
    let u := panInvolution (0 : Fin 2) 0 1 1 0 1
    ([![(0 : Fin 2), 0], ![0, 1], ![1, 0], ![1, 1]] : List (Fin 2 → Fin 2)).Nodup ∧
      (0 : Fin 2) ≠ 1 ∧
      ({(0 : Fin 2), 1} : Finset (Fin 2)) = {0, 1, 0, 1} ∧
      u.IsDoubleTransposition ∧
      u.IsStableOfRank 1 := by
  have hdist : ([![(0 : Fin 2), 0], ![0, 1], ![1, 0], ![1, 1]] : List (Fin 2 → Fin 2)).Nodup :=
    (nodup_four_pairs_iff.mpr ⟨by decide, by decide, by decide⟩).1
  refine ⟨hdist, by decide, by decide,
    isDoubleTransposition_panInvolution (by decide) (by decide) (by decide),
    (isStableOfRank_one_panInvolution_iff_nodup hdist (by decide)).mpr (Or.inr (by decide))⟩

/-- Concrete witness for the singleton-intersection obstruction on `Fin 3`:
`a₁ = 0, a₂ = 1, b₁ = 0, b₂ = 2, b₃ = 0, b₄ = 2` has `|{0, 1} ∩ {0, 2}| = 1` and yields a double
transposition that is *not* stable of rank `1`. -/
theorem singletonInterFailureWitness_fin_three :
    let u := panInvolution (0 : Fin 3) 0 2 1 0 2
    ([![(0 : Fin 3), 0], ![0, 2], ![1, 0], ![1, 2]] : List (Fin 2 → Fin 3)).Nodup ∧
      (0 : Fin 3) ≠ 1 ∧
      (({(0 : Fin 3), 1} : Finset (Fin 3)) ∩ {0, 2, 0, 2}).card = 1 ∧
      u.IsDoubleTransposition ∧
      ¬ u.IsStableOfRank 1 := by
  have hdist : ([![(0 : Fin 3), 0], ![0, 2], ![1, 0], ![1, 2]] : List (Fin 2 → Fin 3)).Nodup :=
    (nodup_four_pairs_iff.mpr ⟨by decide, by decide, by decide⟩).1
  refine ⟨hdist, by decide, by decide,
    isDoubleTransposition_panInvolution (by decide) (by decide) (by decide),
    not_isStableOfRank_one_of_nodup_card_inter_eq_one hdist (by decide) (by decide)⟩

/-- Concrete witness for the proper-subset obstruction on `Fin 3` (`{0, 1} ⊂ {0, 1, 2}`):
`a₁ = 0, a₂ = 1, b₁ = 0, b₂ = 1, b₃ = 0, b₄ = 2` satisfies `{0, 1} ⊂ {0, 1, 2}` and yields a
double transposition that is *not* stable of rank `1`. -/
theorem properSubsetFailureWitness_fin_three :
    let u := panInvolution (0 : Fin 3) 0 1 1 0 2
    ([![(0 : Fin 3), 0], ![0, 1], ![1, 0], ![1, 2]] : List (Fin 2 → Fin 3)).Nodup ∧
      (0 : Fin 3) ≠ 1 ∧
      ({(0 : Fin 3), 1} : Finset (Fin 3)) ⊂ {0, 1, 0, 2} ∧
      u.IsDoubleTransposition ∧
      ¬ u.IsStableOfRank 1 := by
  have hdist : ([![(0 : Fin 3), 0], ![0, 1], ![1, 0], ![1, 2]] : List (Fin 2 → Fin 3)).Nodup :=
    (nodup_four_pairs_iff.mpr ⟨by decide, by decide, by decide⟩).1
  refine ⟨hdist, by decide, by decide,
    isDoubleTransposition_panInvolution (by decide) (by decide) (by decide),
    not_isStableOfRank_one_of_nodup_ssubset hdist (by decide) (by decide)⟩

/-- General six-parameter disjoint family on `[n] = Set.Icc 1 n`: any six pairwise distinct
elements `a₁, a₂, b₁, b₂, b₃, b₄` produce a genuine double transposition that is stable of rank
`1`. -/
theorem sixParameterFamily_icc {n : ℕ} {a₁ a₂ b₁ b₂ b₃ b₄ : Set.Icc 1 n}
    (h6 : ([a₁, a₂, b₁, b₂, b₃, b₄] : List (Set.Icc 1 n)).Nodup) :
    let u := panInvolution a₁ b₁ b₂ a₂ b₃ b₄
    ([![a₁, b₁], ![a₁, b₂], ![a₂, b₃], ![a₂, b₄]] : List (Fin 2 → Set.Icc 1 n)).Nodup ∧
      a₁ ≠ a₂ ∧
      ({a₁, a₂} : Finset (Set.Icc 1 n)) ∩ {b₁, b₂, b₃, b₄} = ∅ ∧
      u.IsDoubleTransposition ∧
      u.IsStableOfRank 1 := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    not_false_eq_true, List.nodup_nil, and_true] at h6
  rcases h6 with ⟨⟨ha₁a₂, ha₁b₁, ha₁b₂, ha₁b₃, ha₁b₄⟩, ⟨ha₂b₁, ha₂b₂, ha₂b₃, ha₂b₄⟩,
    ⟨hb₁b₂, hb₁b₃, hb₁b₄⟩, ⟨hb₂b₃, hb₂b₄⟩, hb₃b₄⟩
  have hdist :
      ([![a₁, b₁], ![a₁, b₂], ![a₂, b₃], ![a₂, b₄]] : List (Fin 2 → Set.Icc 1 n)).Nodup :=
    (nodup_four_pairs_iff.mpr ⟨ha₁a₂, hb₁b₂, hb₃b₄⟩).1
  have hinter : ({a₁, a₂} : Finset (Set.Icc 1 n)) ∩ {b₁, b₂, b₃, b₄} = ∅ := by
    ext x
    simp only [mem_inter, mem_insert, mem_singleton, Finset.notMem_empty, iff_false, not_and]
    rintro (rfl | rfl) <;>
      simp [ha₁b₁, ha₁b₂, ha₁b₃, ha₁b₄, ha₂b₁, ha₂b₂, ha₂b₃, ha₂b₄]
  refine ⟨hdist, ha₁a₂, hinter,
    isDoubleTransposition_panInvolution ha₁a₂ hb₁b₂ hb₃b₄,
    (isStableOfRank_one_panInvolution_icc_iff hdist ha₁a₂).mpr (Or.inl hinter)⟩

/-- Existence of a six-parameter disjoint rank-`1` stable double transposition on
`[n] = Set.Icc 1 n` for every `n ≥ 6`. -/
theorem exists_sixParameterWitness_icc {n : ℕ} (hn : 6 ≤ n) :
    ∃ a₁ a₂ b₁ b₂ b₃ b₄ : Set.Icc 1 n,
      ([a₁, a₂, b₁, b₂, b₃, b₄] : List (Set.Icc 1 n)).Nodup ∧
      (panInvolution a₁ b₁ b₂ a₂ b₃ b₄).IsDoubleTransposition ∧
      (panInvolution a₁ b₁ b₂ a₂ b₃ b₄).IsStableOfRank 1 := by
  let x₁ : Set.Icc 1 n := ⟨1, ⟨by omega, by omega⟩⟩
  let x₂ : Set.Icc 1 n := ⟨2, ⟨by omega, by omega⟩⟩
  let x₃ : Set.Icc 1 n := ⟨3, ⟨by omega, by omega⟩⟩
  let x₄ : Set.Icc 1 n := ⟨4, ⟨by omega, by omega⟩⟩
  let x₅ : Set.Icc 1 n := ⟨5, ⟨by omega, by omega⟩⟩
  let x₆ : Set.Icc 1 n := ⟨6, ⟨by omega, by omega⟩⟩
  have h6 : ([x₁, x₂, x₃, x₄, x₅, x₆] : List (Set.Icc 1 n)).Nodup := by
    simp [x₁, x₂, x₃, x₄, x₅, x₆, Subtype.ext_iff]
  rcases sixParameterFamily_icc h6 with ⟨_, _, _, hdbl, hstab⟩
  exact ⟨x₁, x₂, x₃, x₄, x₅, x₆, h6, hdbl, hstab⟩

/-- Existence of an equal-set rank-`1` stable double transposition on `[n] = Set.Icc 1 n` for
every `n ≥ 2`. -/
theorem exists_equalSetWitness_icc {n : ℕ} (hn : 2 ≤ n) :
    ∃ a₁ b₁ b₂ a₂ b₃ b₄ : Set.Icc 1 n,
      ([![a₁, b₁], ![a₁, b₂], ![a₂, b₃], ![a₂, b₄]] : List (Fin 2 → Set.Icc 1 n)).Nodup ∧
      a₁ ≠ a₂ ∧
      ({a₁, a₂} : Finset (Set.Icc 1 n)) = {b₁, b₂, b₃, b₄} ∧
      (panInvolution a₁ b₁ b₂ a₂ b₃ b₄).IsDoubleTransposition ∧
      (panInvolution a₁ b₁ b₂ a₂ b₃ b₄).IsStableOfRank 1 := by
  let x₁ : Set.Icc 1 n := ⟨1, ⟨by omega, by omega⟩⟩
  let x₂ : Set.Icc 1 n := ⟨2, ⟨by omega, by omega⟩⟩
  have hne : x₁ ≠ x₂ := by simp [x₁, x₂, Subtype.ext_iff]
  have hdist :
      ([![x₁, x₁], ![x₁, x₂], ![x₂, x₁], ![x₂, x₂]] : List (Fin 2 → Set.Icc 1 n)).Nodup :=
    (nodup_four_pairs_iff.mpr ⟨hne, hne, hne⟩).1
  have heq : ({x₁, x₂} : Finset (Set.Icc 1 n)) = {x₁, x₂, x₁, x₂} := by
    ext z; simp
  refine ⟨x₁, x₁, x₂, x₂, x₁, x₂, hdist, hne, heq,
    isDoubleTransposition_panInvolution hne hne hne,
    (isStableOfRank_one_panInvolution_icc_iff hdist hne).mpr (Or.inr heq)⟩

end NonVacuityWitnesses

end Papers.arxiv_2412_20318
