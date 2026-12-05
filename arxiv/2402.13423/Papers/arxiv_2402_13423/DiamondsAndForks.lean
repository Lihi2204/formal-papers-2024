module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maria Axenovich, Christian Winter,
   "Diagonal poset Ramsey numbers", arXiv:2402.13423v1, https://arxiv.org/abs/2402.13423, DOI:
   https://doi.org/10.1016/j.disc.2025.114858. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2402_13423.Defs
public import PaperLib.Combinatorics.SetFamily.ForbiddenSubposet
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.SpecialFunctions.Log.Base

import Mathlib.Combinatorics.SetFamily.LYM

/-!
# Diagonal Poset Ramsey Numbers for Diamonds and Forks

Formalization of Section 4 (*Diagonal Ramsey numbers for $D_n$ and $V_n$*,
lines 585–694) and accompanying Section 1 statements (lines 234–261) of *Diagonal poset Ramsey
numbers* (`arXiv:2402.13423v1`) by Maria Axenovich and Christian Winter under standard Lean
axioms:

1. **$n = 1$ diamond evaluation & boundary note**: `posetRamsey2_diamondPoset_one`
   ($R(D_1, D_1) = 4$), `posetRamseyDiag_two_diamondPoset_one`, and
   `counterexample_thm_DnDn_one`.
2. **Theorem 3 (lines 240–245; Section 4.1, lines 588–637)**:
   $2\alpha(n) \le R(D_n, D_n)$ (`two_mul_spernerNumber_le_posetRamsey2_diamondPoset`),
   $R(D_n, D_n) \le \alpha(n) + \alpha(2n - 1)$
   (`posetRamsey2_diamondPoset_le_spernerNumber_add`),
   $R(D_n, D_n) \le 2\alpha(n) + 2$ (`posetRamsey2_diamondPoset_le_two_mul_add_two`), and
   $R(D_n, D_n) \le 2\alpha(n) + 1$ (`posetRamsey2_diamondPoset_le_two_mul_add_one`), plus
   `Order.posetRamseyDiag` variants.
3. **Asymptotics (lines 235, 242)**: `spernerNumber_isEquivalent` ($\alpha(n) \sim \log_2 n$),
   `posetRamsey2_diamondPoset_isEquivalent`, and `posetRamseyDiag_diamondPoset_isEquivalent`.
4. **Fork $n = 1$, Theorem 4 (lines 251–260; Section 4.2, lines 641–690), and
   $n = 2$ witnesses**: `posetRamsey2_coFanPoset_one_eq_two`, `counterexample_fork_one`,
   `forkThreshold_add_one_le_posetRamsey2_coFanPoset`,
   `posetRamsey2_coFanPoset_le_forkUpperThreshold`,
   `forkUpperThreshold_le_forkThreshold_add_three`, `forkUpperThreshold_le_forkThreshold_add_two`,
   `posetRamsey2_coFanPoset_le_forkThreshold_add_three`,
   `posetRamsey2_coFanPoset_le_forkThreshold_add_two`,
   `three_le_posetRamsey2_coFanPoset_two_le_five`, and
   `four_le_posetRamsey2_diamondPoset_two_le_six`.

## Formalization notes

* **Theorem 3 (lines 240–243) at $n = 1$**: Theorem 3 asserts
  $R(D_n, D_n) \le \alpha(n) + \alpha(2n - 1)$ and $R(D_n, D_n) \le 2\alpha(n) + 2$ for every
  $n \in \mathbb{N}$. At $n = 1$, $R(D_1, D_1) = 4$ (`posetRamsey2_diamondPoset_one`), while
  $\alpha(1) = 0$ gives $\alpha(1) + \alpha(1) = 0 < 4$ and $2\alpha(1) + 2 = 2 < 4$
  (`counterexample_thm_DnDn_one`). Even if Boolean lattices are restricted to positive dimension
  so that $\alpha(1) = 1$, $\alpha(1) + \alpha(1) = 2 < 4$ fails. The Section 4.1 proof requires
  $n \ge 2$.
* **Fork parameters (Theorem 4, lines 248–258) at $n = 1$**: as noted in `Defs.lean`,
  line 251 ($n > \binom{N}{0} = 1$) requires $n \ge 2$; at $n = 1$, $\beta(N, 1) = 0$ and
  $\{N \ge \alpha(1) : N - \beta(N, 1) < \alpha(1)\} = \varnothing$ (`counterexample_fork_one`),
  while $R(V_1, V_1) = 2$ (`posetRamsey2_coFanPoset_one_eq_two`).
-/

public section

namespace Papers.arxiv_2402_13423

open Order
open scoped Topology

/-! ### 1. Shared Interval Antichain and Duality Helpers -/

section Helpers

private lemma choose_half_mono : Monotone (fun N : ℕ ↦ N.choose (N / 2)) :=
  monotone_nat_of_le_succ fun N ↦
    (Nat.choose_le_succ N (N / 2)).trans (Nat.choose_le_middle (N / 2) (N + 1))

private lemma hasMonoPosetCopy_diamondPoset {n : ℕ} {Q κ : Type*} [PartialOrder Q]
    {χ : Q → κ} {c : κ} {b t : Q} {A : Finset Q}
    (hb : χ b = c) (ht : χ t = c) (hbt : b < t) (hcard : A.card = n)
    (hanti : IsAntichain (· ≤ ·) (A : Set Q)) (hmid : ∀ a ∈ A, b < a ∧ a < t)
    (hAcol : ∀ a ∈ A, χ a = c) :
    HasMonoPosetCopy (DiamondPoset n) χ c := by
  classical
  let e : Fin n ≃ A := (A.equivFinOfCardEq hcard).symm
  refine ⟨OrderEmbedding.ofMapLEIff
    (fun | .bot => b | .mid i => (e i : Q) | .top => t) fun x y ↦ ?_, fun x ↦ ?_⟩
  · cases x with
    | bot => cases y with
      | bot => exact iff_of_true le_rfl le_rfl
      | mid k => exact iff_of_true (hmid _ (e k).2).1.le (DiamondPoset.bot_le_ctor _)
      | top => exact iff_of_true hbt.le (DiamondPoset.bot_le_ctor _)
    | mid i => cases y with
      | bot => exact iff_of_false (hmid _ (e i).2).1.not_ge (DiamondPoset.not_mid_le_bot i)
      | mid k =>
        simp only [DiamondPoset.mid_le_mid_iff]
        exact ⟨fun hle ↦ by_contra fun hik ↦ hanti (e i).2 (e k).2
          (fun h ↦ hik (e.injective (Subtype.ext h))) hle, fun h ↦ h ▸ le_rfl⟩
      | top => exact iff_of_true (hmid _ (e i).2).2.le (DiamondPoset.le_top_ctor _)
    | top => cases y with
      | bot => exact iff_of_false hbt.not_ge (DiamondPoset.not_top_le_bot n)
      | mid k => exact iff_of_false (hmid _ (e k).2).2.not_ge (DiamondPoset.not_top_le_mid k)
      | top => exact iff_of_true le_rfl le_rfl
  · cases x with | bot => exact hb | mid i => exact hAcol _ (e i).2 | top => exact ht

private lemma diamondPoset_copy_antichain {n : ℕ} {Q κ : Type*} [PartialOrder Q]
    {χ : Q → κ} {c : κ} (h : HasMonoPosetCopy (DiamondPoset n) χ c) :
    ∃ (b t : Q) (A : Finset Q), χ b = c ∧ χ t = c ∧ b < t ∧ A.card = n ∧
      IsAntichain (· ≤ ·) (A : Set Q) ∧ ∀ a ∈ A, b < a ∧ a < t ∧ χ a = c := by
  classical
  obtain ⟨f, hf⟩ := h
  refine ⟨f .bot, f .top, Finset.univ.image (fun i : Fin n ↦ f (.mid i)), hf .bot, hf .top,
    f.lt_iff_lt.mpr (DiamondPoset.bot_lt_top n), ?_, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ (fun _ _ e ↦ by
      have := f.injective e; cases this; rfl), Finset.card_univ, Fintype.card_fin]
  · rintro u hu v hv huv hle
    simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range] at hu hv
    obtain ⟨i, rfl⟩ := hu; obtain ⟨j, rfl⟩ := hv
    exact huv (congrArg (fun k ↦ f (.mid k))
      (DiamondPoset.mid_le_mid_iff.mp (f.le_iff_le.mp hle)))
  · intro a ha
    simp only [Finset.mem_image, Finset.mem_univ, true_and] at ha
    obtain ⟨i, rfl⟩ := ha
    exact ⟨f.lt_iff_lt.mpr (DiamondPoset.bot_lt_mid i),
      f.lt_iff_lt.mpr (DiamondPoset.mid_lt_top i), hf (.mid i)⟩

private lemma hasMonoPosetCopy_coFanPoset {n : ℕ} {Q κ : Type*} [PartialOrder Q]
    {χ : Q → κ} {c : κ} {b : Q} {A : Finset Q}
    (hb : χ b = c) (hcard : A.card = n) (hanti : IsAntichain (· ≤ ·) (A : Set Q))
    (hlt : ∀ a ∈ A, b < a) (hAcol : ∀ a ∈ A, χ a = c) :
    HasMonoPosetCopy (CoFanPoset n) χ c := by
  classical
  let e : Fin n ≃ A := (A.equivFinOfCardEq hcard).symm
  refine ⟨OrderEmbedding.ofMapLEIff
    (fun | .bot => b | .leaf i => (e i : Q)) fun x y ↦ ?_, fun x ↦ ?_⟩
  · cases x with
    | bot => cases y with
      | bot => exact iff_of_true le_rfl le_rfl
      | leaf k => exact iff_of_true (hlt _ (e k).2).le (CoFanPoset.bot_le_ctor _)
    | leaf i => cases y with
      | bot => exact iff_of_false (hlt _ (e i).2).not_ge (CoFanPoset.not_leaf_le_bot i)
      | leaf k =>
        simp only [CoFanPoset.leaf_le_leaf_iff]
        exact ⟨fun hle ↦ by_contra fun hik ↦ hanti (e i).2 (e k).2
          (fun h ↦ hik (e.injective (Subtype.ext h))) hle, fun h ↦ h ▸ le_rfl⟩
  · cases x with | bot => exact hb | leaf i => exact hAcol _ (e i).2

private lemma coFanPoset_copy_antichain {n : ℕ} {Q κ : Type*} [PartialOrder Q]
    {χ : Q → κ} {c : κ} (h : HasMonoPosetCopy (CoFanPoset n) χ c) :
    ∃ (b : Q) (A : Finset Q), χ b = c ∧ A.card = n ∧
      IsAntichain (· ≤ ·) (A : Set Q) ∧ ∀ a ∈ A, b < a ∧ χ a = c := by
  classical
  obtain ⟨f, hf⟩ := h
  refine ⟨f .bot, Finset.univ.image (fun i : Fin n ↦ f (.leaf i)), hf .bot, ?_, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ (fun _ _ e ↦ by
      have := f.injective e; cases this; rfl), Finset.card_univ, Fintype.card_fin]
  · rintro u hu v hv huv hle
    simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range] at hu hv
    obtain ⟨i, rfl⟩ := hu; obtain ⟨j, rfl⟩ := hv
    exact huv (congrArg (fun k ↦ f (.leaf k))
      (CoFanPoset.leaf_le_leaf_iff.mp (f.le_iff_le.mp hle)))
  · intro a ha
    simp only [Finset.mem_image, Finset.mem_univ, true_and] at ha
    obtain ⟨i, rfl⟩ := ha
    exact ⟨f.lt_iff_lt.mpr (CoFanPoset.bot_lt_leaf i), hf (.leaf i)⟩

private lemma hasMonoPosetCopy_diamondPoset_compl {n N : ℕ} {χ : Finset (Fin N) → Bool} {c : Bool}
    (h : HasMonoPosetCopy (DiamondPoset n) (fun Z ↦ χ Zᶜ) c) :
    HasMonoPosetCopy (DiamondPoset n) χ c := by
  obtain ⟨f, hf⟩ := h
  refine ⟨OrderEmbedding.ofMapLEIff
    (fun | .bot => (f .top)ᶜ | .mid i => (f (.mid i))ᶜ | .top => (f .bot)ᶜ)
    fun x y ↦ ?_, fun x ↦ ?_⟩
  · cases x <;> cases y <;> simp [f.le_iff_le, eq_comm]
  · cases x <;> simpa using hf _

private lemma not_exists_antichain_in_Icc {α : Type*}
    {X Y : Finset α} (hXY : X ⊆ Y) {A : Finset (Finset α)} {n : ℕ}
    (hcard : A.card = n) (hanti : IsAntichain (· ≤ ·) (A : Set (Finset α)))
    (hIcc : ∀ Z ∈ A, Z ∈ Set.Icc X Y) (hlt : Y.card - X.card < spernerNumber n) : False := by
  classical
  let φ := booleanIccOrderIsoFin hXY
  let B : Finset (Finset (Fin (Y.card - X.card))) :=
    A.attach.image fun a ↦ φ ⟨a.1, hIcc a.1 a.2⟩
  have hBcard : B.card = n := by
    rw [Finset.card_image_of_injective _ fun a b hab ↦ ?_, Finset.card_attach, hcard]
    exact Subtype.ext (congrArg (Subtype.val : Set.Icc X Y → Finset α) (φ.injective hab))
  have hBanti : IsAntichain (· ≤ ·) (B : Set (Finset (Fin (Y.card - X.card)))) := by
    rintro u hu v hv huv hle
    simp only [B, Finset.coe_image, Set.mem_image, Finset.mem_coe, Finset.mem_attach, true_and,
      Subtype.exists] at hu hv
    obtain ⟨a, ha, rfl⟩ := hu; obtain ⟨b, hb, rfl⟩ := hv
    exact hanti ha hb (fun h ↦ huv (by subst h; rfl))
      (Subtype.coe_le_coe.mpr (φ.le_iff_le.mp hle))
  have hle : spernerNumber n ≤ Y.card - X.card :=
    spernerNumber_le_iff.mpr (exists_antichain_finset_fin_iff_le_choose.mp ⟨B, hBcard, hBanti⟩)
  omega

private lemma card_booleanIccOrderIsoFin_symm {α : Type*} [DecidableEq α]
    {X Y : Finset α} (hXY : X ⊆ Y) (W : Finset (Fin (Y.card - X.card))) :
    ((booleanIccOrderIsoFin hXY).symm W : Finset α).card = X.card + W.card := by
  let e : {x : α // x ∈ Y \ X} ≃ Fin (Y.card - X.card) :=
    Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, Finset.card_sdiff_of_subset hXY])
  change ((booleanIccOrderIso hXY).symm ((finsetOrderIsoOfEquiv e).symm W) : Finset α).card =
    X.card + W.card
  rw [booleanIccOrderIso_symm_apply_coe, finsetOrderIsoOfEquiv_symm_apply]
  have hdisj : Disjoint X ((W.map e.symm.toEmbedding).image Subtype.val) := by
    refine Finset.disjoint_right.mpr fun x hx ↦ ?_
    obtain ⟨y, -, rfl⟩ := Finset.mem_image.mp hx
    exact (Finset.mem_sdiff.mp y.2).2
  rw [Finset.card_union_of_disjoint hdisj,
    Finset.card_image_of_injective _ Subtype.val_injective, Finset.card_map]

private lemma exists_antichain_in_Icc_layer {α : Type*}
    {X Y : Finset α} (hXY : X ⊆ Y) {t m : ℕ} (ht0 : 0 < t) (htd : t < Y.card - X.card)
    (hm : m ≤ (Y.card - X.card).choose t) :
    ∃ A : Finset (Finset α), A.card = m ∧ IsAntichain (· ≤ ·) (A : Set (Finset α)) ∧
      ∀ Z ∈ A, Z.card = X.card + t ∧ X < Z ∧ Z < Y := by
  classical
  let φ := booleanIccOrderIsoFin hXY
  have hpow :
      ((Finset.univ : Finset (Fin (Y.card - X.card))).powersetCard t).card =
        (Y.card - X.card).choose t := by
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  obtain ⟨B, hBsub, hBcard⟩ := Finset.exists_subset_card_eq (hpow.symm ▸ hm)
  let emb : Finset (Fin (Y.card - X.card)) ↪ Finset α :=
    ⟨fun W ↦ (φ.symm W : Finset α), fun W₁ W₂ h ↦ φ.symm.injective (Subtype.ext h)⟩
  refine ⟨B.map emb, (Finset.card_map emb).trans hBcard, ?_, ?_⟩
  · rintro a ha b hb hne hle
    simp only [Finset.coe_map, Set.mem_image, Finset.mem_coe] at ha hb
    obtain ⟨W₁, hW₁, rfl⟩ := ha; obtain ⟨W₂, hW₂, rfl⟩ := hb
    have hW₁card : W₁.card = t := (Finset.mem_powersetCard.mp (hBsub hW₁)).2
    have hW₂card : W₂.card = t := (Finset.mem_powersetCard.mp (hBsub hW₂)).2
    have hWle : W₁ ≤ W₂ := (OrderIso.le_iff_le φ.symm).mp (Subtype.coe_le_coe.mp hle)
    exact hne (congrArg emb (Finset.eq_of_subset_of_card_le hWle (hW₂card.trans_le hW₁card.ge)))
  · intro Z hZ
    simp only [Finset.mem_map] at hZ
    obtain ⟨W, hW, rfl⟩ := hZ
    have hWcard : W.card = t := (Finset.mem_powersetCard.mp (hBsub hW)).2
    have hcard : (emb W).card = X.card + t := by
      change ((booleanIccOrderIsoFin hXY).symm W : Finset α).card = X.card + t
      rw [card_booleanIccOrderIsoFin_symm hXY W, hWcard]
    have hIcc : emb W ∈ Set.Icc X Y := (φ.symm W).2
    have hXYle : X.card ≤ Y.card := Finset.card_le_card hXY
    refine ⟨hcard, lt_of_le_of_ne hIcc.1 fun heq ↦ ?_, lt_of_le_of_ne hIcc.2 fun heq ↦ ?_⟩
    · have := congrArg Finset.card heq; omega
    · have := congrArg Finset.card heq; omega

end Helpers

/-! ### 2. Exact $n = 1$ Diamond Evaluation and Theorem 3 Erratum Witness -/

section DiamondOne

/-- Exact evaluation $R(D_1, D_1) = 4$ for the $3$-element chain
$D_1 = \mathrm{DiamondPoset}\,1$. -/
theorem posetRamsey2_diamondPoset_one :
    posetRamsey2 (DiamondPoset 1) (DiamondPoset 1) = 4 := by
  refine le_antisymm (posetRamsey2_le_iff.mpr (isPosetRamsey2_iff.mpr fun χ ↦ ?_))
    (le_posetRamsey2_iff.mpr fun M hM hRam ↦ ?_)
  · let C : Fin 5 → Finset (Fin 4)
      | 0 => ∅ | 1 => {0} | 2 => {0, 1} | 3 => {0, 1, 2} | 4 => {0, 1, 2, 3}
    have hCmono : StrictMono C := fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | decide
    let T0 := Finset.univ.filter fun i : Fin 5 ↦ χ (C i) = false
    let T1 := Finset.univ.filter fun i : Fin 5 ↦ χ (C i) = true
    have hsum : T0.card + T1.card = 5 := by
      have hpart := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin 5)))
        (p := fun i ↦ χ (C i) = false)
      simpa [T0, T1, Bool.eq_true_eq_not_eq_false] using hpart
    have extract : ∀ c : Bool, 3 ≤ (Finset.univ.filter fun i : Fin 5 ↦ χ (C i) = c).card →
        HasMonoPosetCopy (DiamondPoset 1) χ c := by
      intro c hc
      let T : Finset (Fin 5) := Finset.univ.filter fun i : Fin 5 ↦ χ (C i) = c
      have hTc : 3 ≤ T.card := hc
      let emb := T.orderEmbOfFin rfl
      let i0 := emb ⟨0, by omega⟩; let i1 := emb ⟨1, by omega⟩; let i2 := emb ⟨2, by omega⟩
      have hi01 : i0 < i1 := emb.lt_iff_lt.mpr (Fin.mk_lt_mk.mpr (by decide))
      have hi12 : i1 < i2 := emb.lt_iff_lt.mpr (Fin.mk_lt_mk.mpr (by decide))
      have h0mem := Finset.orderEmbOfFin_mem T rfl ⟨0, by omega⟩
      have h1mem := Finset.orderEmbOfFin_mem T rfl ⟨1, by omega⟩
      have h2mem := Finset.orderEmbOfFin_mem T rfl ⟨2, by omega⟩
      exact hasMonoPosetCopy_diamondPoset (Finset.mem_filter.mp h0mem).2
        (Finset.mem_filter.mp h2mem).2 (hCmono (hi01.trans hi12)) (Finset.card_singleton _)
        (fun a ha b hb hne _ ↦ hne (by simp_all))
        (fun a ha ↦ by rw [Finset.mem_singleton.mp ha]; exact ⟨hCmono hi01, hCmono hi12⟩)
        (fun a ha ↦ by rw [Finset.mem_singleton.mp ha]; exact (Finset.mem_filter.mp h1mem).2)
    rcases (by omega : 3 ≤ T0.card ∨ 3 ≤ T1.card) with h | h
    · exact Or.inl (extract false h)
    · exact Or.inr (extract true h)
  · let χ : Finset (Fin 3) → Bool := fun Z ↦ decide (1 < Z.card)
    rcases isPosetRamsey2_iff.mp (hRam.mono (Nat.lt_succ_iff.mp hM)) χ with
        ⟨f, hf⟩ | ⟨f, hf⟩ <;>
      have h1 := Finset.card_lt_card (f.lt_iff_lt.mpr (DiamondPoset.bot_lt_mid (0 : Fin 1))) <;>
      have h2 := Finset.card_lt_card (f.lt_iff_lt.mpr (DiamondPoset.mid_lt_top (0 : Fin 1)))
    · have htop : (f .top).card ≤ 1 := by simpa [χ] using hf .top
      omega
    · have hbot : 1 < (f .bot).card := by simpa [χ] using hf .bot
      have htop : (f .top).card ≤ 3 := by simpa using Finset.card_le_univ (f .top)
      omega

/-- Diagonal Ramsey evaluation $R_2(D_1) = 4$. -/
theorem posetRamseyDiag_two_diamondPoset_one : posetRamseyDiag 2 (DiamondPoset 1) = 4 := by
  rw [← posetRamsey2_self, posetRamsey2_diamondPoset_one]

/-- Counterexample witnessing that both upper bounds $\alpha(n) + \alpha(2n - 1)$ and
$2\alpha(n) + 2$ fail for $D_1$ at $n = 1$: $\alpha(1) + \alpha(2\cdot 1 - 1) = 0 < 4 = R(D_1, D_1)$
and $2\alpha(1) + 2 = 2 < 4 = R(D_1, D_1)$. -/
theorem counterexample_thm_DnDn_one :
    spernerNumber 1 + spernerNumber (2 * 1 - 1) <
        posetRamsey2 (DiamondPoset 1) (DiamondPoset 1) ∧
      2 * spernerNumber 1 + 2 < posetRamsey2 (DiamondPoset 1) (DiamondPoset 1) := by
  rw [posetRamsey2_diamondPoset_one, spernerNumber_one]; decide

end DiamondOne

/-! ### 3. Theorem 3: Bounds on $R(D_n, D_n)$ -/

section DiamondBounds

/-- Lower bound $2\alpha(n) \le R(D_n, D_n)$ for all $n \in \mathbb{N}$. -/
theorem two_mul_spernerNumber_le_posetRamsey2_diamondPoset (n : ℕ) :
    2 * spernerNumber n ≤ posetRamsey2 (DiamondPoset n) (DiamondPoset n) := by
  rcases Nat.lt_or_ge n 2 with hn | hn
  · rcases n with _ | _ | n <;> simp_all
  · set a := spernerNumber n
    have ha2 : 2 ≤ a := spernerNumber_two ▸ spernerNumber_mono hn
    have hnot : ¬ IsPosetRamsey2 (2 * a - 1) (DiamondPoset n) (DiamondPoset n) := by
      intro hRam
      let χ : Finset (Fin (2 * a - 1)) → Bool := fun Z ↦ decide (a ≤ Z.card)
      rcases isPosetRamsey2_iff.mp hRam χ with hblue | hred
      · obtain ⟨_, t, A, _, ht, _, hAcard, hAanti, hAmid⟩ := diamondPoset_copy_antichain hblue
        have htcard : t.card < a := by simpa [χ] using ht
        exact not_exists_antichain_in_Icc (Finset.empty_subset t) hAcard hAanti
          (fun Z hZ ↦ ⟨Finset.empty_subset _, (hAmid Z hZ).2.1.le⟩) (by simpa)
      · obtain ⟨b, _, A, hb, _, _, hAcard, hAanti, hAmid⟩ := diamondPoset_copy_antichain hred
        have hbcard : a ≤ b.card := by simpa [χ] using hb
        have hlt : (Finset.univ : Finset (Fin (2 * a - 1))).card - b.card < a := by
          rw [Finset.card_univ, Fintype.card_fin]; omega
        exact not_exists_antichain_in_Icc (Finset.subset_univ b) hAcard hAanti
          (fun Z hZ ↦ ⟨(hAmid Z hZ).1.le, Finset.subset_univ _⟩) hlt
    have hlt := lt_posetRamsey2_of_not_isPosetRamsey2 hnot
    omega

/-- Diagonal lower bound $2\alpha(n) \le R_2(D_n)$. -/
theorem two_mul_spernerNumber_le_posetRamseyDiag_diamondPoset (n : ℕ) :
    2 * spernerNumber n ≤ posetRamseyDiag 2 (DiamondPoset n) :=
  posetRamsey2_self (DiamondPoset n) ▸ two_mul_spernerNumber_le_posetRamsey2_diamondPoset n

private lemma spernerNumber_three_ge : 3 ≤ spernerNumber 3 :=
  Nat.succ_le_iff.mpr (lt_spernerNumber_iff.mpr (by decide))

private lemma exists_mono_diamondPoset_of_upper_not_mono {n N : ℕ} (hn : 2 ≤ n)
    (hN : N = spernerNumber n + spernerNumber (2 * n - 1))
    (χ : Finset (Fin N) → Bool)
    (hnot : ∃ Y : Finset (Fin N), Y.card = N - spernerNumber n / 2 ∧ χ Y ≠ χ Finset.univ) :
    HasMonoPosetCopy (DiamondPoset n) χ false ∨ HasMonoPosetCopy (DiamondPoset n) χ true := by
  let a := spernerNumber n
  let b := spernerNumber (2 * n - 1)
  let k := a / 2
  have ha2 : 2 ≤ a := spernerNumber_two ▸ spernerNumber_mono hn
  have hb3 : 3 ≤ b := spernerNumber_three_ge.trans (spernerNumber_mono (by omega))
  have hab : a ≤ b := spernerNumber_le_two_mul_sub_one (by omega)
  have hk1 : 1 ≤ k := Nat.div_pos ha2 (by decide)
  obtain ⟨Y, hYcard, hYcol⟩ := hnot
  by_cases hS' : ∀ Z : Finset (Fin N), Z.card = k → Z ⊆ Y → χ Z = χ ∅
  · have hkle : k < Y.card - (∅ : Finset (Fin N)).card := by
      rw [Finset.card_empty, Nat.sub_zero, hYcard]; change a / 2 < N - a / 2; omega
    have hch : n ≤ (Y.card - (∅ : Finset (Fin N)).card).choose k := by
      have haY : a ≤ Y.card - (∅ : Finset (Fin N)).card := by
        rw [Finset.card_empty, Nat.sub_zero, hYcard]; change a ≤ N - a / 2; omega
      exact (le_choose_spernerNumber n).trans (Nat.choose_le_choose k haY)
    obtain ⟨A, hAcard, hAanti, hAprop⟩ :=
      exists_antichain_in_Icc_layer (Finset.empty_subset Y) hk1 hkle hch
    let topV : Finset (Fin N) := if χ Y = χ ∅ then Y else Finset.univ
    have htopCol : χ topV = χ ∅ := by
      dsimp [topV]; split_ifs <;>
        cases h0 : χ ∅ <;> cases h1 : χ Y <;> cases h2 : χ Finset.univ <;> simp_all
    have hYtop : Y ≤ topV := by by_cases h : χ Y = χ ∅ <;> simp [topV, h, Finset.subset_univ]
    have hcopy : HasMonoPosetCopy (DiamondPoset n) χ (χ ∅) := by
      refine hasMonoPosetCopy_diamondPoset rfl htopCol ?_ hAcard hAanti (fun Z hZ ↦ ?_)
        (fun Z hZ ↦ hS' Z (by simpa using (hAprop Z hZ).1) (hAprop Z hZ).2.2.le)
      · exact lt_of_lt_of_le ((Finset.empty_subset Y).lt_of_ne fun heq ↦ by
          have := congrArg Finset.card heq; simp only [Finset.card_empty] at this; omega) hYtop
      · exact ⟨(hAprop Z hZ).2.1, lt_of_lt_of_le (hAprop Z hZ).2.2 hYtop⟩
    cases h0 : χ ∅ <;> [exact Or.inl (h0 ▸ hcopy); exact Or.inr (h0 ▸ hcopy)]
  · push Not at hS'
    obtain ⟨X, hXcard, hXY, hXcol⟩ := hS'
    let d := Y.card - X.card
    have hd : b ≤ d := by
      dsimp [d, b]; rw [hYcard, hXcard]
      change spernerNumber (2 * n - 1) ≤ N - a / 2 - a / 2; omega
    have hd3 : 3 ≤ d := hb3.trans hd
    have hch : 2 * n - 1 ≤ d.choose (d / 2) :=
      (le_choose_spernerNumber (2 * n - 1)).trans (choose_half_mono hd)
    obtain ⟨A, hAcard, hAanti, hAprop⟩ :=
      exists_antichain_in_Icc_layer hXY (Nat.div_pos (by omega : 2 ≤ d) (by decide))
        (by omega) hch
    let A0 := A.filter fun Z ↦ χ Z = false
    let A1 := A.filter fun Z ↦ χ Z = true
    have hsum : A0.card + A1.card = 2 * n - 1 := by
      have hpart := Finset.card_filter_add_card_filter_not (s := A) (p := fun Z ↦ χ Z = false)
      simpa [A0, A1, Bool.eq_true_eq_not_eq_false, hAcard] using hpart
    have finish : ∀ c : Bool, n ≤ (A.filter fun Z ↦ χ Z = c).card →
        HasMonoPosetCopy (DiamondPoset n) χ c := by
      intro c hc
      obtain ⟨A', hA'sub, hA'card⟩ := Finset.exists_subset_card_eq hc
      let botV : Finset (Fin N) := if χ ∅ = c then ∅ else X
      let topV : Finset (Fin N) := if χ Y = c then Y else Finset.univ
      have hbotCol : χ botV = c := by
        dsimp [botV]; split_ifs <;> cases h0 : χ ∅ <;> cases h1 : χ X <;> cases c <;> simp_all
      have htopCol : χ topV = c := by
        dsimp [topV]; split_ifs <;>
          cases h0 : χ Y <;> cases h1 : χ Finset.univ <;> cases c <;> simp_all
      have hbotX : botV ≤ X := by by_cases h : χ ∅ = c <;> simp [botV, h, Finset.empty_subset]
      have hYtop : Y ≤ topV := by by_cases h : χ Y = c <;> simp [topV, h, Finset.subset_univ]
      have hmid : ∀ Z ∈ A', botV < Z ∧ Z < topV := fun Z hZ ↦
        have hZA := Finset.mem_of_mem_filter Z (hA'sub hZ)
        ⟨lt_of_le_of_lt hbotX (hAprop Z hZA).2.1, lt_of_lt_of_le (hAprop Z hZA).2.2 hYtop⟩
      obtain ⟨Z₀, hZ₀⟩ := Finset.card_pos.mp (by omega : 0 < A'.card)
      exact hasMonoPosetCopy_diamondPoset hbotCol htopCol
        ((hmid Z₀ hZ₀).1.trans (hmid Z₀ hZ₀).2) hA'card
        (hAanti.subset (hA'sub.trans (Finset.filter_subset _ _))) hmid
        fun Z hZ ↦ (Finset.mem_filter.mp (hA'sub hZ)).2
    rcases (by omega : n ≤ A0.card ∨ n ≤ A1.card) with h | h
    · exact Or.inl (finish false h)
    · exact Or.inr (finish true h)

/-- Upper bound $R(D_n, D_n) \le \alpha(n) + \alpha(2n - 1)$ for $n \ge 2$. -/
theorem posetRamsey2_diamondPoset_le_spernerNumber_add {n : ℕ} (hn : 2 ≤ n) :
    posetRamsey2 (DiamondPoset n) (DiamondPoset n) ≤
      spernerNumber n + spernerNumber (2 * n - 1) := by
  refine posetRamsey2_le_iff.mpr (isPosetRamsey2_iff.mpr fun χ ↦ ?_)
  let a := spernerNumber n
  let b := spernerNumber (2 * n - 1)
  let N := a + b
  let k := a / 2
  have ha2 : 2 ≤ a := spernerNumber_two ▸ spernerNumber_mono hn
  have hb3 : 3 ≤ b := spernerNumber_three_ge.trans (spernerNumber_mono (by omega))
  have hab : a ≤ b := spernerNumber_le_two_mul_sub_one (by omega)
  have hk1 : 1 ≤ k := Nat.div_pos ha2 (by decide)
  by_cases hT : ∃ Y : Finset (Fin N), Y.card = N - k ∧ χ Y ≠ χ Finset.univ
  · exact exists_mono_diamondPoset_of_upper_not_mono hn rfl χ hT
  · by_cases hS : ∃ X : Finset (Fin N), X.card = k ∧ χ X ≠ χ ∅
    · obtain ⟨X, hXcard, hXcol⟩ := hS
      let χ' : Finset (Fin N) → Bool := fun Z ↦ χ Zᶜ
      have hT' : ∃ Y : Finset (Fin N), Y.card = N - k ∧ χ' Y ≠ χ' Finset.univ :=
        ⟨Xᶜ, by rw [Finset.card_compl, Fintype.card_fin, hXcard], by simpa [χ'] using hXcol⟩
      rcases exists_mono_diamondPoset_of_upper_not_mono hn rfl χ' hT' with h | h
      · exact Or.inl (hasMonoPosetCopy_diamondPoset_compl h)
      · exact Or.inr (hasMonoPosetCopy_diamondPoset_compl h)
    · push Not at hT hS
      have fromTop : ∀ T : Finset (Fin N), a ≤ T.card → χ T = χ ∅ →
          HasMonoPosetCopy (DiamondPoset n) χ false ∨
            HasMonoPosetCopy (DiamondPoset n) χ true := by
        intro T hTcard hTcol
        have hkT : k < T.card - (∅ : Finset (Fin N)).card := by
          rw [Finset.card_empty, Nat.sub_zero]; omega
        have hch : n ≤ (T.card - (∅ : Finset (Fin N)).card).choose k := by
          rw [Finset.card_empty, Nat.sub_zero]
          exact (le_choose_spernerNumber n).trans (Nat.choose_le_choose k hTcard)
        obtain ⟨A, hAcard, hAanti, hAprop⟩ :=
          exists_antichain_in_Icc_layer (Finset.empty_subset T) hk1 hkT hch
        obtain ⟨Z₀, hZ₀⟩ := Finset.card_pos.mp (by omega : 0 < A.card)
        have hcopy : HasMonoPosetCopy (DiamondPoset n) χ (χ ∅) :=
          hasMonoPosetCopy_diamondPoset rfl hTcol ((hAprop Z₀ hZ₀).2.1.trans (hAprop Z₀ hZ₀).2.2)
            hAcard hAanti (fun Z hZ ↦ (hAprop Z hZ).2)
            (fun Z hZ ↦ hS Z (by simpa using (hAprop Z hZ).1))
        cases h0 : χ ∅ <;> [exact Or.inl (h0 ▸ hcopy); exact Or.inr (h0 ▸ hcopy)]
      by_cases h01 : χ ∅ = χ Finset.univ
      · exact fromTop Finset.univ (by rw [Finset.card_univ, Fintype.card_fin]; omega) h01.symm
      · let X : Finset (Fin N) := Finset.univ.map (Fin.castLEEmb (by omega : a ≤ N))
        have hXcard : X.card = a := by simp [X]
        by_cases hX0 : χ X = χ ∅
        · exact fromTop X (by omega) hX0
        · have hX1 : χ X = χ Finset.univ := by
            cases hx : χ X <;> cases h0 : χ ∅ <;> cases h1 : χ Finset.univ <;> simp_all
          have hd : (Finset.univ : Finset (Fin N)).card - X.card = b := by
            rw [Finset.card_univ, Fintype.card_fin, hXcard]; omega
          have hch : n ≤ ((Finset.univ : Finset (Fin N)).card - X.card).choose (b - k) := by
            rw [hd, Nat.choose_symm (by omega : k ≤ b)]
            exact (le_choose_spernerNumber n).trans (Nat.choose_le_choose k hab)
          obtain ⟨A, hAcard, hAanti, hAprop⟩ :=
            exists_antichain_in_Icc_layer (Finset.subset_univ X) (by omega)
              (by rw [hd]; omega) hch
          obtain ⟨Z₀, hZ₀⟩ := Finset.card_pos.mp (by omega : 0 < A.card)
          have hcopy : HasMonoPosetCopy (DiamondPoset n) χ (χ Finset.univ) := by
            refine hasMonoPosetCopy_diamondPoset hX1 rfl
              ((hAprop Z₀ hZ₀).2.1.trans (hAprop Z₀ hZ₀).2.2) hAcard hAanti
              (fun Z hZ ↦ (hAprop Z hZ).2) fun Z hZ ↦ hT Z ?_
            have hZc := (hAprop Z hZ).1; rw [hXcard] at hZc; omega
          cases h1 : χ Finset.univ <;> [exact Or.inl (h1 ▸ hcopy); exact Or.inr (h1 ▸ hcopy)]

/-- Diagonal variant: $R_2(D_n) \le \alpha(n) + \alpha(2n - 1)$ for $n \ge 2$. -/
theorem posetRamseyDiag_diamondPoset_le_spernerNumber_add {n : ℕ} (hn : 2 ≤ n) :
    posetRamseyDiag 2 (DiamondPoset n) ≤ spernerNumber n + spernerNumber (2 * n - 1) :=
  posetRamsey2_self (DiamondPoset n) ▸ posetRamsey2_diamondPoset_le_spernerNumber_add hn

/-- Upper bound $R(D_n, D_n) \le 2\alpha(n) + 2$ for $n \ge 2$. -/
theorem posetRamsey2_diamondPoset_le_two_mul_add_two {n : ℕ} (hn : 2 ≤ n) :
    posetRamsey2 (DiamondPoset n) (DiamondPoset n) ≤ 2 * spernerNumber n + 2 := by
  have h1 := posetRamsey2_diamondPoset_le_spernerNumber_add hn
  have h2 := spernerNumber_two_mul_sub_one_le n; omega

/-- Diagonal variant: $R_2(D_n) \le 2\alpha(n) + 2$ for $n \ge 2$. -/
theorem posetRamseyDiag_diamondPoset_le_two_mul_add_two {n : ℕ} (hn : 2 ≤ n) :
    posetRamseyDiag 2 (DiamondPoset n) ≤ 2 * spernerNumber n + 2 :=
  posetRamsey2_self (DiamondPoset n) ▸ posetRamsey2_diamondPoset_le_two_mul_add_two hn

/-- Sharpened bound $R(D_n, D_n) \le 2\alpha(n) + 1$ when $\alpha(2n - 1) \le \alpha(n) + 1$ and
$n \ge 2$. -/
theorem posetRamsey2_diamondPoset_le_two_mul_add_one {n : ℕ} (hn : 2 ≤ n)
    (h : spernerNumber (2 * n - 1) ≤ spernerNumber n + 1) :
    posetRamsey2 (DiamondPoset n) (DiamondPoset n) ≤ 2 * spernerNumber n + 1 :=
  (posetRamsey2_diamondPoset_le_spernerNumber_add hn).trans (by omega)

/-- Diagonal variant of the sharpened $2\alpha(n) + 1$ bound. -/
theorem posetRamseyDiag_diamondPoset_le_two_mul_add_one {n : ℕ} (hn : 2 ≤ n)
    (h : spernerNumber (2 * n - 1) ≤ spernerNumber n + 1) :
    posetRamseyDiag 2 (DiamondPoset n) ≤ 2 * spernerNumber n + 1 :=
  posetRamsey2_self (DiamondPoset n) ▸ posetRamsey2_diamondPoset_le_two_mul_add_one hn h

end DiamondBounds

/-! ### 4. Asymptotics of $\alpha(n)$ and $R(D_n, D_n)$ -/

section DiamondAsymptotics

private lemma logb_two_le_spernerNumber {n : ℕ} (hn : 1 ≤ n) :
    Real.logb 2 (n : ℝ) ≤ (spernerNumber n : ℝ) := by
  set a := spernerNumber n
  have hle : n ≤ 2 ^ a := by
    calc n ≤ a.choose (a / 2) := le_choose_spernerNumber n
      _ ≤ ∑ k ∈ Finset.range (a + 1), a.choose k :=
          Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
            (Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_self a 2)))
      _ = 2 ^ a := Nat.sum_range_choose a
  have hlog : Real.log (n : ℝ) ≤ Real.log ((2 : ℝ) ^ a) :=
    Real.log_le_log (Nat.cast_pos.mpr hn) (by exact_mod_cast hle)
  rw [Real.logb, div_le_iff₀ (Real.log_pos (by norm_num))]
  simpa [Real.log_pow] using hlog

private lemma tendsto_spernerNumber_div_logb :
    Filter.Tendsto (fun n : ℕ ↦ (spernerNumber n : ℝ) / Real.logb 2 (n : ℝ))
      Filter.atTop (𝓝 1) := by
  rw [Metric.tendsto_atTop]
  intro δ hδ
  let ε : ℝ := δ / (2 * (1 + δ))
  have hε_pos : 0 < ε := by positivity
  have hε_lt : ε < 1 := by dsimp [ε]; rw [div_lt_one (by positivity)]; linarith
  have h1mε_pos : 0 < 1 - ε := sub_pos.mpr hε_lt
  have hinv_le : 1 / (1 - ε) ≤ 1 + δ / 2 := by
    rw [div_le_iff₀ h1mε_pos]; dsimp [ε]; have hpos : 0 < 1 + δ := by linarith
    field_simp; nlinarith
  let C : ℝ := 1 + (-1 - Real.log (ε * Real.log 2)) / Real.log 2
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have htend : Filter.Tendsto (fun n : ℕ ↦ Real.logb 2 (n : ℝ)) Filter.atTop Filter.atTop := by
    simp only [Real.logb]
    exact (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).atTop_div_const hlog2_pos
  have hC_tend : Filter.Tendsto
      (fun n : ℕ ↦ (C / (1 - ε)) / Real.logb 2 (n : ℝ)) Filter.atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop htend
  rw [Metric.tendsto_atTop] at hC_tend
  obtain ⟨N₀, hN₀⟩ := hC_tend (δ / 2) (by positivity)
  refine ⟨max 2 N₀, fun n hn ↦ ?_⟩
  have hn2 : 2 ≤ n := (le_max_left _ _).trans hn
  have hnN₀ : N₀ ≤ n := (le_max_right _ _).trans hn
  have hlogb_pos : 0 < Real.logb 2 (n : ℝ) := by
    rw [Real.logb]; exact div_pos (Real.log_pos (by exact_mod_cast hn2)) hlog2_pos
  have hlow : 1 ≤ (spernerNumber n : ℝ) / Real.logb 2 (n : ℝ) :=
    (one_le_div hlogb_pos).mpr (logb_two_le_spernerNumber (by omega))
  set a := spernerNumber n
  have ha2 : 2 ≤ a := spernerNumber_two ▸ spernerNumber_mono hn2
  have ha_sub : (a - 1).choose ((a - 1) / 2) < n :=
    lt_spernerNumber_iff.mp (by omega : a - 1 < a)
  have hpow : 2 ^ (a - 1) ≤ a * n := by
    have hlym := Finset.two_pow_le_succ_mul_choose_half (a - 1)
    rw [Nat.sub_add_cancel (by omega)] at hlym
    exact hlym.trans (Nat.mul_le_mul_left a ha_sub.le)
  have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (by omega : 0 < a)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hlog_pow : ((a : ℝ) - 1) * Real.log 2 ≤ Real.log (a : ℝ) + Real.log (n : ℝ) := by
    have h1 := Real.log_le_log (by positivity)
      (by exact_mod_cast hpow : (2 : ℝ) ^ (a - 1) ≤ a * n)
    rwa [Real.log_pow, Real.log_mul ha_pos.ne' hn_pos.ne', Nat.cast_sub (by omega : 1 ≤ a),
      Nat.cast_one] at h1
  have hlog_a :
      Real.log (a : ℝ) ≤ (ε * Real.log 2) * (a : ℝ) - 1 - Real.log (ε * Real.log 2) := by
    have hle := Real.log_le_sub_one_of_pos (by positivity : 0 < (ε * Real.log 2) * (a : ℝ))
    rw [Real.log_mul (mul_pos hε_pos hlog2_pos).ne' ha_pos.ne'] at hle; linarith
  have hdiv : (a : ℝ) - 1 ≤ ε * (a : ℝ) + (-1 - Real.log (ε * Real.log 2)) / Real.log 2 +
      Real.logb 2 (n : ℝ) := by
    have hdiv' := div_le_div_of_nonneg_right
      (by linarith : ((a : ℝ) - 1) * Real.log 2 ≤
        (ε * Real.log 2) * (a : ℝ) + (-1 - Real.log (ε * Real.log 2)) + Real.log (n : ℝ))
      hlog2_pos.le
    rw [mul_div_cancel_right₀ _ hlog2_pos.ne', add_div, add_div, mul_assoc,
      mul_comm (Real.log 2) (a : ℝ), ← mul_assoc, mul_div_cancel_right₀ _ hlog2_pos.ne'] at hdiv'
    simpa [Real.logb] using hdiv'
  have hup_a : (a : ℝ) ≤ (1 / (1 - ε)) * Real.logb 2 (n : ℝ) + C / (1 - ε) := by
    have hdiv' := div_le_div_of_nonneg_right
      (by dsimp [C]; linarith : (1 - ε) * (a : ℝ) ≤ Real.logb 2 (n : ℝ) + C) h1mε_pos.le
    rw [mul_comm, mul_div_cancel_right₀ _ h1mε_pos.ne'] at hdiv'
    linarith [show (Real.logb 2 (n : ℝ) + C) / (1 - ε) =
      (1 / (1 - ε)) * Real.logb 2 (n : ℝ) + C / (1 - ε) by ring]
  have hup_ratio : (a : ℝ) / Real.logb 2 (n : ℝ) ≤
      (1 / (1 - ε)) + (C / (1 - ε)) / Real.logb 2 (n : ℝ) := by
    have hdiv' := div_le_div_of_nonneg_right hup_a hlogb_pos.le
    rw [add_div, mul_comm, mul_div_cancel_left₀ _ hlogb_pos.ne'] at hdiv'; exact hdiv'
  have hC_lt : (C / (1 - ε)) / Real.logb 2 (n : ℝ) < δ / 2 := by
    have hdist := hN₀ n hnN₀; rw [Real.dist_eq, sub_zero] at hdist
    exact (le_abs_self _).trans_lt hdist
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hlow)]; linarith

/-- Asymptotic formula $\alpha(n) = (1 + o(1)) \log_2 n$. -/
theorem spernerNumber_isEquivalent :
    Asymptotics.IsEquivalent Filter.atTop (fun n : ℕ ↦ (spernerNumber n : ℝ))
      (fun n : ℕ ↦ Real.logb 2 (n : ℝ)) :=
  Asymptotics.isEquivalent_of_tendsto_one tendsto_spernerNumber_div_logb

/-- Asymptotic formula $R(D_n, D_n) = (2 + o(1)) \log_2 n$. -/
theorem posetRamsey2_diamondPoset_isEquivalent :
    Asymptotics.IsEquivalent Filter.atTop
      (fun n : ℕ ↦ (posetRamsey2 (DiamondPoset n) (DiamondPoset n) : ℝ))
      (fun n : ℕ ↦ 2 * Real.logb 2 (n : ℝ)) := by
  refine Asymptotics.isEquivalent_of_tendsto_one ?_
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have htend : Filter.Tendsto (fun n : ℕ ↦ Real.logb 2 (n : ℝ)) Filter.atTop Filter.atTop := by
    simp only [Real.logb]
    exact (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).atTop_div_const hlog2_pos
  have hupper_tend : Filter.Tendsto
      (fun n : ℕ ↦ (spernerNumber n : ℝ) / Real.logb 2 (n : ℝ) + 1 / Real.logb 2 (n : ℝ))
      Filter.atTop (𝓝 1) := by
    simpa [one_div] using
      tendsto_spernerNumber_div_logb.add ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop htend)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_spernerNumber_div_logb hupper_tend ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop 2] with n _
    have hlogb_nonneg : 0 ≤ Real.logb 2 (n : ℝ) :=
      div_nonneg (Real.log_nonneg (by norm_cast; omega)) hlog2_pos.le
    have hlb : (2 * spernerNumber n : ℝ) ≤
        (posetRamsey2 (DiamondPoset n) (DiamondPoset n) : ℝ) := by
      exact_mod_cast two_mul_spernerNumber_le_posetRamsey2_diamondPoset n
    calc (spernerNumber n : ℝ) / Real.logb 2 (n : ℝ)
        = (2 * (spernerNumber n : ℝ)) / (2 * Real.logb 2 (n : ℝ)) := by
          rw [mul_div_mul_left _ _ two_ne_zero]
      _ ≤ _ := div_le_div_of_nonneg_right hlb (by positivity)
  · filter_upwards [Filter.eventually_ge_atTop 2] with n hn
    have hlogb_nonneg : 0 ≤ Real.logb 2 (n : ℝ) :=
      div_nonneg (Real.log_nonneg (by norm_cast; omega)) hlog2_pos.le
    have hub : (posetRamsey2 (DiamondPoset n) (DiamondPoset n) : ℝ) ≤
        2 * (spernerNumber n : ℝ) + 2 := by
      exact_mod_cast posetRamsey2_diamondPoset_le_two_mul_add_two hn
    calc (posetRamsey2 (DiamondPoset n) (DiamondPoset n) : ℝ) / (2 * Real.logb 2 (n : ℝ))
        ≤ (2 * (spernerNumber n : ℝ) + 2) / (2 * Real.logb 2 (n : ℝ)) :=
          div_le_div_of_nonneg_right hub (by positivity)
      _ = _ := by
          rw [add_div, mul_div_mul_left _ _ two_ne_zero,
            show (2 : ℝ) / (2 * Real.logb 2 (n : ℝ)) = 1 / Real.logb 2 (n : ℝ) by ring]

/-- Diagonal variant of the asymptotic formula $R_2(D_n) = (2 + o(1)) \log_2 n$. -/
theorem posetRamseyDiag_diamondPoset_isEquivalent :
    Asymptotics.IsEquivalent Filter.atTop
      (fun n : ℕ ↦ (posetRamseyDiag 2 (DiamondPoset n) : ℝ))
      (fun n : ℕ ↦ 2 * Real.logb 2 (n : ℝ)) := by
  simpa only [posetRamsey2_self] using posetRamsey2_diamondPoset_isEquivalent

end DiamondAsymptotics

/-! ### 5. Theorem 4: Bounds on $R(V_n, V_n)$ and $n = 1, 2$ Witnesses -/

section ForkBounds

/-- Exact evaluation $R(V_1, V_1) = 2$ for the $2$-element fork `CoFanPoset 1`. -/
theorem posetRamsey2_coFanPoset_one_eq_two :
    posetRamsey2 (CoFanPoset 1) (CoFanPoset 1) = 2 :=
  Order.posetRamsey2_coFanPoset_one

/-- Degeneracy of the fork extremal parameters at $n = 1$: $\beta(N, 1) = 0$ for every $N$, the
defining set $\{N \ge \alpha(1) : N - \beta(N, 1) < \alpha(1)\}$ is empty, and
`forkThreshold 1 = 0`. -/
theorem counterexample_fork_one :
    (∀ N : ℕ, forkBeta N 1 = 0) ∧
      {N : ℕ | spernerNumber 1 ≤ N ∧ N - forkBeta N 1 < spernerNumber 1} = ∅ ∧
      forkThreshold 1 = 0 := by
  refine ⟨forkBeta_one_right, by ext N; simp, forkThreshold_one⟩

/-- Lower bound $N^*(n) + 1 \le R(V_n, V_n)$ for $n \ge 2$. -/
theorem forkThreshold_add_one_le_posetRamsey2_coFanPoset {n : ℕ} (hn : 2 ≤ n) :
    forkThreshold n + 1 ≤ posetRamsey2 (CoFanPoset n) (CoFanPoset n) := by
  set Nstar := forkThreshold n
  set βstar := forkBeta Nstar n
  have hnot : ¬ IsPosetRamsey2 Nstar (CoFanPoset n) (CoFanPoset n) := by
    intro hRam
    let χ : Finset (Fin Nstar) → Bool := fun Z ↦ decide (βstar ≤ Z.card)
    rcases isPosetRamsey2_iff.mp hRam χ with hblue | hred
    · obtain ⟨_, A, _, hAcard, hAanti, hAle⟩ := coFanPoset_copy_antichain hblue
      have hlym : ∑ s ∈ A, ((Fintype.card (Fin Nstar)).choose s.card : ℝ)⁻¹ ≤ 1 :=
        Finset.lubell_yamamoto_meshalkin_inequality_sum_inv_choose hAanti
      rw [Fintype.card_fin] at hlym
      have hterm : ∀ s ∈ A, (n : ℝ)⁻¹ < ((Nstar.choose s.card : ℝ))⁻¹ := fun s hs ↦ by
        have hltβ : s.card < βstar := by simpa [χ] using (hAle s hs).2
        have hch_lt : Nstar.choose s.card < n := choose_lt_of_lt_forkBeta hltβ
        have hch_pos : 0 < Nstar.choose s.card :=
          Nat.choose_pos (by simpa using s.card_le_univ)
        exact inv_strictAnti₀ (by exact_mod_cast hch_pos) (by exact_mod_cast hch_lt)
      have hsum_lt : ∑ _s ∈ A, (n : ℝ)⁻¹ < ∑ s ∈ A, ((Nstar.choose s.card : ℝ))⁻¹ :=
        Finset.sum_lt_sum (fun s hs ↦ (hterm s hs).le)
          (let ⟨s, hs⟩ := Finset.card_pos.mp (by omega); ⟨s, hs, hterm s hs⟩)
      have hsum_one : ∑ _s ∈ A, (n : ℝ)⁻¹ = (1 : ℝ) := by
        rw [Finset.sum_const, hAcard, nsmul_eq_mul, mul_inv_cancel₀ (by norm_cast; omega)]
      linarith
    · obtain ⟨X, A, hXcol, hAcard, hAanti, hAle⟩ := coFanPoset_copy_antichain hred
      have hX : βstar ≤ X.card := by simpa [χ] using hXcol
      have hlt : (Finset.univ : Finset (Fin Nstar)).card - X.card < spernerNumber n := by
        rw [Finset.card_univ, Fintype.card_fin]
        exact lt_of_le_of_lt (Nat.sub_le_sub_left hX Nstar) (forkThreshold_sub_forkBeta_lt hn)
      exact not_exists_antichain_in_Icc (Finset.subset_univ X) hAcard hAanti
        (fun Z hZ ↦ ⟨(hAle Z hZ).1.le, Finset.subset_univ _⟩) hlt
  exact lt_posetRamsey2_of_not_isPosetRamsey2 hnot

/-- Diagonal variant: $N^*(n) + 1 \le R_2(V_n)$ for $n \ge 2$. -/
theorem forkThreshold_add_one_le_posetRamseyDiag_coFanPoset {n : ℕ} (hn : 2 ≤ n) :
    forkThreshold n + 1 ≤ posetRamseyDiag 2 (CoFanPoset n) :=
  posetRamsey2_self (CoFanPoset n) ▸ forkThreshold_add_one_le_posetRamsey2_coFanPoset hn

private lemma isPosetRamsey2_coFanPoset_of_le_sub_forkBeta {n Nplus : ℕ} (hn : 2 ≤ n)
    (hN : spernerNumber n ≤ Nplus)
    (hsub : spernerNumber (2 * n - 1) ≤ Nplus - forkBeta Nplus n) :
    IsPosetRamsey2 Nplus (CoFanPoset n) (CoFanPoset n) := by
  rw [isPosetRamsey2_iff]
  intro χ
  let βplus := forkBeta Nplus n
  have hβ1 : 1 ≤ βplus := one_le_forkBeta hn hN
  let c0 := χ ∅
  by_cases hL : ∀ Z : Finset (Fin Nplus), Z.card = βplus → χ Z = c0
  · have hpow : ((Finset.univ : Finset (Fin Nplus)).powersetCard βplus).card =
        Nplus.choose βplus := by rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    obtain ⟨A, hAsub, hAcard⟩ := Finset.exists_subset_card_eq (hpow.symm ▸ le_choose_forkBeta hN)
    have hAanti : IsAntichain (· ≤ ·) (A : Set (Finset (Fin Nplus))) := fun u hu v hv huv hle ↦
      huv (Finset.eq_of_subset_of_card_le hle
        ((Finset.mem_powersetCard.mp (hAsub hv)).2.trans_le
          (Finset.mem_powersetCard.mp (hAsub hu)).2.ge))
    have hlt : ∀ Z ∈ A, (∅ : Finset (Fin Nplus)) < Z := fun Z hZ ↦
      (Finset.empty_subset Z).lt_of_ne fun heq ↦ by
        have := congrArg Finset.card heq
        have hZc := (Finset.mem_powersetCard.mp (hAsub hZ)).2
        simp only [Finset.card_empty] at this; omega
    have hcopy : HasMonoPosetCopy (CoFanPoset n) χ c0 :=
      hasMonoPosetCopy_coFanPoset rfl hAcard hAanti hlt fun Z hZ ↦
        hL Z (Finset.mem_powersetCard.mp (hAsub hZ)).2
    cases h0 : c0 <;> [exact Or.inl (h0 ▸ hcopy); exact Or.inr (h0 ▸ hcopy)]
  · push Not at hL
    obtain ⟨X, hXcard, hXcol⟩ := hL
    have hb3 : 3 ≤ spernerNumber (2 * n - 1) :=
      spernerNumber_three_ge.trans (spernerNumber_mono (by omega))
    let d := (Finset.univ : Finset (Fin Nplus)).card - X.card
    have hd : spernerNumber (2 * n - 1) ≤ d := by
      dsimp [d]; rw [Fintype.card_fin, hXcard]; exact hsub
    have hd3 : 3 ≤ d := hb3.trans hd
    have hch : 2 * n - 1 ≤ d.choose (d / 2) :=
      (le_choose_spernerNumber (2 * n - 1)).trans (choose_half_mono hd)
    obtain ⟨A, hAcard, hAanti, hAprop⟩ :=
      exists_antichain_in_Icc_layer (Finset.subset_univ X) (Nat.div_pos (by omega : 2 ≤ d)
        (by decide)) (by omega) hch
    let A0 := A.filter fun Z ↦ χ Z = c0
    let A1 := A.filter fun Z ↦ χ Z = !c0
    have hsum : A0.card + A1.card = 2 * n - 1 := by
      have hneq : ∀ Z, (¬ χ Z = c0) ↔ χ Z = !c0 := fun Z ↦ by cases χ Z <;> cases c0 <;> simp
      simpa [A0, A1, hneq, hAcard] using
        Finset.card_filter_add_card_filter_not (s := A) (p := fun Z ↦ χ Z = c0)
    have finish : ∀ c : Bool, ∀ b : Finset (Fin Nplus), χ b = c → (∀ Z ∈ A, b < Z) →
        n ≤ (A.filter fun Z ↦ χ Z = c).card →
        HasMonoPosetCopy (CoFanPoset n) χ false ∨
          HasMonoPosetCopy (CoFanPoset n) χ true := by
      intro c b hb hlt hc
      obtain ⟨A', hA'sub, hA'card⟩ := Finset.exists_subset_card_eq hc
      have hcopy : HasMonoPosetCopy (CoFanPoset n) χ c :=
        hasMonoPosetCopy_coFanPoset hb hA'card
          (hAanti.subset (hA'sub.trans (Finset.filter_subset _ _)))
          (fun Z hZ ↦ hlt Z (Finset.mem_of_mem_filter Z (hA'sub hZ)))
          fun Z hZ ↦ (Finset.mem_filter.mp (hA'sub hZ)).2
      cases c <;> [exact Or.inl hcopy; exact Or.inr hcopy]
    rcases (by omega : n ≤ A0.card ∨ n ≤ A1.card) with h | h
    · exact finish c0 ∅ rfl
        (fun Z hZ ↦ lt_of_le_of_lt (Finset.empty_subset X) (hAprop Z hZ).2.1) h
    · have hXnot : χ X = !c0 := by cases hx : χ X <;> cases hc : c0 <;> simp_all
      exact finish (!c0) X hXnot (fun Z hZ ↦ (hAprop Z hZ).2.1) h

/-- Upper bound $R(V_n, V_n) \le N_+(n)$ for $n \ge 2$. -/
theorem posetRamsey2_coFanPoset_le_forkUpperThreshold {n : ℕ} (hn : 2 ≤ n) :
    posetRamsey2 (CoFanPoset n) (CoFanPoset n) ≤ forkUpperThreshold n :=
  posetRamsey2_le_iff.mpr (isPosetRamsey2_coFanPoset_of_le_sub_forkBeta hn
    (forkUpperThreshold_spec n).1 (forkUpperThreshold_spec n).2)

/-- Diagonal variant: $R_2(V_n) \le N_+(n)$ for $n \ge 2$. -/
theorem posetRamseyDiag_coFanPoset_le_forkUpperThreshold {n : ℕ} (hn : 2 ≤ n) :
    posetRamseyDiag 2 (CoFanPoset n) ≤ forkUpperThreshold n :=
  posetRamsey2_self (CoFanPoset n) ▸ posetRamsey2_coFanPoset_le_forkUpperThreshold hn

private lemma forkUpperThreshold_le_forkThreshold_add_of_le {n k : ℕ} (hn : 2 ≤ n) (hk : 1 ≤ k)
    (h : spernerNumber (2 * n - 1) ≤ spernerNumber n + (k - 1)) :
    forkUpperThreshold n ≤ forkThreshold n + k := by
  set Nstar := forkThreshold n
  have hα : spernerNumber n ≤ Nstar + 1 :=
    (spernerNumber_le_forkThreshold hn).trans (Nat.le_add_right _ 1)
  have hsub1 : spernerNumber n ≤ Nstar + 1 - forkBeta (Nstar + 1) n :=
    spernerNumber_le_sub_forkBeta_of_forkThreshold_lt hn (Nat.lt_succ_self Nstar)
  have hβ1 : forkBeta (Nstar + 1) n ≤ Nstar + 1 :=
    (forkBeta_le_spernerNumber_div_two hα).trans ((Nat.div_le_self _ 2).trans hα)
  have hanti : forkBeta (Nstar + k) n ≤ forkBeta (Nstar + 1) n :=
    forkBeta_anti_left hα (by omega)
  exact forkUpperThreshold_le (hα.trans (by omega)) (by omega)

/-- Threshold comparison $N_+(n) \le N^*(n) + 3$ for $n \ge 2$. -/
theorem forkUpperThreshold_le_forkThreshold_add_three {n : ℕ} (hn : 2 ≤ n) :
    forkUpperThreshold n ≤ forkThreshold n + 3 :=
  forkUpperThreshold_le_forkThreshold_add_of_le hn (by decide)
    (spernerNumber_two_mul_sub_one_le n)

/-- Sharpened threshold comparison $N_+(n) \le N^*(n) + 2$ when $\alpha(2n - 1) \le \alpha(n) + 1$
and $n \ge 2$. -/
theorem forkUpperThreshold_le_forkThreshold_add_two {n : ℕ} (hn : 2 ≤ n)
    (h : spernerNumber (2 * n - 1) ≤ spernerNumber n + 1) :
    forkUpperThreshold n ≤ forkThreshold n + 2 :=
  forkUpperThreshold_le_forkThreshold_add_of_le hn (by decide) h

/-- Upper bound $R(V_n, V_n) \le N^*(n) + 3$ for $n \ge 2$. -/
theorem posetRamsey2_coFanPoset_le_forkThreshold_add_three {n : ℕ} (hn : 2 ≤ n) :
    posetRamsey2 (CoFanPoset n) (CoFanPoset n) ≤ forkThreshold n + 3 :=
  (posetRamsey2_coFanPoset_le_forkUpperThreshold hn).trans
    (forkUpperThreshold_le_forkThreshold_add_three hn)

/-- Diagonal variant: $R_2(V_n) \le N^*(n) + 3$ for $n \ge 2$. -/
theorem posetRamseyDiag_coFanPoset_le_forkThreshold_add_three {n : ℕ} (hn : 2 ≤ n) :
    posetRamseyDiag 2 (CoFanPoset n) ≤ forkThreshold n + 3 :=
  posetRamsey2_self (CoFanPoset n) ▸ posetRamsey2_coFanPoset_le_forkThreshold_add_three hn

/-- Sharpened bound $R(V_n, V_n) \le N^*(n) + 2$ when $\alpha(2n - 1) \le \alpha(n) + 1$ and
$n \ge 2$. -/
theorem posetRamsey2_coFanPoset_le_forkThreshold_add_two {n : ℕ} (hn : 2 ≤ n)
    (h : spernerNumber (2 * n - 1) ≤ spernerNumber n + 1) :
    posetRamsey2 (CoFanPoset n) (CoFanPoset n) ≤ forkThreshold n + 2 :=
  (posetRamsey2_coFanPoset_le_forkUpperThreshold hn).trans
    (forkUpperThreshold_le_forkThreshold_add_two hn h)

/-- Diagonal variant of the sharpened $N^*(n) + 2$ bound. -/
theorem posetRamseyDiag_coFanPoset_le_forkThreshold_add_two {n : ℕ} (hn : 2 ≤ n)
    (h : spernerNumber (2 * n - 1) ≤ spernerNumber n + 1) :
    posetRamseyDiag 2 (CoFanPoset n) ≤ forkThreshold n + 2 :=
  posetRamsey2_self (CoFanPoset n) ▸ posetRamsey2_coFanPoset_le_forkThreshold_add_two hn h

/-- Exact value $\alpha(3) = 3$. -/
@[simp] theorem spernerNumber_three : spernerNumber 3 = 3 :=
  le_antisymm (spernerNumber_le_iff.mpr (by decide)) spernerNumber_three_ge

/-- Exact value $\beta(2, 2) = 1$. -/
@[simp] theorem forkBeta_two_two : forkBeta 2 2 = 1 :=
  le_antisymm
    ((forkBeta_le_iff (by rw [spernerNumber_two])).mpr ⟨1, le_rfl, by decide⟩)
    (one_le_forkBeta (by decide) (by rw [spernerNumber_two]))

/-- Exact value $N^*(2) = 2$. -/
@[simp] theorem forkThreshold_two : forkThreshold 2 = 2 := by
  have hlow := spernerNumber_le_forkThreshold (n := 2) (by decide)
  have hβ := forkBeta_le_spernerNumber_div_two hlow
  have hsub := forkThreshold_sub_forkBeta_lt (n := 2) (by decide)
  rw [spernerNumber_two] at hlow hβ hsub; omega

/-- Concrete $n = 2$ witness checking $3 \le R(V_2, V_2) \le 5$. -/
theorem three_le_posetRamsey2_coFanPoset_two_le_five :
    3 ≤ posetRamsey2 (CoFanPoset 2) (CoFanPoset 2) ∧
      posetRamsey2 (CoFanPoset 2) (CoFanPoset 2) ≤ 5 := by
  have hlow := forkThreshold_add_one_le_posetRamsey2_coFanPoset (by decide : 2 ≤ 2)
  have hhigh := posetRamsey2_coFanPoset_le_forkThreshold_add_three (by decide : 2 ≤ 2)
  rw [forkThreshold_two] at hlow hhigh; exact ⟨hlow, hhigh⟩

/-- Concrete $n = 2$ witness checking $4 \le R(D_2, D_2) \le 6$. -/
theorem four_le_posetRamsey2_diamondPoset_two_le_six :
    4 ≤ posetRamsey2 (DiamondPoset 2) (DiamondPoset 2) ∧
      posetRamsey2 (DiamondPoset 2) (DiamondPoset 2) ≤ 6 := by
  have hlow := two_mul_spernerNumber_le_posetRamsey2_diamondPoset 2
  have hhigh := posetRamsey2_diamondPoset_le_two_mul_add_two (by decide : 2 ≤ 2)
  rw [spernerNumber_two] at hlow hhigh; exact ⟨hlow, hhigh⟩

end ForkBounds

end Papers.arxiv_2402_13423
