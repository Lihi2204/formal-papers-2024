module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xu Pan, Hao Chen, Hongwei Liu, Shengwei
   Liu, "Optimal Few-GHW Linear Codes and Their Subcode Support Weight Distributions",
   arXiv:2408.10005 (v1), https://arxiv.org/abs/2408.10005. Public domain dedication under CC0
   1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2408_10005/README.md.
-/

public import Papers.arxiv_2408_10005.SimplexComplementGRS

import PaperLib.InformationTheory.Coding.ShortenedMDS
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# Top Subcode Support Weight Distributions and Examples for Simplex Complement GRS Codes

This module formalizes Repaired Corollary 5.2 (`\label{rr3}`(a)–(b)) and Example 5.3
(`\label{ee132}`, Table 4 `\label{t6}`) of Xu Pan, Hao Chen, Hongwei Liu, and Shengwei Liu,
*Optimal Few-GHW Linear Codes and Their Subcode Support Weight Distributions* (arXiv:2408.10005v1):

1. **Repaired Corollary 5.2(a)**: for `3 ≤ k ≤ m ≤ |F|`, injective `γ : Fin m → F`, and
   `n = (|F| ^ k - 1) / (|F| - 1) - m`, proves `A_n^{k - 1}(C) = m`, `A_{n - 1}^{k - 1}(C) = n`,
   and `A_j^{k - 1}(C) = 0` for `j ∉ {n - 1, n}`.
2. **Repaired Corollary 5.2(b)**: proves the exact `(k - 2)`-SSWD formula with weight shift
   `(|F| ^ k - |F| ^ 2) / (|F| - 1) - m` (both in $q$-binomial and rational-division form), as
   well as the top `k`-SSWD.
3. **Example 5.3 and Table 4**: constructs the `[10, 3, 6]_3` code `example53C1` and the
   `[151, 4, 120]_5` code `example53C2`, verifying their `2`-Griesmer, almost Griesmer, and
   distance-optimal properties alongside every entry of Table 4.

## Main declarations

* `Papers.arxiv_2408_10005.subcodeSupportWeightDist_simplexComplementGRSCode_finrank_sub_one`:
  Repaired Corollary 5.2(a).
* `Papers.arxiv_2408_10005.subcodeSupportWeightDist_simplexComplementGRSCode_finrank_sub_two`,
  `Papers.arxiv_2408_10005.subcodeSupportWeightDist_simplexComplementGRSCode_finrank_sub_two_div`,
  `Papers.arxiv_2408_10005.subcodeSupportWeightDist_simplexComplementGRSCode_finrank`:
  Repaired Corollary 5.2(b) and top `k`-SSWD.
* `Papers.arxiv_2408_10005.example53C1`,
  `Papers.arxiv_2408_10005.example53C2`,
  `Papers.arxiv_2408_10005.example53_C1_table4`,
  `Papers.arxiv_2408_10005.example53_C2_table4`: Example 5.3 and Table 4.

## Source correspondence

* `main.tex` (arXiv:2408.10005v1), Section 5:
  * Corollary `\label{rr3}`(a)–(b) (repaired) and Example `\label{ee132}`, Table `\label{t6}`.

## Formalization notes

* Corollary 5.2(a) (`\label{rr3}`(a)) writes `0` for `1 ≤ j ≤ n - 1`, overlapping `j = n - 1`
  where `A_{n - 1}^{k - 1}(C) = n > 0` (and omitting `j = 0`).
* Corollary 5.2(b) (`\label{rr3}`(b)) writes weight shifts `q ^ (k - 2) * (q + 1) - m` in the
  statement and `q ^ (k - 2) * (q - 1) - m` in the proof instead of `(q ^ k - q ^ 2) / (q - 1) - m`.
-/

@[expose] public section

open Finset Function Matrix InformationTheory TauCeti

namespace Papers.arxiv_2408_10005

/-! ### Repaired Corollary 5.2 (`\label{rr3}`(a)–(b)) and Example 5.3 (`\label{ee132}`) -/

section Corollary52AndExample53

private def zeroOnSubcode {F : Type*} [Field F] {m : ℕ}
    (tildeC : LinearCode F (Fin m)) (S : Set (Fin m)) : LinearCode F (Fin m) :=
  tildeC ⊓ Submodule.pi S fun _ ↦ (⊥ : Submodule F F)

private lemma mem_zeroOnSubcode {F : Type*} [Field F] {m : ℕ}
    (tildeC : LinearCode F (Fin m)) (S : Set (Fin m)) (x : Fin m → F) :
    x ∈ zeroOnSubcode tildeC S ↔ x ∈ tildeC ∧ ∀ i ∈ S, x i = 0 := by simp [zeroOnSubcode]

private lemma finrank_zeroOnSubcode_of_isMDS {F : Type*} [Field F] [DecidableEq F] {m k : ℕ}
    {tildeC : LinearCode F (Fin m)} (hMDS : IsMDS tildeC) (hdim : Module.finrank F tildeC = k)
    {S : Set (Fin m)} (hS : S.ncard ≤ k) :
    Module.finrank F (zeroOnSubcode tildeC S) = k - S.ncard := by
  classical
  have hcompl : S.ncard + Sᶜ.ncard = m := by
    simpa [Nat.card_eq_fintype_card] using Set.ncard_add_ncard_compl S
  have hk_le : k ≤ m := by
    simpa [hdim, Module.finrank_fintype_fun_eq_card] using Submodule.finrank_le tildeC
  have hSc : Fintype.card (Fin m) - Module.finrank F tildeC ≤ Sᶜ.ncard := by
    rw [Fintype.card_fin, hdim]; omega
  have hsh := finrank_shorten_of_isMDS hMDS hSc; rw [Fintype.card_fin, hdim] at hsh
  let φ : zeroOnSubcode tildeC S →ₗ[F] shorten tildeC Sᶜ :=
    { toFun := fun x ↦ ⟨fun j ↦ x.1 j.1, mem_shorten.mpr ⟨x.1, x.2.1, fun i hi ↦
        (mem_zeroOnSubcode tildeC S x.1).mp x.2 |>.2 i (by simpa using hi), fun _ ↦ rfl⟩⟩
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have hbij : Function.Bijective φ := by
    constructor
    · intro x y hxy; apply Subtype.ext; ext i
      by_cases hi : i ∈ S
      · rw [((mem_zeroOnSubcode tildeC S x.1).mp x.2).2 i hi,
          ((mem_zeroOnSubcode tildeC S y.1).mp y.2).2 i hi]
      · exact congrFun (congrArg Subtype.val hxy) ⟨i, hi⟩
    · rintro ⟨y, hy⟩; obtain ⟨x, hxC, hx0, hxy⟩ := mem_shorten.mp hy
      exact ⟨⟨x, (mem_zeroOnSubcode tildeC S x).mpr ⟨hxC, fun i hi ↦ hx0 i (by simpa using hi)⟩⟩,
        Subtype.ext (funext fun j ↦ hxy j)⟩
  rw [(LinearEquiv.ofBijective φ hbij).finrank_eq, hsh]; omega

private lemma subcodeSupport_subset_compl_iff {F : Type*} [Field F] {m : ℕ}
    {tildeC U : LinearCode F (Fin m)} (hUC : U ≤ tildeC) (S : Set (Fin m)) :
    subcodeSupport U ⊆ Sᶜ ↔ U ≤ zeroOnSubcode tildeC S := by
  rw [subcodeSupport_subset_iff]
  exact ⟨fun h x hx ↦ (mem_zeroOnSubcode tildeC S x).mpr
      ⟨hUC hx, fun i hi ↦ h x hx i (by simpa using hi)⟩,
    fun h x hx i hi ↦ ((mem_zeroOnSubcode tildeC S x).mp (h hx)).2 i (by simpa using hi)⟩

private lemma subcodeSupportWeightDist_isMDS_finrank_sub_eq_choose
    {F : Type*} [Field F] [DecidableEq F] {m k t : ℕ}
    (ht1 : 1 ≤ t) (htk : t < k) (hkm : k ≤ m) {tildeC : LinearCode F (Fin m)}
    (hMDS : IsMDS tildeC) (hdim : Module.finrank F tildeC = k) :
    subcodeSupportWeightDist tildeC (k - t) (m - t) = Nat.choose m t := by
  classical
  have hdr : generalizedHammingWeight tildeC (k - t) = m - t := by
    rw [generalizedHammingWeight_eq_of_isMDS hMDS (by omega) (by rw [hdim]; omega),
      Fintype.card_fin, hdim]; omega
  rw [subcodeSupportWeightDist_def]
  let Pt := {p : Finset (Fin m) // p.card = t}
  have hchar : ∀ p : Finset (Fin m), p.card = t →
      let U := zeroOnSubcode tildeC (p : Set (Fin m))
      Module.finrank F U = k - t ∧ (subcodeSupport U).ncard = m - t ∧
        (subcodeSupport U)ᶜ = (p : Set (Fin m)) := by
    intro p hp; let U := zeroOnSubcode tildeC (p : Set (Fin m))
    have hp_ncard : (p : Set (Fin m)).ncard = t := by rw [Set.ncard_coe_finset, hp]
    have hUdim : Module.finrank F U = k - t := by
      rw [finrank_zeroOnSubcode_of_isMDS hMDS hdim (by omega), hp_ncard]
    have hsub : subcodeSupport U ⊆ (p : Set (Fin m))ᶜ :=
      (subcodeSupport_subset_compl_iff inf_le_left (p : Set (Fin m))).mpr le_rfl
    have hle : (subcodeSupport U).ncard ≤ m - t := by
      have h1 := Set.ncard_le_ncard hsub
      rw [Set.ncard_compl, hp_ncard, Nat.card_fin] at h1; exact h1
    have hge : m - t ≤ (subcodeSupport U).ncard := by
      rw [← hdr]; exact generalizedHammingWeight_le_ncard_subcodeSupport inf_le_left hUdim
    have hsupp_eq : (subcodeSupport U).ncard = m - t := le_antisymm hle hge
    have hcompl_eq : (subcodeSupport U)ᶜ = (p : Set (Fin m)) := by
      refine (Set.eq_of_subset_of_ncard_le (s := (p : Set (Fin m))) (t := (subcodeSupport U)ᶜ)
        (fun x hx hmem ↦ hsub hmem hx) ?_ (Set.toFinite _)).symm
      have hadd := Set.ncard_add_ncard_compl (subcodeSupport U)
      rw [hsupp_eq, Nat.card_fin] at hadd; omega
    exact ⟨hUdim, hsupp_eq, hcompl_eq⟩
  have e : Pt ≃ {U : LinearCode F (Fin m) //
      U ≤ tildeC ∧ Module.finrank F U = k - t ∧ (subcodeSupport U).ncard = m - t} :=
    { toFun := fun p ↦ ⟨zeroOnSubcode tildeC (p.1 : Set (Fin m)), inf_le_left,
        (hchar p.1 p.2).1, (hchar p.1 p.2).2.1⟩
      invFun := fun U ↦
        have hcompl : (subcodeSupport U.1)ᶜ.ncard = t := by
          have hadd := Set.ncard_add_ncard_compl (subcodeSupport U.1)
          rw [U.2.2.2, Nat.card_fin] at hadd; omega
        ⟨(subcodeSupport U.1)ᶜ.toFinset, by rwa [← Set.ncard_eq_toFinset_card']⟩
      left_inv := fun p ↦ Subtype.ext (by ext x; simp [(hchar p.1 p.2).2.2])
      right_inv := fun U ↦ Subtype.ext (by
        have hle : U.1 ≤ zeroOnSubcode tildeC ((subcodeSupport U.1)ᶜ.toFinset : Set (Fin m)) :=
          (subcodeSupport_subset_compl_iff U.2.1 _).mp (fun x hx ↦ by simp [hx])
        have hcompl_ncard : ((subcodeSupport U.1)ᶜ.toFinset : Set (Fin m)).ncard = t := by
          rw [Set.coe_toFinset]
          have hadd := Set.ncard_add_ncard_compl (subcodeSupport U.1)
          rw [U.2.2.2, Nat.card_fin] at hadd; omega
        have hZdim : Module.finrank F
            (zeroOnSubcode tildeC ((subcodeSupport U.1)ᶜ.toFinset : Set (Fin m))) = k - t := by
          rw [finrank_zeroOnSubcode_of_isMDS hMDS hdim (by omega), hcompl_ncard]
        exact (Submodule.eq_of_le_of_finrank_eq hle (U.2.2.1.trans hZdim.symm)).symm) }
  have et : Pt ≃ ↥((Finset.univ : Finset (Fin m)).powersetCard t) :=
    { toFun := fun p ↦ ⟨p.1, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, p.2⟩⟩
      invFun := fun p ↦ ⟨p.1, (Finset.mem_powersetCard.mp p.2).2⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  rw [← Nat.card_congr e, Nat.card_congr et, Nat.card_eq_fintype_card, Fintype.card_coe,
    Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

private lemma two_mul_choose_two_eq (m : ℕ) : 2 * Nat.choose m 2 = m * (m - 1) := by
  induction m with
  | zero => simp
  | succ n ih =>
    rw [Nat.choose_succ_succ, Nat.choose_one_right, mul_add, ih]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · rw [Nat.add_sub_cancel]; zify [hn]; ring

private lemma sum_range_add_one_of_zero {f : ℕ → ℕ} {m : ℕ} (hm : 1 ≤ m)
    (h0 : ∀ j < m - 1, f j = 0) : ∑ j ∈ Finset.range (m + 1), f j = f (m - 1) + f m := by
  rw [Finset.sum_range_succ]
  have h1 : ∑ j ∈ Finset.range m, f j = (∑ j ∈ Finset.range (m - 1), f j) + f (m - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hm, Finset.sum_range_succ]
  rw [h1, Finset.sum_eq_zero fun j hj ↦ h0 j (Finset.mem_range.mp hj), zero_add]

private lemma sum_range_add_two_of_zero {f : ℕ → ℕ} {m : ℕ} (hm : 2 ≤ m)
    (h0 : ∀ j < m - 2, f j = 0) :
    ∑ j ∈ Finset.range (m + 1), f j = f (m - 2) + f (m - 1) + f m := by
  rw [Finset.sum_range_succ]
  have h1 : ∑ j ∈ Finset.range m, f j = (∑ j ∈ Finset.range (m - 1), f j) + f (m - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ m), Finset.sum_range_succ]
  have h2 : ∑ j ∈ Finset.range (m - 1), f j =
      (∑ j ∈ Finset.range (m - 2), f j) + f (m - 2) := by
    conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ m - 1), show m - 1 - 1 = m - 2 by omega,
      Finset.sum_range_succ]
  rw [h1, h2, Finset.sum_eq_zero fun j hj ↦ h0 j (Finset.mem_range.mp hj), zero_add]

private lemma subcodeSupportWeightDist_isMDS_finrank_sub_one
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] {m k : ℕ} (hk : 3 ≤ k) (hkm : k ≤ m)
    {tildeC : LinearCode F (Fin m)} (hMDS : IsMDS tildeC) (hdim : Module.finrank F tildeC = k)
    (s : ℕ) :
    subcodeSupportWeightDist tildeC (k - 1) s =
      if s = m - 1 then m
      else if s = m then (Fintype.card F ^ k - 1) / (Fintype.card F - 1) - m
      else 0 := by
  have hdr : generalizedHammingWeight tildeC (k - 1) = m - 1 := by
    rw [generalizedHammingWeight_eq_of_isMDS hMDS (by omega) (by rw [hdim]; omega),
      Fintype.card_fin, hdim]; omega
  have hm1 : subcodeSupportWeightDist tildeC (k - 1) (m - 1) = m := by
    simpa using subcodeSupportWeightDist_isMDS_finrank_sub_eq_choose le_rfl (by omega) hkm hMDS hdim
  have hzero_other : ∀ j, j ≠ m - 1 → j ≠ m → subcodeSupportWeightDist tildeC (k - 1) j = 0 := by
    intro j hj1 hj2; rcases lt_or_gt_of_ne hj1 with hlt | hgt
    · exact subcodeSupportWeightDist_eq_zero_of_lt_generalizedHammingWeight tildeC (by omega)
    · exact subcodeSupportWeightDist_eq_zero_of_card_lt tildeC (by simpa using (by omega : m < j))
  split_ifs with h1 h2
  · rw [h1]; exact hm1
  · rw [h2]; have hsum := sum_subcodeSupportWeightDist tildeC (k - 1)
    rw [Fintype.card_fin, hdim, ← qBinom_symm (Fintype.card F) (by omega : k - 1 ≤ k),
      show k - (k - 1) = 1 by omega,
      show qBinom (Fintype.card F) k 1 = (Fintype.card F ^ k - 1) / (Fintype.card F - 1) by
        rw [← qBinom_one_right_mul_sub_one (Fintype.card F) k,
          Nat.mul_div_cancel _ (by have := Fintype.one_lt_card (α := F); omega)],
      sum_range_add_one_of_zero (by omega) fun j hj ↦ hzero_other j (by omega) (by omega),
      hm1] at hsum; omega
  · exact hzero_other s h1 h2

private lemma subcodeSupportWeightDist_isMDS_finrank_sub_two
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] {m k : ℕ}
    (hk : 3 ≤ k) (hkm : k ≤ m) (hmq : m ≤ Fintype.card F) {tildeC : LinearCode F (Fin m)}
    (hMDS : IsMDS tildeC) (hdim : Module.finrank F tildeC = k) (s : ℕ) :
    subcodeSupportWeightDist tildeC (k - 2) s =
      if s = m - 2 then Nat.choose m 2
      else if s = m - 1 then m * (qBinom (Fintype.card F) (k - 1) 1 + 1 - m)
      else if s = m then
        qBinom (Fintype.card F) k 2 + Nat.choose m 2 - m * qBinom (Fintype.card F) (k - 1) 1
      else 0 := by
  classical
  have hm2_le : 2 ≤ m := by omega
  have hdr : generalizedHammingWeight tildeC (k - 2) = m - 2 := by
    rw [generalizedHammingWeight_eq_of_isMDS hMDS (by omega) (by rw [hdim]; omega),
      Fintype.card_fin, hdim]; omega
  have hm2 : subcodeSupportWeightDist tildeC (k - 2) (m - 2) = Nat.choose m 2 :=
    subcodeSupportWeightDist_isMDS_finrank_sub_eq_choose (by omega) (by omega) hkm hMDS hdim
  have hqb1_ge : m + 1 ≤ qBinom (Fintype.card F) (k - 1) 1 := by
    rw [qBinom_one_right]
    have hsub := Finset.sum_le_sum_of_subset (f := fun a ↦ Fintype.card F ^ a)
      (Finset.range_mono (by omega : 2 ≤ k - 1))
    have hsum2 : ∑ a ∈ Finset.range 2, Fintype.card F ^ a = 1 + Fintype.card F := by
      simp [Finset.sum_range_succ]
    omega
  have hmul_eq : m * (qBinom (Fintype.card F) (k - 1) 1 + 1 - m) =
      m * qBinom (Fintype.card F) (k - 1) 1 - m * (m - 1) := by
    have hle1 : m * m ≤ m * (qBinom (Fintype.card F) (k - 1) 1 + 1) :=
      Nat.mul_le_mul_left m (by omega)
    have hle2 : m * (m - 1) ≤ m * qBinom (Fintype.card F) (k - 1) 1 :=
      Nat.mul_le_mul_left m (by omega)
    rw [Nat.mul_sub_left_distrib]; zify [hle1, hle2, show 1 ≤ m by omega]; ring
  have hm1 : subcodeSupportWeightDist tildeC (k - 2) (m - 1) =
      m * (qBinom (Fintype.card F) (k - 1) 1 + 1 - m) := by
    let Ssub : Finset (LinearCode F (Fin m)) :=
      Finset.univ.filter fun U : LinearCode F (Fin m) ↦ U ≤ tildeC ∧ Module.finrank F U = k - 2
    have hcount_i : ∀ i : Fin m,
        (Ssub.filter fun U ↦ i ∉ subcodeSupport U).card = qBinom (Fintype.card F) (k - 1) 1 := by
      intro i; let Z := zeroOnSubcode tildeC ({i} : Set (Fin m))
      have hZdim : Module.finrank F Z = k - 1 := by
        simpa using finrank_zeroOnSubcode_of_isMDS hMDS hdim (S := {i}) (by simp; omega)
      have hsub_card := Submodule.natCard_finrank_eq (F := F) (V := Z) (k - 2)
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, hZdim,
        ← qBinom_symm (Fintype.card F) (by omega : k - 2 ≤ k - 1),
        show k - 1 - (k - 2) = 1 by omega] at hsub_card
      rw [← hsub_card, ← Fintype.card_coe (Ssub.filter fun U ↦ i ∉ subcodeSupport U)]
      refine Fintype.card_congr
        { toFun := fun U ↦
            have hU := Finset.mem_filter.mp U.2; have hS := (Finset.mem_filter.mp hU.1).2
            ⟨U.1.comap Z.subtype, by
              rw [(Submodule.comapSubtypeEquivOfLe ((subcodeSupport_subset_compl_iff hS.1 {i}).mp
                (fun x hx hxi ↦
                  hU.2 (by rw [Set.mem_singleton_iff.mp hxi] at hx; exact hx)))).finrank_eq,
                hS.2]⟩
          invFun := fun W ↦ ⟨W.1.map Z.subtype,
            Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              (Submodule.map_subtype_le Z W.1).trans inf_le_left,
              by rw [Submodule.finrank_map_subtype_eq, W.2]⟩,
              fun hi_mem ↦ ((subcodeSupport_subset_compl_iff
                ((Submodule.map_subtype_le Z W.1).trans inf_le_left) {i}).mpr
                (Submodule.map_subtype_le Z W.1)) hi_mem rfl⟩⟩
          left_inv := fun U ↦ Subtype.ext (by
            dsimp only; have hU := Finset.mem_filter.mp U.2
            have hS := (Finset.mem_filter.mp hU.1).2
            exact Submodule.map_comap_eq_self (by
              rw [Z.range_subtype]; exact (subcodeSupport_subset_compl_iff hS.1 {i}).mp
                (fun x hx hxi ↦ hU.2 (by rw [Set.mem_singleton_iff.mp hxi] at hx; exact hx))))
          right_inv := fun W ↦ Subtype.ext (by
            dsimp only; exact Submodule.comap_map_eq_of_injective Z.subtype_injective W.1) }
    have hdouble1 : ∑ i : Fin m, (Ssub.filter fun U ↦ i ∉ subcodeSupport U).card =
        m * qBinom (Fintype.card F) (k - 1) 1 := by
      simp only [hcount_i, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    have hdouble2 : ∑ i : Fin m, (Ssub.filter fun U ↦ i ∉ subcodeSupport U).card =
        ∑ U ∈ Ssub, (m - (subcodeSupport U).ncard) := by
      rw [Finset.sum_congr rfl fun i _ ↦ Finset.card_filter _ _, Finset.sum_comm]
      refine Finset.sum_congr rfl fun U _ ↦ ?_
      have hcompl_card : (Finset.univ.filter fun i : Fin m ↦ i ∉ subcodeSupport U).card =
          m - (subcodeSupport U).ncard := by
        have hadd := Set.ncard_add_ncard_compl (subcodeSupport U); rw [Nat.card_fin] at hadd
        have hnc : (subcodeSupport U)ᶜ.ncard =
            (Finset.univ.filter fun i : Fin m ↦ i ∉ subcodeSupport U).card := by
          rw [← Set.ncard_coe_finset]; congr 1; ext i; simp
        omega
      rw [← hcompl_card, Finset.card_filter]
    have hterm : ∀ U ∈ Ssub, m - (subcodeSupport U).ncard =
        (if (subcodeSupport U).ncard = m - 1 then 1 else 0) +
          (if (subcodeSupport U).ncard = m - 2 then 2 else 0) := by
      intro U hU; rw [Finset.mem_filter] at hU
      have hge : m - 2 ≤ (subcodeSupport U).ncard := by
        rw [← hdr]; exact generalizedHammingWeight_le_ncard_subcodeSupport hU.2.1 hU.2.2
      have hle : (subcodeSupport U).ncard ≤ m := by simpa using ncard_subcodeSupport_le_card U
      split_ifs <;> omega
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib] at hdouble2
    have hsswd_eq : ∀ j, subcodeSupportWeightDist tildeC (k - 2) j =
        (Ssub.filter fun U ↦ (subcodeSupport U).ncard = j).card := fun j ↦ by
      rw [subcodeSupportWeightDist_eq_card_filter]
      congr 1; ext U; simp only [Ssub, Finset.mem_filter, Finset.mem_univ, true_and, and_assoc]
    have hsum1 : (∑ U ∈ Ssub, if (subcodeSupport U).ncard = m - 1 then 1 else 0) =
        subcodeSupportWeightDist tildeC (k - 2) (m - 1) := by
      rw [← Finset.card_filter, hsswd_eq (m - 1)]
    have hsum2 : (∑ U ∈ Ssub, if (subcodeSupport U).ncard = m - 2 then 2 else 0) =
        2 * subcodeSupportWeightDist tildeC (k - 2) (m - 2) := by
      have hcon : ∀ U ∈ Ssub, (if (subcodeSupport U).ncard = m - 2 then 2 else 0) =
          2 * (if (subcodeSupport U).ncard = m - 2 then 1 else 0) := fun U _ ↦ by
        split_ifs <;> simp
      rw [Finset.sum_congr rfl hcon, ← Finset.mul_sum, ← Finset.card_filter, hsswd_eq (m - 2)]
    rw [hdouble1, hsum1, hsum2, hm2, two_mul_choose_two_eq] at hdouble2; rw [hmul_eq]; omega
  have hzero_other : ∀ j, j ≠ m - 2 → j ≠ m - 1 → j ≠ m →
      subcodeSupportWeightDist tildeC (k - 2) j = 0 := by
    intro j hj1 hj2 hj3; rcases lt_or_gt_of_ne hj1 with hlt | hgt
    · exact subcodeSupportWeightDist_eq_zero_of_lt_generalizedHammingWeight tildeC (by omega)
    · exact subcodeSupportWeightDist_eq_zero_of_card_lt tildeC (by simpa using (by omega : m < j))
  split_ifs with h1 h2 h3
  · rw [h1]; exact hm2
  · rw [h2]; exact hm1
  · rw [h3]; have hsum := sum_subcodeSupportWeightDist tildeC (k - 2)
    rw [Fintype.card_fin, hdim, ← qBinom_symm (Fintype.card F) (by omega : k - 2 ≤ k),
      show k - (k - 2) = 2 by omega,
      sum_range_add_two_of_zero hm2_le fun j hj ↦ hzero_other j (by omega) (by omega) (by omega),
      hm2, hm1, hmul_eq] at hsum
    have h2ch : 2 * Nat.choose m 2 = m * (m - 1) := two_mul_choose_two_eq m
    have hle_sub : m * (m - 1) ≤ m * qBinom (Fintype.card F) (k - 1) 1 :=
      Nat.mul_le_mul_left m (by omega)
    omega
  · exact hzero_other s h1 h2 h3

/-- Fraction identity `qBinom q (k - 1) 1 = (q ^ (k - 1) - 1) / (q - 1)` for `2 ≤ q`. -/
theorem qBinom_sub_one_one_eq_div {q : ℕ} (hq : 2 ≤ q) (k : ℕ) :
    qBinom q (k - 1) 1 = (q ^ (k - 1) - 1) / (q - 1) := by
  rw [← qBinom_one_right_mul_sub_one q (k - 1), Nat.mul_div_cancel _ (by omega)]

/-- Fraction identity
`qBinom q k 2 = ((q ^ k - 1) * (q ^ k - q)) / ((q ^ 2 - 1) * (q ^ 2 - q))` for `2 ≤ q` and
`1 ≤ k`. -/
theorem qBinom_two_eq_div {q k : ℕ} (hq : 2 ≤ q) (hk : 1 ≤ k) :
    qBinom q k 2 = ((q ^ k - 1) * (q ^ k - q)) / ((q ^ 2 - 1) * (q ^ 2 - q)) := by
  have h4 : 4 ≤ q ^ 2 := by nlinarith
  have hq2 : q ≤ q ^ 2 := by nlinarith
  have hq2_gt : q < q ^ 2 := by nlinarith
  have hden_pos : 0 < (q ^ 2 - 1) * (q ^ 2 - q) := Nat.mul_pos (by omega) (by omega)
  have hstep := qBinom_mul_pow_sub_one q k 1
  have h1 : q ^ k - q = q * (q ^ (k - 1) - 1) := by
    rw [Nat.mul_sub_left_distrib, mul_one, ← pow_succ', Nat.sub_add_cancel hk]
  have h2 : q ^ 2 - q = q * (q - 1) := by zify [hq2, show 1 ≤ q by omega]; ring
  have hprod : qBinom q k 2 * ((q ^ 2 - 1) * (q ^ 2 - q)) = (q ^ k - 1) * (q ^ k - q) := by
    calc qBinom q k 2 * ((q ^ 2 - 1) * (q ^ 2 - q))
        = (qBinom q k 2 * (q ^ 2 - 1)) * (q * (q - 1)) := by rw [h2]; ring
      _ = (qBinom q k 1 * (q ^ (k - 1) - 1)) * (q * (q - 1)) := by rw [hstep]
      _ = (qBinom q k 1 * (q - 1)) * (q * (q ^ (k - 1) - 1)) := by ring
      _ = (q ^ k - 1) * (q ^ k - q) := by rw [qBinom_one_right_mul_sub_one, h1]
  rw [← hprod, Nat.mul_div_cancel _ hden_pos]

/-- For `3 ≤ k ≤ m ≤ |F|`, injective `γ : Fin m → F`, and `n = (|F| ^ k - 1) / (|F| - 1) - m`,
the `(k - 1)`-SSWD of `simplexComplementGRSCode F k γ` is `A_n^{k - 1}(C) = m`,
`A_{n - 1}^{k - 1}(C) = n`, and `A_j^{k - 1}(C) = 0` for all `j ∉ {n - 1, n}`. -/
theorem subcodeSupportWeightDist_simplexComplementGRSCode_finrank_sub_one
    {F : Type*} [Field F] [Fintype F] {k m : ℕ}
    (hk : 3 ≤ k) (hkm : k ≤ m) (hmq : m ≤ Fintype.card F)
    {γ : Fin m → F} (hγ : Function.Injective γ) (j : ℕ) :
    let _ : NeZero k := ⟨by omega⟩
    let n := (Fintype.card F ^ k - 1) / (Fintype.card F - 1) - m
    subcodeSupportWeightDist (simplexComplementGRSCode F k γ) (k - 1) j =
      if j = n then m else if j = n - 1 then n else 0 := by
  classical
  intro _ n
  let tildeC := reedSolomonCode γ k
  have hMDS : IsMDS tildeC := isMDS_reedSolomonCode hγ (by omega : 1 ≤ k) (by simpa using hkm)
  have htilde_dim : Module.finrank F tildeC = k := finrank_reedSolomonCode hγ (by simpa using hkm)
  have hq : 2 ≤ Fintype.card F := Fintype.one_lt_card
  have hS_eq : (Fintype.card F ^ k - Fintype.card F ^ (k - (k - 1))) / (Fintype.card F - 1) =
      (Fintype.card F ^ k - 1) / (Fintype.card F - 1) - 1 := by
    rw [div_sub_one_eq_sum_Ico hq (by omega : k - 1 ≤ k),
      show (Fintype.card F ^ k - 1) / (Fintype.card F - 1) =
        ∑ a ∈ Finset.range k, Fintype.card F ^ a by
        rw [← qBinom_one_right, ← qBinom_one_right_mul_sub_one (Fintype.card F) k,
          Nat.mul_div_cancel _ (by omega)]]
    have hsplit := Finset.sum_range_add_sum_Ico (fun a ↦ Fintype.card F ^ a) (by omega : 1 ≤ k)
    rw [show k - (k - 1) = 1 by omega]; simp only [Finset.sum_range_one, pow_zero] at hsplit; omega
  have htotal_gt : m + 1 ≤ (Fintype.card F ^ k - 1) / (Fintype.card F - 1) := by
    have hlt := lt_div_sub_one_of_le hk hkm hmq (by omega : 1 ≤ k) (le_refl k)
    rw [Nat.sub_self, pow_zero] at hlt; omega
  have hn_pos : 1 ≤ n := by omega
  rw [subcodeSupportWeightDist_simplexComplementGRSCode hk hkm hmq hγ (by omega) (by omega) j,
    hS_eq]
  have hlo : (Fintype.card F ^ k - 1) / (Fintype.card F - 1) - 1 - m = n - 1 := by omega
  have hhi : ∀ n0 : ℕ, 1 ≤ n0 → n0 - 1 + k - (k - 1) = n0 := fun n0 hn0 ↦ by omega
  rw [hlo, hhi n hn_pos]
  split_ifs with hrange hj1 hj2 hj1' hj2'
  · rw [hj1, show (Fintype.card F ^ k - 1) / (Fintype.card F - 1) - 1 - n = m - 1 by omega]
    exact (subcodeSupportWeightDist_isMDS_finrank_sub_one hk hkm hMDS htilde_dim (m - 1)).trans
      (ite_eq_left rfl)
  · rw [hj2, show (Fintype.card F ^ k - 1) / (Fintype.card F - 1) - 1 - (n - 1) = m by omega]
    exact (subcodeSupportWeightDist_isMDS_finrank_sub_one hk hkm hMDS htilde_dim m).trans
      ((ite_eq_right (by omega : m ≠ m - 1)).trans (ite_eq_left rfl))
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · rfl

/-- For `3 ≤ k ≤ m ≤ |F|` and injective `γ : Fin m → F`, the `(k - 2)`-SSWD of
`simplexComplementGRSCode F k γ` is supported at `(q ^ k - q ^ 2) / (q - 1) - m + t` for
`t ∈ {0, 1, 2}`. -/
theorem subcodeSupportWeightDist_simplexComplementGRSCode_finrank_sub_two
    {F : Type*} [Field F] [Fintype F] {k m : ℕ}
    (hk : 3 ≤ k) (hkm : k ≤ m) (hmq : m ≤ Fintype.card F)
    {γ : Fin m → F} (hγ : Function.Injective γ) (j : ℕ) :
    let _ : NeZero k := ⟨by omega⟩
    let q := Fintype.card F
    let base := (q ^ k - q ^ 2) / (q - 1) - m
    subcodeSupportWeightDist (simplexComplementGRSCode F k γ) (k - 2) j =
      if j = base then qBinom q k 2 + Nat.choose m 2 - m * qBinom q (k - 1) 1
      else if j = base + 1 then m * (qBinom q (k - 1) 1 + 1 - m)
      else if j = base + 2 then Nat.choose m 2
      else 0 := by
  classical
  intro _ q base
  let tildeC := reedSolomonCode γ k
  have hMDS : IsMDS tildeC := isMDS_reedSolomonCode hγ (by omega : 1 ≤ k) (by simpa using hkm)
  have htilde_dim : Module.finrank F tildeC = k := finrank_reedSolomonCode hγ (by simpa using hkm)
  have hS_gt : m < (q ^ k - q ^ 2) / (q - 1) := by
    simpa [show k - (k - 2) = 2 by omega] using
      lt_div_sub_one_of_le hk hkm hmq (by omega : 1 ≤ k - 2) (by omega : k - 2 ≤ k)
  rw [subcodeSupportWeightDist_simplexComplementGRSCode hk hkm hmq hγ (by omega) (by omega) j,
    show k - (k - 2) = 2 by omega]
  have hlo : (Fintype.card F ^ k - Fintype.card F ^ 2) / (Fintype.card F - 1) - m = base := rfl
  have hhi : ∀ b0 : ℕ, b0 + k - (k - 2) = b0 + 2 := fun b0 ↦ by omega
  rw [hlo, hhi base]
  split_ifs with hrange hj0 hj1 hj2 hj0' hj1' hj2'
  · rw [hj0, show (q ^ k - q ^ 2) / (q - 1) - base = m by omega]
    exact (subcodeSupportWeightDist_isMDS_finrank_sub_two hk hkm hmq hMDS htilde_dim m).trans
      ((ite_eq_right (by omega : m ≠ m - 2)).trans
        ((ite_eq_right (by omega : m ≠ m - 1)).trans (ite_eq_left rfl)))
  · rw [hj1, show (q ^ k - q ^ 2) / (q - 1) - (base + 1) = m - 1 by omega]
    exact (subcodeSupportWeightDist_isMDS_finrank_sub_two hk hkm hmq hMDS htilde_dim (m - 1)).trans
      ((ite_eq_right (by omega : m - 1 ≠ m - 2)).trans (ite_eq_left rfl))
  · rw [hj2, show (q ^ k - q ^ 2) / (q - 1) - (base + 2) = m - 2 by omega]
    exact (subcodeSupportWeightDist_isMDS_finrank_sub_two hk hkm hmq hMDS htilde_dim (m - 2)).trans
      (ite_eq_left rfl)
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · rfl

/-- Rational-division form of the `(k - 2)`-SSWD formula for `simplexComplementGRSCode F k γ`,
with `((q ^ k - 1) * (q ^ k - q)) / ((q ^ 2 - 1) * (q ^ 2 - q))` and
`(q ^ (k - 1) - 1) / (q - 1)`. -/
theorem subcodeSupportWeightDist_simplexComplementGRSCode_finrank_sub_two_div
    {F : Type*} [Field F] [Fintype F] {k m : ℕ}
    (hk : 3 ≤ k) (hkm : k ≤ m) (hmq : m ≤ Fintype.card F)
    {γ : Fin m → F} (hγ : Function.Injective γ) (j : ℕ) :
    let _ : NeZero k := ⟨by omega⟩
    let q := Fintype.card F
    let base := (q ^ k - q ^ 2) / (q - 1) - m
    subcodeSupportWeightDist (simplexComplementGRSCode F k γ) (k - 2) j =
      if j = base then
        ((q ^ k - 1) * (q ^ k - q)) / ((q ^ 2 - 1) * (q ^ 2 - q)) + Nat.choose m 2 -
          m * ((q ^ (k - 1) - 1) / (q - 1))
      else if j = base + 1 then m * ((q ^ (k - 1) - 1) / (q - 1) + 1 - m)
      else if j = base + 2 then Nat.choose m 2
      else 0 := by
  intro _; have hq : 2 ≤ Fintype.card F := Fintype.one_lt_card
  rw [subcodeSupportWeightDist_simplexComplementGRSCode_finrank_sub_two hk hkm hmq hγ j,
    qBinom_two_eq_div hq (by omega), qBinom_sub_one_one_eq_div hq k]

/-- For `r = k`, the top `k`-SSWD of `simplexComplementGRSCode F k γ` is `1` at `j = n` and `0`
otherwise. -/
theorem subcodeSupportWeightDist_simplexComplementGRSCode_finrank
    {F : Type*} [Field F] [Fintype F] {k m : ℕ}
    (hk : 3 ≤ k) (hkm : k ≤ m) (hmq : m ≤ Fintype.card F)
    {γ : Fin m → F} (hγ : Function.Injective γ) (j : ℕ) :
    let _ : NeZero k := ⟨by omega⟩
    let n := (Fintype.card F ^ k - 1) / (Fintype.card F - 1) - m
    subcodeSupportWeightDist (simplexComplementGRSCode F k γ) k j = if j = n then 1 else 0 := by
  intro _ n; let C := simplexComplementGRSCode F k γ
  have hdim := finrank_simplexComplementGRSCode hk hkm hmq hγ
  have hdk := generalizedHammingWeight_simplexComplementGRSCode hk hkm hmq hγ
    (by omega : 1 ≤ k) le_rfl
  rw [Nat.sub_self, pow_zero] at hdk; rw [subcodeSupportWeightDist_def]
  split_ifs with hj
  · subst hj; rw [Nat.card_eq_one_iff_exists]
    have hCsupp : (subcodeSupport C).ncard = n := by
      have htop := generalizedHammingWeight_finrank_eq_ncard_subcodeSupport C
      rw [hdim] at htop; exact htop.symm.trans hdk
    exact ⟨⟨C, le_rfl, hdim, hCsupp⟩, fun U ↦
      Subtype.ext (Submodule.eq_of_le_of_finrank_eq U.2.1 (U.2.2.1.trans hdim.symm))⟩
  · rw [Nat.card_eq_zero]; refine .inl ⟨fun U ↦ hj ?_⟩
    have hUC : U.1 = C := Submodule.eq_of_le_of_finrank_eq U.2.1 (U.2.2.1.trans hdim.symm)
    have htop := generalizedHammingWeight_finrank_eq_ncard_subcodeSupport C
    rw [hdim] at htop; rw [← U.2.2.2, hUC, ← htop, hdk]

/-! ### Explicit ternary and quinary codes (`\label{ee132}`, Table 4) -/

local instance instFactPrimeFive : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩

/-- Evaluation locus `(0, 1, 2) : Fin 3 → ZMod 3` for the `[10, 3, 6]_3` simplex complement GRS
code. -/
def example53Gamma1 : Fin 3 → ZMod 3 := fun i ↦ (i : ZMod 3)

/-- Definitional equation for `example53Gamma1`. -/
theorem example53Gamma1_def : example53Gamma1 = fun i : Fin 3 ↦ (i : ZMod 3) := rfl

/-- Evaluation of `example53Gamma1` at `i : Fin 3`. -/
@[simp, grind =]
theorem example53Gamma1_apply (i : Fin 3) : example53Gamma1 i = (i : ZMod 3) := rfl

/-- `example53Gamma1` is injective on `Fin 3`. -/
theorem example53Gamma1_injective : Function.Injective example53Gamma1 := by decide

/-- The `[10, 3, 6]_3` simplex complement GRS code over `ZMod 3` at locus `example53Gamma1`. -/
noncomputable def example53C1 :
    LinearCode (ZMod 3) (SimplexComplementGRSIdx (ZMod 3) 3 example53Gamma1) :=
  simplexComplementGRSCode (ZMod 3) 3 example53Gamma1

/-- Definitional equation for `example53C1`. -/
theorem example53C1_def :
    example53C1 = simplexComplementGRSCode (ZMod 3) 3 example53Gamma1 := rfl

/-- Evaluation locus `(0, 1, 2, 3, 4) : Fin 5 → ZMod 5` for the `[151, 4, 120]_5` simplex
complement GRS code. -/
def example53Gamma2 : Fin 5 → ZMod 5 := fun i ↦ (i : ZMod 5)

/-- Definitional equation for `example53Gamma2`. -/
theorem example53Gamma2_def : example53Gamma2 = fun i : Fin 5 ↦ (i : ZMod 5) := rfl

/-- Evaluation of `example53Gamma2` at `i : Fin 5`. -/
@[simp, grind =]
theorem example53Gamma2_apply (i : Fin 5) : example53Gamma2 i = (i : ZMod 5) := rfl

/-- `example53Gamma2` is injective on `Fin 5`. -/
theorem example53Gamma2_injective : Function.Injective example53Gamma2 := by decide

/-- The `[151, 4, 120]_5` simplex complement GRS code over `ZMod 5` at locus `example53Gamma2`. -/
noncomputable def example53C2 :
    LinearCode (ZMod 5) (SimplexComplementGRSIdx (ZMod 5) 4 example53Gamma2) :=
  simplexComplementGRSCode (ZMod 5) 4 example53Gamma2

/-- Definitional equation for `example53C2`. -/
theorem example53C2_def :
    example53C2 = simplexComplementGRSCode (ZMod 5) 4 example53Gamma2 := rfl

private lemma sswd_one_of_mdsWeightCount
    {F : Type*} [Field F] [Fintype F] {k m : ℕ}
    (hk : 3 ≤ k) (hkm : k ≤ m) (hmq : m ≤ Fintype.card F)
    {γ : Fin m → F} (hγ : Function.Injective γ)
    {j val : ℕ} (hj1 : Fintype.card F ^ (k - 1) - m ≤ j)
    (hj2 : j ≤ Fintype.card F ^ (k - 1) + k - m - 1)
    (hmds : mdsWeightCount (Fintype.card F) m (m - k + 1) (Fintype.card F ^ (k - 1) - j) =
      ((Fintype.card F - 1 : ℕ) : ℤ) * (val : ℤ)) :
    let _ : NeZero k := ⟨by omega⟩
    subcodeSupportWeightDist (simplexComplementGRSCode F k γ) 1 j = val := by
  classical
  intro _
  let W := SimplexComplementGRSIdx F k γ
  let C : LinearCode F W := simplexComplementGRSCode F k γ
  have hpow1 : (Fintype.card F ^ k - Fintype.card F ^ (k - 1)) / (Fintype.card F - 1) =
      Fintype.card F ^ (k - 1) := by
    rw [div_sub_one_eq_pow_mul_qBinom_one Fintype.one_lt_card (by omega), qBinom_one_right,
      Finset.sum_range_one, pow_zero, mul_one]
  have hS_gt : m < Fintype.card F ^ (k - 1) := by
    rw [← hpow1]; exact lt_div_sub_one_of_le hk hkm hmq le_rfl (by omega)
  have hwd := weightDistribution_simplexComplementGRSCode hk hkm hmq hγ j
  rw [ite_eq_right (by omega), ite_eq_left ⟨hj1, hj2⟩] at hwd
  have hrelZ : ((C : Set (W → F)).weightDistribution j : ℤ) =
      ((Fintype.card F - 1 : ℕ) : ℤ) * (subcodeSupportWeightDist C 1 j : ℤ) := by
    exact_mod_cast weightDistribution_eq_sub_one_mul_subcodeSupportWeightDist_one C (by omega)
  exact_mod_cast mul_left_cancel₀ (by omega : (((Fintype.card F - 1 : ℕ) : ℤ)) ≠ 0)
    (hrelZ.symm.trans (hwd.trans hmds))

/-- `example53C1` is a `[10, 3, 6]_3` `2`-Griesmer, almost Griesmer, distance-optimal linear
code with `1`-SSWD `{[6, 4], [7, 6], [8, 3]}`, `2`-SSWD `{[9, 10], [10, 3]}`, and `3`-SSWD
`{[10, 1]}`. -/
theorem example53_C1_table4 :
    Fintype.card (SimplexComplementGRSIdx (ZMod 3) 3 example53Gamma1) = 10 ∧
      Module.finrank (ZMod 3) example53C1 = 3 ∧
      (example53C1 :
        Set (SimplexComplementGRSIdx (ZMod 3) 3 example53Gamma1 → ZMod 3)).hammingMinDist = 6 ∧
      IsRGriesmerCode example53C1 2 ∧ IsAlmostGriesmerCode example53C1 ∧
      IsDistanceOptimalCode example53C1 ∧
      (subcodeSupportWeightDist example53C1 1 6 = 4 ∧
        subcodeSupportWeightDist example53C1 1 7 = 6 ∧
        subcodeSupportWeightDist example53C1 1 8 = 3 ∧
        ∀ j, j ∉ ({6, 7, 8} : Finset ℕ) → subcodeSupportWeightDist example53C1 1 j = 0) ∧
      (subcodeSupportWeightDist example53C1 2 9 = 10 ∧
        subcodeSupportWeightDist example53C1 2 10 = 3 ∧
        ∀ j, j ∉ ({9, 10} : Finset ℕ) → subcodeSupportWeightDist example53C1 2 j = 0) ∧
      (subcodeSupportWeightDist example53C1 3 10 = 1 ∧
        ∀ j, j ≠ 10 → subcodeSupportWeightDist example53C1 3 j = 0) := by
  have hcard : Fintype.card (SimplexComplementGRSIdx (ZMod 3) 3 example53Gamma1) = 10 := by
    rw [card_simplexComplementGRSIdx (by decide) example53Gamma1_injective, ZMod.card]; decide
  have hdim : Module.finrank (ZMod 3) example53C1 = 3 := by
    rw [example53C1_def, finrank_simplexComplementGRSCode (by decide) le_rfl (by decide)
      example53Gamma1_injective]
  have hd : (example53C1 :
      Set (SimplexComplementGRSIdx (ZMod 3) 3 example53Gamma1 → ZMod 3)).hammingMinDist = 6 := by
    rw [example53C1_def, hammingMinDist_simplexComplementGRSCode (by decide) le_rfl (by decide)
      example53Gamma1_injective, ZMod.card]; decide
  obtain ⟨h2G, hAG, hopt⟩ := isRGriesmerCode_simplexComplementGRSCode_of_eq (k := 3) (m := 3)
    (by decide) le_rfl (by decide) example53Gamma1_injective
  have hsswd1 : ∀ j val : ℕ, 6 ≤ j → j ≤ 8 →
      mdsWeightCount 3 3 1 (9 - j) = 2 * (val : ℤ) →
      subcodeSupportWeightDist example53C1 1 j = val := fun j val h1 h2 hm ↦ by
    rw [example53C1_def]
    exact sswd_one_of_mdsWeightCount (by decide) le_rfl (by decide) example53Gamma1_injective
      (by rw [ZMod.card]; omega) (by rw [ZMod.card]; omega) (by simpa [ZMod.card] using hm)
  have h1_out : ∀ j, j ∉ ({6, 7, 8} : Finset ℕ) →
      subcodeSupportWeightDist example53C1 1 j = 0 := fun j hj ↦ by
    have h := subcodeSupportWeightDist_simplexComplementGRSCode (k := 3) (m := 3) (by decide)
      le_rfl (by decide) example53Gamma1_injective le_rfl (by decide) j
    rw [ZMod.card] at h
    exact h.trans (ite_eq_right (by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj; omega))
  have h2_all : ∀ j, subcodeSupportWeightDist example53C1 2 j =
      if j = 10 then 3 else if j = 9 then 10 else 0 := fun j ↦ by
    rw [example53C1_def]
    simpa [ZMod.card] using subcodeSupportWeightDist_simplexComplementGRSCode_finrank_sub_one
      (k := 3) (m := 3) (by decide) le_rfl (by decide) example53Gamma1_injective j
  have h3_all : ∀ j, subcodeSupportWeightDist example53C1 3 j = if j = 10 then 1 else 0 :=
    fun j ↦ by
      rw [example53C1_def]
      simpa [ZMod.card] using subcodeSupportWeightDist_simplexComplementGRSCode_finrank
        (k := 3) (m := 3) (by decide) le_rfl (by decide) example53Gamma1_injective j
  refine ⟨hcard, hdim, hd, h2G, hAG, hopt,
    ⟨hsswd1 6 4 (by omega) (by omega) (by rw [mdsWeightCount_def]; decide),
     hsswd1 7 6 (by omega) (by omega) (by rw [mdsWeightCount_def]; decide),
     hsswd1 8 3 (by omega) (by omega) (by rw [mdsWeightCount_def]; decide), h1_out⟩,
    ⟨by simp [h2_all], by simp [h2_all], fun j hj ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj; simp [h2_all, hj.2, hj.1]⟩,
    ⟨by simp [h3_all], fun j hj ↦ by simp [h3_all, hj]⟩⟩

/-- `example53C2` is a `[151, 4, 120]_5` `2`-Griesmer, almost Griesmer, distance-optimal linear
code with `1`-SSWD `{[120, 51], [121, 65], [122, 30], [123, 10]}`, `2`-SSWD
`{[145, 661], [146, 135], [147, 10]}`, `3`-SSWD `{[150, 151], [151, 5]}`, and `4`-SSWD
`{[151, 1]}`. -/
theorem example53_C2_table4 :
    Fintype.card (SimplexComplementGRSIdx (ZMod 5) 4 example53Gamma2) = 151 ∧
      Module.finrank (ZMod 5) example53C2 = 4 ∧
      (example53C2 :
        Set (SimplexComplementGRSIdx (ZMod 5) 4 example53Gamma2 → ZMod 5)).hammingMinDist = 120 ∧
      IsRGriesmerCode example53C2 2 ∧ IsAlmostGriesmerCode example53C2 ∧
      IsDistanceOptimalCode example53C2 ∧
      (subcodeSupportWeightDist example53C2 1 120 = 51 ∧
        subcodeSupportWeightDist example53C2 1 121 = 65 ∧
        subcodeSupportWeightDist example53C2 1 122 = 30 ∧
        subcodeSupportWeightDist example53C2 1 123 = 10 ∧
        ∀ j, j ∉ ({120, 121, 122, 123} : Finset ℕ) →
          subcodeSupportWeightDist example53C2 1 j = 0) ∧
      (subcodeSupportWeightDist example53C2 2 145 = 661 ∧
        subcodeSupportWeightDist example53C2 2 146 = 135 ∧
        subcodeSupportWeightDist example53C2 2 147 = 10 ∧
        ∀ j, j ∉ ({145, 146, 147} : Finset ℕ) →
          subcodeSupportWeightDist example53C2 2 j = 0) ∧
      (subcodeSupportWeightDist example53C2 3 150 = 151 ∧
        subcodeSupportWeightDist example53C2 3 151 = 5 ∧
        ∀ j, j ∉ ({150, 151} : Finset ℕ) → subcodeSupportWeightDist example53C2 3 j = 0) ∧
      (subcodeSupportWeightDist example53C2 4 151 = 1 ∧
        ∀ j, j ≠ 151 → subcodeSupportWeightDist example53C2 4 j = 0) := by
  have hcard :
      Fintype.card (SimplexComplementGRSIdx (ZMod 5) 4 example53Gamma2) = 151 := by
    rw [card_simplexComplementGRSIdx (by decide) example53Gamma2_injective, ZMod.card]; decide
  have hdim : Module.finrank (ZMod 5) example53C2 = 4 := by
    rw [example53C2_def, finrank_simplexComplementGRSCode (by decide) (by decide) (by decide)
      example53Gamma2_injective]
  have hd : (example53C2 :
      Set (SimplexComplementGRSIdx (ZMod 5) 4 example53Gamma2 → ZMod 5)).hammingMinDist = 120 := by
    rw [example53C2_def, hammingMinDist_simplexComplementGRSCode (by decide) (by decide) (by decide)
      example53Gamma2_injective, ZMod.card]; decide
  obtain ⟨h2G, hAG, hopt⟩ := isRGriesmerCode_simplexComplementGRSCode_of_eq (k := 4) (m := 5)
    (by decide) (by decide) (by decide) example53Gamma2_injective
  have hsswd1 : ∀ j val : ℕ, 120 ≤ j → j ≤ 123 →
      mdsWeightCount 5 5 2 (125 - j) = 4 * (val : ℤ) →
      subcodeSupportWeightDist example53C2 1 j = val := fun j val h1 h2 hm ↦ by
    rw [example53C2_def]
    exact sswd_one_of_mdsWeightCount (by decide) (by decide) (by decide) example53Gamma2_injective
      (by rw [ZMod.card]; omega) (by rw [ZMod.card]; omega) (by simpa [ZMod.card] using hm)
  have h1_out : ∀ j, j ∉ ({120, 121, 122, 123} : Finset ℕ) →
      subcodeSupportWeightDist example53C2 1 j = 0 := fun j hj ↦ by
    have h := subcodeSupportWeightDist_simplexComplementGRSCode (k := 4) (m := 5) (by decide)
      (by decide) (by decide) example53Gamma2_injective le_rfl (by decide) j
    rw [ZMod.card] at h
    exact h.trans (ite_eq_right (by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj; omega))
  have h2_all : ∀ j, subcodeSupportWeightDist example53C2 2 j =
      if j = 145 then 661 else if j = 146 then 135 else if j = 147 then 10 else 0 := fun j ↦ by
    have h := subcodeSupportWeightDist_simplexComplementGRSCode_finrank_sub_two (k := 4) (m := 5)
      (by decide) (by decide) (by decide) example53Gamma2_injective j
    rw [ZMod.card] at h
    change subcodeSupportWeightDist example53C2 2 j =
      if j = (5 ^ 4 - 5 ^ 2) / (5 - 1) - 5 then
        qBinom 5 4 2 + Nat.choose 5 2 - 5 * qBinom 5 (4 - 1) 1
      else if j = (5 ^ 4 - 5 ^ 2) / (5 - 1) - 5 + 1 then
        5 * (qBinom 5 (4 - 1) 1 + 1 - 5)
      else if j = (5 ^ 4 - 5 ^ 2) / (5 - 1) - 5 + 2 then Nat.choose 5 2 else 0 at h
    have hbase : (5 ^ 4 - 5 ^ 2) / (5 - 1) - 5 = 145 := by decide
    have hc1 : qBinom 5 4 2 + Nat.choose 5 2 - 5 * qBinom 5 (4 - 1) 1 = 661 := by decide
    have hc2 : 5 * (qBinom 5 (4 - 1) 1 + 1 - 5) = 135 := by decide
    have hc3 : Nat.choose 5 2 = 10 := by decide
    rw [hbase, hc1, hc2, hc3] at h; exact h
  have h3_all : ∀ j, subcodeSupportWeightDist example53C2 3 j =
      if j = 151 then 5 else if j = 150 then 151 else 0 := fun j ↦ by
    rw [example53C2_def]
    simpa [ZMod.card] using subcodeSupportWeightDist_simplexComplementGRSCode_finrank_sub_one
      (k := 4) (m := 5) (by decide) (by decide) (by decide) example53Gamma2_injective j
  have h4_all : ∀ j, subcodeSupportWeightDist example53C2 4 j = if j = 151 then 1 else 0 :=
    fun j ↦ by
      rw [example53C2_def]
      simpa [ZMod.card] using subcodeSupportWeightDist_simplexComplementGRSCode_finrank
        (k := 4) (m := 5) (by decide) (by decide) (by decide) example53Gamma2_injective j
  refine ⟨hcard, hdim, hd, h2G, hAG, hopt,
    ⟨hsswd1 120 51 (by omega) (by omega) (by rw [mdsWeightCount_def]; decide),
     hsswd1 121 65 (by omega) (by omega) (by rw [mdsWeightCount_def]; decide),
     hsswd1 122 30 (by omega) (by omega) (by rw [mdsWeightCount_def]; decide),
     hsswd1 123 10 (by omega) (by omega) (by rw [mdsWeightCount_def]; decide), h1_out⟩,
    ⟨by simp [h2_all], by simp [h2_all], by simp [h2_all], fun j hj ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
      simp [h2_all, hj.1, hj.2.1, hj.2.2]⟩,
    ⟨by simp [h3_all], by simp [h3_all], fun j hj ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
      simp [h3_all, hj.1, hj.2]⟩,
    ⟨by simp [h4_all], fun j hj ↦ by simp [h4_all, hj]⟩⟩

end Corollary52AndExample53

end Papers.arxiv_2408_10005
