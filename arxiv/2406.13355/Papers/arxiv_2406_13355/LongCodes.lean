module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Umberto Martínez-Peñas, Rubén
   Rodríguez-Ballesteros, "Linear codes in the folded Hamming distance and the quasi MDS
   property", arXiv:2406.13355 (v1), https://arxiv.org/abs/2406.13355. Public domain dedication
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2406.13355/README.md.
-/

public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2406_13355.WeightDistribution

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Long Quasi MDS Codes over Small Finite Fields

This module formalizes the block-length upper bounds, subcode inheritance, optimal-length binary
dually quasi MDS construction, and explicit binary examples (`arXiv:2406.13355v1`, Section 6).

## Main declarations

* `length_le_of_hammingMinDist_eq`, `IsQMDS.length_le_of_three_le_foldedMinDist`: sphere-packing
  upper bound on block length `n` in terms of `d` and field size `q` (`\label{th bound on n by d}`).
* `IsDuallyQMDS.foldedMinDist_le`, `IsDuallyQMDS.foldedMinDist_foldedDual_eq_and_le`,
  `IsDuallyQMDS.length_le_of_dvd`, `IsDuallyQMDS.length_le_of_not_dvd`: field-size bounds on
  minimum distance and block length for dually QMDS codes (`\label{439}`).
* `IsQMDS.of_subcode`: QMDS preservation for subcodes preserving `⌈k / r⌉`
  (`\label{prop qmds subcode is qmds}`).
* `foldedRepetitionCode`, `foldedSingleParityCheckCode`,
  `isFoldedMDS_foldedSingleParityCheckCode`, `isQMDS_subcode_foldedSingleParityCheckCode`:
  unrestricted-length distance-`2` QMDS subcodes (`\label{cor unrestricted qmds codes d=2}`).
* `example47GenMatrix`, `example47Code`, `isDuallyQMDS_example47Code`: `[7, 2, 3, 6]` binary
  dually QMDS code.
* `binaryLongVec`, `sum_binaryLongVec_eq_zero_iff`, `defaultNonemptySubsetEquiv`,
  `binaryLongGenMatrix`, `binaryLongCode`, `foldedWeight_eq_of_mem_binaryLongCode_of_ne_zero`,
  `isDuallyQMDS_binaryLongCode`: optimal-length `[2^{r+1} - 1, r, r + 1, 2^{r+1} - 2]` binary
  dually QMDS constant-weight family (`\label{lemma for construction}`,
  `\label{const long qmds 2^(r+1)-1}`, `\label{th construction long QMDS}`).

## Source correspondence

* `main.tex` (`arXiv:2406.13355v1`), Section 6
  (`\label{sec long qmds}`): Theorem 7 (`\label{th bound on n by d}`), Theorem 8
  (`\label{439}`), Proposition 35 (`\label{prop qmds subcode is qmds}`), Corollary 36
  (`\label{cor unrestricted qmds codes d=2}`), Remark 37, Example 38, Lemma 39
  (`\label{lemma for construction}`), Construction 1 (`\label{const long qmds 2^(r+1)-1}`),
  Theorem 9 (`\label{th construction long QMDS}`), Remark 40, Corollary 41.
-/

@[expose] public section

open scoped Matrix
open TauCeti

namespace Papers.arxiv_2406_13355

private lemma exists_unique_support_of_card_filter_le_one {ι α : Type*} [Fintype ι] [Zero α]
    [DecidableEq α] {f : ι → α} (hf0 : f ≠ 0)
    (hcard : (Finset.univ.filter fun i : ι ↦ f i ≠ 0).card ≤ 1) :
    ∃ i₀ : ι, f i₀ ≠ 0 ∧ ∀ i : ι, i ≠ i₀ → f i = 0 := by
  classical
  have hpos : 0 < (Finset.univ.filter fun i : ι ↦ f i ≠ 0).card :=
    Finset.card_pos.mpr ⟨_, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, (Function.ne_iff.mp hf0).choose_spec⟩⟩
  obtain ⟨i₀, hi₀⟩ := Finset.card_eq_one.mp (by omega :
    (Finset.univ.filter fun i : ι ↦ f i ≠ 0).card = 1)
  have hm : i₀ ∈ Finset.univ.filter fun i : ι ↦ f i ≠ 0 := by
    rw [hi₀]; exact Finset.mem_singleton_self i₀
  refine ⟨i₀, (Finset.mem_filter.mp hm).2, fun i hne ↦ by_contra fun hfi ↦ ?_⟩
  have him : i ∈ ({i₀} : Finset ι) := hi₀ ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ i, hfi⟩
  exact hne (Finset.mem_singleton.mp him)

/-! ### 1. Distance-dependent length bound (Theorem 7) -/

private def foldedBall {F : Type*} [Fintype F] [DecidableEq F] {n r : ℕ}
    {s : Set (Fin n)} [Fintype s] (u : s → (Fin r → F)) : Finset (s → (Fin r → F)) :=
  Finset.univ.filter fun v ↦ hammingDist u v ≤ 1

private lemma disjoint_foldedBall_of_three_le_hammingDist {F : Type*} [Fintype F]
    [DecidableEq F] {n r : ℕ} {s : Set (Fin n)} [Fintype s] {u w : s → (Fin r → F)}
    (huw : 3 ≤ hammingDist u w) : Disjoint (foldedBall u) (foldedBall w) := by
  rw [Finset.disjoint_left]; intro v hvu hvw
  simp only [foldedBall, Finset.mem_filter, Finset.mem_univ, true_and] at hvu hvw
  have htri := hammingDist_triangle u v w; rw [hammingDist_comm v w] at htri; omega

private lemma card_foldedBall {F : Type*} [Field F] [Fintype F] [DecidableEq F] {n r : ℕ}
    {s : Set (Fin n)} [Fintype s] (u : s → (Fin r → F)) :
    (foldedBall u).card = 1 + Fintype.card s * (Fintype.card F ^ r - 1) := by
  classical
  let α := Fin r → F; let φ : Unit ⊕ (s × {a : α // a ≠ 0}) → (s → α)
    | Sum.inl () => u
    | Sum.inr ⟨i, a⟩ => Function.update u i (u i + a.1)
  have hφ_inj : Function.Injective φ := by
    intro x y hxy; rcases x with ⟨⟩ | ⟨i, a⟩ <;> rcases y with ⟨⟩ | ⟨j, b⟩
    · rfl
    · exact absurd (by simpa [φ] using congrFun hxy j) b.2
    · exact absurd (by simpa [φ] using congrFun hxy i) a.2
    · have hij : i = j := by_contra fun hne ↦ a.2 (by
        simpa [φ, Function.update_self, Function.update_of_ne hne] using congrFun hxy i)
      subst hij; have hi := congrFun hxy i; simp only [φ, Function.update_self, add_right_inj] at hi
      exact congrArg Sum.inr (Prod.ext rfl (Subtype.ext hi))
  have hφ_mem : ∀ x, φ x ∈ foldedBall u := by
    intro x; simp only [foldedBall, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases x with ⟨⟩ | ⟨i, a⟩
    · simp [φ]
    · refine (Finset.card_le_card (t := {i}) fun j hj ↦ ?_).trans (by simp)
      rw [Finset.mem_singleton]; by_contra hne
      have hne_val := (Finset.mem_filter.mp hj).2; simp [φ, Function.update_of_ne hne] at hne_val
  have hφ_surj : ∀ v ∈ foldedBall u, ∃ x, φ x = v := by
    intro v hv
    simp only [foldedBall, Finset.mem_filter, Finset.mem_univ, true_and, hammingDist] at hv
    by_cases hvu : v = u
    · exact ⟨Sum.inl (), hvu.symm⟩
    · obtain ⟨i, hi_ne, hi_uniq⟩ := exists_unique_support_of_card_filter_le_one
        (fun h0 ↦ hvu (funext fun j ↦ sub_eq_zero.mp (congrFun h0 j)))
        (by convert hv using 2; ext j; simp [sub_ne_zero, ne_comm])
      refine ⟨Sum.inr ⟨i, ⟨v i - u i, hi_ne⟩⟩, funext fun j ↦ ?_⟩; by_cases hji : j = i
      · subst hji; simp [φ]
      · simp only [φ, Function.update_of_ne hji, sub_eq_zero.mp (hi_uniq j hji)]
  rw [← Finset.card_bij (s := (Finset.univ : Finset (Unit ⊕ (s × {a : α // a ≠ 0}))))
      (fun x _ ↦ φ x) (fun x _ ↦ hφ_mem x) (fun _ _ _ _ h ↦ hφ_inj h)
      (fun v hv ↦ by obtain ⟨x, rfl⟩ := hφ_surj v hv; exact ⟨x, Finset.mem_univ x, rfl⟩),
    Finset.card_univ, Fintype.card_sum, Fintype.card_unit, Fintype.card_prod,
    Fintype.card_subtype_compl, (Fintype.card_unique : Fintype.card {x : α // x = 0} = 1),
    Fintype.card_fun, Fintype.card_fin]

private lemma three_le_hammingDist_restrict_of_ncard_compl_eq_sub_three
    {F : Type*} [DecidableEq F] {n r : ℕ}
    {S : Set (Fin n → (Fin r → F))} (hd3 : 3 ≤ S.hammingMinDist)
    {s : Set (Fin n)} [Fintype s] (hsc : sᶜ.ncard = S.hammingMinDist - 3)
    {x y : S} (hxy : x ≠ y) :
    3 ≤ hammingDist (fun i : s ↦ x.1 i.1) (fun i : s ↦ y.1 i.1) := by
  classical
  have hd_le := Set.hammingMinDist_le x.2 y.2 (fun h ↦ hxy (Subtype.ext h))
  let F1 := Finset.univ.filter fun i : Fin n ↦ x.1 i ≠ y.1 i ∧ i ∈ s
  let F2 := Finset.univ.filter fun i : Fin n ↦ x.1 i ≠ y.1 i ∧ i ∉ s
  have hsplit : hammingDist x.1 y.1 = F1.card + F2.card := by
    have hunion : F1 ∪ F2 = Finset.univ.filter fun i : Fin n ↦ x.1 i ≠ y.1 i := by
      ext i; simp only [F1, F2, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases his : i ∈ s <;> simp [his]
    rw [hammingDist, ← hunion, Finset.card_union_of_disjoint (Finset.disjoint_left.mpr
      fun i hi1 hi2 ↦ (Finset.mem_filter.mp hi2).2.2 (Finset.mem_filter.mp hi1).2.2)]
  have hcard_s : F1.card = hammingDist (fun i : s ↦ x.1 i.1) (fun i : s ↦ y.1 i.1) := by
    rw [hammingDist]; refine Finset.card_bij
      (fun (i : Fin n) (hi : i ∈ F1) ↦ (⟨i, (Finset.mem_filter.mp hi).2.2⟩ : s))
      (fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2.1⟩)
      (fun _ _ _ _ h ↦ congrArg Subtype.val h)
      (fun i hi ↦ ⟨i.1, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2, i.2⟩, Subtype.ext rfl⟩)
  have hcard_sc : F2.card ≤ sᶜ.ncard := by
    rw [← Set.ncard_coe_finset]; exact Set.ncard_le_ncard fun i hi ↦ (Finset.mem_filter.mp hi).2.2
  omega

private lemma nat_ceiling_bound_of_sphere_packing {q r k c : ℕ}
    (hq : 2 ≤ q) (hr : 1 ≤ r) (hc : c = (k + r - 1) / r)
    (hpack : q ^ k * (1 + (c + 2) * (q ^ r - 1)) ≤ q ^ (r * (c + 2))) :
    c + 2 ≤ q ^ (r * c - k) * (q ^ r + 1) ∧
      q ^ (r * c - k) * (q ^ r + 1) ≤ q ^ (r - 1) * (q ^ r + 1) := by
  have hk_le_rc : k ≤ r * c := by
    have := Nat.div_add_mod (k + r - 1) r; have := Nat.mod_lt (k + r - 1) hr; rw [hc]; omega
  have hrc_lt : r * c < k + r := by
    rw [hc, mul_comm]; exact (Nat.div_mul_le_self (k + r - 1) r).trans_lt (by omega)
  set e := r * c - k; have he_le : e ≤ r - 1 := by omega
  rw [show q ^ (r * (c + 2)) = q ^ k * (q ^ e * q ^ (2 * r)) by
    rw [show r * (c + 2) = k + (e + 2 * r) by rw [mul_add]; omega, pow_add, pow_add]] at hpack
  have hcancel := Nat.le_of_mul_le_mul_left hpack (pow_pos (by omega) k)
  have hqr_pos : 1 ≤ q ^ r := Nat.one_le_pow r q (by omega)
  have hqe_le : q ^ e ≤ q ^ r - 1 := by
    have := Nat.pow_lt_pow_right (by omega : 1 < q) (by omega : e < r); omega
  have hmul_bound : (c + 2) * (q ^ r - 1) + 1 ≤ (q ^ e * (q ^ r + 1) + 1) * (q ^ r - 1) := by
    calc (c + 2) * (q ^ r - 1) + 1 = 1 + (c + 2) * (q ^ r - 1) := Nat.add_comm _ _
      _ ≤ q ^ e * ((q ^ r - 1) * (q ^ r + 1) + 1) := by
          rwa [show q ^ (2 * r) = (q ^ r - 1) * (q ^ r + 1) + 1 by
            rw [two_mul, pow_add]; zify [hqr_pos]; ring] at hcancel
      _ = (q ^ e * (q ^ r + 1)) * (q ^ r - 1) + q ^ e := by ring
      _ ≤ (q ^ e * (q ^ r + 1) + 1) * (q ^ r - 1) := by linarith
  have hqr_sub_pos : 0 < q ^ r - 1 := by
    have : 2 ≤ q ^ r := hq.trans (Nat.le_self_pow (by omega : r ≠ 0) q); omega
  have hlt_succ := Nat.lt_of_mul_lt_mul_right (by omega :
    (c + 2) * (q ^ r - 1) < (q ^ e * (q ^ r + 1) + 1) * (q ^ r - 1))
  exact ⟨by omega, Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) he_le)⟩

/-- **Theorem 7 (`\label{th bound on n by d}`)**: sphere-packing length bound for any (linear or
nonlinear) folded code `S ⊆ Fin n → (Fin r → F)` over `F_q` of size `q^k` and minimum folded
Hamming distance `d = n - ⌈k / r⌉ + 1 ≥ 3`. -/
theorem length_le_of_hammingMinDist_eq {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {n r k : ℕ} (S : Set (Fin n → (Fin r → F)))
    (hcard : S.ncard = Fintype.card F ^ k) (hr : 1 ≤ r) (hk1 : 1 ≤ k) (hkn : k ≤ r * n)
    (hd3 : 3 ≤ S.hammingMinDist) (hd_eq : S.hammingMinDist = n - (k + r - 1) / r + 1) :
    n ≤ S.hammingMinDist - 3 +
        Fintype.card F ^ (r * ((k + r - 1) / r) - k) * (Fintype.card F ^ r + 1) ∧
      S.hammingMinDist - 3 +
          Fintype.card F ^ (r * ((k + r - 1) / r) - k) * (Fintype.card F ^ r + 1) ≤
        S.hammingMinDist - 3 + Fintype.card F ^ (r - 1) * (Fintype.card F ^ r + 1) ∧
      (k + r - 1) / r ≤
        Fintype.card F ^ (r * ((k + r - 1) / r) - k) * (Fintype.card F ^ r + 1) - 2 ∧
      Fintype.card F ^ (r * ((k + r - 1) / r) - k) * (Fintype.card F ^ r + 1) - 2 ≤
        Fintype.card F ^ (r - 1) * (Fintype.card F ^ r + 1) - 2 := by
  classical
  set q := Fintype.card F; have hq : 2 ≤ q := Fintype.one_lt_card
  set c := (k + r - 1) / r; have hc_pos : 1 ≤ c := Nat.div_pos (by omega) hr
  have hc_le_n : c ≤ n := by
    rw [Nat.div_le_iff_le_mul_add_pred hr]; have := Nat.mul_comm n r; omega
  have hle_univ : n - (S.hammingMinDist - 3) ≤ (Set.univ : Set (Fin n)).ncard := by
    rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]; omega
  obtain ⟨s, -, hs_card⟩ := Set.exists_subset_card_eq hle_univ
  have hsc : sᶜ.ncard = S.hammingMinDist - 3 := by
    have hsum := Set.ncard_add_ncard_compl s
    rw [Nat.card_eq_fintype_card, Fintype.card_fin, hs_card] at hsum; omega
  let _ := Fintype.ofFinite s; let _ := Fintype.ofFinite S
  have hs_fin : Fintype.card s = n - (S.hammingMinDist - 3) := by
    rw [Set.fintypeCard_eq_ncard, hs_card]
  have hunion_card :
      ((Finset.univ : Finset S).biUnion fun x ↦ foldedBall (fun i : s ↦ x.1 i.1)).card =
      q ^ k * (1 + (n - (S.hammingMinDist - 3)) * (q ^ r - 1)) := by
    rw [Finset.card_biUnion (fun _ _ _ _ hxy ↦ disjoint_foldedBall_of_three_le_hammingDist
      (three_le_hammingDist_restrict_of_ncard_compl_eq_sub_three hd3 hsc hxy)),
      Finset.sum_congr rfl fun x _ ↦ by rw [card_foldedBall, hs_fin],
      Finset.sum_const, Finset.card_univ, Set.fintypeCard_eq_ncard, hcard, smul_eq_mul]
  have hpack_raw : q ^ k * (1 + (n - (S.hammingMinDist - 3)) * (q ^ r - 1)) ≤
      q ^ (r * (n - (S.hammingMinDist - 3))) := by
    rw [← hunion_card]; refine (Finset.card_le_univ _).trans_eq ?_
    rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, ← pow_mul, hs_fin]
  rw [show n - (S.hammingMinDist - 3) = c + 2 by omega] at hpack_raw
  obtain ⟨hb1, hb2⟩ := nat_ceiling_bound_of_sphere_packing hq hr rfl hpack_raw; subst c; omega

/-- **Theorem 7 (linear QMDS specialization)**: upper bound on block length `n` for any linear
QMDS code `C` of minimum distance `d ≥ 3` over `F_q`. -/
theorem IsQMDS.length_le_of_three_le_foldedMinDist {F : Type*} [Field F] [Fintype F]
    {n r : ℕ} {C : LinearArrayCode F (Fin n) (Fin r)}
    (hC : IsQMDS C) (hd3 : 3 ≤ foldedMinDist C) :
    let k := Module.finrank F C; let q := Fintype.card F
    n ≤ foldedMinDist C - 3 + q ^ (r * ((k + r - 1) / r) - k) * (q ^ r + 1) ∧
      foldedMinDist C - 3 + q ^ (r * ((k + r - 1) / r) - k) * (q ^ r + 1) ≤
        foldedMinDist C - 3 + q ^ (r - 1) * (q ^ r + 1) ∧
      (k + r - 1) / r ≤ q ^ (r * ((k + r - 1) / r) - k) * (q ^ r + 1) - 2 ∧
      q ^ (r * ((k + r - 1) / r) - k) * (q ^ r + 1) - 2 ≤ q ^ (r - 1) * (q ^ r + 1) - 2 := by
  classical
  rcases hC with ⟨hr, hne, hd⟩; have : Nontrivial C := Submodule.nontrivial_iff_ne_bot.mpr hne
  set k := Module.finrank F C
  have hk_pos : 1 ≤ k := Module.finrank_pos
  have hkn : k ≤ r * n := finrank_le_mul C
  have hcard : (C : Set (Fin n → (Fin r → F))).ncard = Fintype.card F ^ k := by
    rw [← Nat.card_coe_set_eq, ← natCard_foldedCode]; rfl
  have hceil : (k + r - 1) / r = (k - 1) / r + 1 := by
    rw [show k + r - 1 = (k - 1) + 1 * r by omega, Nat.add_mul_div_right _ _ hr]
  have hceil_le : (k + r - 1) / r ≤ n := by
    rw [Nat.div_le_iff_le_mul_add_pred hr]; omega
  simpa only [foldedMinDist_eq_hammingMinDist] using
    length_le_of_hammingMinDist_eq (C : Set (Fin n → (Fin r → F))) hcard hr hk_pos hkn
      (by rwa [← foldedMinDist_eq_hammingMinDist])
      (by rw [← foldedMinDist_eq_hammingMinDist, hd]; omega)

/-! ### 2. Field-size bounds for dually QMDS codes (Theorem 8) -/

/-- **Theorem 8, Item 1 (`\label{439}`)**: if `C` is dually QMDS of type `[n, r, k, d]` over `F_q`
with `k > r`, then `d ≤ q^r - 1 + ⌊(q^r - 1) / (q^ε - 1)⌋` where `ε = r - (r ⌈k / r⌉ - k)`. -/
theorem IsDuallyQMDS.foldedMinDist_le {F : Type*} [Field F] [Fintype F] {n r : ℕ}
    {C : LinearArrayCode F (Fin n) (Fin r)} (hC : IsDuallyQMDS C)
    (hrk : r < Module.finrank F C) :
    let k := Module.finrank F C; let q := Fintype.card F; let ε := r - (r * ((k + r - 1) / r) - k)
    foldedMinDist C ≤ q ^ r - 1 + (q ^ r - 1) / (q ^ ε - 1) := by
  intro k q ε; have hr := hC.1.1; have hq : 2 ≤ q := Fintype.one_lt_card
  have hd_eq : foldedMinDist C = n - (k - 1) / r := hC.1.2.2; have hk_lt : k < r * n := by
    have : Nontrivial (foldedDual C) := Submodule.nontrivial_iff_ne_bot.mpr hC.2.2.1
    have : 0 < Module.finrank F (foldedDual C) := Module.finrank_pos
    have hsum := finrank_add_finrank_foldedDual C; omega
  have hceil_eq : (k + r - 1) / r = (k - 1) / r + 1 := by
    rw [show k + r - 1 = (k - 1) + 1 * r by omega, Nat.add_mul_div_right _ _ hr]
  have hceil_le : (k + r - 1) / r ≤ n := by
    rw [Nat.div_le_iff_le_mul_add_pred hr]; have := Nat.mul_comm n r; omega
  rw [hceil_eq] at hceil_le; have hk_le_rc : k ≤ r * ((k - 1) / r + 1) := by
    have hmod := Nat.div_add_mod (k + r - 1) r; have hrem := Nat.mod_lt (k + r - 1) hr
    rw [hceil_eq] at hmod; omega
  have hrc_lt : r * ((k - 1) / r + 1) < k + r := by
    rw [← hceil_eq, mul_comm]; exact (Nat.div_mul_le_self (k + r - 1) r).trans_lt (by omega)
  have hε_pos : 1 ≤ ε := by dsimp only [ε]; rw [hceil_eq]; omega
  have hε_eq : k - r * (n - foldedMinDist C) = ε := by
    rw [hd_eq, Nat.sub_sub_self (by omega)]; dsimp only [ε]
    rw [hceil_eq, mul_add, mul_one]; rw [mul_add, mul_one] at hk_le_rc hrc_lt; omega
  have hd_succ_le : foldedMinDist C + 1 ≤ n := by
    have : 1 ≤ (k - 1) / r := by rw [Nat.le_div_iff_mul_le hr, one_mul]; omega
    rw [hd_eq]; omega
  have hnonneg : (0 : ℤ) ≤
      duallyQMDSWeightFormula q n r k (foldedMinDist C) (foldedMinDist C + 1) :=
    (hC.foldedWeightDist_eq.2.2 (foldedMinDist C + 1) (Nat.le_succ _) hd_succ_le) ▸
      Nat.cast_nonneg _
  rw [duallyQMDSWeightFormula_def, show foldedMinDist C + 1 - foldedMinDist C + 1 = 2 by omega,
    Finset.sum_range_succ, Finset.sum_range_one] at hnonneg
  simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one, one_mul, add_zero, pow_one,
    Nat.choose_one_right, Nat.cast_add, neg_mul, ← sub_eq_add_neg] at hnonneg
  have hsum_nonneg :=
    nonneg_of_mul_nonneg_right hnonneg (Nat.cast_pos.mpr (Nat.choose_pos hd_succ_le))
  rw [show k - r * (n - (foldedMinDist C + 1)) = ε + r by
    have : r * (n - foldedMinDist C) = r * (n - (foldedMinDist C + 1)) + r := by
      rw [← show n - (foldedMinDist C + 1) + 1 = n - foldedMinDist C by omega, mul_add, mul_one]
    omega, show n - (foldedMinDist C + 1) + 1 = n - foldedMinDist C by omega, hε_eq]
    at hsum_nonneg
  have hqr_pos : 1 ≤ q ^ r := Nat.one_le_pow r q (by omega)
  have hqε_pos : 1 ≤ q ^ ε := Nat.one_le_pow ε q (by omega)
  have hnat_ineq : (foldedMinDist C + 1) * (q ^ ε - 1) ≤
      q ^ r * (q ^ ε - 1) + (q ^ r - 1) := by
    rw [show q ^ r * (q ^ ε - 1) + (q ^ r - 1) = q ^ (ε + r) - 1 by
      rw [pow_add, mul_comm (q ^ ε) (q ^ r)]
      zify [hqr_pos, hqε_pos, Nat.mul_pos hqr_pos hqε_pos]; ring]
    zify [hqε_pos, Nat.one_le_pow (ε + r) q (by omega)]; linarith
  have hqε_sub_pos : 0 < q ^ ε - 1 := by
    have : 2 ≤ q ^ ε := hq.trans (Nat.le_self_pow (by omega : ε ≠ 0) q); omega
  have hle_div := (Nat.le_div_iff_mul_le hqε_sub_pos).mpr
    (show (foldedMinDist C + 1 - q ^ r) * (q ^ ε - 1) ≤ q ^ r - 1 by rw [Nat.sub_mul]; omega)
  omega

/-- **Theorem 8, Item 2 (`\label{439}`)**: if `C` is dually QMDS of type `[n, r, k, d]` over `F_q`
with `k < r * (n - 1)`, then `d^⊥ = ⌈(k + 1) / r⌉ ≤ q^r - 1 + ⌊(q^r - 1) / (q^δ - 1)⌋` where
`δ = r - (k - r ⌊k / r⌋)`. -/
theorem IsDuallyQMDS.foldedMinDist_foldedDual_eq_and_le {F : Type*} [Field F] [Fintype F]
    {n r : ℕ} {C : LinearArrayCode F (Fin n) (Fin r)} (hC : IsDuallyQMDS C)
    (hkr : Module.finrank F C < r * (n - 1)) :
    let k := Module.finrank F C; let q := Fintype.card F; let δ := r - (k - r * (k / r))
    foldedMinDist (foldedDual C) = (k + r) / r ∧
      foldedMinDist (foldedDual C) ≤ q ^ r - 1 + (q ^ r - 1) / (q ^ δ - 1) := by
  intro k q δ; have hr := hC.1.1; have hfin2 := finrank_foldedDual C
  have hCdual : IsDuallyQMDS (foldedDual C) :=
    ⟨hC.2, hr, by rw [foldedDual_foldedDual]; exact hC.1.2⟩
  have hbound := hCdual.foldedMinDist_le (by
    have hsub : r * (n - 1) = r * n - r := by rw [Nat.mul_sub, mul_one]
    rw [hfin2]; omega)
  dsimp only at hbound; set k2 := Module.finrank F (foldedDual C)
  have hk2_pos : 1 ≤ k2 := by
    have : Nontrivial (foldedDual C) := Submodule.nontrivial_iff_ne_bot.mpr hC.2.2.1
    exact Module.finrank_pos
  have hq_lt : k / r < n := by
    rw [Nat.div_lt_iff_lt_mul hr]
    have : r * (n - 1) ≤ r * n := Nat.mul_le_mul_left r (Nat.sub_le n 1)
    have := Nat.mul_comm n r; omega
  have hmod := (Nat.div_add_mod k r).symm; have hrem := Nat.mod_lt k hr
  have hdiv_pred : (k2 - 1) / r = n - 1 - k / r := by
    have hnum : k2 - 1 = (r - 1 - k % r) + (n - 1 - k / r) * r := by
      have hrn : r * n = r * (k / r + 1 + (n - 1 - k / r)) := congrArg (r * ·) (by omega)
      rw [hfin2, hrn, mul_add, mul_add, mul_one, mul_comm r (n - 1 - k / r)]; omega
    rw [hnum, Nat.add_mul_div_right _ _ hr, Nat.div_eq_of_lt (by omega), zero_add]
  have hceil2 : (k2 + r - 1) / r = n - k / r := by
    rw [show k2 + r - 1 = (k2 - 1) + 1 * r by omega, Nat.add_mul_div_right _ _ hr, hdiv_pred]; omega
  have hδ_eq : r - (r * ((k2 + r - 1) / r) - k2) = δ := by
    rw [hceil2, hfin2, Nat.mul_sub r n (k / r)]
    dsimp only [δ]; change r - (r * n - r * (k / r) - (r * n - k)) = r - (k - r * (k / r)); omega
  rw [hδ_eq] at hbound
  refine ⟨?_, hbound⟩
  have hsub_eq : n - (n - (1 + k / r)) = 1 + k / r :=
    Nat.sub_sub_self (Nat.one_add (k / r) ▸ Nat.succ_le_of_lt hq_lt)
  rw [hC.2.2.2, hdiv_pred, Nat.sub_sub, hsub_eq, Nat.add_div_right k hr, add_comm]

/-- **Theorem 8, Item 3 (`r ∣ k` case, `\label{439}`)**: a dually QMDS code of type `[n, r, k, d]`
over `F_q` with `r < k < r(n - 1)` and `r ∣ k` satisfies `n ≤ 2q^r - 2`. -/
theorem IsDuallyQMDS.length_le_of_dvd {F : Type*} [Field F] [Fintype F] {n r : ℕ}
    {C : LinearArrayCode F (Fin n) (Fin r)} (hC : IsDuallyQMDS C)
    (hrk : r < Module.finrank F C) (hkr : Module.finrank F C < r * (n - 1))
    (hdvd : r ∣ Module.finrank F C) :
    n ≤ 2 * Fintype.card F ^ r - 2 := by
  set k := Module.finrank F C; set q := Fintype.card F
  have hr := hC.1.1; have h1 := hC.foldedMinDist_le hrk
  have h2 := (hC.foldedMinDist_foldedDual_eq_and_le hkr).2; dsimp only at h1 h2
  have hqr_ge : 2 ≤ q ^ r :=
    (Fintype.one_lt_card : 1 < q).trans_le (Nat.le_self_pow (by omega : r ≠ 0) q)
  obtain ⟨m, hkm⟩ := hdvd; change k = r * m at hkm
  have hm_pos : 1 ≤ m := by rcases m with _ | m <;> simp_all
  have hceil : (Module.finrank F C + r - 1) / r = m := by
    change (k + r - 1) / r = m
    rw [show k + r - 1 = (r - 1) + m * r by rw [hkm, mul_comm r m]; omega,
      Nat.add_mul_div_right _ _ hr, Nat.div_eq_of_lt (by omega), zero_add]
  have hdiv_eq : Module.finrank F C / r = m := by change k / r = m; rw [hkm, Nat.mul_div_right m hr]
  have hε : r - (r * ((Module.finrank F C + r - 1) / r) - Module.finrank F C) = r := by
    rw [hceil]; change r - (r * m - k) = r; rw [← hkm, Nat.sub_self, Nat.sub_zero]
  have hδ : r - (Module.finrank F C - r * (Module.finrank F C / r)) = r := by
    rw [hdiv_eq]; change r - (k - r * m) = r; rw [← hkm, Nat.sub_self, Nat.sub_zero]
  have hqr_ge' : 2 ≤ Fintype.card F ^ r := hqr_ge
  simp only [hε, hδ, Nat.div_self (by omega : 0 < Fintype.card F ^ r - 1)] at h1 h2
  have hsum := (isFoldedMDS_iff_foldedMinDist_add_foldedDual hr hC.1.2.1 hC.2.2.1).mp
    ⟨hC.1, ⟨m, hkm⟩⟩; dsimp only [q, k] at h1 h2 hsum ⊢; omega

/-- **Theorem 8, Item 3 (`¬ r ∣ k` case, `\label{439}`)**: a dually QMDS code of type
`[n, r, k, d]` over `F_q` with `r < k < r(n - 1)` and `¬ r ∣ k` satisfies
`n ≤ 2q^r - 3 + ⌊(q^r - 1)/(q^ε - 1)⌋ + ⌊(q^r - 1)/(q^δ - 1)⌋`. -/
theorem IsDuallyQMDS.length_le_of_not_dvd {F : Type*} [Field F] [Fintype F] {n r : ℕ}
    {C : LinearArrayCode F (Fin n) (Fin r)} (hC : IsDuallyQMDS C)
    (hrk : r < Module.finrank F C) (hkr : Module.finrank F C < r * (n - 1))
    (hndvd : ¬ r ∣ Module.finrank F C) :
    let k := Module.finrank F C; let q := Fintype.card F; let ε := r - (r * ((k + r - 1) / r) - k)
    let δ := r - (k - r * (k / r))
    n ≤ 2 * q ^ r - 3 + (q ^ r - 1) / (q ^ ε - 1) + (q ^ r - 1) / (q ^ δ - 1) := by
  intro k q ε δ; have hr := hC.1.1; have h1 := hC.foldedMinDist_le hrk
  have h2 := (hC.foldedMinDist_foldedDual_eq_and_le hkr).2; dsimp only [q, k, ε, δ] at h1 h2 ⊢
  have hqr_ge : 2 ≤ Fintype.card F ^ r :=
    (Fintype.one_lt_card : 1 < Fintype.card F).trans_le (Nat.le_self_pow (by omega : r ≠ 0) _)
  have hsum :=
    (isDuallyQMDS_and_not_dvd_iff_foldedMinDist_add_foldedDual hr hC.1.2.1 hC.2.2.1).mp ⟨hC, hndvd⟩
  omega

/-! ### 3. Subcodes of QMDS codes and unrestricted length-`n` distance-`2` QMDS codes -/

/-- **Proposition 35 (`\label{prop qmds subcode is qmds}`)**: if `C` is a QMDS code of type
`[n, r, k, d]` and `C' ≤ C` has dimension `k'` satisfying `r (⌈k / r⌉ - 1) < k' < k`, then `C'`
is QMDS of type `[n, r, k', d]`. -/
theorem IsQMDS.of_subcode {F : Type*} [Field F] {n r : ℕ}
    {C C' : LinearArrayCode F (Fin n) (Fin r)} (hC : IsQMDS C) (hle : C' ≤ C)
    (hk'_lo : r * ((Module.finrank F C + r - 1) / r - 1) < Module.finrank F C')
    (hk'_hi : Module.finrank F C' < Module.finrank F C) :
    IsQMDS C' ∧ foldedMinDist C' = foldedMinDist C := by
  rcases hC with ⟨hr, -, hd⟩; set k := Module.finrank F C; set k' := Module.finrank F C'
  have hC'_ne : C' ≠ ⊥ := fun hbot ↦ by
    have : k' = 0 := by dsimp only [k']; rw [hbot]; simp
    omega
  have hd_le_d' : foldedMinDist C ≤ foldedMinDist C' :=
    (le_foldedMinDist_iff hC'_ne).mpr fun c hc hc0 ↦ foldedMinDist_le_foldedWeight (hle hc) hc0
  have hd'_le : foldedMinDist C' ≤ n - (k' - 1) / r := folded_singleton_bound_dist hC'_ne hr
  rw [show (k + r - 1) / r = (k - 1) / r + 1 by
    rw [show k + r - 1 = (k - 1) + 1 * r by omega, Nat.add_mul_div_right _ _ hr],
    Nat.add_sub_cancel] at hk'_lo
  have hdiv_eq : (k' - 1) / r = (k - 1) / r := by
    have := Nat.div_le_div_right (a := k' - 1) (b := k - 1) (c := r) (by omega)
    have : (k - 1) / r ≤ (k' - 1) / r := by rw [Nat.le_div_iff_mul_le hr, mul_comm]; omega
    omega
  exact ⟨⟨hr, hC'_ne, (by omega : foldedMinDist C' = foldedMinDist C).trans
    (hd.trans (by rw [hdiv_eq]))⟩, by omega⟩

/-- The folded repetition code of length `n` and folding parameter `r` over `F`, consisting of
all constant block vectors `fun _ : Fin n ↦ v`. -/
noncomputable def foldedRepetitionCode (F : Type*) [Field F] (n r : ℕ) :
    LinearArrayCode F (Fin n) (Fin r) :=
  LinearMap.range (LinearMap.pi fun _ : Fin n ↦ LinearMap.id (R := F) (M := Fin r → F))

/-- The folded single parity-check code `foldedDual (foldedRepetitionCode F n r)` of type
`[n, r, r(n - 1), 2]` over any field `F`. -/
noncomputable def foldedSingleParityCheckCode (F : Type*) [Field F] (n r : ℕ) :
    LinearArrayCode F (Fin n) (Fin r) :=
  foldedDual (foldedRepetitionCode F n r)

theorem mem_foldedRepetitionCode_iff {F : Type*} [Field F] {n r : ℕ}
    {c : Fin n → (Fin r → F)} :
    c ∈ foldedRepetitionCode F n r ↔ ∃ v : Fin r → F, ∀ i : Fin n, c i = v := by
  rw [foldedRepetitionCode, LinearMap.mem_range]
  exact ⟨fun ⟨v, hv⟩ ↦ ⟨v, fun i ↦ (congrFun hv i).symm⟩,
    fun ⟨v, hv⟩ ↦ ⟨v, funext fun i ↦ (hv i).symm⟩⟩

theorem mem_foldedSingleParityCheckCode_iff {F : Type*} [Field F] {n r : ℕ}
    {c : Fin n → (Fin r → F)} :
    c ∈ foldedSingleParityCheckCode F n r ↔ ∑ i : Fin n, c i = 0 := by
  rw [foldedSingleParityCheckCode, mem_foldedDual]; constructor
  · intro h; ext a; have hv := h (fun _ : Fin n ↦ Pi.single a 1)
      (mem_foldedRepetitionCode_iff.mpr ⟨Pi.single a 1, fun _ ↦ rfl⟩)
    simp only [dotProduct, Pi.single_apply, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hv; simpa [Finset.sum_apply] using hv
  · intro hsum u hu; obtain ⟨v, hv⟩ := mem_foldedRepetitionCode_iff.mp hu
    simp_rw [hv, dotProduct_comm v, ← sum_dotProduct]; rw [hsum, zero_dotProduct]

theorem finrank_foldedRepetitionCode (F : Type*) [Field F] {n r : ℕ} (hn : 1 ≤ n) :
    Module.finrank F (foldedRepetitionCode F n r) = r := by
  rw [foldedRepetitionCode, LinearMap.finrank_range_of_inj (fun _ _ hvw ↦ congrFun hvw ⟨0, hn⟩),
    Module.finrank_fintype_fun_eq_card, Fintype.card_fin]

theorem finrank_foldedSingleParityCheckCode (F : Type*) [Field F] {n r : ℕ} (hn : 1 ≤ n) :
    Module.finrank F (foldedSingleParityCheckCode F n r) = r * (n - 1) := by
  rw [foldedSingleParityCheckCode, finrank_foldedDual, finrank_foldedRepetitionCode F hn,
    Nat.mul_sub, mul_one]

theorem foldedMinDist_foldedSingleParityCheckCode (F : Type*) [Field F] {n r : ℕ}
    (hn : 2 ≤ n) (hr : 1 ≤ r) :
    foldedMinDist (foldedSingleParityCheckCode F n r) = 2 := by
  classical
  have hne : foldedSingleParityCheckCode F n r ≠ ⊥ := fun hbot ↦ by
    have h0 := finrank_foldedSingleParityCheckCode F (n := n) (r := r) (by omega)
    rw [hbot, finrank_bot] at h0; have := Nat.mul_pos hr (by omega : 0 < n - 1); omega
  refine le_antisymm ?_ ((le_foldedMinDist_iff hne).mpr fun c hc hc0 ↦ by_contra fun hlt ↦ ?_)
  · let i0 : Fin n := ⟨0, by omega⟩; let i1 : Fin n := ⟨1, by omega⟩
    have hi01 : i0 ≠ i1 := by intro h; simp [i0, i1] at h
    let v : Fin r → F := Pi.single ⟨0, hr⟩ 1
    let c : Fin n → (Fin r → F) := fun i ↦ if i = i0 then v else if i = i1 then -v else 0
    have hc_mem : c ∈ foldedSingleParityCheckCode F n r := by
      rw [mem_foldedSingleParityCheckCode_iff,
        ← Finset.sum_subset (Finset.subset_univ ({i0, i1} : Finset (Fin n)))]
      · rw [Finset.sum_pair hi01]; simp [c, hi01.symm]
      · intro i _ hi; rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
        simp [c, hi.1, hi.2]
    have hwt : foldedWeight c ≤ 2 := by
      rw [foldedWeight_eq_card_filter]
      refine (Finset.card_le_card (t := {i0, i1}) fun i hi ↦ ?_).trans Finset.card_le_two
      rw [Finset.mem_insert, Finset.mem_singleton]; by_contra hnot; rw [not_or] at hnot
      have hne_i := (Finset.mem_filter.mp hi).2; simp [c, hnot.1, hnot.2] at hne_i
    exact (foldedMinDist_le_foldedWeight hc_mem (fun h0 ↦ by
      have := congrFun (congrFun h0 i0) ⟨0, hr⟩; simp [c, v] at this)).trans hwt
  · rw [mem_foldedSingleParityCheckCode_iff] at hc
    obtain ⟨i₀, hci₀, huniq⟩ := exists_unique_support_of_card_filter_le_one hc0
      (by rw [← foldedWeight_eq_card_filter]; omega)
    rw [Finset.sum_eq_single i₀ (fun i _ hi ↦ huniq i hi) (fun h ↦ absurd (Finset.mem_univ _) h)]
      at hc; exact hci₀ hc

/-- **Corollary 36 (`\label{cor unrestricted qmds codes d=2}`, MDS code)**: over any field `F` with
`2 ≤ n` and `1 ≤ r`, `foldedSingleParityCheckCode F n r` is a linear MDS code of type
`[n, r, r(n - 1), 2]`. -/
theorem isFoldedMDS_foldedSingleParityCheckCode (F : Type*) [Field F] {n r : ℕ}
    (hn : 2 ≤ n) (hr : 1 ≤ r) : IsFoldedMDS (foldedSingleParityCheckCode F n r) := by
  have hfin := finrank_foldedSingleParityCheckCode F (n := n) (r := r) (by omega)
  have hd := foldedMinDist_foldedSingleParityCheckCode F hn hr
  have hne : foldedSingleParityCheckCode F n r ≠ ⊥ := fun hbot ↦ by
    rw [← not_ne_iff, ← foldedMinDist_pos_iff] at hbot; omega
  refine ⟨⟨hr, hne, ?_⟩, hfin ▸ dvd_mul_right r (n - 1)⟩
  rw [hd, hfin, show r * (n - 1) - 1 = (r - 1) + (n - 2) * r by
    rw [show n - 1 = (n - 2) + 1 by omega, mul_add, mul_one, mul_comm r (n - 2)]; omega,
    Nat.add_mul_div_right _ _ hr, Nat.div_eq_of_lt (by omega), zero_add]; omega

/-- **Corollary 36 (`\label{cor unrestricted qmds codes d=2}`, subcode family)**: for any field `F`,
`2 ≤ n`, `1 ≤ r`, and any subcode `C' ≤ foldedSingleParityCheckCode F n r` with dimension
`r(n - 2) < dim(C') < r(n - 1)`, `C'` is a QMDS code of type `[n, r, dim(C'), 2]`. -/
theorem isQMDS_subcode_foldedSingleParityCheckCode {F : Type*} [Field F] {n r : ℕ}
    (hn : 2 ≤ n) (hr : 1 ≤ r) {C' : LinearArrayCode F (Fin n) (Fin r)}
    (hle : C' ≤ foldedSingleParityCheckCode F n r) (hk'_lo : r * (n - 2) < Module.finrank F C')
    (hk'_hi : Module.finrank F C' < r * (n - 1)) :
    IsQMDS C' ∧ foldedMinDist C' = 2 := by
  have hMDS := isFoldedMDS_foldedSingleParityCheckCode F hn hr
  have hfin := finrank_foldedSingleParityCheckCode F (n := n) (r := r) (by omega)
  have hceil : (Module.finrank F (foldedSingleParityCheckCode F n r) + r - 1) / r - 1 = n - 2 := by
    rw [hfin, show r * (n - 1) + r - 1 = (r - 1) + (n - 1) * r by rw [mul_comm r (n - 1)]; omega,
      Nat.add_mul_div_right _ _ hr, Nat.div_eq_of_lt (by omega), zero_add]; omega
  have hsub := hMDS.1.of_subcode hle (by rwa [hceil]) (by rwa [hfin])
  rwa [foldedMinDist_foldedSingleParityCheckCode F hn hr] at hsub

/-! ### 4. Shared matrix helpers for explicit binary constructions and examples -/

private noncomputable def genCodeword {n r k : ℕ}
    (G : Matrix (Fin k) (Fin n × Fin r) (ZMod 2)) (a : Fin k → ZMod 2) :
    Fin n → (Fin r → ZMod 2) :=
  (arrayFlattenLinearEquiv (ZMod 2) (Fin n) (Fin r)).symm (a ᵥ* G)

private lemma genCodeword_zero {n r k : ℕ} (G : Matrix (Fin k) (Fin n × Fin r) (ZMod 2)) :
    genCodeword G 0 = 0 := by simp [genCodeword]

private lemma ne_bot_of_finrank_eq_succ {n r k : ℕ}
    {C : LinearArrayCode (ZMod 2) (Fin n) (Fin r)} (h : Module.finrank (ZMod 2) C = k + 1) :
    C ≠ ⊥ := by intro hbot; rw [hbot] at h; simp at h

private lemma isFoldedGeneratorMatrix_comap {n r k : ℕ}
    (G : Matrix (Fin k) (Fin n × Fin r) (ZMod 2)) :
    IsFoldedGeneratorMatrix G (G.generatedBy.comap
      (arrayFlattenLinearEquiv (ZMod 2) (Fin n) (Fin r)).toLinearMap) := by
  rw [isFoldedGeneratorMatrix_def, flattenCode_def, Submodule.map_comap_eq_of_surjective
      (arrayFlattenLinearEquiv (ZMod 2) (Fin n) (Fin r)).surjective]

private lemma mem_code_of_isFoldedGeneratorMatrix {n r k : ℕ}
    {G : Matrix (Fin k) (Fin n × Fin r) (ZMod 2)} {C : LinearArrayCode (ZMod 2) (Fin n) (Fin r)}
    (hG : IsFoldedGeneratorMatrix G C) (a : Fin k → ZMod 2) :
    genCodeword G a ∈ C := by
  rw [genCodeword, ← mem_flattenCode, ← hG.eq, Matrix.mem_generatedBy_iff]; exact ⟨a, rfl⟩

private lemma finrank_eq_of_vecMul_eq_zero {n r k : ℕ}
    {G : Matrix (Fin k) (Fin n × Fin r) (ZMod 2)} {C : LinearArrayCode (ZMod 2) (Fin n) (Fin r)}
    (hG : IsFoldedGeneratorMatrix G C) (hinj : ∀ a : Fin k → ZMod 2, a ᵥ* G = 0 → a = 0) :
    Module.finrank (ZMod 2) C = k := by
  have hli : LinearIndependent (ZMod 2) G.row := by
    rw [Fintype.linearIndependent_iff]; intro a ha i; refine congrFun (hinj a (funext fun p ↦ ?_)) i
    simpa [Matrix.vecMul, dotProduct, Finset.sum_apply, mul_comm] using congrFun ha p
  rw [← hG.rank_eq, Matrix.rank_eq_finrank_span_row, finrank_span_eq_card hli, Fintype.card_fin]

private lemma blockCols_rank_eq_of_mulVec_eq_zero {m n r : ℕ}
    (H : Matrix (Fin m) (Fin n × Fin r) (ZMod 2)) (I : Finset (Fin n))
    (hinj : ∀ y : (I × Fin r) → ZMod 2, blockCols H I *ᵥ y = 0 → y = 0) :
    (blockCols H I).rank = r * I.card := by
  have hlin := (blockCols H I).mulVecLin.finrank_range_add_finrank_ker
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_prod, Fintype.card_coe,
    Fintype.card_fin, mul_comm] at hlin
  have hker : LinearMap.ker (blockCols H I).mulVecLin = ⊥ :=
    (Submodule.eq_bot_iff _).mpr fun y hy ↦
      hinj y (by simpa [Matrix.mulVecLin_apply] using LinearMap.mem_ker.mp hy)
  have htr : (blockCols H I).mulVecLin = (blockCols H I)ᵀ.vecMulLinear := by
    ext v j; simp [Matrix.mulVec, dotProduct]
  rw [hker, finrank_bot, add_zero, htr, ← Matrix.generatedBy_def,
    Matrix.finrank_generatedBy, Matrix.rank_transpose] at hlin
  exact hlin

private lemma blockCols_rank_singleton_two {m n : ℕ}
    (H : Matrix (Fin m) (Fin n × Fin 2) (ZMod 2)) (i : Fin n)
    (hinj : ∀ y0 y1 : ZMod 2, (∀ row : Fin m, H row (i, 0) * y0 + H row (i, 1) * y1 = 0) →
      y0 = 0 ∧ y1 = 0) :
    (blockCols H {i}).rank = 2 * ({i} : Finset (Fin n)).card := by
  refine blockCols_rank_eq_of_mulVec_eq_zero H {i} fun y hy ↦ ?_
  have hres := hinj (y (⟨i, Finset.mem_singleton_self i⟩, 0))
    (y (⟨i, Finset.mem_singleton_self i⟩, 1)) fun row ↦ by
      have hr := congrFun hy row
      simp only [Matrix.mulVec, dotProduct, blockCols_apply, Fintype.sum_prod_type,
        Fin.sum_univ_two, Finset.univ_unique, Finset.sum_singleton, Pi.zero_apply] at hr
      exact hr
  ext ⟨⟨j, hj⟩, b⟩; rw [Finset.mem_singleton] at hj; subst hj; fin_cases b <;> simp [hres.1, hres.2]

private lemma blockCols_rank_pair_two {m n : ℕ}
    (H : Matrix (Fin m) (Fin n × Fin 2) (ZMod 2)) {i j : Fin n} (hij : i ≠ j)
    (hinj : ∀ y0 y1 y2 y3 : ZMod 2, (∀ row : Fin m, H row (i, 0) * y0 + H row (i, 1) * y1 +
        H row (j, 0) * y2 + H row (j, 1) * y3 = 0) →
      y0 = 0 ∧ y1 = 0 ∧ y2 = 0 ∧ y3 = 0) :
    (blockCols H {i, j}).rank = 2 * ({i, j} : Finset (Fin n)).card := by
  refine blockCols_rank_eq_of_mulVec_eq_zero H {i, j} fun y hy ↦ ?_
  have hi_mem : i ∈ ({i, j} : Finset (Fin n)) := Finset.mem_insert_self i _
  have hj_mem : j ∈ ({i, j} : Finset (Fin n)) :=
    Finset.mem_insert_of_mem (Finset.mem_singleton_self j)
  have hres := hinj (y (⟨i, hi_mem⟩, 0)) (y (⟨i, hi_mem⟩, 1))
    (y (⟨j, hj_mem⟩, 0)) (y (⟨j, hj_mem⟩, 1)) fun row ↦ by
      have hr := congrFun hy row
      simp only [Matrix.mulVec, dotProduct, blockCols_apply,
        Fintype.sum_prod_type, Fin.sum_univ_two, Pi.zero_apply] at hr
      have huniv :
          (Finset.univ : Finset ({i, j} : Finset (Fin n))) = {⟨i, hi_mem⟩, ⟨j, hj_mem⟩} := by
        ext ⟨x, hx⟩; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton,
          Subtype.mk.injEq, true_iff]; rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact Or.inl rfl
        · exact Or.inr (Finset.mem_singleton.mp hx')
      rw [huniv, Finset.sum_pair (fun h ↦ hij (congrArg Subtype.val h))] at hr
      simpa only [add_assoc] using hr
  ext ⟨⟨m', hm⟩, b⟩; rw [Finset.mem_insert, Finset.mem_singleton] at hm
  rcases hm with rfl | rfl <;> fin_cases b <;> simp [hres.1, hres.2.1, hres.2.2.1, hres.2.2.2]

private lemma exists_vecMul_eq_of_mem {n r k : ℕ}
    {G : Matrix (Fin k) (Fin n × Fin r) (ZMod 2)} {C : LinearArrayCode (ZMod 2) (Fin n) (Fin r)}
    (hG : IsFoldedGeneratorMatrix G C) {c : Fin n → (Fin r → ZMod 2)} (hc : c ∈ C) :
    ∃ a : Fin k → ZMod 2, genCodeword G a = c := by
  have hflat : arrayFlattenLinearEquiv (ZMod 2) (Fin n) (Fin r) c ∈ G.generatedBy := by
    rw [hG.eq, mem_flattenCode, LinearEquiv.symm_apply_apply]; exact hc
  obtain ⟨a, ha⟩ := Matrix.mem_generatedBy_iff.mp hflat
  exact ⟨a, by rw [genCodeword, ha, LinearEquiv.symm_apply_apply]⟩

private lemma genCodeword_ne_zero {n r k : ℕ} {G : Matrix (Fin k) (Fin n × Fin r) (ZMod 2)}
    (hinj : ∀ a : Fin k → ZMod 2, a ᵥ* G = 0 → a = 0) {a : Fin k → ZMod 2} (ha : a ≠ 0) :
    genCodeword G a ≠ 0 := by
  intro h0; apply ha; apply hinj
  simpa [genCodeword] using congrArg (arrayFlattenLinearEquiv (ZMod 2) (Fin n) (Fin r)) h0

private lemma le_foldedMinDist_of_genMatrix_weight {n r k d : ℕ}
    {G : Matrix (Fin k) (Fin n × Fin r) (ZMod 2)} {C : LinearArrayCode (ZMod 2) (Fin n) (Fin r)}
    (hG : IsFoldedGeneratorMatrix G C) (hC : C ≠ ⊥)
    (hwt : ∀ a : Fin k → ZMod 2, a ≠ 0 → d ≤ foldedWeight (genCodeword G a)) :
    d ≤ foldedMinDist C := by
  rw [le_foldedMinDist_iff hC]; intro c hc hc0; obtain ⟨a, rfl⟩ := exists_vecMul_eq_of_mem hG hc
  exact hwt a (fun ha0 ↦ hc0 (by rw [ha0, genCodeword_zero]))

private lemma foldedWeight_genCodeword_eq_card {n r k : ℕ}
    (G : Matrix (Fin k) (Fin n × Fin r) (ZMod 2)) (a : Fin k → ZMod 2) :
    foldedWeight (genCodeword G a) =
      (Finset.univ.filter fun i : Fin n ↦ ∃ b : Fin r, ∑ j : Fin k, a j * G j (i, b) ≠ 0).card := by
  classical
  rw [foldedWeight_eq_card_filter]; congr 1; ext i
  simp [genCodeword, Matrix.vecMul, dotProduct, funext_iff, not_forall]

private lemma isQMDS_of_eq {n r k d : ℕ} {C : LinearArrayCode (ZMod 2) (Fin n) (Fin r)}
    (hr : 1 ≤ r) (hfin : Module.finrank (ZMod 2) C = k + 1)
    (hd : foldedMinDist C = d) (heq : d = n - k / r) : IsQMDS C :=
  ⟨hr, ne_bot_of_finrank_eq_succ hfin, by rw [hd, hfin, add_tsub_cancel_right, heq]⟩

private lemma isDuallyQMDS_of_eq {n r k dDual : ℕ}
    {C : LinearArrayCode (ZMod 2) (Fin n) (Fin r)}
    (hQMDS : IsQMDS C) (hr : 1 ≤ r) (hfin : Module.finrank (ZMod 2) C = k)
    (hdDual : foldedMinDist (foldedDual C) = dDual) (hdDual_pos : 1 ≤ dDual)
    (heq : dDual = n - (r * n - k - 1) / r) : IsDuallyQMDS C := by
  refine ⟨hQMDS, hr, ?_, ?_⟩
  · intro hbot; rw [← not_ne_iff, ← foldedMinDist_pos_iff, hdDual] at hbot; omega
  · rw [hdDual, finrank_foldedDual, hfin, heq]

private lemma foldedMinDist_foldedDual_eq_of_genMatrix {n r k d : ℕ}
    {G : Matrix (Fin k) (Fin n × Fin r) (ZMod 2)} {C : LinearArrayCode (ZMod 2) (Fin n) (Fin r)}
    (hG : IsFoldedGeneratorMatrix G C) (hr : 1 ≤ r)
    (hdual_ne : foldedDual C ≠ ⊥) (hd1 : 1 ≤ d) (hd2 : d ≤ n + 1)
    (hub : Module.finrank (ZMod 2) C / r + 1 ≤ d)
    (hrk : ∀ I : Finset (Fin n), I.card < d → (blockCols G I).rank = r * I.card) :
    foldedMinDist (foldedDual C) = d :=
  le_antisymm
    ((folded_singleton_bound_dual_dist hdual_ne hr).trans hub)
    ((le_foldedMinDist_iff_forall_blockCols_parity_rank
      (isFoldedGeneratorMatrix_iff_isFoldedParityCheckMatrix_foldedDual.mp hG)
      hdual_ne hd1 hd2).mpr fun I hI ↦ by rw [← hI]; exact hrk I (by omega))

private lemma zmod2_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x <;> first | exact Or.inl rfl | exact Or.inr rfl

/-! ### 5. Example 38: `[7, 2, 3, 6]` binary dually QMDS code -/

/-- Boolean support indicator for the `3 × 14` generator matrix of Example 38. -/
def example47Entry (row block bit : ℕ) : Bool :=
  match row, block, bit with
  | 0, 0, 0 | 0, 1, 0 | 0, 2, 0 | 0, 3, 0 | 0, 4, 0 | 0, 5, 0 => true
  | 1, 0, 1 | 1, 1, 1 | 1, 2, 1 | 1, 3, 1 | 1, 4, 0 | 1, 6, 0 => true
  | 2, 0, 0 | 2, 0, 1 | 2, 1, 0 | 2, 2, 1 | 2, 4, 1 | 2, 5, 1 | 2, 6, 1 => true
  | _, _, _ => false

/-- Generator matrix of the `[7, 2, 3, 6]` binary dually QMDS code in Example 38. -/
def example47GenMatrix : Matrix (Fin 3) (Fin 7 × Fin 2) (ZMod 2) :=
  Matrix.of fun row col ↦ if example47Entry row.1 col.1.1 col.2.1 then 1 else 0

/-- The `[7, 2, 3, 6]` binary dually QMDS code of Example 38. -/
noncomputable def example47Code : LinearArrayCode (ZMod 2) (Fin 7) (Fin 2) :=
  example47GenMatrix.generatedBy.comap
    (arrayFlattenLinearEquiv (ZMod 2) (Fin 7) (Fin 2)).toLinearMap

theorem isFoldedGeneratorMatrix_example47 :
    IsFoldedGeneratorMatrix example47GenMatrix example47Code :=
  isFoldedGeneratorMatrix_comap example47GenMatrix

private lemma example47GenMatrix_vecMul_eq_zero_iff (a : Fin 3 → ZMod 2) :
    a ᵥ* example47GenMatrix = 0 ↔ a = 0 :=
  ⟨fun h ↦ by
    have h0 := congrFun h (5, 0); have h1 := congrFun h (6, 0); have h2 := congrFun h (6, 1)
    simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_three, example47GenMatrix,
      Matrix.of_apply, example47Entry] at h0 h1 h2; ext i; fin_cases i <;> simp_all,
   fun h ↦ h ▸ Matrix.zero_vecMul _⟩

theorem finrank_example47Code : Module.finrank (ZMod 2) example47Code = 3 :=
  finrank_eq_of_vecMul_eq_zero isFoldedGeneratorMatrix_example47
    (fun a ↦ (example47GenMatrix_vecMul_eq_zero_iff a).mp)

private def example47BlockNonzero (a0 a1 a2 : Bool) (i : ℕ) : Bool :=
  [0, 1].any fun b ↦
    (((a0 && example47Entry 0 i b) != (a1 && example47Entry 1 i b)) !=
      (a2 && example47Entry 2 i b))

private lemma example47_six_bool :
    ∀ a0 a1 a2 : Bool, (a0 || a1 || a2) = true →
      ([0, 1, 2, 3, 4, 5, 6].filter (example47BlockNonzero a0 a1 a2)).length = 6 := by decide

private lemma zmod2_mul_ite_one_lc (p q : Bool) :
    ((if p then (1 : ZMod 2) else 0) * (if q then (1 : ZMod 2) else 0)) =
      if (p && q) then (1 : ZMod 2) else 0 := by cases p <;> cases q <;> decide

private lemma zmod2_three_xor_lc (a b c : Bool) :
    ((if a then (1 : ZMod 2) else 0) + (if b then (1 : ZMod 2) else 0) +
      (if c then (1 : ZMod 2) else 0)) =
      if ((a != b) != c) then (1 : ZMod 2) else 0 := by cases a <;> cases b <;> cases c <;> decide

private lemma zmod2_eq_ite_beq_one_lc (u : ZMod 2) :
    u = if (u == 1) then (1 : ZMod 2) else 0 := by
  rcases zmod2_eq_zero_or_one u with rfl | rfl <;> decide

private lemma zmod2_beq_ite_one_lc (x : Bool) :
    ((if x = true then (1 : ZMod 2) else 0) == 1) = x := by cases x <;> decide

private lemma example47GenMatrix_nonzero_weight (a : Fin 3 → ZMod 2) (ha : a ≠ 0) :
    foldedWeight (genCodeword example47GenMatrix a) = 6 := by
  have hne : ((a 0 == 1) || (a 1 == 1) || (a 2 == 1)) = true :=
    by_contra fun h0 ↦ ha (funext fun i ↦ by
      fin_cases i
      · rcases zmod2_eq_zero_or_one (a 0) with h | h <;> simp_all
      · rcases zmod2_eq_zero_or_one (a 1) with h | h <;> simp_all
      · rcases zmod2_eq_zero_or_one (a 2) with h | h <;> simp_all)
  have hbool := example47_six_bool (a 0 == 1) (a 1 == 1) (a 2 == 1) hne
  rw [foldedWeight_genCodeword_eq_card]
  have heval : ∀ (i : Fin 7) (b : Fin 2), (∑ j : Fin 3, a j * example47GenMatrix j (i, b)) =
      if (((a 0 == 1) && example47Entry 0 i.1 b.1) !=
          ((a 1 == 1) && example47Entry 1 i.1 b.1)) !=
         ((a 2 == 1) && example47Entry 2 i.1 b.1) then (1 : ZMod 2) else 0 := fun i b ↦ by
    simp only [Fin.sum_univ_three, example47GenMatrix, Matrix.of_apply]
    rw [zmod2_eq_ite_beq_one_lc (a 0), zmod2_eq_ite_beq_one_lc (a 1),
      zmod2_eq_ite_beq_one_lc (a 2)]
    simp only [zmod2_mul_ite_one_lc, zmod2_three_xor_lc, zmod2_beq_ite_one_lc]; rfl
  have heq_set : (Finset.univ.filter fun i : Fin 7 ↦ ∃ b : Fin 2, ∑ j : Fin 3,
      a j * example47GenMatrix j (i, b) ≠ 0) =
      Finset.univ.filter fun i : Fin 7 ↦
        example47BlockNonzero (a 0 == 1) (a 1 == 1) (a 2 == 1) i.1 = true := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, example47BlockNonzero,
      List.any_eq_true, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left]
    refine ⟨fun ⟨b, hb⟩ ↦ ?_, fun h ↦ ?_⟩
    · rcases Fin.exists_fin_two.mp ⟨b, rfl⟩ with rfl | rfl
      · left; rw [heval i 0] at hb; by_contra h0; simp_all
      · right; rw [heval i 1] at hb; by_contra h1; simp_all
    · rcases h with h0 | h1
      · exact ⟨0, by rw [heval i 0]; simp [h0]⟩
      · exact ⟨1, by rw [heval i 1]; simp [h1]⟩
  rw [heq_set, ← hbool, ← List.toFinset_card_of_nodup
    (List.Nodup.filter (l := [0, 1, 2, 3, 4, 5, 6]) _ (by decide))]
  refine Finset.card_bij (fun (i : Fin 7) _ ↦ i.1)
    (fun i hi ↦ List.mem_toFinset.mpr (List.mem_filter.mpr
      ⟨by fin_cases i <;> decide, (Finset.mem_filter.mp hi).2⟩))
    (fun _ _ _ _ h ↦ Fin.ext h)
    (fun m hm ↦ ?_)
  obtain ⟨hm_mem, hm_p⟩ := List.mem_filter.mp (List.mem_toFinset.mp hm)
  have hm7 : m < 7 := by simp at hm_mem; omega
  exact ⟨⟨m, hm7⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm_p⟩, rfl⟩

theorem foldedMinDist_example47Code : foldedMinDist example47Code = 6 := by
  have hne : example47Code ≠ ⊥ := ne_bot_of_finrank_eq_succ finrank_example47Code
  refine le_antisymm ?_ (le_foldedMinDist_of_genMatrix_weight isFoldedGeneratorMatrix_example47 hne
    (fun a ha ↦ le_of_eq (example47GenMatrix_nonzero_weight a ha).symm))
  have ha : (Pi.single 0 1 : Fin 3 → ZMod 2) ≠ 0 := fun h0 ↦ by simpa using congrFun h0 0
  exact (foldedMinDist_le_foldedWeight
    (mem_code_of_isFoldedGeneratorMatrix isFoldedGeneratorMatrix_example47 (Pi.single 0 1))
    (genCodeword_ne_zero (fun x hx ↦ (example47GenMatrix_vecMul_eq_zero_iff x).mp hx) ha)).trans
    (le_of_eq (example47GenMatrix_nonzero_weight (Pi.single 0 1) ha))

theorem isQMDS_example47Code : IsQMDS example47Code :=
  isQMDS_of_eq (by omega) finrank_example47Code foldedMinDist_example47Code rfl

theorem foldedMinDist_foldedDual_example47Code :
    foldedMinDist (foldedDual example47Code) = 2 := by
  have hall : ∀ (i : Fin 7) (y0 y1 : ZMod 2),
      (∀ row : Fin 3,
        example47GenMatrix row (i, 0) * y0 + example47GenMatrix row (i, 1) * y1 = 0) →
      y0 = 0 ∧ y1 = 0 := by
    intro i y0 y1 hrow
    have h0 := hrow 0; have h1 := hrow 1; have h2 := hrow 2
    simp only [example47GenMatrix, Matrix.of_apply, example47Entry] at h0 h1 h2
    fin_cases i <;>
      rcases zmod2_eq_zero_or_one y0 with rfl | rfl <;>
      rcases zmod2_eq_zero_or_one y1 with rfl | rfl <;> simp_all
  refine foldedMinDist_foldedDual_eq_of_genMatrix isFoldedGeneratorMatrix_example47 (by omega)
    (ne_bot_of_finrank_eq_succ (show Module.finrank (ZMod 2) (foldedDual example47Code) = 10 + 1 by
      rw [finrank_foldedDual, finrank_example47Code]))
    (by omega) (by omega) (by rw [finrank_example47Code]) fun I hI ↦ ?_
  interval_cases hcard : I.card
  · rw [Finset.card_eq_zero.mp hcard, Matrix.rank_eq_finrank_span_cols, Set.range_eq_empty,
      Submodule.span_empty, finrank_bot]
  · obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp hcard
    exact blockCols_rank_singleton_two example47GenMatrix i (hall i)

theorem isDuallyQMDS_example47Code : IsDuallyQMDS example47Code :=
  isDuallyQMDS_of_eq isQMDS_example47Code (by omega) finrank_example47Code
    foldedMinDist_foldedDual_example47Code (by omega) rfl

/-! ### 6. Optimal-length binary dually QMDS construction (Lemma 39, Construction 1, Theorem 9) -/

/-- Index cast from `i < m` in `Fin (r + 1)` to `Fin r`. -/
def finLtCast {r : ℕ} {i m : Fin (r + 1)} (h : i < m) : Fin r :=
  ⟨i.1, lt_of_lt_of_le h (Nat.lt_succ_iff.mp m.2)⟩

/-- **Lemma 39 (`\label{lemma for construction}`, column vectors)**: for `1 ≤ r` and a nonempty
subset `I ⊆ Fin (r + 1)` with maximum element `m = I.max' hI`, defines `u_{I, i} ∈ 𝔽₂^r` for
`i : Fin (r + 1)` by `u_{I, i} = e_i` for `i < m`, `u_{I, i} = e_{i - 1}` for `m < i`, and
`u_{I, m} = ∑_{j ∈ I \ {m}} e_j`. -/
def binaryLongVec {r : ℕ} (_hr : 1 ≤ r) (I : Finset (Fin (r + 1))) (hI : I.Nonempty)
    (i : Fin (r + 1)) : Fin r → ZMod 2 :=
  let m := I.max' hI
  if h1 : i < m then Pi.single (finLtCast h1) 1
  else if h2 : m < i then Pi.single ⟨i.1 - 1, by have := i.2; have := m.2; omega⟩ 1
  else ∑ j ∈ (I.erase m).attach, Pi.single (finLtCast (lt_of_le_of_ne
    (Finset.le_max' I j.1 (Finset.mem_of_mem_erase j.2)) (Finset.ne_of_mem_erase j.2))) 1

private def binaryLongPivotIdx {r : ℕ} (m : Fin (r + 1)) (a : Fin r) : Fin (r + 1) :=
  if a.1 < m.1 then ⟨a.1, by have := a.2; omega⟩ else ⟨a.1 + 1, by have := a.2; omega⟩

private lemma binaryLongPivotIdx_ne {r : ℕ} (m : Fin (r + 1)) (a : Fin r) :
    binaryLongPivotIdx m a ≠ m := by
  dsimp only [binaryLongPivotIdx]
  split_ifs <;> intro h <;> have := congrArg Fin.val h <;> dsimp only at this <;> omega

private lemma binaryLongPivotIdx_injective {r : ℕ} (m : Fin (r + 1)) :
    Function.Injective (binaryLongPivotIdx m) := by
  intro a b hab; dsimp only [binaryLongPivotIdx] at hab
  split_ifs at hab <;> have := congrArg Fin.val hab <;> dsimp only at this <;> ext <;> omega

private lemma binaryLongPivotIdx_lt_iff {r : ℕ} (m : Fin (r + 1)) (a : Fin r)
    {j : Fin (r + 1)} (hj : j < m) : finLtCast hj = a ↔ j = binaryLongPivotIdx m a := by
  dsimp only [finLtCast, binaryLongPivotIdx]; split_ifs
  · simp only [Fin.ext_iff]
  · simp only [Fin.ext_iff]; omega

private lemma ite_finLtCast_eq {r : ℕ} (m : Fin (r + 1)) (a : Fin r)
    {j : Fin (r + 1)} (hj : j < m) :
    (if finLtCast hj = a then (1 : ZMod 2) else 0) =
      if j = binaryLongPivotIdx m a then 1 else 0 := by
  split_ifs with h1 h2 h2'
  · rfl
  · exact absurd ((binaryLongPivotIdx_lt_iff m a hj).mp h1) h2
  · exact absurd ((binaryLongPivotIdx_lt_iff m a hj).mpr h2') h1
  · rfl

private lemma binaryLongVec_apply_of_ne_max {r : ℕ} (_hr : 1 ≤ r)
    (I : Finset (Fin (r + 1))) (hI : I.Nonempty) {i : Fin (r + 1)} (hi : i ≠ I.max' hI)
    (a : Fin r) :
    binaryLongVec _hr I hI i a = if i = binaryLongPivotIdx (I.max' hI) a then 1 else 0 := by
  set m := I.max' hI; dsimp only [binaryLongVec]; by_cases h1 : i < m
  · simp only [m, h1, ↓reduceDIte, Pi.single_apply, @eq_comm _ a]
    exact ite_finLtCast_eq m a h1
  · have h2 : m < i := lt_of_le_of_ne (not_lt.mp h1) hi.symm
    simp only [m, h1, h2, ↓reduceDIte, Pi.single_apply]; dsimp only [binaryLongPivotIdx]
    by_cases ha : a.1 < m.1
    · simp only [m, ha, ↓reduceIte, Fin.ext_iff, show ¬ a.1 = i.1 - 1 by omega,
        show ¬ i.1 = a.1 by omega]
    · simp only [m, ha, ↓reduceIte, Fin.ext_iff, show (a.1 = i.1 - 1 ↔ i.1 = a.1 + 1) by omega]

private lemma binaryLongVec_max_apply {r : ℕ} (_hr : 1 ≤ r)
    (I : Finset (Fin (r + 1))) (hI : I.Nonempty) (a : Fin r) :
    binaryLongVec _hr I hI (I.max' hI) a =
      if binaryLongPivotIdx (I.max' hI) a ∈ I then 1 else 0 := by
  set m := I.max' hI; dsimp only [binaryLongVec]
  rw [dite_eq_right_iff.mpr (fun h ↦ absurd h (lt_irrefl m)),
    dite_eq_right_iff.mpr (fun h ↦ absurd h (lt_irrefl m)), Finset.sum_apply,
    Finset.sum_congr rfl (fun j _ ↦ by
      simp only [Pi.single_apply, @eq_comm _ a]
      exact ite_finLtCast_eq m a _),
    Finset.sum_attach (I.erase m) (fun j ↦ if j = binaryLongPivotIdx m a then (1 : ZMod 2) else 0),
    Finset.sum_ite_eq']
  simp [Finset.mem_erase, binaryLongPivotIdx_ne m a]

/-- **Lemma 39 (`\label{lemma for construction}`)**: for any nonempty `I, J ⊆ Fin (r + 1)`,
`∑ i ∈ J, u_{I, i} = 0` in `𝔽₂^r` if and only if `J = I`. -/
theorem sum_binaryLongVec_eq_zero_iff {r : ℕ} (hr : 1 ≤ r)
    (I : Finset (Fin (r + 1))) (hI : I.Nonempty) (J : Finset (Fin (r + 1))) (hJ : J.Nonempty) :
    ∑ i ∈ J, binaryLongVec hr I hI i = 0 ↔ J = I := by
  have hcoord : ∀ a : Fin r,
      (∑ i ∈ J, binaryLongVec hr I hI i) a =
        (if binaryLongPivotIdx (I.max' hI) a ∈ J then (1 : ZMod 2) else 0) +
          (if I.max' hI ∈ J ∧ binaryLongPivotIdx (I.max' hI) a ∈ I then (1 : ZMod 2) else 0) := by
    intro a; rw [Finset.sum_apply]; by_cases hmJ : I.max' hI ∈ J
    · rw [← Finset.add_sum_erase J _ hmJ, binaryLongVec_max_apply hr I hI a,
        Finset.sum_congr rfl (fun i hi ↦
          binaryLongVec_apply_of_ne_max hr I hI (Finset.ne_of_mem_erase hi) a),
        Finset.sum_ite_eq', add_comm]
      simp [Finset.mem_erase, binaryLongPivotIdx_ne (I.max' hI) a, hmJ]
    · rw [Finset.sum_congr rfl (fun i hi ↦
        binaryLongVec_apply_of_ne_max hr I hI (fun h ↦ hmJ (h ▸ hi)) a), Finset.sum_ite_eq']
      simp [hmJ]
  set m := I.max' hI
  have hz2 : ∀ p q : Prop, [Decidable p] → [Decidable q] →
      ((if p then (1 : ZMod 2) else 0) + (if q then (1 : ZMod 2) else 0) = 0 ↔ (p ↔ q)) := by
    intro p q _ _; by_cases hp : p <;> by_cases hq : q <;> simp only [hp, hq, ↓reduceIte] <;> decide
  refine ⟨fun hsum ↦ ?_, fun hJI ↦ funext fun a ↦ by
    rw [Pi.zero_apply, hcoord a, hJI, hz2]; exact ⟨fun ha ↦ ⟨Finset.max'_mem I hI, ha⟩, (·.2)⟩⟩
  have hall_a : ∀ a : Fin r, binaryLongPivotIdx m a ∈ J ↔ (m ∈ J ∧ binaryLongPivotIdx m a ∈ I) :=
    fun a ↦ by have ha := congrFun hsum a; rwa [Pi.zero_apply, hcoord a, hz2] at ha
  have hall_ne : ∀ i : Fin (r + 1), i ≠ m → (i ∈ J ↔ (m ∈ J ∧ i ∈ I)) := fun i hi ↦ by
    rcases lt_or_gt_of_ne hi with hlt | hgt
    · simpa [show binaryLongPivotIdx m (finLtCast hlt) = i by
        simp [binaryLongPivotIdx, finLtCast, show i.1 < m.1 from hlt]] using hall_a (finLtCast hlt)
    · let a : Fin r := ⟨i.1 - 1, by have := i.2; have := m.2; omega⟩
      have hpiv : binaryLongPivotIdx m a = i := by
        dsimp only [binaryLongPivotIdx, a]
        rw [ite_eq_right_iff.mpr fun _ ↦ by omega]
        ext; dsimp only; omega
      simpa [hpiv] using hall_a a
  have hmJ : m ∈ J := by_contra fun hm_not ↦
    hm_not ((hall_ne hJ.choose (fun h ↦ hm_not (h ▸ hJ.choose_spec))).mp hJ.choose_spec).1
  ext i; by_cases him : i = m
  · rw [him]; exact ⟨fun _ ↦ Finset.max'_mem I hI, fun _ ↦ hmJ⟩
  · simp [hall_ne i him, hmJ]

/-- Canonical enumeration of the `2 ^ (r + 1) - 1` nonempty subsets of `Fin (r + 1)`. -/
noncomputable def defaultNonemptySubsetEquiv (r : ℕ) :
    Fin (2 ^ (r + 1) - 1) ≃ {I : Finset (Fin (r + 1)) // I.Nonempty} := by
  classical
  exact (Fintype.equivFinOfCardEq (by
    rw [Fintype.card_congr (Equiv.subtypeEquivRight
      (fun s : Finset (Fin (r + 1)) ↦ Finset.nonempty_iff_ne_empty (s := s))),
      Fintype.card_subtype_compl, Fintype.card_finset, Fintype.card_fin]; simp)).symm

/-- **Construction 1 (`\label{const long qmds 2^(r+1)-1}`, generator matrix)**: for `1 ≤ r` and an
enumeration `e` of all `2 ^ (r + 1) - 1` nonempty subsets of `Fin (r + 1)`, defines the
`(r + 1) × ((2 ^ (r + 1) - 1) * r)` binary generator matrix whose `ℓ`-th block has rows
`binaryLongVec hr (e ℓ).1 (e ℓ).2 j`. -/
def binaryLongGenMatrix {r : ℕ} (hr : 1 ≤ r)
    (e : Fin (2 ^ (r + 1) - 1) ≃ {I : Finset (Fin (r + 1)) // I.Nonempty}) :
    Matrix (Fin (r + 1)) (Fin (2 ^ (r + 1) - 1) × Fin r) (ZMod 2) :=
  Matrix.of fun j col ↦ binaryLongVec hr (e col.1).1 (e col.1).2 j col.2

/-- **Construction 1 (`\label{const long qmds 2^(r+1)-1}`, linear code)**: the binary folded
linear code of type `[2^{r+1} - 1, r, r + 1, 2^{r+1} - 2]` generated by `binaryLongGenMatrix e`. -/
noncomputable def binaryLongCode {r : ℕ} (hr : 1 ≤ r)
    (e : Fin (2 ^ (r + 1) - 1) ≃ {I : Finset (Fin (r + 1)) // I.Nonempty}) :
    LinearArrayCode (ZMod 2) (Fin (2 ^ (r + 1) - 1)) (Fin r) :=
  (binaryLongGenMatrix hr e).generatedBy.comap
    (arrayFlattenLinearEquiv (ZMod 2) (Fin (2 ^ (r + 1) - 1)) (Fin r)).toLinearMap

theorem isFoldedGeneratorMatrix_binaryLongCode {r : ℕ} (hr : 1 ≤ r)
    (e : Fin (2 ^ (r + 1) - 1) ≃ {I : Finset (Fin (r + 1)) // I.Nonempty}) :
    IsFoldedGeneratorMatrix (binaryLongGenMatrix hr e) (binaryLongCode hr e) :=
  isFoldedGeneratorMatrix_comap (binaryLongGenMatrix hr e)

private lemma binaryLongGenMatrix_block_eq_sum {r : ℕ} (hr : 1 ≤ r)
    (e : Fin (2 ^ (r + 1) - 1) ≃ {I : Finset (Fin (r + 1)) // I.Nonempty})
    (x : Fin (r + 1) → ZMod 2) (ℓ : Fin (2 ^ (r + 1) - 1)) :
    genCodeword (binaryLongGenMatrix hr e) x ℓ =
      ∑ j ∈ Finset.univ.filter (fun j : Fin (r + 1) ↦ x j ≠ 0),
        binaryLongVec hr (e ℓ).1 (e ℓ).2 j := by
  ext a; have hite : ∀ j : Fin (r + 1), x j * binaryLongVec hr (e ℓ).1 (e ℓ).2 j a =
      if x j ≠ 0 then binaryLongVec hr (e ℓ).1 (e ℓ).2 j a else 0 := fun j ↦ by
    rcases zmod2_eq_zero_or_one (x j) with h | h <;> simp [h]
  simp only [genCodeword, arrayFlattenLinearEquiv_symm_apply, Matrix.vecMul, dotProduct,
    binaryLongGenMatrix, Matrix.of_apply, Finset.sum_apply, hite, ← Finset.sum_filter]

private lemma binaryLongGenMatrix_vecMul_eq_zero_iff {r : ℕ} (hr : 1 ≤ r)
    (e : Fin (2 ^ (r + 1) - 1) ≃ {I : Finset (Fin (r + 1)) // I.Nonempty})
    (x : Fin (r + 1) → ZMod 2) : x ᵥ* binaryLongGenMatrix hr e = 0 ↔ x = 0 := by
  refine ⟨fun hx ↦ by_contra fun hx0 ↦ ?_, fun h ↦ h ▸ Matrix.zero_vecMul _⟩
  let J : Finset (Fin (r + 1)) := Finset.univ.filter fun j : Fin (r + 1) ↦ x j ≠ 0
  have hJ : J.Nonempty := ⟨_, Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, (Function.ne_iff.mp hx0).choose_spec⟩⟩
  have hvanish : ∀ (K : Finset (Fin (r + 1))) (hK : K.Nonempty), J = K := fun K hK ↦ by
    have hblock : genCodeword (binaryLongGenMatrix hr e) x (e.symm ⟨K, hK⟩) = 0 := by
      rw [genCodeword, hx, map_zero]; rfl
    rw [binaryLongGenMatrix_block_eq_sum, sum_binaryLongVec_eq_zero_iff hr _ _ J hJ] at hblock
    exact hblock.trans (congrArg Subtype.val (e.apply_symm_apply ⟨K, hK⟩))
  have h01 : (⟨0, Nat.zero_lt_succ r⟩ : Fin (r + 1)) = ⟨1, by omega⟩ :=
    Finset.singleton_injective ((hvanish _ (Finset.singleton_nonempty _)).symm.trans
      (hvanish _ (Finset.singleton_nonempty _))); simp at h01

/-- **Theorem 9 (`\label{th construction long QMDS}`, dimension)**: the binary code in
Construction 1 has dimension `r + 1`. -/
theorem finrank_binaryLongCode {r : ℕ} (hr : 1 ≤ r)
    (e : Fin (2 ^ (r + 1) - 1) ≃ {I : Finset (Fin (r + 1)) // I.Nonempty}) :
    Module.finrank (ZMod 2) (binaryLongCode hr e) = r + 1 :=
  finrank_eq_of_vecMul_eq_zero (isFoldedGeneratorMatrix_binaryLongCode hr e)
    (fun x ↦ (binaryLongGenMatrix_vecMul_eq_zero_iff hr e x).mp)

/-- **Corollary 41 (constant-weight property)**: every nonzero codeword of `binaryLongCode hr e`
has folded Hamming weight `2 ^ (r + 1) - 2`. -/
theorem foldedWeight_eq_of_mem_binaryLongCode_of_ne_zero {r : ℕ} (hr : 1 ≤ r)
    (e : Fin (2 ^ (r + 1) - 1) ≃ {I : Finset (Fin (r + 1)) // I.Nonempty})
    {c : Fin (2 ^ (r + 1) - 1) → (Fin r → ZMod 2)} (hc : c ∈ binaryLongCode hr e) (hc0 : c ≠ 0) :
    foldedWeight c = 2 ^ (r + 1) - 2 := by
  classical
  obtain ⟨x, rfl⟩ := exists_vecMul_eq_of_mem (isFoldedGeneratorMatrix_binaryLongCode hr e) hc
  have hx0 : x ≠ 0 := fun h0 ↦ hc0 (by rw [h0, genCodeword_zero])
  let J : Finset (Fin (r + 1)) := Finset.univ.filter fun j : Fin (r + 1) ↦ x j ≠ 0
  have hJ : J.Nonempty := ⟨_, Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, (Function.ne_iff.mp hx0).choose_spec⟩⟩
  let ℓ₀ : Fin (2 ^ (r + 1) - 1) := e.symm ⟨J, hJ⟩
  have hzero_iff : ∀ ℓ : Fin (2 ^ (r + 1) - 1),
      genCodeword (binaryLongGenMatrix hr e) x ℓ = 0 ↔ ℓ = ℓ₀ := by
    intro ℓ; rw [binaryLongGenMatrix_block_eq_sum,
      sum_binaryLongVec_eq_zero_iff hr (e ℓ).1 (e ℓ).2 J hJ]
    have hval : (e ℓ₀).1 = J := congrArg Subtype.val (e.apply_symm_apply ⟨J, hJ⟩)
    exact ⟨fun heq ↦ e.injective (Subtype.ext (heq.symm.trans hval.symm)), fun h ↦ h ▸ hval.symm⟩
  rw [foldedWeight_eq_card_filter, show (Finset.univ.filter fun ℓ : Fin (2 ^ (r + 1) - 1) ↦
      genCodeword (binaryLongGenMatrix hr e) x ℓ ≠ 0) = Finset.univ.erase ℓ₀ by
    ext ℓ; simp [hzero_iff],
    Finset.card_erase_of_mem (Finset.mem_univ ℓ₀), Finset.card_univ, Fintype.card_fin]
  have htwo : 2 ≤ 2 ^ (r + 1) := Nat.le_self_pow (by omega : r + 1 ≠ 0) 2; omega

/-- **Theorem 9 (`\label{th construction long QMDS}`, minimum distance)**: the binary code in
Construction 1 has minimum folded Hamming distance `2 ^ (r + 1) - 2`. -/
theorem foldedMinDist_binaryLongCode {r : ℕ} (hr : 1 ≤ r)
    (e : Fin (2 ^ (r + 1) - 1) ≃ {I : Finset (Fin (r + 1)) // I.Nonempty}) :
    foldedMinDist (binaryLongCode hr e) = 2 ^ (r + 1) - 2 := by
  have hne := ne_bot_of_finrank_eq_succ (finrank_binaryLongCode hr e)
  obtain ⟨c, hc, hc0, hwt⟩ := exists_foldedWeight_eq_foldedMinDist hne
  rw [← hwt, foldedWeight_eq_of_mem_binaryLongCode_of_ne_zero hr e hc hc0]

/-- **Theorem 9 (`\label{th construction long QMDS}`, dually QMDS)**: for every `1 ≤ r`, the
binary code in Construction 1 is dually QMDS of type `[2^{r+1} - 1, r, r + 1, 2^{r+1} - 2]`. -/
theorem isDuallyQMDS_binaryLongCode {r : ℕ} (hr : 1 ≤ r)
    (e : Fin (2 ^ (r + 1) - 1) ≃ {I : Finset (Fin (r + 1)) // I.Nonempty}) :
    IsDuallyQMDS (binaryLongCode hr e) := by
  have hfin := finrank_binaryLongCode hr e; have hd := foldedMinDist_binaryLongCode hr e
  have hne := ne_bot_of_finrank_eq_succ hfin
  have htwo : 2 ≤ 2 ^ (r + 1) := Nat.le_self_pow (by omega : r + 1 ≠ 0) 2
  have hQMDS : IsQMDS (binaryLongCode hr e) :=
    isQMDS_of_eq hr hfin hd (by rw [Nat.div_self hr]; omega)
  have hne_dual : foldedDual (binaryLongCode hr e) ≠ ⊥ := fun hbot ↦ by
    have hfin2 := finrank_foldedDual (binaryLongCode hr e); rw [hbot, hfin, finrank_bot] at hfin2
    have h4 : 4 ≤ 2 ^ (r + 1) :=
      (by norm_num : 4 = 2 ^ 2).trans_le (Nat.pow_le_pow_right (by omega) (by omega))
    have : r * 3 ≤ r * (2 ^ (r + 1) - 1) := Nat.mul_le_mul_left r (by omega); omega
  by_cases hr1 : r = 1
  · subst hr1; exact ⟨hQMDS,
      ((isFoldedMDS_foldedDual_iff hne hne_dual).mpr ⟨hQMDS, by rw [hfin]; exact one_dvd _⟩).1⟩
  · have hr2 : 2 ≤ r := by omega
    have hd2_ge : 2 ≤ foldedMinDist (foldedDual (binaryLongCode hr e)) := by
      rw [le_foldedMinDist_iff hne_dual]; intro y hy hy0; by_contra hlt
      obtain ⟨ℓ₀, hyℓ₀, hy_supp⟩ := exists_unique_support_of_card_filter_le_one hy0
        (by rw [← foldedWeight_eq_card_filter]; omega)
      apply hyℓ₀; ext a; set m := (e ℓ₀).1.max' (e ℓ₀).2
      have hrow := mem_code_of_isFoldedGeneratorMatrix
        (isFoldedGeneratorMatrix_binaryLongCode hr e) (Pi.single (binaryLongPivotIdx m a) 1)
      have horth :
          binaryLongVec hr (e ℓ₀).1 (e ℓ₀).2 (binaryLongPivotIdx m a) ⬝ᵥ y ℓ₀ = 0 := by
        have hblock :
            genCodeword (binaryLongGenMatrix hr e) (Pi.single (binaryLongPivotIdx m a) 1) ℓ₀ =
              binaryLongVec hr (e ℓ₀).1 (e ℓ₀).2 (binaryLongPivotIdx m a) := by
          ext b; simp [genCodeword, binaryLongGenMatrix]
        rw [← hblock, ← mem_foldedDual.mp hy _ hrow]; symm; exact Finset.sum_eq_single ℓ₀
          (fun ℓ _ hne_ℓ ↦ by rw [hy_supp ℓ hne_ℓ, dotProduct_zero])
          (fun hmem ↦ absurd (Finset.mem_univ _) hmem)
      have hterm : ∀ b : Fin r,
          binaryLongVec hr (e ℓ₀).1 (e ℓ₀).2 (binaryLongPivotIdx m a) b * y ℓ₀ b =
            if b = a then y ℓ₀ a else 0 := fun b ↦ by
        rw [binaryLongVec_apply_of_ne_max hr (e ℓ₀).1 (e ℓ₀).2 (binaryLongPivotIdx_ne m a) b]
        change
          (if binaryLongPivotIdx m a = binaryLongPivotIdx m b then (1 : ZMod 2) else 0) * y ℓ₀ b =
            if b = a then y ℓ₀ a else 0
        by_cases hba : b = a
        · subst hba; simp
        · have hne_piv : binaryLongPivotIdx m a ≠ binaryLongPivotIdx m b :=
            fun heq ↦ hba (binaryLongPivotIdx_injective m heq).symm
          simp [hba, hne_piv]
      rw [dotProduct, Finset.sum_congr rfl fun b _ ↦ hterm b, Finset.sum_ite_eq'] at horth
      simpa using horth
    have hd2_le : foldedMinDist (foldedDual (binaryLongCode hr e)) ≤ 2 := by
      have hb := folded_singleton_bound_dual_dist hne_dual hr; rw [hfin] at hb
      have hdiv : (r + 1) / r = 1 := by rw [Nat.div_eq_iff (by omega : 0 < r)]; omega
      omega
    refine ⟨hQMDS, hr, hne_dual, ?_⟩; rw [le_antisymm hd2_le hd2_ge, finrank_foldedDual, hfin]
    have h8 : 8 ≤ 2 ^ (r + 1) :=
      (by norm_num : 8 = 2 ^ 3).trans_le (Nat.pow_le_pow_right (by omega) (by omega))
    have hmul : 2 * r ≤ r * (2 ^ (r + 1) - 3) := by
      rw [mul_comm 2 r]; exact Nat.mul_le_mul_left r (by omega)
    rw [show r * (2 ^ (r + 1) - 1) - (r + 1) - 1 = (r - 2) + (2 ^ (r + 1) - 3) * r by
      rw [show 2 ^ (r + 1) - 1 = (2 ^ (r + 1) - 3) + 2 by omega, mul_add,
        mul_comm r (2 ^ (r + 1) - 3)]; omega,
      Nat.add_mul_div_right _ _ hr, Nat.div_eq_of_lt (by omega), zero_add]; omega

/-- Existence of a binary dually QMDS code of type `[2^{r+1} - 1, r, r + 1, 2^{r+1} - 2]` for
every `1 ≤ r` via `defaultNonemptySubsetEquiv r`. -/
theorem exists_duallyQMDS_binary_optimal_length {r : ℕ} (hr : 1 ≤ r) :
    ∃ C : LinearArrayCode (ZMod 2) (Fin (2 ^ (r + 1) - 1)) (Fin r),
      IsDuallyQMDS C ∧ Module.finrank (ZMod 2) C = r + 1 ∧ foldedMinDist C = 2 ^ (r + 1) - 2 :=
  ⟨binaryLongCode hr (defaultNonemptySubsetEquiv r),
    isDuallyQMDS_binaryLongCode hr (defaultNonemptySubsetEquiv r),
    finrank_binaryLongCode hr (defaultNonemptySubsetEquiv r),
    foldedMinDist_binaryLongCode hr (defaultNonemptySubsetEquiv r)⟩

end Papers.arxiv_2406_13355
