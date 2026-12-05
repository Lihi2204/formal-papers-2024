module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stijn Cambie, Jun Yan, "Descents and
   inversions in powers of permutations", arXiv:2408.01211, https://arxiv.org/abs/2408.01211.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Papers.arxiv_2408_01211.ExpectationDivisors
public import Papers.arxiv_2408_01211.ExpectationKernels

/-!
# Pair-Image Enumeration Lemmas for Powers of Permutations

Formalization of the exact pair-image enumeration formulas (`\label{itoi}`, `\label{itoj}`,
`\label{ijfixed}`, `\label{ijexchange}`, the Type-1 formula on line 147, and the stronger-bound
comparison on lines 286--287) from Section 2 of Stijn Cambie and Jun Yan, *Descents and
inversions in powers of permutations* (`arXiv:2408.01211`).

## Main declarations

* `Papers.«arxiv-2408.01211».card_pow_pair_eq_itoi_int` (`\label{itoi}`): exact count
  $(\tau(k) n - \tau(k)^2 - \sigma(k)) (n - 3)!$ of $\pi \in \mathfrak{S}_n$ with $\pi^k(i) = i$ and
  $\pi^k(j) = y$ ($y \notin \{i, j\}$).
* `Papers.«arxiv-2408.01211».card_pow_pair_eq_itoj_int` (`\label{itoj}`): exact count
  $(n - \tau(k) - \tau_{\mathrm{o}}(k)) (n - 3)!$ of $\pi \in \mathfrak{S}_n$ with $\pi^k(i) = j$
  and $\pi^k(j) = y$ ($y \notin \{i, j\}$).
* `Papers.«arxiv-2408.01211».card_pow_pair_eq_ijfixed_int` (`\label{ijfixed}`): exact count
  $(\tau(k)^2 - \tau(k) + \sigma(k)) (n - 2)!$ of $\pi \in \mathfrak{S}_n$ fixing both $i$ and $j$
  under $\pi^k$.
* `Papers.«arxiv-2408.01211».card_pow_pair_eq_ijexchange` (`\label{ijexchange}`),
  `Papers.«arxiv-2408.01211».card_pow_pair_eq_ijexchange_int`: exact count
  $\tau_{\mathrm{o}}(k) (n - 2)!$ of $\pi \in \mathfrak{S}_n$ swapping $i$ and $j$ under $\pi^k$.
* `Papers.«arxiv-2408.01211».card_pow_pair_eq_typeOne_int`: exact Type-1 count
  $(n^2 - (2\tau(k) + 3) n + \tau(k)^2 + 3\tau(k) + \tau_{\mathrm{o}}(k) + \sigma(k)) (n - 4)!$ of
  $\pi \in \mathfrak{S}_n$ sending $(i, j)$ to $(x, y)$ with $x, y \notin \{i, j\}$ distinct.
* `Papers.«arxiv-2408.01211».card_pow_pair_ijfixed_sub_ijexchange_of_le_add_largestProperDivisor`:
  the difference identity
  $|\{\pi \mid \pi^k(i) = i, \pi^k(j) = j\}| - |\{\pi \mid \pi^k(i) = j, \pi^k(j) = i\}| =
  (\tau(k)^2 - \tau(k) - \tau_{\mathrm{o}}(k) + \sigma(k)) (n - 2)!$ under the sharper bound
  $n \ge k + \ell(k)$ (lines 286--287).

## Source correspondence

- `main.tex` (`arXiv:2408.01211v1`):
  - Type-1 formula (line 147): `card_pow_pair_eq_typeOne_int`.
  - Lemma `\label{itoi}` (lines 164--180): `card_pow_pair_eq_itoi_int`.
  - Lemma `\label{itoj}` (lines 182--195): `card_pow_pair_eq_itoj_int`.
  - Lemma `\label{ijfixed}` (lines 201--210): `card_pow_pair_eq_ijfixed_int`.
  - Lemma `\label{ijexchange}` (lines 212--221): `card_pow_pair_eq_ijexchange`,
    `card_pow_pair_eq_ijexchange_int`.
  - Stronger bound remark comparison (lines 286--287):
    `card_pow_pair_ijfixed_sub_ijexchange_of_le_add_largestProperDivisor`.
-/

@[expose] public section

namespace Papers.arxiv_2408_01211

open Equiv Equiv.Perm Finset Function

/-- **Lemma (`\label{itoi}`)**: For `1 ≤ k`, `2 * k + 1 ≤ n`, `i ≠ j`, and `y ∉ {i, j}`, the number
of `π : Perm (Fin n)` with `(π ^ k) i = i` and `(π ^ k) j = y` is
$(\tau(k) n - \tau(k)^2 - \sigma(k)) (n - 3)!$. -/
theorem card_pow_pair_eq_itoi_int {n k : ℕ} (hk : 1 ≤ k) (hn : 2 * k + 1 ≤ n)
    {i j y : Fin n} (hij : i ≠ j) (hiy : i ≠ y) (hjy : j ≠ y) :
    ((Finset.univ.filter fun π : Perm (Fin n) ↦ (π ^ k) i = i ∧ (π ^ k) j = y).card : ℤ) =
      ((ArithmeticFunction.sigma 0 k : ℤ) * n - (ArithmeticFunction.sigma 0 k : ℤ) ^ 2 -
        (ArithmeticFunction.sigma 1 k : ℤ)) * ((n - 3).factorial : ℤ) := by
  have hk0 : k ≠ 0 := by omega
  let S_all := Finset.univ.filter fun π : Perm (Fin n) ↦ (π ^ k) i = i ∧ (π ^ k) j = y
  let S_large := S_all.filter fun π : Perm (Fin n) ↦ k + 1 ≤ minimalPeriod π j
  let S_small := S_all.filter fun π : Perm (Fin n) ↦ minimalPeriod π j ≤ k
  have hpart : S_all.card = S_large.card + S_small.card := by
    rw [← Finset.card_filter_add_card_filter_not
      (fun π : Perm (Fin n) ↦ k + 1 ≤ minimalPeriod π j)]
    congr 2; ext π; simp [S_small]
  have hlarge : S_large.card = ∑ d ∈ k.divisors, (n - d - k) * (n - 3).factorial := by
    let idx := k.divisors.biUnion fun d ↦ Finset.Icc (k + 1) (n - d) |>.image fun l ↦ (d, l)
    have hidx_card : idx.card = ∑ d ∈ k.divisors, (n - d - k) := by
      rw [Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun d hd ↦ ?_
        rw [Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).2), Nat.card_Icc]
        have hdk : d ≤ k := Nat.divisor_le hd; omega
      · intro d₁ _ d₂ _ hne
        simp only [Function.onFun, Finset.disjoint_left]; intro p hp₁ hp₂
        rcases Finset.mem_image.mp hp₁ with ⟨_, _, rfl⟩
        rcases Finset.mem_image.mp hp₂ with ⟨_, _, h2⟩
        exact hne (Prod.mk.inj h2).1.symm
    have hbij : S_large.card = idx.card * (n - 3).factorial := by
      have hunion : idx.biUnion (fun p : ℕ × ℕ ↦
          Finset.univ.filter fun π : Perm (Fin n) ↦
            ¬ π.SameCycle i j ∧ minimalPeriod π i = p.1 ∧ minimalPeriod π j = p.2 ∧ (π ^ k) j = y) =
          S_large := by
        ext π
        simp only [Finset.mem_biUnion, idx, Finset.mem_image, Finset.mem_Icc, Finset.mem_filter,
          Finset.mem_univ, true_and, S_large, S_all]
        constructor
        · rintro ⟨⟨d, l⟩, ⟨d', hd', l', ⟨hkl, hln⟩, hpair⟩, _, hpi, hpj, hkj⟩
          have hd_dvd : d ∣ k := (Prod.mk.inj hpair).1 ▸ Nat.dvd_of_mem_divisors hd'
          have hki : (π ^ k) i = i := by
            change IsPeriodicPt π k i
            rw [isPeriodicPt_iff_minimalPeriod_dvd, hpi]
            exact hd_dvd
          rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩
          have := Nat.divisor_le hd'
          exact ⟨⟨hki, hkj⟩, by omega⟩
        · rintro ⟨⟨hki, hkj⟩, hkl⟩
          have hd_dvd : minimalPeriod π i ∣ k :=
            (isPeriodicPt_iff_minimalPeriod_dvd).mp (by
              change (π^[k]) i = i
              rw [← coe_pow]
              exact hki)
          have hnsc : ¬ π.SameCycle i j := by
            intro hsc
            rcases hsc with ⟨m, rfl⟩
            have hfix_j : (π ^ k) ((π ^ m) i) = (π ^ m) i := by
              rw [← Perm.mul_apply, ← zpow_natCast, ← zpow_add, add_comm, zpow_add, Perm.mul_apply,
                zpow_natCast, hki]
            exact hjy (hkj.symm.trans hfix_j).symm
          have hsum_le : minimalPeriod π i + minimalPeriod π j ≤ n := by
            let A := (Finset.range (minimalPeriod π i)).image fun m ↦ (π ^ m) i
            let B := (Finset.range (minimalPeriod π j)).image fun m ↦ (π ^ m) j
            have hA_inj : Set.InjOn (fun m ↦ (π ^ m) i) (Finset.range (minimalPeriod π i)) := by
              intro a ha b hb hab
              dsimp only at hab
              rw [Finset.coe_range, Set.mem_Iio] at ha hb; rw [coe_pow, coe_pow] at hab
              exact (iterate_eq_iterate_iff_of_lt_minimalPeriod ha hb).mp hab
            have hB_inj : Set.InjOn (fun m ↦ (π ^ m) j) (Finset.range (minimalPeriod π j)) := by
              intro a ha b hb hab
              dsimp only at hab
              rw [Finset.coe_range, Set.mem_Iio] at ha hb; rw [coe_pow, coe_pow] at hab
              exact (iterate_eq_iterate_iff_of_lt_minimalPeriod ha hb).mp hab
            have hdisj : _root_.Disjoint A B := by
              rw [Finset.disjoint_left]; intro x hxA hxB
              rcases Finset.mem_image.mp hxA with ⟨a, _, rfl⟩
              rcases Finset.mem_image.mp hxB with ⟨b, _, hab⟩
              have h1 : π.SameCycle i ((π ^ a) i) := ⟨(a : ℤ), by simp⟩
              have h2 : π.SameCycle ((π ^ a) i) j := ⟨-(b : ℤ), by
                rw [← hab, zpow_neg, zpow_natCast, ← Perm.mul_apply, inv_mul_cancel,
                  Perm.one_apply]⟩
              exact hnsc (h1.trans h2)
            have hle := (A ∪ B).card_le_univ
            rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injOn hA_inj,
              Finset.card_image_of_injOn hB_inj, Finset.card_range, Finset.card_range,
              Fintype.card_fin] at hle
            exact hle
          refine ⟨(minimalPeriod π i, minimalPeriod π j),
            ⟨minimalPeriod π i, Nat.mem_divisors.mpr ⟨hd_dvd, hk0⟩, minimalPeriod π j,
              ⟨hkl, by omega⟩, rfl⟩, hnsc, rfl, rfl, hkj⟩
      rw [← hunion, Finset.card_biUnion]
      swap
      · intro p₁ _ p₂ _ hne
        simp only [Function.onFun, Finset.disjoint_left]; intro π h1 h2
        rw [Finset.mem_filter] at h1 h2
        exact hne (Prod.ext (h1.2.2.1.symm.trans h2.2.2.1) (h1.2.2.2.1.symm.trans h2.2.2.2.1))
      rw [← smul_eq_mul, ← Finset.sum_const]
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      rcases Finset.mem_biUnion.mp hp with ⟨d, hd, hp'⟩
      rcases Finset.mem_image.mp hp' with ⟨l, hl, rfl⟩
      rw [Finset.mem_Icc] at hl
      exact card_perm_not_sameCycle_minimalPeriod_and_pow_eq hij hiy hjy
        (Nat.pos_of_mem_divisors hd) hk (by omega) (by omega)
    rw [hbij, hidx_card, Finset.sum_mul]
  have hsmall : S_small.card =
      ∑ d ∈ k.divisors, (k - ArithmeticFunction.sigma 0 k) * (n - 3).factorial := by
    let l_set := (Finset.Icc 1 k).filter fun l ↦ ¬ l ∣ k
    have hl_card : l_set.card = k - ArithmeticFunction.sigma 0 k := by
      have hsub : k.divisors ⊆ Finset.Icc 1 k := fun l hl ↦
        Finset.mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hl, Nat.divisor_le hl⟩
      have heq : l_set = Finset.Icc 1 k \ k.divisors := by
        ext l; simp [l_set, Nat.mem_divisors, hk0]
      rw [heq, Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, Nat.card_Icc,
        ArithmeticFunction.sigma_zero_apply]
      omega
    let idx := k.divisors.biUnion fun d ↦ l_set.image fun l ↦ (d, l)
    have hidx_card : idx.card = ∑ d ∈ k.divisors, (k - ArithmeticFunction.sigma 0 k) := by
      rw [Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun d _ ↦ ?_
        rw [Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).2), hl_card]
      · intro d₁ _ d₂ _ hne
        simp only [Function.onFun, Finset.disjoint_left]; intro p hp₁ hp₂
        rcases Finset.mem_image.mp hp₁ with ⟨_, _, rfl⟩
        rcases Finset.mem_image.mp hp₂ with ⟨_, _, h2⟩
        exact hne (Prod.mk.inj h2).1.symm
    have hbij : S_small.card = idx.card * (n - 3).factorial := by
      have hunion : idx.biUnion (fun p : ℕ × ℕ ↦
          Finset.univ.filter fun π : Perm (Fin n) ↦
            ¬ π.SameCycle i j ∧ minimalPeriod π i = p.1 ∧ minimalPeriod π j = p.2 ∧
              (π ^ (k % p.2)) j = y) = S_small := by
        ext π
        simp only [Finset.mem_biUnion, idx, Finset.mem_image, Finset.mem_filter, Finset.mem_Icc,
          Finset.mem_univ, true_and, S_small, S_all, l_set]
        constructor
        · rintro ⟨⟨d, l⟩, ⟨d', hd', l', ⟨⟨hl1, hlk⟩, _⟩, hpair⟩, _, hpi, hpj, hmod⟩
          have hd_dvd : d ∣ k := (Prod.mk.inj hpair).1 ▸ Nat.dvd_of_mem_divisors hd'
          have hki : (π ^ k) i = i := by
            change IsPeriodicPt π k i
            rw [isPeriodicPt_iff_minimalPeriod_dvd, hpi]
            exact hd_dvd
          have hkj : (π ^ k) j = y := by
            have hp : IsPeriodicPt π l j := by rw [isPeriodicPt_iff_minimalPeriod_dvd, hpj]
            have h := hp.iterate_mod_apply k; rw [← coe_pow, ← coe_pow] at h
            exact h.symm.trans hmod
          rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩
          have := Nat.divisor_le hd'
          exact ⟨⟨hki, hkj⟩, by omega⟩
        · rintro ⟨⟨hki, hkj⟩, hjk⟩
          have hd_dvd : minimalPeriod π i ∣ k :=
            (isPeriodicPt_iff_minimalPeriod_dvd).mp (by
              change (π^[k]) i = i
              rw [← coe_pow]
              exact hki)
          have hj_pos : 1 ≤ minimalPeriod π j :=
            minimalPeriod_pos_of_mem_periodicPts (π.injective.mem_periodicPts j)
          have hj_ndvd : ¬ minimalPeriod π j ∣ k := by
            intro hdvd
            have hfix : (π ^ k) j = j := by
              change IsPeriodicPt π k j
              rw [isPeriodicPt_iff_minimalPeriod_dvd]
              exact hdvd
            exact hjy (hkj.symm.trans hfix).symm
          have hnsc : ¬ π.SameCycle i j := by
            intro hsc
            rcases hsc with ⟨m, rfl⟩
            have hfix_j : (π ^ k) ((π ^ m) i) = (π ^ m) i := by
              rw [← Perm.mul_apply, ← zpow_natCast, ← zpow_add, add_comm, zpow_add, Perm.mul_apply,
                zpow_natCast, hki]
            exact hjy (hkj.symm.trans hfix_j).symm
          have hmod : (π ^ (k % minimalPeriod π j)) j = y := by
            have hp : IsPeriodicPt π (minimalPeriod π j) j := isPeriodicPt_minimalPeriod π j
            have h := hp.iterate_mod_apply k; rw [← coe_pow, ← coe_pow] at h; exact h.trans hkj
          refine ⟨(minimalPeriod π i, minimalPeriod π j),
            ⟨minimalPeriod π i, Nat.mem_divisors.mpr ⟨hd_dvd, hk0⟩, minimalPeriod π j,
              ⟨⟨hj_pos, hjk⟩, hj_ndvd⟩, rfl⟩, hnsc, rfl, rfl, hmod⟩
      rw [← hunion, Finset.card_biUnion]
      swap
      · intro p₁ _ p₂ _ hne
        simp only [Function.onFun, Finset.disjoint_left]; intro π h1 h2
        rw [Finset.mem_filter] at h1 h2
        exact hne (Prod.ext (h1.2.2.1.symm.trans h2.2.2.1) (h1.2.2.2.1.symm.trans h2.2.2.2.1))
      rw [← smul_eq_mul, ← Finset.sum_const]
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      rcases Finset.mem_biUnion.mp hp with ⟨d, hd, hp'⟩
      rcases Finset.mem_image.mp hp' with ⟨l, hl, rfl⟩
      rw [Finset.mem_filter, Finset.mem_Icc] at hl
      have hmod_pos : 1 ≤ k % l :=
        Nat.pos_of_ne_zero fun h0 ↦ hl.2 (Nat.dvd_of_mod_eq_zero h0)
      have hdk : d ≤ k := Nat.divisor_le hd
      exact card_perm_not_sameCycle_minimalPeriod_and_pow_eq hij hiy hjy
        (Nat.pos_of_mem_divisors hd) hmod_pos (Nat.mod_lt k (by omega)) (by omega)
    rw [hbij, hidx_card, Finset.sum_mul]
  have htau_le : ArithmeticFunction.sigma 0 k ≤ k := by
    rw [ArithmeticFunction.sigma_zero_apply]; exact Nat.card_divisors_le_self k
  have hsum_d : ∑ d ∈ k.divisors, (d : ℤ) = (ArithmeticFunction.sigma 1 k : ℤ) := by
    rw [ArithmeticFunction.sigma_one_apply]; push_cast; rfl
  rw [hpart, hlarge, hsmall]
  push_cast
  rw [← Finset.sum_add_distrib]
  calc
    ∑ d ∈ k.divisors, (((n - d - k : ℕ) : ℤ) * ((n - 3).factorial : ℤ) +
        ((k - ArithmeticFunction.sigma 0 k : ℕ) : ℤ) * ((n - 3).factorial : ℤ)) =
      (∑ d ∈ k.divisors, ((n : ℤ) - (d : ℤ) - (ArithmeticFunction.sigma 0 k : ℤ))) *
        ((n - 3).factorial : ℤ) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun d hd ↦ ?_
      have hdk : d ≤ k := Nat.divisor_le hd
      have h1 : ((n - d - k : ℕ) : ℤ) = (n : ℤ) - (d : ℤ) - (k : ℤ) := by omega
      have h2 : ((k - ArithmeticFunction.sigma 0 k : ℕ) : ℤ) =
          (k : ℤ) - (ArithmeticFunction.sigma 0 k : ℤ) := by omega
      rw [h1, h2]; ring
    _ = ((ArithmeticFunction.sigma 0 k : ℤ) * n - (ArithmeticFunction.sigma 0 k : ℤ) ^ 2 -
          (ArithmeticFunction.sigma 1 k : ℤ)) * ((n - 3).factorial : ℤ) := by
      congr 1
      simp only [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
      rw [hsum_d, ← ArithmeticFunction.sigma_zero_apply]
      ring

/-- **Lemma (`\label{itoj}`)**: For `1 ≤ k`, `2 * k + 1 ≤ n`, `i ≠ j`, and `y ∉ {i, j}`, the number
of `π : Perm (Fin n)` with `(π ^ k) i = j` and `(π ^ k) j = y` is
$(n - \tau(k) - \tau_{\mathrm{o}}(k)) (n - 3)!$. -/
theorem card_pow_pair_eq_itoj_int {n k : ℕ} (hk : 1 ≤ k) (hn : 2 * k + 1 ≤ n)
    {i j y : Fin n} (hij : i ≠ j) (hiy : i ≠ y) (hjy : j ≠ y) :
    ((Finset.univ.filter fun π : Perm (Fin n) ↦ (π ^ k) i = j ∧ (π ^ k) j = y).card : ℤ) =
      ((n : ℤ) - (ArithmeticFunction.sigma 0 k : ℤ) - (oddDivisorCount k : ℤ)) *
        ((n - 3).factorial : ℤ) := by
  have hk0 : k ≠ 0 := by omega
  let S_all := Finset.univ.filter fun π : Perm (Fin n) ↦ (π ^ k) i = j ∧ (π ^ k) j = y
  let S_large := S_all.filter fun π : Perm (Fin n) ↦ k + 1 ≤ minimalPeriod π i
  let S_small := S_all.filter fun π : Perm (Fin n) ↦ minimalPeriod π i ≤ k
  have hpart : S_all.card = S_large.card + S_small.card := by
    rw [← Finset.card_filter_add_card_filter_not
      (fun π : Perm (Fin n) ↦ k + 1 ≤ minimalPeriod π i)]
    congr 2; ext π; simp [S_small]
  have hlarge : S_large.card = (n - k - 1) * (n - 3).factorial := by
    let l_set := (Finset.Icc (k + 1) n).erase (2 * k)
    have hl_card : l_set.card = n - k - 1 := by
      have hmem : 2 * k ∈ Finset.Icc (k + 1) n := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      rw [Finset.card_erase_of_mem hmem, Nat.card_Icc]; omega
    have hbij : S_large.card = l_set.card * (n - 3).factorial := by
      have hunion : l_set.biUnion (fun l ↦
          Finset.univ.filter fun π : Perm (Fin n) ↦
            minimalPeriod π i = l ∧ (π ^ k) i = j ∧ (π ^ (2 * k)) i = y) = S_large := by
        ext π
        simp only [Finset.mem_biUnion, l_set, Finset.mem_erase, Finset.mem_Icc, Finset.mem_filter,
          Finset.mem_univ, true_and, S_large, S_all]
        constructor
        · rintro ⟨l, ⟨_, hkl, _⟩, _, hki, h2ki⟩
          have hkj : (π ^ k) j = y := by
            rw [← hki, ← Perm.mul_apply, ← pow_add, show k + k = 2 * k by ring, h2ki]
          exact ⟨⟨hki, hkj⟩, by omega⟩
        · rintro ⟨⟨hki, hkj⟩, hkl⟩
          have h2ki : (π ^ (2 * k)) i = y := by
            rw [show 2 * k = k + k by ring, pow_add, Perm.mul_apply, hki, hkj]
          have hne2k : minimalPeriod π i ≠ 2 * k := by
            intro h2k
            have hfix : (π ^ (2 * k)) i = i := by rw [← h2k, coe_pow]; exact iterate_minimalPeriod
            exact hiy (hfix.symm.trans h2ki)
          have hle_n : minimalPeriod π i ≤ n := by
            simpa [Fintype.card_fin] using minimalPeriod_le_card (f := π) (x := i)
          exact ⟨minimalPeriod π i, ⟨hne2k, hkl, hle_n⟩, rfl, hki, h2ki⟩
      rw [← hunion, Finset.card_biUnion]
      swap
      · intro l₁ _ l₂ _ hne
        simp only [Function.onFun, Finset.disjoint_left]; intro π h1 h2
        rw [Finset.mem_filter] at h1 h2
        exact hne (h1.2.1.symm.trans h2.2.1)
      have hsum : ∑ l ∈ l_set,
          (Finset.univ.filter fun π : Perm (Fin n) ↦
            minimalPeriod π i = l ∧ (π ^ k) i = j ∧ (π ^ (2 * k)) i = y).card =
          ∑ _l ∈ l_set, (n - 3).factorial := by
        refine Finset.sum_congr rfl fun l hl ↦ ?_
        rw [Finset.mem_erase, Finset.mem_Icc] at hl
        exact card_perm_minimalPeriod_and_two_pow_eq hij hiy hjy hk (by omega) hl.1 hl.2.2
      rw [hsum, Finset.sum_const, smul_eq_mul]
    rw [hbij, hl_card]
  have hsmall : S_small.card = (k + 1 - ArithmeticFunction.sigma 0 k - oddDivisorCount k) *
      (n - 3).factorial := by
    let A := (Finset.Icc 1 k).filter fun l ↦ ¬ l ∣ k
    let B := (Finset.Icc 1 k).filter fun l ↦
      ¬ l ∣ k ∧ ((Finset.Icc 1 (2 * k)).filter fun m ↦ m % 2 = 1 ∧ 2 * k = m * l).Nonempty
    let l_set := A \ B
    have hsubBA : B ⊆ A := fun l hl ↦ by
      rw [Finset.mem_filter] at hl ⊢; exact ⟨hl.1, hl.2.1⟩
    have hA_card : A.card = k - ArithmeticFunction.sigma 0 k := by
      have hsub : k.divisors ⊆ Finset.Icc 1 k := fun l hl ↦
        Finset.mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hl, Nat.divisor_le hl⟩
      have heq : A = Finset.Icc 1 k \ k.divisors := by
        ext l; simp [A, Nat.mem_divisors, hk0]
      rw [heq, Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, Nat.card_Icc,
        ArithmeticFunction.sigma_zero_apply]
      omega
    have hB_card : B.card = oddDivisorCount k - 1 := card_filter_odd_mul_eq_two_mul_sub_one hk
    have hodd_pos : 1 ≤ oddDivisorCount k := by
      rw [oddDivisorCount_def]
      exact ArithmeticFunction.sigma_pos 0 _ (by
        have := odd_div_pow_padicValNat hk; rcases this with ⟨r, hr⟩; omega)
    have hB_le_A : B.card ≤ A.card := Finset.card_le_card hsubBA
    have hl_card : l_set.card = k + 1 - ArithmeticFunction.sigma 0 k - oddDivisorCount k := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsubBA, hA_card, hB_card]; omega
    have hbij : S_small.card = l_set.card * (n - 3).factorial := by
      have hunion : l_set.biUnion (fun l ↦
          Finset.univ.filter fun π : Perm (Fin n) ↦
            minimalPeriod π i = l ∧ (π ^ (k % l)) i = j ∧ (π ^ (2 * (k % l))) i = y) = S_small := by
        ext π
        simp only [Finset.mem_biUnion, l_set, A, B, Finset.mem_sdiff, Finset.mem_filter,
          Finset.mem_Icc, Finset.mem_univ, true_and, S_small, S_all]
        constructor
        · rintro ⟨l, ⟨⟨⟨hl1, hlk⟩, _⟩, _⟩, hper, hmod1, hmod2⟩
          have hp : IsPeriodicPt π l i :=
            (isPeriodicPt_iff_minimalPeriod_dvd).mpr (by rw [hper])
          have hki : (π ^ k) i = j := by
            have h := hp.iterate_mod_apply k; rw [← coe_pow, ← coe_pow] at h
            exact h.symm.trans hmod1
          have hkj : (π ^ k) j = y := by
            rw [← hki, ← Perm.mul_apply, ← pow_add]
            have h1 := hp.iterate_mod_apply (k + k)
            have h2 := hp.iterate_mod_apply (2 * (k % l))
            rw [← coe_pow, ← coe_pow] at h1 h2
            have hmeq : (k + k) % l = (2 * (k % l)) % l := by
              rw [show k + k = 2 * k by ring, Nat.mul_mod 2 k l, Nat.mul_mod 2 (k % l) l,
                Nat.mod_mod]
            rw [← h1, hmeq, h2]; exact hmod2
          exact ⟨⟨hki, hkj⟩, by omega⟩
        · rintro ⟨⟨hki, hkj⟩, hik⟩
          set l := minimalPeriod π i
          have hl_pos : 1 ≤ l :=
            minimalPeriod_pos_of_mem_periodicPts (π.injective.mem_periodicPts i)
          have hl_ndvd : ¬ l ∣ k := by
            intro hdvd
            have hfix : (π ^ k) i = i := by
              change IsPeriodicPt π k i
              rw [isPeriodicPt_iff_minimalPeriod_dvd]
              exact hdvd
            exact hij (hfix.symm.trans hki)
          have hp : IsPeriodicPt π l i := isPeriodicPt_minimalPeriod π i
          have hmod1 : (π ^ (k % l)) i = j := by
            have h := hp.iterate_mod_apply k; rw [← coe_pow, ← coe_pow] at h; exact h.trans hki
          have hmod2 : (π ^ (2 * (k % l))) i = y := by
            have h2 := hp.iterate_mod_apply (2 * (k % l))
            have h1 := hp.iterate_mod_apply (2 * k)
            rw [← coe_pow, ← coe_pow] at h1 h2
            have hmeq : (2 * (k % l)) % l = (2 * k) % l := by
              rw [Nat.mul_mod 2 (k % l) l, Nat.mul_mod 2 k l, Nat.mod_mod]
            rw [← h2, hmeq, h1, show 2 * k = k + k by ring, pow_add, Perm.mul_apply, hki, hkj]
          have hl_ne_2t : l ≠ 2 * (k % l) := by
            intro h2t
            have hfix : (π ^ (2 * (k % l))) i = i := by
              rw [← h2t]
              change IsPeriodicPt π l i
              exact isPeriodicPt_minimalPeriod π i
            exact hiy (hfix.symm.trans hmod2)
          have hnot_odd :
              ¬ ((Finset.Icc 1 (2 * k)).filter fun m ↦ m % 2 = 1 ∧ 2 * k = m * l).Nonempty := by
            rintro ⟨m, hm_mem⟩
            rw [Finset.mem_filter] at hm_mem
            rcases Nat.odd_iff.mpr hm_mem.2.1 with ⟨r, rfl⟩
            have h2k : 2 * k = 2 * (r * l) + l := by linarith [hm_mem.2.2]
            apply hl_ne_2t
            have hdiv : k = r * l + l / 2 := by omega
            have hmod_val : k % l = l / 2 := by
              rw [hdiv, Nat.mul_add_mod_self_right,
                Nat.mod_eq_of_lt (Nat.div_lt_self hl_pos (by omega))]
            omega
          exact ⟨l, ⟨⟨⟨hl_pos, hik⟩, hl_ndvd⟩, fun h ↦ hnot_odd h.2.2⟩, rfl, hmod1, hmod2⟩
      rw [← hunion, Finset.card_biUnion]
      swap
      · intro l₁ _ l₂ _ hne
        simp only [Function.onFun, Finset.disjoint_left]; intro π h1 h2
        rw [Finset.mem_filter] at h1 h2
        exact hne (h1.2.1.symm.trans h2.2.1)
      have hsum : ∑ l ∈ l_set,
          (Finset.univ.filter fun π : Perm (Fin n) ↦
            minimalPeriod π i = l ∧ (π ^ (k % l)) i = j ∧ (π ^ (2 * (k % l))) i = y).card =
          ∑ _l ∈ l_set, (n - 3).factorial := by
        refine Finset.sum_congr rfl fun l hl ↦ ?_
        simp only [l_set, A, B, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_Icc] at hl
        have hmod_pos : 1 ≤ k % l :=
          Nat.pos_of_ne_zero fun h0 ↦ hl.1.2 (Nat.dvd_of_mod_eq_zero h0)
        have hl_ne_2t : l ≠ 2 * (k % l) := by
          intro h2t
          apply hl.2
          have hdiv_mod := Nat.div_add_mod k l
          have hl2 : 2 ≤ l := by
            by_contra hlt
            have hl1 : l = 1 := by omega
            exact hl.1.2 (hl1 ▸ one_dvd k)
          have hdiv_le : k / l ≤ k / 2 := Nat.div_le_div_left hl2 (by omega)
          have hm_le : 2 * (k / l) + 1 ≤ 2 * k := by omega
          refine ⟨hl.1.1, hl.1.2, ⟨2 * (k / l) + 1, Finset.mem_filter.mpr
            ⟨Finset.mem_Icc.mpr ⟨by omega, hm_le⟩, by omega, by nlinarith⟩⟩⟩
        exact card_perm_minimalPeriod_and_two_pow_eq hij hiy hjy hmod_pos (Nat.mod_lt k (by omega))
          hl_ne_2t (by omega)
      rw [hsum, Finset.sum_const, smul_eq_mul]
    rw [hbij, hl_card]
  have htau_le : ArithmeticFunction.sigma 0 k ≤ k := by
    rw [ArithmeticFunction.sigma_zero_apply]; exact Nat.card_divisors_le_self k
  have hodd_pos : 1 ≤ oddDivisorCount k := by
    rw [oddDivisorCount_def]
    exact ArithmeticFunction.sigma_pos 0 _ (by
      have := odd_div_pow_padicValNat hk; rcases this with ⟨r, hr⟩; omega)
  have hsum_le : ArithmeticFunction.sigma 0 k + oddDivisorCount k ≤ k + 1 := by
    have hB_le : oddDivisorCount k - 1 ≤ k - ArithmeticFunction.sigma 0 k := by
      rw [← card_filter_odd_mul_eq_two_mul_sub_one hk]
      have hsub : ((Finset.Icc 1 k).filter fun l ↦
          ¬ l ∣ k ∧ ((Finset.Icc 1 (2 * k)).filter fun m ↦ m % 2 = 1 ∧ 2 * k = m * l).Nonempty) ⊆
          (Finset.Icc 1 k).filter fun l ↦ ¬ l ∣ k := fun l hl ↦ by
        rw [Finset.mem_filter] at hl ⊢; exact ⟨hl.1, hl.2.1⟩
      have hA :
          ((Finset.Icc 1 k).filter fun l ↦ ¬ l ∣ k).card = k - ArithmeticFunction.sigma 0 k := by
        have hsub' : k.divisors ⊆ Finset.Icc 1 k := fun l hl ↦
          Finset.mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hl, Nat.divisor_le hl⟩
        have heq : ((Finset.Icc 1 k).filter fun l ↦ ¬ l ∣ k) = Finset.Icc 1 k \ k.divisors := by
          ext l; simp [Nat.mem_divisors, hk0]
        rw [heq, Finset.card_sdiff, Finset.inter_eq_left.mpr hsub', Nat.card_Icc,
          ArithmeticFunction.sigma_zero_apply]; omega
      exact (Finset.card_le_card hsub).trans_eq hA
    omega
  rw [hpart, hlarge, hsmall]
  push_cast
  have h1 : ((n - k - 1 : ℕ) : ℤ) = (n : ℤ) - (k : ℤ) - 1 := by omega
  have h2 : ((k + 1 - ArithmeticFunction.sigma 0 k - oddDivisorCount k : ℕ) : ℤ) =
      (k : ℤ) + 1 - (ArithmeticFunction.sigma 0 k : ℤ) - (oddDivisorCount k : ℤ) := by omega
  rw [h1, h2]; ring

/-- **Lemma (`\label{ijfixed}`)**: For `1 ≤ k`, `2 * k + 1 ≤ n`, and `i ≠ j`, the number of
`π : Perm (Fin n)` with `(π ^ k) i = i` and `(π ^ k) j = j` is
$(\tau(k)^2 - \tau(k) + \sigma(k)) (n - 2)!$. -/
theorem card_pow_pair_eq_ijfixed_int {n k : ℕ} (hk : 1 ≤ k) (hn : 2 * k + 1 ≤ n)
    {i j : Fin n} (hij : i ≠ j) :
    ((Finset.univ.filter fun π : Perm (Fin n) ↦ (π ^ k) i = i ∧ (π ^ k) j = j).card : ℤ) =
      ((ArithmeticFunction.sigma 0 k : ℤ) ^ 2 - (ArithmeticFunction.sigma 0 k : ℤ) +
        (ArithmeticFunction.sigma 1 k : ℤ)) * ((n - 2).factorial : ℤ) := by
  have hk0 : k ≠ 0 := by omega
  let S_all := Finset.univ.filter fun π : Perm (Fin n) ↦ (π ^ k) i = i ∧ (π ^ k) j = j
  let S_diff := S_all.filter fun π ↦ ¬ π.SameCycle i j
  let S_same := S_all.filter fun π ↦ π.SameCycle i j
  have hpart : S_all.card = S_diff.card + S_same.card := by
    rw [← Finset.card_filter_add_card_filter_not
      (fun π : Perm (Fin n) ↦ ¬ π.SameCycle i j)]
    congr 2; ext π; simp [S_same]
  have hdiff : S_diff.card = ArithmeticFunction.sigma 0 k ^ 2 * (n - 2).factorial := by
    let idx := k.divisors ×ˢ k.divisors
    have hbij : S_diff.card = idx.card * (n - 2).factorial := by
      have hunion : idx.biUnion (fun p : ℕ × ℕ ↦
          Finset.univ.filter fun π : Perm (Fin n) ↦
            ¬ π.SameCycle i j ∧ minimalPeriod π i = p.1 ∧ minimalPeriod π j = p.2) = S_diff := by
        ext π
        simp only [Finset.mem_biUnion, idx, Finset.mem_product, Finset.mem_filter,
          Finset.mem_univ, true_and, S_diff, S_all]
        constructor
        · rintro ⟨⟨d₁, d₂⟩, ⟨hd₁, hd₂⟩, hnsc, hp1, hp2⟩
          refine ⟨⟨?_, ?_⟩, hnsc⟩
          · change IsPeriodicPt π k i
            rw [isPeriodicPt_iff_minimalPeriod_dvd, hp1]
            exact Nat.dvd_of_mem_divisors hd₁
          · change IsPeriodicPt π k j
            rw [isPeriodicPt_iff_minimalPeriod_dvd, hp2]
            exact Nat.dvd_of_mem_divisors hd₂
        · rintro ⟨⟨hki, hkj⟩, hnsc⟩
          exact ⟨(minimalPeriod π i, minimalPeriod π j),
            ⟨Nat.mem_divisors.mpr
                ⟨(isPeriodicPt_iff_minimalPeriod_dvd).mp (by
                  change (π^[k]) i = i
                  rw [← coe_pow]
                  exact hki), hk0⟩,
              Nat.mem_divisors.mpr
                ⟨(isPeriodicPt_iff_minimalPeriod_dvd).mp (by
                  change (π^[k]) j = j
                  rw [← coe_pow]
                  exact hkj), hk0⟩⟩,
            hnsc, rfl, rfl⟩
      rw [← hunion, Finset.card_biUnion]
      swap
      · intro p₁ _ p₂ _ hne
        simp only [Function.onFun, Finset.disjoint_left]; intro π h1 h2
        rw [Finset.mem_filter] at h1 h2
        exact hne (Prod.ext (h1.2.2.1.symm.trans h2.2.2.1) (h1.2.2.2.symm.trans h2.2.2.2))
      rw [← smul_eq_mul, ← Finset.sum_const]
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      rw [Finset.mem_product] at hp
      exact card_perm_not_sameCycle_minimalPeriod hij (Nat.pos_of_mem_divisors hp.1)
        (Nat.pos_of_mem_divisors hp.2)
        (by have := Nat.divisor_le hp.1; have := Nat.divisor_le hp.2; omega)
    rw [hbij, Finset.card_product, ArithmeticFunction.sigma_zero_apply, sq]
  have hsame : S_same.card = ∑ d ∈ k.divisors, (d - 1) * (n - 2).factorial := by
    let idx := k.divisors.biUnion fun d ↦ (Finset.Ico 1 d).image fun t ↦ (d, t)
    have hidx_card : idx.card = ∑ d ∈ k.divisors, (d - 1) := by
      rw [Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun d _ ↦ ?_
        rw [Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).2), Nat.card_Ico]
      · intro d₁ _ d₂ _ hne
        simp only [Function.onFun, Finset.disjoint_left]; intro p hp₁ hp₂
        rcases Finset.mem_image.mp hp₁ with ⟨_, _, rfl⟩
        rcases Finset.mem_image.mp hp₂ with ⟨_, _, h2⟩
        exact hne (Prod.mk.inj h2).1.symm
    have hbij : S_same.card = idx.card * (n - 2).factorial := by
      have hunion : idx.biUnion (fun p : ℕ × ℕ ↦
          Finset.univ.filter fun π : Perm (Fin n) ↦
            minimalPeriod π i = p.1 ∧ (π ^ p.2) i = j) = S_same := by
        ext π
        simp only [Finset.mem_biUnion, idx, Finset.mem_image, Finset.mem_Ico, Finset.mem_filter,
          Finset.mem_univ, true_and, S_same, S_all]
        constructor
        · rintro ⟨⟨d, t⟩, ⟨d', hd', t', ⟨ht1, htd⟩, hpair⟩, hper, hpow_t⟩
          have hd_dvd : d ∣ k := (Prod.mk.inj hpair).1 ▸ Nat.dvd_of_mem_divisors hd'
          have hki : (π ^ k) i = i := by
            change IsPeriodicPt π k i
            rw [isPeriodicPt_iff_minimalPeriod_dvd, hper]
            exact hd_dvd
          have hkj : (π ^ k) j = j := by
            rw [← hpow_t, ← Perm.mul_apply, ← pow_add, Nat.add_comm, pow_add, Perm.mul_apply, hki]
          exact ⟨⟨hki, hkj⟩, ⟨(t : ℤ), by simp [hpow_t]⟩⟩
        · rintro ⟨⟨hki, _⟩, hsc⟩
          have hd_dvd : minimalPeriod π i ∣ k :=
            (isPeriodicPt_iff_minimalPeriod_dvd).mp (by
              change (π^[k]) i = i
              rw [← coe_pow]
              exact hki)
          rcases hsc.exists_nat_pow_eq with ⟨m, hm⟩
          have hp : IsPeriodicPt π (minimalPeriod π i) i := isPeriodicPt_minimalPeriod π i
          have hmod : (π ^ (m % minimalPeriod π i)) i = j := by
            have h := hp.iterate_mod_apply m; rw [← coe_pow, ← coe_pow] at h; exact h.trans hm
          have hmod_pos : 1 ≤ m % minimalPeriod π i :=
            Nat.pos_of_ne_zero fun h0 ↦ hij (by rw [← hmod, h0, pow_zero, Perm.one_apply])
          refine ⟨(minimalPeriod π i, m % minimalPeriod π i),
            ⟨minimalPeriod π i, Nat.mem_divisors.mpr ⟨hd_dvd, hk0⟩, m % minimalPeriod π i,
              ⟨hmod_pos, Nat.mod_lt m (minimalPeriod_pos_of_mem_periodicPts
                (π.injective.mem_periodicPts i))⟩, rfl⟩, rfl, hmod⟩
      rw [← hunion, Finset.card_biUnion]
      swap
      · intro p₁ _ p₂ _ hne
        simp only [Function.onFun, Finset.disjoint_left]; intro π h1 h2
        rw [Finset.mem_filter] at h1 h2
        have hper_eq : p₁.1 = p₂.1 := h1.2.1.symm.trans h2.2.1
        apply hne; ext
        · exact hper_eq
        · have hinj : Set.InjOn (fun m ↦ (π ^ m) i) (Finset.range p₁.1) := by
            intro a ha b hb hab
            dsimp only at hab
            rw [Finset.coe_range, Set.mem_Iio] at ha hb; rw [← h1.2.1] at ha hb
            rw [coe_pow, coe_pow] at hab
            exact (iterate_eq_iterate_iff_of_lt_minimalPeriod ha hb).mp hab
          rcases Finset.mem_biUnion.mp ‹p₁ ∈ idx› with ⟨d₁, _, hp₁⟩
          rcases Finset.mem_image.mp hp₁ with ⟨t₁, ht₁, rfl⟩
          rcases Finset.mem_biUnion.mp ‹p₂ ∈ idx› with ⟨d₂, _, hp₂⟩
          rcases Finset.mem_image.mp hp₂ with ⟨t₂, ht₂, rfl⟩
          rw [Finset.mem_Ico] at ht₁ ht₂
          dsimp at hper_eq
          exact hinj (Finset.mem_coe.mpr (Finset.mem_range.mpr ht₁.2))
            (Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega))) (h1.2.2.trans h2.2.2.symm)
      rw [← smul_eq_mul, ← Finset.sum_const]
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      rcases Finset.mem_biUnion.mp hp with ⟨d, hd, hp'⟩
      rcases Finset.mem_image.mp hp' with ⟨t, ht, rfl⟩
      rw [Finset.mem_Ico] at ht
      have hdk : d ≤ k := Nat.divisor_le hd
      exact card_perm_minimalPeriod_and_pow_eq hij ht.1 ht.2 (by omega)
    rw [hbij, hidx_card, Finset.sum_mul]
  rw [hpart, hdiff, hsame]
  push_cast
  have hsum_d : ∑ d ∈ k.divisors, (d : ℤ) = (ArithmeticFunction.sigma 1 k : ℤ) := by
    rw [ArithmeticFunction.sigma_one_apply]; push_cast; rfl
  have hsum_1 : ∑ _d ∈ k.divisors, (1 : ℤ) = (ArithmeticFunction.sigma 0 k : ℤ) := by
    rw [ArithmeticFunction.sigma_zero_apply]; simp
  have hsum_sub : (∑ d ∈ k.divisors, ((d - 1 : ℕ) : ℤ)) =
      (ArithmeticFunction.sigma 1 k : ℤ) - (ArithmeticFunction.sigma 0 k : ℤ) := by
    have : (∑ d ∈ k.divisors, ((d - 1 : ℕ) : ℤ)) = ∑ d ∈ k.divisors, ((d : ℤ) - 1) := by
      refine Finset.sum_congr rfl fun d hd ↦ ?_
      have := Nat.pos_of_mem_divisors hd; omega
    rw [this, Finset.sum_sub_distrib, hsum_d, hsum_1]
  rw [← Finset.sum_mul, hsum_sub]; ring

/-- **Lemma (`\label{ijexchange}`)**: For `1 ≤ k`, `2 * k + 1 ≤ n`, and `i ≠ j`, the number of
`π : Perm (Fin n)` with `(π ^ k) i = j` and `(π ^ k) j = i` is $\tau_{\mathrm{o}}(k) (n - 2)!$. -/
theorem card_pow_pair_eq_ijexchange {n k : ℕ} (hk : 1 ≤ k) (hn : 2 * k + 1 ≤ n)
    {i j : Fin n} (hij : i ≠ j) :
    (Finset.univ.filter fun π : Perm (Fin n) ↦ (π ^ k) i = j ∧ (π ^ k) j = i).card =
      oddDivisorCount k * (n - 2).factorial := by
  let t_set := k.divisors.filter fun t ↦ ¬ 2 * t ∣ k
  have ht_card : t_set.card = oddDivisorCount k := (oddDivisorCount_eq_card_filter_not_dvd hk).symm
  have hunion : t_set.biUnion (fun t ↦
      Finset.univ.filter fun π : Perm (Fin n) ↦ minimalPeriod π i = 2 * t ∧ (π ^ t) i = j) =
      Finset.univ.filter fun π : Perm (Fin n) ↦ (π ^ k) i = j ∧ (π ^ k) j = i := by
    ext π
    simp only [Finset.mem_biUnion, t_set, Finset.mem_filter, Nat.mem_divisors,
      Finset.mem_univ, true_and]
    constructor
    · rintro ⟨t, ⟨⟨ht_dvd, _⟩, h2t_ndvd⟩, hper, hpow_t⟩
      rcases ht_dvd with ⟨m, hm⟩
      have hm_odd : Odd m := by
        rw [Nat.odd_iff]; by_contra hm_even; apply h2t_ndvd; refine ⟨m / 2, ?_⟩
        have hm2 : m = 2 * (m / 2) := by omega
        calc
          k = t * m := hm
          _ = t * (2 * (m / 2)) := by conv_lhs => rw [hm2]
          _ = 2 * t * (m / 2) := by ring
      rcases hm_odd with ⟨r, rfl⟩
      have hfix : (π ^ (2 * t)) i = i := by rw [← hper, coe_pow]; exact iterate_minimalPeriod
      have hpow_fix : ∀ s : ℕ, (π ^ (2 * t * s)) i = i := fun s ↦ by
        induction s with
        | zero => simp
        | succ s ih => rw [Nat.mul_succ, pow_add, Perm.mul_apply, hfix, ih]
      refine ⟨?_, ?_⟩
      · rw [hm, show t * (2 * r + 1) = t + 2 * t * r by ring, pow_add, Perm.mul_apply,
          hpow_fix r, hpow_t]
      · rw [← hpow_t, ← Perm.mul_apply, ← pow_add, hm,
          show t * (2 * r + 1) + t = 2 * t * (r + 1) by ring, hpow_fix (r + 1)]
    · rintro ⟨hki, hkj⟩
      set l := minimalPeriod π i
      have hl_pos : 1 ≤ l := minimalPeriod_pos_of_mem_periodicPts (π.injective.mem_periodicPts i)
      have h2k_fix : (π ^ (2 * k)) i = i := by
        rw [show 2 * k = k + k by ring, pow_add, Perm.mul_apply, hki, hkj]
      have hl_dvd_2k : l ∣ 2 * k := (isPeriodicPt_iff_minimalPeriod_dvd).mp h2k_fix
      have hl_ndvd_k : ¬ l ∣ k := by
        intro hdvd
        have hfix : (π ^ k) i = i := by
          change IsPeriodicPt π k i
          rw [isPeriodicPt_iff_minimalPeriod_dvd]
          exact hdvd
        exact hij (hki.symm.trans hfix).symm
      have hl_even : 2 ∣ l := by
        have hcop : ¬ Nat.Coprime l 2 := fun hc ↦ hl_ndvd_k (hc.dvd_of_dvd_mul_left hl_dvd_2k)
        rwa [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd Nat.prime_two, not_not] at hcop
      rcases hl_even with ⟨t, hlt⟩
      have ht_dvd_k : t ∣ k := by
        rcases hl_dvd_2k with ⟨q, hq⟩; rw [hlt] at hq; refine ⟨q, ?_⟩; linarith
      have h2t_ndvd : ¬ 2 * t ∣ k := by rwa [← hlt]
      have ht_pos : 1 ≤ t := by omega
      have hp : IsPeriodicPt π (2 * t) i := by
        rw [isPeriodicPt_iff_minimalPeriod_dvd, ← hlt]
      have hmod_eq : (π ^ (k % (2 * t))) i = j := by
        have h := hp.iterate_mod_apply k; rw [← coe_pow, ← coe_pow] at h; exact h.trans hki
      have hk_mod_2t : k % (2 * t) = t := by
        rcases ht_dvd_k with ⟨m, hm⟩
        have hm_odd : Odd m := by
          rw [Nat.odd_iff]; by_contra hm_even; apply h2t_ndvd; refine ⟨m / 2, ?_⟩
          have hm2 : m = 2 * (m / 2) := by omega
          calc
            k = t * m := hm
            _ = t * (2 * (m / 2)) := by conv_lhs => rw [hm2]
            _ = 2 * t * (m / 2) := by ring
        rcases hm_odd with ⟨r, rfl⟩
        rw [hm, show t * (2 * r + 1) = t + 2 * t * r by ring, Nat.add_mul_mod_self_left,
          Nat.mod_eq_of_lt (by omega)]
      rw [hk_mod_2t] at hmod_eq
      exact ⟨t, ⟨⟨ht_dvd_k, by omega⟩, h2t_ndvd⟩, hlt, hmod_eq⟩
  rw [← ht_card, ← hunion, Finset.card_biUnion]
  swap
  · intro t₁ _ t₂ _ hne
    simp only [Function.onFun, Finset.disjoint_left]; intro π h1 h2
    rw [Finset.mem_filter] at h1 h2
    have h2t : 2 * t₁ = 2 * t₂ := h1.2.1.symm.trans h2.2.1
    omega
  rw [← smul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_congr rfl fun t ht ↦ ?_
  rw [Finset.mem_filter, Nat.mem_divisors] at ht
  have ht_pos : 1 ≤ t := Nat.pos_of_mem_divisors (Nat.mem_divisors.mpr ht.1)
  have htk : t ≤ k := Nat.divisor_le (Nat.mem_divisors.mpr ht.1)
  exact card_perm_minimalPeriod_and_pow_eq hij ht_pos (by omega) (by omega)

/-- Integer-cast form of `card_pow_pair_eq_ijexchange`. -/
theorem card_pow_pair_eq_ijexchange_int {n k : ℕ} (hk : 1 ≤ k) (hn : 2 * k + 1 ≤ n)
    {i j : Fin n} (hij : i ≠ j) :
    ((Finset.univ.filter fun π : Perm (Fin n) ↦ (π ^ k) i = j ∧ (π ^ k) j = i).card : ℤ) =
      (oddDivisorCount k : ℤ) * ((n - 2).factorial : ℤ) := by
  rw [card_pow_pair_eq_ijexchange hk hn hij]; push_cast; rfl

/-- **Type-1 formula (line 147)**: For `1 ≤ k`, `2 * k + 1 ≤ n`, `i ≠ j`, and distinct
`x, y ∉ {i, j}`, the number of `π : Perm (Fin n)` with `(π ^ k) i = x` and `(π ^ k) j = y` is
$(n^2 - (2\tau(k) + 3)n + \tau(k)^2 + 3\tau(k) + \tau_{\mathrm{o}}(k) + \sigma(k)) (n - 4)!$. -/
theorem card_pow_pair_eq_typeOne_int {n k : ℕ} (hk : 1 ≤ k) (hn : 2 * k + 1 ≤ n)
    {i j x y : Fin n} (hij : i ≠ j) (hxi : x ≠ i) (hxj : x ≠ j) (hyi : y ≠ i) (hyj : y ≠ j)
    (hxy : x ≠ y) :
    ((Finset.univ.filter fun π : Perm (Fin n) ↦ (π ^ k) i = x ∧ (π ^ k) j = y).card : ℤ) =
      ((n : ℤ) ^ 2 - (2 * (ArithmeticFunction.sigma 0 k : ℤ) + 3) * n +
        (ArithmeticFunction.sigma 0 k : ℤ) ^ 2 + 3 * (ArithmeticFunction.sigma 0 k : ℤ) +
        (oddDivisorCount k : ℤ) + (ArithmeticFunction.sigma 1 k : ℤ)) *
        ((n - 4).factorial : ℤ) := by
  let offDiag := Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 ≠ p.2
  let fiber : Fin n × Fin n → Finset (Perm (Fin n)) := fun p ↦
    Finset.univ.filter fun π : Perm (Fin n) ↦ (π ^ k) i = p.1 ∧ (π ^ k) j = p.2
  have hpart_all : (Finset.univ : Finset (Perm (Fin n))).card = ∑ p ∈ offDiag, (fiber p).card := by
    rw [← Finset.card_biUnion]
    · congr 1; ext π
      simp only [Finset.mem_univ, true_iff, Finset.mem_biUnion, offDiag, fiber, Finset.mem_filter,
        true_and]
      exact ⟨((π ^ k) i, (π ^ k) j), (π ^ k).injective.ne hij, rfl, rfl⟩
    · intro p₁ _ p₂ _ hne
      simp only [Function.onFun, Finset.disjoint_left]; intro π h1 h2
      rw [Finset.mem_filter] at h1 h2
      exact hne (Prod.ext (h1.2.1.symm.trans h2.2.1) (h1.2.2.symm.trans h2.2.2))
  let R := (Finset.univ.erase i).erase j
  have hR_card : R.card = n - 2 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩),
      Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
    omega
  have hn4 : 4 ≤ n := by
    have hmemx : x ∈ R := Finset.mem_erase.mpr ⟨hxj, Finset.mem_erase.mpr ⟨hxi, Finset.mem_univ x⟩⟩
    have hmemy : y ∈ R := Finset.mem_erase.mpr ⟨hyj, Finset.mem_erase.mpr ⟨hyi, Finset.mem_univ y⟩⟩
    have hle : ({x, y} : Finset (Fin n)).card ≤ R.card :=
      Finset.card_le_card (Finset.insert_subset hmemx (Finset.singleton_subset_iff.mpr hmemy))
    rw [Finset.card_pair hxy, hR_card] at hle; omega
  let P1 := offDiag.filter fun p ↦ p.1 ∈ R ∧ p.2 ∈ R
  let P2 := R.image fun z ↦ (i, z)
  let P3 := R.image fun z ↦ (z, j)
  let P4 := R.image fun z ↦ (j, z)
  let P5 := R.image fun z ↦ (z, i)
  have hoff_eq :
      offDiag = ({(i, j), (j, i)} : Finset (Fin n × Fin n)) ∪ P1 ∪ P2 ∪ P3 ∪ P4 ∪ P5 := by
    ext ⟨a, b⟩
    simp only [offDiag, P1, P2, P3, P4, P5, R, Finset.mem_union, Finset.mem_insert,
      Finset.mem_singleton, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
      Finset.mem_erase, and_true, Prod.mk.injEq]
    constructor
    · intro hab
      by_cases hai : a = i
      · subst hai
        by_cases hbj : b = j
        · simp [hbj]
        · left; left; left; right; exact ⟨b, ⟨hbj, hab.symm⟩, rfl, rfl⟩
      · by_cases haj : a = j
        · subst haj
          by_cases hbi : b = i
          · simp [hbi]
          · left; right; exact ⟨b, ⟨hab.symm, hbi⟩, rfl, rfl⟩
        · by_cases hbj : b = j
          · left; left; right; exact ⟨a, ⟨haj, hai⟩, rfl, hbj.symm⟩
          · by_cases hbi : b = i
            · right; exact ⟨a, ⟨haj, hai⟩, rfl, hbi.symm⟩
            · left; left; left; left; right; exact ⟨hab, ⟨haj, hai⟩, ⟨hbj, hbi⟩⟩
    · intro h
      rcases h with (((((⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | ⟨hab, _⟩) | ⟨z, ⟨_, hzi⟩, rfl, rfl⟩) |
        ⟨z, ⟨hzj, _⟩, rfl, rfl⟩) | ⟨z, ⟨hzj, _⟩, rfl, rfl⟩) | ⟨z, ⟨_, hzi⟩, rfl, rfl⟩
      · exact hij
      · exact hij.symm
      · exact hab
      · exact hzi.symm
      · exact hzj
      · exact hzj.symm
      · exact hzi
  have hP1_card : P1.card = (n - 2) * (n - 3) := by
    have hbij : P1.card = (R.offDiag).card := by
      refine Finset.card_bij (fun p _ ↦ p) ?_ (fun _ _ _ _ h ↦ h) ?_
      · intro p hp
        simp only [P1, offDiag, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        exact Finset.mem_offDiag.mpr ⟨hp.2.1, hp.2.2, hp.1⟩
      · intro p hp
        rcases Finset.mem_offDiag.mp hp with ⟨h1, h2, hne⟩
        exact ⟨p,
          Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩, h1, h2⟩, rfl⟩
    have hn2 : n - 2 = (n - 3) + 1 := by omega
    have hmul : ((n - 3) + 1) * ((n - 3) + 1) =
        ((n - 3) + 1) + ((n - 3) + 1) * (n - 3) := by ring
    rw [hbij, Finset.offDiag_card, hR_card, hn2, hmul, Nat.add_sub_cancel_left]
  have hP1_const : ∀ p ∈ P1, (fiber p).card = (fiber (x, y)).card := by
    intro ⟨a, b⟩ hp
    simp only [P1, offDiag, R, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase,
      and_true] at hp
    exact card_pow_pair_eq_independent n k hp.2.1.2 hp.2.1.1 hp.2.2.2 hp.2.2.1
      hxi hxj hyi hyj (iff_of_false hp.1 hxy)
  have hsum_off : (∑ p ∈ offDiag, (fiber p).card : ℤ) =
      (fiber (i, j)).card + (fiber (j, i)).card + (P1.card : ℤ) * (fiber (x, y)).card +
      (∑ z ∈ R, (fiber (i, z)).card) + (∑ z ∈ R, (fiber (z, j)).card) +
      (∑ z ∈ R, (fiber (j, z)).card) + (∑ z ∈ R, (fiber (z, i)).card) := by
    rw [hoff_eq]
    have hd1 : _root_.Disjoint ({(i, j), (j, i)} : Finset (Fin n × Fin n)) P1 := by
      rw [Finset.disjoint_left]; intro p hp1 hp2
      simp only [Finset.mem_insert, Finset.mem_singleton, P1, R, Finset.mem_filter,
        Finset.mem_erase] at hp1 hp2
      rcases hp1 with rfl | rfl <;> simp at hp2
    have hd2 : _root_.Disjoint ({(i, j), (j, i)} ∪ P1) P2 := by
      rw [Finset.disjoint_left]; intro p hp1 hp2
      rcases Finset.mem_image.mp hp2 with ⟨z, hz, rfl⟩
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, P1, R,
        Finset.mem_filter, Finset.mem_erase, Prod.mk.injEq] at hp1 hz
      rcases hp1 with (⟨_, rfl⟩ | ⟨hji, _⟩) | ⟨_, ⟨hii, _⟩, _⟩ <;> simp_all
    have hd3 : _root_.Disjoint ({(i, j), (j, i)} ∪ P1 ∪ P2) P3 := by
      rw [Finset.disjoint_left]; intro p hp1 hp2
      rcases Finset.mem_image.mp hp2 with ⟨z, hz, rfl⟩
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, P1, P2, R,
        Finset.mem_filter, Finset.mem_erase, Finset.mem_image, Prod.mk.injEq] at hp1 hz
      rcases hp1 with ((⟨rfl, _⟩ | ⟨_, hij'⟩) | ⟨_, _, ⟨hjj, _⟩⟩) | ⟨w, _, rfl, _⟩ <;> simp_all
    have hd4 : _root_.Disjoint ({(i, j), (j, i)} ∪ P1 ∪ P2 ∪ P3) P4 := by
      rw [Finset.disjoint_left]; intro p hp1 hp2
      rcases Finset.mem_image.mp hp2 with ⟨z, hz, rfl⟩
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, P1, P2, P3, R,
        Finset.mem_filter, Finset.mem_erase, Finset.mem_image, Prod.mk.injEq] at hp1 hz
      rcases hp1 with (((⟨hij', _⟩ | ⟨_, rfl⟩) | ⟨_, ⟨hjj, _⟩, _⟩) | ⟨w, _, rfl, _⟩) |
        ⟨w, _, _, rfl⟩ <;> simp_all
    have hd5 : _root_.Disjoint ({(i, j), (j, i)} ∪ P1 ∪ P2 ∪ P3 ∪ P4) P5 := by
      rw [Finset.disjoint_left]; intro p hp1 hp2
      rcases Finset.mem_image.mp hp2 with ⟨z, hz, rfl⟩
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, P1, P2, P3, P4, R,
        Finset.mem_filter, Finset.mem_erase, Finset.mem_image, Prod.mk.injEq] at hp1 hz
      rcases hp1 with ((((⟨_, hij'⟩ | ⟨rfl, _⟩) | ⟨_, _, ⟨hii, _⟩⟩) | ⟨w, _, _, rfl⟩) |
        ⟨w, _, rfl, _⟩) | ⟨w, _, rfl, _⟩ <;> simp_all
    rw [Finset.sum_union hd5, Finset.sum_union hd4, Finset.sum_union hd3, Finset.sum_union hd2,
      Finset.sum_union hd1, Finset.sum_pair (by simp [hij]),
      Finset.sum_congr rfl (fun p hp ↦ congrArg Nat.cast (hP1_const p hp)),
      Finset.sum_const, nsmul_eq_mul, Finset.sum_image (fun _ _ _ _ h ↦ (Prod.mk.inj h).2),
      Finset.sum_image (fun _ _ _ _ h ↦ (Prod.mk.inj h).1),
      Finset.sum_image (fun _ _ _ _ h ↦ (Prod.mk.inj h).2),
      Finset.sum_image (fun _ _ _ _ h ↦ (Prod.mk.inj h).1)]
    push_cast; ring
  have h1 : ((fiber (i, j)).card : ℤ) = ((ArithmeticFunction.sigma 0 k : ℤ) ^ 2 -
      (ArithmeticFunction.sigma 0 k : ℤ) + (ArithmeticFunction.sigma 1 k : ℤ)) *
      ((n - 2).factorial : ℤ) := card_pow_pair_eq_ijfixed_int hk hn hij
  have h2 : ((fiber (j, i)).card : ℤ) = (oddDivisorCount k : ℤ) * ((n - 2).factorial : ℤ) :=
    card_pow_pair_eq_ijexchange_int hk hn hij
  have h3 : (∑ z ∈ R, (fiber (i, z)).card : ℤ) = (n - 2 : ℤ) *
      (((ArithmeticFunction.sigma 0 k : ℤ) * n - (ArithmeticFunction.sigma 0 k : ℤ) ^ 2 -
        (ArithmeticFunction.sigma 1 k : ℤ)) * ((n - 3).factorial : ℤ)) := by
    have hterm : ∀ z ∈ R, ((fiber (i, z)).card : ℤ) =
        ((ArithmeticFunction.sigma 0 k : ℤ) * n - (ArithmeticFunction.sigma 0 k : ℤ) ^ 2 -
          (ArithmeticFunction.sigma 1 k : ℤ)) * ((n - 3).factorial : ℤ) := by
      intro z hz
      simp only [R, Finset.mem_erase] at hz
      exact card_pow_pair_eq_itoi_int hk hn hij hz.2.1.symm hz.1.symm
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, hR_card, nsmul_eq_mul]
    have : ((n - 2 : ℕ) : ℤ) = (n : ℤ) - 2 := by omega
    rw [this]
  have h4 : (∑ z ∈ R, (fiber (z, j)).card : ℤ) = (n - 2 : ℤ) *
      (((ArithmeticFunction.sigma 0 k : ℤ) * n - (ArithmeticFunction.sigma 0 k : ℤ) ^ 2 -
        (ArithmeticFunction.sigma 1 k : ℤ)) * ((n - 3).factorial : ℤ)) := by
    have hterm : ∀ z ∈ R, ((fiber (z, j)).card : ℤ) =
        ((ArithmeticFunction.sigma 0 k : ℤ) * n - (ArithmeticFunction.sigma 0 k : ℤ) ^ 2 -
          (ArithmeticFunction.sigma 1 k : ℤ)) * ((n - 3).factorial : ℤ) := by
      intro z hz
      simp only [R, Finset.mem_erase] at hz
      have hcomm : fiber (z, j) = Finset.univ.filter fun π : Perm (Fin n) ↦
          (π ^ k) j = j ∧ (π ^ k) i = z := by
        ext π; simp [fiber, and_comm]
      rw [hcomm]
      exact card_pow_pair_eq_itoi_int hk hn hij.symm hz.1.symm hz.2.1.symm
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, hR_card, nsmul_eq_mul]
    have : ((n - 2 : ℕ) : ℤ) = (n : ℤ) - 2 := by omega
    rw [this]
  have h5 : (∑ z ∈ R, (fiber (j, z)).card : ℤ) = (n - 2 : ℤ) *
      (((n : ℤ) - (ArithmeticFunction.sigma 0 k : ℤ) - (oddDivisorCount k : ℤ)) *
        ((n - 3).factorial : ℤ)) := by
    have hterm : ∀ z ∈ R, ((fiber (j, z)).card : ℤ) =
        ((n : ℤ) - (ArithmeticFunction.sigma 0 k : ℤ) - (oddDivisorCount k : ℤ)) *
          ((n - 3).factorial : ℤ) := by
      intro z hz
      simp only [R, Finset.mem_erase] at hz
      exact card_pow_pair_eq_itoj_int hk hn hij hz.2.1.symm hz.1.symm
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, hR_card, nsmul_eq_mul]
    have : ((n - 2 : ℕ) : ℤ) = (n : ℤ) - 2 := by omega
    rw [this]
  have h6 : (∑ z ∈ R, (fiber (z, i)).card : ℤ) = (n - 2 : ℤ) *
      (((n : ℤ) - (ArithmeticFunction.sigma 0 k : ℤ) - (oddDivisorCount k : ℤ)) *
        ((n - 3).factorial : ℤ)) := by
    have hterm : ∀ z ∈ R, ((fiber (z, i)).card : ℤ) =
        ((n : ℤ) - (ArithmeticFunction.sigma 0 k : ℤ) - (oddDivisorCount k : ℤ)) *
          ((n - 3).factorial : ℤ) := by
      intro z hz
      simp only [R, Finset.mem_erase] at hz
      have hcomm : fiber (z, i) = Finset.univ.filter fun π : Perm (Fin n) ↦
          (π ^ k) j = i ∧ (π ^ k) i = z := by
        ext π; simp [fiber, and_comm]
      rw [hcomm]
      exact card_pow_pair_eq_itoj_int hk hn hij.symm hz.1.symm hz.2.1.symm
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, hR_card, nsmul_eq_mul]
    have : ((n - 2 : ℕ) : ℤ) = (n : ℤ) - 2 := by omega
    rw [this]
  have hfac2 :
      ((n - 2).factorial : ℤ) = ((n : ℤ) - 2) * (((n : ℤ) - 3) * ((n - 4).factorial : ℤ)) := by
    have h1 : (n - 2).factorial = (n - 2) * (n - 3).factorial := by
      rw [show n - 2 = (n - 3) + 1 by omega, Nat.factorial_succ]
    have h2 : (n - 3).factorial = (n - 3) * (n - 4).factorial := by
      rw [show n - 3 = (n - 4) + 1 by omega, Nat.factorial_succ]
    rw [h1, h2]; push_cast
    have : ((n - 2 : ℕ) : ℤ) = (n : ℤ) - 2 := by omega
    have : ((n - 3 : ℕ) : ℤ) = (n : ℤ) - 3 := by omega
    rw [‹((n - 2 : ℕ) : ℤ) = (n : ℤ) - 2›, ‹((n - 3 : ℕ) : ℤ) = (n : ℤ) - 3›]
  have hfac3 : ((n - 3).factorial : ℤ) = ((n : ℤ) - 3) * ((n - 4).factorial : ℤ) := by
    have h2 : (n - 3).factorial = (n - 3) * (n - 4).factorial := by
      rw [show n - 3 = (n - 4) + 1 by omega, Nat.factorial_succ]
    rw [h2]; push_cast
    have : ((n - 3 : ℕ) : ℤ) = (n : ℤ) - 3 := by omega
    rw [this]
  have hfac0 : ((n.factorial : ℕ) : ℤ) =
      (n : ℤ) * ((n : ℤ) - 1) * ((n : ℤ) - 2) * ((n : ℤ) - 3) * ((n - 4).factorial : ℤ) := by
    have ha : n.factorial = n * (n - 1).factorial := by
      nth_rw 1 [show n = (n - 1) + 1 by omega]
      rw [Nat.factorial_succ, show n - 1 + 1 = n by omega]
    have hb : (n - 1).factorial = (n - 1) * (n - 2).factorial := by
      rw [show n - 1 = (n - 2) + 1 by omega, Nat.factorial_succ]
    rw [ha, hb]; push_cast
    have : ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 := by omega
    rw [this, hfac2]; ring
  have hall_card : ((Finset.univ : Finset (Perm (Fin n))).card : ℤ) = (n.factorial : ℤ) := by
    simp [Fintype.card_perm, Fintype.card_fin]
  have hall_int : (n.factorial : ℤ) = ∑ p ∈ offDiag, ((fiber p).card : ℤ) := by
    rw [← hall_card, ← Nat.cast_sum, hpart_all]
  rw [hall_int, hsum_off, Nat.cast_sum, Nat.cast_sum, Nat.cast_sum, Nat.cast_sum,
    h1, h2, h3, h4, h5, h6, hP1_card] at hfac0
  have hP1_cast : (((n - 2) * (n - 3) : ℕ) : ℤ) = ((n : ℤ) - 2) * ((n : ℤ) - 3) := by
    push_cast
    have : ((n - 2 : ℕ) : ℤ) = (n : ℤ) - 2 := by omega
    have : ((n - 3 : ℕ) : ℤ) = (n : ℤ) - 3 := by omega
    rw [‹((n - 2 : ℕ) : ℤ) = (n : ℤ) - 2›, ‹((n - 3 : ℕ) : ℤ) = (n : ℤ) - 3›]
  rw [hP1_cast, hfac2, hfac3] at hfac0
  have hlin : ((n : ℤ) - 2) * ((n : ℤ) - 3) * ((fiber (x, y)).card : ℤ) =
      (n : ℤ) * ((n : ℤ) - 1) * ((n : ℤ) - 2) * ((n : ℤ) - 3) * ((n - 4).factorial : ℤ) -
        (((ArithmeticFunction.sigma 0 k : ℤ) ^ 2 - (ArithmeticFunction.sigma 0 k : ℤ) +
            (ArithmeticFunction.sigma 1 k : ℤ)) *
          (((n : ℤ) - 2) * (((n : ℤ) - 3) * ((n - 4).factorial : ℤ))) +
        (oddDivisorCount k : ℤ) * (((n : ℤ) - 2) * (((n : ℤ) - 3) * ((n - 4).factorial : ℤ))) +
        ((n : ℤ) - 2) *
          (((ArithmeticFunction.sigma 0 k : ℤ) * n - (ArithmeticFunction.sigma 0 k : ℤ) ^ 2 -
            (ArithmeticFunction.sigma 1 k : ℤ)) * (((n : ℤ) - 3) * ((n - 4).factorial : ℤ))) +
        ((n : ℤ) - 2) *
          (((ArithmeticFunction.sigma 0 k : ℤ) * n - (ArithmeticFunction.sigma 0 k : ℤ) ^ 2 -
            (ArithmeticFunction.sigma 1 k : ℤ)) * (((n : ℤ) - 3) * ((n - 4).factorial : ℤ))) +
        ((n : ℤ) - 2) *
          (((n : ℤ) - (ArithmeticFunction.sigma 0 k : ℤ) - (oddDivisorCount k : ℤ)) *
            (((n : ℤ) - 3) * ((n - 4).factorial : ℤ))) +
        ((n : ℤ) - 2) *
          (((n : ℤ) - (ArithmeticFunction.sigma 0 k : ℤ) - (oddDivisorCount k : ℤ)) *
            (((n : ℤ) - 3) * ((n - 4).factorial : ℤ)))) := by
    linarith
  have h_eq : ((n : ℤ) - 2) * ((n : ℤ) - 3) * ((fiber (x, y)).card : ℤ) =
      ((n : ℤ) - 2) * ((n : ℤ) - 3) *
        (((n : ℤ) ^ 2 - (2 * (ArithmeticFunction.sigma 0 k : ℤ) + 3) * n +
          (ArithmeticFunction.sigma 0 k : ℤ) ^ 2 + 3 * (ArithmeticFunction.sigma 0 k : ℤ) +
          (oddDivisorCount k : ℤ) + (ArithmeticFunction.sigma 1 k : ℤ)) *
          ((n - 4).factorial : ℤ)) := by
    rw [hlin]; ring
  have hne : ((n : ℤ) - 2) * ((n : ℤ) - 3) ≠ 0 := by
    apply mul_ne_zero <;> omega
  exact mul_left_cancel₀ hne h_eq

/-- **Stronger bound remark (lines 286--287)**: For `2 ≤ k`, `k + largestProperDivisor k ≤ n`,
and `i ≠ j`, the difference between the counts of `π : Perm (Fin n)` fixing `(i, j)` under `π^k`
and exchanging `(i, j)` under `π^k` equals
$(\tau(k)^2 - \tau(k) - \tau_{\mathrm{o}}(k) + \sigma(k)) (n - 2)!$. -/
theorem card_pow_pair_ijfixed_sub_ijexchange_of_le_add_largestProperDivisor {n k : ℕ}
    (hk : 2 ≤ k) (hn : k + largestProperDivisor k ≤ n) {i j : Fin n} (hij : i ≠ j) :
    ((Finset.univ.filter fun π : Perm (Fin n) ↦ (π ^ k) i = i ∧ (π ^ k) j = j).card : ℤ) -
      ((Finset.univ.filter fun π : Perm (Fin n) ↦ (π ^ k) i = j ∧ (π ^ k) j = i).card : ℤ) =
      ((ArithmeticFunction.sigma 0 k : ℤ) ^ 2 - (ArithmeticFunction.sigma 0 k : ℤ) -
        (oddDivisorCount k : ℤ) + (ArithmeticFunction.sigma 1 k : ℤ)) *
        ((n - 2).factorial : ℤ) := by
  have hk0 : k ≠ 0 := by omega
  let S_fix := Finset.univ.filter fun π : Perm (Fin n) ↦ (π ^ k) i = i ∧ (π ^ k) j = j
  let S_exc := Finset.univ.filter fun π : Perm (Fin n) ↦ (π ^ k) i = j ∧ (π ^ k) j = i
  let S_diff := S_fix.filter fun π ↦ ¬ π.SameCycle i j
  let S_same := S_fix.filter fun π ↦ π.SameCycle i j
  have hpart : S_fix.card = S_diff.card + S_same.card := by
    rw [← Finset.card_filter_add_card_filter_not
      (fun π : Perm (Fin n) ↦ ¬ π.SameCycle i j)]
    congr 2; ext π; simp [S_same]
  have hsame : S_same.card = ∑ d ∈ k.divisors, (d - 1) * (n - 2).factorial := by
    let idx := k.divisors.biUnion fun d ↦ (Finset.Ico 1 d).image fun t ↦ (d, t)
    have hidx_card : idx.card = ∑ d ∈ k.divisors, (d - 1) := by
      rw [Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun d _ ↦ ?_
        rw [Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).2), Nat.card_Ico]
      · intro d₁ _ d₂ _ hne
        simp only [Function.onFun, Finset.disjoint_left]; intro p hp₁ hp₂
        rcases Finset.mem_image.mp hp₁ with ⟨_, _, rfl⟩
        rcases Finset.mem_image.mp hp₂ with ⟨_, _, h2⟩
        exact hne (Prod.mk.inj h2).1.symm
    have hbij : S_same.card = idx.card * (n - 2).factorial := by
      have hunion : idx.biUnion (fun p : ℕ × ℕ ↦
          Finset.univ.filter fun π : Perm (Fin n) ↦
            minimalPeriod π i = p.1 ∧ (π ^ p.2) i = j) = S_same := by
        ext π
        simp only [Finset.mem_biUnion, idx, Finset.mem_image, Finset.mem_Ico, Finset.mem_filter,
          Finset.mem_univ, true_and, S_same, S_fix]
        constructor
        · rintro ⟨⟨d, t⟩, ⟨d', hd', t', _, hdt⟩, hper, hpow_t⟩
          rcases Prod.mk.inj hdt with ⟨rfl, rfl⟩
          have hd_dvd : d' ∣ k := Nat.dvd_of_mem_divisors hd'
          have hki : (π ^ k) i = i := by
            change IsPeriodicPt π k i
            rw [isPeriodicPt_iff_minimalPeriod_dvd, hper]; exact hd_dvd
          have hkj : (π ^ k) j = j := by
            rw [← hpow_t, ← Perm.mul_apply, ← pow_add, Nat.add_comm, pow_add, Perm.mul_apply, hki]
          exact ⟨⟨hki, hkj⟩, ⟨(t' : ℤ), by simp [hpow_t]⟩⟩
        · rintro ⟨⟨hki, _⟩, hsc⟩
          have hd_dvd : minimalPeriod π i ∣ k := (isPeriodicPt_iff_minimalPeriod_dvd).mp hki
          rcases hsc.exists_nat_pow_eq with ⟨m, hm⟩
          have hp : IsPeriodicPt π (minimalPeriod π i) i := isPeriodicPt_minimalPeriod π i
          have hmod : (π ^ (m % minimalPeriod π i)) i = j := by
            have h := hp.iterate_mod_apply m; rw [← coe_pow, ← coe_pow] at h; exact h.trans hm
          have hmod_pos : 1 ≤ m % minimalPeriod π i :=
            Nat.pos_of_ne_zero fun h0 ↦ hij (by rw [← hmod, h0, pow_zero, Perm.one_apply])
          refine ⟨(minimalPeriod π i, m % minimalPeriod π i),
            ⟨minimalPeriod π i, Nat.mem_divisors.mpr ⟨hd_dvd, hk0⟩, m % minimalPeriod π i,
              ⟨hmod_pos, Nat.mod_lt m (minimalPeriod_pos_of_mem_periodicPts
                (π.injective.mem_periodicPts i))⟩, rfl⟩, rfl, hmod⟩
      rw [← hunion, Finset.card_biUnion]
      swap
      · intro p₁ _ p₂ _ hne
        simp only [Function.onFun, Finset.disjoint_left]; intro π h1 h2
        rw [Finset.mem_filter] at h1 h2
        have hper_eq : p₁.1 = p₂.1 := h1.2.1.symm.trans h2.2.1
        apply hne; ext
        · exact hper_eq
        · have hinj : Set.InjOn (fun m ↦ (π ^ m) i) (Finset.range p₁.1) := by
            intro a ha b hb hab
            dsimp only at hab
            rw [Finset.coe_range, Set.mem_Iio] at ha hb; rw [← h1.2.1] at ha hb
            rw [coe_pow, coe_pow] at hab
            exact (iterate_eq_iterate_iff_of_lt_minimalPeriod ha hb).mp hab
          rcases Finset.mem_biUnion.mp ‹p₁ ∈ idx› with ⟨d₁, _, hp₁⟩
          rcases Finset.mem_image.mp hp₁ with ⟨t₁, ht₁, rfl⟩
          rcases Finset.mem_biUnion.mp ‹p₂ ∈ idx› with ⟨d₂, _, hp₂⟩
          rcases Finset.mem_image.mp hp₂ with ⟨t₂, ht₂, rfl⟩
          rw [Finset.mem_Ico] at ht₁ ht₂; dsimp at hper_eq
          exact hinj (Finset.mem_coe.mpr (Finset.mem_range.mpr ht₁.2))
            (Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega))) (h1.2.2.trans h2.2.2.symm)
      rw [← smul_eq_mul, ← Finset.sum_const]
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      rcases Finset.mem_biUnion.mp hp with ⟨d, hd, hp'⟩
      rcases Finset.mem_image.mp hp' with ⟨t, ht, rfl⟩
      rw [Finset.mem_Ico] at ht
      have hdk : d ≤ k := Nat.divisor_le hd
      exact card_perm_minimalPeriod_and_pow_eq hij ht.1 ht.2 (by omega)
    rw [hbij, hidx_card, Finset.sum_mul]
  let idx_diff := (k.divisors ×ˢ k.divisors).erase (k, k)
  have hdiff_split : S_diff.card = idx_diff.card * (n - 2).factorial +
      (Finset.univ.filter fun π : Perm (Fin n) ↦
        ¬ π.SameCycle i j ∧ minimalPeriod π i = k ∧ minimalPeriod π j = k).card := by
    have hunion : (k.divisors ×ˢ k.divisors).biUnion (fun p : ℕ × ℕ ↦
        Finset.univ.filter fun π : Perm (Fin n) ↦
          ¬ π.SameCycle i j ∧ minimalPeriod π i = p.1 ∧ minimalPeriod π j = p.2) = S_diff := by
      ext π
      simp only [Finset.mem_biUnion, Finset.mem_product, Finset.mem_filter,
        Finset.mem_univ, true_and, S_diff, S_fix]
      constructor
      · rintro ⟨⟨d₁, d₂⟩, ⟨hd₁, hd₂⟩, hnsc, hp1, hp2⟩
        dsimp only at hd₁ hd₂ hp1 hp2
        have hki : (π ^ k) i = i := by
          change IsPeriodicPt π k i
          rw [isPeriodicPt_iff_minimalPeriod_dvd, hp1]; exact Nat.dvd_of_mem_divisors hd₁
        have hkj : (π ^ k) j = j := by
          change IsPeriodicPt π k j
          rw [isPeriodicPt_iff_minimalPeriod_dvd, hp2]; exact Nat.dvd_of_mem_divisors hd₂
        exact ⟨⟨hki, hkj⟩, hnsc⟩
      · rintro ⟨⟨hki, hkj⟩, hnsc⟩
        exact ⟨(minimalPeriod π i, minimalPeriod π j),
          ⟨Nat.mem_divisors.mpr ⟨(isPeriodicPt_iff_minimalPeriod_dvd).mp hki, hk0⟩,
            Nat.mem_divisors.mpr ⟨(isPeriodicPt_iff_minimalPeriod_dvd).mp hkj, hk0⟩⟩,
          hnsc, rfl, rfl⟩
    rw [← hunion, Finset.card_biUnion]
    swap
    · intro p₁ _ p₂ _ hne
      simp only [Function.onFun, Finset.disjoint_left]; intro π h1 h2
      rw [Finset.mem_filter] at h1 h2
      exact hne (Prod.ext (h1.2.2.1.symm.trans h2.2.2.1) (h1.2.2.2.symm.trans h2.2.2.2))
    have hkk_mem : (k, k) ∈ k.divisors ×ˢ k.divisors :=
      Finset.mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨dvd_rfl, hk0⟩,
        Nat.mem_divisors.mpr ⟨dvd_rfl, hk0⟩⟩
    rw [← Finset.add_sum_erase _ _ hkk_mem, add_comm]
    congr 1
    rw [← smul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    rw [Finset.mem_erase, Finset.mem_product] at hp
    have hsum_le : p.1 + p.2 ≤ n := by
      by_cases hp1 : p.1 = k
      · have hp2 : p.2 ≠ k := fun h ↦ hp.1 (Prod.ext hp1 h)
        have hp2_mem : p.2 ∈ k.properDivisors :=
          Nat.mem_properDivisors.mpr ⟨Nat.dvd_of_mem_divisors hp.2.2,
            lt_of_le_of_ne (Nat.divisor_le hp.2.2) hp2⟩
        have hpl := le_largestProperDivisor_of_mem_properDivisors hk hp2_mem; omega
      · have hp1_mem : p.1 ∈ k.properDivisors :=
          Nat.mem_properDivisors.mpr ⟨Nat.dvd_of_mem_divisors hp.2.1,
            lt_of_le_of_ne (Nat.divisor_le hp.2.1) hp1⟩
        have hpl := le_largestProperDivisor_of_mem_properDivisors hk hp1_mem
        have hp2_le := Nat.divisor_le hp.2.2; omega
    exact card_perm_not_sameCycle_minimalPeriod hij (Nat.pos_of_mem_divisors hp.2.1)
      (Nat.pos_of_mem_divisors hp.2.2) hsum_le
  let t_set := (k.divisors.filter fun t ↦ ¬ 2 * t ∣ k).erase k
  have hexc_split : S_exc.card = t_set.card * (n - 2).factorial +
      (Finset.univ.filter fun π : Perm (Fin n) ↦
        minimalPeriod π i = 2 * k ∧ (π ^ k) i = j).card := by
    have hunion : (k.divisors.filter fun t ↦ ¬ 2 * t ∣ k).biUnion (fun t ↦
        Finset.univ.filter fun π : Perm (Fin n) ↦ minimalPeriod π i = 2 * t ∧ (π ^ t) i = j) =
        S_exc := by
      ext π
      simp only [Finset.mem_biUnion, Finset.mem_filter, Nat.mem_divisors,
        Finset.mem_univ, true_and, S_exc]
      constructor
      · rintro ⟨t, ⟨⟨ht_dvd, _⟩, h2t_ndvd⟩, hper, hpow_t⟩
        rcases ht_dvd with ⟨m, hm⟩
        have hm_odd : Odd m := by
          rw [Nat.odd_iff]; by_contra hm_even; apply h2t_ndvd; refine ⟨m / 2, ?_⟩
          have hm2 : m = 2 * (m / 2) := by omega
          calc
            k = t * m := hm
            _ = t * (2 * (m / 2)) := by conv_lhs => rw [hm2]
            _ = 2 * t * (m / 2) := by ring
        rcases hm_odd with ⟨r, rfl⟩
        have hfix : (π ^ (2 * t)) i = i := by rw [← hper, coe_pow]; exact iterate_minimalPeriod
        have hpow_fix : ∀ s : ℕ, (π ^ (2 * t * s)) i = i := fun s ↦ by
          induction s with
          | zero => simp
          | succ s ih => rw [Nat.mul_succ, pow_add, Perm.mul_apply, hfix, ih]
        refine ⟨?_, ?_⟩
        · rw [hm, show t * (2 * r + 1) = t + 2 * t * r by ring, pow_add, Perm.mul_apply,
            hpow_fix r, hpow_t]
        · rw [← hpow_t, ← Perm.mul_apply, ← pow_add, hm,
            show t * (2 * r + 1) + t = 2 * t * (r + 1) by ring, hpow_fix (r + 1)]
      · rintro ⟨hki, hkj⟩
        set l := minimalPeriod π i
        have hl_pos : 1 ≤ l := minimalPeriod_pos_of_mem_periodicPts (π.injective.mem_periodicPts i)
        have h2k_fix : (π ^ (2 * k)) i = i := by
          rw [show 2 * k = k + k by ring, pow_add, Perm.mul_apply, hki, hkj]
        have hl_dvd_2k : l ∣ 2 * k := (isPeriodicPt_iff_minimalPeriod_dvd).mp h2k_fix
        have hl_ndvd_k : ¬ l ∣ k := fun hdvd ↦
          hij ((hki.symm.trans ((isPeriodicPt_iff_minimalPeriod_dvd).mpr hdvd)).symm)
        have hl_even : 2 ∣ l := by
          have hcop : ¬ Nat.Coprime l 2 := fun hc ↦ hl_ndvd_k (hc.dvd_of_dvd_mul_left hl_dvd_2k)
          rwa [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd Nat.prime_two, not_not] at hcop
        rcases hl_even with ⟨t, hlt⟩
        have ht_dvd_k : t ∣ k := by
          rcases hl_dvd_2k with ⟨q, hq⟩; rw [hlt] at hq; refine ⟨q, ?_⟩; linarith
        have h2t_ndvd : ¬ 2 * t ∣ k := by rwa [← hlt]
        have ht_pos : 1 ≤ t := by omega
        have hp : IsPeriodicPt π (2 * t) i := by rw [isPeriodicPt_iff_minimalPeriod_dvd, ← hlt]
        have hmod_eq : (π ^ (k % (2 * t))) i = j := by
          have h := hp.iterate_mod_apply k; rw [← coe_pow, ← coe_pow] at h; exact h.trans hki
        have hk_mod_2t : k % (2 * t) = t := by
          rcases ht_dvd_k with ⟨m, hm⟩
          have hm_odd : Odd m := by
            rw [Nat.odd_iff]; by_contra hm_even; apply h2t_ndvd; refine ⟨m / 2, ?_⟩
            have hm2 : m = 2 * (m / 2) := by omega
            calc
              k = t * m := hm
              _ = t * (2 * (m / 2)) := by conv_lhs => rw [hm2]
              _ = 2 * t * (m / 2) := by ring
          rcases hm_odd with ⟨r, rfl⟩
          rw [hm, show t * (2 * r + 1) = t + 2 * t * r by ring, Nat.add_mul_mod_self_left,
            Nat.mod_eq_of_lt (by omega)]
        rw [hk_mod_2t] at hmod_eq
        exact ⟨t, ⟨⟨ht_dvd_k, by omega⟩, h2t_ndvd⟩, hlt, hmod_eq⟩
    rw [← hunion, Finset.card_biUnion]
    swap
    · intro t₁ _ t₂ _ hne
      simp only [Function.onFun, Finset.disjoint_left]; intro π h1 h2
      rw [Finset.mem_filter] at h1 h2
      have h2t : 2 * t₁ = 2 * t₂ := h1.2.1.symm.trans h2.2.1; omega
    have hk_mem : k ∈ k.divisors.filter fun t ↦ ¬ 2 * t ∣ k :=
      Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨dvd_rfl, hk0⟩, fun ⟨q, hq⟩ ↦ by
        have hq1 : 1 ≤ q := Nat.pos_of_ne_zero fun hq0 ↦ by simp [hq0] at hq; omega
        nlinarith⟩
    rw [← Finset.add_sum_erase _ _ hk_mem, add_comm]
    congr 1
    rw [← smul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_congr rfl fun t ht ↦ ?_
    rw [Finset.mem_erase, Finset.mem_filter] at ht
    have ht_mem : t ∈ k.properDivisors :=
      Nat.mem_properDivisors.mpr ⟨Nat.dvd_of_mem_divisors ht.2.1,
        lt_of_le_of_ne (Nat.divisor_le ht.2.1) ht.1⟩
    have htk : t ≤ k := Nat.divisor_le ht.2.1
    have htl := le_largestProperDivisor_of_mem_properDivisors hk ht_mem
    have h2t_le : 2 * t ≤ n := by linarith
    have ht_pos : 1 ≤ t := Nat.pos_of_mem_divisors ht.2.1
    exact card_perm_minimalPeriod_and_pow_eq hij ht_pos (by omega) h2t_le
  have hcancel : (Finset.univ.filter fun π : Perm (Fin n) ↦
      ¬ π.SameCycle i j ∧ minimalPeriod π i = k ∧ minimalPeriod π j = k).card =
      (Finset.univ.filter fun π : Perm (Fin n) ↦
        minimalPeriod π i = 2 * k ∧ (π ^ k) i = j).card := by
    by_cases h2kn : 2 * k ≤ n
    · rw [card_perm_not_sameCycle_minimalPeriod hij (by omega) (by omega) (by omega),
        card_perm_minimalPeriod_and_pow_eq hij (by omega) (by omega) h2kn]
    · have h0₁ : (Finset.univ.filter fun π : Perm (Fin n) ↦
          ¬ π.SameCycle i j ∧ minimalPeriod π i = k ∧ minimalPeriod π j = k).card = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        rintro π _ ⟨hnsc, hp1, hp2⟩
        let A := (Finset.range k).image fun m ↦ (π ^ m) i
        let B := (Finset.range k).image fun m ↦ (π ^ m) j
        have hA_inj : Set.InjOn (fun m ↦ (π ^ m) i) (Finset.range k) := by
          intro a ha b hb hab
          dsimp only at hab
          rw [Finset.coe_range, Set.mem_Iio] at ha hb; rw [← hp1] at ha hb
          exact (iterate_eq_iterate_iff_of_lt_minimalPeriod ha hb).mp hab
        have hB_inj : Set.InjOn (fun m ↦ (π ^ m) j) (Finset.range k) := by
          intro a ha b hb hab
          dsimp only at hab
          rw [Finset.coe_range, Set.mem_Iio] at ha hb; rw [← hp2] at ha hb
          exact (iterate_eq_iterate_iff_of_lt_minimalPeriod ha hb).mp hab
        have hdisj : _root_.Disjoint A B := by
          rw [Finset.disjoint_left]; intro x hxA hxB
          rcases Finset.mem_image.mp hxA with ⟨a, _, rfl⟩
          rcases Finset.mem_image.mp hxB with ⟨b, _, hab⟩
          have h1 : π.SameCycle i ((π ^ a) i) := ⟨(a : ℤ), by simp⟩
          have h2 : π.SameCycle ((π ^ a) i) j :=
            ⟨-(b : ℤ), by
              rw [zpow_neg, zpow_natCast, ← hab, ← Perm.mul_apply, inv_mul_cancel,
                Perm.one_apply]⟩
          exact hnsc (h1.trans h2)
        have hle := Finset.card_le_univ (A ∪ B)
        rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injOn hA_inj,
          Finset.card_image_of_injOn hB_inj, Finset.card_range, Fintype.card_fin] at hle
        omega
      have h0₂ : (Finset.univ.filter fun π : Perm (Fin n) ↦
          minimalPeriod π i = 2 * k ∧ (π ^ k) i = j).card = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        rintro π _ ⟨hp, _⟩
        have hle := minimalPeriod_le_card (f := π) (x := i)
        rw [hp, Fintype.card_fin] at hle; omega
      rw [h0₁, h0₂]
  have hkk_mem : (k, k) ∈ k.divisors ×ˢ k.divisors :=
    Finset.mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨dvd_rfl, hk0⟩,
      Nat.mem_divisors.mpr ⟨dvd_rfl, hk0⟩⟩
  have hk_mem : k ∈ k.divisors.filter fun t ↦ ¬ 2 * t ∣ k :=
    Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨dvd_rfl, hk0⟩, fun ⟨q, hq⟩ ↦ by
      have hq1 : 1 ≤ q := Nat.pos_of_ne_zero fun hq0 ↦ by simp [hq0] at hq; omega
      nlinarith⟩
  have hidx_diff_card : idx_diff.card = ArithmeticFunction.sigma 0 k ^ 2 - 1 := by
    rw [Finset.card_erase_of_mem hkk_mem, Finset.card_product,
      ArithmeticFunction.sigma_zero_apply, sq]
  have ht_set_card : t_set.card = oddDivisorCount k - 1 := by
    rw [Finset.card_erase_of_mem hk_mem, ← oddDivisorCount_eq_card_filter_not_dvd (by omega)]
  have htau_pos : 1 ≤ ArithmeticFunction.sigma 0 k := ArithmeticFunction.sigma_pos 0 k hk0
  have hodd_pos : 1 ≤ oddDivisorCount k := by
    rw [oddDivisorCount_def]
    exact ArithmeticFunction.sigma_pos 0 _ (by
      have := odd_div_pow_padicValNat (by omega : 1 ≤ k); rcases this with ⟨r, hr⟩; omega)
  have hsum_d : ∑ d ∈ k.divisors, (d : ℤ) = (ArithmeticFunction.sigma 1 k : ℤ) := by
    rw [ArithmeticFunction.sigma_one_apply]; push_cast; rfl
  have hsum_1 : ∑ _d ∈ k.divisors, (1 : ℤ) = (ArithmeticFunction.sigma 0 k : ℤ) := by
    rw [ArithmeticFunction.sigma_zero_apply]; simp
  have hsum_sub : (∑ d ∈ k.divisors, ((d - 1 : ℕ) : ℤ)) =
      (ArithmeticFunction.sigma 1 k : ℤ) - (ArithmeticFunction.sigma 0 k : ℤ) := by
    have : (∑ d ∈ k.divisors, ((d - 1 : ℕ) : ℤ)) = ∑ d ∈ k.divisors, ((d : ℤ) - 1) := by
      refine Finset.sum_congr rfl fun d hd ↦ ?_
      have := Nat.pos_of_mem_divisors hd; omega
    rw [this, Finset.sum_sub_distrib, hsum_d, hsum_1]
  rw [hpart, hdiff_split, hsame, hexc_split, hcancel, hidx_diff_card, ht_set_card]
  push_cast
  have h1 : ((ArithmeticFunction.sigma 0 k ^ 2 - 1 : ℕ) : ℤ) =
      (ArithmeticFunction.sigma 0 k : ℤ) ^ 2 - 1 := by
    rw [Nat.cast_sub (Nat.one_le_pow 2 _ htau_pos)]; push_cast; ring
  have h2 : ((oddDivisorCount k - 1 : ℕ) : ℤ) = (oddDivisorCount k : ℤ) - 1 := by omega
  rw [h1, h2, ← Finset.sum_mul, hsum_sub]
  ring

end Papers.arxiv_2408_01211
