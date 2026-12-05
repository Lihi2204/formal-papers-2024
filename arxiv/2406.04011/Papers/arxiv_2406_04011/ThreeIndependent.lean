module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bela Bajnok, "The spanning number and the
   independence number of a subset of an abelian group", arXiv:2406.04011 (v1),
   https://arxiv.org/abs/2406.04011. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_04011.Independence
public import PaperLib.Combinatorics.Additive.SumsetSpan

import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# `3`-Independent Subsets of Finite Abelian Groups

Formalization of the `t = 3` results of Section 3 (`\label{3bounds}`, `\label{5mod6}`,
`\label{3free}`) of Béla Bajnok, *"The spanning number and the independence number of a subset of
an abelian group"* (`arXiv:2406.04011v1`):

1. **Homomorphism pullback**: `IsIndependent.filter_addMonoidHom`,
   `card_filter_addMonoidHom_of_surjective`.
2. **`(2, 1)`-sum-free bridge**: `isKLFree_two_one_union_neg_of_isIndependent`.
3. **Cyclic constructions**: `oddLtThirdSet`, `oddLtHalfSet`, `fiveModSixSet`.
4. **Exact value of `q(ZMod n, 3)`**: `maxIndependentSize_zmod_three`.
5. **Elementary abelian `p`-group equivalence and general bounds**:
   `forall_nsmul_eq_zero_iff_exists_addEquiv`, `maxIndependentSize_three_bounds`, and sharpness at
   `ZMod 9` and `ZMod 4`.

## Main declarations

* `Papers.«arxiv-2406.04011».fiveModSixSet`,
  `Papers.«arxiv-2406.04011».isIndependent_fiveModSixSet`:
  explicit $3$-independent cyclic construction for divisors $p \equiv 5 \pmod 6$.
* `Papers.«arxiv-2406.04011».maxIndependentSize_zmod_three`: exact formula for $q(\mathbb{Z}_n, 3)$.
* `Papers.«arxiv-2406.04011».forall_nsmul_eq_zero_iff_exists_addEquiv`,
  `Papers.«arxiv-2406.04011».maxIndependentSize_three_bounds`: elementary abelian $p$-group
  characterization and bounds $|G| / 9 \le q(G, 3) \le |G| / 4$.

## Source correspondence

* Theorem 8 (`\label{3bounds}`) and `main.tex:301`: `forall_nsmul_eq_zero_iff_exists_addEquiv`,
  `maxIndependentSize_three_bounds`, `maxIndependentSize_zmod_four_three`,
  `maxIndependentSize_zmod_nine_three`.
* Equation (`\label{5mod6}`) and `main.tex:303–307`: `oddLtThirdSet`, `oddLtHalfSet`,
  `fiveModSixSet`, `card_fiveModSixSet`, `isIndependent_fiveModSixSet`.
* Theorem 9 (`\label{3free}`) and non-monotonicity: `maxIndependentSize_zmod_three`,
  `not_monotone_maxIndependentSize_zmod_three`.
-/

@[expose] public section

namespace Papers.arxiv_2406_04011

open Finset

section Helpers

private lemma pair_le_sum {α : Type*} (f : α → ℕ) (s : Finset α) {x y : α}
    (hx : x ∈ s) (hy : y ∈ s) (hxy : x ≠ y) : f x + f y ≤ ∑ i ∈ s, f i := by
  classical
  simpa [sum_pair hxy] using
    Finset.sum_le_sum_of_subset (insert_subset hx (singleton_subset_iff.mpr hy))

private lemma natAbs_sum_le {α : Type*} (s : Finset α) (f : α → ℤ) :
    (∑ x ∈ s, f x).natAbs ≤ ∑ x ∈ s, (f x).natAbs := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (Int.natAbs_add_le _ _).trans (Nat.add_le_add_left ih _)

private lemma even_sum_natAbs_of_sum_mul_odd {α : Type*} [Fintype α] (v : α → ℕ)
    (hv : ∀ a, v a % 2 = 1) (c : α → ℤ) (h2 : (2 : ℤ) ∣ ∑ a : α, c a * (v a : ℤ)) :
    Even (∑ a : α, (c a).natAbs) := by
  have hsub : (2 : ℤ) ∣ ((∑ a : α, ((c a).natAbs : ℤ)) - ∑ a : α, c a * (v a : ℤ)) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.dvd_sum fun a _ ↦ ?_
    have hm : (v a : ℤ) = 2 * ((v a / 2 : ℕ) : ℤ) + 1 := by have := hv a; omega
    have h1 : (2 : ℤ) ∣ (((c a).natAbs : ℤ) - c a) :=
      ⟨if 0 ≤ c a then 0 else -c a, by split_ifs <;> omega⟩
    rw [show ((c a).natAbs : ℤ) - c a * (v a : ℤ) =
      (((c a).natAbs : ℤ) - c a) - 2 * (c a * ((v a / 2 : ℕ) : ℤ)) by rw [hm]; ring]
    exact dvd_sub h1 (dvd_mul_right _ _)
  obtain ⟨k, hk⟩ := dvd_add hsub h2
  have hk_sum : ∑ a : α, ((c a).natAbs : ℤ) = 2 * k := by linarith
  have hnn : 0 ≤ k := by
    have : (0 : ℤ) ≤ ∑ a : α, ((c a).natAbs : ℤ) :=
      Finset.sum_nonneg fun _ _ ↦ Int.natCast_nonneg _
    omega
  refine even_iff_two_dvd.mpr ⟨k.toNat, Int.natCast_inj.mp ?_⟩
  rw [Nat.cast_mul, Nat.cast_ofNat, Int.toNat_of_nonneg hnn, ← hk_sum]; push_cast; rfl

private lemma eq_zero_or_pair_of_sum_mul_eq_zero {α : Type*} [Fintype α]
    (v : α → ℕ) (hv : ∀ a, 1 ≤ v a) (c : α → ℤ)
    (hsum : ∑ a : α, c a * (v a : ℤ) = 0) (heven : Even (∑ a : α, (c a).natAbs))
    (hle : ∑ a : α, (c a).natAbs ≤ 3) :
    (∀ a : α, c a = 0) ∨
      ∃ a₀ a₁ : α, a₀ ≠ a₁ ∧ v a₀ = v a₁ ∧ (c a₀).natAbs = 1 ∧ c a₁ = -c a₀ ∧
        ∀ a : α, a ≠ a₀ → a ≠ a₁ → c a = 0 := by
  classical
  by_cases hall : ∀ a : α, c a = 0
  · exact Or.inl hall
  · right
    push Not at hall
    obtain ⟨a₀, ha₀⟩ := hall
    obtain ⟨k, hk⟩ := even_iff_two_dvd.mp heven
    have h0_pos : 1 ≤ (c a₀).natAbs := Int.natAbs_pos.mpr ha₀
    have hsum_abs_eq2 : ∑ a : α, (c a).natAbs = 2 := by
      have := Finset.single_le_sum (fun (x : α) _ ↦ Nat.zero_le (c x).natAbs) (mem_univ a₀)
      omega
    by_cases hex2 : ∃ a₁ : α, a₁ ≠ a₀ ∧ c a₁ ≠ 0
    · obtain ⟨a₁, ha₁_ne, ha₁⟩ := hex2
      have h1_pos : 1 ≤ (c a₁).natAbs := Int.natAbs_pos.mpr ha₁
      have hpair := pair_le_sum (fun a : α ↦ (c a).natAbs) univ (mem_univ a₀) (mem_univ a₁)
        ha₁_ne.symm
      have h0_eq1 : (c a₀).natAbs = 1 := by omega
      have h1_eq1 : (c a₁).natAbs = 1 := by omega
      have hothers : ∀ a : α, a ≠ a₀ → a ≠ a₁ → c a = 0 := fun a h0 h1 ↦ by
        by_contra hne
        have hpos := Int.natAbs_pos.mpr hne
        have hle' := Finset.sum_le_sum_of_subset (subset_univ ({a₀, a₁, a} : Finset α))
          (f := fun x : α ↦ (c x).natAbs)
        rw [sum_insert (by simp [ha₁_ne.symm, h0.symm]), sum_insert (by simp [h1.symm]),
          sum_singleton] at hle'
        omega
      have hpair_sum : c a₀ * (v a₀ : ℤ) + c a₁ * (v a₁ : ℤ) = 0 := by
        have hsub : ∑ a ∈ ({a₀, a₁} : Finset α), c a * (v a : ℤ) = ∑ a : α, c a * (v a : ℤ) :=
          Finset.sum_subset (subset_univ _) fun a _ ha ↦ by
            simp only [mem_insert, mem_singleton, not_or] at ha; rw [hothers a ha.1 ha.2, zero_mul]
        rw [← hsub, sum_pair ha₁_ne.symm] at hsum; exact hsum
      have hv0 : 1 ≤ (v a₀ : ℤ) := Int.ofNat_le.mpr (hv a₀)
      have hv1 : 1 ≤ (v a₁ : ℤ) := Int.ofNat_le.mpr (hv a₁)
      rcases (show c a₀ = 1 ∨ c a₀ = -1 by omega) with h0p | h0n <;>
        rcases (show c a₁ = 1 ∨ c a₁ = -1 by omega) with h1p | h1n
      · rw [h0p, h1p, one_mul, one_mul] at hpair_sum; omega
      · rw [h0p, h1n] at hpair_sum
        exact ⟨a₀, a₁, ha₁_ne.symm, by omega, h0_eq1, by omega, hothers⟩
      · rw [h0n, h1p] at hpair_sum
        exact ⟨a₀, a₁, ha₁_ne.symm, by omega, h0_eq1, by omega, hothers⟩
      · rw [h0n, h1n] at hpair_sum; omega
    · push Not at hex2
      have hsum_single : c a₀ * (v a₀ : ℤ) = 0 := by
        rw [← hsum, Finset.sum_eq_single a₀ (fun a _ ha ↦ by simp [hex2 a ha])
          (fun hm ↦ False.elim (hm (mem_univ a₀)))]
      have habs2 : (c a₀).natAbs = 2 := by
        rw [← hsum_abs_eq2, Finset.sum_eq_single a₀ (fun a _ ha ↦ by simp [hex2 a ha])
          (fun hm ↦ False.elim (hm (mem_univ a₀)))]
      have hv0 : (v a₀ : ℤ) ≥ 1 := Int.ofNat_le.mpr (hv a₀)
      rcases (show c a₀ = 2 ∨ c a₀ = -2 by omega) with hp | hn <;>
        [rw [hp] at hsum_single; rw [hn] at hsum_single] <;> omega

private lemma eq_zero_of_dvd_of_mul_natAbs_lt (k : ℕ) {m : ℕ} {x : ℤ}
    (hdvd : (m : ℤ) ∣ x) (hlt : k * x.natAbs < k * m) : x = 0 := by
  have hx_lt : x.natAbs < m := Nat.lt_of_mul_lt_mul_left hlt
  obtain ⟨q, hq⟩ := hdvd
  rcases eq_or_ne q 0 with rfl | hq0
  · simpa using hq
  · have hge : m ≤ x.natAbs := calc
      m = m * 1 := (mul_one m).symm
      _ ≤ m * q.natAbs := Nat.mul_le_mul_left m (Int.natAbs_pos.mpr hq0)
      _ = ((m : ℤ) * q).natAbs := by rw [Int.natAbs_mul, Int.natAbs_natCast]
      _ = x.natAbs := by rw [← hq]
    omega

private lemma mul_natAbs_sum_lt {α : Type*} [Fintype α] {k m : ℕ} (hk : 0 < k) (hm : 0 < m)
    (v : α → ℕ) (hv : ∀ a, k * v a < m) (c : α → ℤ) (hc : ∑ a : α, (c a).natAbs ≤ k) :
    k * (∑ a : α, c a * (v a : ℤ)).natAbs < k * m := by
  have h1 : k * (∑ a : α, c a * (v a : ℤ)).natAbs ≤ ∑ a : α, (c a).natAbs * (k * v a) := calc
    k * (∑ a : α, c a * (v a : ℤ)).natAbs
        ≤ k * ∑ a : α, (c a * (v a : ℤ)).natAbs := Nat.mul_le_mul_left k (natAbs_sum_le _ _)
    _ = ∑ a : α, k * ((c a).natAbs * v a) := by
      rw [Finset.mul_sum]; exact sum_congr rfl fun a _ ↦ by rw [Int.natAbs_mul, Int.natAbs_natCast]
    _ = ∑ a : α, (c a).natAbs * (k * v a) := sum_congr rfl fun a _ ↦ by ring
  have h2 : ∑ a : α, (c a).natAbs * (k * v a) ≤ k * (m - 1) :=
    (sum_le_sum (f := fun a ↦ (c a).natAbs * (k * v a)) (g := fun a ↦ (c a).natAbs * (m - 1))
      fun a _ ↦ Nat.mul_le_mul_left _ (Nat.le_sub_one_of_lt (hv a))).trans
      (by rw [← Finset.sum_mul]; exact Nat.mul_le_mul_right _ hc)
  exact (h1.trans h2).trans_lt (Nat.mul_lt_mul_of_pos_left (Nat.sub_lt hm one_pos) hk)

private lemma dvd_sum_mul_val_of_sum_zsmul_eq_zero {n : ℕ} [NeZero n] {A : Finset (ZMod n)}
    (c : A → ℤ) (hsum : ∑ a : A, c a • (a : ZMod n) = 0) :
    (n : ℤ) ∣ ∑ a : A, c a * (a.1.val : ℤ) := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sum]
  calc
    ∑ a : A, ((c a * (a.1.val : ℤ) : ℤ) : ZMod n) = ∑ a : A, c a • (a : ZMod n) :=
      sum_congr rfl fun a _ ↦ by
        rw [Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val, zsmul_eq_mul]
    _ = 0 := hsum

private lemma isIndependent_of_odd_val_lt {n k : ℕ} [NeZero n] (hk : k = 3 ∨ (k = 2 ∧ Even n))
    {A : Finset (ZMod n)} (hmem : ∀ a ∈ A, a.val % 2 = 1 ∧ k * a.val < n) :
    IsIndependent (ZMod n) 3 A := by
  classical
  have hn_pos : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  intro c hsum hc
  let L : ℤ := ∑ a : A, c a * (a.1.val : ℤ)
  have hn_dvd : (n : ℤ) ∣ L := dvd_sum_mul_val_of_sum_zsmul_eq_zero c hsum
  have hL0 : L = 0 := by
    rcases hk with rfl | ⟨rfl, m, rfl⟩
    · exact eq_zero_of_dvd_of_mul_natAbs_lt 3 hn_dvd (mul_natAbs_sum_lt (by omega) hn_pos
        (fun a : A ↦ a.1.val) (fun a ↦ (hmem a.1 a.2).2) c hc)
    · have h2L : (2 : ℤ) ∣ L := dvd_trans ⟨(m : ℤ), by push_cast; ring⟩ hn_dvd
      obtain ⟨r, hr⟩ := even_iff_two_dvd.mp
        (even_sum_natAbs_of_sum_mul_odd (fun a : A ↦ a.1.val) (fun a ↦ (hmem a.1 a.2).1) c h2L)
      exact eq_zero_of_dvd_of_mul_natAbs_lt 2 hn_dvd (mul_natAbs_sum_lt (by omega) hn_pos
        (fun a : A ↦ a.1.val) (fun a ↦ (hmem a.1 a.2).2) c (by omega))
  have heven : Even (∑ a : A, (c a).natAbs) := even_sum_natAbs_of_sum_mul_odd
    (fun a ↦ a.1.val) (fun a ↦ (hmem a.1 a.2).1) c
    (by change (2 : ℤ) ∣ L; rw [hL0]; exact dvd_zero 2)
  have hv_pos : ∀ a : A, 1 ≤ a.1.val := fun a ↦ by have := (hmem a.1 a.2).1; omega
  rcases eq_zero_or_pair_of_sum_mul_eq_zero (fun a : A ↦ a.1.val) hv_pos c hL0 heven hc with
    hzero | ⟨a₀, a₁, ha_ne, hval_eq, -⟩
  · exact hzero
  · exact False.elim (ha_ne (Subtype.ext (ZMod.val_injective n hval_eq)))

private lemma card_image_zmod_range {n : ℕ} (S : Finset ℕ) (hS : ∀ k ∈ S, k < n) :
    #(S.image (Nat.cast : ℕ → ZMod n)) = #S :=
  Finset.card_image_of_injOn fun a ha b hb hab ↦ by
    have hval := congrArg ZMod.val hab
    rwa [ZMod.val_natCast_of_lt (hS a ha), ZMod.val_natCast_of_lt (hS b hb)] at hval

private lemma three_mul_one_add_sub_two_div_three_le {f : ℕ} (hf2 : 2 ≤ f)
    (hf13 : f % 6 = 1 ∨ f % 6 = 3) : 3 * (1 + (f - 2) / 3) ≤ f := by
  rcases hf13 with h1 | h3
  · have hsub : f - 2 = 3 * (2 * (f / 6) - 1) + 2 := by omega
    rw [hsub, Nat.mul_add_div (by omega : 0 < 3), show 2 / 3 = 0 by decide]; omega
  · have hsub : f - 2 = 3 * (2 * (f / 6)) + 1 := by omega
    rw [hsub, Nat.mul_add_div (by omega : 0 < 3), show 1 / 3 = 0 by decide]; omega

private lemma klFreeBound_two_one_le_half (n : ℕ) : Nat.klFreeBound n 2 1 ≤ n / 2 := by
  rw [Nat.klFreeBound_def]
  refine Finset.sup_le fun f hf ↦ ?_
  obtain ⟨hf_ne1, hf_div⟩ := mem_erase.mp hf
  obtain ⟨hf_dvd, -⟩ := Nat.mem_divisors.mp hf_div
  have hf_ge2 : 2 ≤ f := by have := Nat.pos_of_mem_divisors hf_div; omega
  rw [Nat.le_div_iff_mul_le (by omega : 0 < 2)]
  calc
    (n / f) * (1 + (f - 2) / 3) * 2 = (n / f) * ((1 + (f - 2) / 3) * 2) := by ring
    _ ≤ (n / f) * f := Nat.mul_le_mul_left _ (by omega)
    _ = n := Nat.div_mul_cancel hf_dvd

private lemma isIndependent_singleton_one_of_four_le {m : ℕ} (hm : 4 ≤ m) :
    IsIndependent (ZMod m) 3 ({1} : Finset (ZMod m)) := by
  intro c hsum hc a
  let a₀ : ({1} : Finset (ZMod m)) := ⟨1, mem_singleton_self 1⟩
  rw [show a = a₀ from Subtype.ext (mem_singleton.mp a.2)]
  have huniv : (univ : Finset ({1} : Finset (ZMod m))) = {a₀} := by
    ext x; simp only [mem_univ, mem_singleton, true_iff]; exact Subtype.ext (mem_singleton.mp x.2)
  have hsum1 : c a₀ • (1 : ZMod m) = 0 := by
    have h0 : ∑ x ∈ ({a₀} : Finset _), c x • (x : ZMod m) = 0 := by rwa [← huniv]
    simpa [a₀] using h0
  have hc1 : (c a₀).natAbs ≤ 3 :=
    (Finset.single_le_sum (fun x _ ↦ Nat.zero_le (c x).natAbs) (mem_univ a₀)).trans hc
  have hdvd : (m : ℤ) ∣ c a₀ := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; simpa [zsmul_eq_mul] using hsum1
  exact eq_zero_of_dvd_of_mul_natAbs_lt 1 hdvd (by omega)

end Helpers

section HomomorphismPullback

/-- Pulling back a `3`-independent subset along an additive group homomorphism preserves
`3`-independence. -/
theorem IsIndependent.filter_addMonoidHom {G Q : Type*} [AddCommGroup G] [Fintype G]
    [AddCommGroup Q] (φ : G →+ Q) {B : Finset Q} [DecidablePred (fun g ↦ φ g ∈ B)]
    (hB : IsIndependent Q 3 B) :
    IsIndependent G 3 (Finset.univ.filter fun g ↦ φ g ∈ B) := by
  classical
  set A := Finset.univ.filter fun g : G ↦ φ g ∈ B
  intro c hsum hc
  let ψ : A → B := fun a ↦ ⟨φ a.1, (mem_filter.mp a.2).2⟩
  let d : B → ℤ := fun b ↦ ∑ a ∈ univ.filter (fun a : A ↦ ψ a = b), c a
  have hd_sum : ∑ b : B, d b • (b : Q) = 0 := by
    have hmap : ∑ a : A, c a • (ψ a : Q) = 0 := by
      calc
        ∑ a : A, c a • (ψ a : Q) = ∑ a : A, φ (c a • (a : G)) :=
          sum_congr rfl fun a _ ↦ (map_zsmul φ (c a) (a : G)).symm
        _ = φ (∑ a : A, c a • (a : G)) := (map_sum φ _ _).symm
        _ = 0 := by rw [hsum, map_zero]
    rw [← hmap, ← sum_fiberwise_of_maps_to (s := (univ : Finset A)) (t := (univ : Finset B))
      (g := ψ) (fun _ _ ↦ mem_univ _)]
    refine sum_congr rfl fun b _ ↦ ?_
    dsimp only [d]; rw [Finset.sum_smul]
    exact sum_congr rfl fun a ha ↦ by
      rw [show (b : Q) = (ψ a : Q) from congrArg Subtype.val (mem_filter.mp ha).2.symm]
  have hd_abs : ∑ b : B, (d b).natAbs ≤ 3 := by
    calc
      ∑ b : B, (d b).natAbs ≤ ∑ b : B, ∑ a ∈ univ.filter (fun a : A ↦ ψ a = b), (c a).natAbs :=
        sum_le_sum fun b _ ↦ natAbs_sum_le _ c
      _ = ∑ a : A, (c a).natAbs := sum_fiberwise_of_maps_to (f := fun a : A ↦ (c a).natAbs)
        (s := (univ : Finset A)) (t := (univ : Finset B)) (g := ψ) (fun _ _ ↦ mem_univ _)
      _ ≤ 3 := hc
  have hd0 : ∀ b : B, d b = 0 := (isIndependent_iff.mp hB) d hd_sum hd_abs
  have hsum_c : ∑ a : A, c a = 0 := by
    rw [← sum_fiberwise_of_maps_to (f := c) (s := (univ : Finset A)) (t := (univ : Finset B))
      (g := ψ) (fun _ _ ↦ mem_univ _)]
    exact sum_eq_zero fun b _ ↦ hd0 b
  have heven : Even (∑ a : A, (c a).natAbs) :=
    even_sum_natAbs_of_sum_mul_odd (fun _ ↦ 1) (fun _ ↦ rfl) c
      (by simpa using (show (2 : ℤ) ∣ ∑ a : A, c a by rw [hsum_c]; exact dvd_zero 2))
  rcases eq_zero_or_pair_of_sum_mul_eq_zero (fun _ : A ↦ 1) (fun _ ↦ le_rfl) c
    (by simpa using hsum_c) heven hc with hzero | ⟨a₀, a₁, ha_ne, -, h0_abs, h1_eq, hothers⟩
  · exact hzero
  · exfalso
    have hsmul_pair : c a₀ • (a₀ : G) + c a₁ • (a₁ : G) = 0 := by
      have hsub : ∑ a ∈ ({a₀, a₁} : Finset A), c a • (a : G) = ∑ a : A, c a • (a : G) :=
        Finset.sum_subset (subset_univ _) fun a _ ha ↦ by
          simp only [mem_insert, mem_singleton, not_or] at ha
          rw [hothers a ha.1 ha.2, zero_smul]
      rw [← hsub, sum_pair ha_ne] at hsum; exact hsum
    rw [h1_eq, neg_smul, ← sub_eq_add_neg, ← smul_sub] at hsmul_pair
    have hval_eq : (a₀ : G) = (a₁ : G) := by
      rcases (show c a₀ = 1 ∨ c a₀ = -1 by omega) with hp | hn
      · rw [hp, one_smul] at hsmul_pair; exact sub_eq_zero.mp hsmul_pair
      · rw [hn, neg_one_smul, neg_eq_zero] at hsmul_pair; exact sub_eq_zero.mp hsmul_pair
    exact ha_ne (Subtype.ext hval_eq)

/-- For a surjective homomorphism `φ : G →+ Q` between finite abelian groups and any `B : Finset Q`,
the pullback `φ⁻¹(B)` satisfies `|φ⁻¹(B)| * |Q| = |G| * |B|`. -/
theorem card_filter_addMonoidHom_of_surjective {G Q : Type*} [AddCommGroup G] [Fintype G]
    [AddCommGroup Q] [Fintype Q] (φ : G →+ Q) (hφ : Function.Surjective φ) (B : Finset Q)
    [DecidablePred (fun g ↦ φ g ∈ B)] :
    #(Finset.univ.filter fun g : G ↦ φ g ∈ B) * Fintype.card Q = Fintype.card G * #B := by
  classical
  let fib (q : Q) : Finset G := Finset.univ.filter fun g : G ↦ φ g = q
  have hfib_eq (q : Q) : #(fib q) = #(fib 0) := by
    obtain ⟨g₀, rfl⟩ := hφ q
    refine Finset.card_bij (fun g _ ↦ g - g₀) (fun g hg ↦ ?_)
      (fun _ _ _ _ h ↦ sub_left_inj.mp h) (fun g hg ↦ ⟨g + g₀, ?_, add_sub_cancel_right g g₀⟩)
    · simp only [fib, mem_filter, mem_univ, true_and] at hg ⊢; rw [map_sub, hg, sub_self]
    · simp only [fib, mem_filter, mem_univ, true_and] at hg ⊢; rw [map_add, hg, zero_add]
  have hG : Fintype.card G = Fintype.card Q * #(fib 0) := by
    have hsum := Finset.card_eq_sum_card_fiberwise (s := (univ : Finset G))
      (t := (univ : Finset Q)) (f := φ) (fun _ _ ↦ mem_univ _)
    rw [card_univ] at hsum
    rw [hsum, sum_congr rfl (fun q _ ↦ hfib_eq q), sum_const, card_univ, smul_eq_mul]
  have hA : #(Finset.univ.filter fun g : G ↦ φ g ∈ B) = #B * #(fib 0) := by
    have hsum := Finset.card_eq_sum_card_fiberwise
      (s := Finset.univ.filter fun g : G ↦ φ g ∈ B) (t := B) (f := φ)
      (fun _ hg ↦ (mem_filter.mp hg).2)
    rw [hsum, show (∑ q ∈ B, #((Finset.univ.filter fun g : G ↦ φ g ∈ B).filter
        fun g : G ↦ φ g = q)) = ∑ _q ∈ B, #(fib 0) from sum_congr rfl fun q hq ↦ by
      rw [← hfib_eq q]; congr 1; ext g
      simp only [fib, mem_filter, mem_univ, true_and, and_iff_right_iff_imp]
      exact fun hgq ↦ hgq ▸ hq, sum_const, smul_eq_mul]
  have hcast : #(Finset.univ.filter fun g : G ↦ φ g ∈ B) = #B * #(fib 0) := by convert hA using 2
  rw [hcast, hG]; ring

end HomomorphismPullback

section SumFreeBridge

/-- For any `2`-independent subset `A`, `#(A ∪ (-A)) = 2 * #A`. -/
theorem card_union_neg_of_isIndependent {G : Type*} [AddCommGroup G] [DecidableEq G]
    {A : Finset G} (hA : IsIndependent G 2 A) :
    #(A ∪ A.image Neg.neg) = 2 * #A := by
  have hdisj : Disjoint A (A.image Neg.neg) := (isIndependent_two_iff.mp hA).2.2
  rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective A neg_injective]
  ring

/-- If `A` is `3`-independent in `G`, then `A ∪ (-A)` is `(2, 1)`-sum-free. -/
theorem isKLFree_two_one_union_neg_of_isIndependent {G : Type*} [AddCommGroup G] [DecidableEq G]
    {A : Finset G} (hA : IsIndependent G 3 A) :
    (A ∪ A.image Neg.neg).IsKLFree 2 1 := by
  classical
  set S := A ∪ A.image Neg.neg
  rw [Finset.isKLFree_two_one_iff_isSumFree, Set.isSumFree_iff]
  intro s₁ hs₁ s₂ hs₂ hs12
  rw [Finset.mem_coe] at hs₁ hs₂ hs12
  have hrep : ∀ s ∈ S, ∃ a : A, ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ s = ε • (a : G) := fun s hs ↦ by
    rcases mem_union.mp hs with hsA | hsNeg
    · exact ⟨⟨s, hsA⟩, 1, Or.inl rfl, (one_smul ℤ s).symm⟩
    · obtain ⟨a, ha, rfl⟩ := mem_image.mp hsNeg
      exact ⟨⟨a, ha⟩, -1, Or.inr rfl, (neg_one_smul ℤ a).symm⟩
  obtain ⟨a₁, ε₁, hε₁, h1_eq⟩ := hrep s₁ hs₁
  obtain ⟨a₂, ε₂, hε₂, h2_eq⟩ := hrep s₂ hs₂
  obtain ⟨a₃, ε₃, hε₃, h3_eq⟩ := hrep (s₁ + s₂) hs12
  let c : A → ℤ := fun a ↦
    (if a = a₁ then ε₁ else 0) + (if a = a₂ then ε₂ else 0) - (if a = a₃ then ε₃ else 0)
  have hsum : ∑ a : A, c a • (a : G) = 0 := by
    have hite : ∀ (b : A) (ε : ℤ),
        (∑ a : A, (if a = b then ε else 0) • (a : G)) = ε • (b : G) := fun b ε ↦ by
      rw [Finset.sum_eq_single b (fun a _ ha ↦ by simp [ha])
        (fun hm ↦ False.elim (hm (mem_univ b)))]
      simp
    simp only [c, sub_smul, add_smul, Finset.sum_sub_distrib, Finset.sum_add_distrib, hite,
      ← h1_eq, ← h2_eq, ← h3_eq, sub_self]
  have hc : ∑ a : A, (c a).natAbs ≤ 3 := by
    have hite_abs : ∀ (b : A) {ε : ℤ}, (ε = 1 ∨ ε = -1) →
        ∀ a : A, (if a = b then ε else 0).natAbs = if a = b then 1 else 0 := fun b ε hε a ↦ by
      rcases hε with rfl | rfl <;> split_ifs <;> simp
    have hpt : ∀ a : A, (c a).natAbs ≤
        (if a = a₁ then 1 else 0) + (if a = a₂ then 1 else 0) + (if a = a₃ then 1 else 0) :=
      fun a ↦ by
        have := hite_abs a₁ hε₁ a; have := hite_abs a₂ hε₂ a; have := hite_abs a₃ hε₃ a
        dsimp [c]; omega
    calc
      ∑ a : A, (c a).natAbs ≤ ∑ a : A, ((if a = a₁ then 1 else 0) +
          (if a = a₂ then 1 else 0) + (if a = a₃ then 1 else 0)) := sum_le_sum fun a _ ↦ hpt a
      _ = 3 := by simp [Finset.sum_add_distrib, Finset.sum_ite_eq']
  have hsum_c : ∑ a : A, c a = 0 := sum_eq_zero fun a _ ↦ (isIndependent_iff.mp hA) c hsum hc a
  have hsum_c' : ∑ a : A, c a = ε₁ + ε₂ - ε₃ := by
    simp [c, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq']
  rw [hsum_c'] at hsum_c; omega

private lemma two_mul_card_le_klFreeBound_of_isIndependent {G : Type*} [AddCommGroup G]
    [Fintype G] {A : Finset G} (hA : IsIndependent G 3 A) :
    2 * #A ≤ Nat.klFreeBound (Fintype.card G) 2 1 := by
  classical
  rw [← card_union_neg_of_isIndependent (hA.anti (by omega))]
  exact Finset.card_le_klFreeBound_of_isKLFree (by omega) (by omega)
    (isKLFree_two_one_union_neg_of_isIndependent hA)

end SumFreeBridge

section ExplicitCyclicSets

/-- Odd residues less than `n / 3` in `ZMod n`. -/
def oddLtThirdSet (n : ℕ) : Finset (ZMod n) :=
  ((Finset.range n).filter fun k ↦ k % 2 = 1 ∧ 3 * k < n).image (Nat.cast : ℕ → ZMod n)

/-- Definitional unfolding of `oddLtThirdSet`. -/
theorem oddLtThirdSet_def (n : ℕ) :
    oddLtThirdSet n =
      ((Finset.range n).filter fun k ↦ k % 2 = 1 ∧ 3 * k < n).image (Nat.cast : ℕ → ZMod n) :=
  rfl

/-- Cardinality of `oddLtThirdSet n` is `(n + 2) / 6`. -/
theorem card_oddLtThirdSet (n : ℕ) : #(oddLtThirdSet n) = (n + 2) / 6 := by
  let S := (Finset.range n).filter fun k ↦ k % 2 = 1 ∧ 3 * k < n
  have hS_eq : S = (Finset.range ((n + 2) / 6)).image (fun j ↦ 2 * j + 1) := by
    ext k; simp only [S, mem_filter, mem_range, mem_image]
    exact ⟨fun ⟨_, _, _⟩ ↦ ⟨k / 2, by omega, by omega⟩,
      fun ⟨_, _, hk⟩ ↦ by subst hk; exact ⟨by omega, by omega, by omega⟩⟩
  rw [oddLtThirdSet_def]
  change #(S.image (Nat.cast : ℕ → ZMod n)) = (n + 2) / 6
  rw [card_image_zmod_range S (fun k hk ↦ mem_range.mp (mem_filter.mp hk).1), hS_eq,
    Finset.card_image_of_injective _ (fun a b h ↦ by omega), card_range]

/-- `n / 6 ≤ #(oddLtThirdSet n)` for all `n`. -/
theorem le_card_oddLtThirdSet (n : ℕ) : n / 6 ≤ #(oddLtThirdSet n) := by
  rw [card_oddLtThirdSet]; omega

/-- `oddLtThirdSet n` is `3`-independent in `ZMod n` for every positive `n`. -/
theorem isIndependent_oddLtThirdSet {n : ℕ} [NeZero n] :
    IsIndependent (ZMod n) 3 (oddLtThirdSet n) := by
  refine isIndependent_of_odd_val_lt (Or.inl rfl) fun a ha ↦ ?_
  rw [oddLtThirdSet_def] at ha
  obtain ⟨k, hk, rfl⟩ := mem_image.mp ha
  obtain ⟨hk_lt, hk_odd, hk3⟩ := mem_filter.mp hk
  rw [ZMod.val_natCast_of_lt (mem_range.mp hk_lt)]
  exact ⟨hk_odd, hk3⟩

/-- Odd residues less than `n / 2` in `ZMod n`. -/
def oddLtHalfSet (n : ℕ) : Finset (ZMod n) :=
  ((Finset.range n).filter fun k ↦ k % 2 = 1 ∧ 2 * k < n).image (Nat.cast : ℕ → ZMod n)

/-- Definitional unfolding of `oddLtHalfSet`. -/
theorem oddLtHalfSet_def (n : ℕ) :
    oddLtHalfSet n =
      ((Finset.range n).filter fun k ↦ k % 2 = 1 ∧ 2 * k < n).image (Nat.cast : ℕ → ZMod n) :=
  rfl

/-- For even `n`, the cardinality of `oddLtHalfSet n` is `n / 4`. -/
theorem card_oddLtHalfSet {n : ℕ} (hn : Even n) : #(oddLtHalfSet n) = n / 4 := by
  obtain ⟨m, rfl⟩ := hn
  let S := (Finset.range (m + m)).filter fun k ↦ k % 2 = 1 ∧ 2 * k < m + m
  have hS_eq : S = (Finset.range ((m + m) / 4)).image (fun j ↦ 2 * j + 1) := by
    ext k; simp only [S, mem_filter, mem_range, mem_image]
    exact ⟨fun ⟨_, _, _⟩ ↦ ⟨k / 2, by omega, by omega⟩,
      fun ⟨_, _, hk⟩ ↦ by subst hk; exact ⟨by omega, by omega, by omega⟩⟩
  rw [oddLtHalfSet_def]
  change #(S.image (Nat.cast : ℕ → ZMod (m + m))) = (m + m) / 4
  rw [card_image_zmod_range S (fun k hk ↦ mem_range.mp (mem_filter.mp hk).1), hS_eq,
    Finset.card_image_of_injective _ (fun a b h ↦ by omega), card_range]

/-- For even positive `n`, `oddLtHalfSet n` is `3`-independent in `ZMod n`. -/
theorem isIndependent_oddLtHalfSet {n : ℕ} [NeZero n] (hn : Even n) :
    IsIndependent (ZMod n) 3 (oddLtHalfSet n) := by
  refine isIndependent_of_odd_val_lt (Or.inr ⟨rfl, hn⟩) fun a ha ↦ ?_
  rw [oddLtHalfSet_def] at ha
  obtain ⟨k, hk, rfl⟩ := mem_image.mp ha
  obtain ⟨hk_lt, hk_odd, hk2⟩ := mem_filter.mp hk
  rw [ZMod.val_natCast_of_lt (mem_range.mp hk_lt)]
  exact ⟨hk_odd, hk2⟩

/-- Explicit `3`-independent set `{p * i₁ + 2 * i₂ + 1 | i₁ < n / p, i₂ < (p + 1) / 6}` in
`ZMod n` associated to a divisor `p ≡ 5 (mod 6)`. -/
def fiveModSixSet (n p : ℕ) : Finset (ZMod n) :=
  ((Finset.range (n / p) ×ˢ Finset.range ((p + 1) / 6)).image
    fun ij ↦ ((p * ij.1 + 2 * ij.2 + 1 : ℕ) : ZMod n))

/-- Definitional unfolding of `fiveModSixSet`. -/
theorem fiveModSixSet_def (n p : ℕ) :
    fiveModSixSet n p =
      ((Finset.range (n / p) ×ˢ Finset.range ((p + 1) / 6)).image
        fun ij ↦ ((p * ij.1 + 2 * ij.2 + 1 : ℕ) : ZMod n)) :=
  rfl

private lemma fiveModSixSet_val_lt {n p i₁ i₂ : ℕ} (hdvd : p ∣ n) (hp6 : p % 6 = 5)
    (h₁ : i₁ < n / p) (h₂ : i₂ < (p + 1) / 6) : p * i₁ + 2 * i₂ + 1 < n := by
  have hmul : p * (n / p) = n := Nat.mul_div_cancel' hdvd
  have h1 : p * (i₁ + 1) ≤ p * (n / p) := Nat.mul_le_mul_left p h₁
  have hmul_add : p * (i₁ + 1) = p * i₁ + p := by ring
  have hr : 2 * i₂ + 1 < p := by omega
  omega

/-- When `p ∣ n` and `p % 6 = 5`, `#(fiveModSixSet n p) = (n / p) * ((p + 1) / 6)`. -/
theorem card_fiveModSixSet {n p : ℕ} (hdvd : p ∣ n) (hp6 : p % 6 = 5) :
    #(fiveModSixSet n p) = (n / p) * ((p + 1) / 6) := by
  rcases eq_or_ne n 0 with rfl | hn0
  · simp [fiveModSixSet_def]
  · let T := Finset.range (n / p) ×ˢ Finset.range ((p + 1) / 6)
    have hinj : Set.InjOn (fun ij : ℕ × ℕ ↦ ((p * ij.1 + 2 * ij.2 + 1 : ℕ) : ZMod n)) T := by
      intro ij₁ h₁ ij₂ h₂ heq
      rw [mem_coe, mem_product, mem_range, mem_range] at h₁ h₂
      have hr₁ : 2 * ij₁.2 + 1 < p := by omega
      have hr₂ : 2 * ij₂.2 + 1 < p := by omega
      have hlt₁ := fiveModSixSet_val_lt hdvd hp6 h₁.1 h₁.2
      have hlt₂ := fiveModSixSet_val_lt hdvd hp6 h₂.1 h₂.2
      have hnat : p * ij₁.1 + (2 * ij₁.2 + 1) = p * ij₂.1 + (2 * ij₂.2 + 1) := by
        have hval := congrArg ZMod.val heq
        rw [ZMod.val_natCast_of_lt hlt₁, ZMod.val_natCast_of_lt hlt₂] at hval; omega
      have hmod : 2 * ij₁.2 + 1 = 2 * ij₂.2 + 1 := by
        have hm := congrArg (· % p) hnat
        rwa [Nat.mul_add_mod, Nat.mul_add_mod, Nat.mod_eq_of_lt hr₁, Nat.mod_eq_of_lt hr₂] at hm
      have hdiv : ij₁.1 = ij₂.1 := by
        have hd := congrArg (· / p) hnat
        rwa [Nat.mul_add_div (by omega : 0 < p), Nat.mul_add_div (by omega : 0 < p),
          Nat.div_eq_of_lt hr₁, Nat.div_eq_of_lt hr₂, add_zero, add_zero] at hd
      exact Prod.ext hdiv (by omega)
    rw [fiveModSixSet_def]
    change #(T.image fun ij : ℕ × ℕ ↦ ((p * ij.1 + 2 * ij.2 + 1 : ℕ) : ZMod n)) = _
    rw [Finset.card_image_of_injOn hinj]; simp [T]

/-- When `n ≥ 1`, `p ∣ n`, and `p % 6 = 5`, `fiveModSixSet n p` is `3`-independent in `ZMod n`. -/
theorem isIndependent_fiveModSixSet {n p : ℕ} [NeZero n] (hdvd : p ∣ n) (hp6 : p % 6 = 5) :
    IsIndependent (ZMod n) 3 (fiveModSixSet n p) := by
  classical
  have hp_pos : 0 < p := by omega
  have hmem : ∀ a ∈ fiveModSixSet n p, (a.val % p) % 2 = 1 ∧ 3 * (a.val % p) < p := by
    intro a ha; rw [fiveModSixSet_def] at ha
    obtain ⟨⟨i₁, i₂⟩, hij, rfl⟩ := mem_image.mp ha
    rw [mem_product, mem_range, mem_range] at hij
    rw [ZMod.val_natCast_of_lt (fiveModSixSet_val_lt hdvd hp6 hij.1 hij.2), add_assoc,
      Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega : 2 * i₂ + 1 < p)]
    exact ⟨by omega, by omega⟩
  intro c hsum hc
  let L : ℤ := ∑ a : fiveModSixSet n p, c a * (a.1.val : ℤ)
  let Lp : ℤ := ∑ a : fiveModSixSet n p, c a * ((a.1.val % p : ℕ) : ℤ)
  have hn_dvd : (n : ℤ) ∣ L := dvd_sum_mul_val_of_sum_zsmul_eq_zero c hsum
  have hp_dvd_Lp : (p : ℤ) ∣ Lp := by
    have hp_L : (p : ℤ) ∣ L := dvd_trans (Int.ofNat_dvd.mpr hdvd) hn_dvd
    have hdiff : (p : ℤ) ∣ L - Lp := by
      dsimp [L, Lp]; rw [← Finset.sum_sub_distrib]
      refine Finset.dvd_sum fun a _ ↦ ⟨c a * ((a.1.val / p : ℕ) : ℤ), ?_⟩
      have hdiv := Nat.div_add_mod a.1.val p
      have hsplit : (a.1.val : ℤ) - (a.1.val : ℤ) % (p : ℤ) =
          (p : ℤ) * ((a.1.val / p : ℕ) : ℤ) := by rw [← Int.natCast_emod]; omega
      rw [← mul_sub, hsplit]; ring
    rw [show Lp = L - (L - Lp) by ring]; exact dvd_sub hp_L hdiff
  have hLp0 : Lp = 0 := eq_zero_of_dvd_of_mul_natAbs_lt 3 hp_dvd_Lp
    (mul_natAbs_sum_lt (by omega) hp_pos (fun a : fiveModSixSet n p ↦ a.1.val % p)
      (fun a ↦ (hmem a.1 a.2).2) c hc)
  have heven : Even (∑ a : fiveModSixSet n p, (c a).natAbs) :=
    even_sum_natAbs_of_sum_mul_odd (fun a ↦ a.1.val % p) (fun a ↦ (hmem a.1 a.2).1) c
      (by change (2 : ℤ) ∣ Lp; rw [hLp0]; exact dvd_zero 2)
  have hv_pos : ∀ a : fiveModSixSet n p, 1 ≤ a.1.val % p := fun a ↦ by
    have := (hmem a.1 a.2).1; omega
  rcases eq_zero_or_pair_of_sum_mul_eq_zero (fun a : fiveModSixSet n p ↦ a.1.val % p) hv_pos c
    hLp0 heven hc with hzero | ⟨a₀, a₁, ha_ne, -, h0_abs, h1_eq, hothers⟩
  · exact hzero
  · exfalso
    have hL_pair : L = c a₀ * ((a₀.1.val : ℤ) - (a₁.1.val : ℤ)) := by
      have hsub : ∑ a ∈ ({a₀, a₁} : Finset (fiveModSixSet n p)), c a * (a.1.val : ℤ) = L :=
        Finset.sum_subset (subset_univ _) fun a _ ha ↦ by
          simp only [mem_insert, mem_singleton, not_or] at ha
          rw [hothers a ha.1 ha.2, zero_mul]
      rw [← hsub, sum_pair ha_ne, h1_eq]; ring
    have hdvd_diff : (n : ℤ) ∣ (a₀.1.val : ℤ) - (a₁.1.val : ℤ) := by
      rw [hL_pair] at hn_dvd
      rcases (show c a₀ = 1 ∨ c a₀ = -1 by omega) with hp | hn
      · simpa [hp] using hn_dvd
      · rw [hn] at hn_dvd; exact Int.dvd_neg.mp (by simpa using hn_dvd)
    have hval0 : a₀.1.val < n := ZMod.val_lt a₀.1
    have hval1 : a₁.1.val < n := ZMod.val_lt a₁.1
    have hdiff0 : (a₀.1.val : ℤ) - (a₁.1.val : ℤ) = 0 :=
      eq_zero_of_dvd_of_mul_natAbs_lt 1 hdvd_diff (by omega)
    exact ha_ne (Subtype.ext (ZMod.val_injective n (by omega)))

end ExplicitCyclicSets

section CyclicThreeIndependent

/-- Any odd natural number congruent to `5 (mod 6)` has a prime divisor congruent to `5 (mod 6)`. -/
theorem exists_prime_dvd_mod_six_eq_five_of_odd_mod_six_eq_five {f : ℕ}
    (hodd : Odd f) (hf5 : f % 6 = 5) :
    ∃ q, Nat.Prime q ∧ q ∣ f ∧ q % 6 = 5 := by
  induction f using Nat.strong_induction_on with
  | ind f ih =>
    have hf_ge2 : 2 ≤ f := by omega
    by_cases hprime : Nat.Prime f
    · exact ⟨f, hprime, dvd_rfl, hf5⟩
    · let p := f.minFac
      have hp_prime : Nat.Prime p := Nat.minFac_prime (by omega)
      have hp_dvd : p ∣ f := Nat.minFac_dvd f
      have hp_odd : Odd p := hodd.of_dvd_nat hp_dvd
      have hp_ne3 : p % 6 ≠ 3 := fun hp3 ↦ by
        have h3f : 3 ∣ f := (by omega : 3 ∣ p).trans hp_dvd; omega
      have hp_mod : p % 6 = 1 ∨ p % 6 = 5 := by
        have h2p : p % 2 = 1 := Nat.odd_iff.mp hp_odd; omega
      rcases hp_mod with hp1 | hp5
      · let r := f / p
        have hmul : p * r = f := Nat.mul_div_cancel' hp_dvd
        have hr_odd : Odd r := hodd.of_dvd_nat ⟨p, by rw [mul_comm, hmul]⟩
        have hr5 : r % 6 = 5 := by
          have hmod := congrArg (· % 6) hmul
          rw [Nat.mul_mod, hp1, one_mul, Nat.mod_mod] at hmod; omega
        obtain ⟨q, hq_prime, hq_dvd, hq5⟩ :=
          ih r (Nat.div_lt_self (by omega) hp_prime.one_lt) hr_odd hr5
        exact ⟨q, hq_prime, hq_dvd.trans (Nat.div_dvd_of_dvd hp_dvd), hq5⟩
      · exact ⟨p, hp_prime, hp_dvd, hp5⟩

/-- Exact value of `q(ZMod n, 3)` for even `n`: `q(ZMod n, 3) = n / 4`. -/
theorem maxIndependentSize_zmod_three_of_even {n : ℕ} [NeZero n] (hn : Even n) :
    maxIndependentSize (ZMod n) 3 = n / 4 := by
  apply le_antisymm
  · refine maxIndependentSize_le fun A hA ↦ ?_
    have hbound := two_mul_card_le_klFreeBound_of_isIndependent hA
    rw [ZMod.card n] at hbound
    have hkl_le := klFreeBound_two_one_le_half n
    omega
  · simpa [card_oddLtHalfSet hn] using
      le_maxIndependentSize (isIndependent_oddLtHalfSet (n := n) hn)

/-- Exact value of `q(ZMod n, 3)` when `n` is odd and has a prime divisor `p ≡ 5 (mod 6)`. -/
theorem maxIndependentSize_zmod_three_of_odd_exists_prime {n : ℕ} [NeZero n] (hn : Odd n)
    (h : ∃ p, Nat.Prime p ∧ p ∣ n ∧ p % 6 = 5) :
    let p := Nat.find h
    maxIndependentSize (ZMod n) 3 = (n / p) * ((p + 1) / 6) := by
  classical
  dsimp only
  set p := Nat.find h
  obtain ⟨hp_prime, hp_dvd, hp5⟩ := Nat.find_spec h
  have hsix_eq : 6 * ((n / p) * ((p + 1) / 6)) = n + n / p := by
    have hp1 : 6 * ((p + 1) / 6) = p + 1 := by omega
    have hnp : (n / p) * p = n := Nat.div_mul_cancel hp_dvd
    rw [show 6 * ((n / p) * ((p + 1) / 6)) = (n / p) * (6 * ((p + 1) / 6)) by ring,
      hp1, mul_add, mul_one, hnp]
  apply le_antisymm
  · refine maxIndependentSize_le fun A hA ↦ ?_
    have hbound := two_mul_card_le_klFreeBound_of_isIndependent hA
    rw [ZMod.card n] at hbound
    have hkl_le : Nat.klFreeBound n 2 1 ≤ 2 * ((n / p) * ((p + 1) / 6)) := by
      rw [Nat.klFreeBound_def]
      refine Finset.sup_le fun f hf ↦ ?_
      apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < 3)
      obtain ⟨hf_ne1, hf_div⟩ := mem_erase.mp hf
      obtain ⟨hf_dvd, -⟩ := Nat.mem_divisors.mp hf_div
      have hf_ge2 : 2 ≤ f := by have := Nat.pos_of_mem_divisors hf_div; omega
      have hf_odd : Odd f := hn.of_dvd_nat hf_dvd
      have hf2 : f % 2 = 1 := Nat.odd_iff.mp hf_odd
      have hnp_mul : (n / f) * f = n := Nat.div_mul_cancel hf_dvd
      rw [show 3 * (2 * ((n / p) * ((p + 1) / 6))) = n + n / p by linarith]
      by_cases hf5 : f % 6 = 5
      · obtain ⟨q, hq_prime, hq_dvd, hq5⟩ :=
          exists_prime_dvd_mod_six_eq_five_of_odd_mod_six_eq_five hf_odd hf5
        have hdiv_le : n / f ≤ n / p := Nat.div_le_div_left
          ((Nat.find_min' h ⟨hq_prime, hq_dvd.trans hf_dvd, hq5⟩).trans
            (Nat.le_of_dvd (by omega) hq_dvd)) hp_prime.pos
        have hterm : 3 * (1 + (f - 2) / 3) = f + 1 := by omega
        rw [show 3 * ((n / f) * (1 + (f - 2) / 3)) = (n / f) * (3 * (1 + (f - 2) / 3)) by ring,
          hterm, mul_add, mul_one, hnp_mul]
        exact Nat.add_le_add_left hdiv_le n
      · have hterm := three_mul_one_add_sub_two_div_three_le hf_ge2
          (by omega : f % 6 = 1 ∨ f % 6 = 3)
        rw [show 3 * ((n / f) * (1 + (f - 2) / 3)) = (n / f) * (3 * (1 + (f - 2) / 3)) by ring]
        exact (Nat.mul_le_mul_left _ hterm).trans
          (by rw [hnp_mul]; exact Nat.le_add_right n _)
    omega
  · simpa [card_fiveModSixSet hp_dvd hp5] using
      le_maxIndependentSize (isIndependent_fiveModSixSet (n := n) hp_dvd hp5)

/-- Exact value of `q(ZMod n, 3)` when `n` is odd and has no prime divisor `p ≡ 5 (mod 6)`. -/
theorem maxIndependentSize_zmod_three_of_odd_not_exists_prime {n : ℕ} [NeZero n] (hn : Odd n)
    (h : ¬ ∃ p, Nat.Prime p ∧ p ∣ n ∧ p % 6 = 5) :
    maxIndependentSize (ZMod n) 3 = n / 6 := by
  apply le_antisymm
  · refine maxIndependentSize_le fun A hA ↦ ?_
    have hbound := two_mul_card_le_klFreeBound_of_isIndependent hA
    rw [ZMod.card n] at hbound
    have hkl_le : Nat.klFreeBound n 2 1 ≤ n / 3 := by
      rw [Nat.klFreeBound_def]
      refine Finset.sup_le fun f hf ↦ ?_
      obtain ⟨hf_ne1, hf_div⟩ := mem_erase.mp hf
      obtain ⟨hf_dvd, -⟩ := Nat.mem_divisors.mp hf_div
      have hf_ge2 : 2 ≤ f := by have := Nat.pos_of_mem_divisors hf_div; omega
      have hf_odd : Odd f := hn.of_dvd_nat hf_dvd
      have hf2 : f % 2 = 1 := Nat.odd_iff.mp hf_odd
      have hf5 : f % 6 ≠ 5 := fun h5 ↦ by
        obtain ⟨q, hq_prime, hq_dvd, hq5⟩ :=
          exists_prime_dvd_mod_six_eq_five_of_odd_mod_six_eq_five hf_odd h5
        exact h ⟨q, hq_prime, hq_dvd.trans hf_dvd, hq5⟩
      rw [Nat.le_div_iff_mul_le (by omega : 0 < 3)]
      have hterm : (1 + (f - 2) / 3) * 3 ≤ f := by
        simpa [mul_comm] using three_mul_one_add_sub_two_div_three_le hf_ge2 (by omega)
      calc
        (n / f) * (1 + (f - 2) / 3) * 3 = (n / f) * ((1 + (f - 2) / 3) * 3) := by ring
        _ ≤ (n / f) * f := Nat.mul_le_mul_left _ hterm
        _ = n := Nat.div_mul_cancel hf_dvd
    omega
  · have hn2 : n % 2 = 1 := Nat.odd_iff.mp hn
    have hn5 : n % 6 ≠ 5 := fun h5 ↦
      h (exists_prime_dvd_mod_six_eq_five_of_odd_mod_six_eq_five hn h5)
    have hcard : #(oddLtThirdSet n) = n / 6 := by rw [card_oddLtThirdSet]; omega
    simpa [hcard] using le_maxIndependentSize (isIndependent_oddLtThirdSet (n := n))

/-- Exact value of `q(ZMod n, 3)` for every positive `n`. -/
theorem maxIndependentSize_zmod_three (n : ℕ) [NeZero n] :
    (Even n → maxIndependentSize (ZMod n) 3 = n / 4) ∧
    (Odd n → ∀ h : ∃ p, Nat.Prime p ∧ p ∣ n ∧ p % 6 = 5,
      let p := Nat.find h
      maxIndependentSize (ZMod n) 3 = (n / p) * ((p + 1) / 6) ∧
      (maxIndependentSize (ZMod n) 3 : ℝ) = (1 + 1 / (p : ℝ)) * ((n : ℝ) / 6)) ∧
    (Odd n → (¬ ∃ p, Nat.Prime p ∧ p ∣ n ∧ p % 6 = 5) →
      maxIndependentSize (ZMod n) 3 = n / 6) := by
  classical
  refine ⟨fun hn ↦ maxIndependentSize_zmod_three_of_even hn, fun hn h ↦ ?_,
    fun hn h ↦ maxIndependentSize_zmod_three_of_odd_not_exists_prime hn h⟩
  dsimp only
  set p := Nat.find h
  have hnat := maxIndependentSize_zmod_three_of_odd_exists_prime hn h
  refine ⟨hnat, ?_⟩
  obtain ⟨hp_prime, hp_dvd, hp5⟩ := Nat.find_spec h
  have hp_ne : (p : ℝ) ≠ 0 := by exact_mod_cast hp_prime.ne_zero
  have hdiv_np : ((n / p : ℕ) : ℝ) = (n : ℝ) / (p : ℝ) := Nat.cast_div hp_dvd hp_ne
  have hdiv_p1 : (((p + 1) / 6 : ℕ) : ℝ) = ((p : ℝ) + 1) / 6 := by
    have hcast : (((p + 1) / 6 : ℕ) : ℝ) = ((p + 1 : ℕ) : ℝ) / ((6 : ℕ) : ℝ) :=
      Nat.cast_div (by omega : 6 ∣ p + 1) (by norm_num)
    push_cast at hcast; exact hcast
  rw [hnat]; push_cast; rw [hdiv_np, hdiv_p1]; field_simp

end CyclicThreeIndependent

section GeneralGroupBounds

/-- General upper bound `4 * q(G, 3) ≤ |G|` for any finite abelian group `G`. -/
theorem four_mul_maxIndependentSize_three_le_card (G : Type*) [AddCommGroup G] [Fintype G] :
    4 * maxIndependentSize G 3 ≤ Fintype.card G := by
  obtain ⟨A, hcard, hA⟩ := maxIndependentSize_spec (G := G) 3
  have hbound := two_mul_card_le_klFreeBound_of_isIndependent hA
  have hkl_le := klFreeBound_two_one_le_half (Fintype.card G)
  omega

private lemma card_le_nine_mul_of_surjective {G Q : Type*} [AddCommGroup G] [Fintype G]
    [AddCommGroup Q] [Fintype Q] (φ : G →+ Q) (hφ : Function.Surjective φ) {B : Finset Q}
    (hB : IsIndependent Q 3 B) (hQ : Fintype.card Q ≤ 9 * #B) :
    Fintype.card G ≤ 9 * maxIndependentSize G 3 := by
  classical
  let A := Finset.univ.filter fun g : G ↦ φ g ∈ B
  have hcard_eq := card_filter_addMonoidHom_of_surjective φ hφ B
  have hA_le : #A ≤ maxIndependentSize G 3 := le_maxIndependentSize (hB.filter_addMonoidHom φ)
  have hB_pos : 0 < #B := by have := Fintype.card_pos (α := Q); omega
  exact Nat.le_of_mul_le_mul_right (by
    rw [← hcard_eq]
    exact (Nat.mul_le_mul_left #A hQ).trans (by
      rw [← mul_assoc, mul_comm #A 9]
      exact Nat.mul_le_mul_right #B (Nat.mul_le_mul_left 9 hA_le))) hB_pos

/-- If `G` is an elementary abelian `2`-group or `3`-group, then `q(G, 3) = 0`; otherwise
`|G| / 9 ≤ q(G, 3) ≤ |G| / 4`. -/
theorem maxIndependentSize_three_bounds (G : Type*) [AddCommGroup G] [Fintype G] :
    (((∀ g : G, (2 : ℕ) • g = 0) ∨ (∀ g : G, (3 : ℕ) • g = 0)) →
      maxIndependentSize G 3 = 0) ∧
    ((¬ (∀ g : G, (2 : ℕ) • g = 0) ∧ ¬ (∀ g : G, (3 : ℕ) • g = 0)) →
      Fintype.card G ≤ 9 * maxIndependentSize G 3 ∧
      4 * maxIndependentSize G 3 ≤ Fintype.card G) := by
  classical
  refine ⟨fun helem ↦ ?_, fun ⟨hnot2, hnot3⟩ ↦
    ⟨?_, four_mul_maxIndependentSize_three_le_card G⟩⟩
  · apply Nat.eq_zero_of_le_zero
    refine maxIndependentSize_le fun A hA ↦ ?_
    rcases A.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
    · simp
    · exfalso
      rcases helem with h2 | h3
      · exact (isIndependent_two_iff.mp (hA.anti (by omega))).2.1 a ha (h2 a)
      · let a' : A := ⟨a, ha⟩
        let c : A → ℤ := fun x ↦ if x = a' then 3 else 0
        have hsum : ∑ x : A, c x • (x : G) = 0 := by
          rw [Finset.sum_eq_single a' (fun _ _ hx ↦ by simp [c, hx]) (by simp)]
          simp only [c, ↓reduceIte, a']; change ((3 : ℕ) : ℤ) • a = 0; rw [natCast_zsmul, h3 a]
        have hc : ∑ x : A, (c x).natAbs ≤ 3 := by
          rw [Finset.sum_eq_single a' (fun _ _ hx ↦ by simp [c, hx]) (by simp)]; simp [c]
        have := hA c hsum hc a'; simp [c] at this
  · obtain ⟨ι, hι, p, hp, e, ⟨iso⟩⟩ := AddCommGroup.equiv_directSum_zmod_of_finite G
    let _ := hι
    let isoProd : G ≃+ ((i : ι) → ZMod (p i ^ e i)) := iso.trans (DirectSum.addEquivProd _)
    let π₁ (i : ι) : G →+ ZMod (p i ^ e i) :=
      (Pi.evalAddMonoidHom (fun j ↦ ZMod (p j ^ e j)) i).comp isoProd.toAddMonoidHom
    have hπ₁_surj (i : ι) : Function.Surjective (π₁ i) := fun y ↦
      ⟨isoProd.symm (Function.update 0 i y), by simp [π₁]⟩
    have of_fac (i : ι) (q : ℕ) [NeZero q] (hdvd : q ∣ p i ^ e i) (B : Finset (ZMod q))
        (hB : IsIndependent (ZMod q) 3 B) (hcard : Fintype.card (ZMod q) ≤ 9 * #B) :
        Fintype.card G ≤ 9 * maxIndependentSize G 3 :=
      card_le_nine_mul_of_surjective
        ((ZMod.castHom hdvd (ZMod q)).toAddMonoidHom.comp (π₁ i))
        ((ZMod.castHom_surjective hdvd).comp (hπ₁_surj i)) hB hcard
    by_cases h5 : ∃ i : ι, 1 ≤ e i ∧ 5 ≤ p i
    · obtain ⟨i, hi_e, hi_p⟩ := h5
      have : NeZero (p i) := ⟨(hp i).ne_zero⟩
      exact of_fac i (p i) (dvd_pow_self _ (by omega)) (oddLtThirdSet (p i))
        isIndependent_oddLtThirdSet (by rw [ZMod.card, card_oddLtThirdSet]; omega)
    · by_cases h2 : ∃ i : ι, 2 ≤ e i ∧ p i = 2
      · obtain ⟨i, hi_e, hpi⟩ := h2
        exact of_fac i 4 (by rw [hpi]; simpa using Nat.pow_dvd_pow 2 hi_e) {1}
          (isIndependent_singleton_one_of_four_le (by omega))
          (by rw [ZMod.card, card_singleton]; omega)
      · by_cases h3 : ∃ i : ι, 2 ≤ e i ∧ p i = 3
        · obtain ⟨i, hi_e, hpi⟩ := h3
          exact of_fac i 9 (by rw [hpi]; simpa using Nat.pow_dvd_pow 3 hi_e) {1}
            (isIndependent_singleton_one_of_four_le (by omega)) (by rw [ZMod.card, card_singleton])
        · by_cases h23 : ∃ i j : ι, 1 ≤ e i ∧ p i = 2 ∧ 1 ≤ e j ∧ p j = 3
          · obtain ⟨i, j, hi_e, hpi, hj_e, hpj⟩ := h23
            have hij : i ≠ j := fun heq ↦ by rw [heq] at hpi; omega
            have hdvd2 : 2 ∣ p i ^ e i := by rw [hpi]; exact dvd_pow_self 2 (by omega)
            have hdvd3 : 3 ∣ p j ^ e j := by rw [hpj]; exact dvd_pow_self 3 (by omega)
            let π₂ : G →+ ZMod (p i ^ e i) × ZMod (p j ^ e j) :=
              ((Pi.evalAddMonoidHom (fun k ↦ ZMod (p k ^ e k)) i).prod
                (Pi.evalAddMonoidHom (fun k ↦ ZMod (p k ^ e k)) j)).comp isoProd.toAddMonoidHom
            have hπ₂_surj : Function.Surjective π₂ := fun ⟨x, y⟩ ↦
              ⟨isoProd.symm (Function.update (Function.update 0 i x) j y),
                by simp [π₂, Function.update_of_ne hij]⟩
            let f23 : ZMod (p i ^ e i) × ZMod (p j ^ e j) →+ ZMod 2 × ZMod 3 :=
              AddMonoidHom.prodMap (ZMod.castHom hdvd2 (ZMod 2)).toAddMonoidHom
                (ZMod.castHom hdvd3 (ZMod 3)).toAddMonoidHom
            let e6 : ZMod 2 × ZMod 3 →+ ZMod 6 :=
              (ZMod.chineseRemainder (by decide : Nat.Coprime 2 3)).symm.toAddEquiv.toAddMonoidHom
            exact card_le_nine_mul_of_surjective (e6.comp (f23.comp π₂))
              ((ZMod.chineseRemainder
                (by decide : Nat.Coprime 2 3)).symm.toAddEquiv.surjective.comp
                (((ZMod.castHom_surjective hdvd2).prodMap
                  (ZMod.castHom_surjective hdvd3)).comp hπ₂_surj))
              (isIndependent_singleton_one_of_four_le (by omega))
              (by rw [ZMod.card, card_singleton]; omega)
          · exfalso
            have hfactor : ∀ i : ι, e i = 0 ∨ (e i = 1 ∧ p i = 2) ∨ (e i = 1 ∧ p i = 3) := by
              intro i
              by_cases hei : e i = 0
              · exact Or.inl hei
              · have hei1 : 1 ≤ e i := Nat.one_le_iff_ne_zero.mpr hei
                have hpi_lt5 : p i < 5 := by by_contra hge; exact h5 ⟨i, hei1, by omega⟩
                rcases (hp i).eq_two_or_odd with hp2 | _
                · exact Or.inr (Or.inl ⟨by by_contra hge; exact h2 ⟨i, by omega, hp2⟩, hp2⟩)
                · have hp3 : p i = 3 := by have := (hp i).two_le; omega
                  exact Or.inr (Or.inr ⟨by by_contra hge; exact h3 ⟨i, by omega, hp3⟩, hp3⟩)
            have hpow_smul : ∀ q : ℕ, (∀ i : ι, e i = 0 ∨ (e i = 1 ∧ p i = q)) →
                ∀ g : G, q • g = 0 := fun q hq g ↦ by
              apply isoProd.injective; rw [map_nsmul, map_zero]; ext i
              rw [Pi.smul_apply, Pi.zero_apply]
              rcases hq i with hei0 | ⟨hei1, hpiq⟩
              · exact (show Subsingleton (ZMod (p i ^ e i)) by
                  rw [hei0, pow_zero]; infer_instance).elim _ 0
              · have hpow : p i ^ e i = q := by rw [hpiq, hei1, pow_one]
                exact (show ∀ {m : ℕ}, m = q → ∀ x : ZMod m, q • x = 0 by
                  rintro m rfl x; simp [nsmul_eq_mul]) hpow _
            by_cases hex2 : ∃ i₀ : ι, 1 ≤ e i₀ ∧ p i₀ = 2
            · obtain ⟨i₀, hi₀_e, hi₀_p⟩ := hex2
              refine hnot2 (hpow_smul 2 fun i ↦ ?_)
              rcases hfactor i with h0 | h2' | ⟨_, hpi3⟩
              · exact Or.inl h0
              · exact Or.inr h2'
              · exact False.elim (h23 ⟨i₀, i, hi₀_e, hi₀_p, by omega, hpi3⟩)
            · refine hnot3 (hpow_smul 3 fun i ↦ ?_)
              rcases hfactor i with h0 | ⟨_, hpi2⟩ | h3'
              · exact Or.inl h0
              · exact False.elim (hex2 ⟨i, by omega, hpi2⟩)
              · exact Or.inr h3'

/-- Tightness of the upper bound in `maxIndependentSize_three_bounds`: `q(ZMod 4, 3) = 1`. -/
theorem maxIndependentSize_zmod_four_three : maxIndependentSize (ZMod 4) 3 = 1 := by
  simpa using maxIndependentSize_zmod_three_of_even (n := 4) (by decide)

/-- Tightness of the lower bound in `maxIndependentSize_three_bounds`: `q(ZMod 9, 3) = 1`. -/
theorem maxIndependentSize_zmod_nine_three : maxIndependentSize (ZMod 9) 3 = 1 := by
  have hno : ¬ ∃ p, Nat.Prime p ∧ p ∣ 9 ∧ p % 6 = 5 := by
    rintro ⟨p, hp_prime, hp_dvd, hp5⟩
    have hp3 : p ∣ 3 := hp_prime.dvd_of_dvd_pow ((by decide : 9 = 3 ^ 2) ▸ hp_dvd)
    have hp_eq : p = 3 := ((Nat.dvd_prime (by decide : Nat.Prime 3)).mp hp3).resolve_left
      hp_prime.ne_one
    omega
  simpa using maxIndependentSize_zmod_three_of_odd_not_exists_prime (n := 9) (by decide) hno

/-- A finite additive abelian group `G` satisfies `∀ g : G, p • g = 0` for a prime `p` if and
only if `G` is isomorphic to an elementary abelian `p`-group `Fin r → ZMod p`. -/
theorem forall_nsmul_eq_zero_iff_exists_addEquiv (G : Type*) [AddCommGroup G] [Finite G]
    {p : ℕ} (hp : p.Prime) :
    (∀ g : G, p • g = 0) ↔ ∃ r : ℕ, Nonempty (G ≃+ (Fin r → ZMod p)) := by
  classical
  refine ⟨fun hall ↦ ?_, fun ⟨r, ⟨eG⟩⟩ g ↦ ?_⟩
  · cases nonempty_fintype G
    obtain ⟨ι, hι, q, hq, e, ⟨iso⟩⟩ := AddCommGroup.equiv_directSum_zmod_of_finite G
    let _ := hι
    let isoProd : G ≃+ ((i : ι) → ZMod (q i ^ e i)) := iso.trans (DirectSum.addEquivProd _)
    have hpow (i : ι) (hi : e i ≠ 0) : q i ^ e i = p := by
      let g₀ : G := isoProd.symm (Function.update 0 i 1)
      have h0 : isoProd (p • g₀) i = 0 := by rw [hall g₀, map_zero, Pi.zero_apply]
      rw [map_nsmul, Pi.smul_apply, isoProd.apply_symm_apply, Function.update_self,
        nsmul_eq_mul, mul_one] at h0
      have hdvd : q i ^ e i ∣ p := by
        rw [← ZMod.natCast_eq_zero_iff]
        exact h0
      obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hi
      have hgt1 : 1 < q i ^ e i := by
        rw [hk, pow_succ]
        have hpos : 1 ≤ q i ^ k := Nat.pos_of_ne_zero (pow_ne_zero k (hq i).ne_zero)
        have hq2 : 2 ≤ q i := (hq i).two_le
        nlinarith
      exact ((Nat.dvd_prime hp).mp hdvd).resolve_left (by omega)
    let S : Finset ι := Finset.univ.filter fun i : ι ↦ e i ≠ 0
    let eFac (i : ι) (hi : e i ≠ 0) : ZMod (q i ^ e i) ≃+ ZMod p :=
      hpow i hi ▸ AddEquiv.refl (ZMod p)
    let eSub : ((i : ι) → ZMod (q i ^ e i)) ≃+ (S → ZMod p) :=
      { toFun := fun f s ↦ eFac s.1 (Finset.mem_filter.mp s.2).2 (f s.1)
        invFun := fun f i ↦
          if hi : e i = 0 then 0
          else (eFac i hi).symm (f ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩)
        left_inv := fun f ↦ by
          ext i
          by_cases hi : e i = 0
          · have : Subsingleton (ZMod (q i ^ e i)) := by rw [hi, pow_zero]; infer_instance
            exact Subsingleton.elim _ _
          · simp [hi]
        right_inv := fun f ↦ by
          ext ⟨i, hs⟩
          have hi : e i ≠ 0 := (Finset.mem_filter.mp hs).2
          simp [hi]
        map_add' := fun f₁ f₂ ↦ by ext s; simp [map_add] }
    let eFin : (S → ZMod p) ≃+ (Fin #S → ZMod p) :=
      { toFun := fun f j ↦ f (S.equivFin.symm j)
        invFun := fun f s ↦ f (S.equivFin s)
        left_inv := fun f ↦ by ext s; simp
        right_inv := fun f ↦ by ext j; simp
        map_add' := fun _ _ ↦ rfl }
    exact ⟨#S, ⟨isoProd.trans (eSub.trans eFin)⟩⟩
  · apply eG.injective
    rw [map_nsmul, map_zero]
    ext j
    simp [nsmul_eq_mul]

/-- `q(ZMod n, 3)` is not a monotone function of `n`: `q(ZMod 9, 3) = 1 < 2 = q(ZMod 8, 3)`. -/
theorem not_monotone_maxIndependentSize_zmod_three :
    maxIndependentSize (ZMod 9) 3 < maxIndependentSize (ZMod 8) 3 ∧
      ¬ Monotone (fun n ↦ maxIndependentSize (ZMod n) 3) := by
  have h8 : maxIndependentSize (ZMod 8) 3 = 2 := by
    simpa using maxIndependentSize_zmod_three_of_even (n := 8) (by decide)
  have h9 := maxIndependentSize_zmod_nine_three
  refine ⟨by omega, fun hmono ↦ ?_⟩
  have hle : maxIndependentSize (ZMod 8) 3 ≤ maxIndependentSize (ZMod 9) 3 :=
    hmono (by omega : 8 ≤ 9)
  omega

end GeneralGroupBounds

end Papers.arxiv_2406_04011
