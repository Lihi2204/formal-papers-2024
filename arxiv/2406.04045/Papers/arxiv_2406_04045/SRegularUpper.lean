module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bela Bajnok, W. Kyle Beatty, "On the
   Diameter of Undirected Cayley Graphs of Finite Abelian Groups", arXiv:2406.04045,
   https://arxiv.org/abs/2406.04045, DOI: https://doi.org/10.2140/cnt.2025.14.1. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_04045.Defs

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# $s$-Regular Rank-2 Abelian Groups and Upper Bounds

This module formalizes Section 3 and Theorem 1.8 of Béla Bajnok and W. Kyle Beatty,
*On the Diameter of Undirected Cayley Graphs of Finite Abelian Groups* (`arXiv:2406.04045`),
working over the canonical rank-2 finite abelian group carrier `ZMod c × ZMod (c * k)`:

1. **$s$-regularity for odd prime $c$** (`isSRegular_of_prime`, Theorem 3.1): When `c` is an odd
   prime and `k, s ≥ 1`, every $s$-spanning 2-subset of `ZMod c × ZMod (c * k)` can be normalized
   to have distinct second coordinates modulo `c` and then replaced by `{(1, u), (1, v)}` via a
   bijection argument on a minimal spanning subset `I₀ ⊆ indexSet2 s`.
2. **Fiber-sum bounds and order upper bounds by congruence type**
   (`card_le_filter_sum_eq_of_isSRegular`, `card_le_of_isSRegular_even`,
   `card_le_of_isSRegular_odd`, `isSRegular_order_cases`, Theorem 3.2 and Theorem 1.8):
   Counting integer points `(λ₁, λ₂) ∈ indexSet2 s` with `λ₁ + λ₂ ≡ i (mod c)` yields sharp
   upper bounds on `c * (c * k)` depending on the parity of `c` and the residue of `s` modulo `c`.
3. **Maximum order of an $s$-regular group for $s \geq 3$**
   (`card_le_of_isSRegular_three_le`, `card_eq_max_of_isSRegular_iff`,
   `isSRegular_three_max_of_mod_three_eq_one`, Theorem 3.3): For `s ≥ 3`, every $s$-regular group
   `ZMod c × ZMod (c * k)` has order at most `2 * s ^ 2 + 2 * s - 4`, with equality if and only
   if `c = 3`, `s % 3 = 1`, and `3 * k = (2 * s ^ 2 + 2 * s - 4) / 3`, which is achieved by the
   generator pair `{(1, s / 3), (1, s / 3 + 1)}`.

## Main declarations

* `Papers.arxiv_2406_04045.isSRegular_of_prime`: Theorem 3.1.
* `Papers.arxiv_2406_04045.card_le_filter_sum_eq_of_isSRegular`,
  `Papers.arxiv_2406_04045.mul_card_le_filter_sum_eq_of_isSRegular`: fiber-sum inequalities.
* `Papers.arxiv_2406_04045.card_le_of_isSRegular_even`,
  `Papers.arxiv_2406_04045.card_le_of_isSRegular_odd`: Theorem 3.2.
* `Papers.arxiv_2406_04045.isSRegular_order_cases`: Theorem 1.8 summary upper bounds.
* `Papers.arxiv_2406_04045.card_le_of_isSRegular_three_le`,
  `Papers.arxiv_2406_04045.card_eq_max_of_isSRegular_iff`,
  `Papers.arxiv_2406_04045.isSRegular_three_max_of_mod_three_eq_one`: Theorem 3.3.

## Source correspondence

* Theorem 1.8 (`main.tex:183-192`): `isSRegular_order_cases`.
* Lemma 2.1(1) (`\label{lemma on index set}`, `main.tex:232-246`): `card_filter_sum_eq`
  (internal fiber cardinality helper).
* Theorem 2.4 (`\label{thm floor ceiling s-spanning}`, `main.tex:294-321`, specialized to `c = 3`,
  `s % 3 = 1`): `isSRegular_three_max_of_mod_three_eq_one`.
* Theorem 3.1 (`\label{s regular prime c}`, `main.tex:339-365`): `isSRegular_of_prime`.
* Theorem 3.2 (`\label{thm on s-regular max order by type}`, `main.tex:369-416`):
  `card_le_filter_sum_eq_of_isSRegular`, `mul_card_le_filter_sum_eq_of_isSRegular`,
  `card_le_of_isSRegular_even`, `card_le_of_isSRegular_odd`.
* Theorem 3.3 (`\label{thm on s-regular max order}`, `main.tex:421-434`):
  `card_le_of_isSRegular_three_le`, `card_eq_max_of_isSRegular_iff`,
  `isSRegular_three_max_of_mod_three_eq_one`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2406_04045

open Finset

/-! ### Theorem 3.1: $s$-Regularity for Odd Prime $c$ -/

section OddPrimeRegular

private lemma exists_mod_ne_of_odd_prime {k s c : ℕ} (hk : 1 ≤ k) (hc_prime : Nat.Prime c)
    (hc_odd : Odd c)
    (hspan : ∃ A : Finset (ZMod c × ZMod (c * k)), A.card = 2 ∧ IsSpanningSet s A) :
    ∃ (a b : ZMod c) (u v : ZMod (c * k)),
      ZMod.castHom (dvd_mul_right c k) (ZMod c) u ≠
        ZMod.castHom (dvd_mul_right c k) (ZMod c) v ∧
      IsSpanningSet s ({(a, u), (b, v)} : Finset (ZMod c × ZMod (c * k))) := by
  let π : ZMod (c * k) →+* ZMod c := ZMod.castHom (dvd_mul_right c k) (ZMod c)
  have : Fact (Nat.Prime c) := ⟨hc_prime⟩
  have hc2 : 2 ≤ c := hc_prime.two_le
  have hck_pos : 0 < c * k := Nat.mul_pos (by omega) (by omega)
  have : NeZero c := ⟨by omega⟩
  have : NeZero (c * k) := ⟨Nat.ne_of_gt hck_pos⟩
  rcases hspan with ⟨A, hcard, hA⟩
  rcases Finset.card_eq_two.mp hcard with ⟨⟨a, u⟩, ⟨b, v⟩, hne, rfl⟩
  by_cases huv : π u ≠ π v
  · exact ⟨a, b, u, v, huv, hA⟩
  · push Not at huv
    refine ⟨a, -b, u, -v, ?_, ?_⟩
    · intro huv_neg
      have h2v : (2 : ZMod c) * π v = 0 := by
        have h1 : π v = -π v := by
          calc
            π v = π u := huv.symm
            _ = π (-v) := huv_neg
            _ = -π v := map_neg π v
        calc
          (2 : ZMod c) * π v = π v + π v := two_mul _
          _ = π v + -π v := by nth_rw 2 [h1]
          _ = 0 := add_neg_cancel _
      have h2_ne : (2 : ZMod c) ≠ 0 := by
        intro h20
        have hdvd : (c : ℤ) ∣ (2 : ℤ) :=
          (ZMod.intCast_zmod_eq_zero_iff_dvd 2 c).mp (by exact_mod_cast h20)
        rcases hdvd with ⟨t, ht⟩
        rcases hc_odd with ⟨m, rfl⟩
        push_cast at ht
        rcases le_or_gt t 0 with ht0 | ht1
        · have : (2 * (m : ℤ) + 1) * t ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos (by omega) ht0
          omega
        · have : (2 * (m : ℤ) + 1) * 1 ≤ (2 * (m : ℤ) + 1) * t :=
            mul_le_mul_of_nonneg_left ht1 (by omega)
          omega
      have hv0 : π v = 0 := (mul_eq_zero.mp h2v).resolve_left h2_ne
      have hu0 : π u = 0 := huv.trans hv0
      rw [isSpanningSet_pair_iff] at hA
      rcases hA (0, (1 : ZMod (c * k))) with ⟨l₁, l₂, _, hsum⟩
      have h2nd : l₁ • u + l₂ • v = (1 : ZMod (c * k)) := congrArg Prod.snd hsum
      have hproj : π (l₁ • u + l₂ • v) = π (1 : ZMod (c * k)) := congrArg π h2nd
      rw [map_add, map_zsmul, map_zsmul, hu0, hv0, smul_zero, smul_zero, add_zero, map_one]
        at hproj
      exact zero_ne_one hproj
    · have hneg_pair : ({(a, u), (-b, -v)} : Finset (ZMod c × ZMod (c * k))) =
          {(a, u), -(b, v)} := by
        simp [Prod.neg_mk]
      rw [hneg_pair]
      exact isSpanningSet_pair_neg_right_iff.mpr hA

private lemma isSpanningSet_one_pair_of_mod_ne {k s c : ℕ} (hk : 1 ≤ k) (hc_prime : Nat.Prime c)
    {a b : ZMod c} {u v : ZMod (c * k)}
    (huv : ZMod.castHom (dvd_mul_right c k) (ZMod c) u ≠
      ZMod.castHom (dvd_mul_right c k) (ZMod c) v)
    (hspan : IsSpanningSet s ({(a, u), (b, v)} : Finset (ZMod c × ZMod (c * k)))) :
    IsSpanningSet s ({((1 : ZMod c), u), ((1 : ZMod c), v)} : Finset (ZMod c × ZMod (c * k))) := by
  let π : ZMod (c * k) →+* ZMod c := ZMod.castHom (dvd_mul_right c k) (ZMod c)
  have : Fact (Nat.Prime c) := ⟨hc_prime⟩
  have hc2 : 2 ≤ c := hc_prime.two_le
  have hck_pos : 0 < c * k := Nat.mul_pos (by omega) (by omega)
  have : NeZero c := ⟨by omega⟩
  have : NeZero (c * k) := ⟨Nat.ne_of_gt hck_pos⟩
  let G := ZMod c × ZMod (c * k)
  let f : indexSet2 s → G := fun p ↦ p.1.1 • (a, u) + p.1.2 • (b, v)
  have hf_surj : Function.Surjective f := by
    intro g
    rw [isSpanningSet_pair_iff] at hspan
    rcases hspan g with ⟨l₁, l₂, hl, rfl⟩
    exact ⟨⟨(l₁, l₂), mem_indexSet2_iff.mpr hl⟩, rfl⟩
  let σ : G → indexSet2 s := Function.surjInv hf_surj
  have hσ : Function.RightInverse σ f := Function.rightInverse_surjInv hf_surj
  let I₀ : Finset (indexSet2 s) := Finset.univ.image σ
  let f₀ : I₀ → G := fun x ↦ f x.1
  have hf₀_bij : Function.Bijective f₀ := by
    refine ⟨?_, ?_⟩
    · intro x y hxy
      rcases Finset.mem_image.mp x.2 with ⟨gx, _, hgx⟩
      rcases Finset.mem_image.mp y.2 with ⟨gy, _, hgy⟩
      have hg_eq : gx = gy := by
        calc
          gx = f (σ gx) := (hσ gx).symm
          _ = f x.1 := by rw [hgx]
          _ = f y.1 := hxy
          _ = f (σ gy) := by rw [hgy]
          _ = gy := hσ gy
      exact Subtype.ext (hgx.symm.trans (congrArg σ hg_eq |>.trans hgy))
    · intro g
      exact ⟨⟨σ g, Finset.mem_image_of_mem σ (Finset.mem_univ g)⟩, hσ g⟩
  let g₀ : I₀ → G := fun x ↦ x.1.1.1 • ((1 : ZMod c), u) + x.1.1.2 • ((1 : ZMod c), v)
  have hg₀_inj : Function.Injective g₀ := by
    intro x y hxy
    let l₁ : ℤ := x.1.1.1
    let l₂ : ℤ := x.1.1.2
    let m₁ : ℤ := y.1.1.1
    let m₂ : ℤ := y.1.1.2
    have h1 : (l₁ : ZMod c) + (l₂ : ZMod c) = (m₁ : ZMod c) + (m₂ : ZMod c) := by
      have hfst := congrArg Prod.fst hxy
      simpa [g₀, l₁, l₂, m₁, m₂, zsmul_eq_mul] using hfst
    have h2 : l₁ • u + l₂ • v = m₁ • u + m₂ • v := by
      have hsnd := congrArg Prod.snd hxy
      simpa [g₀, l₁, l₂, m₁, m₂] using hsnd
    have h2_mod : (l₁ : ZMod c) * π u + (l₂ : ZMod c) * π v =
        (m₁ : ZMod c) * π u + (m₂ : ZMod c) * π v := by
      have hproj := congrArg π h2
      simpa [map_add, map_zsmul, zsmul_eq_mul] using hproj
    have hdiff_mul : (l₂ : ZMod c) * (π v - π u) = (m₂ : ZMod c) * (π v - π u) := by
      have hrewL : (l₁ : ZMod c) * π u + (l₂ : ZMod c) * π v =
          ((l₁ : ZMod c) + (l₂ : ZMod c)) * π u + (l₂ : ZMod c) * (π v - π u) := by ring
      have hrewR : (m₁ : ZMod c) * π u + (m₂ : ZMod c) * π v =
          ((m₁ : ZMod c) + (m₂ : ZMod c)) * π u + (m₂ : ZMod c) * (π v - π u) := by ring
      rw [hrewL, hrewR, h1] at h2_mod
      exact add_left_cancel h2_mod
    have hl₂_eq : (l₂ : ZMod c) = (m₂ : ZMod c) :=
      mul_right_cancel₀ (sub_ne_zero.mpr huv.symm) hdiff_mul
    have hl₁_eq : (l₁ : ZMod c) = (m₁ : ZMod c) := by
      rw [hl₂_eq] at h1
      exact add_right_cancel h1
    have hf_eq : f₀ x = f₀ y := by
      ext
      · dsimp [f₀, f]
        change l₁ • a + l₂ • b = m₁ • a + m₂ • b
        simp only [zsmul_eq_mul, hl₁_eq, hl₂_eq]
      · exact h2
    exact hf₀_bij.1 hf_eq
  have hg₀_bij : Function.Bijective g₀ :=
    (Fintype.bijective_iff_injective_and_card g₀).mpr
      ⟨hg₀_inj, Fintype.card_of_bijective hf₀_bij⟩
  rw [isSpanningSet_pair_iff]
  intro g
  rcases hg₀_bij.2 g with ⟨x, rfl⟩
  exact ⟨x.1.1.1, x.1.1.2, mem_indexSet2_iff.mp x.1.2, rfl⟩

/-- **Theorem 3.1** (`\label{s regular prime c}`, `main.tex:339-343`):
If `c` is an odd prime, `k ≥ 1`, `s ≥ 1`, and `ZMod c × ZMod (c * k)` has an $s$-spanning
2-subset, then `ZMod c × ZMod (c * k)` is $s$-regular. -/
theorem isSRegular_of_prime {k s c : ℕ} (hk : 1 ≤ k) (_hs : 1 ≤ s)
    (hc_prime : Nat.Prime c) (hc_odd : Odd c)
    (hspan : ∃ A : Finset (ZMod c × ZMod (c * k)), A.card = 2 ∧ IsSpanningSet s A) :
    IsSRegular c k s := by
  rcases exists_mod_ne_of_odd_prime hk hc_prime hc_odd hspan with ⟨a, b, u, v, huv, hAB⟩
  exact ⟨u, v, isSpanningSet_one_pair_of_mod_ne hk hc_prime huv hAB⟩

end OddPrimeRegular

/-! ### Fiber-Sum Helpers and Theorem 3.2 / Theorem 1.8 Upper Bounds -/

section FiberAndTypeBounds

private lemma card_filter_sum_eq (s : ℕ) (h : ℤ) (hh : |h| ≤ (s : ℤ)) :
    ((indexSet2 s).filter (fun p ↦ p.1 + p.2 = h)).card =
      if Even ((s : ℤ) - h) then s + 1 else s := by
  have hh' := abs_le.mp hh
  have hEX : ∃ d : ℤ,
      ((Even ((s : ℤ) - h) ∧ (s : ℤ) - h = 2 * d) ∨
       (¬ Even ((s : ℤ) - h) ∧ (s : ℤ) - h = 2 * d + 1)) := by
    by_cases hev : Even ((s : ℤ) - h)
    · rcases hev with ⟨d, hd⟩
      exact ⟨d, Or.inl ⟨⟨d, hd⟩, by omega⟩⟩
    · rcases Int.not_even_iff_odd.mp hev with ⟨d, hd⟩
      exact ⟨d, Or.inr ⟨hev, hd⟩⟩
  rcases hEX with ⟨d, ⟨hev, hd⟩ | ⟨hodd, hd⟩⟩
  · rw [ite_eq_left_iff.mpr (fun hn ↦ absurd hev hn)]
    calc
      ((indexSet2 s).filter (fun p ↦ p.1 + p.2 = h)).card
          = (Finset.Icc (-d) (h + d)).card := by
        symm
        refine Finset.card_bij (fun x _ ↦ (x, h - x)) ?_ ?_ ?_
        · intro x hx
          rw [Finset.mem_Icc] at hx
          rw [Finset.mem_filter, mem_indexSet2_iff]
          refine ⟨?_, by omega⟩
          dsimp only
          rcases le_total 0 x with hx0 | hx0 <;> rcases le_total 0 (h - x) with hhx0 | hhx0
          · rw [abs_of_nonneg hx0, abs_of_nonneg hhx0]; omega
          · rw [abs_of_nonneg hx0, abs_of_nonpos hhx0]; omega
          · rw [abs_of_nonpos hx0, abs_of_nonneg hhx0]; omega
          · rw [abs_of_nonpos hx0, abs_of_nonpos hhx0]; omega
        · intro x₁ _ x₂ _ h12
          exact congrArg Prod.fst h12
        · intro p hp
          rw [Finset.mem_filter, mem_indexSet2_iff] at hp
          have h_neg1 : -p.1 + p.2 ≤ (s : ℤ) :=
            le_trans (add_le_add (neg_le_abs p.1) (le_abs_self p.2)) hp.1
          have h_pos1 : p.1 + -p.2 ≤ (s : ℤ) :=
            le_trans (add_le_add (le_abs_self p.1) (neg_le_abs p.2)) hp.1
          refine ⟨p.1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
          ext
          · rfl
          · dsimp
            omega
      _ = s + 1 := by
        rw [Int.card_Icc]
        omega
  · rw [ite_eq_right_iff.mpr (fun hp ↦ absurd hp hodd)]
    calc
      ((indexSet2 s).filter (fun p ↦ p.1 + p.2 = h)).card
          = (Finset.Icc (-d) (h + d)).card := by
        symm
        refine Finset.card_bij (fun x _ ↦ (x, h - x)) ?_ ?_ ?_
        · intro x hx
          rw [Finset.mem_Icc] at hx
          rw [Finset.mem_filter, mem_indexSet2_iff]
          refine ⟨?_, by omega⟩
          dsimp only
          rcases le_total 0 x with hx0 | hx0 <;> rcases le_total 0 (h - x) with hhx0 | hhx0
          · rw [abs_of_nonneg hx0, abs_of_nonneg hhx0]; omega
          · rw [abs_of_nonneg hx0, abs_of_nonpos hhx0]; omega
          · rw [abs_of_nonpos hx0, abs_of_nonneg hhx0]; omega
          · rw [abs_of_nonpos hx0, abs_of_nonpos hhx0]; omega
        · intro x₁ _ x₂ _ h12
          exact congrArg Prod.fst h12
        · intro p hp
          rw [Finset.mem_filter, mem_indexSet2_iff] at hp
          have h_neg1 : -p.1 + p.2 ≤ (s : ℤ) :=
            le_trans (add_le_add (neg_le_abs p.1) (le_abs_self p.2)) hp.1
          have h_pos1 : p.1 + -p.2 ≤ (s : ℤ) :=
            le_trans (add_le_add (le_abs_self p.1) (neg_le_abs p.2)) hp.1
          refine ⟨p.1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
          ext
          · rfl
          · dsimp
            omega
      _ = s := by
        rw [Int.card_Icc]
        omega

private lemma sum_Icc_one_parity (M s : ℕ) :
    (∑ j ∈ Finset.Icc 1 M, if Even j then s + 1 else s) =
      (M / 2) * (s + 1) + ((M + 1) / 2) * s := by
  induction M with
  | zero => simp
  | succ m ih =>
    have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnotmem : m + 1 ∉ Finset.Icc 1 m := by simp
    rw [hIcc, Finset.sum_insert hnotmem, ih]
    set a := m / 2
    set b := (m + 1) / 2
    rcases Nat.even_or_odd (m + 1) with ⟨q, hq⟩ | ⟨q, hq⟩
    · have hev : Even (m + 1) := ⟨q, hq⟩
      have hb : b = a + 1 := by omega
      have hm2 : (m + 1 + 1) / 2 = b := by omega
      clear_value a b
      rw [ite_eq_left_iff.mpr (fun hn ↦ absurd hev hn), hm2, hb]
      ring
    · have hodd : ¬ Even (m + 1) := Nat.not_even_iff_odd.mpr ⟨q, hq⟩
      have hb : b = a := by omega
      have hm2 : (m + 1 + 1) / 2 = b + 1 := by omega
      clear_value a b
      rw [ite_eq_right_iff.mpr (fun hp ↦ absurd hp hodd), hm2, hb]
      ring

private lemma sum_Icc_one_not_parity (M s : ℕ) :
    (∑ j ∈ Finset.Icc 1 M, if ¬ Even j then s + 1 else s) =
      ((M + 1) / 2) * (s + 1) + (M / 2) * s := by
  induction M with
  | zero => simp
  | succ m ih =>
    have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnotmem : m + 1 ∉ Finset.Icc 1 m := by simp
    rw [hIcc, Finset.sum_insert hnotmem, ih]
    set a := m / 2
    set b := (m + 1) / 2
    rcases Nat.even_or_odd (m + 1) with ⟨q, hq⟩ | ⟨q, hq⟩
    · have hev : Even (m + 1) := ⟨q, hq⟩
      have hb : b = a + 1 := by omega
      have hm2 : (m + 1 + 1) / 2 = b := by omega
      clear_value a b
      rw [ite_eq_right_iff.mpr (fun hp ↦ absurd hev hp), hm2, hb]
      ring
    · have hodd : ¬ Even (m + 1) := Nat.not_even_iff_odd.mpr ⟨q, hq⟩
      have hb : b = a := by omega
      have hm2 : (m + 1 + 1) / 2 = b + 1 := by omega
      clear_value a b
      rw [ite_eq_left_iff.mpr (fun hn ↦ absurd hodd hn), hm2, hb]
      ring

private lemma card_filter_mod_eq_sum_Icc {c s : ℕ} (hc : 2 ≤ c) (a : ℤ)
    (ha_lo : (s : ℤ) + 1 ≤ a) (ha_hi : a - (s : ℤ) < (c : ℤ)) :
    ((indexSet2 s).filter (fun p ↦ ((p.1 + p.2 : ℤ) : ZMod c) = (a : ZMod c))).card =
      ∑ j ∈ Finset.Icc 1 ((a + (s : ℤ)).toNat / c),
        if Even ((s : ℤ) - (a - (j : ℤ) * (c : ℤ))) then s + 1 else s := by
  let S : Finset (ℤ × ℤ) :=
    (indexSet2 s).filter (fun p ↦ ((p.1 + p.2 : ℤ) : ZMod c) = (a : ZMod c))
  let T : Finset ℤ :=
    (Finset.Icc (-(s : ℤ)) s).filter (fun h ↦ (h : ZMod c) = (a : ZMod c))
  have hmaps : ∀ p ∈ S, p.1 + p.2 ∈ T := by
    intro p hp
    rw [Finset.mem_filter, mem_indexSet2_iff] at hp
    have habs : |p.1 + p.2| ≤ (s : ℤ) := le_trans (abs_add_le p.1 p.2) hp.1
    rw [Finset.mem_filter, Finset.mem_Icc]
    exact ⟨abs_le.mp habs, hp.2⟩
  have hpart : S.card = ∑ h ∈ T, (S.filter (fun p ↦ p.1 + p.2 = h)).card :=
    Finset.card_eq_sum_card_fiberwise hmaps
  have hfiber : ∀ h ∈ T,
      (S.filter (fun p ↦ p.1 + p.2 = h)).card =
        if Even ((s : ℤ) - h) then s + 1 else s := by
    intro h hh
    rw [Finset.mem_filter, Finset.mem_Icc] at hh
    have hset : S.filter (fun p ↦ p.1 + p.2 = h) =
        (indexSet2 s).filter (fun p ↦ p.1 + p.2 = h) := by
      ext p
      simp only [S, Finset.mem_filter]
      constructor
      · intro hp
        exact ⟨hp.1.1, hp.2⟩
      · intro hp
        exact ⟨⟨hp.1, by rw [hp.2]; exact hh.2⟩, hp.2⟩
    rw [hset]
    exact card_filter_sum_eq s h (abs_le.mpr hh.1)
  rw [hpart, Finset.sum_congr rfl hfiber]
  symm
  refine Finset.sum_bij (fun j _ ↦ a - (j : ℤ) * (c : ℤ)) ?_ ?_ ?_ ?_
  · intro j hj
    rw [Finset.mem_Icc] at hj
    have hj_mul : j * c ≤ (a + (s : ℤ)).toNat :=
      (Nat.le_div_iff_mul_le (by omega)).mp hj.2
    have hj_z : (j : ℤ) * (c : ℤ) ≤ a + (s : ℤ) := by
      have : ((j * c : ℕ) : ℤ) ≤ (((a + (s : ℤ)).toNat : ℕ) : ℤ) := by exact_mod_cast hj_mul
      have hto : (((a + (s : ℤ)).toNat : ℕ) : ℤ) = a + (s : ℤ) :=
        Int.toNat_of_nonneg (by omega)
      push_cast at this
      omega
    rw [Finset.mem_filter, Finset.mem_Icc]
    refine ⟨⟨by omega, ?_⟩, ?_⟩
    · have : (1 : ℤ) * (c : ℤ) ≤ (j : ℤ) * (c : ℤ) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hj.1) (by omega)
      omega
    · simp [sub_eq_add_neg]
  · intro j₁ _ j₂ _ h12
    have hc_ne : (c : ℤ) ≠ 0 := by omega
    have hj_eq : (j₁ : ℤ) = (j₂ : ℤ) := mul_right_cancel₀ hc_ne (by linarith)
    exact Int.ofNat.inj hj_eq
  · intro h hh
    rw [Finset.mem_filter, Finset.mem_Icc] at hh
    have hdvd : (c : ℤ) ∣ a - h :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd (a - h) c).mp (by
        rw [Int.cast_sub, sub_eq_zero]
        exact hh.2.symm)
    rcases hdvd with ⟨m, hm⟩
    have hm_pos : 1 ≤ m := by
      by_contra hle0
      push Not at hle0
      have : (c : ℤ) * m ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by omega) (by omega)
      omega
    refine ⟨m.toNat, Finset.mem_Icc.mpr ⟨by omega, ?_⟩, ?_⟩
    · apply (Nat.le_div_iff_mul_le (by omega)).mpr
      have hm_nat : ((m.toNat : ℕ) : ℤ) = m := Int.toNat_of_nonneg (by omega)
      have hmul_z : ((m.toNat * c : ℕ) : ℤ) ≤ (((a + (s : ℤ)).toNat : ℕ) : ℤ) := by
        push_cast
        rw [hm_nat, Int.toNat_of_nonneg (by omega)]
        nlinarith [hh.1.1]
      exact_mod_cast hmul_z
    · have hm_nat : ((m.toNat : ℕ) : ℤ) = m := Int.toNat_of_nonneg (by omega)
      rw [hm_nat]
      linarith
  · intro _ _
    rfl

/-- **Fiber-sum inequality (`\label{lambda i}`, `main.tex:388-395`)**:
If `ZMod c × ZMod (c * k)` is $s$-regular (`c ≥ 2`, `k ≥ 1`, `s ≥ 1`), then for every residue
`i : ZMod c`, at least `c * k` pairs `(λ₁, λ₂) ∈ indexSet2 s` satisfy `λ₁ + λ₂ ≡ i (mod c)`. -/
theorem card_le_filter_sum_eq_of_isSRegular {c k s : ℕ} (hc : 2 ≤ c) (hk : 1 ≤ k)
    (_hs : 1 ≤ s) (hreg : IsSRegular c k s) (i : ZMod c) :
    c * k ≤ ((indexSet2 s).filter (fun p ↦ ((p.1 + p.2 : ℤ) : ZMod c) = i)).card := by
  have hck_pos : 0 < c * k := Nat.mul_pos (by omega) (by omega)
  have : NeZero (c * k) := ⟨Nat.ne_of_gt hck_pos⟩
  rcases hreg with ⟨u, v, huv⟩
  rw [isSpanningSet_pair_iff] at huv
  let F := (indexSet2 s).filter (fun p ↦ ((p.1 + p.2 : ℤ) : ZMod c) = i)
  let φ : F → ZMod (c * k) := fun p ↦ p.1.1 • u + p.1.2 • v
  have hsurj : Function.Surjective φ := by
    intro y
    rcases huv (i, y) with ⟨l₁, l₂, hl, hxy⟩
    have hfst : ((l₁ + l₂ : ℤ) : ZMod c) = i := by
      have h1 := congrArg Prod.fst hxy
      simpa [zsmul_eq_mul] using h1
    have hsnd : l₁ • u + l₂ • v = y := congrArg Prod.snd hxy
    have hmem : (l₁, l₂) ∈ F :=
      Finset.mem_filter.mpr ⟨mem_indexSet2_iff.mpr hl, hfst⟩
    exact ⟨⟨(l₁, l₂), hmem⟩, hsnd⟩
  simpa [F] using Fintype.card_le_of_surjective φ hsurj

/-- Scaled fiber-sum inequality `c * (c * k) ≤ c * N(i)` (`\label{lambda i}`,
`main.tex:393-395`). -/
theorem mul_card_le_filter_sum_eq_of_isSRegular {c k s : ℕ} (hc : 2 ≤ c) (hk : 1 ≤ k)
    (hs : 1 ≤ s) (hreg : IsSRegular c k s) (i : ZMod c) :
    c * (c * k) ≤ c * ((indexSet2 s).filter (fun p ↦ ((p.1 + p.2 : ℤ) : ZMod c) = i)).card :=
  Nat.mul_le_mul_left c (card_le_filter_sum_eq_of_isSRegular hc hk hs hreg i)

/-- **Theorem 3.2(1)** (`\label{thm on s-regular max order by type}`, `main.tex:373`):
If `c ≥ 2` is even and `ZMod c × ZMod (c * k)` is $s$-regular (`k, s ≥ 1`), then
`c * (c * k) ≤ 2 * s ^ 2`, and equality implies `c ∣ s`. -/
theorem card_le_of_isSRegular_even {c k s : ℕ} (hc : 2 ≤ c) (hc_even : Even c)
    (hk : 1 ≤ k) (hs : 1 ≤ s) (hreg : IsSRegular c k s) :
    c * (c * k) ≤ 2 * s ^ 2 ∧ (c * (c * k) = 2 * s ^ 2 → c ∣ s) := by
  have hfiber := mul_card_le_filter_sum_eq_of_isSRegular hc hk hs hreg (((s : ℤ) + 1 : ℤ) : ZMod c)
  have hcount :
      ((indexSet2 s).filter
        (fun p ↦ ((p.1 + p.2 : ℤ) : ZMod c) = (((s : ℤ) + 1 : ℤ) : ZMod c))).card =
          ((2 * s + 1) / c) * s := by
    have h1 := card_filter_mod_eq_sum_Icc (s := s) hc ((s : ℤ) + 1) (by omega)
      (by
        have : (2 : ℤ) ≤ (c : ℤ) := by exact_mod_cast hc
        omega)
    have htoNat : ((s : ℤ) + 1 + (s : ℤ)).toNat = 2 * s + 1 := by omega
    rw [htoNat] at h1
    rw [h1]
    have hterm :
        ∀ j ∈ Finset.Icc 1 ((2 * s + 1) / c),
          (if Even ((s : ℤ) - ((s : ℤ) + 1 - (j : ℤ) * (c : ℤ))) then s + 1 else s) = s := by
      intro j _
      apply ite_eq_right_iff.mpr
      rcases hc_even with ⟨m, rfl⟩
      intro hev
      rcases hev with ⟨d, hd⟩
      push_cast at hd
      set jm := (j : ℤ) * (m : ℤ)
      have hlin : 2 * jm - 1 = d + d := by
        calc
          2 * jm - 1 = (s : ℤ) - ((s : ℤ) + 1 - (j : ℤ) * ((m : ℤ) + (m : ℤ))) := by
            dsimp [jm]
            ring
          _ = d + d := hd
      clear_value jm
      omega
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Nat.card_Icc]
    simp
  rw [hcount] at hfiber
  set q := s / c
  set r := s % c
  have hqr : c * q + r = s := Nat.div_add_mod s c
  have hr_lt : r < c := Nat.mod_lt s (by omega)
  have hr_dvd : r = 0 → c ∣ s := fun hr0 ↦ ⟨q, by omega⟩
  clear_value q r
  rcases hc_even with ⟨m, rfl⟩
  have hdiv_cases :
      (2 * s + 1) / (m + m) = if r < m then 2 * q else 2 * q + 1 := by
    split_ifs with hrm
    · have h1 : 2 * s + 1 = (m + m) * (2 * q) + (2 * r + 1) := by
        calc
          2 * s + 1 = 2 * ((m + m) * q + r) + 1 := by rw [← hqr]
          _ = (m + m) * (2 * q) + (2 * r + 1) := by ring
      rw [h1, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega), add_zero]
    · have h1 : 2 * s + 1 = (m + m) * (2 * q + 1) + (2 * r + 1 - (m + m)) := by
        have h2 : 2 * s + 1 = (m + m) * (2 * q) + (2 * r + 1) := by
          calc
            2 * s + 1 = 2 * ((m + m) * q + r) + 1 := by rw [← hqr]
            _ = (m + m) * (2 * q) + (2 * r + 1) := by ring
        have hm_le : m + m ≤ 2 * r + 1 := by omega
        calc
          2 * s + 1 = (m + m) * (2 * q) + (2 * r + 1) := h2
          _ = (m + m) * (2 * q + 1) + (2 * r + 1 - (m + m)) := by
            zify [hm_le]
            ring
      rw [h1, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega), add_zero]
  have hmul_le : (m + m) * ((2 * s + 1) / (m + m)) ≤ 2 * s := by
    rw [hdiv_cases]
    split_ifs with hrm
    · calc
        (m + m) * (2 * q) = 2 * ((m + m) * q) := by ring
        _ ≤ 2 * s := by omega
    · have hm_le : m ≤ r := by omega
      calc
        (m + m) * (2 * q + 1) = 2 * ((m + m) * q + m) := by ring
        _ ≤ 2 * ((m + m) * q + r) := by omega
        _ = 2 * s := by rw [hqr]
  have hle : (m + m) * ((m + m) * k) ≤ 2 * s ^ 2 := by
    have hstep : (m + m) * ((2 * s + 1) / (m + m)) * s ≤ 2 * s * s :=
      Nat.mul_le_mul_right s hmul_le
    nlinarith
  refine ⟨hle, fun heq ↦ ?_⟩
  have heq_mul : (m + m) * ((2 * s + 1) / (m + m)) = 2 * s := by
    have hge : 2 * s ^ 2 ≤ (m + m) * ((2 * s + 1) / (m + m)) * s := by
      linarith [hfiber]
    have hle' : (m + m) * ((2 * s + 1) / (m + m)) * s ≤ 2 * s * s :=
      Nat.mul_le_mul_right s hmul_le
    nlinarith
  rw [hdiv_cases] at heq_mul
  split_ifs at heq_mul with hrm
  · have h2q : 2 * ((m + m) * q) = 2 * s := by linarith
    exact hr_dvd (by omega)
  · exfalso
    have hrm_eq : r = m := by
      have h1 : 2 * ((m + m) * q + m) = 2 * ((m + m) * q + r) := by linarith
      omega
    have hs_eq : s = m * (2 * q + 1) := by
      calc
        s = (m + m) * q + r := hqr.symm
        _ = (m + m) * q + m := by rw [hrm_eq]
        _ = m * (2 * q + 1) := by ring
    have h2s2 : 2 * s ^ 2 = m ^ 2 * (2 * (2 * q + 1) ^ 2) := by
      rw [hs_eq]
      ring
    have hdvd_4 : m ^ 2 * 4 ∣ m ^ 2 * (2 * (2 * q + 1) ^ 2) := by
      refine ⟨k, ?_⟩
      calc
        m ^ 2 * (2 * (2 * q + 1) ^ 2) = 2 * s ^ 2 := h2s2.symm
        _ = (m + m) * ((m + m) * k) := heq.symm
        _ = m ^ 2 * 4 * k := by ring
    have hm_pos : 0 < m ^ 2 := by nlinarith
    have h4 : 4 ∣ 2 * (2 * q + 1) ^ 2 := (Nat.mul_dvd_mul_iff_left hm_pos).mp hdvd_4
    rcases h4 with ⟨t, ht⟩
    set p := q * (q + 1)
    have hsq : 2 * (2 * q + 1) ^ 2 = 8 * p + 2 := by
      dsimp [p]
      ring
    clear_value p
    omega

private lemma odd_mid_arith (m q s : ℕ) (h2s1 : 2 * s + 1 = (2 * m + 1) * (2 * q + 1)) :
    (2 * m + 1) ^ 2 * (2 * q * (q + 1)) =
      2 * s ^ 2 + 2 * s - ((2 * m + 1) ^ 2 - 1) / 2 := by
  have hs_eq : s = 2 * m * q + m + q := by
    set mq := m * q
    have h1 : 2 * s + 1 = 4 * mq + 2 * m + 2 * q + 1 := by
      calc
        2 * s + 1 = (2 * m + 1) * (2 * q + 1) := h2s1
        _ = 4 * (m * q) + 2 * m + 2 * q + 1 := by ring
    have h2 : 2 * m * q + m + q = 2 * mq + m + q := by
      dsimp [mq]
      ring
    clear_value mq
    omega
  have hhalf : ((2 * m + 1) ^ 2 - 1) / 2 = 2 * m * (m + 1) := by
    have hsq : (2 * m + 1) ^ 2 - 1 = 2 * (2 * m * (m + 1)) := by
      zify [show 1 ≤ (2 * m + 1) ^ 2 by nlinarith]
      ring
    rw [hsq, Nat.mul_div_cancel_left _ (by omega)]
  rw [hhalf]
  have hle : 2 * m * (m + 1) ≤ 2 * s ^ 2 + 2 * s := by
    have hm_le : m ≤ 2 * m * q + m + q := by
      have : m ≤ 2 * m * q + m := Nat.le_add_left m (2 * m * q)
      exact le_trans this (Nat.le_add_right _ q)
    rw [hs_eq]
    nlinarith
  zify [hle]
  have hs_z : (s : ℤ) = 2 * (m : ℤ) * (q : ℤ) + (m : ℤ) + (q : ℤ) := by exact_mod_cast hs_eq
  rw [hs_z]
  ring

private lemma odd_case_last {c k s : ℕ} (hc : 2 ≤ c) (hc_odd : Odd c) (hk : 1 ≤ k) (hs : 1 ≤ s)
    (hreg : IsSRegular c k s) (hr_last : s % c = c - 1) :
    if c = 3 then c * (c * k) ≤ 2 * s ^ 2 + 1 else c * (c * k) < 2 * s ^ 2 := by
  have hc3 : 3 ≤ c := by
    rcases hc_odd with ⟨m, rfl⟩
    omega
  set q := s / c
  have hdiv_mod : c * q + s % c = s := Nat.div_add_mod s c
  clear_value q
  have hqs : c * q + (c - 1) = s := by omega
  have hfiber := mul_card_le_filter_sum_eq_of_isSRegular hc hk hs hreg (((s : ℤ) + 1 : ℤ) : ZMod c)
  have hcount :
      ((indexSet2 s).filter
        (fun p ↦ ((p.1 + p.2 : ℤ) : ZMod c) = (((s : ℤ) + 1 : ℤ) : ZMod c))).card =
          ((2 * s + 1) / c + 1) / 2 * (s + 1) + ((2 * s + 1) / c) / 2 * s := by
    have h1 := card_filter_mod_eq_sum_Icc (s := s) hc ((s : ℤ) + 1) (by omega)
      (by
        have : (2 : ℤ) ≤ (c : ℤ) := by exact_mod_cast hc
        omega)
    have htoNat : ((s : ℤ) + 1 + (s : ℤ)).toNat = 2 * s + 1 := by omega
    rw [htoNat] at h1
    rw [h1]
    have hterm :
        ∀ j ∈ Finset.Icc 1 ((2 * s + 1) / c),
          (if Even ((s : ℤ) - ((s : ℤ) + 1 - (j : ℤ) * (c : ℤ))) then s + 1 else s) =
            if ¬ Even j then s + 1 else s := by
      intro j _
      split_ifs with hev1 hev2 hev2
      · exfalso
        rcases hc_odd with ⟨m, hm⟩
        rcases hev1 with ⟨d, hd⟩
        rcases hev2 with ⟨n, hn⟩
        have hm' : (c : ℤ) = 2 * (m : ℤ) + 1 := by exact_mod_cast hm
        have hn' : (j : ℤ) = (n : ℤ) + (n : ℤ) := by exact_mod_cast hn
        set nm := (n : ℤ) * (m : ℤ)
        have hlin : 4 * nm + 2 * (n : ℤ) - 1 = d + d := by
          calc
            4 * nm + 2 * (n : ℤ) - 1 = (s : ℤ) - ((s : ℤ) + 1 - (j : ℤ) * (c : ℤ)) := by
              dsimp [nm]
              rw [hm', hn']
              ring
            _ = d + d := hd
        clear_value nm
        omega
      · rfl
      · rfl
      · exfalso
        apply hev1
        rcases hc_odd with ⟨m, hm⟩
        rcases Nat.not_even_iff_odd.mp hev2 with ⟨n, hn⟩
        refine ⟨(n : ℤ) * (2 * (m : ℤ) + 1) + (m : ℤ), ?_⟩
        have hm' : (c : ℤ) = 2 * (m : ℤ) + 1 := by exact_mod_cast hm
        have hn' : (j : ℤ) = 2 * (n : ℤ) + 1 := by exact_mod_cast hn
        rw [hm', hn']
        ring
    rw [Finset.sum_congr rfl hterm, sum_Icc_one_not_parity]
  have hdiv : (2 * s + 1) / c = 2 * q + 1 := by
    have h1 : 2 * s + 1 = c * (2 * q + 1) + (c - 1) := by
      calc
        2 * s + 1 = 2 * (c * q + (c - 1)) + 1 := by rw [← hqs]
        _ = c * (2 * q + 1) + (c - 1) := by
          zify [show 1 ≤ c by omega]
          ring
    rw [h1, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega), add_zero]
  rw [hcount, hdiv] at hfiber
  have hq_even : (2 * q + 1) / 2 = q := by omega
  have hq_odd : (2 * q + 1 + 1) / 2 = q + 1 := by omega
  rw [hq_even, hq_odd] at hfiber
  have hcs1 : c * (q + 1) = s + 1 := by
    calc
      c * (q + 1) = c * q + (c - 1) + 1 := by
        zify [show 1 ≤ c by omega]
        ring
      _ = s + 1 := by rw [hqs]
  have hcs0 : c * q + c = s + 1 := by
    calc
      c * q + c = c * q + (c - 1) + 1 := by
        zify [show 1 ≤ c by omega]
        ring
      _ = s + 1 := by rw [hqs]
  have hbound : c * ((q + 1) * (s + 1) + q * s) + (c - 3) * s = 2 * s ^ 2 + 1 := by
    zify [show 3 ≤ c by omega]
    have hcs1' : (c : ℤ) * ((q : ℤ) + 1) = (s : ℤ) + 1 := by exact_mod_cast hcs1
    have hcs0' : (c : ℤ) * (q : ℤ) = (s : ℤ) + 1 - (c : ℤ) := by
      have : (c : ℤ) * (q : ℤ) + (c : ℤ) = (s : ℤ) + 1 := by exact_mod_cast hcs0
      linarith
    calc
      (c : ℤ) * (((q : ℤ) + 1) * ((s : ℤ) + 1) + (q : ℤ) * (s : ℤ)) +
          ((c : ℤ) - 3) * (s : ℤ)
          = ((c : ℤ) * ((q : ℤ) + 1)) * ((s : ℤ) + 1) + ((c : ℤ) * (q : ℤ)) * (s : ℤ) +
              ((c : ℤ) - 3) * (s : ℤ) := by ring
      _ = ((s : ℤ) + 1) * ((s : ℤ) + 1) + ((s : ℤ) + 1 - (c : ℤ)) * (s : ℤ) +
            ((c : ℤ) - 3) * (s : ℤ) := by rw [hcs1', hcs0']
      _ = 2 * (s : ℤ) ^ 2 + 1 := by ring
  split_ifs with hc_eq3
  · subst hc_eq3
    simp only [Nat.sub_self, zero_mul, add_zero] at hbound
    linarith
  · have hc5 : 5 ≤ c := by
      rcases hc_odd with ⟨m, rfl⟩
      omega
    have hsub_ge : 2 ≤ (c - 3) * s := by
      have h2 : 2 ≤ c - 3 := by omega
      nlinarith
    linarith

private lemma odd_case_small {c k s : ℕ} (hc : 2 ≤ c) (hc_odd : Odd c) (hk : 1 ≤ k) (hs : 1 ≤ s)
    (hreg : IsSRegular c k s) (hr_small : s % c ≤ (c - 3) / 2) :
    if c ∣ s then c * (c * k) ≤ 2 * s ^ 2 + s else c * (c * k) < 2 * s ^ 2 := by
  have hc3 : 3 ≤ c := by
    rcases hc_odd with ⟨m, rfl⟩
    omega
  set q := s / c
  set r := s % c
  have hqr : c * q + r = s := Nat.div_add_mod s c
  have hr_dvd : c ∣ s ↔ r = 0 := Nat.dvd_iff_mod_eq_zero
  clear_value q r
  have hfiber := mul_card_le_filter_sum_eq_of_isSRegular hc hk hs hreg (((s : ℤ) + 2 : ℤ) : ZMod c)
  have hcount :
      ((indexSet2 s).filter
        (fun p ↦ ((p.1 + p.2 : ℤ) : ZMod c) = (((s : ℤ) + 2 : ℤ) : ZMod c))).card =
          ((2 * s + 2) / c) / 2 * (s + 1) + ((2 * s + 2) / c + 1) / 2 * s := by
    have h1 := card_filter_mod_eq_sum_Icc (s := s) hc ((s : ℤ) + 2) (by omega)
      (by
        have : (3 : ℤ) ≤ (c : ℤ) := by exact_mod_cast hc3
        omega)
    have htoNat : ((s : ℤ) + 2 + (s : ℤ)).toNat = 2 * s + 2 := by omega
    rw [htoNat] at h1
    rw [h1]
    have hterm :
        ∀ j ∈ Finset.Icc 1 ((2 * s + 2) / c),
          (if Even ((s : ℤ) - ((s : ℤ) + 2 - (j : ℤ) * (c : ℤ))) then s + 1 else s) =
            if Even j then s + 1 else s := by
      intro j _
      split_ifs with hev1 hev2 hev2
      · rfl
      · exfalso
        rcases hc_odd with ⟨m, hm⟩
        rcases hev1 with ⟨d, hd⟩
        rcases Nat.not_even_iff_odd.mp hev2 with ⟨n, hn⟩
        have hm' : (c : ℤ) = 2 * (m : ℤ) + 1 := by exact_mod_cast hm
        have hn' : (j : ℤ) = 2 * (n : ℤ) + 1 := by exact_mod_cast hn
        set nm := (n : ℤ) * (m : ℤ)
        have hlin : 4 * nm + 2 * (n : ℤ) + 2 * (m : ℤ) - 1 = d + d := by
          calc
            4 * nm + 2 * (n : ℤ) + 2 * (m : ℤ) - 1 =
                (s : ℤ) - ((s : ℤ) + 2 - (j : ℤ) * (c : ℤ)) := by
              dsimp [nm]
              rw [hm', hn']
              ring
            _ = d + d := hd
        clear_value nm
        omega
      · exfalso
        apply hev1
        rcases hc_odd with ⟨m, hm⟩
        rcases hev2 with ⟨n, hn⟩
        refine ⟨(n : ℤ) * (2 * (m : ℤ) + 1) - 1, ?_⟩
        have hm' : (c : ℤ) = 2 * (m : ℤ) + 1 := by exact_mod_cast hm
        have hn' : (j : ℤ) = 2 * (n : ℤ) := by
          have : (j : ℤ) = (n : ℤ) + (n : ℤ) := by exact_mod_cast hn
          linarith
        rw [hm', hn']
        ring
      · rfl
    rw [Finset.sum_congr rfl hterm, sum_Icc_one_parity]
  have hdiv : (2 * s + 2) / c = 2 * q := by
    have h1 : 2 * s + 2 = c * (2 * q) + (2 * r + 2) := by
      calc
        2 * s + 2 = 2 * (c * q + r) + 2 := by rw [← hqr]
        _ = c * (2 * q) + (2 * r + 2) := by ring
    rw [h1, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega), add_zero]
  rw [hcount, hdiv] at hfiber
  have hq_even : (2 * q) / 2 = q := by omega
  have hq_odd : (2 * q + 1) / 2 = q := by omega
  rw [hq_even, hq_odd] at hfiber
  have hbound : c * (q * (s + 1) + q * s) = (s - r) * (2 * s + 1) := by
    have hcq : c * q = s - r := by omega
    calc
      c * (q * (s + 1) + q * s) = (c * q) * (2 * s + 1) := by ring
      _ = (s - r) * (2 * s + 1) := by rw [hcq]
  rw [hbound] at hfiber
  split_ifs with hdvd
  · have hr0 : r = 0 := hr_dvd.mp hdvd
    rw [hr0, Nat.sub_zero] at hfiber
    have h2s : s * (2 * s + 1) = 2 * s ^ 2 + s := by ring
    linarith
  · have hr1 : 1 ≤ r := by
      have : r ≠ 0 := fun h ↦ hdvd (hr_dvd.mpr h)
      omega
    have hle1 : (s - r) * (2 * s + 1) ≤ (s - 1) * (2 * s + 1) :=
      Nat.mul_le_mul_right (2 * s + 1) (by omega)
    have hlt1 : (s - 1) * (2 * s + 1) < 2 * s ^ 2 := by
      zify [show 1 ≤ s by omega]
      nlinarith
    exact lt_of_le_of_lt hfiber (lt_of_le_of_lt hle1 hlt1)

private lemma odd_case_upper {c k s : ℕ} (hc : 2 ≤ c) (hc_odd : Odd c) (hk : 1 ≤ k) (hs : 1 ≤ s)
    (hreg : IsSRegular c k s) (hr_lo : (c - 1) / 2 ≤ s % c) (hr_hi : s % c ≤ c - 2) :
    if s % c = (c - 1) / 2 then c * (c * k) ≤ 2 * s ^ 2 + 2 * s - (c ^ 2 - 1) / 2
    else c * (c * k) < 2 * s ^ 2 := by
  have hc3 : 3 ≤ c := by
    rcases hc_odd with ⟨m, rfl⟩
    omega
  set q := s / c
  set r := s % c
  have hqr : c * q + r = s := Nat.div_add_mod s c
  change if r = (c - 1) / 2 then c * (c * k) ≤ 2 * s ^ 2 + 2 * s - (c ^ 2 - 1) / 2
    else c * (c * k) < 2 * s ^ 2
  clear_value q r
  have hfiber := mul_card_le_filter_sum_eq_of_isSRegular hc hk hs hreg (((s : ℤ) + 2 : ℤ) : ZMod c)
  have hcount :
      ((indexSet2 s).filter
        (fun p ↦ ((p.1 + p.2 : ℤ) : ZMod c) = (((s : ℤ) + 2 : ℤ) : ZMod c))).card =
          ((2 * s + 2) / c) / 2 * (s + 1) + ((2 * s + 2) / c + 1) / 2 * s := by
    have h1 := card_filter_mod_eq_sum_Icc (s := s) hc ((s : ℤ) + 2) (by omega)
      (by
        have : (3 : ℤ) ≤ (c : ℤ) := by exact_mod_cast hc3
        omega)
    have htoNat : ((s : ℤ) + 2 + (s : ℤ)).toNat = 2 * s + 2 := by omega
    rw [htoNat] at h1
    rw [h1]
    have hterm :
        ∀ j ∈ Finset.Icc 1 ((2 * s + 2) / c),
          (if Even ((s : ℤ) - ((s : ℤ) + 2 - (j : ℤ) * (c : ℤ))) then s + 1 else s) =
            if Even j then s + 1 else s := by
      intro j _
      split_ifs with hev1 hev2 hev2
      · rfl
      · exfalso
        rcases hc_odd with ⟨m, hm⟩
        rcases hev1 with ⟨d, hd⟩
        rcases Nat.not_even_iff_odd.mp hev2 with ⟨n, hn⟩
        have hm' : (c : ℤ) = 2 * (m : ℤ) + 1 := by exact_mod_cast hm
        have hn' : (j : ℤ) = 2 * (n : ℤ) + 1 := by exact_mod_cast hn
        set nm := (n : ℤ) * (m : ℤ)
        have hlin : 4 * nm + 2 * (n : ℤ) + 2 * (m : ℤ) - 1 = d + d := by
          calc
            4 * nm + 2 * (n : ℤ) + 2 * (m : ℤ) - 1 =
                (s : ℤ) - ((s : ℤ) + 2 - (j : ℤ) * (c : ℤ)) := by
              dsimp [nm]
              rw [hm', hn']
              ring
            _ = d + d := hd
        clear_value nm
        omega
      · exfalso
        apply hev1
        rcases hc_odd with ⟨m, hm⟩
        rcases hev2 with ⟨n, hn⟩
        refine ⟨(n : ℤ) * (2 * (m : ℤ) + 1) - 1, ?_⟩
        have hm' : (c : ℤ) = 2 * (m : ℤ) + 1 := by exact_mod_cast hm
        have hn' : (j : ℤ) = 2 * (n : ℤ) := by
          have : (j : ℤ) = (n : ℤ) + (n : ℤ) := by exact_mod_cast hn
          linarith
        rw [hm', hn']
        ring
      · rfl
    rw [Finset.sum_congr rfl hterm, sum_Icc_one_parity]
  have hdiv : (2 * s + 2) / c = 2 * q + 1 := by
    have h1 : 2 * s + 2 = c * (2 * q + 1) + (2 * r + 2 - c) := by
      have h2 : 2 * s + 2 = c * (2 * q) + (2 * r + 2) := by
        calc
          2 * s + 2 = 2 * (c * q + r) + 2 := by rw [← hqr]
          _ = c * (2 * q) + (2 * r + 2) := by ring
      have hc_le : c ≤ 2 * r + 2 := by omega
      calc
        2 * s + 2 = c * (2 * q) + (2 * r + 2) := h2
        _ = c * (2 * q + 1) + (2 * r + 2 - c) := by
          zify [hc_le]
          ring
    rw [h1, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega), add_zero]
  rw [hcount, hdiv] at hfiber
  have hq_even : (2 * q + 1) / 2 = q := by omega
  have hq_odd : (2 * q + 1 + 1) / 2 = q + 1 := by omega
  rw [hq_even, hq_odd] at hfiber
  have hbound : c * (q * (s + 1) + (q + 1) * s) = (s - r) * (2 * s + 1) + c * s := by
    have hcq : c * q = s - r := by omega
    calc
      c * (q * (s + 1) + (q + 1) * s) = (c * q) * (2 * s + 1) + c * s := by ring
      _ = (s - r) * (2 * s + 1) + c * s := by rw [hcq]
  rw [hbound] at hfiber
  split_ifs with hmid
  · rcases hc_odd with ⟨m, rfl⟩
    have hr_m : r = m := by omega
    have h2s1 : 2 * s + 1 = (2 * m + 1) * (2 * q + 1) := by
      calc
        2 * s + 1 = 2 * ((2 * m + 1) * q + r) + 1 := by rw [← hqr]
        _ = 2 * ((2 * m + 1) * q + m) + 1 := by rw [hr_m]
        _ = (2 * m + 1) * (2 * q + 1) := by ring
    have hval : (s - r) * (2 * s + 1) + (2 * m + 1) * s =
        (2 * m + 1) * ((2 * m + 1) * (2 * q * (q + 1)) + m) := by
      zify [show r ≤ s by omega]
      have hsr : (s : ℤ) - (r : ℤ) = (2 * (m : ℤ) + 1) * (q : ℤ) := by
        have hqr' : ((2 * m + 1 : ℕ) : ℤ) * (q : ℤ) + (r : ℤ) = (s : ℤ) := by exact_mod_cast hqr
        push_cast at hqr'
        linarith
      have h2s1' : 2 * (s : ℤ) + 1 = (2 * (m : ℤ) + 1) * (2 * (q : ℤ) + 1) := by
        exact_mod_cast h2s1
      calc
        ((s : ℤ) - (r : ℤ)) * (2 * (s : ℤ) + 1) + (2 * (m : ℤ) + 1) * (s : ℤ)
            = ((2 * (m : ℤ) + 1) * (q : ℤ)) *
                ((2 * (m : ℤ) + 1) * (2 * (q : ℤ) + 1)) +
              (2 * (m : ℤ) + 1) * (s : ℤ) := by
          rw [hsr, h2s1']
        _ = (2 * (m : ℤ) + 1) * ((2 * (m : ℤ) + 1) * (2 * (q : ℤ) * ((q : ℤ) + 1)) +
              (m : ℤ)) := by
          nlinarith
    rw [hval] at hfiber
    have hc_pos : 0 < 2 * m + 1 := by omega
    have hstep1 : (2 * m + 1) * k ≤ (2 * m + 1) * (2 * q * (q + 1)) + m :=
      Nat.le_of_mul_le_mul_left hfiber hc_pos
    have hstep2 : k ≤ 2 * q * (q + 1) := by
      have hdiv1 := Nat.div_le_div_right hstep1 (c := 2 * m + 1)
      rw [Nat.mul_div_cancel_left _ hc_pos, Nat.mul_add_div hc_pos,
        Nat.div_eq_of_lt (by omega), add_zero] at hdiv1
      exact hdiv1
    calc
      (2 * m + 1) * ((2 * m + 1) * k)
          = (2 * m + 1) ^ 2 * k := by ring
      _ ≤ (2 * m + 1) ^ 2 * (2 * q * (q + 1)) :=
            Nat.mul_le_mul_left ((2 * m + 1) ^ 2) hstep2
      _ = 2 * s ^ 2 + 2 * s - ((2 * m + 1) ^ 2 - 1) / 2 := odd_mid_arith m q s h2s1
  · have hr_ge : (c + 1) / 2 ≤ r := by omega
    have hle1 : (s - r) * (2 * s + 1) + c * s ≤
        (s - (c + 1) / 2) * (2 * s + 1) + c * s := by
      gcongr
    have hlt1 : (s - (c + 1) / 2) * (2 * s + 1) + c * s < 2 * s ^ 2 := by
      have hhalf_nat : 2 * ((c + 1) / 2) = c + 1 := by
        rcases hc_odd with ⟨m, rfl⟩
        omega
      zify [show (c + 1) / 2 ≤ s by omega]
      have hhalf : 2 * (((c + 1) / 2 : ℕ) : ℤ) = (c : ℤ) + 1 := by exact_mod_cast hhalf_nat
      nlinarith [sq (2 * (s : ℤ) - (c : ℤ))]
    exact lt_of_le_of_lt hfiber (lt_of_le_of_lt hle1 hlt1)

/-- **Theorem 3.2(2)** (`\label{thm on s-regular max order by type}`, `main.tex:374-380`):
If `c ≥ 2` is odd and `ZMod c × ZMod (c * k)` is $s$-regular (`k, s ≥ 1`), then `c * (c * k)`
satisfies the sharp upper bound corresponding to the residue of `s` modulo `c`. -/
theorem card_le_of_isSRegular_odd {c k s : ℕ} (hc : 2 ≤ c) (hc_odd : Odd c)
    (hk : 1 ≤ k) (hs : 1 ≤ s) (hreg : IsSRegular c k s) :
    if c ∣ s then c * (c * k) ≤ 2 * s ^ 2 + s
    else if s % c = (c - 1) / 2 then c * (c * k) ≤ 2 * s ^ 2 + 2 * s - (c ^ 2 - 1) / 2
    else if c = 3 ∧ s % 3 = 2 then c * (c * k) ≤ 2 * s ^ 2 + 1
    else c * (c * k) < 2 * s ^ 2 := by
  have hc3 : 3 ≤ c := by
    rcases hc_odd with ⟨m, rfl⟩
    omega
  have hr_lt : s % c < c := Nat.mod_lt s (by omega)
  by_cases hr_last : s % c = c - 1
  · have h := odd_case_last hc hc_odd hk hs hreg hr_last
    have hndvd : ¬ c ∣ s := by
      rw [Nat.dvd_iff_mod_eq_zero]
      omega
    have hnmid : ¬ s % c = (c - 1) / 2 := by omega
    rw [ite_eq_right_iff.mpr (fun hd ↦ absurd hd hndvd),
      ite_eq_right_iff.mpr (fun hm ↦ absurd hm hnmid)]
    by_cases hc_eq3 : c = 3
    · subst hc_eq3
      have h1 : (if (3 : ℕ) = 3 then 3 * (3 * k) ≤ 2 * s ^ 2 + 1
          else 3 * (3 * k) < 2 * s ^ 2) ↔ 3 * (3 * k) ≤ 2 * s ^ 2 + 1 := by simp
      rw [h1] at h
      rw [ite_eq_left_iff.mpr (fun hne ↦ absurd ⟨rfl, hr_last⟩ hne)]
      exact h
    · rw [ite_eq_right_iff.mpr (fun h3 ↦ absurd h3 hc_eq3)] at h
      rw [ite_eq_right_iff.mpr (fun ⟨h3, _⟩ ↦ absurd h3 hc_eq3)]
      exact h
  · by_cases hr_small : s % c ≤ (c - 3) / 2
    · have h := odd_case_small hc hc_odd hk hs hreg hr_small
      have hnmid : ¬ s % c = (c - 1) / 2 := by omega
      have hnc3 : ¬ (c = 3 ∧ s % 3 = 2) := by
        rintro ⟨rfl, _⟩
        omega
      rw [ite_eq_right_iff.mpr (fun hm ↦ absurd hm hnmid),
        ite_eq_right_iff.mpr (fun h3 ↦ absurd h3 hnc3)]
      exact h
    · have h := odd_case_upper hc hc_odd hk hs hreg (by omega) (by omega)
      have hndvd : ¬ c ∣ s := by
        rw [Nat.dvd_iff_mod_eq_zero]
        omega
      have hnc3 : ¬ (c = 3 ∧ s % 3 = 2) := by
        rintro ⟨rfl, _⟩
        omega
      rw [ite_eq_right_iff.mpr (fun hd ↦ absurd hd hndvd),
        ite_eq_right_iff.mpr (fun h3 ↦ absurd h3 hnc3)]
      exact h

/-- **Theorem 1.8** (`main.tex:183-192`):
Summary upper bounds on `|ZMod c × ZMod (c * k)| = c * (c * k)` for an $s$-regular group
(`c ≥ 2`, `k ≥ 1`, `s ≥ 1`). -/
theorem isSRegular_order_cases {c k s : ℕ} (hc : 2 ≤ c) (hk : 1 ≤ k) (hs : 1 ≤ s)
    (hreg : IsSRegular c k s) :
    (c = 3 → 3 ∣ s + 1 → c * (c * k) ≤ 2 * s ^ 2 + 1) ∧
    (Odd c → c ∣ s → c * (c * k) ≤ 2 * s ^ 2 + s) ∧
    (Odd c → c ∣ 2 * s + 1 → c * (c * k) ≤ 2 * s ^ 2 + 2 * s - (c ^ 2 - 1) / 2) ∧
    (¬ (c = 3 ∧ 3 ∣ s + 1) → ¬ (Odd c ∧ c ∣ s) → ¬ (Odd c ∧ c ∣ 2 * s + 1) →
      c * (c * k) ≤ 2 * s ^ 2) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro rfl hdvd
    have h := card_le_of_isSRegular_odd (by omega) (by decide : Odd 3) hk hs hreg
    have hndvd : ¬ (3 : ℕ) ∣ s := by omega
    have hnmid : ¬ s % 3 = (3 - 1) / 2 := by omega
    have hmod2 : s % 3 = 2 := by omega
    rw [ite_eq_right_iff.mpr (fun hd ↦ absurd hd hndvd)] at h
    rw [ite_eq_right_iff.mpr (fun hm ↦ absurd hm hnmid)] at h
    rw [ite_eq_left_iff.mpr (fun hne ↦ absurd ⟨rfl, hmod2⟩ hne)] at h
    exact h
  · intro hodd hdvd
    have h := card_le_of_isSRegular_odd hc hodd hk hs hreg
    rw [ite_eq_left_iff.mpr (fun hnd ↦ absurd hdvd hnd)] at h
    exact h
  · intro hodd hdvd
    have h := card_le_of_isSRegular_odd hc hodd hk hs hreg
    have hmod : s % c = (c - 1) / 2 := by
      rcases hodd with ⟨m, rfl⟩
      rcases hdvd with ⟨t, ht⟩
      rcases Nat.even_or_odd t with ⟨u, rfl⟩ | ⟨u, rfl⟩
      · exfalso
        have : 2 * s + 1 = 2 * ((2 * m + 1) * u) := by
          calc 2 * s + 1 = (2 * m + 1) * (u + u) := ht
            _ = 2 * ((2 * m + 1) * u) := by ring
        omega
      · have hs_eq : s = (2 * m + 1) * u + m := by
          have : 2 * s + 1 = 2 * ((2 * m + 1) * u + m) + 1 := by
            calc 2 * s + 1 = (2 * m + 1) * (2 * u + 1) := ht
              _ = 2 * ((2 * m + 1) * u + m) + 1 := by ring
          omega
        have hm_lt : m < 2 * m + 1 := by omega
        have hmod_eq : s % (2 * m + 1) = m := by
          rw [hs_eq, Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_right,
            Nat.mod_eq_of_lt hm_lt]
        omega
    have hndvd : ¬ c ∣ s := by
      rw [Nat.dvd_iff_mod_eq_zero]
      rcases hodd with ⟨m, rfl⟩
      omega
    rw [ite_eq_right_iff.mpr (fun hd ↦ absurd hd hndvd)] at h
    rw [ite_eq_left_iff.mpr (fun hnm ↦ absurd hmod hnm)] at h
    exact h
  · intro h1 h2 h3
    rcases Nat.even_or_odd c with hev | hodd
    · exact (card_le_of_isSRegular_even hc hev hk hs hreg).1
    · have h := card_le_of_isSRegular_odd hc hodd hk hs hreg
      have hndvd1 : ¬ c ∣ s := fun hd ↦ h2 ⟨hodd, hd⟩
      have hnmid : ¬ s % c = (c - 1) / 2 := by
        intro hm
        apply h3
        refine ⟨hodd, ?_⟩
        rcases hodd with ⟨m, rfl⟩
        set q := s / (2 * m + 1)
        have hqr : (2 * m + 1) * q + s % (2 * m + 1) = s := Nat.div_add_mod s (2 * m + 1)
        clear_value q
        refine ⟨2 * q + 1, ?_⟩
        have hm' : s % (2 * m + 1) = m := by omega
        calc 2 * s + 1 = 2 * ((2 * m + 1) * q + s % (2 * m + 1)) + 1 := by rw [hqr]
          _ = 2 * ((2 * m + 1) * q + m) + 1 := by rw [hm']
          _ = (2 * m + 1) * (2 * q + 1) := by ring
      have hnc3_mod : ¬ (c = 3 ∧ s % 3 = 2) := by
        rintro ⟨rfl, hm⟩
        exact h1 ⟨rfl, by omega⟩
      rw [ite_eq_right_iff.mpr (fun hd ↦ absurd hd hndvd1)] at h
      rw [ite_eq_right_iff.mpr (fun hm ↦ absurd hm hnmid)] at h
      rw [ite_eq_right_iff.mpr (fun h3m ↦ absurd h3m hnc3_mod)] at h
      exact Nat.le_of_lt h

end FiberAndTypeBounds

/-! ### Theorem 3.3: Maximum Order of an $s$-Regular Group for $s \geq 3$ -/

section MaxOrderThreeLe

/-- **Theorem 3.3 (upper bound)** (`\label{thm on s-regular max order}`, `main.tex:421-425`):
For `s ≥ 3`, `c ≥ 2`, and `k ≥ 1`, every $s$-regular group `ZMod c × ZMod (c * k)` has order
at most `2 * s ^ 2 + 2 * s - 4`. -/
theorem card_le_of_isSRegular_three_le {c k s : ℕ} (hs : 3 ≤ s) (hc : 2 ≤ c)
    (hk : 1 ≤ k) (hreg : IsSRegular c k s) :
    c * (c * k) ≤ 2 * s ^ 2 + 2 * s - 4 := by
  rcases Nat.even_or_odd c with hev | hodd
  · have h := (card_le_of_isSRegular_even hc hev hk (by omega) hreg).1
    have hsub4 : 4 ≤ 2 * s ^ 2 + 2 * s := by nlinarith
    omega
  · have h := card_le_of_isSRegular_odd hc hodd hk (by omega) hreg
    have hc3 : 3 ≤ c := by
      rcases hodd with ⟨m, rfl⟩
      omega
    have hc2 : 4 ≤ (c ^ 2 - 1) / 2 := by
      have : 9 ≤ c ^ 2 := by nlinarith
      omega
    have hs2 : 9 ≤ s ^ 2 := by nlinarith
    have hsub4 : 4 ≤ 2 * s ^ 2 + 2 * s := by nlinarith
    split_ifs at h with hdvd hmid hc3_mod
    · rcases Nat.eq_or_lt_of_le hs with rfl | hs4
      · have hc_le3 : c ≤ 3 := Nat.le_of_dvd (by omega) hdvd
        have hc_eq3 : c = 3 := by omega
        subst hc_eq3
        omega
      · omega
    · exact le_trans h (Nat.sub_le_sub_left hc2 (2 * s ^ 2 + 2 * s))
    · omega
    · omega

/-- **Theorem 3.3 (equality characterization)** (`\label{thm on s-regular max order}`,
`main.tex:421-425`):
For `s ≥ 3`, `c ≥ 2`, and `k ≥ 1`, an $s$-regular group `ZMod c × ZMod (c * k)` attains the
maximum order `2 * s ^ 2 + 2 * s - 4` if and only if `c = 3`, `s % 3 = 1`, and
`3 * k = (2 * s ^ 2 + 2 * s - 4) / 3`. -/
theorem card_eq_max_of_isSRegular_iff {c k s : ℕ} (hs : 3 ≤ s) (hc : 2 ≤ c)
    (hk : 1 ≤ k) (hreg : IsSRegular c k s) :
    c * (c * k) = 2 * s ^ 2 + 2 * s - 4 ↔
      c = 3 ∧ s % 3 = 1 ∧ 3 * k = (2 * s ^ 2 + 2 * s - 4) / 3 := by
  constructor
  · intro heq
    have hsub4 : 4 ≤ 2 * s ^ 2 + 2 * s := by nlinarith
    rcases Nat.even_or_odd c with hev | hodd
    · have h := (card_le_of_isSRegular_even hc hev hk (by omega) hreg).1
      omega
    · have h := card_le_of_isSRegular_odd hc hodd hk (by omega) hreg
      have hc3 : 3 ≤ c := by
        rcases hodd with ⟨m, rfl⟩
        omega
      split_ifs at h with hdvd hmid hc3_mod
      · have hs_le4 : s ≤ 4 := by omega
        rcases Nat.eq_or_lt_of_le hs with rfl | hs4
        · have hc_le3 : c ≤ 3 := Nat.le_of_dvd (by omega) hdvd
          have hc_eq3 : c = 3 := by omega
          subst hc_eq3
          omega
        · have hs_eq4 : s = 4 := by omega
          subst hs_eq4
          rcases hdvd with ⟨t, ht⟩
          rcases hodd with ⟨m, rfl⟩
          rcases t with _ | _ | _ | t
          · omega
          · omega
          · omega
          · nlinarith
      · have hle_sub : (c ^ 2 - 1) / 2 ≤ 2 * s ^ 2 + 2 * s := by
          by_contra hgt
          push Not at hgt
          have hzero : 2 * s ^ 2 + 2 * s - (c ^ 2 - 1) / 2 = 0 :=
            Nat.sub_eq_zero_of_le (Nat.le_of_lt hgt)
          rw [hzero] at h
          omega
        have hle4 : (c ^ 2 - 1) / 2 ≤ 4 := by omega
        have hc_eq3 : c = 3 := by
          by_contra hne3
          have hc5 : 5 ≤ c := by
            rcases hodd with ⟨m, rfl⟩
            omega
          have : 25 ≤ c ^ 2 := by nlinarith
          omega
        subst hc_eq3
        refine ⟨rfl, ?_, ?_⟩
        · simpa using hmid
        · set M := 2 * s ^ 2 + 2 * s - 4
          have hM : 3 * (3 * k) = M := heq
          clear_value M
          omega
      · omega
      · omega
  · rintro ⟨rfl, hs3, hk3⟩
    have hdiv3 : 3 ∣ 2 * s ^ 2 + 2 * s - 4 := by
      set q := s / 3
      have hsq : s = 3 * q + 1 := by omega
      clear_value q
      have h9 : 2 * s ^ 2 + 2 * s - 4 = 3 * (6 * q ^ 2 + 6 * q) := by
        zify [show 4 ≤ 2 * s ^ 2 + 2 * s by nlinarith]
        have hsq' : (s : ℤ) = 3 * (q : ℤ) + 1 := by exact_mod_cast hsq
        rw [hsq']
        ring
      exact ⟨6 * q ^ 2 + 6 * q, h9⟩
    have hmul3 : 3 * ((2 * s ^ 2 + 2 * s - 4) / 3) = 2 * s ^ 2 + 2 * s - 4 :=
      Nat.mul_div_cancel' hdiv3
    omega

private lemma reflection_abs_le (u l₁ l₂ : ℤ) (_hu : 1 ≤ u)
    (hl1_lo : -(3 * (u + 1)) + 1 ≤ l₁) (hl1_hi : l₁ ≤ 3 * (u + 1))
    (hl2_lo : 0 ≤ l₂) (hl2_hi : l₂ ≤ 3 * u - 1)
    (hgt : ¬ (|l₁| + |l₂| ≤ 3 * u + 1)) :
    |l₁ - (if 0 ≤ l₁ then 1 else -1) * (3 * (u + 1))| + |l₂ - 3 * u| ≤ 3 * u + 1 := by
  by_cases hl1_nonneg : 0 ≤ l₁
  · have hε : (if 0 ≤ l₁ then (1 : ℤ) else -1) = 1 :=
      ite_eq_left_iff.mpr (fun h ↦ absurd hl1_nonneg h)
    rw [hε, one_mul, abs_of_nonneg hl1_nonneg, abs_of_nonneg hl2_lo] at *
    rw [abs_of_nonpos (by omega : l₁ - 3 * (u + 1) ≤ 0),
      abs_of_nonpos (by omega : l₂ - 3 * u ≤ 0)]
    omega
  · have hε : (if 0 ≤ l₁ then (1 : ℤ) else -1) = -1 :=
      ite_eq_right_iff.mpr (fun h ↦ absurd h hl1_nonneg)
    rw [hε, neg_mul, sub_neg_eq_add, abs_of_neg (by omega : l₁ < 0), abs_of_nonneg hl2_lo] at *
    rw [abs_of_nonneg (by omega : 0 ≤ l₁ + 1 * (3 * (u + 1))),
      abs_of_nonpos (by omega : l₂ - 3 * u ≤ 0)]
    omega

/-- **Theorem 3.3 (achievability for $s \equiv 1 \pmod 3$)**
(`\label{thm on s-regular max order}`, `main.tex:421-425`, via Theorem 2.4):
For every `s ≥ 3` with `s % 3 = 1`, setting `k := (2 * s ^ 2 + 2 * s - 4) / 9` yields
`1 ≤ k`, `3 * (3 * k) = 2 * s ^ 2 + 2 * s - 4`, and `IsSRegular 3 k s` witnessed by
`{(1, s / 3), (1, s / 3 + 1)}`. -/
theorem isSRegular_three_max_of_mod_three_eq_one {s : ℕ} (hs : 3 ≤ s) (hs3 : s % 3 = 1) :
    let k := (2 * s ^ 2 + 2 * s - 4) / 9
    1 ≤ k ∧ 3 * (3 * k) = 2 * s ^ 2 + 2 * s - 4 ∧ IsSRegular 3 k s := by
  dsimp only
  set u : ℕ := s / 3
  set v : ℕ := u + 1
  have hsu : s = 3 * u + 1 := by omega
  have hu1 : 1 ≤ u := by omega
  have hv_def : v = u + 1 := rfl
  clear_value u v
  have h9_eq : 2 * s ^ 2 + 2 * s - 4 = 9 * (2 * u * v) := by
    zify [show 4 ≤ 2 * s ^ 2 + 2 * s by nlinarith]
    have hsu' : (s : ℤ) = 3 * (u : ℤ) + 1 := by exact_mod_cast hsu
    have hv' : (v : ℤ) = (u : ℤ) + 1 := by exact_mod_cast hv_def
    rw [hsu', hv']
    ring
  set k : ℕ := (2 * s ^ 2 + 2 * s - 4) / 9
  have hk_eq : k = 2 * u * v := by
    dsimp [k]
    rw [h9_eq, Nat.mul_div_cancel_left _ (by omega)]
  clear_value k
  have hk1 : 1 ≤ k := by
    rw [hk_eq]
    nlinarith
  have h33k : 3 * (3 * k) = 2 * s ^ 2 + 2 * s - 4 := by
    rw [hk_eq, h9_eq]
    ring
  refine ⟨hk1, h33k, ?_⟩
  have h3k_eq : 3 * k = 6 * u * v := by
    rw [hk_eq]
    ring
  have h3k_pos : 0 < 3 * k := by omega
  have : NeZero (3 * k) := ⟨Nat.ne_of_gt h3k_pos⟩
  let u' : ZMod (3 * k) := (u : ZMod (3 * k))
  let v' : ZMod (3 * k) := (v : ZMod (3 * k))
  refine ⟨u', v', ?_⟩
  rw [isSpanningSet_pair_iff]
  let B₁ : Finset ℤ := Finset.Icc (-(3 * (v : ℤ)) + 1) (3 * (v : ℤ))
  let B₂ : Finset ℤ := Finset.Icc 0 (3 * (u : ℤ) - 1)
  let G := ZMod 3 × ZMod (3 * k)
  let ψ : (B₁ ×ˢ B₂) → G := fun p ↦
    p.1.1 • ((1 : ZMod 3), u') + p.1.2 • ((1 : ZMod 3), v')
  have hψ_inj : Function.Injective ψ := by
    intro p q hpq
    have hp_mem := Finset.mem_product.mp p.2
    have hq_mem := Finset.mem_product.mp q.2
    have hp1 := Finset.mem_Icc.mp hp_mem.1
    have hp2 := Finset.mem_Icc.mp hp_mem.2
    have hq1 := Finset.mem_Icc.mp hq_mem.1
    have hq2 := Finset.mem_Icc.mp hq_mem.2
    let l₁ : ℤ := p.1.1
    let l₂ : ℤ := p.1.2
    let m₁ : ℤ := q.1.1
    let m₂ : ℤ := q.1.2
    have hfst : ((l₁ + l₂ : ℤ) : ZMod 3) = ((m₁ + m₂ : ℤ) : ZMod 3) := by
      have h1 := congrArg Prod.fst hpq
      simpa [ψ, l₁, l₂, m₁, m₂, zsmul_eq_mul] using h1
    have hdvd3 : (3 : ℤ) ∣ (l₁ + l₂) - (m₁ + m₂) :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp (by
        rw [Int.cast_sub, sub_eq_zero]
        exact hfst)
    have hsnd : ((l₁ * (u : ℤ) + l₂ * (v : ℤ) : ℤ) : ZMod (3 * k)) =
        ((m₁ * (u : ℤ) + m₂ * (v : ℤ) : ℤ) : ZMod (3 * k)) := by
      have h2 := congrArg Prod.snd hpq
      simpa [ψ, l₁, l₂, m₁, m₂, u', v', zsmul_eq_mul] using h2
    have hdvd3k : ((3 * k : ℕ) : ℤ) ∣
        (l₁ * (u : ℤ) + l₂ * (v : ℤ)) - (m₁ * (u : ℤ) + m₂ * (v : ℤ)) :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ (3 * k)).mp (by
        rw [Int.cast_sub, sub_eq_zero]
        exact hsnd)
    have hdvd3u_all : (3 * (u : ℤ)) ∣
        (l₁ * (u : ℤ) + l₂ * (v : ℤ)) - (m₁ * (u : ℤ) + m₂ * (v : ℤ)) := by
      refine dvd_trans ⟨2 * (v : ℤ), ?_⟩ hdvd3k
      have h3k_z : ((3 * k : ℕ) : ℤ) = 6 * (u : ℤ) * (v : ℤ) := by exact_mod_cast h3k_eq
      rw [h3k_z]
      ring
    have hdvd3u_l₂ : (3 * (u : ℤ)) ∣ l₂ - m₂ := by
      rcases hdvd3 with ⟨t, ht⟩
      have hv_z : (v : ℤ) = (u : ℤ) + 1 := by exact_mod_cast hv_def
      have hid : (l₁ * (u : ℤ) + l₂ * (v : ℤ)) - (m₁ * (u : ℤ) + m₂ * (v : ℤ)) =
          (3 * (u : ℤ)) * t + (l₂ - m₂) := by
        calc
          (l₁ * (u : ℤ) + l₂ * (v : ℤ)) - (m₁ * (u : ℤ) + m₂ * (v : ℤ))
              = ((l₁ + l₂) - (m₁ + m₂)) * (u : ℤ) + (l₂ - m₂) := by
            rw [hv_z]
            ring
          _ = (3 * t) * (u : ℤ) + (l₂ - m₂) := by rw [ht]
          _ = (3 * (u : ℤ)) * t + (l₂ - m₂) := by ring
      rw [hid] at hdvd3u_all
      exact (dvd_add_right (dvd_mul_right _ _)).mp hdvd3u_all
    have hl₂_eq : l₂ = m₂ := by
      have hl2_lo : 0 ≤ l₂ := hp2.1
      have hl2_hi : l₂ ≤ 3 * (u : ℤ) - 1 := hp2.2
      have hm2_lo : 0 ≤ m₂ := hq2.1
      have hm2_hi : m₂ ≤ 3 * (u : ℤ) - 1 := hq2.2
      rcases hdvd3u_l₂ with ⟨t, ht⟩
      rcases lt_trichotomy t 0 with ht_neg | rfl | ht_pos
      · nlinarith
      · omega
      · nlinarith
    have hdvd3k_l₁ : ((3 * k : ℕ) : ℤ) ∣ (l₁ - m₁) * (u : ℤ) := by
      have hid : (l₁ * (u : ℤ) + l₂ * (v : ℤ)) - (m₁ * (u : ℤ) + m₂ * (v : ℤ)) =
          (l₁ - m₁) * (u : ℤ) := by
        rw [hl₂_eq]
        ring
      rwa [hid] at hdvd3k
    have hdvd6v : (6 * (v : ℤ)) ∣ l₁ - m₁ := by
      have h3k_z : ((3 * k : ℕ) : ℤ) = (6 * (v : ℤ)) * (u : ℤ) := by
        have : ((3 * k : ℕ) : ℤ) = 6 * (u : ℤ) * (v : ℤ) := by exact_mod_cast h3k_eq
        linarith
      rw [h3k_z] at hdvd3k_l₁
      exact (mul_dvd_mul_iff_right (by omega)).mp hdvd3k_l₁
    have hl₁_eq : l₁ = m₁ := by
      have hl1_lo : -(3 * (v : ℤ)) + 1 ≤ l₁ := hp1.1
      have hl1_hi : l₁ ≤ 3 * (v : ℤ) := hp1.2
      have hm1_lo : -(3 * (v : ℤ)) + 1 ≤ m₁ := hq1.1
      have hm1_hi : m₁ ≤ 3 * (v : ℤ) := hq1.2
      rcases hdvd6v with ⟨t, ht⟩
      rcases lt_trichotomy t 0 with ht_neg | rfl | ht_pos
      · nlinarith
      · omega
      · nlinarith
    exact Subtype.ext (Prod.ext hl₁_eq hl₂_eq)
  have hcard_eq : Fintype.card (B₁ ×ˢ B₂) = Fintype.card G := by
    simp only [Fintype.card_coe, Finset.card_product, B₁, B₂, Int.card_Icc, G, Fintype.card_prod,
      ZMod.card]
    have hc1 : (3 * (v : ℤ) + 1 - (-(3 * (v : ℤ)) + 1)).toNat = 6 * v := by omega
    have hc2 : (3 * (u : ℤ) - 1 + 1 - 0).toNat = 3 * u := by omega
    rw [hc1, hc2, h3k_eq]
    ring
  have hψ_bij : Function.Bijective ψ :=
    (Fintype.bijective_iff_injective_and_card ψ).mpr ⟨hψ_inj, hcard_eq⟩
  intro g
  rcases hψ_bij.2 g with ⟨p, rfl⟩
  have hp_mem := Finset.mem_product.mp p.2
  have hp1 := Finset.mem_Icc.mp hp_mem.1
  have hp2 := Finset.mem_Icc.mp hp_mem.2
  set l₁ : ℤ := p.1.1
  set l₂ : ℤ := p.1.2
  have hl1_lo : -(3 * (v : ℤ)) + 1 ≤ l₁ := hp1.1
  have hl1_hi : l₁ ≤ 3 * (v : ℤ) := hp1.2
  have hl2_lo : 0 ≤ l₂ := hp2.1
  have hl2_hi : l₂ ≤ 3 * (u : ℤ) - 1 := hp2.2
  have hpsi_eq : ψ p = l₁ • ((1 : ZMod 3), u') + l₂ • ((1 : ZMod 3), v') := rfl
  rw [hpsi_eq]
  clear_value l₁ l₂
  by_cases hsum_le : |l₁| + |l₂| ≤ (s : ℤ)
  · exact ⟨l₁, l₂, hsum_le, rfl⟩
  · let ε : ℤ := if 0 ≤ l₁ then 1 else -1
    let l₁' : ℤ := l₁ - ε * (3 * (v : ℤ))
    let l₂' : ℤ := l₂ - 3 * (u : ℤ)
    refine ⟨l₁', l₂', ?_, ?_⟩
    · have hsu' : (s : ℤ) = 3 * (u : ℤ) + 1 := by exact_mod_cast hsu
      have hv' : (v : ℤ) = (u : ℤ) + 1 := by exact_mod_cast hv_def
      have hrefl := reflection_abs_le (u : ℤ) l₁ l₂ (by omega)
        (by rw [← hv']; exact hl1_lo) (by rw [← hv']; exact hl1_hi) hl2_lo hl2_hi
        (by rw [← hsu']; exact hsum_le)
      dsimp [l₁', l₂', ε]
      rw [hsu', hv']
      exact hrefl
    · have hdiff :
          l₁' • ((1 : ZMod 3), u') + l₂' • ((1 : ZMod 3), v') =
            l₁ • ((1 : ZMod 3), u') + l₂ • ((1 : ZMod 3), v') := by
        ext
        · have hdvd3 : (3 : ℤ) ∣ (l₁' + l₂') - (l₁ + l₂) := by
            refine ⟨-(ε * (v : ℤ) + (u : ℤ)), ?_⟩
            dsimp [l₁', l₂']
            ring
          have hcast3 : ((l₁' + l₂' : ℤ) : ZMod 3) = ((l₁ + l₂ : ℤ) : ZMod 3) := by
            rw [← sub_eq_zero, ← Int.cast_sub]
            exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mpr hdvd3
          simpa [zsmul_eq_mul] using hcast3
        · have hdvd3k : ((3 * k : ℕ) : ℤ) ∣
              (l₁' * (u : ℤ) + l₂' * (v : ℤ)) - (l₁ * (u : ℤ) + l₂ * (v : ℤ)) := by
            have h3k_z : ((3 * k : ℕ) : ℤ) = 6 * (u : ℤ) * (v : ℤ) := by exact_mod_cast h3k_eq
            rw [h3k_z]
            by_cases hl1_nonneg : 0 ≤ l₁
            · have hε : ε = 1 := ite_eq_left_iff.mpr (fun h ↦ absurd hl1_nonneg h)
              refine ⟨-1, ?_⟩
              dsimp [l₁', l₂']
              rw [hε]
              ring
            · have hε : ε = -1 := ite_eq_right_iff.mpr (fun h ↦ absurd h hl1_nonneg)
              refine ⟨0, ?_⟩
              dsimp [l₁', l₂']
              rw [hε]
              ring
          have hcast3k : ((l₁' * (u : ℤ) + l₂' * (v : ℤ) : ℤ) : ZMod (3 * k)) =
              ((l₁ * (u : ℤ) + l₂ * (v : ℤ) : ℤ) : ZMod (3 * k)) := by
            rw [← sub_eq_zero, ← Int.cast_sub]
            exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ (3 * k)).mpr hdvd3k
          simpa [u', v', zsmul_eq_mul] using hcast3k
      exact hdiff

end MaxOrderThreeLe

end Papers.arxiv_2406_04045
