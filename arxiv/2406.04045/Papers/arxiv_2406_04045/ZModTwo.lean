module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bela Bajnok, W. Kyle Beatty, "On the
   Diameter of Undirected Cayley Graphs of Finite Abelian Groups", arXiv:2406.04045v1,
   https://arxiv.org/abs/2406.04045, DOI: https://doi.org/10.2140/cnt.2025.14.1. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_04045.Defs

import Papers.arxiv_2406_04045.Constructions
import Papers.arxiv_2406_04045.SRegularUpper
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# $s$-Spanning Sets and Exact Maximum Orders for $\mathbb{Z}_2 \times \mathbb{Z}_{2k}$

This module formalizes Section 4 and Theorem 1.9 of Béla Bajnok and W. Kyle Beatty,
*On the Diameter of Undirected Cayley Graphs of Finite Abelian Groups* (`arXiv:2406.04045v1`),
analyzing $s$-spanning 2-subsets of the canonical rank-2 abelian group `ZMod 2 × ZMod (2 * k)`:

1. **General order bound for $c = 2$ (Theorem 4.2)**:
   `card_le_two_mul_sq_of_zmod_two` proves that for all positive integers `k` and `s`, if
   `ZMod 2 × ZMod (2 * k)` has an $s$-spanning 2-subset, then its order `4 * k` is at most
   `2 * s ^ 2` (equivalently `2 * k ≤ s ^ 2`), via the paper's four-case parity analysis on
   `{(0, u), (1, v)}` and reduction to $s$-regularity.
2. **Exact characterization for odd $s$ (Theorem 4.3)**:
   `exists_isSpanningSet_zmod_two_iff_of_odd` proves that for positive integers `k` and `s` with
   `s` odd, `ZMod 2 × ZMod (2 * k)` has an $s$-spanning 2-subset if and only if
   `k ≤ (s ^ 2 - 1) / 2`, combining Theorem 4.2 with the lifted integer combination bounds for
   `{(1, (s - 1) / 2), (1, (s + 1) / 2)}` from Theorem 2.4 (`isSpanningSet_floor_ceil`).
3. **Sufficient range for even $s$ (Theorem 4.4)**:
   `exists_isSpanningSet_zmod_two_of_even` proves that for positive integers `k` and `s` with `s`
   even, `ZMod 2 × ZMod (2 * k)` has an $s$-spanning 2-subset whenever `k ≤ (s ^ 2 - s) / 2`,
   by translating the `(s - 1)`-span of `{(1, (s - 2) / 2), (1, s / 2)}` by `(1, s / 2)`.
4. **Exact maximum orders for $\mathbb{Z}_2 \times \mathbb{Z}_{2k}$ (Theorem 1.9)**:
   `isSpanningSet_zmod_two_sq_of_even`, `zmod_two_max_order_of_even`, and
   `zmod_two_max_order_of_odd` establish that the maximum order of `ZMod 2 × ZMod (2 * k)`
   (`1 ≤ k`) admitting an $s$-spanning 2-subset is `2 * s ^ 2` when `s ≥ 2` is even (attained
   at `k = s ^ 2 / 2` via `{(0, 1), (1, s + 1)}`) and `2 * s ^ 2 - 2` when `s ≥ 3` is odd
   (attained at `k = (s ^ 2 - 1) / 2`), while `not_exists_isSpanningSet_zmod_two_one` shows no
   such group admits a `1`-spanning 2-subset at `s = 1`.

## Main declarations

* `Papers.arxiv_2406_04045.card_le_two_mul_sq_of_zmod_two`: Theorem 4.2.
* `Papers.arxiv_2406_04045.exists_isSpanningSet_zmod_two_iff_of_odd`: Theorem 4.3.
* `Papers.arxiv_2406_04045.exists_isSpanningSet_zmod_two_of_even`: Theorem 4.4.
* `Papers.arxiv_2406_04045.isSpanningSet_zmod_two_sq_of_even`,
  `Papers.arxiv_2406_04045.zmod_two_max_order_of_even`,
  `Papers.arxiv_2406_04045.zmod_two_max_order_of_odd`,
  `Papers.arxiv_2406_04045.not_exists_isSpanningSet_zmod_two_one`: Theorem 1.9 and `s = 1` note.

## Source correspondence

* Theorem 1.9 (`main.tex:197-200`): `isSpanningSet_zmod_two_sq_of_even`,
  `zmod_two_max_order_of_even`, `zmod_two_max_order_of_odd`,
  `not_exists_isSpanningSet_zmod_two_one`.
* Theorem 4.2 (`main.tex:457-478`): `card_le_two_mul_sq_of_zmod_two`.
* Theorem 4.3 (`main.tex:484-512`): `exists_isSpanningSet_zmod_two_iff_of_odd`.
* Theorem 4.4 (`main.tex:514-524`): `exists_isSpanningSet_zmod_two_of_even`.

## Formalization Notes

Theorem 1.9 (`main.tex:197-200`) gives `2 * s ^ 2 - 2` for odd `s`, which degenerates to `0` at
`s = 1`. Accordingly, `zmod_two_max_order_of_odd` takes `3 ≤ s`, while
`not_exists_isSpanningSet_zmod_two_one` formalizes the `s = 1` case (no `ZMod 2 × ZMod (2 * k)`
with `1 ≤ k` has a `1`-spanning 2-subset). See `README.md`.
-/

public section

namespace Papers.arxiv_2406_04045

open Finset

/-! ### Theorem 4.2: General Upper Bound for $\mathbb{Z}_2 \times \mathbb{Z}_{2k}$ -/

section ZModTwoUpper

private lemma zmod_two_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x
  · exact Or.inl rfl
  · exact Or.inr rfl

private lemma zmod_two_add_self (x : ZMod 2) : x + x = 0 := by
  fin_cases x <;> decide

private lemma intCast_zmod_two_eq_iff_even_sub (x y : ℤ) :
    ((x : ZMod 2) = (y : ZMod 2)) ↔ Even (x - y) := by
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub]
  constructor
  · rintro ⟨d, hd⟩
    push_cast at hd
    exact ⟨-d, by linarith⟩
  · rintro ⟨d, hd⟩
    refine ⟨-d, ?_⟩
    push_cast
    linarith

private lemma not_isSpanningSet_zero_pair {k s : ℕ} (hk : 1 ≤ k)
    (u v : ZMod (2 * k)) :
    ¬ IsSpanningSet s ({((0 : ZMod 2), u), ((0 : ZMod 2), v)} :
      Finset (ZMod 2 × ZMod (2 * k))) := by
  have : NeZero (2 * k) := ⟨by omega⟩
  rw [isSpanningSet_pair_iff]
  intro h
  rcases h ((1 : ZMod 2), (0 : ZMod (2 * k))) with ⟨l₁, l₂, _, hsum⟩
  have h1 := congrArg Prod.fst hsum
  simp at h1

private lemma not_isSpanningSet_zero_one_even_even {k s : ℕ} (hk : 1 ≤ k)
    {u v : ZMod (2 * k)}
    (hu : ZMod.castHom (dvd_mul_right 2 k) (ZMod 2) u = 0)
    (hv : ZMod.castHom (dvd_mul_right 2 k) (ZMod 2) v = 0) :
    ¬ IsSpanningSet s ({((0 : ZMod 2), u), ((1 : ZMod 2), v)} :
      Finset (ZMod 2 × ZMod (2 * k))) := by
  have : NeZero (2 * k) := ⟨by omega⟩
  let π : ZMod (2 * k) →+* ZMod 2 := ZMod.castHom (dvd_mul_right 2 k) (ZMod 2)
  rw [isSpanningSet_pair_iff]
  intro h
  rcases h ((0 : ZMod 2), (1 : ZMod (2 * k))) with ⟨l₁, l₂, _, hsum⟩
  have h2 := congrArg π (congrArg Prod.snd hsum)
  change π (l₁ • u + l₂ • v) = π 1 at h2
  rw [map_add, map_zsmul, map_zsmul, hu, hv, smul_zero, smul_zero, add_zero, map_one] at h2
  exact zero_ne_one h2

private lemma not_isSpanningSet_zero_one_even_odd {k s : ℕ} (hk : 1 ≤ k)
    {u v : ZMod (2 * k)}
    (hu : ZMod.castHom (dvd_mul_right 2 k) (ZMod 2) u = 0)
    (hv : ZMod.castHom (dvd_mul_right 2 k) (ZMod 2) v = 1) :
    ¬ IsSpanningSet s ({((0 : ZMod 2), u), ((1 : ZMod 2), v)} :
      Finset (ZMod 2 × ZMod (2 * k))) := by
  have : NeZero (2 * k) := ⟨by omega⟩
  let π : ZMod (2 * k) →+* ZMod 2 := ZMod.castHom (dvd_mul_right 2 k) (ZMod 2)
  rw [isSpanningSet_pair_iff]
  intro h
  rcases h ((1 : ZMod 2), (0 : ZMod (2 * k))) with ⟨l₁, l₂, _, hsum⟩
  have h1 : (l₂ : ZMod 2) = 1 := by
    have hfst := congrArg Prod.fst hsum
    simpa [zsmul_eq_mul] using hfst
  have h2 := congrArg π (congrArg Prod.snd hsum)
  change π (l₁ • u + l₂ • v) = π 0 at h2
  rw [map_add, map_zsmul, map_zsmul, hu, hv, smul_zero, zero_add, zsmul_eq_mul, mul_one,
    map_zero, h1] at h2
  exact one_ne_zero h2

private lemma isSRegular_of_zero_one_odd_even {k s : ℕ} (hk : 1 ≤ k)
    {u v : ZMod (2 * k)}
    (hu : ZMod.castHom (dvd_mul_right 2 k) (ZMod 2) u = 1)
    (hv : ZMod.castHom (dvd_mul_right 2 k) (ZMod 2) v = 0)
    (hspan : IsSpanningSet s ({((0 : ZMod 2), u), ((1 : ZMod 2), v)} :
      Finset (ZMod 2 × ZMod (2 * k)))) :
    IsSRegular 2 k s := by
  have : NeZero (2 * k) := ⟨by omega⟩
  let π : ZMod (2 * k) →+* ZMod 2 := ZMod.castHom (dvd_mul_right 2 k) (ZMod 2)
  refine ⟨u, v, ?_⟩
  rw [isSpanningSet_pair_iff] at hspan ⊢
  intro ⟨a, b⟩
  rcases hspan (a + π b, b) with ⟨l₁, l₂, hl, hsum⟩
  have h2 : l₁ • u + l₂ • v = b := congrArg Prod.snd hsum
  have hl2 : (l₂ : ZMod 2) = a + π b := by
    have hfst := congrArg Prod.fst hsum
    simpa [zsmul_eq_mul] using hfst
  have hl1 : (l₁ : ZMod 2) = π b := by
    have hproj := congrArg π h2
    rw [map_add, map_zsmul, map_zsmul, hu, hv, zsmul_eq_mul, zsmul_eq_mul,
      mul_one, mul_zero, add_zero] at hproj
    exact hproj
  refine ⟨l₁, l₂, hl, ?_⟩
  ext
  · simp only [Prod.fst_add, zsmul_eq_mul]
    change (l₁ : ZMod 2) * 1 + (l₂ : ZMod 2) * 1 = a
    rw [mul_one, mul_one, hl1, hl2]
    calc
      π b + (a + π b) = a + (π b + π b) := by ring
      _ = a + 0 := by rw [zmod_two_add_self]
      _ = a := add_zero a
  · exact h2

private lemma card_le_of_zero_one_odd_odd {k s : ℕ} (hk : 1 ≤ k) (hs : 1 ≤ s)
    {u v : ZMod (2 * k)}
    (hu : ZMod.castHom (dvd_mul_right 2 k) (ZMod 2) u = 1)
    (hv : ZMod.castHom (dvd_mul_right 2 k) (ZMod 2) v = 1)
    (hspan : IsSpanningSet s ({((0 : ZMod 2), u), ((1 : ZMod 2), v)} :
      Finset (ZMod 2 × ZMod (2 * k)))) :
    Nat.card (ZMod 2 × ZMod (2 * k)) ≤ 2 * s ^ 2 := by
  have : NeZero (2 * k) := ⟨by omega⟩
  let π : ZMod (2 * k) →+* ZMod 2 := ZMod.castHom (dvd_mul_right 2 k) (ZMod 2)
  let target : ZMod 2 := ((s : ℤ) : ZMod 2) + 1
  let G := ZMod 2 × ZMod (2 * k)
  let T : Finset G := Finset.univ.filter (fun g ↦ π g.2 = target)
  let Tc : Finset G := Finset.univ.filter (fun g ↦ ¬ π g.2 = target)
  have hT_eq : T.card = Tc.card := by
    refine Finset.card_bij (fun g _ ↦ (g.1, g.2 + 1)) ?_ ?_ ?_
    · intro g hg
      simp only [T, Tc, Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
      rw [map_add, map_one, hg]
      rcases zmod_two_eq_zero_or_one target with ht | ht <;> simp [ht]
    · intro g₁ _ g₂ _ heq
      rcases Prod.mk.inj heq with ⟨h1, h2⟩
      exact Prod.ext h1 (add_right_cancel h2)
    · intro g hg
      simp only [T, Tc, Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
      refine ⟨(g.1, g.2 - 1), ?_, by simp⟩
      rw [map_sub, map_one]
      rcases zmod_two_eq_zero_or_one (π g.2) with hπ | hπ <;>
        rcases zmod_two_eq_zero_or_one target with ht | ht <;>
        simp [hπ, ht] at hg ⊢
  have hsum_card : T.card + Tc.card = Fintype.card G :=
    Finset.card_filter_add_card_filter_not (fun g : G ↦ π g.2 = target)
  let D : Finset (ℤ × ℤ) :=
    (indexSet2 s).filter (fun p ↦ ¬ Even ((s : ℤ) - (p.1 + p.2)))
  let φ : ℤ × ℤ → G := fun p ↦ p.1 • ((0 : ZMod 2), u) + p.2 • ((1 : ZMod 2), v)
  have hsub : T ⊆ D.image φ := by
    intro g hg
    simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hg
    rw [isSpanningSet_pair_iff] at hspan
    rcases hspan g with ⟨l₁, l₂, hl, hsum⟩
    refine Finset.mem_image.mpr ⟨(l₁, l₂), ?_, hsum⟩
    simp only [D, Finset.mem_filter, mem_indexSet2_iff]
    refine ⟨hl, ?_⟩
    have h2 : l₁ • u + l₂ • v = g.2 := congrArg Prod.snd hsum
    have hproj : ((l₁ + l₂ : ℤ) : ZMod 2) = target := by
      have hp := congrArg π h2
      rw [map_add, map_zsmul, map_zsmul, hu, hv, zsmul_eq_mul, zsmul_eq_mul,
        mul_one, mul_one, hg] at hp
      exact_mod_cast hp
    rw [← intCast_zmod_two_eq_iff_even_sub]
    intro heq
    rw [← heq] at hproj
    simp [target] at hproj
  have hT_le : T.card ≤ s ^ 2 := by
    calc
      T.card ≤ (D.image φ).card := Finset.card_le_card hsub
      _ ≤ D.card := Finset.card_image_le
      _ = s ^ 2 := card_indexSet2_filter_diff_parity hs
  rw [Nat.card_eq_fintype_card]
  change Fintype.card G ≤ 2 * s ^ 2
  omega

/-- **Theorem 4.2** (`main.tex:457-460`):
For positive integers `k` and `s`, if `ZMod 2 × ZMod (2 * k)` possesses an $s$-spanning
2-subset, then `Nat.card (ZMod 2 × ZMod (2 * k)) ≤ 2 * s ^ 2`. -/
theorem card_le_two_mul_sq_of_zmod_two {k s : ℕ} (hk : 1 ≤ k) (hs : 1 ≤ s)
    (hspan : ∃ A : Finset (ZMod 2 × ZMod (2 * k)), A.card = 2 ∧ IsSpanningSet s A) :
    Nat.card (ZMod 2 × ZMod (2 * k)) ≤ 2 * s ^ 2 := by
  have : NeZero (2 * k) := ⟨by omega⟩
  let π : ZMod (2 * k) →+* ZMod 2 := ZMod.castHom (dvd_mul_right 2 k) (ZMod 2)
  rcases hspan with ⟨A, hcard, hA⟩
  rcases Finset.card_eq_two.mp hcard with ⟨⟨a, u⟩, ⟨b, v⟩, _, rfl⟩
  have h01_case :
      ∀ {u' v' : ZMod (2 * k)},
        IsSpanningSet s ({((0 : ZMod 2), u'), ((1 : ZMod 2), v')} :
          Finset (ZMod 2 × ZMod (2 * k))) →
        Nat.card (ZMod 2 × ZMod (2 * k)) ≤ 2 * s ^ 2 := by
    intro u' v' h01
    rcases zmod_two_eq_zero_or_one (π u') with hu0 | hu1 <;>
      rcases zmod_two_eq_zero_or_one (π v') with hv0 | hv1
    · exact absurd h01 (not_isSpanningSet_zero_one_even_even hk hu0 hv0)
    · exact absurd h01 (not_isSpanningSet_zero_one_even_odd hk hu0 hv1)
    · have hreg := isSRegular_of_zero_one_odd_even hk hu1 hv0 h01
      have hle := (card_le_of_isSRegular_even (le_refl 2) ⟨1, rfl⟩ hk hs hreg).1
      rw [Nat.card_eq_fintype_card]
      simpa using hle
    · exact card_le_of_zero_one_odd_odd hk hs hu1 hv1 h01
  rcases zmod_two_eq_zero_or_one a with rfl | rfl <;>
    rcases zmod_two_eq_zero_or_one b with rfl | rfl
  · exact absurd hA (not_isSpanningSet_zero_pair hk u v)
  · exact h01_case hA
  · rw [Finset.pair_comm] at hA
    exact h01_case hA
  · have hle := (card_le_of_isSRegular_even (le_refl 2) ⟨1, rfl⟩ hk hs ⟨u, v, hA⟩).1
    rw [Nat.card_eq_fintype_card]
    simpa using hle

end ZModTwoUpper

/-! ### Theorem 4.3 & Theorem 4.4: Spanning Sets in $\mathbb{Z}_2 \times \mathbb{Z}_{2k}$ -/

section ZModTwoSpanning

private lemma exists_coset_rep_of_odd {u v k₀ : ℕ} (hu1 : 1 ≤ u) (hv_eq : v = u + 1)
    (hk₀_eq : k₀ = 2 * u * v) (g : ZMod 2 × ZMod (2 * k₀)) :
    ∃ l₁ l₂ : ℤ,
      -2 * (v : ℤ) + 1 ≤ l₁ ∧ l₁ ≤ 2 * (v : ℤ) ∧
      0 ≤ l₂ ∧ l₂ ≤ 2 * (u : ℤ) - 1 ∧
      ((l₁ + l₂ : ℤ) : ZMod 2) = g.1 ∧
      ((l₁ * (u : ℤ) + l₂ * (v : ℤ) : ℤ) : ZMod (2 * k₀)) = g.2 := by
  have hk₀_pos : 1 ≤ k₀ := by rw [hk₀_eq]; nlinarith
  have : NeZero (2 * k₀) := ⟨by omega⟩
  let G := ZMod 2 × ZMod (2 * k₀)
  let ψ : ℤ × ℤ → G := fun p ↦
    (((p.1 + p.2 : ℤ) : ZMod 2),
     ((p.1 * (u : ℤ) + p.2 * (v : ℤ) : ℤ) : ZMod (2 * k₀)))
  let S : Finset (ℤ × ℤ) :=
    Finset.Icc (-2 * (v : ℤ) + 1) (2 * (v : ℤ)) ×ˢ
      Finset.Icc (0 : ℤ) (2 * (u : ℤ) - 1)
  have hS_inj : Set.InjOn ψ (S : Set (ℤ × ℤ)) := by
    intro p hp q hq heq
    rw [Finset.mem_coe, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc] at hp hq
    have h1 : ((p.1 + p.2 : ℤ) : ZMod 2) = ((q.1 + q.2 : ℤ) : ZMod 2) :=
      congrArg Prod.fst heq
    have h2 :
        ((p.1 * (u : ℤ) + p.2 * (v : ℤ) : ℤ) : ZMod (2 * k₀)) =
          ((q.1 * (u : ℤ) + q.2 * (v : ℤ) : ℤ) : ZMod (2 * k₀)) :=
      congrArg Prod.snd heq
    rcases (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ 2).mp h1 with ⟨d₁, hd₁⟩
    rcases (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ (2 * k₀)).mp h2 with ⟨d₂, hd₂⟩
    push_cast at hd₁ hd₂
    have hk₀_z : (k₀ : ℤ) = 2 * (u : ℤ) * (v : ℤ) := by exact_mod_cast hk₀_eq
    have h2u_dvd : (2 * (u : ℤ)) ∣ q.2 - p.2 := by
      refine ⟨d₂ * (2 * (v : ℤ)) - d₁, ?_⟩
      have hv_z : (v : ℤ) = (u : ℤ) + 1 := by exact_mod_cast hv_eq
      calc
        q.2 - p.2 =
            (q.1 * (u : ℤ) + q.2 * (v : ℤ) - (p.1 * (u : ℤ) + p.2 * (v : ℤ))) -
              (q.1 + q.2 - (p.1 + p.2)) * (u : ℤ) := by rw [hv_z]; ring
        _ = 2 * (2 * (u : ℤ) * (v : ℤ)) * d₂ - (2 * d₁) * (u : ℤ) := by
              rw [hd₂, hk₀_z, hd₁]
        _ = 2 * (u : ℤ) * (d₂ * (2 * (v : ℤ)) - d₁) := by ring
    rcases h2u_dvd with ⟨e₂, he₂⟩
    have he2_zero : e₂ = 0 := by nlinarith
    have hp2_eq : p.2 = q.2 := by nlinarith
    have h4v_dvd : (4 * (v : ℤ)) ∣ q.1 - p.1 := by
      have hu_ne : (u : ℤ) ≠ 0 := by positivity
      have hm : (4 * (v : ℤ) * d₂) * (u : ℤ) = (q.1 - p.1) * (u : ℤ) := by
        calc
          (4 * (v : ℤ) * d₂) * (u : ℤ) = 2 * (2 * (u : ℤ) * (v : ℤ)) * d₂ := by ring
          _ = q.1 * (u : ℤ) + q.2 * (v : ℤ) - (p.1 * (u : ℤ) + p.2 * (v : ℤ)) := by
                rw [← hk₀_z, ← hd₂]
          _ = (q.1 - p.1) * (u : ℤ) := by rw [hp2_eq]; ring
      exact ⟨d₂, mul_right_cancel₀ hu_ne hm.symm⟩
    rcases h4v_dvd with ⟨e₁, he₁⟩
    have he1_zero : e₁ = 0 := by nlinarith
    have hp1_eq : p.1 = q.1 := by nlinarith
    exact Prod.ext hp1_eq hp2_eq
  have hS_surj : S.image ψ = Finset.univ := by
    refine Finset.eq_univ_of_card _ ?_
    rw [Finset.card_image_of_injOn hS_inj, Finset.card_product, Int.card_Icc, Int.card_Icc,
      Fintype.card_prod, ZMod.card, ZMod.card]
    have h1 : (2 * (v : ℤ) + 1 - (-2 * (v : ℤ) + 1)).toNat = 4 * v := by omega
    have h2 : (2 * (u : ℤ) - 1 + 1 - 0).toNat = 2 * u := by omega
    zify at h1 h2 ⊢
    rw [h1, h2, hk₀_eq]
    push_cast
    ring
  have hmem : g ∈ S.image ψ := by
    rw [hS_surj]
    exact Finset.mem_univ _
  rcases Finset.mem_image.mp hmem with ⟨⟨l₁, l₂⟩, hpS, hψ_eq⟩
  rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc] at hpS
  rcases hpS with ⟨hl1, hl2⟩
  exact ⟨l₁, l₂, hl1.1, hl1.2, hl2.1, hl2.2, congrArg Prod.fst hψ_eq, congrArg Prod.snd hψ_eq⟩

private lemma exists_int_combo_of_odd {s : ℕ} (hs3 : 3 ≤ s) (hs_odd : Odd s)
    (a : ZMod 2) {b : ℤ} (hb0 : 0 ≤ b) (hb_le : b ≤ (((s ^ 2 - 1) / 2 : ℕ) : ℤ)) :
    ∃ μ₁ μ₂ : ℤ,
      |μ₁| + |μ₂| ≤ (s : ℤ) ∧
      ((μ₁ + μ₂ : ℤ) : ZMod 2) = a ∧
      μ₁ * (((s - 1) / 2 : ℕ) : ℤ) + μ₂ * (((s + 1) / 2 : ℕ) : ℤ) = b := by
  let u : ℕ := (s - 1) / 2
  let v : ℕ := (s + 1) / 2
  let k₀ : ℕ := (s ^ 2 - 1) / 2
  have hs_eq : s = 2 * u + 1 := by
    rcases hs_odd with ⟨m, rfl⟩
    dsimp [u]
    omega
  have hv_eq : v = u + 1 := by dsimp [u, v]; omega
  have hk₀_eq : k₀ = 2 * u * v := by
    have hsq : s ^ 2 - 1 = 2 * (2 * u * v) := by
      zify [show 1 ≤ s ^ 2 by nlinarith]
      have hs_z : (s : ℤ) = 2 * (u : ℤ) + 1 := by exact_mod_cast hs_eq
      have hv_z : (v : ℤ) = (u : ℤ) + 1 := by exact_mod_cast hv_eq
      rw [hs_z, hv_z]
      ring
    dsimp [k₀]
    rw [hsq, Nat.mul_div_cancel_left _ (by omega)]
  have hu1 : 1 ≤ u := by omega
  by_cases hb_top : b = (k₀ : ℤ)
  · subst hb_top
    rcases zmod_two_eq_zero_or_one a with rfl | rfl
    · refine ⟨0, 2 * (u : ℤ), ?_, ?_, ?_⟩
      · rw [abs_zero, zero_add, abs_of_nonneg (by positivity)]
        omega
      · exact (intCast_zmod_two_eq_iff_even_sub _ 0).mpr (by simp)
      · change 0 * (u : ℤ) + 2 * (u : ℤ) * (v : ℤ) = (k₀ : ℤ)
        rw [hk₀_eq]
        push_cast
        ring
    · refine ⟨(v : ℤ), (u : ℤ), ?_, ?_, ?_⟩
      · rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
        omega
      · have hev : Even (((v : ℤ) + (u : ℤ)) - 1) := ⟨(u : ℤ), by omega⟩
        exact (intCast_zmod_two_eq_iff_even_sub _ 1).mpr hev
      · change (v : ℤ) * (u : ℤ) + (u : ℤ) * (v : ℤ) = (k₀ : ℤ)
        rw [hk₀_eq]
        push_cast
        ring
  · have hb_lt : b < (k₀ : ℤ) := lt_of_le_of_ne hb_le hb_top
    have hk₀_pos : 1 ≤ k₀ := by rw [hk₀_eq]; nlinarith
    have : NeZero (2 * k₀) := ⟨by omega⟩
    have h_lift :
        ∀ μ₁ μ₂ : ℤ,
          |μ₁| + |μ₂| ≤ (s : ℤ) →
          ((μ₁ + μ₂ : ℤ) : ZMod 2) = a →
          ((μ₁ * (u : ℤ) + μ₂ * (v : ℤ) : ℤ) : ZMod (2 * k₀)) = (b : ZMod (2 * k₀)) →
          -(k₀ : ℤ) ≤ μ₁ * (u : ℤ) + μ₂ * (v : ℤ) →
          μ₁ * (u : ℤ) + μ₂ * (v : ℤ) < 2 * (k₀ : ℤ) →
          ∃ μ₁' μ₂' : ℤ,
            |μ₁'| + |μ₂'| ≤ (s : ℤ) ∧
            ((μ₁' + μ₂' : ℤ) : ZMod 2) = a ∧
            μ₁' * (((s - 1) / 2 : ℕ) : ℤ) + μ₂' * (((s + 1) / 2 : ℕ) : ℤ) = b := by
      intro μ₁ μ₂ hnorm ha_eq hb_eq hB_lo hB_hi
      refine ⟨μ₁, μ₂, hnorm, ha_eq, ?_⟩
      rcases (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ (2 * k₀)).mp hb_eq with ⟨q, hq⟩
      push_cast at hq
      have hq_zero : q = 0 := by nlinarith
      nlinarith
    rcases exists_coset_rep_of_odd hu1 hv_eq hk₀_eq (a, (b : ZMod (2 * k₀))) with
      ⟨l₁, l₂, hl1_lo, hl1_hi, hl2_lo, hl2_hi, ha_l, hb_l⟩
    have hk₀_z : (k₀ : ℤ) = 2 * (u : ℤ) * (v : ℤ) := by exact_mod_cast hk₀_eq
    by_cases hle : |l₁| + |l₂| ≤ (s : ℤ)
    · refine h_lift l₁ l₂ hle ha_l hb_l ?_ ?_
      · nlinarith
      · nlinarith
    · let eps : ℤ := if 0 ≤ l₁ then 1 else -1
      let μ₁ : ℤ := l₁ - eps * (2 * (v : ℤ))
      let μ₂ : ℤ := l₂ - 2 * (u : ℤ)
      have hμ_norm : |μ₁| + |μ₂| ≤ (s : ℤ) - 1 := by
        have hl2_abs : |l₂| = l₂ := abs_of_nonneg hl2_lo
        have hμ2_abs : |μ₂| = 2 * (u : ℤ) - l₂ := by
          dsimp [μ₂]
          rw [abs_of_nonpos (by omega), neg_sub]
        by_cases hl1_sign : 0 ≤ l₁
        · have hl1_abs : |l₁| = l₁ := abs_of_nonneg hl1_sign
          have hμ1_abs : |μ₁| = 2 * (v : ℤ) - l₁ := by
            dsimp [μ₁, eps]
            rw [ite_eq_left_iff.mpr (fun hnot ↦ absurd hl1_sign hnot), one_mul,
              abs_of_nonpos (by omega), neg_sub]
          omega
        · have hl1_abs : |l₁| = -l₁ := abs_of_nonpos (by omega)
          have hμ1_abs : |μ₁| = 2 * (v : ℤ) + l₁ := by
            dsimp [μ₁, eps]
            rw [ite_eq_right_iff.mpr (fun hpos ↦ absurd hpos hl1_sign)]
            rw [abs_of_nonneg (by omega)]
            ring
          omega
      have hμ_a : ((μ₁ + μ₂ : ℤ) : ZMod 2) = a := by
        have hev : Even ((μ₁ + μ₂) - (l₁ + l₂)) := by
          refine ⟨-eps * (v : ℤ) - (u : ℤ), ?_⟩
          dsimp [μ₁, μ₂]
          ring
        exact ((intCast_zmod_two_eq_iff_even_sub _ _).mpr hev).trans ha_l
      have hμ_b :
          ((μ₁ * (u : ℤ) + μ₂ * (v : ℤ) : ℤ) : ZMod (2 * k₀)) = (b : ZMod (2 * k₀)) := by
        have heps_even : 2 ∣ eps + 1 := by
          dsimp [eps]
          split_ifs <;> omega
        rcases heps_even with ⟨m, hm⟩
        have hmod :
            ((μ₁ * (u : ℤ) + μ₂ * (v : ℤ) : ℤ) : ZMod (2 * k₀)) =
              ((l₁ * (u : ℤ) + l₂ * (v : ℤ) : ℤ) : ZMod (2 * k₀)) := by
          refine (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ (2 * k₀)).mpr ?_
          refine ⟨m, ?_⟩
          push_cast
          rw [hk₀_z]
          dsimp [μ₁, μ₂]
          calc
            l₁ * (u : ℤ) + l₂ * (v : ℤ) -
                ((l₁ - eps * (2 * (v : ℤ))) * (u : ℤ) + (l₂ - 2 * (u : ℤ)) * (v : ℤ))
              = (eps + 1) * (2 * (u : ℤ) * (v : ℤ)) := by ring
            _ = (2 * m) * (2 * (u : ℤ) * (v : ℤ)) := by rw [hm]
            _ = 2 * (2 * (u : ℤ) * (v : ℤ)) * m := by ring
        exact hmod.trans hb_l
      have hB_abs : |μ₁ * (u : ℤ) + μ₂ * (v : ℤ)| ≤ (k₀ : ℤ) := by
        have hu_nn : (0 : ℤ) ≤ (u : ℤ) := Nat.cast_nonneg u
        have hv_nn : (0 : ℤ) ≤ (v : ℤ) := Nat.cast_nonneg v
        have huv_le : (u : ℤ) ≤ (v : ℤ) := by exact_mod_cast (by omega : u ≤ v)
        calc
          |μ₁ * (u : ℤ) + μ₂ * (v : ℤ)| ≤ |μ₁ * (u : ℤ)| + |μ₂ * (v : ℤ)| := abs_add_le _ _
          _ = |μ₁| * (u : ℤ) + |μ₂| * (v : ℤ) := by
                rw [abs_mul, abs_mul, abs_of_nonneg hu_nn, abs_of_nonneg hv_nn]
          _ ≤ |μ₁| * (v : ℤ) + |μ₂| * (v : ℤ) :=
                add_le_add_left (mul_le_mul_of_nonneg_left huv_le (abs_nonneg μ₁)) _
          _ = (|μ₁| + |μ₂|) * (v : ℤ) := by ring
          _ ≤ ((s : ℤ) - 1) * (v : ℤ) :=
                mul_le_mul_of_nonneg_right (by omega) hv_nn
          _ = (k₀ : ℤ) := by
                have hs_z : (s : ℤ) = 2 * (u : ℤ) + 1 := by exact_mod_cast hs_eq
                rw [hs_z, hk₀_z]
                ring
      have hB_bounds := abs_le.mp hB_abs
      refine h_lift μ₁ μ₂ (by omega) hμ_a hμ_b hB_bounds.1 (by linarith)

private lemma isSpanningSet_of_int_combo_bound {k s u v : ℕ} (hk : 1 ≤ k) (hvu : v = u + 1)
    (hcombo : ∀ (a : ZMod 2) (b : ℤ), 0 ≤ b → b ≤ (k : ℤ) →
      ∃ μ₁ μ₂ : ℤ,
        |μ₁| + |μ₂| ≤ (s : ℤ) ∧
        ((μ₁ + μ₂ : ℤ) : ZMod 2) = a ∧
        μ₁ * (u : ℤ) + μ₂ * (v : ℤ) = b) :
    ∃ A : Finset (ZMod 2 × ZMod (2 * k)), A.card = 2 ∧ IsSpanningSet s A := by
  have : NeZero (2 * k) := ⟨by omega⟩
  let g₁ : ZMod 2 × ZMod (2 * k) := ((1 : ZMod 2), (u : ZMod (2 * k)))
  let g₂ : ZMod 2 × ZMod (2 * k) := ((1 : ZMod 2), (v : ZMod (2 * k)))
  have hne : g₁ ≠ g₂ := by
    intro heq
    have hsnd : (u : ZMod (2 * k)) = (v : ZMod (2 * k)) := congrArg Prod.snd heq
    have hv1 : (v : ZMod (2 * k)) = (u : ZMod (2 * k)) + 1 := by
      rw [hvu, Nat.cast_add, Nat.cast_one]
    have h01 : (0 : ZMod (2 * k)) = 1 :=
      add_left_cancel ((add_zero (u : ZMod (2 * k))).trans (hsnd.trans hv1))
    have hdiff : ((1 : ℕ) : ZMod (2 * k)) = 0 := by simpa using h01.symm
    have hdvd : (2 * k) ∣ 1 := (ZMod.natCast_eq_zero_iff 1 (2 * k)).mp hdiff
    have hle := Nat.le_of_dvd (by omega) hdvd
    omega
  refine ⟨{g₁, g₂}, Finset.card_pair hne, ?_⟩
  rw [isSpanningSet_pair_iff]
  intro ⟨a, y⟩
  have hy_lt : y.val < 2 * k := ZMod.val_lt y
  by_cases hy_le : y.val ≤ k
  · rcases hcombo a (y.val : ℤ) (by positivity) (by exact_mod_cast hy_le) with
      ⟨μ₁, μ₂, hnorm, ha, hb⟩
    refine ⟨μ₁, μ₂, hnorm, ?_⟩
    ext
    · simpa [g₁, g₂, zsmul_eq_mul, add_mul] using ha
    · have hb_mod : ((μ₁ * (u : ℤ) + μ₂ * (v : ℤ) : ℤ) : ZMod (2 * k)) =
          ((y.val : ℤ) : ZMod (2 * k)) := congrArg Int.cast hb
      simpa [g₁, g₂, zsmul_eq_mul] using hb_mod
  · let b : ℤ := (2 * k : ℤ) - (y.val : ℤ)
    rcases hcombo (-a) b (by omega) (by omega) with ⟨μ₁, μ₂, hnorm, ha, hb⟩
    refine ⟨-μ₁, -μ₂, by simpa [abs_neg] using hnorm, ?_⟩
    ext
    · have ha' : ((-μ₁ + -μ₂ : ℤ) : ZMod 2) = a := by
        calc
          ((-μ₁ + -μ₂ : ℤ) : ZMod 2) = -((μ₁ + μ₂ : ℤ) : ZMod 2) := by push_cast; ring
          _ = -(-a) := by rw [ha]
          _ = a := neg_neg a
      simpa [g₁, g₂, zsmul_eq_mul, add_mul] using ha'
    · have hb' : (-μ₁) * (u : ℤ) + (-μ₂) * (v : ℤ) = (y.val : ℤ) - ((2 * k : ℕ) : ℤ) := by
        push_cast
        linarith
      have hb_mod : (((-μ₁) * (u : ℤ) + (-μ₂) * (v : ℤ) : ℤ) : ZMod (2 * k)) =
          (((y.val : ℤ) - ((2 * k : ℕ) : ℤ) : ℤ) : ZMod (2 * k)) := congrArg Int.cast hb'
      have h2k0 : (((2 * k : ℕ) : ℤ) : ZMod (2 * k)) = 0 := by
        exact_mod_cast ZMod.natCast_self (2 * k)
      rw [Int.cast_sub, h2k0, sub_zero, Int.cast_natCast, ZMod.natCast_zmod_val] at hb_mod
      have hcast :
          ((-μ₁ : ZMod (2 * k)) * (u : ZMod (2 * k)) +
            (-μ₂ : ZMod (2 * k)) * (v : ZMod (2 * k))) =
          (((-μ₁) * (u : ℤ) + (-μ₂) * (v : ℤ) : ℤ) : ZMod (2 * k)) := by
        push_cast
        ring
      simpa [g₁, g₂, zsmul_eq_mul] using hcast.trans hb_mod

/-- **Theorem 4.3** (`main.tex:484-487`):
For positive integers `k` and `s` with `s` odd, `ZMod 2 × ZMod (2 * k)` has an $s$-spanning
2-subset if and only if `k ≤ (s ^ 2 - 1) / 2`. -/
theorem exists_isSpanningSet_zmod_two_iff_of_odd {k s : ℕ} (hk : 1 ≤ k) (hs : 1 ≤ s)
    (hs_odd : Odd s) :
    (∃ A : Finset (ZMod 2 × ZMod (2 * k)), A.card = 2 ∧ IsSpanningSet s A) ↔
      k ≤ (s ^ 2 - 1) / 2 := by
  constructor
  · intro hspan
    have hcard := card_le_two_mul_sq_of_zmod_two hk hs hspan
    rw [Nat.card_prod, Nat.card_zmod, Nat.card_zmod] at hcard
    rcases hs_odd with ⟨m, rfl⟩
    have hsq : (2 * m + 1) ^ 2 - 1 = 2 * (2 * m * (m + 1)) := by
      zify [show 1 ≤ (2 * m + 1) ^ 2 by nlinarith]
      ring
    rw [hsq, Nat.mul_div_cancel_left _ (by omega)]
    nlinarith
  · intro hk_le
    have hs3 : 3 ≤ s := by
      rcases hs_odd with ⟨m, rfl⟩
      by_contra hlt
      have hm0 : m = 0 := by omega
      subst hm0
      simp at hk_le
      omega
    refine isSpanningSet_of_int_combo_bound hk (u := (s - 1) / 2) (v := (s + 1) / 2)
      (by omega) ?_
    intro a b hb0 hb_le
    exact exists_int_combo_of_odd hs3 hs_odd a hb0 (hb_le.trans (by exact_mod_cast hk_le))

/-- **Theorem 4.4** (`main.tex:514-517`):
For positive integers `k` and `s` with `s` even, `ZMod 2 × ZMod (2 * k)` has an $s$-spanning
2-subset whenever `k ≤ (s ^ 2 - s) / 2`. -/
theorem exists_isSpanningSet_zmod_two_of_even {k s : ℕ} (hk : 1 ≤ k) (hs : 1 ≤ s)
    (hs_even : Even s) (hk_le : k ≤ (s ^ 2 - s) / 2) :
    ∃ A : Finset (ZMod 2 × ZMod (2 * k)), A.card = 2 ∧ IsSpanningSet s A := by
  rcases hs_even with ⟨m, rfl⟩
  have hm1 : 1 ≤ m := by omega
  by_cases hm_eq1 : m = 1
  · subst hm_eq1
    have hk1 : k = 1 := by omega
    subst hk1
    refine isSpanningSet_of_int_combo_bound (le_refl 1) (u := 0) (v := 1) rfl ?_
    intro a b hb0 hb_le
    have hb_cases : b = 0 ∨ b = 1 := by omega
    rcases hb_cases with rfl | rfl <;> rcases zmod_two_eq_zero_or_one a with rfl | rfl
    · exact ⟨0, 0, by simp, by simp, by simp⟩
    · exact ⟨1, 0, by simp, by simp, by simp⟩
    · exact ⟨-1, 1, by decide, by decide, by ring⟩
    · exact ⟨0, 1, by simp, by simp, by simp⟩
  · have hm2 : 2 ≤ m := by omega
    let s' : ℕ := 2 * m - 1
    have hs'3 : 3 ≤ s' := by dsimp [s']; omega
    have hs'_odd : Odd s' := ⟨m - 1, by dsimp [s']; omega⟩
    have hu_eq : (s' - 1) / 2 = m - 1 := by dsimp [s']; omega
    have hv_eq : (s' + 1) / 2 = m := by dsimp [s']; omega
    have hk₀_eq : (s' ^ 2 - 1) / 2 = 2 * m ^ 2 - 2 * m := by
      have hsq : s' ^ 2 - 1 = 2 * (2 * m ^ 2 - 2 * m) := by
        zify [show 1 ≤ s' ^ 2 by nlinarith, show 2 * m ≤ 2 * m ^ 2 by nlinarith]
        have hs'_z : (s' : ℤ) = 2 * (m : ℤ) - 1 := by dsimp [s']; omega
        rw [hs'_z]
        ring
      rw [hsq, Nat.mul_div_cancel_left _ (by omega)]
    have hk_bound : k ≤ 2 * m ^ 2 - m := by
      have hsq : (m + m) ^ 2 - (m + m) = 2 * (2 * m ^ 2 - m) := by
        zify [show m + m ≤ (m + m) ^ 2 by nlinarith, show m ≤ 2 * m ^ 2 by nlinarith]
        ring
      rw [hsq, Nat.mul_div_cancel_left _ (by omega)] at hk_le
      exact hk_le
    refine isSpanningSet_of_int_combo_bound hk (u := m - 1) (v := m) (by omega) ?_
    intro a b hb0 hb_le
    by_cases hb_lt_m : b < (m : ℤ)
    · have hb_le' : b ≤ (((s' ^ 2 - 1) / 2 : ℕ) : ℤ) := by
        rw [hk₀_eq]
        zify [show 2 * m ≤ 2 * m ^ 2 by nlinarith]
        nlinarith
      rcases exists_int_combo_of_odd hs'3 hs'_odd a hb0 hb_le' with ⟨μ₁, μ₂, hnorm, ha, hb⟩
      rw [hu_eq, hv_eq] at hb
      refine ⟨μ₁, μ₂, ?_, ha, hb⟩
      have hs'_le : (s' : ℤ) ≤ ((m + m : ℕ) : ℤ) := by dsimp [s']; omega
      exact hnorm.trans hs'_le
    · have hb_sub0 : 0 ≤ b - (m : ℤ) := by omega
      have hb_sub_le : b - (m : ℤ) ≤ (((s' ^ 2 - 1) / 2 : ℕ) : ℤ) := by
        rw [hk₀_eq]
        zify [show 2 * m ≤ 2 * m ^ 2 by nlinarith]
        have hk_z : (k : ℤ) ≤ 2 * (m : ℤ) ^ 2 - (m : ℤ) := by
          have : (k : ℤ) ≤ ((2 * m ^ 2 - m : ℕ) : ℤ) := by exact_mod_cast hk_bound
          zify [show m ≤ 2 * m ^ 2 by nlinarith] at this
          exact this
        linarith
      rcases exists_int_combo_of_odd hs'3 hs'_odd (a - 1) hb_sub0 hb_sub_le with
        ⟨μ₁, μ₂, hnorm, ha, hb⟩
      rw [hu_eq, hv_eq] at hb
      refine ⟨μ₁, μ₂ + 1, ?_, ?_, ?_⟩
      · have habs1 : |μ₂ + 1| ≤ |μ₂| + 1 := abs_add_le μ₂ 1
        have hs'_succ : (s' : ℤ) + 1 = ((m + m : ℕ) : ℤ) := by dsimp [s']; omega
        linarith
      · have ha' : ((μ₁ + (μ₂ + 1) : ℤ) : ZMod 2) = ((μ₁ + μ₂ : ℤ) : ZMod 2) + 1 := by
          push_cast
          ring
        rw [ha', ha, sub_add_cancel]
      · have hb' : μ₁ * ((m - 1 : ℕ) : ℤ) + (μ₂ + 1) * (m : ℤ) =
            (μ₁ * ((m - 1 : ℕ) : ℤ) + μ₂ * (m : ℤ)) + (m : ℤ) := by ring
        rw [hb', hb, sub_add_cancel]

end ZModTwoSpanning

/-! ### Theorem 1.9: Exact Maximum Orders for $\mathbb{Z}_2 \times \mathbb{Z}_{2k}$ -/

section TheoremOneNine

/-- **Theorem 1.9, extremal construction for even $s$** (`main.tex:197-200`):
For even `s ≥ 2` and `k = s ^ 2 / 2`, `ZMod 2 × ZMod (2 * k)` has order `2 * s ^ 2` and admits
the explicit $s$-spanning 2-subset `{(0, 1), (1, s + 1)}` (note that `{(1, s - 1), (1, s + 1)}`
only generates elements whose two coordinates have equal parity modulo `2`). -/
theorem isSpanningSet_zmod_two_sq_of_even {s : ℕ} (hs : 2 ≤ s) (hs_even : Even s) :
    let k := s ^ 2 / 2
    1 ≤ k ∧
      Nat.card (ZMod 2 × ZMod (2 * k)) = 2 * s ^ 2 ∧
      let A : Finset (ZMod 2 × ZMod (2 * k)) :=
        {((0 : ZMod 2), (1 : ZMod (2 * k))), ((1 : ZMod 2), ((s + 1 : ℕ) : ZMod (2 * k)))}
      A.card = 2 ∧ IsSpanningSet s A := by
  rcases hs_even with ⟨t, rfl⟩
  have ht1 : 1 ≤ t := by omega
  intro k
  have hk_eq : k = 2 * t ^ 2 := by
    have hsq : (t + t) ^ 2 = 2 * (2 * t ^ 2) := by ring
    dsimp [k]
    rw [hsq, Nat.mul_div_cancel_left _ (by omega)]
  have hk1 : 1 ≤ k := by rw [hk_eq]; nlinarith
  have h2k_eq : 2 * k = (t + t) ^ 2 := by rw [hk_eq]; ring
  have : NeZero (2 * k) := ⟨by omega⟩
  refine ⟨hk1, ?_, ?_⟩
  · rw [Nat.card_prod, Nat.card_zmod, Nat.card_zmod, h2k_eq]
  · intro A
    have hne : ((0 : ZMod 2), (1 : ZMod (2 * k))) ≠
        ((1 : ZMod 2), ((t + t + 1 : ℕ) : ZMod (2 * k))) := by
      intro heq
      have hfst : (0 : ZMod 2) = (1 : ZMod 2) := congrArg Prod.fst heq
      exact zero_ne_one hfst
    refine ⟨Finset.card_pair hne, ?_⟩
    rw [isSpanningSet_pair_iff]
    intro ⟨a, b⟩
    have h2t_pos : 0 < 2 * t := by omega
    have h2k_2t : 2 * k = (2 * t) * (2 * t) := by rw [hk_eq]; ring
    have hb_lt : b.val < (2 * t) * (2 * t) := h2k_2t ▸ ZMod.val_lt b
    set q : ℤ := ((b.val / (2 * t) : ℕ) : ℤ)
    set r : ℤ := ((b.val % (2 * t) : ℕ) : ℤ)
    have hq0 : 0 ≤ q := Nat.cast_nonneg _
    have hqt : q ≤ 2 * (t : ℤ) - 1 := by
      have hq_lt : b.val / (2 * t) < 2 * t := (Nat.div_lt_iff_lt_mul h2t_pos).mpr hb_lt
      have hq_z : q < ((2 * t : ℕ) : ℤ) := Nat.cast_lt.mpr hq_lt
      push_cast at hq_z
      omega
    have hr0 : 0 ≤ r := Nat.cast_nonneg _
    have hrt : r ≤ 2 * (t : ℤ) - 1 := by
      have hr_lt : b.val % (2 * t) < 2 * t := Nat.mod_lt _ h2t_pos
      have hr_z : r < ((2 * t : ℕ) : ℤ) := Nat.cast_lt.mpr hr_lt
      push_cast at hr_z
      omega
    have hb_decomp : (b.val : ℤ) = q * (2 * (t : ℤ)) + r := by
      have hdm := Nat.div_add_mod b.val (2 * t)
      have hdm_z : ((2 * t * (b.val / (2 * t)) + b.val % (2 * t) : ℕ) : ℤ) = (b.val : ℤ) :=
        congrArg Nat.cast hdm
      push_cast at hdm_z
      change 2 * (t : ℤ) * q + r = (b.val : ℤ) at hdm_z
      linarith
    clear_value q r
    have h2k_z : ((2 * k : ℕ) : ℤ) = 2 * (t : ℤ) * (2 * (t : ℤ)) := by
      exact_mod_cast h2k_2t
    have hcombo_to_span :
        ∀ l₁ l₂ : ℤ,
          |l₁| + |l₂| ≤ ((t + t : ℕ) : ℤ) →
          (l₂ : ZMod 2) = a →
          ((l₁ + l₂ * (2 * (t : ℤ) + 1) : ℤ) : ZMod (2 * k)) =
            ((b.val : ℤ) : ZMod (2 * k)) →
          ∃ l₁' l₂' : ℤ,
            |l₁'| + |l₂'| ≤ ((t + t : ℕ) : ℤ) ∧
            l₁' • ((0 : ZMod 2), (1 : ZMod (2 * k))) +
              l₂' • ((1 : ZMod 2), ((t + t + 1 : ℕ) : ZMod (2 * k))) = (a, b) := by
      intro l₁ l₂ hl ha_eq hb_eq
      refine ⟨l₁, l₂, hl, ?_⟩
      ext
      · simpa [zsmul_eq_mul] using ha_eq
      · have hs_z : (((t + t + 1 : ℕ) : ZMod (2 * k))) =
            ((2 * (t : ℤ) + 1 : ℤ) : ZMod (2 * k)) := by
          push_cast
          ring
        simp only [Prod.snd_add, zsmul_eq_mul]
        change (l₁ : ZMod (2 * k)) * 1 +
          (l₂ : ZMod (2 * k)) * (((t + t + 1 : ℕ) : ZMod (2 * k))) = b
        rw [mul_one, hs_z]
        have hcast :
            ((l₁ : ZMod (2 * k)) + (l₂ : ZMod (2 * k)) * ((2 * (t : ℤ) + 1 : ℤ) : ZMod (2 * k))) =
              ((l₁ + l₂ * (2 * (t : ℤ) + 1) : ℤ) : ZMod (2 * k)) := by
          push_cast
          ring
        rw [hcast, hb_eq, Int.cast_natCast, ZMod.natCast_zmod_val]
    by_cases hqa : (q : ZMod 2) = a
    · by_cases hqr_le : 2 * q - r ≤ 2 * (t : ℤ)
      · refine hcombo_to_span (r - q) q ?_ hqa ?_
        · rcases le_total 0 (r - q) with h1 | h1
          · rw [abs_of_nonneg h1, abs_of_nonneg hq0]
            omega
          · rw [abs_of_nonpos h1, abs_of_nonneg hq0]
            omega
        · have hid : (r - q) + q * (2 * (t : ℤ) + 1) = (b.val : ℤ) := by linarith
          rw [hid]
      · refine hcombo_to_span (r + 2 * (t : ℤ) - q) (q - 2 * (t : ℤ)) ?_ ?_ ?_
        · have hpos1 : 0 ≤ r + 2 * (t : ℤ) - q := by omega
          have hneg2 : q - 2 * (t : ℤ) ≤ 0 := by omega
          rw [abs_of_nonneg hpos1, abs_of_nonpos hneg2]
          omega
        · have hev : Even ((q - 2 * (t : ℤ)) - q) := ⟨-(t : ℤ), by ring⟩
          exact ((intCast_zmod_two_eq_iff_even_sub _ _).mpr hev).trans hqa
        · refine (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ (2 * k)).mpr ?_
          refine ⟨1, ?_⟩
          rw [h2k_z, hb_decomp]
          ring
    · have hq1a : ((q + 1 : ℤ) : ZMod 2) = a := by
        rcases zmod_two_eq_zero_or_one (q : ZMod 2) with hq2 | hq2 <;>
          rcases zmod_two_eq_zero_or_one a with ha2 | ha2
        · exact absurd (hq2.trans ha2.symm) hqa
        · push_cast; rw [hq2, ha2]; decide
        · push_cast; rw [hq2, ha2]; decide
        · exact absurd (hq2.trans ha2.symm) hqa
      by_cases hr_le : r ≤ 2 * q + 2
      · refine hcombo_to_span (r - q - 1) (q + 1 - 2 * (t : ℤ)) ?_ ?_ ?_
        · have hneg2 : q + 1 - 2 * (t : ℤ) ≤ 0 := by omega
          rw [abs_of_nonpos hneg2]
          rcases le_total 0 (r - q - 1) with h1 | h1
          · rw [abs_of_nonneg h1]
            omega
          · rw [abs_of_nonpos h1]
            omega
        · have hev : Even ((q + 1 - 2 * (t : ℤ)) - (q + 1)) := ⟨-(t : ℤ), by ring⟩
          exact ((intCast_zmod_two_eq_iff_even_sub _ _).mpr hev).trans hq1a
        · refine (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ (2 * k)).mpr ?_
          refine ⟨1, ?_⟩
          rw [h2k_z, hb_decomp]
          ring
      · refine hcombo_to_span (r - 2 * (t : ℤ) - q - 1) (q + 1) ?_ hq1a ?_
        · have hneg1 : r - 2 * (t : ℤ) - q - 1 ≤ 0 := by omega
          have hpos2 : 0 ≤ q + 1 := by omega
          rw [abs_of_nonpos hneg1, abs_of_nonneg hpos2]
          omega
        · have hid : (r - 2 * (t : ℤ) - q - 1) + (q + 1) * (2 * (t : ℤ) + 1) =
              (b.val : ℤ) := by linarith
          rw [hid]

/-- **Theorem 1.9, even $s$** (`main.tex:197-200`):
For even `s ≥ 2`, `2 * s ^ 2` is the maximum order of a group of the form `ZMod 2 × ZMod (2 * k)`
(`1 ≤ k`) possessing an $s$-spanning 2-subset. -/
theorem zmod_two_max_order_of_even {s : ℕ} (hs : 2 ≤ s) (hs_even : Even s) :
    (∀ k : ℕ, 1 ≤ k →
      (∃ A : Finset (ZMod 2 × ZMod (2 * k)), A.card = 2 ∧ IsSpanningSet s A) →
        Nat.card (ZMod 2 × ZMod (2 * k)) ≤ 2 * s ^ 2) ∧
    (∃ k : ℕ, 1 ≤ k ∧
      Nat.card (ZMod 2 × ZMod (2 * k)) = 2 * s ^ 2 ∧
      ∃ A : Finset (ZMod 2 × ZMod (2 * k)), A.card = 2 ∧ IsSpanningSet s A) := by
  refine ⟨fun k hk hspan ↦ card_le_two_mul_sq_of_zmod_two hk (by omega) hspan, ?_⟩
  rcases isSpanningSet_zmod_two_sq_of_even hs hs_even with ⟨hk1, hcard, hA_card, hA_span⟩
  exact ⟨s ^ 2 / 2, hk1, hcard, _, hA_card, hA_span⟩

/-- **Theorem 1.9, odd $s$** (`main.tex:197-200`):
For odd `s ≥ 3`, `2 * s ^ 2 - 2` is the maximum order of a group of the form
`ZMod 2 × ZMod (2 * k)` (`1 ≤ k`) possessing an $s$-spanning 2-subset. -/
theorem zmod_two_max_order_of_odd {s : ℕ} (hs : 3 ≤ s) (hs_odd : Odd s) :
    (∀ k : ℕ, 1 ≤ k →
      (∃ A : Finset (ZMod 2 × ZMod (2 * k)), A.card = 2 ∧ IsSpanningSet s A) →
        Nat.card (ZMod 2 × ZMod (2 * k)) ≤ 2 * s ^ 2 - 2) ∧
    (∃ k : ℕ, 1 ≤ k ∧
      Nat.card (ZMod 2 × ZMod (2 * k)) = 2 * s ^ 2 - 2 ∧
      ∃ A : Finset (ZMod 2 × ZMod (2 * k)), A.card = 2 ∧ IsSpanningSet s A) := by
  have h2k_max : 2 * ((s ^ 2 - 1) / 2) = s ^ 2 - 1 := by
    rcases hs_odd with ⟨m, rfl⟩
    have hsq : (2 * m + 1) ^ 2 - 1 = 2 * (2 * m * (m + 1)) := by
      zify [show 1 ≤ (2 * m + 1) ^ 2 by nlinarith]
      ring
    rw [hsq, Nat.mul_div_cancel_left _ (by omega)]
  have hk_max_pos : 1 ≤ (s ^ 2 - 1) / 2 := by
    rcases hs_odd with ⟨m, rfl⟩
    have hsq : (2 * m + 1) ^ 2 - 1 = 2 * (2 * m * (m + 1)) := by
      zify [show 1 ≤ (2 * m + 1) ^ 2 by nlinarith]
      ring
    rw [hsq, Nat.mul_div_cancel_left _ (by omega)]
    nlinarith
  have hcard_max : Nat.card (ZMod 2 × ZMod (2 * ((s ^ 2 - 1) / 2))) = 2 * s ^ 2 - 2 := by
    rw [Nat.card_prod, Nat.card_zmod, Nat.card_zmod, h2k_max]
    have hs_sq : 1 ≤ s ^ 2 := by nlinarith
    omega
  refine ⟨?_, ?_⟩
  · intro k hk hspan
    have hk_le := (exists_isSpanningSet_zmod_two_iff_of_odd hk (by omega) hs_odd).mp hspan
    rw [Nat.card_prod, Nat.card_zmod, Nat.card_zmod]
    have hs_sq : 1 ≤ s ^ 2 := by nlinarith
    omega
  · refine ⟨(s ^ 2 - 1) / 2, hk_max_pos, hcard_max, ?_⟩
    exact (exists_isSpanningSet_zmod_two_iff_of_odd hk_max_pos (by omega) hs_odd).mpr (le_refl _)

/-- Boundary case `s = 1` for Theorem 1.9 (`main.tex:197-200`): no group
`ZMod 2 × ZMod (2 * k)` (`1 ≤ k`) possesses a `1`-spanning 2-subset. -/
theorem not_exists_isSpanningSet_zmod_two_one {k : ℕ} (hk : 1 ≤ k) :
    ¬ ∃ A : Finset (ZMod 2 × ZMod (2 * k)), A.card = 2 ∧ IsSpanningSet 1 A := by
  rw [exists_isSpanningSet_zmod_two_iff_of_odd hk le_rfl (by decide : Odd 1)]
  omega

end TheoremOneNine

end Papers.arxiv_2406_04045
