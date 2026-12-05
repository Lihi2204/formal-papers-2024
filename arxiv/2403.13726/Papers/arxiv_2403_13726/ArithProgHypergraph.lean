module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amanda Montejano, "Rainbow considerations
   around the Hales-Jewett theorem", arXiv:2403.13726, https://arxiv.org/abs/2403.13726.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_13726.UpperChromatic

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Set.Card

/-!
# Arithmetic Progression Hypergraph `P_n^t` (`arXiv:2403.13726`)

Formalizes the arithmetic progression hypergraph `P_n^t` and its balanced upper chromatic number
`\overline{\chi}_b(P_n^t)` from Section 3 of Amanda Montejano's *Rainbow considerations around the
Hales-Jewett theorem* (`arXiv:2403.13726v1`), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2403_13726.arithProgHypergraph`:
  the canonical `Hypergraph ℕ` with vertex set `[1, n] = Set.Icc 1 n` and hyperedges given by
  `t`-term arithmetic progressions `Finset.arithProgs n t`.
- `Papers.arxiv_2403_13726.exists_isBalancedKColoring_arithProgHypergraph_of_dvd`,
  `Papers.arxiv_2403_13726.isBalancedKColoring_arithProgHypergraph_iff`:
  a balanced `k`-coloring of `P_n^t` (`1 ≤ n`) exists if and only if `1 ≤ k` and `k ∣ n`.
- `Papers.arxiv_2403_13726.le_balancedUpperChromatic_arithProgHypergraph_of_lt_of_dvd`,
  `Papers.arxiv_2403_13726.one_le_balancedUpperChromatic_arithProgHypergraph`,
  `Papers.arxiv_2403_13726.two_le_balancedUpperChromatic_arithProgHypergraph_of_even`:
  general divisibility/pigeonhole lower bounds on `\overline{\chi}_b(P_n^t)`.
- `Papers.arxiv_2403_13726.balancedUpperChromatic_arithProgHypergraph_self_le_sub_one`,
  `Papers.arxiv_2403_13726.balancedUpperChromatic_arithProgHypergraph_six_three`:
  strict upper bound `\overline{\chi}_b(P_t^t) ≤ t - 1` (`t ≥ 2`) and exact evaluation
  `\overline{\chi}_b(P_6^3) = 2`.

## Source correspondence

- `main.tex` lines 277–278 (`\label{sec:future}`, Problem 3):
  hypergraph `P_n^t` of `t`-term arithmetic progressions in `[1, n]` and its balanced upper
  chromatic number `\overline{\chi}_b(P_n^t)`.

## Formalization Notes

- In `main.tex:278`, `\overline{\chi}_b(P_n^3) = 2` for `n ≡ 0 (mod 3)` and
  `\lfloor t^2 / 4 \rfloor ≤ \overline{\chi}_b(P_n^t)` for `n ≡ 0 (mod t)` omit necessary
  divisibility and order hypotheses on `n` (balanced `k`-colorings require `k ∣ n`, and `n ≥ 2 * k`
  whenever `k ≥ t ≥ 2`, with stronger block-divisibility conditions such as `6 ∣ n` for `t = 3` and
  `2 * (t ^ 2 / 4) ∣ n` in the cited constructions). Formal disproofs for odd multiples of `3` and
  at `n = t` are given in `Papers.arxiv_2403_13726.Errata` and documented in
  `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2403_13726

open scoped Hypergraph

/-! ### 1. Carrier and Uniformity of `P_n^t` -/

/-- The arithmetic progression hypergraph `P_n^t`, with vertex set `[1, n] = Set.Icc 1 n` and
hyperedge set consisting of all nonconstant `t`-term arithmetic progressions in `[1, n]`. -/
def arithProgHypergraph (n t : ℕ) : Hypergraph ℕ where
  vertexSet := Set.Icc 1 n
  edgeSet := {e : Set ℕ | ∃ Q ∈ Finset.arithProgs n t, (Q : Set ℕ) = e}
  subset_vertexSet_of_mem_edgeSet' := by
    rintro _ ⟨Q, hQ, rfl⟩
    have hsub : (Q : Set ℕ) ⊆ (Finset.Icc 1 n : Set ℕ) :=
      Finset.coe_subset.mpr (Finset.subset_Icc_of_mem_arithProgs hQ)
    simpa [Finset.coe_Icc] using hsub

/-- Definitional unfolding of `arithProgHypergraph`. -/
lemma arithProgHypergraph_def (n t : ℕ) :
    arithProgHypergraph n t =
      { vertexSet := Set.Icc 1 n
        edgeSet := {e : Set ℕ | ∃ Q ∈ Finset.arithProgs n t, (Q : Set ℕ) = e}
        subset_vertexSet_of_mem_edgeSet' := by
          rintro _ ⟨Q, hQ, rfl⟩
          have hsub : (Q : Set ℕ) ⊆ (Finset.Icc 1 n : Set ℕ) :=
            Finset.coe_subset.mpr (Finset.subset_Icc_of_mem_arithProgs hQ)
          simpa [Finset.coe_Icc] using hsub } := by
  rw [arithProgHypergraph]

/-- The vertex set of `arithProgHypergraph n t` is `Set.Icc 1 n`. -/
@[simp]
theorem arithProgHypergraph_vertexSet (n t : ℕ) :
    V(arithProgHypergraph n t) = Set.Icc 1 n := by
  rw [arithProgHypergraph_def]

/-- The hyperedge set of `arithProgHypergraph n t`. -/
theorem arithProgHypergraph_edgeSet (n t : ℕ) :
    E(arithProgHypergraph n t) =
      {e : Set ℕ | ∃ Q ∈ Finset.arithProgs n t, (Q : Set ℕ) = e} := by
  rw [arithProgHypergraph_def]

/-- A `Finset ℕ` coerced to `Set ℕ` is a hyperedge of `arithProgHypergraph n t` iff it belongs
to `Finset.arithProgs n t`. -/
@[simp, grind =]
theorem coe_mem_arithProgHypergraph_edgeSet {n t : ℕ} {Q : Finset ℕ} :
    (Q : Set ℕ) ∈ E(arithProgHypergraph n t) ↔ Q ∈ Finset.arithProgs n t := by
  rw [arithProgHypergraph_edgeSet]
  exact ⟨fun ⟨Q', hQ', hEq⟩ ↦ Finset.coe_injective hEq ▸ hQ', fun hQ ↦ ⟨Q, hQ, rfl⟩⟩

/-- `arithProgHypergraph n t` is `t`-uniform. -/
theorem arithProgHypergraph_isUniform (n t : ℕ) :
    (arithProgHypergraph n t).IsUniform t := by
  rw [Hypergraph.isUniform_def, arithProgHypergraph_edgeSet]
  rintro _ ⟨Q, hQ, rfl⟩
  exact ⟨Q.finite_toSet, by
    rw [Set.ncard_coe_finset]
    exact Finset.card_mem_arithProgs hQ⟩

/-- The vertex set of `arithProgHypergraph n t` is finite. -/
theorem finite_vertexSet_arithProgHypergraph (n t : ℕ) :
    V(arithProgHypergraph n t).Finite := by
  rw [arithProgHypergraph_vertexSet]
  exact Set.finite_Icc 1 n

/-- The order of `arithProgHypergraph n t` is `n`. -/
@[simp]
theorem order_arithProgHypergraph (n t : ℕ) :
    (arithProgHypergraph n t).order = n := by
  rw [Hypergraph.order_def, arithProgHypergraph_vertexSet, ← Finset.coe_Icc,
    Set.ncard_coe_finset, Nat.card_Icc]
  omega

/-! ### 2. Balanced Colorability Divisibility and Bounds on `\overline{\chi}_b(P_n^t)` -/

/-- For all `n, t : ℕ`, `\overline{\chi}_b(P_n^t) ≤ n`. -/
theorem balancedUpperChromatic_arithProgHypergraph_le (n t : ℕ) :
    balancedUpperChromatic (arithProgHypergraph n t) ≤ n := by
  simpa only [order_arithProgHypergraph] using
    balancedUpperChromatic_le_order (finite_vertexSet_arithProgHypergraph n t)

/-- Whenever `1 ≤ n` and `k ∣ n`, partitioning `[1, n]` into `k` contiguous intervals of length
`n / k` produces a balanced `k`-coloring of `arithProgHypergraph n t`. -/
theorem exists_isBalancedKColoring_arithProgHypergraph_of_dvd {n k : ℕ} (hn : 1 ≤ n)
    (hdvd : k ∣ n) (t : ℕ) :
    ∃ c : ℕ → ℕ, IsBalancedKColoring (arithProgHypergraph n t) k c := by
  obtain ⟨m, rfl⟩ := hdvd
  have hm : 1 ≤ m := by
    by_contra hm0
    have h0 : m = 0 := by omega
    rw [h0, mul_zero] at hn
    omega
  let c : ℕ → ℕ := fun x ↦ (x - 1) / m
  refine ⟨c, ?_⟩
  rw [isBalancedKColoring_iff, arithProgHypergraph_vertexSet]
  have himg : c '' Set.Icc 1 (k * m) = (Finset.range k : Set ℕ) := by
    ext y
    simp only [Set.mem_image, Set.mem_Icc, Finset.coe_range, Set.mem_Iio, c]
    constructor
    · rintro ⟨x, ⟨hx1, hxk⟩, rfl⟩
      exact (Nat.div_lt_iff_lt_mul hm).mpr (by omega)
    · intro hy
      refine ⟨y * m + 1, ⟨by omega, ?_⟩, ?_⟩
      · have hy1 : y + 1 ≤ k := by omega
        calc y * m + 1 ≤ y * m + m := by omega
          _ = (y + 1) * m := by ring
          _ ≤ k * m := Nat.mul_le_mul_right m hy1
      · simp only [add_tsub_cancel_right]
        exact Nat.mul_div_cancel y hm
  have hpre : ∀ y < k,
      Set.Icc 1 (k * m) ∩ c ⁻¹' {y} = (Finset.Icc (y * m + 1) ((y + 1) * m) : Set ℕ) := by
    intro y hy
    ext x
    simp only [Set.mem_inter_iff, Set.mem_Icc, Set.mem_preimage, Set.mem_singleton_iff,
      Finset.coe_Icc, c]
    constructor
    · rintro ⟨⟨hx1, hxk⟩, hdiv⟩
      have hlt : x - 1 < (y + 1) * m := (Nat.div_lt_iff_lt_mul hm).mp (by omega)
      have hge : y * m ≤ x - 1 := (Nat.le_div_iff_mul_le hm).mp (by omega)
      omega
    · rintro ⟨hlo, hhi⟩
      have hhi_km : (y + 1) * m ≤ k * m := Nat.mul_le_mul_right m (by omega)
      refine ⟨⟨by omega, by omega⟩, le_antisymm ?_ ?_⟩
      · exact Nat.lt_add_one_iff.mp ((Nat.div_lt_iff_lt_mul hm).mpr (by omega))
      · exact (Nat.le_div_iff_mul_le hm).mpr (by omega)
  refine ⟨?_, ?_⟩
  · rw [himg, Set.encard_coe_eq_coe_finsetCard, Finset.card_range]
  · rw [himg, Finset.coe_range]
    intro y₁ hy₁ y₂ hy₂
    rw [hpre y₁ hy₁, hpre y₂ hy₂, Set.encard_coe_eq_coe_finsetCard,
      Set.encard_coe_eq_coe_finsetCard, Nat.card_Icc, Nat.card_Icc]
    have h1 : (y₁ + 1) * m + 1 - (y₁ * m + 1) = m := by
      have : (y₁ + 1) * m = y₁ * m + m := by ring
      omega
    have h2 : (y₂ + 1) * m + 1 - (y₂ * m + 1) = m := by
      have : (y₂ + 1) * m = y₂ * m + m := by ring
      omega
    rw [h1, h2]

/-- For `1 ≤ n`, `arithProgHypergraph n t` admits a balanced `k`-coloring if and only if `k ∣ n`. -/
theorem isBalancedKColoring_arithProgHypergraph_iff {n k : ℕ} (hn : 1 ≤ n) (t : ℕ) :
    (∃ c : ℕ → ℕ, IsBalancedKColoring (arithProgHypergraph n t) k c) ↔ k ∣ n := by
  constructor
  · rintro ⟨c, hc⟩
    have hvne : V(arithProgHypergraph n t).Nonempty := ⟨1, by simp [hn]⟩
    exact (order_arithProgHypergraph n t) ▸
      (hc.dvd_order (finite_vertexSet_arithProgHypergraph n t) hvne).2
  · intro hdvd
    exact exists_isBalancedKColoring_arithProgHypergraph_of_dvd hn hdvd t

/-- Whenever `1 ≤ n`, `k < t`, and `k ∣ n`, `arithProgHypergraph n t` admits a balanced
rainbow-free `k`-coloring. -/
theorem isBalancedRainbowFreeColorable_arithProgHypergraph_of_lt_of_dvd {n t k : ℕ} (hn : 1 ≤ n)
    (hlt : k < t) (hdvd : k ∣ n) :
    IsBalancedRainbowFreeColorable (arithProgHypergraph n t) k := by
  obtain ⟨c, hbal⟩ := exists_isBalancedKColoring_arithProgHypergraph_of_dvd hn hdvd t
  refine isBalancedRainbowFreeColorable_iff.mpr ⟨c, hbal,
    IsHypergraphRainbowFree.of_encard_image_lt_of_isUniform
      (arithProgHypergraph_isUniform n t) ?_⟩
  rw [(isBalancedKColoring_iff.mp hbal).1]
  exact Nat.cast_lt.mpr hlt

/-- Whenever `1 ≤ n`, `k < t`, and `k ∣ n`, `k ≤ \overline{\chi}_b(P_n^t)`. -/
theorem le_balancedUpperChromatic_arithProgHypergraph_of_lt_of_dvd {n t k : ℕ} (hn : 1 ≤ n)
    (hlt : k < t) (hdvd : k ∣ n) :
    k ≤ balancedUpperChromatic (arithProgHypergraph n t) :=
  le_balancedUpperChromatic (finite_vertexSet_arithProgHypergraph n t)
    (isBalancedRainbowFreeColorable_arithProgHypergraph_of_lt_of_dvd hn hlt hdvd)

/-- Whenever `1 ≤ n` and `2 ≤ t`, the constant `1`-coloring witnesses
`1 ≤ balancedUpperChromatic (arithProgHypergraph n t)`. -/
theorem one_le_balancedUpperChromatic_arithProgHypergraph {n t : ℕ} (hn : 1 ≤ n) (ht : 2 ≤ t) :
    1 ≤ balancedUpperChromatic (arithProgHypergraph n t) :=
  le_balancedUpperChromatic_arithProgHypergraph_of_lt_of_dvd hn ht (one_dvd n)

/-- Whenever `n ≥ 2` is even and `t ≥ 3`, `2 ≤ balancedUpperChromatic (arithProgHypergraph n t)`
(in particular for `t = 3` whenever `6 ∣ n` and `n ≥ 6`). -/
theorem two_le_balancedUpperChromatic_arithProgHypergraph_of_even {n t : ℕ} (hn : 2 ≤ n)
    (heven : Even n) (ht : 3 ≤ t) :
    2 ≤ balancedUpperChromatic (arithProgHypergraph n t) :=
  le_balancedUpperChromatic_arithProgHypergraph_of_lt_of_dvd (by omega) ht
    (even_iff_two_dvd.mp heven)

/-- Whenever `2 ≤ t`, the full-interval progression `[1, t]` prevents any `t`-coloring of `P_t^t`
from being rainbow-free, so `\overline{\chi}_b(P_t^t) ≤ t - 1`. -/
theorem balancedUpperChromatic_arithProgHypergraph_self_le_sub_one {t : ℕ} (ht : 2 ≤ t) :
    balancedUpperChromatic (arithProgHypergraph t t) ≤ t - 1 := by
  have hle : balancedUpperChromatic (arithProgHypergraph t t) ≤ t :=
    balancedUpperChromatic_arithProgHypergraph_le t t
  set K : ℕ := balancedUpperChromatic (arithProgHypergraph t t)
  by_contra hgt
  have hKt : K = t := by omega
  have hne : {k : ℕ | IsBalancedRainbowFreeColorable (arithProgHypergraph t t) k}.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have hK0 : K = 0 := by
      simp only [K, balancedUpperChromatic_def, hemp, csSup_empty, Nat.bot_eq_zero]
    omega
  have hmem := balancedUpperChromatic_mem (finite_vertexSet_arithProgHypergraph t t) hne
  change IsBalancedRainbowFreeColorable (arithProgHypergraph t t) K at hmem
  rw [hKt] at hmem
  obtain ⟨c, hbal, hrf⟩ := isBalancedRainbowFreeColorable_iff.mp hmem
  have hS : (((Finset.Icc 1 t).image c : Finset ℕ) : Set ℕ) =
      c '' V(arithProgHypergraph t t) := by
    rw [arithProgHypergraph_vertexSet, ← Finset.coe_Icc, Finset.coe_image]
  have hcard : ((Finset.Icc 1 t).image c).card = (Finset.Icc 1 t).card := by
    have henc : ((((Finset.Icc 1 t).image c).card : ℕ) : ℕ∞) = ((t : ℕ) : ℕ∞) := by
      rw [← Set.encard_coe_eq_coe_finsetCard, hS, (isBalancedKColoring_iff.mp hbal).1]
    have ht_eq : ((Finset.Icc 1 t).image c).card = t := Nat.cast_injective henc
    rw [ht_eq, Nat.card_Icc]
    omega
  have hinjIcc : Set.InjOn c (Finset.Icc 1 t : Set ℕ) := Finset.card_image_iff.mp hcard
  have hQ : Finset.arithProg 1 1 t ∈ Finset.arithProgs t t :=
    Finset.mem_arithProgs.mpr ⟨by omega, 1, 1, le_rfl, le_rfl, by omega, rfl⟩
  apply isHypergraphRainbowFree_iff.mp hrf _ (coe_mem_arithProgHypergraph_edgeSet.mpr hQ)
  exact hinjIcc.mono (Finset.coe_subset.mpr (Finset.subset_Icc_of_mem_arithProgs hQ))

/-! ### 3. Exact Evaluation `\overline{\chi}_b(P_6^3) = 2` -/

private lemma not_rainbowFree_six_three_of_card_three {c : ℕ → ℕ}
    (hbal : IsBalancedKColoring (arithProgHypergraph 6 3) 3 c) :
    ¬ IsHypergraphRainbowFree (arithProgHypergraph 6 3) c := by
  intro hrf
  have hno_inj : ∀ a d : ℕ, 1 ≤ a → 1 ≤ d → a + 2 * d ≤ 6 →
      c a = c (a + d) ∨ c a = c (a + 2 * d) ∨ c (a + d) = c (a + 2 * d) := by
    intro a d ha hd hle
    have hQ : Finset.arithProg a d 3 ∈ Finset.arithProgs 6 3 :=
      Finset.mem_arithProgs.mpr ⟨by decide, a, d, ha, hd, hle, rfl⟩
    have hmem : ((Finset.arithProg a d 3 : Finset ℕ) : Set ℕ) ∈ E(arithProgHypergraph 6 3) :=
      coe_mem_arithProgHypergraph_edgeSet.mpr hQ
    have hni := isHypergraphRainbowFree_iff.mp hrf _ hmem
    by_contra hdiff
    push Not at hdiff
    rcases hdiff with ⟨h01, h02, h12⟩
    apply hni
    intro x hx y hy hxy
    rcases Finset.mem_arithProg.mp (Finset.mem_coe.mp hx) with ⟨tx, htx, rfl⟩
    rcases Finset.mem_arithProg.mp (Finset.mem_coe.mp hy) with ⟨ty, hty, rfl⟩
    have htx_cases : tx = 0 ∨ tx = 1 ∨ tx = 2 := by omega
    have hty_cases : ty = 0 ∨ ty = 1 ∨ ty = 2 := by omega
    rcases htx_cases with rfl | rfl | rfl <;> rcases hty_cases with rfl | rfl | rfl <;>
      simp only [zero_mul, one_mul, add_zero] at hxy ⊢
    · exact absurd hxy h01
    · exact absurd hxy h02
    · exact absurd hxy.symm h01
    · exact absurd hxy h12
    · exact absurd hxy.symm h02
    · exact absurd hxy.symm h12
  have h123 := hno_inj 1 1 (by decide) (by decide) (by decide)
  have h234 := hno_inj 2 1 (by decide) (by decide) (by decide)
  have h345 := hno_inj 3 1 (by decide) (by decide) (by decide)
  have h135 := hno_inj 1 2 (by decide) (by decide) (by decide)
  have hpair_card : ∀ x ∈ Finset.Icc 1 6,
      ((Finset.Icc 1 6).filter (fun z ↦ c z = c x)).card = 2 := by
    intro x hx
    have hxV : x ∈ V(arithProgHypergraph 6 3) := by
      rw [arithProgHypergraph_vertexSet, ← Finset.coe_Icc]
      exact Finset.mem_coe.mpr hx
    let S : Finset ℕ := (Finset.Icc 1 6).image c
    have hS : (S : Set ℕ) = c '' V(arithProgHypergraph 6 3) := by
      rw [arithProgHypergraph_vertexSet, ← Finset.coe_Icc, Finset.coe_image]
    have hScard : S.card = 3 := by
      have henc : ((S.card : ℕ) : ℕ∞) = ((3 : ℕ) : ℕ∞) := by
        rw [← Set.encard_coe_eq_coe_finsetCard, hS, (isBalancedKColoring_iff.mp hbal).1]
      exact Nat.cast_injective henc
    have hmaps : ∀ z ∈ Finset.Icc 1 6, c z ∈ S := fun z hz ↦ Finset.mem_image_of_mem c hz
    have hfib : ∀ y ∈ S,
        ((Finset.Icc 1 6).filter (fun z ↦ c z = y)).card =
          ((Finset.Icc 1 6).filter (fun z ↦ c z = c x)).card := by
      intro y hy
      have hy_mem : y ∈ c '' V(arithProgHypergraph 6 3) := hS ▸ Finset.mem_coe.mpr hy
      have hx_mem : c x ∈ c '' V(arithProgHypergraph 6 3) := Set.mem_image_of_mem c hxV
      have henc := (isBalancedKColoring_iff.mp hbal).2 y hy_mem (c x) hx_mem
      have hcoe : ∀ w : ℕ,
          (((Finset.Icc 1 6).filter (fun z ↦ c z = w) : Finset ℕ) : Set ℕ) =
            V(arithProgHypergraph 6 3) ∩ c ⁻¹' {w} := by
        intro w
        ext z
        simp [arithProgHypergraph_vertexSet]
      rw [← hcoe y, ← hcoe (c x), Set.encard_coe_eq_coe_finsetCard,
        Set.encard_coe_eq_coe_finsetCard] at henc
      exact Nat.cast_injective henc
    have hsum : (Finset.Icc 1 6).card =
        S.card * ((Finset.Icc 1 6).filter (fun z ↦ c z = c x)).card := by
      rw [Finset.card_eq_sum_card_fiberwise hmaps, Finset.sum_congr rfl hfib,
        Finset.sum_const, Nat.nsmul_eq_mul]
    have h6 : (Finset.Icc 1 6).card = 6 := by decide
    rw [h6, hScard] at hsum
    omega
  have hno_triple : ∀ x y z : ℕ, x ∈ Finset.Icc 1 6 → y ∈ Finset.Icc 1 6 → z ∈ Finset.Icc 1 6 →
      x ≠ y → x ≠ z → y ≠ z → ¬ (c x = c y ∧ c x = c z) := by
    intro x y z hx hy hz hxy hxz hyz ⟨heq1, heq2⟩
    have hsub : ({x, y, z} : Finset ℕ) ⊆ (Finset.Icc 1 6).filter (fun w ↦ c w = c x) := by
      intro w hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl
      · exact Finset.mem_filter.mpr ⟨hx, rfl⟩
      · exact Finset.mem_filter.mpr ⟨hy, heq1.symm⟩
      · exact Finset.mem_filter.mpr ⟨hz, heq2.symm⟩
    have h3 : ({x, y, z} : Finset ℕ).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hxy, hxz]), Finset.card_pair hyz]
    have hle := (Finset.card_le_card hsub).trans_eq (hpair_card x hx)
    omega
  have hpartner : ∀ x ∈ Finset.Icc 1 6, ∃ y ∈ Finset.Icc 1 6, y ≠ x ∧ c y = c x := by
    intro x hx
    let F : Finset ℕ := (Finset.Icc 1 6).filter (fun z ↦ c z = c x)
    have hc2 : F.card = 2 := hpair_card x hx
    have hxF : x ∈ F := Finset.mem_filter.mpr ⟨hx, rfl⟩
    have herase : (F.erase x).card = 1 := by
      rw [Finset.card_erase_of_mem hxF, hc2]
    obtain ⟨y, hy⟩ := Finset.card_pos.mp (by rw [herase]; decide)
    rcases Finset.mem_erase.mp hy with ⟨hyx, hyf⟩
    exact ⟨y, (Finset.mem_filter.mp hyf).1, hyx, (Finset.mem_filter.mp hyf).2⟩
  obtain ⟨y₁, hy₁, hy₁_ne, hy₁_eq⟩ := hpartner 1 (by decide)
  have hy₁_cases : y₁ = 2 ∨ y₁ = 3 ∨ y₁ = 4 ∨ y₁ = 5 ∨ y₁ = 6 := by
    have hmem := Finset.mem_Icc.mp hy₁
    omega
  have huniq : ∀ a b z : ℕ, a ∈ Finset.Icc 1 6 → b ∈ Finset.Icc 1 6 → z ∈ Finset.Icc 1 6 →
      a ≠ b → z ≠ a → z ≠ b → c a = c b → c z ≠ c a :=
    fun a b z ha hb hz hab hza hzb hcab hcz ↦
      hno_triple a b z ha hb hz hab hza.symm hzb.symm ⟨hcab, hcz.symm⟩
  rcases hy₁_cases with rfl | rfl | rfl | rfl | rfl
  · have hc31 : c 1 ≠ c 3 := fun h ↦
      huniq 1 2 3 (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) hy₁_eq.symm h.symm
    have hc51 : c 1 ≠ c 5 := fun h ↦
      huniq 1 2 5 (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) hy₁_eq.symm h.symm
    have hc42 : c 2 ≠ c 4 := fun h ↦
      huniq 1 2 4 (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) hy₁_eq.symm (hy₁_eq ▸ h.symm)
    have hc32 : c 2 ≠ c 3 := fun h ↦ hc31 (hy₁_eq.symm.trans h)
    have hc35 : c 3 = c 5 := by
      rcases h135 with h | h | h
      · exact absurd h hc31
      · exact absurd h hc51
      · exact h
    have hc34 : c 3 = c 4 := by
      rcases h234 with h | h | h
      · exact absurd h hc32
      · exact absurd h hc42
      · exact h
    exact hno_triple 3 5 4 (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) ⟨hc35, hc34⟩
  · have hc23 : c 2 ≠ c 3 := fun h ↦
      huniq 1 3 2 (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) hy₁_eq.symm (h.trans hy₁_eq)
    have hc43 : c 3 ≠ c 4 := fun h ↦
      huniq 1 3 4 (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) hy₁_eq.symm (h.symm.trans hy₁_eq)
    have hc53 : c 3 ≠ c 5 := fun h ↦
      huniq 1 3 5 (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) hy₁_eq.symm (h.symm.trans hy₁_eq)
    have hc24 : c 2 = c 4 := by
      rcases h234 with h | h | h
      · exact absurd h hc23
      · exact h
      · exact absurd h hc43
    have hc45 : c 4 = c 5 := by
      rcases h345 with h | h | h
      · exact absurd h hc43
      · exact absurd h hc53
      · exact h
    exact hno_triple 4 2 5 (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) ⟨hc24.symm, hc45⟩
  · have hc21 : c 1 ≠ c 2 := fun h ↦
      huniq 1 4 2 (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) hy₁_eq.symm h.symm
    have hc31 : c 1 ≠ c 3 := fun h ↦
      huniq 1 4 3 (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) hy₁_eq.symm h.symm
    have hc51 : c 1 ≠ c 5 := fun h ↦
      huniq 1 4 5 (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) hy₁_eq.symm h.symm
    have hc23 : c 2 = c 3 := by
      rcases h123 with h | h | h
      · exact absurd h hc21
      · exact absurd h hc31
      · exact h
    have hc35 : c 3 = c 5 := by
      rcases h135 with h | h | h
      · exact absurd h hc31
      · exact absurd h hc51
      · exact h
    exact hno_triple 3 2 5 (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) ⟨hc23.symm, hc35⟩
  · have hc21 : c 1 ≠ c 2 := fun h ↦
      huniq 1 5 2 (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) hy₁_eq.symm h.symm
    have hc31 : c 1 ≠ c 3 := fun h ↦
      huniq 1 5 3 (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) hy₁_eq.symm h.symm
    have hc35 : c 3 ≠ c 5 := fun h ↦ hc31 (hy₁_eq.symm.trans h.symm)
    have hc45 : c 4 ≠ c 5 := fun h ↦
      huniq 1 5 4 (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) hy₁_eq.symm (h.trans hy₁_eq)
    have hc23 : c 2 = c 3 := by
      rcases h123 with h | h | h
      · exact absurd h hc21
      · exact absurd h hc31
      · exact h
    have hc34 : c 3 = c 4 := by
      rcases h345 with h | h | h
      · exact h
      · exact absurd h hc35
      · exact absurd h hc45
    exact hno_triple 3 2 4 (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) ⟨hc23.symm, hc34⟩
  · have hc21 : c 1 ≠ c 2 := fun h ↦
      huniq 1 6 2 (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) hy₁_eq.symm h.symm
    have hc31 : c 1 ≠ c 3 := fun h ↦
      huniq 1 6 3 (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) hy₁_eq.symm h.symm
    have hc51 : c 1 ≠ c 5 := fun h ↦
      huniq 1 6 5 (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) hy₁_eq.symm h.symm
    have hc23 : c 2 = c 3 := by
      rcases h123 with h | h | h
      · exact absurd h hc21
      · exact absurd h hc31
      · exact h
    have hc35 : c 3 = c 5 := by
      rcases h135 with h | h | h
      · exact absurd h hc31
      · exact absurd h hc51
      · exact h
    exact hno_triple 3 2 5 (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) ⟨hc23.symm, hc35⟩

/-- Exact evaluation on `P_6^3`: `\overline{\chi}_b(P_6^3) = 2`. -/
theorem balancedUpperChromatic_arithProgHypergraph_six_three :
    balancedUpperChromatic (arithProgHypergraph 6 3) = 2 := by
  have hge : 2 ≤ balancedUpperChromatic (arithProgHypergraph 6 3) :=
    two_le_balancedUpperChromatic_arithProgHypergraph_of_even (by decide) ⟨3, rfl⟩ (by decide)
  have hne : {k : ℕ | IsBalancedRainbowFreeColorable (arithProgHypergraph 6 3) k}.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    rw [balancedUpperChromatic_def, hemp, csSup_empty, Nat.bot_eq_zero] at hge
    omega
  have hmem := balancedUpperChromatic_mem (finite_vertexSet_arithProgHypergraph 6 3) hne
  have hvne : V(arithProgHypergraph 6 3).Nonempty := ⟨1, by simp⟩
  obtain ⟨_, hdvd⟩ := hmem.dvd_order (finite_vertexSet_arithProgHypergraph 6 3) hvne
  rw [order_arithProgHypergraph] at hdvd
  set K : ℕ := balancedUpperChromatic (arithProgHypergraph 6 3)
  have hle6 : K ≤ 6 := Nat.le_of_dvd (by decide) hdvd
  have hcases : K = 2 ∨ K = 3 ∨ K = 6 := by
    have hrange : K = 2 ∨ K = 3 ∨ K = 4 ∨ K = 5 ∨ K = 6 := by omega
    rcases hrange with hK | hK | hK | hK | hK
    · exact Or.inl hK
    · exact Or.inr (Or.inl hK)
    · rw [hK] at hdvd; exact absurd hdvd (by decide)
    · rw [hK] at hdvd; exact absurd hdvd (by decide)
    · exact Or.inr (Or.inr hK)
  rcases hcases with hK2 | hK3 | hK6
  · exact hK2
  · exfalso
    rw [hK3] at hmem
    obtain ⟨c, hbal, hrf⟩ := isBalancedRainbowFreeColorable_iff.mp hmem
    exact not_rainbowFree_six_three_of_card_three hbal hrf
  · exfalso
    rw [hK6] at hmem
    obtain ⟨c, hbal, hrf⟩ := isBalancedRainbowFreeColorable_iff.mp hmem
    have hS : (((Finset.Icc 1 6).image c : Finset ℕ) : Set ℕ) =
        c '' V(arithProgHypergraph 6 3) := by
      rw [arithProgHypergraph_vertexSet, ← Finset.coe_Icc, Finset.coe_image]
    have hcard : ((Finset.Icc 1 6).image c).card = (Finset.Icc 1 6).card := by
      have henc : ((((Finset.Icc 1 6).image c).card : ℕ) : ℕ∞) = ((6 : ℕ) : ℕ∞) := by
        rw [← Set.encard_coe_eq_coe_finsetCard, hS, (isBalancedKColoring_iff.mp hbal).1]
      have h6 : ((Finset.Icc 1 6).image c).card = 6 := Nat.cast_injective henc
      rw [h6]
      decide
    have hinjIcc : Set.InjOn c (Finset.Icc 1 6 : Set ℕ) := Finset.card_image_iff.mp hcard
    have hQ : Finset.arithProg 1 1 3 ∈ Finset.arithProgs 6 3 :=
      Finset.mem_arithProgs.mpr ⟨by decide, 1, 1, by decide, by decide, by decide, rfl⟩
    apply isHypergraphRainbowFree_iff.mp hrf _ (coe_mem_arithProgHypergraph_edgeSet.mpr hQ)
    exact hinjIcc.mono (Finset.coe_subset.mpr (Finset.subset_Icc_of_mem_arithProgs hQ))

end Papers.arxiv_2403_13726
