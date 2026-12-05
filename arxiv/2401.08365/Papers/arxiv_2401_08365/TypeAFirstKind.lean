module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eli Bagno, David Garber, "Combinatorics of
   q,r-analogues of Stirling numbers of type B", arXiv:2401.08365,
   https://arxiv.org/abs/2401.08365, DOI: https://doi.org/10.1016/j.disc.2025.114876. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_08365.Basic
public import PaperLib.Combinatorics.Enumerative.Twelvefold
public import PaperLib.Combinatorics.Enumerative.Stirling
public import Mathlib.Data.Fin.VecNotation

/-!
# Type A Restricted Growth Words of the First Kind and Bijection $\Phi^A$

This module formalizes the type $A$ restricted growth words of the first kind $R_{(i)}^A(n, k)$ and
the cycle-structure bijection $\Phi^A$ with $S_n$ from Eli Bagno and David Garber, *Combinatorics of
$q,r$-analogues of Stirling numbers of type $B$* (`arXiv:2401.08365`), proved under standard Lean
axioms. The $q$- and $q,r$-Stirling realizations for $\mathrm{inv}_A$ are developed in
`TypeAFirstQStirling`.

## Main declarations

- `Papers.arxiv_2401_08365.ascPochhammer_eq_sum_Icc_stirlingFirst`: rising factorial transition
  formula for unsigned Stirling numbers of the first kind.
- `Papers.arxiv_2401_08365.IsTypeARGWordFirst`, `Papers.arxiv_2401_08365.typeARGWordFirstMax`,
  `Papers.arxiv_2401_08365.typeARGWordsFirst`: repaired type $A$ restricted growth words of the
  first kind $R_{(i)}^A(n, k)$ and their block-interval and strictly increasing leader structure.
- `Papers.arxiv_2401_08365.phiA`, `Papers.arxiv_2401_08365.phiAInv`,
  `Papers.arxiv_2401_08365.phiAEquiv`, `Papers.arxiv_2401_08365.card_typeARGWordsFirst`:
  standard-form cycle encoding $\Phi^A$, its inverse, the equivalence with permutations in $S_n$
  having $k$ cycles, the enumeration $|R_{(i)}^A(n, k)| = s(n, k)$, and the $S_9$ worked example
  (`examRGA1Perm`, `examRGA1Word`).

## Source correspondence

- `main.tex`, lines 113–120: rising
  factorial transition identity for $s(n, k)$.
- `main.tex`, lines 474–506 (Section 4.1.1): type $A$ RG-words of the first kind, $\Phi^A$, and
  $S_9$ example.

## Formalization Notes

- In `main.tex`, lines 478–492 (`\label{definition of RGA}` in
  `arXiv:2401.08365`), conditions (1)–(3b) omit pairwise distinctness (`Function.Injective ω`) of
  the pairs in $\omega$: for $n = 3, k = 1$, the non-injective word $((1,1), (1,2), (1,2))$
  satisfies literal conditions (1)–(3b) (`exists_not_injective_literal_typeARGWordFirst`), which
  would break both the bijection $\Phi^A$ with $S_3$ and the $q$-Stirling recurrence at
  $(n, k) = (3, 1)$. Including `Function.Injective ω` in `IsTypeARGWordFirst` restores the
  intended cycle-position words.
-/

public section

namespace Papers.arxiv_2401_08365

open scoped Finset
open Polynomial

/-! ### Classical unsigned Stirling transition identity -/

/-- For $n \ge 1$, the rising factorial $X(X+1)\cdots(X+n-1)$ expands over $1 \le k \le n$ with
unsigned Stirling numbers of the first kind as coefficients. -/
theorem ascPochhammer_eq_sum_Icc_stirlingFirst {R : Type*} [Semiring R] {n : ℕ} (hn : 1 ≤ n) :
    ascPochhammer R n =
      ∑ k ∈ Finset.Icc 1 n, C (Nat.stirlingFirst n k : R) * (X : R[X]) ^ k := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [ascPochhammer_eq_sum_C_stirlingFirst, Finset.sum_range_succ', Nat.stirlingFirst_succ_zero,
    Nat.cast_zero, map_zero, zero_mul, add_zero]
  have hIcc : Finset.Icc 1 (m + 1) = (Finset.range (m + 1)).map
      ⟨(· + 1), Nat.succ_injective⟩ := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_map, Finset.mem_range]
    exact ⟨fun hk ↦ ⟨k - 1, by omega, by dsimp; omega⟩,
      by rintro ⟨a, ha, rfl⟩; dsimp; omega⟩
  rw [hIcc, Finset.sum_map]
  rfl

/-! ### Type A restricted growth words of the first kind -/

/-- Repaired restricted growth word of type $A$ of the first kind on $\Sigma_{(i)}^A = [1, n]^2$,
requiring alphabet bounds, injectivity of pairs, $\omega_0 = (1, 1)$ when $n > 0$, restricted
growth of first coordinates, $j_t = 1$ at each new maximum, and existence of $(i_t, j_t - 1)$
whenever $i_t$ does not exceed the preceding maximum. -/
def IsTypeARGWordFirst {n : ℕ} (ω : Fin n → ℕ × ℕ) : Prop :=
  (∀ t : Fin n, 1 ≤ (ω t).1 ∧ (ω t).1 ≤ n ∧ 1 ≤ (ω t).2 ∧ (ω t).2 ≤ n) ∧
  Function.Injective ω ∧
  (∀ h0 : 0 < n, ω ⟨0, h0⟩ = (1, 1)) ∧
  (∀ t : Fin n, 0 < t.val →
    (ω t).1 ≤ (Finset.univ.filter (· < t)).sup (fun s ↦ (ω s).1) + 1) ∧
  (∀ t : Fin n, 0 < t.val →
    (ω t).1 = (Finset.univ.filter (· < t)).sup (fun s ↦ (ω s).1) + 1 → (ω t).2 = 1) ∧
  (∀ t : Fin n, 0 < t.val →
    (ω t).1 ≤ (Finset.univ.filter (· < t)).sup (fun s ↦ (ω s).1) →
      ∃ s : Fin n, ω s = ((ω t).1, (ω t).2 - 1))

/-- Unfolding characterization of `IsTypeARGWordFirst`. -/
@[simp]
theorem isTypeARGWordFirst_iff {n : ℕ} {ω : Fin n → ℕ × ℕ} :
    IsTypeARGWordFirst ω ↔
      (∀ t : Fin n, 1 ≤ (ω t).1 ∧ (ω t).1 ≤ n ∧ 1 ≤ (ω t).2 ∧ (ω t).2 ≤ n) ∧
      Function.Injective ω ∧
      (∀ h0 : 0 < n, ω ⟨0, h0⟩ = (1, 1)) ∧
      (∀ t : Fin n, 0 < t.val →
        (ω t).1 ≤ (Finset.univ.filter (· < t)).sup (fun s ↦ (ω s).1) + 1) ∧
      (∀ t : Fin n, 0 < t.val →
        (ω t).1 = (Finset.univ.filter (· < t)).sup (fun s ↦ (ω s).1) + 1 → (ω t).2 = 1) ∧
      (∀ t : Fin n, 0 < t.val →
        (ω t).1 ≤ (Finset.univ.filter (· < t)).sup (fun s ↦ (ω s).1) →
          ∃ s : Fin n, ω s = ((ω t).1, (ω t).2 - 1)) := by rfl

/-- Computable decidability of `IsTypeARGWordFirst`. -/
instance instDecidablePredIsTypeARGWordFirst {n : ℕ} : DecidablePred (@IsTypeARGWordFirst n) :=
  fun ω ↦ decidable_of_iff
    ((∀ t : Fin n, 1 ≤ (ω t).1 ∧ (ω t).1 ≤ n ∧ 1 ≤ (ω t).2 ∧ (ω t).2 ≤ n) ∧
      (∀ s t : Fin n, ω s = ω t → s = t) ∧
      (if h0 : 0 < n then ω ⟨0, h0⟩ = (1, 1) else True) ∧
      (∀ t : Fin n, 0 < t.val →
        (ω t).1 ≤ (Finset.univ.filter (· < t)).sup (fun s ↦ (ω s).1) + 1) ∧
      (∀ t : Fin n, 0 < t.val →
        (ω t).1 = (Finset.univ.filter (· < t)).sup (fun s ↦ (ω s).1) + 1 → (ω t).2 = 1) ∧
      (∀ t : Fin n, 0 < t.val →
        (ω t).1 ≤ (Finset.univ.filter (· < t)).sup (fun s ↦ (ω s).1) →
          ∃ s : Fin n, ω s = ((ω t).1, (ω t).2 - 1)))
    (by
      rw [isTypeARGWordFirst_iff]
      refine and_congr_right fun _ ↦ and_congr Iff.rfl (and_congr ?_ Iff.rfl)
      by_cases h0 : 0 < n <;> simp [h0])

/-- Maximum first coordinate $\max_t i_t$ of a word $\omega : \mathrm{Fin}\,n \to \mathbb{N}^2$. -/
def typeARGWordFirstMax {n : ℕ} (ω : Fin n → ℕ × ℕ) : ℕ :=
  Finset.univ.sup (fun t ↦ (ω t).1)

/-- Definitional unfolding of `typeARGWordFirstMax`. -/
theorem typeARGWordFirstMax_def {n : ℕ} (ω : Fin n → ℕ × ℕ) :
    typeARGWordFirstMax ω = Finset.univ.sup (fun t ↦ (ω t).1) := by rfl

/-- The finite set $R_{(i)}^A(n, k)$ of type $A$ restricted growth words of the first kind of
length $n$ whose maximum first coordinate equals $k$. -/
def typeARGWordsFirst (n k : ℕ) : Finset (Fin n → ℕ × ℕ) :=
  (Fintype.piFinset fun _ : Fin n ↦ Finset.Icc 1 n ×ˢ Finset.Icc 1 n).filter
    fun ω ↦ IsTypeARGWordFirst ω ∧ typeARGWordFirstMax ω = k

/-- Definitional unfolding of `typeARGWordsFirst`. -/
theorem typeARGWordsFirst_def (n k : ℕ) :
    typeARGWordsFirst n k =
      (Fintype.piFinset fun _ : Fin n ↦ Finset.Icc 1 n ×ˢ Finset.Icc 1 n).filter
        fun ω ↦ IsTypeARGWordFirst ω ∧ typeARGWordFirstMax ω = k := by rfl

/-- Membership in `typeARGWordsFirst n k` is equivalent to `IsTypeARGWordFirst` together with
`typeARGWordFirstMax ω = k`. -/
@[simp]
theorem mem_typeARGWordsFirst {n k : ℕ} {ω : Fin n → ℕ × ℕ} :
    ω ∈ typeARGWordsFirst n k ↔ IsTypeARGWordFirst ω ∧ typeARGWordFirstMax ω = k := by
  simp only [typeARGWordsFirst, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_product,
    Finset.mem_Icc, and_iff_right_iff_imp]
  rintro ⟨hω, -⟩ t
  obtain ⟨h1, h2, h3, h4⟩ := hω.1 t
  exact ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩

attribute [irreducible] typeARGWordsFirst

/-- Erratum witness: for $n = 3, k = 1$, the word $((1,1),(1,2),(1,2))$ satisfies all literal
clauses of the un-repaired RG-word definition while failing `Function.Injective`. -/
theorem exists_not_injective_literal_typeARGWordFirst :
    ∃ ω : Fin 3 → ℕ × ℕ,
      (∀ t : Fin 3, 1 ≤ (ω t).1 ∧ (ω t).1 ≤ 3 ∧ 1 ≤ (ω t).2 ∧ (ω t).2 ≤ 3) ∧
      ω ⟨0, by omega⟩ = (1, 1) ∧
      (∀ t : Fin 3, 0 < t.val →
        (ω t).1 ≤ (Finset.univ.filter (· < t)).sup (fun s ↦ (ω s).1) + 1) ∧
      (∀ t : Fin 3, 0 < t.val →
        (ω t).1 = (Finset.univ.filter (· < t)).sup (fun s ↦ (ω s).1) + 1 → (ω t).2 = 1) ∧
      (∀ t : Fin 3, 0 < t.val →
        (ω t).1 ≤ (Finset.univ.filter (· < t)).sup (fun s ↦ (ω s).1) →
          ∃ s : Fin 3, ω s = ((ω t).1, (ω t).2 - 1)) ∧
      typeARGWordFirstMax ω = 1 ∧
      ¬ Function.Injective ω :=
  ⟨![(1, 1), (1, 2), (1, 2)], by decide⟩

/-! ### Structural characterization of `typeARGWordsFirst` -/

private lemma finset_eq_Icc_one_card {J : Finset ℕ} (h1 : 1 ∈ J) (hpos : ∀ j ∈ J, 1 ≤ j)
    (hdown : ∀ j ∈ J, 1 < j → j - 1 ∈ J) : J = Finset.Icc 1 #J := by
  have hne : J.Nonempty := ⟨1, h1⟩
  let M := J.max' hne
  have hM_mem : M ∈ J := Finset.max'_mem J hne
  have hsub : Finset.Icc 1 M ⊆ J := by
    intro j hj
    rw [Finset.mem_Icc] at hj
    by_contra hjnot
    have hnot : ∀ d : ℕ, j + d ∉ J := by
      intro d
      induction d with
      | zero => simpa using hjnot
      | succ d ih =>
        intro hmem
        exact ih (by simpa using hdown (j + d + 1) hmem (by omega))
    exact hnot (M - j) (by rwa [Nat.add_sub_of_le hj.2])
  have hsup : J ⊆ Finset.Icc 1 M := fun j hj ↦
    Finset.mem_Icc.mpr ⟨hpos j hj, Finset.le_max' J j hj⟩
  have heq : J = Finset.Icc 1 M := Finset.Subset.antisymm hsup hsub
  have hcard : #J = M := by
    rw [heq, Nat.card_Icc]
    have := hpos M hM_mem
    omega
  rw [hcard, heq]

private lemma leader_exists_of_mem {n k c : ℕ} {ω : Fin n → ℕ × ℕ}
    (hω : ω ∈ typeARGWordsFirst n k) (hc1 : 1 ≤ c) (hck : c ≤ k) :
    ∃ t : Fin n, ω t = (c, 1) ∧ ∀ s : Fin n, c ≤ (ω s).1 → t ≤ s := by
  obtain ⟨⟨hbnd, hinj, h0eq, hrg, hnew, _⟩, hmax⟩ := mem_typeARGWordsFirst.mp hω
  have hn : 0 < n := by
    by_contra hn0
    have h0 : n = 0 := by omega
    subst h0
    simp [typeARGWordFirstMax] at hmax
    omega
  rcases eq_or_lt_of_le hc1 with rfl | hc2
  · refine ⟨⟨0, hn⟩, h0eq hn, fun s _ ↦ Fin.le_def.mpr (Nat.zero_le _)⟩
  · have hSne : (Finset.univ.filter fun s : Fin n ↦ c ≤ (ω s).1).Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      have hle : typeARGWordFirstMax ω ≤ c - 1 := by
        rw [typeARGWordFirstMax_def]
        refine Finset.sup_le fun s _ ↦ ?_
        have hs : s ∉ Finset.univ.filter fun u : Fin n ↦ c ≤ (ω u).1 := by simp [hempty]
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hs
        omega
      omega
    let t := (Finset.univ.filter fun s : Fin n ↦ c ≤ (ω s).1).min' hSne
    have ht_mem : c ≤ (ω t).1 := (Finset.mem_filter.mp (Finset.min'_mem _ hSne)).2
    have ht_pos : 0 < t.val := by
      by_contra ht0
      have ht_eq : t = ⟨0, hn⟩ := Fin.ext (by dsimp only; omega)
      have hmem0 : c ≤ (ω ⟨0, hn⟩).1 := ht_eq ▸ ht_mem
      rw [h0eq hn] at hmem0
      omega
    have hpref_le : (Finset.univ.filter (· < t)).sup (fun s ↦ (ω s).1) ≤ c - 1 := by
      refine Finset.sup_le fun s hs ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
      have hnot : ¬ c ≤ (ω s).1 := fun hcs ↦
        not_le_of_gt hs (Finset.min'_le _ s (by simp [hcs]))
      omega
    have hrg_t := hrg t ht_pos
    have h1_eq : (ω t).1 = c := by omega
    have hpref_eq : (ω t).1 = (Finset.univ.filter (· < t)).sup (fun s ↦ (ω s).1) + 1 := by omega
    have h2_eq : (ω t).2 = 1 := hnew t ht_pos hpref_eq
    refine ⟨t, Prod.ext h1_eq h2_eq, fun s hs ↦ Finset.min'_le _ s (by simp [hs])⟩

/-- Every block index $1 \le c \le k$ appears at least once in any $\omega \in R_{(i)}^A(n, k)$. -/
theorem card_filter_fst_pos_of_mem_typeARGWordsFirst {n k c : ℕ} {ω : Fin n → ℕ × ℕ}
    (hω : ω ∈ typeARGWordsFirst n k) (hc1 : 1 ≤ c) (hck : c ≤ k) :
    1 ≤ #{t : Fin n | (ω t).1 = c} := by
  obtain ⟨t, ht, -⟩ := leader_exists_of_mem hω hc1 hck
  exact Finset.card_pos.mpr ⟨t, by simp [ht]⟩

/-- For $\omega \in R_{(i)}^A(n, k)$ and $1 \le c \le k$, the pairs in $\omega$ with first
coordinate $c$ form the contiguous product $\{c\} \times [1, L_c]$ where
$L_c = \#\{t \mid (\omega(t))_1 = c\}$. -/
theorem image_filter_fst_eq_product_Icc {n k c : ℕ} {ω : Fin n → ℕ × ℕ}
    (hω : ω ∈ typeARGWordsFirst n k) (hc1 : 1 ≤ c) (hck : c ≤ k) :
    (Finset.univ.filter fun t : Fin n ↦ (ω t).1 = c).image ω =
      {c} ×ˢ Finset.Icc 1 #{t : Fin n | (ω t).1 = c} := by
  obtain ⟨t₀, ht₀, hmin⟩ := leader_exists_of_mem hω hc1 hck
  obtain ⟨⟨hbnd, hinj, -, -, -, hprev⟩, -⟩ := mem_typeARGWordsFirst.mp hω
  let S : Finset (Fin n) := Finset.univ.filter fun t : Fin n ↦ (ω t).1 = c
  let J := S.image (fun t ↦ (ω t).2)
  have hinj2 : Set.InjOn (fun t : Fin n ↦ (ω t).2) S := by
    intro u hu v hv huv
    simp only [S, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hu hv
    exact hinj (Prod.ext (hu.trans hv.symm) huv)
  have hcardJ : #J = #S := Finset.card_image_of_injOn hinj2
  have h1J : 1 ∈ J := Finset.mem_image.mpr ⟨t₀, by simp [S, ht₀], by simp [ht₀]⟩
  have hposJ : ∀ j ∈ J, 1 ≤ j := by
    intro j hj
    rcases Finset.mem_image.mp hj with ⟨u, -, rfl⟩
    exact (hbnd u).2.2.1
  have hdownJ : ∀ j ∈ J, 1 < j → j - 1 ∈ J := by
    intro j hj hj1
    rcases Finset.mem_image.mp hj with ⟨u, hu, rfl⟩
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hu
    have hne : u ≠ t₀ := fun h ↦ by subst h; simp [ht₀] at hj1
    have hlt : t₀ < u := lt_of_le_of_ne (hmin u (by omega)) hne.symm
    have hu_pos : 0 < u.val := Nat.zero_lt_of_lt hlt
    have hc_le_sup : (ω u).1 ≤ (Finset.univ.filter (· < u)).sup (fun s ↦ (ω s).1) := by
      have ht₀_mem : t₀ ∈ Finset.univ.filter (· < u) := by simp [hlt]
      have hsup := Finset.le_sup (f := fun s : Fin n ↦ (ω s).1) ht₀_mem
      simpa [hu, ht₀] using hsup
    obtain ⟨s, hs⟩ := hprev u hu_pos hc_le_sup
    exact Finset.mem_image.mpr ⟨s, by simp [S, hs, hu], by simp [hs]⟩
  have hJ_eq : J = Finset.Icc 1 #S := hcardJ ▸ finset_eq_Icc_one_card h1J hposJ hdownJ
  ext ⟨a, b⟩
  simp only [Finset.mem_image, Finset.mem_product, Finset.mem_singleton]
  constructor
  · rintro ⟨u, hu, hab⟩
    have hu_c : (ω u).1 = c := (Finset.mem_filter.mp hu).2
    have hbJ : b ∈ J := Finset.mem_image.mpr ⟨u, hu, by simp [hab]⟩
    rw [hJ_eq] at hbJ
    exact ⟨(congrArg Prod.fst hab).symm.trans hu_c, hbJ⟩
  · rintro ⟨rfl, hb⟩
    rw [← hJ_eq] at hb
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hb
    have hu_c : (ω u).1 = a := (Finset.mem_filter.mp hu).2
    exact ⟨u, hu, Prod.ext hu_c rfl⟩

/-- Every $\omega \in R_{(i)}^A(n, k)$ has a strictly increasing sequence of block leaders
$t_1 < \dots < t_k$ in `Fin n` such that $t_c$ is both the unique occurrence of $(c, 1)$ and the
minimum index with first coordinate $c$. -/
theorem exists_leader_strictMono_of_mem_typeARGWordsFirst {n k : ℕ} {ω : Fin n → ℕ × ℕ}
    (hω : ω ∈ typeARGWordsFirst n k) :
    ∃ lead : Fin k → Fin n, StrictMono lead ∧
      ∀ c : Fin k, ω (lead c) = (c.1 + 1, 1) ∧
        (∀ s : Fin n, ω s = (c.1 + 1, 1) ↔ s = lead c) ∧
        (∀ s : Fin n, (ω s).1 = c.1 + 1 → lead c ≤ s) := by
  obtain ⟨hRG, -⟩ := mem_typeARGWordsFirst.mp hω
  have hex : ∀ c : Fin k, ∃ t : Fin n, ω t = (c.1 + 1, 1) ∧
      ∀ s : Fin n, c.1 + 1 ≤ (ω s).1 → t ≤ s :=
    fun c ↦ leader_exists_of_mem hω (by omega) (by omega)
  choose lead hlead_eq hlead_min using hex
  refine ⟨lead, fun a b hab ↦ ?_, fun c ↦ ⟨hlead_eq c, ?_, fun s hs ↦ hlead_min c s (by omega)⟩⟩
  · have hle : lead a ≤ lead b := hlead_min a (lead b) (by rw [hlead_eq b]; dsimp only; omega)
    refine lt_of_le_of_ne hle fun heq ↦ ?_
    have h1 := congrArg Prod.fst ((hlead_eq a).symm.trans ((congrArg ω heq).trans (hlead_eq b)))
    dsimp only at h1
    have hlt : a.1 < b.1 := hab
    omega
  · intro s
    exact ⟨fun hs ↦ hRG.2.1 (hs.trans (hlead_eq c).symm), fun hs ↦ hs ▸ hlead_eq c⟩

/-- Structural sufficiency criterion for membership in `typeARGWordsFirst n k`. -/
theorem mem_typeARGWordsFirst_of_structure {n k : ℕ} {ω : Fin n → ℕ × ℕ}
    (hn0 : n = 0 → k = 0)
    (hfst : ∀ u : Fin n, 1 ≤ (ω u).1 ∧ (ω u).1 ≤ k)
    (lead : Fin k → Fin n) (hmono : StrictMono lead)
    (h0lead : ∀ (h0 : 0 < n) (hk : 0 < k), lead ⟨0, hk⟩ = ⟨0, h0⟩)
    (hlead_eq : ∀ c : Fin k, ω (lead c) = (c.1 + 1, 1))
    (hlead_min : ∀ c : Fin k, ∀ s : Fin n, (ω s).1 = c.1 + 1 → lead c ≤ s)
    (hblock : ∀ c : Fin k, (Finset.univ.filter fun s : Fin n ↦ (ω s).1 = c.1 + 1).image ω =
      {c.1 + 1} ×ˢ Finset.Icc 1 #{s : Fin n | (ω s).1 = c.1 + 1}) :
    ω ∈ typeARGWordsFirst n k := by
  rw [mem_typeARGWordsFirst]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · obtain rfl : k = 0 := hn0 rfl
    refine ⟨⟨fun t ↦ Fin.elim0 t, fun t ↦ Fin.elim0 t, fun h ↦ by omega,
      fun t ↦ Fin.elim0 t, fun t ↦ Fin.elim0 t, fun t ↦ Fin.elim0 t⟩, ?_⟩
    simp [typeARGWordFirstMax]
  have hk_pos : 0 < k := by
    have := hfst ⟨0, hn⟩
    omega
  have hinj_block : ∀ c : Fin k,
      Set.InjOn ω (Finset.univ.filter fun s : Fin n ↦ (ω s).1 = c.1 + 1) := by
    intro c
    let S : Finset (Fin n) := Finset.univ.filter fun s : Fin n ↦ (ω s).1 = c.1 + 1
    have hcard : #(S.image ω) = #S := by
      rw [hblock c, Finset.card_product, Finset.card_singleton, one_mul, Nat.card_Icc]
      dsimp only [S]
      omega
    simpa [S] using Finset.card_image_iff.mp hcard
  have hinj : Function.Injective ω := by
    intro u v huv
    have hu1 := hfst u
    let c : Fin k := ⟨(ω u).1 - 1, by omega⟩
    have huc : (ω u).1 = c.1 + 1 := by dsimp [c]; omega
    have hvc : (ω v).1 = c.1 + 1 := by rw [← huv]; exact huc
    exact hinj_block c (Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ u, huc⟩))
      (Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hvc⟩)) huv
  have hkn : k ≤ n := by
    simpa using Fintype.card_le_of_injective lead hmono.injective
  have hbnd : ∀ u : Fin n, 1 ≤ (ω u).1 ∧ (ω u).1 ≤ n ∧ 1 ≤ (ω u).2 ∧ (ω u).2 ≤ n := by
    intro u
    have hu1 := hfst u
    let c : Fin k := ⟨(ω u).1 - 1, by omega⟩
    have huc : u ∈ (Finset.univ.filter fun s : Fin n ↦ (ω s).1 = c.1 + 1) := by
      simp [c]; omega
    have himg : ω u ∈ ({c.1 + 1} : Finset ℕ) ×ˢ
        Finset.Icc 1 #{s : Fin n | (ω s).1 = c.1 + 1} := by
      rw [← hblock c]
      exact Finset.mem_image_of_mem ω huc
    rw [Finset.mem_product, Finset.mem_Icc] at himg
    have hcard_le : #{s : Fin n | (ω s).1 = c.1 + 1} ≤ n :=
      (Finset.card_le_univ _).trans (by simp)
    exact ⟨hu1.1, hu1.2.trans hkn, himg.2.1, himg.2.2.trans hcard_le⟩
  refine ⟨⟨hbnd, hinj, fun h0 ↦ ?_, fun u hu ↦ ?_, fun u hu hsup ↦ ?_, fun u hu hsup ↦ ?_⟩, ?_⟩
  · have := hlead_eq ⟨0, hk_pos⟩
    rwa [h0lead h0 hk_pos] at this
  · have hu1 := hfst u
    let c : Fin k := ⟨(ω u).1 - 1, by omega⟩
    have huc : (ω u).1 = c.1 + 1 := by dsimp [c]; omega
    rcases eq_or_lt_of_le (hlead_min c u huc) with h_eq | h_lt
    · have hc_pos : 0 < c.1 := by
        by_contra hc0
        have hc_eq : c = ⟨0, hk_pos⟩ := Fin.ext (by dsimp only; omega)
        rw [hc_eq, h0lead hn hk_pos] at h_eq
        subst h_eq
        omega
      let c' : Fin k := ⟨c.1 - 1, by omega⟩
      have hlt' : lead c' < u := by
        rw [← h_eq]
        exact hmono (Fin.mk_lt_mk.mpr (by omega))
      have hmem' : lead c' ∈ Finset.univ.filter (· < u) := by simp [hlt']
      have hle_sup := Finset.le_sup (f := fun s : Fin n ↦ (ω s).1) hmem'
      rw [hlead_eq c'] at hle_sup
      simp only [c'] at hle_sup
      omega
    · have hmem : lead c ∈ Finset.univ.filter (· < u) := by simp [h_lt]
      have hle_sup := Finset.le_sup (f := fun s : Fin n ↦ (ω s).1) hmem
      rw [hlead_eq c] at hle_sup
      omega
  · have hu1 := hfst u
    let c : Fin k := ⟨(ω u).1 - 1, by omega⟩
    have huc : (ω u).1 = c.1 + 1 := by dsimp [c]; omega
    rcases eq_or_lt_of_le (hlead_min c u huc) with h_eq | h_lt
    · rw [← h_eq, hlead_eq c]
    · exfalso
      have hmem : lead c ∈ Finset.univ.filter (· < u) := by simp [h_lt]
      have hle_sup := Finset.le_sup (f := fun s : Fin n ↦ (ω s).1) hmem
      rw [hlead_eq c] at hle_sup
      omega
  · have hu1 := hfst u
    let c : Fin k := ⟨(ω u).1 - 1, by omega⟩
    have huc : (ω u).1 = c.1 + 1 := by dsimp [c]; omega
    have hne : u ≠ lead c := by
      intro heq
      have hle_all : (Finset.univ.filter (· < lead c)).sup (fun s ↦ (ω s).1) ≤ c.1 := by
        refine Finset.sup_le fun s hs ↦ ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
        have hs1 := hfst s
        let d : Fin k := ⟨(ω s).1 - 1, by omega⟩
        have hds : lead d ≤ s := hlead_min d s (by simp [d]; omega)
        have hlt_dc : lead d < lead c := lt_of_le_of_lt hds hs
        have hdc : d < c := by
          by_contra hnot
          exact not_le_of_gt hlt_dc (hmono.monotone (le_of_not_gt hnot))
        have : d.1 < c.1 := hdc
        simp only [d] at this
        omega
      rw [← heq] at hle_all
      omega
    have hu2_ne : (ω u).2 ≠ 1 := fun h2 ↦
      hne (hinj ((Prod.ext huc h2).trans (hlead_eq c).symm))
    have hu_mem : ω u ∈ ({c.1 + 1} : Finset ℕ) ×ˢ
        Finset.Icc 1 #{s : Fin n | (ω s).1 = c.1 + 1} := by
      rw [← hblock c]
      exact Finset.mem_image_of_mem ω (by simp [huc])
    rw [Finset.mem_product, Finset.mem_Icc] at hu_mem
    have hprev_mem : (c.1 + 1, (ω u).2 - 1) ∈ ({c.1 + 1} : Finset ℕ) ×ˢ
        Finset.Icc 1 #{s : Fin n | (ω s).1 = c.1 + 1} := by
      rw [Finset.mem_product, Finset.mem_singleton, Finset.mem_Icc]
      exact ⟨rfl, by omega, by omega⟩
    rw [← hblock c, Finset.mem_image] at hprev_mem
    obtain ⟨s, -, hs⟩ := hprev_mem
    exact ⟨s, by rwa [← huc] at hs⟩
  · rw [typeARGWordFirstMax_def]
    refine le_antisymm (Finset.sup_le fun u _ ↦ (hfst u).2) ?_
    have hmem : lead ⟨k - 1, by omega⟩ ∈ (Finset.univ : Finset (Fin n)) := Finset.mem_univ _
    have hle := Finset.le_sup (f := fun s : Fin n ↦ (ω s).1) hmem
    rw [hlead_eq] at hle
    dsimp only at hle
    omega

/-! ### Standard-form cycle bijection $\Phi^A$ -/

/-- Standard-form cycle encoding $\Phi^A(\pi)$ sending a permutation $\pi \in S_n$ and an element
$i \in \mathrm{Fin}\,n$ to $(t, \mathrm{loc}(i, C_t))$, where cycles are ordered by their minimum
elements in `Fin n` and $\mathrm{loc}(i, C_t)$ is $1$ plus the minimal exponent $d < n$ such that
$\pi^d(\min C_t) = i$. -/
def phiA {n : ℕ} (π : Equiv.Perm (Fin n)) (i : Fin n) : ℕ × ℕ :=
  let orb : Finset (Fin n) := (Finset.range n).image (fun d ↦ (π ^ d) i)
  let m : Fin n := orb.min'
    ⟨i, Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (Nat.zero_lt_of_lt i.2), rfl⟩⟩
  let mins : Finset (Fin n) := Finset.univ.image fun x : Fin n ↦
    ((Finset.range n).image (fun d ↦ (π ^ d) x)).min'
      ⟨x, Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (Nat.zero_lt_of_lt x.2), rfl⟩⟩
  (1 + #(mins.filter (· < m)), ((List.range n).map (fun d ↦ (π ^ d) m)).idxOf i + 1)

private def permOrbit {n : ℕ} (π : Equiv.Perm (Fin n)) (x : Fin n) : Finset (Fin n) :=
  (Finset.range n).image (fun d ↦ (π ^ d) x)

private lemma mem_permOrbit_self {n : ℕ} (π : Equiv.Perm (Fin n)) (x : Fin n) :
    x ∈ permOrbit π x :=
  Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (Nat.zero_lt_of_lt x.2), rfl⟩

private def permCycleMin {n : ℕ} (π : Equiv.Perm (Fin n)) (x : Fin n) : Fin n :=
  (permOrbit π x).min' ⟨x, mem_permOrbit_self π x⟩

private def permCycleMins {n : ℕ} (π : Equiv.Perm (Fin n)) : Finset (Fin n) :=
  Finset.univ.image (permCycleMin π)

private lemma phiA_eq {n : ℕ} (π : Equiv.Perm (Fin n)) (i : Fin n) :
    phiA π i = (1 + #((permCycleMins π).filter (· < permCycleMin π i)),
      ((List.range n).map (fun d ↦ (π ^ d) (permCycleMin π i))).idxOf i + 1) := rfl

private lemma exists_min_period_fin {n : ℕ} (π : Equiv.Perm (Fin n)) (x : Fin n) :
    ∃ L : ℕ, 1 ≤ L ∧ L ≤ n ∧ (π ^ L) x = x ∧
      ∀ d₁ d₂ : ℕ, d₁ < d₂ → d₂ < L → (π ^ d₁) x ≠ (π ^ d₂) x := by
  have hcard : Fintype.card (Fin n) < Fintype.card (Fin (n + 1)) := by simp
  obtain ⟨a, b, hab, heq⟩ :=
    Fintype.exists_ne_map_eq_of_card_lt (fun d : Fin (n + 1) ↦ (π ^ d.1) x) hcard
  have hper_ex : (Finset.Icc 1 n |>.filter fun d ↦ (π ^ d) x = x).Nonempty := by
    wlog hlt : a < b generalizing a b
    · exact this b a hab.symm heq.symm (lt_of_le_of_ne (le_of_not_gt hlt) hab.symm)
    refine ⟨b.1 - a.1, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩⟩
    have hmul : (π ^ a.1) ((π ^ (b.1 - a.1)) x) = (π ^ a.1) x := by
      rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_of_le (le_of_lt hlt), heq]
    exact (π ^ a.1).injective hmul
  let S := Finset.Icc 1 n |>.filter fun d ↦ (π ^ d) x = x
  let L := S.min' hper_ex
  have hL := Finset.min'_mem S hper_ex
  simp only [S, Finset.mem_filter, Finset.mem_Icc] at hL
  have hL1 : 1 ≤ L := hL.1.1
  have hLn : L ≤ n := hL.1.2
  refine ⟨L, hL1, hLn, hL.2, fun d₁ d₂ hd12 hd2L hd_eq ↦ ?_⟩
  have hdiff : (π ^ (d₂ - d₁)) x = x := by
    have hmul : (π ^ d₁) ((π ^ (d₂ - d₁)) x) = (π ^ d₁) x := by
      rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_of_le (le_of_lt hd12), hd_eq]
    exact (π ^ d₁).injective hmul
  have hle : L ≤ d₂ - d₁ := Finset.min'_le S (d₂ - d₁)
    (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hdiff⟩)
  omega

private lemma exists_mod_pow_of_zpow {n : ℕ} (π : Equiv.Perm (Fin n)) (x : Fin n) {L : ℕ}
    (hL1 : 1 ≤ L) (hLper : (π ^ L) x = x) (z : ℤ) :
    ∃ r : ℕ, r < L ∧ (π ^ z) x = (π ^ r) x := by
  have hzper : ∀ q : ℤ, (π ^ ((L : ℤ) * q)) x = x := by
    intro q
    induction q using Int.induction_on with
    | zero => simp
    | succ k ih =>
      rw [mul_add, mul_one, zpow_add, Equiv.Perm.mul_apply, zpow_natCast, hLper, ih]
    | pred k ih =>
      rw [mul_sub, mul_one, sub_eq_neg_add, zpow_add, Equiv.Perm.mul_apply, ih, zpow_neg]
      apply (π ^ (L : ℤ)).injective
      simp [zpow_natCast, hLper]
  let r : ℕ := (z % (L : ℤ)).toNat
  have hmod_nonneg : 0 ≤ z % (L : ℤ) := Int.emod_nonneg z (by omega)
  have hmod_lt : z % (L : ℤ) < (L : ℤ) := Int.emod_lt_of_pos z (by omega)
  refine ⟨r, by omega, ?_⟩
  have hz_eq : z = (L : ℤ) * (z / (L : ℤ)) + (r : ℤ) := by
    have hdiv := Int.mul_ediv_add_emod z (L : ℤ)
    have hr_cast : (r : ℤ) = z % (L : ℤ) := Int.toNat_of_nonneg hmod_nonneg
    linarith
  rw [hz_eq, add_comm, zpow_add, Equiv.Perm.mul_apply, hzper, zpow_natCast]

private lemma mem_permOrbit_iff {n : ℕ} (π : Equiv.Perm (Fin n)) (x y : Fin n) :
    y ∈ permOrbit π x ↔ π.SameCycle x y := by
  constructor
  · intro hy
    rcases Finset.mem_image.mp hy with ⟨d, -, rfl⟩
    exact ⟨(d : ℤ), by simp⟩
  · rintro ⟨z, rfl⟩
    obtain ⟨L, hL1, hLn, hLper, -⟩ := exists_min_period_fin π x
    obtain ⟨r, hr_lt, hzr⟩ := exists_mod_pow_of_zpow π x hL1 hLper z
    exact Finset.mem_image.mpr ⟨r, Finset.mem_range.mpr (lt_of_lt_of_le hr_lt hLn), hzr.symm⟩

private lemma permOrbit_eq_of_sameCycle {n : ℕ} {π : Equiv.Perm (Fin n)} {x y : Fin n}
    (h : π.SameCycle x y) : permOrbit π x = permOrbit π y := by
  ext z
  rw [mem_permOrbit_iff, mem_permOrbit_iff]
  exact ⟨fun hxz ↦ h.symm.trans hxz, fun hyz ↦ h.trans hyz⟩

private lemma sameCycle_permCycleMin {n : ℕ} (π : Equiv.Perm (Fin n)) (x : Fin n) :
    π.SameCycle x (permCycleMin π x) :=
  (mem_permOrbit_iff π x _).mp (Finset.min'_mem _ _)

private lemma permCycleMin_eq_iff {n : ℕ} (π : Equiv.Perm (Fin n)) (x y : Fin n) :
    permCycleMin π x = permCycleMin π y ↔ π.SameCycle x y := by
  constructor
  · intro h
    exact (sameCycle_permCycleMin π x).trans (h ▸ (sameCycle_permCycleMin π y).symm)
  · intro h
    simp only [permCycleMin, permOrbit_eq_of_sameCycle h]

private lemma permCycleMin_idem {n : ℕ} (π : Equiv.Perm (Fin n)) (x : Fin n) :
    permCycleMin π (permCycleMin π x) = permCycleMin π x :=
  ((permCycleMin_eq_iff π _ _).mpr (sameCycle_permCycleMin π x)).symm

private lemma permCycleMin_pow {n : ℕ} (π : Equiv.Perm (Fin n)) (x : Fin n) (r : ℕ) :
    permCycleMin π ((π ^ r) x) = permCycleMin π x :=
  (permCycleMin_eq_iff π _ _).mpr ⟨-(r : ℤ), by
    rw [← zpow_natCast, ← Equiv.Perm.mul_apply, ← zpow_add, neg_add_cancel, zpow_zero,
      Equiv.Perm.one_apply]⟩

private lemma card_permCycleMins_eq_orbitCount {n : ℕ} (π : Equiv.Perm (Fin n)) :
    #(permCycleMins π) = TauCeti.orbitCount π := by
  rw [TauCeti.orbitCount_def]
  let e : Quotient (Equiv.Perm.SameCycle.setoid π) ≃ {m : Fin n // m ∈ permCycleMins π} :=
    { toFun := Quotient.lift
        (fun x ↦ ⟨permCycleMin π x, Finset.mem_image_of_mem _ (Finset.mem_univ x)⟩)
        (fun x y hxy ↦ Subtype.ext ((permCycleMin_eq_iff π x y).mpr hxy))
      invFun := fun m ↦ Quotient.mk _ m.1
      left_inv := Quotient.ind fun x ↦ Quotient.sound (sameCycle_permCycleMin π x).symm
      right_inv := by
        rintro ⟨m, hm⟩
        obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp hm
        exact Subtype.ext (permCycleMin_idem π x) }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe]

private lemma idxOf_map_range_pow {n : ℕ} (π : Equiv.Perm (Fin n)) (x : Fin n)
    {L d : ℕ} (hLn : L ≤ n)
    (hinj : ∀ d₁ d₂ : ℕ, d₁ < d₂ → d₂ < L → (π ^ d₁) x ≠ (π ^ d₂) x) (hd : d < L) :
    ((List.range n).map (fun r ↦ (π ^ r) x)).idxOf ((π ^ d) x) = d := by
  let f : ℕ → Fin n := fun r ↦ (π ^ r) x
  have hrange : List.range n = List.range L ++ (List.range (n - L)).map (L + ·) := by
    have hn_eq : L + (n - L) = n := Nat.add_sub_of_le hLn
    conv_lhs => rw [← hn_eq, List.range_add]
  have hpref : (List.range L).map f <+: (List.range n).map f := by
    rw [hrange, List.map_append]
    exact List.prefix_append _ _
  have hmem : f d ∈ (List.range L).map f := List.mem_map.mpr ⟨d, List.mem_range.mpr hd, rfl⟩
  have hnodup : ((List.range L).map f).Nodup := by
    refine List.Nodup.map_on (fun a ha b hb hab ↦ ?_) List.nodup_range
    simp only [List.mem_range] at ha hb
    rcases lt_trichotomy a b with h | rfl | h
    · exact absurd hab (hinj a b h hb)
    · rfl
    · exact absurd hab.symm (hinj b a h ha)
  rw [← hpref.idxOf_eq_of_mem hmem]
  have hlen : d < ((List.range L).map f).length := by simp [hd]
  have hget : ((List.range L).map f)[d]'hlen = f d := by simp [f]
  have hidx := hnodup.idxOf_getElem d hlen
  rwa [hget] at hidx

private lemma phiA_mem_typeARGWordsFirst {n k : ℕ} (π : Equiv.Perm (Fin n))
    (hk : TauCeti.orbitCount π = k) : phiA π ∈ typeARGWordsFirst n k := by
  have hcard : #(permCycleMins π) = k := (card_permCycleMins_eq_orbitCount π).trans hk
  let e : Fin k ↪o Fin n := (permCycleMins π).orderEmbOfFin hcard
  have he_mem : ∀ c : Fin k, e c ∈ permCycleMins π := fun c ↦
    Finset.orderEmbOfFin_mem (permCycleMins π) hcard c
  have he_surj : ∀ m ∈ permCycleMins π, ∃ c : Fin k, e c = m := by
    intro m hm
    have hmap : ((Finset.univ : Finset (Fin k)).image e) = permCycleMins π :=
      Finset.eq_of_subset_of_card_le
        (fun x hx ↦ by obtain ⟨c, -, rfl⟩ := Finset.mem_image.mp hx; exact he_mem c)
        (by rw [Finset.card_image_of_injective _ e.injective, Finset.card_univ, Fintype.card_fin,
          hcard])
    rw [← hmap, Finset.mem_image] at hm
    obtain ⟨c, -, rfl⟩ := hm
    exact ⟨c, rfl⟩
  have hrank : ∀ c : Fin k, #((permCycleMins π).filter (· < e c)) = c.1 := by
    intro c
    have hfilter : (permCycleMins π).filter (· < e c) =
        (Finset.univ.filter (· < c)).image e := by
      ext m
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · rintro ⟨hm, hlt⟩
        obtain ⟨d, rfl⟩ := he_surj m hm
        exact ⟨d, e.lt_iff_lt.mp hlt, rfl⟩
      · rintro ⟨d, hlt, rfl⟩
        exact ⟨he_mem d, e.lt_iff_lt.mpr hlt⟩
    rw [hfilter, Finset.card_image_of_injective _ e.injective]
    have : Finset.univ.filter (· < c) = Finset.Iio c := by ext; simp
    rw [this, Fin.card_Iio]
  have he_idem : ∀ c : Fin k, permCycleMin π (e c) = e c := by
    intro c
    obtain ⟨x, -, hx⟩ := Finset.mem_image.mp (he_mem c)
    rw [← hx, permCycleMin_idem]
  refine mem_typeARGWordsFirst_of_structure
    (fun hn0 ↦ by subst hn0; rw [← hcard]; simp [permCycleMins])
    (fun u ↦ ?_) e e.strictMono (fun h0 hk0 ↦ ?_) (fun c ↦ ?_) (fun c s hs ↦ ?_) (fun c ↦ ?_)
  · obtain ⟨c, hc⟩ := he_surj (permCycleMin π u) (Finset.mem_image_of_mem _ (Finset.mem_univ u))
    rw [phiA_eq, ← hc, hrank c]
    exact ⟨by omega, by omega⟩
  · rw [Finset.orderEmbOfFin_zero hcard hk0]
    refine le_antisymm ?_ (Fin.le_def.mpr (Nat.zero_le _))
    refine Finset.min'_le (permCycleMins π) ⟨0, h0⟩ ?_
    have hmin0 : permCycleMin π ⟨0, h0⟩ = ⟨0, h0⟩ :=
      le_antisymm (Finset.min'_le _ _ (mem_permOrbit_self π _)) (Fin.le_def.mpr (Nat.zero_le _))
    exact Finset.mem_image.mpr ⟨⟨0, h0⟩, Finset.mem_univ _, hmin0⟩
  · obtain ⟨L, hL1, hLn, -, hinj⟩ := exists_min_period_fin π (e c)
    rw [phiA_eq, he_idem c, hrank c]
    have hidx := idxOf_map_range_pow π (e c) hLn hinj hL1
    simp only [pow_zero, Equiv.Perm.one_apply] at hidx
    rw [hidx]
    exact Prod.ext (by omega) rfl
  · obtain ⟨d, hd⟩ := he_surj (permCycleMin π s) (Finset.mem_image_of_mem _ (Finset.mem_univ s))
    rw [phiA_eq, ← hd, hrank d] at hs
    have hdc : d = c := Fin.ext (by omega)
    rw [← hdc, hd]
    exact Finset.min'_le _ s (mem_permOrbit_self π s)
  · obtain ⟨L, hL1, hLn, hLper, hinj⟩ := exists_min_period_fin π (e c)
    have hset : (Finset.univ.filter fun s : Fin n ↦ (phiA π s).1 = c.1 + 1) =
        (Finset.range L).image (fun d ↦ (π ^ d) (e c)) := by
      ext s
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
        Finset.mem_range]
      constructor
      · intro hs
        obtain ⟨d, hd⟩ := he_surj (permCycleMin π s)
          (Finset.mem_image_of_mem _ (Finset.mem_univ s))
        rw [phiA_eq, ← hd, hrank d] at hs
        have hdc : d = c := Fin.ext (by omega)
        have hmin_eq : permCycleMin π s = e c := by rw [← hd, hdc]
        have hsc : π.SameCycle (e c) s := by
          rw [← permCycleMin_eq_iff, he_idem c, hmin_eq]
        obtain ⟨z, rfl⟩ := hsc
        obtain ⟨r, hr_lt, hzr⟩ := exists_mod_pow_of_zpow π (e c) hL1 hLper z
        exact ⟨r, hr_lt, hzr.symm⟩
      · rintro ⟨r, hr, rfl⟩
        rw [phiA_eq, permCycleMin_pow, he_idem c, hrank c]
        omega
    have hcardL : #{s : Fin n | (phiA π s).1 = c.1 + 1} = L := by
      rw [hset, Finset.card_image_of_injOn]
      · exact Finset.card_range L
      · intro a ha b hb hab
        simp only [Finset.mem_coe, Finset.mem_range] at ha hb
        rcases lt_trichotomy a b with hlt | rfl | hgt
        · exact absurd hab (hinj a b hlt hb)
        · rfl
        · exact absurd hab.symm (hinj b a hgt ha)
    rw [hcardL, hset, Finset.image_image]
    ext ⟨a, b⟩
    simp only [Finset.mem_image, Finset.mem_range, Function.comp_apply, Finset.mem_product,
      Finset.mem_singleton, Finset.mem_Icc]
    constructor
    · rintro ⟨r, hr, hab⟩
      have hphi : phiA π ((π ^ r) (e c)) = (c.1 + 1, r + 1) := by
        rw [phiA_eq, permCycleMin_pow, he_idem c, hrank c,
          idxOf_map_range_pow π (e c) hLn hinj hr]
        exact Prod.ext (by omega) rfl
      rw [hphi] at hab
      have ha_eq : c.1 + 1 = a := (congrArg Prod.fst hab)
      have hb_eq : r + 1 = b := (congrArg Prod.snd hab)
      exact ⟨ha_eq.symm, by omega, by omega⟩
    · rintro ⟨rfl, hb1, hbL⟩
      refine ⟨b - 1, by omega, ?_⟩
      have hr : b - 1 < L := by omega
      rw [phiA_eq, permCycleMin_pow, he_idem c, hrank c, idxOf_map_range_pow π (e c) hLn hinj hr]
      exact Prod.ext (by omega) (by omega)

private def nextPairRG {n : ℕ} (ω : Fin n → ℕ × ℕ) (t : Fin n) : ℕ × ℕ :=
  let c := (ω t).1
  let L := #{s : Fin n | (ω s).1 = c}
  (c, if (ω t).2 < L then (ω t).2 + 1 else 1)

private lemma existsUnique_next_of_isTypeARGWordFirst {n : ℕ} {ω : Fin n → ℕ × ℕ}
    (hω : IsTypeARGWordFirst ω) (t : Fin n) :
    ∃! s : Fin n, ω s = nextPairRG ω t := by
  let k := typeARGWordFirstMax ω
  have hmem : ω ∈ typeARGWordsFirst n k := mem_typeARGWordsFirst.mpr ⟨hω, rfl⟩
  have hc1 : 1 ≤ (ω t).1 := (hω.1 t).1
  have hck : (ω t).1 ≤ k := Finset.le_sup (f := fun s : Fin n ↦ (ω s).1) (Finset.mem_univ t)
  have hblock := image_filter_fst_eq_product_Icc hmem hc1 hck
  have ht_mem : ω t ∈ ({(ω t).1} : Finset ℕ) ×ˢ
      Finset.Icc 1 #{s : Fin n | (ω s).1 = (ω t).1} := by
    rw [← hblock]
    exact Finset.mem_image_of_mem ω (by simp)
  rw [Finset.mem_product, Finset.mem_Icc] at ht_mem
  have hnext_mem : nextPairRG ω t ∈ ({(ω t).1} : Finset ℕ) ×ˢ
      Finset.Icc 1 #{s : Fin n | (ω s).1 = (ω t).1} := by
    rw [Finset.mem_product, Finset.mem_singleton, Finset.mem_Icc]
    refine ⟨rfl, ?_⟩
    dsimp [nextPairRG]
    split_ifs <;> omega
  rw [← hblock, Finset.mem_image] at hnext_mem
  obtain ⟨s, -, hs⟩ := hnext_mem
  exact ⟨s, hs, fun u hu ↦ hω.2.1 (hu.trans hs.symm)⟩

private noncomputable def phiAInvFun {n : ℕ} {ω : Fin n → ℕ × ℕ} (hω : IsTypeARGWordFirst ω)
    (t : Fin n) : Fin n :=
  Classical.choose (existsUnique_next_of_isTypeARGWordFirst hω t)

private lemma phiAInvFun_spec {n : ℕ} {ω : Fin n → ℕ × ℕ} (hω : IsTypeARGWordFirst ω)
    (t : Fin n) : ω (phiAInvFun hω t) = nextPairRG ω t :=
  (Classical.choose_spec (existsUnique_next_of_isTypeARGWordFirst hω t)).1

private lemma phiAInvFun_inj {n : ℕ} {ω : Fin n → ℕ × ℕ} (hω : IsTypeARGWordFirst ω) :
    Function.Injective (phiAInvFun hω) := by
  intro u v huv
  have h1 : nextPairRG ω u = nextPairRG ω v := by
    rw [← phiAInvFun_spec hω u, ← phiAInvFun_spec hω v, huv]
  have hc : (ω u).1 = (ω v).1 := by simpa [nextPairRG] using congrArg Prod.fst h1
  have h2 := congrArg Prod.snd h1
  dsimp [nextPairRG] at h2
  rw [← hc] at h2
  let k := typeARGWordFirstMax ω
  have hmem : ω ∈ typeARGWordsFirst n k := mem_typeARGWordsFirst.mpr ⟨hω, rfl⟩
  have hu_mem : ω u ∈ ({(ω u).1} : Finset ℕ) ×ˢ
      Finset.Icc 1 #{s : Fin n | (ω s).1 = (ω u).1} := by
    rw [← image_filter_fst_eq_product_Icc hmem (hω.1 u).1
      (Finset.le_sup (f := fun s : Fin n ↦ (ω s).1) (Finset.mem_univ u))]
    exact Finset.mem_image_of_mem ω (by simp)
  have hv_mem : ω v ∈ ({(ω u).1} : Finset ℕ) ×ˢ
      Finset.Icc 1 #{s : Fin n | (ω s).1 = (ω u).1} := by
    rw [← image_filter_fst_eq_product_Icc hmem (hω.1 u).1
      (Finset.le_sup (f := fun s : Fin n ↦ (ω s).1) (Finset.mem_univ u))]
    exact Finset.mem_image_of_mem ω (by simp [hc])
  rw [Finset.mem_product, Finset.mem_Icc] at hu_mem hv_mem
  have h2eq : (ω u).2 = (ω v).2 := by split_ifs at h2 <;> omega
  exact hω.2.1 (Prod.ext hc h2eq)

/-- Inverse of $\Phi^A$ recovering a permutation $\pi \in S_n$ from a restricted growth word
$\omega : \mathrm{Fin}\,n \to \mathbb{N}^2$ (mapping non-RG words to `1`). -/
noncomputable def phiAInv {n : ℕ} (ω : Fin n → ℕ × ℕ) : Equiv.Perm (Fin n) :=
  if hω : IsTypeARGWordFirst ω then
    Equiv.ofBijective (phiAInvFun hω) ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨phiAInvFun_inj hω, rfl⟩)
  else 1

private lemma phiAInv_apply_of_is {n : ℕ} {ω : Fin n → ℕ × ℕ} (hω : IsTypeARGWordFirst ω)
    (t : Fin n) : ω (phiAInv ω t) = nextPairRG ω t := by
  simp only [phiAInv, dite_eq_left hω]
  exact phiAInvFun_spec hω t

private lemma phiAInv_pow_apply {n : ℕ} {ω : Fin n → ℕ × ℕ} (hω : IsTypeARGWordFirst ω)
    {t : Fin n} (ht1 : (ω t).2 = 1) (d : ℕ)
    (hd : d < #{s : Fin n | (ω s).1 = (ω t).1}) :
    ω (((phiAInv ω) ^ d) t) = ((ω t).1, d + 1) := by
  induction d with
  | zero => exact Prod.ext rfl ht1
  | succ d ih =>
    have ih' := ih (Nat.lt_of_succ_lt hd)
    rw [pow_succ', Equiv.Perm.mul_apply, phiAInv_apply_of_is hω]
    dsimp [nextPairRG]
    have hfst : (ω (((phiAInv ω) ^ d) t)).1 = (ω t).1 := by rw [ih']
    have hsnd : (ω (((phiAInv ω) ^ d) t)).2 = d + 1 := by rw [ih']
    rw [hfst, hsnd, ite_eq_left hd]

private lemma phiAInv_sameCycle_iff {n : ℕ} {ω : Fin n → ℕ × ℕ} (hω : IsTypeARGWordFirst ω)
    (u v : Fin n) : (phiAInv ω).SameCycle u v ↔ (ω u).1 = (ω v).1 := by
  let k := typeARGWordFirstMax ω
  have hmem : ω ∈ typeARGWordsFirst n k := mem_typeARGWordsFirst.mpr ⟨hω, rfl⟩
  obtain ⟨lead, _, hlead⟩ := exists_leader_strictMono_of_mem_typeARGWordsFirst hmem
  have hreach : ∀ s : Fin n, ∃ c : Fin k, ∃ d : ℕ, d < #{u : Fin n | (ω u).1 = c.1 + 1} ∧
      ((phiAInv ω) ^ d) (lead c) = s := by
    intro s
    have hs1 := hω.1 s
    have hsk : (ω s).1 ≤ k := Finset.le_sup (f := fun u : Fin n ↦ (ω u).1) (Finset.mem_univ s)
    let c : Fin k := ⟨(ω s).1 - 1, by omega⟩
    have hsc : (ω s).1 = c.1 + 1 := by dsimp [c]; omega
    have hs_mem : ω s ∈ ({(ω s).1} : Finset ℕ) ×ˢ
        Finset.Icc 1 #{u : Fin n | (ω u).1 = (ω s).1} := by
      rw [← image_filter_fst_eq_product_Icc hmem hs1.1 hsk]
      exact Finset.mem_image_of_mem ω (by simp)
    rw [Finset.mem_product, Finset.mem_Icc] at hs_mem
    refine ⟨c, (ω s).2 - 1, by rw [← hsc]; omega, hω.2.1 ?_⟩
    have hl1 : (ω (lead c)).2 = 1 := by rw [(hlead c).1]
    have hl_fst : (ω (lead c)).1 = c.1 + 1 := by rw [(hlead c).1]
    rw [phiAInv_pow_apply hω hl1 ((ω s).2 - 1) (by rw [hl_fst, ← hsc]; omega), hl_fst]
    exact Prod.ext hsc.symm (by omega)
  constructor
  · rintro ⟨z, rfl⟩
    have hstep : ∀ x : Fin n, (ω (phiAInv ω x)).1 = (ω x).1 := fun x ↦ by
      rw [phiAInv_apply_of_is hω]; rfl
    have hstep_inv : ∀ x : Fin n, (ω ((phiAInv ω)⁻¹ x)).1 = (ω x).1 := fun x ↦ by
      simpa [Equiv.Perm.inv_def] using (hstep ((phiAInv ω).symm x)).symm
    induction z using Int.induction_on with
    | zero => simp
    | succ m ih => rw [add_comm (m : ℤ) 1, zpow_add, Equiv.Perm.mul_apply, zpow_one, hstep, ih]
    | pred m ih =>
      rw [sub_eq_neg_add, zpow_add, Equiv.Perm.mul_apply, zpow_neg_one, hstep_inv, ih]
  · intro huv
    obtain ⟨cu, du, hdu, rfl⟩ := hreach u
    obtain ⟨cv, dv, hdv, rfl⟩ := hreach v
    have hcu_fst : (ω (lead cu)).1 = cu.1 + 1 := by rw [(hlead cu).1]
    have hcv_fst : (ω (lead cv)).1 = cv.1 + 1 := by rw [(hlead cv).1]
    have hcu1 : (ω (lead cu)).2 = 1 := by rw [(hlead cu).1]
    have hcv1 : (ω (lead cv)).2 = 1 := by rw [(hlead cv).1]
    rw [phiAInv_pow_apply hω hcu1 du (by rwa [hcu_fst]),
      phiAInv_pow_apply hω hcv1 dv (by rwa [hcv_fst]), hcu_fst, hcv_fst] at huv
    have hce : cu = cv := Fin.ext (by omega)
    subst hce
    exact (Equiv.Perm.sameCycle_pow_left.mpr (Equiv.Perm.SameCycle.refl _ _)).trans
      (Equiv.Perm.sameCycle_pow_right.mpr (Equiv.Perm.SameCycle.refl _ _))

private lemma phiA_phiAInv {n k : ℕ} {ω : Fin n → ℕ × ℕ} (hω : ω ∈ typeARGWordsFirst n k) :
    phiA (phiAInv ω) = ω := by
  obtain ⟨hRG, hmax⟩ := mem_typeARGWordsFirst.mp hω
  obtain ⟨lead, hmono, hlead⟩ := exists_leader_strictMono_of_mem_typeARGWordsFirst hω
  let π := phiAInv ω
  have hmin_eq : ∀ s : Fin n, permCycleMin π s = lead ⟨(ω s).1 - 1, by
      have := hRG.1 s
      have hsup := Finset.le_sup (f := fun u : Fin n ↦ (ω u).1) (Finset.mem_univ s)
      rw [← typeARGWordFirstMax_def, hmax] at hsup
      omega⟩ := by
    intro s
    have hs1 := hRG.1 s
    have hsk : (ω s).1 ≤ k := by
      have hsup := Finset.le_sup (f := fun u : Fin n ↦ (ω u).1) (Finset.mem_univ s)
      rwa [← typeARGWordFirstMax_def, hmax] at hsup
    let c : Fin k := ⟨(ω s).1 - 1, by omega⟩
    have hsc : (ω s).1 = c.1 + 1 := by dsimp [c]; omega
    have hsc_cyc : π.SameCycle s (lead c) := by
      rw [phiAInv_sameCycle_iff hRG, (hlead c).1]
      exact hsc
    have hlead_mem : lead c ∈ permOrbit π s := (mem_permOrbit_iff π s _).mpr hsc_cyc
    refine le_antisymm (Finset.min'_le _ _ hlead_mem) ?_
    obtain ⟨y, hy_mem, hy_eq⟩ : ∃ y ∈ permOrbit π s, permCycleMin π s = y :=
      ⟨permCycleMin π s, Finset.min'_mem _ _, rfl⟩
    have hsy : π.SameCycle s y := (mem_permOrbit_iff π s y).mp hy_mem
    have hyc : (ω y).1 = c.1 + 1 := by
      rw [← (phiAInv_sameCycle_iff hRG s y).mp hsy, hsc]
    exact hy_eq ▸ (hlead c).2.2 y hyc
  have hmins : permCycleMins π = Finset.univ.image lead := by
    ext m
    simp only [permCycleMins, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨s, rfl⟩
      rw [hmin_eq s]
      exact ⟨_, rfl⟩
    · rintro ⟨c, rfl⟩
      refine ⟨lead c, ?_⟩
      rw [hmin_eq (lead c)]
      congr 1
      exact Fin.ext (by dsimp only; rw [(hlead c).1]; simp)
  funext s
  have hs1 := hRG.1 s
  have hsk : (ω s).1 ≤ k := by
    have hsup := Finset.le_sup (f := fun u : Fin n ↦ (ω u).1) (Finset.mem_univ s)
    rwa [← typeARGWordFirstMax_def, hmax] at hsup
  let c : Fin k := ⟨(ω s).1 - 1, by omega⟩
  have hsc : (ω s).1 = c.1 + 1 := by dsimp [c]; omega
  have hrank : #((permCycleMins π).filter (· < lead c)) = c.1 := by
    rw [hmins]
    have hfilt : (Finset.univ.image lead).filter (· < lead c) =
        (Finset.univ.filter (· < c)).image lead := by
      ext m
      simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨⟨d, rfl⟩, hlt⟩
        exact ⟨d, hmono.lt_iff_lt.mp hlt, rfl⟩
      · rintro ⟨d, hlt, rfl⟩
        exact ⟨⟨d, rfl⟩, hmono.lt_iff_lt.mpr hlt⟩
    rw [hfilt, Finset.card_image_of_injective _ hmono.injective]
    have : Finset.univ.filter (· < c) = Finset.Iio c := by ext; simp
    rw [this, Fin.card_Iio]
  have hs_mem : ω s ∈ ({(ω s).1} : Finset ℕ) ×ˢ
      Finset.Icc 1 #{u : Fin n | (ω u).1 = (ω s).1} := by
    rw [← image_filter_fst_eq_product_Icc hω hs1.1 hsk]
    exact Finset.mem_image_of_mem ω (by simp)
  rw [Finset.mem_product, Finset.mem_Icc] at hs_mem
  let L := #{u : Fin n | (ω u).1 = c.1 + 1}
  have hl1 : (ω (lead c)).2 = 1 := by rw [(hlead c).1]
  have hl_fst : (ω (lead c)).1 = c.1 + 1 := by rw [(hlead c).1]
  have hLn : L ≤ n := (Finset.card_le_univ _).trans (by simp)
  have hpow_s : (π ^ ((ω s).2 - 1)) (lead c) = s := by
    apply hRG.2.1
    rw [phiAInv_pow_apply hRG hl1 ((ω s).2 - 1) (by rw [hl_fst, ← hsc]; omega), hl_fst]
    exact Prod.ext hsc.symm (by omega)
  have hinj_pow : ∀ d₁ d₂ : ℕ, d₁ < d₂ → d₂ < L → (π ^ d₁) (lead c) ≠ (π ^ d₂) (lead c) := by
    intro d₁ d₂ hd12 hd2L heq
    have h1 := phiAInv_pow_apply hRG hl1 d₁ (by rw [hl_fst]; omega)
    have h2 := phiAInv_pow_apply hRG hl1 d₂ (by rw [hl_fst]; omega)
    rw [heq, h2] at h1
    have hsnd : d₂ + 1 = d₁ + 1 := (Prod.mk.injEq _ _ _ _).mp h1 |>.2
    omega
  rw [phiA_eq, hmin_eq s]
  have hmin_c : lead ⟨(ω s).1 - 1, by omega⟩ = lead c := rfl
  have hidx_eq : ((List.range n).map (fun d ↦ (π ^ d) (lead c))).idxOf s = (ω s).2 - 1 := by
    have hidx' := idxOf_map_range_pow π (lead c) (d := (ω s).2 - 1) hLn hinj_pow
      (by rw [hsc] at hs_mem; dsimp only [L]; omega)
    rwa [hpow_s] at hidx'
  rw [hmin_c, hrank, hidx_eq]
  exact Prod.ext (by omega) (by omega)

private lemma phiAInv_phiA {n : ℕ} (π : Equiv.Perm (Fin n)) : phiAInv (phiA π) = π := by
  let k := TauCeti.orbitCount π
  have hmem : phiA π ∈ typeARGWordsFirst n k := phiA_mem_typeARGWordsFirst π rfl
  have hRG : IsTypeARGWordFirst (phiA π) := (mem_typeARGWordsFirst.mp hmem).1
  refine Equiv.ext fun t ↦ hRG.2.1 ?_
  rw [phiAInv_apply_of_is hRG]
  have hcard : #(permCycleMins π) = k := card_permCycleMins_eq_orbitCount π
  let e : Fin k ↪o Fin n := (permCycleMins π).orderEmbOfFin hcard
  have he_surj : ∀ m ∈ permCycleMins π, ∃ c : Fin k, e c = m := by
    intro m hm
    have hmap : ((Finset.univ : Finset (Fin k)).image e) = permCycleMins π :=
      Finset.eq_of_subset_of_card_le
        (fun x hx ↦ by obtain ⟨c, -, rfl⟩ := Finset.mem_image.mp hx; exact
          Finset.orderEmbOfFin_mem _ hcard c)
        (by rw [Finset.card_image_of_injective _ e.injective, Finset.card_univ, Fintype.card_fin,
          hcard])
    rw [← hmap, Finset.mem_image] at hm
    obtain ⟨c, -, rfl⟩ := hm
    exact ⟨c, rfl⟩
  obtain ⟨c, hc⟩ := he_surj (permCycleMin π t) (Finset.mem_image_of_mem _ (Finset.mem_univ t))
  have he_idem : permCycleMin π (e c) = e c := by
    obtain ⟨x, -, hx⟩ := Finset.mem_image.mp (Finset.orderEmbOfFin_mem (permCycleMins π) hcard c)
    rw [← hx, permCycleMin_idem]
  have hrank_c : #((permCycleMins π).filter (· < e c)) = c.1 := by
    have hfilter : (permCycleMins π).filter (· < e c) =
        (Finset.univ.filter (· < c)).image e := by
      ext m
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · rintro ⟨hm, hlt⟩
        obtain ⟨d, rfl⟩ := he_surj m hm
        exact ⟨d, e.lt_iff_lt.mp hlt, rfl⟩
      · rintro ⟨d, hlt, rfl⟩
        exact ⟨Finset.orderEmbOfFin_mem _ hcard d, e.lt_iff_lt.mpr hlt⟩
    rw [hfilter, Finset.card_image_of_injective _ e.injective]
    have : Finset.univ.filter (· < c) = Finset.Iio c := by ext; simp
    rw [this, Fin.card_Iio]
  obtain ⟨L, hL1, hLn, hLper, hinj⟩ := exists_min_period_fin π (e c)
  have hsc_t : π.SameCycle (e c) t := by
    rw [← permCycleMin_eq_iff, he_idem, hc]
  obtain ⟨z, rfl⟩ := hsc_t
  obtain ⟨r, hr_lt, hpow_r⟩ := exists_mod_pow_of_zpow π (e c) hL1 hLper z
  rw [hpow_r]
  have hmin_r : permCycleMin π ((π ^ r) (e c)) = e c := by
    rw [permCycleMin_pow, he_idem]
  have hphi_r : phiA π ((π ^ r) (e c)) = (c.1 + 1, r + 1) := by
    rw [phiA_eq, hmin_r, hrank_c, idxOf_map_range_pow π (e c) hLn hinj hr_lt]
    exact Prod.ext (by omega) rfl
  have hset_card : #{s : Fin n | (phiA π s).1 = c.1 + 1} = L := by
    have hset : ({s : Fin n | (phiA π s).1 = c.1 + 1} : Finset (Fin n)) =
        (Finset.range L).image (fun d ↦ (π ^ d) (e c)) := by
      ext s
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
        Finset.mem_range]
      constructor
      · intro hs
        obtain ⟨d, hd⟩ := he_surj (permCycleMin π s)
          (Finset.mem_image_of_mem _ (Finset.mem_univ s))
        rw [phiA_eq, ← hd] at hs
        have hrank_d : #((permCycleMins π).filter (· < e d)) = d.1 := by
          have hfilter : (permCycleMins π).filter (· < e d) =
              (Finset.univ.filter (· < d)).image e := by
            ext m
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
            constructor
            · rintro ⟨hm, hlt⟩
              obtain ⟨u, rfl⟩ := he_surj m hm
              exact ⟨u, e.lt_iff_lt.mp hlt, rfl⟩
            · rintro ⟨u, hlt, rfl⟩
              exact ⟨Finset.orderEmbOfFin_mem _ hcard u, e.lt_iff_lt.mpr hlt⟩
          rw [hfilter, Finset.card_image_of_injective _ e.injective]
          have : Finset.univ.filter (· < d) = Finset.Iio d := by ext; simp
          rw [this, Fin.card_Iio]
        rw [hrank_d] at hs
        have hdc : d = c := Fin.ext (by omega)
        have hsc : π.SameCycle (e c) s := by
          rw [← permCycleMin_eq_iff, he_idem, ← hd, hdc]
        obtain ⟨w, rfl⟩ := hsc
        obtain ⟨q, hq_lt, hpow_q⟩ := exists_mod_pow_of_zpow π (e c) hL1 hLper w
        exact ⟨q, hq_lt, hpow_q.symm⟩
      · rintro ⟨q, _, rfl⟩
        rw [phiA_eq, permCycleMin_pow, he_idem, hrank_c]
        omega
    rw [hset, Finset.card_image_of_injOn]
    · exact Finset.card_range L
    · intro a ha b hb hab
      simp only [Finset.mem_coe, Finset.mem_range] at ha hb
      rcases lt_trichotomy a b with hlt | rfl | hgt
      · exact absurd hab (hinj a b hlt hb)
      · rfl
      · exact absurd hab.symm (hinj b a hgt ha)
  dsimp [nextPairRG]
  rw [hphi_r, hset_card]
  have hpi_next : π ((π ^ r) (e c)) = (π ^ (r + 1)) (e c) := by
    rw [pow_succ', Equiv.Perm.mul_apply]
  rw [hpi_next]
  by_cases hlt : r + 1 < L
  · rw [ite_eq_left hlt]
    rw [phiA_eq, permCycleMin_pow, he_idem, hrank_c, idxOf_map_range_pow π (e c) hLn hinj hlt]
    exact Prod.ext (by omega) rfl
  · have hr1_eq : r + 1 = L := by omega
    rw [ite_eq_right hlt, hr1_eq, hLper]
    have hidx0 := idxOf_map_range_pow π (e c) hLn hinj hL1
    simp only [pow_zero, Equiv.Perm.one_apply] at hidx0
    rw [phiA_eq, he_idem, hrank_c, hidx0]
    exact Prod.ext (by omega) rfl

private lemma orbitCount_phiAInv_eq {n k : ℕ} {ω : Fin n → ℕ × ℕ} (hω : ω ∈ typeARGWordsFirst n k) :
    TauCeti.orbitCount (phiAInv ω) = k := by
  have hRG := (mem_typeARGWordsFirst.mp hω).1
  have hmax := (mem_typeARGWordsFirst.mp hω).2
  let π := phiAInv ω
  rw [← card_permCycleMins_eq_orbitCount π]
  obtain ⟨lead, hmono, hlead⟩ := exists_leader_strictMono_of_mem_typeARGWordsFirst hω
  have hmin_eq : ∀ s : Fin n, ∃ c : Fin k, permCycleMin π s = lead c := by
    intro s
    have hs1 := hRG.1 s
    have hsk : (ω s).1 ≤ k := by
      have hsup := Finset.le_sup (f := fun u : Fin n ↦ (ω u).1) (Finset.mem_univ s)
      rwa [← typeARGWordFirstMax_def, hmax] at hsup
    let c : Fin k := ⟨(ω s).1 - 1, by omega⟩
    have hsc : (ω s).1 = c.1 + 1 := by dsimp [c]; omega
    refine ⟨c, ?_⟩
    have hsc_cyc : π.SameCycle s (lead c) := by
      rw [phiAInv_sameCycle_iff hRG, (hlead c).1]
      exact hsc
    have hlead_mem : lead c ∈ permOrbit π s := (mem_permOrbit_iff π s _).mpr hsc_cyc
    refine le_antisymm (Finset.min'_le _ _ hlead_mem) ?_
    obtain ⟨y, hy_mem, hy_eq⟩ : ∃ y ∈ permOrbit π s, permCycleMin π s = y :=
      ⟨permCycleMin π s, Finset.min'_mem _ _, rfl⟩
    have hsy : π.SameCycle s y := (mem_permOrbit_iff π s y).mp hy_mem
    have hyc : (ω y).1 = c.1 + 1 := by
      rw [← (phiAInv_sameCycle_iff hRG s y).mp hsy, hsc]
    exact hy_eq ▸ (hlead c).2.2 y hyc
  have hmins : permCycleMins π = Finset.univ.image lead := by
    ext m
    simp only [permCycleMins, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨s, rfl⟩
      obtain ⟨c, hc⟩ := hmin_eq s
      exact ⟨c, hc.symm⟩
    · rintro ⟨c, rfl⟩
      obtain ⟨d, hd⟩ := hmin_eq (lead c)
      have hsame : π.SameCycle (lead c) (lead d) :=
        hd ▸ (sameCycle_permCycleMin π (lead c))
      rw [phiAInv_sameCycle_iff hRG, (hlead c).1, (hlead d).1] at hsame
      have hcd : c = d := Fin.ext (by omega)
      subst hcd
      exact ⟨lead c, hd⟩
  rw [hmins, Finset.card_image_of_injective _ hmono.injective, Finset.card_univ, Fintype.card_fin]

/-- The standard-form cycle encoding $\Phi^A$ restricts to an equivalence between permutations
$\pi \in S_n$ with $k$ cycles (`TauCeti.orbitCount π = k`) and type $A$ RG-words of the first
kind in $R_{(i)}^A(n, k)$. -/
noncomputable def phiAEquiv (n k : ℕ) :
    {π : Equiv.Perm (Fin n) // TauCeti.orbitCount π = k} ≃
      {ω : Fin n → ℕ × ℕ // ω ∈ typeARGWordsFirst n k} where
  toFun π := ⟨phiA π.1, phiA_mem_typeARGWordsFirst π.1 π.2⟩
  invFun ω := ⟨phiAInv ω.1, orbitCount_phiAInv_eq ω.2⟩
  left_inv π := Subtype.ext (phiAInv_phiA π.1)
  right_inv ω := Subtype.ext (phiA_phiAInv ω.2)

/-- Enumeration of type $A$ RG-words of the first kind: $\#R_{(i)}^A(n, k) = s(n, k)$. -/
theorem card_typeARGWordsFirst (n k : ℕ) :
    #(typeARGWordsFirst n k) = n.stirlingFirst k := by
  have hcard : #{π : Equiv.Perm (Fin n) | TauCeti.orbitCount π = k} =
      #(typeARGWordsFirst n k) := by
    rw [← Fintype.card_coe (Finset.univ.filter fun π : Equiv.Perm (Fin n) ↦
        TauCeti.orbitCount π = k),
      ← Fintype.card_coe (typeARGWordsFirst n k)]
    let e₁ : {π : Equiv.Perm (Fin n) // π ∈ Finset.univ.filter fun σ ↦
        TauCeti.orbitCount σ = k} ≃
        {π : Equiv.Perm (Fin n) // TauCeti.orbitCount π = k} :=
      { toFun := fun ⟨π, h⟩ ↦ ⟨π, by simpa using h⟩
        invFun := fun ⟨π, h⟩ ↦ ⟨π, by simpa using h⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    exact Fintype.card_congr (e₁.trans (phiAEquiv n k))
  rw [← hcard, Equiv.Perm.card_filter_orbitCount_eq, Fintype.card_fin]

/-! ### Examples in $S_9$ -/

/-- The standard-form permutation $(1,7)(2,5,4,9)(3,8)(6) \in S_9$ (encoded on `Fin 9`). -/
def examRGA1Perm : Equiv.Perm (Fin 9) where
  toFun := (![(6 : Fin 9), 4, 7, 8, 3, 5, 0, 2, 1] ·)
  invFun := (![(6 : Fin 9), 8, 7, 4, 1, 5, 0, 2, 3] ·)
  left_inv := by decide
  right_inv := by decide

/-- The $S_9$ RG-word $((1,1),(2,1),(3,1),(2,3),(2,2),(4,1),(1,2),(3,2),(2,4))$. -/
def examRGA1Word : Fin 9 → ℕ × ℕ :=
  ![(1, 1), (2, 1), (3, 1), (2, 3), (2, 2), (4, 1), (1, 2), (3, 2), (2, 4)]

/-- Verification that $\Phi^A$ maps `examRGA1Perm` to `examRGA1Word` in $R_{(i)}^A(9, 4)$. -/
theorem phiA_examRGA1Perm : phiA examRGA1Perm = examRGA1Word := by
  funext i; rw [phiA_eq]; revert i; decide

/-- Membership of `examRGA1Word` in $R_{(i)}^A(9, 4)$. -/
theorem examRGA1Word_mem : examRGA1Word ∈ typeARGWordsFirst 9 4 := by
  rw [mem_typeARGWordsFirst]; decide

/-- Two indices share the first coordinate under $\Phi^A(\pi)$ iff they belong to the same
cycle of $\pi$. -/
theorem phiA_fst_eq_iff_sameCycle {n : ℕ} (π : Equiv.Perm (Fin n)) (i j : Fin n) :
    (phiA π i).1 = (phiA π j).1 ↔ π.SameCycle i j := by
  have hRG : IsTypeARGWordFirst (phiA π) :=
    (mem_typeARGWordsFirst.mp (phiA_mem_typeARGWordsFirst π rfl)).1
  have hiff := phiAInv_sameCycle_iff hRG i j
  rw [phiAInv_phiA π] at hiff
  exact hiff.symm

/-- If the first $r \le n$ indices belong to pairwise distinct cycles of $\pi$, then $\Phi^A(\pi)$
starts with $(1, 1), (2, 1), \dots, (r, 1)$. -/
theorem phiA_apply_prefix_of_pairwise_not_sameCycle {n r : ℕ} (π : Equiv.Perm (Fin n))
    (hr : r ≤ n)
    (hdisj : ∀ s t : Fin r,
      π.SameCycle ⟨s.1, Nat.lt_of_lt_of_le s.2 hr⟩ ⟨t.1, Nat.lt_of_lt_of_le t.2 hr⟩ → s = t)
    (t : Fin r) :
    phiA π ⟨t.1, Nat.lt_of_lt_of_le t.2 hr⟩ = (t.1 + 1, 1) := by
  have hmin : ∀ u : Fin r,
      permCycleMin π ⟨u.1, Nat.lt_of_lt_of_le u.2 hr⟩ = ⟨u.1, Nat.lt_of_lt_of_le u.2 hr⟩ := by
    intro u
    let ui : Fin n := ⟨u.1, Nat.lt_of_lt_of_le u.2 hr⟩
    have hle : permCycleMin π ui ≤ ui := Finset.min'_le _ ui (mem_permOrbit_self π ui)
    have hlt_r : (permCycleMin π ui).1 < r := lt_of_le_of_lt hle u.2
    let m : Fin r := ⟨(permCycleMin π ui).1, hlt_r⟩
    have hm_eq : (⟨m.1, Nat.lt_of_lt_of_le m.2 hr⟩ : Fin n) = permCycleMin π ui := Fin.ext rfl
    have heq : m = u := hdisj m u (hm_eq ▸ (sameCycle_permCycleMin π ui).symm)
    have hval : m.1 = u.1 := congrArg Fin.val heq
    exact hm_eq.symm.trans (Fin.ext hval)
  let ti : Fin n := ⟨t.1, Nat.lt_of_lt_of_le t.2 hr⟩
  have hfilt : (permCycleMins π).filter (· < ti) = Finset.univ.filter (· < ti) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp]
    intro hx
    have hxr : x.1 < r := lt_trans hx t.2
    exact Finset.mem_image.mpr ⟨x, Finset.mem_univ x, hmin ⟨x.1, hxr⟩⟩
  have hcard : #((permCycleMins π).filter (· < ti)) = t.1 := by
    rw [hfilt]
    have hIio : Finset.univ.filter (· < ti) = Finset.Iio ti := by ext; simp
    rw [hIio, Fin.card_Iio]
  obtain ⟨L, hL1, hLn, -, hinj⟩ := exists_min_period_fin π ti
  have hidx := idxOf_map_range_pow π ti hLn hinj hL1
  simp only [pow_zero, Equiv.Perm.one_apply] at hidx
  rw [phiA_eq, hmin t, hcard, hidx]
  exact Prod.ext (by omega) rfl

end Papers.arxiv_2401_08365
