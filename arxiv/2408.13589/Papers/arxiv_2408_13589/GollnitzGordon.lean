module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammed L. Nadji, Moussa Ahmia,
   "$s$-Modular, $s$-congruent and $s$-duplicate partitions", arXiv:2408.13589v1,
   https://arxiv.org/abs/2408.13589v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.QSeries.AndrewsGollnitzGordon
public import PaperLib.NumberTheory.QSeries.RamanujanTheta
public import PaperLib.RingTheory.HabiroRing.QAnalogue
public import Papers.arxiv_2408_13589.Defs

import Mathlib.Combinatorics.Enumerative.Partition.Glaisher
import Mathlib.Tactic
import TauCeti.RingTheory.PowerSeries.Expand

/-!
# Simultaneously $s$-Congruent and $t$-Distinct Partitions and Göllnitz–Gordon Theorems

Generating functions, $q$-series sum-product identities, and partition equinumerosity theorems for
Section 3 of `arXiv:2408.13589` (Nadji–Moussa, 2024), proved under standard Lean axioms:

* `\eqref{gfcongdist}` (`sCongruentTDistinctSeries`, `HasProd`/`tprod`/algebraic forms) and
  `(4, 4, 9)` witness (`example_sCongruentTDistinctCount_4_4_9`).
* Theorem 12 (`thm_12_gollnitzGordon_combinatorial`, `thm_12_gollnitzGordon_sum_prod_one`,
  `thm_12_gollnitzGordon_sum_prod_three`, via `andrewsGGJ R 2 2` and `andrewsGGJ R 2 1`).
* Theorem 13 (`thm_13_andrews_gollnitzGordon`, `thm_13_andrews_gollnitzGordon_series`).
* Theorems 14–15 (`eSetSeries`, `thm_14_eSetSeries_*`, `thm_15_*`) and `\mathbb{E}_6^3(14)`
  (`example_eSetCount_6_3_14`, noting `paper.tex:1260` prints `(11, 3)` as a minor typo for
  `(11, 1^3)` since `3 ≡ 3 (mod 18)` is excluded from `\mathbb{E}_6^3`).
* Corollary 2 (`cor_2_gollnitzGordon`), Ramanujan theta specializations (`t = 3, 5`), and Table 12
  (`table_12_cor_2_witness`).
-/

public section

open PowerSeries (X expand rescale pentagonalSeries invOfUnit)
open scoped Finset PowerSeries PowerSeries.WithPiTopology

namespace Papers.arxiv_2408_13589

/-! ### Private Helpers -/

private theorem hasProd_of_eventually_coeff_eq {R : Type*} [CommSemiring R] [TopologicalSpace R]
    {f : ℕ → R⟦X⟧} {g : R⟦X⟧}
    (h : ∀ d : ℕ, ∀ᶠ s : Finset ℕ in Filter.atTop, (∏ i ∈ s, f i).coeff d = g.coeff d) :
    HasProd f g := by
  rw [HasProd, PowerSeries.WithPiTopology.tendsto_iff_coeff_tendsto]
  exact fun d ↦ tendsto_nhds_of_eventually_eq (h d)

private theorem eventually_coeff_of_hasProd_discrete {R : Type*} [CommSemiring R]
    [TopologicalSpace R] [DiscreteTopology R] {f : ℕ → R⟦X⟧} {g : R⟦X⟧}
    (h : HasProd f g) (d : ℕ) :
    ∀ᶠ s : Finset ℕ in Filter.atTop, (∏ i ∈ s, f i).coeff d = g.coeff d := by
  rw [HasProd, PowerSeries.WithPiTopology.tendsto_iff_coeff_tendsto] at h
  have hd := h d; rwa [nhds_discrete, Filter.tendsto_pure] at hd

private theorem eq_ringInverse_of_mul_eq_one {R : Type*} [CommRing R] {a b : R⟦X⟧}
    (h : a * b = 1) : Ring.inverse b = a := by
  rw [← one_mul (Ring.inverse b), ← h, mul_assoc,
    Ring.mul_inverse_cancel b (.of_mul_eq_one_right a h), mul_one]

private theorem ringInverse_mul_eq_mul_ringInverse {R : Type*} [CommRing R] {u v : R⟦X⟧}
    (hu : IsUnit u) (hv : IsUnit v) : Ring.inverse (u * v) = Ring.inverse u * Ring.inverse v :=
  eq_ringInverse_of_mul_eq_one (by
    rw [mul_mul_mul_comm, Ring.inverse_mul_cancel u hu, Ring.inverse_mul_cancel v hv, mul_one])

private theorem isUnit_one_sub_X_pow {R : Type*} [CommRing R] {k : ℕ} (hk : k ≠ 0) :
    IsUnit (1 - X ^ k : R⟦X⟧) :=
  PowerSeries.isUnit_iff_constantCoeff.mpr (by simp [PowerSeries.constantCoeff_X, zero_pow hk])

private theorem isUnit_oddDistincts_mul_expand {R : Type*} [CommRing R] {s : ℕ} (hs : s ≠ 0) :
    IsUnit (rescale (-1) (Nat.Partition.oddDistinctsSeries R) *
      expand s hs (pentagonalSeries R)) :=
  PowerSeries.isUnit_iff_constantCoeff.mpr (by
    rw [map_mul, ← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_rescale, pow_zero,
      one_mul, PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.constantCoeff_expand,
      Nat.Partition.constantCoeff_oddDistinctsSeries, PowerSeries.constantCoeff_pentagonalSeries,
      mul_one]; exact isUnit_one)

private theorem sum_range_pow_mul_one_sub {A : Type*} [CommRing A] (y : A) (t : ℕ) :
    (∑ j ∈ Finset.range t, y ^ j) * (1 - y) = 1 - y ^ t := by
  induction t with
  | zero => simp
  | succ t ih => rw [Finset.sum_range_succ, add_mul, ih]; ring

private theorem hasProd_one_sub_X_pow_mul_succ {R : Type*} [CommRing R] [TopologicalSpace R]
    {m : ℕ} (hm : m ≠ 0) :
    HasProd (fun n : ℕ ↦ (1 - X ^ (m * (n + 1)) : R⟦X⟧)) (expand m hm (pentagonalSeries R)) :=
  (PowerSeries.hasProd_expand_comp
    (PowerSeries.WithPiTopology.hasProd_one_sub_X_pow R) m hm).congr_fun fun _ ↦ by
      simp [← pow_mul]

private theorem mul_ite_one_eq {M : Type*} [CommMonoid M] {P₁ P₂ : Prop}
    [Decidable P₁] [Decidable P₂] [Decidable (P₁ ∨ P₂)] (hdisj : ¬ (P₁ ∧ P₂)) (y : M) :
    (if P₁ then y else 1) * (if P₂ then y else 1) = if P₁ ∨ P₂ then y else 1 := by
  by_cases h1 : P₁ <;> by_cases h2 : P₂
  · exact absurd ⟨h1, h2⟩ hdisj
  all_goals simp [h1, h2]

private theorem tsum_ite_mul_ite_one_sub {R : Type*} [CommRing R] [TopologicalSpace R]
    [DiscreteTopology R] {Q P₁ P₂ : Prop} [Decidable Q] [Decidable P₁] [Decidable P₂]
    (hdisj : ¬ (Q ∧ P₂)) (hcov : P₁ ↔ Q ∨ P₂) (m : ℕ) :
    (if Q then ∑' j : ℕ, (X : R⟦X⟧) ^ ((m + 1) * j) else 1) *
      (if P₁ then 1 - (X : R⟦X⟧) ^ (m + 1) else 1) =
      if P₂ then 1 - (X : R⟦X⟧) ^ (m + 1) else 1 := by
  by_cases hq : Q <;> by_cases hp2 : P₂
  · exact absurd ⟨hq, hp2⟩ hdisj
  · simp only [hq, hp2, hcov.mpr (Or.inl hq), ↓reduceIte, pow_mul]
    exact PowerSeries.WithPiTopology.tsum_pow_mul_one_sub_of_constantCoeff_eq_zero (by simp)
  · simp [hq, hp2, hcov.mpr (Or.inr hp2)]
  · simp [hq, hp2, show ¬ P₁ from fun h ↦ (hcov.mp h).elim hq hp2]

private theorem hasProd_ite_of_injective {R : Type*} [CommRing R] [TopologicalSpace R]
    {P : ℕ → Prop} [DecidablePred P] {g : ℕ → R⟦X⟧} {S : R⟦X⟧} (e : ℕ → ℕ)
    (he : Function.Injective e) (hmem : ∀ i, P (i + 1) ↔ i ∈ Set.range e)
    (hg : HasProd (fun j ↦ g (e j + 1)) S) :
    HasProd (fun i : ℕ ↦ if P (i + 1) then g (i + 1) else 1) S := by
  rw [← he.hasProd_iff fun i hi ↦ ite_eq_right_iff.mpr fun hp ↦ absurd ((hmem i).mp hp) hi]
  exact hg.congr_fun fun j ↦ ite_eq_left_iff.mpr fun hnot ↦
    absurd ((hmem (e j)).mpr ⟨j, rfl⟩) hnot

private theorem hasProd_ite_dvd {R : Type*} [CommRing R] [TopologicalSpace R] {m : ℕ}
    (hm0 : 0 < m) (g : ℕ → R⟦X⟧) {S : R⟦X⟧} (hg : HasProd (fun j ↦ g (m * (j + 1))) S) :
    HasProd (fun i : ℕ ↦ if m ∣ (i + 1) then g (i + 1) else 1) S :=
  hasProd_ite_of_injective (P := fun k ↦ m ∣ k) (g := g) (fun j ↦ m * (j + 1) - 1)
    (fun j₁ j₂ h ↦ by
      have := Nat.mul_pos hm0 (by omega : 0 < j₁ + 1)
      have := Nat.mul_pos hm0 (by omega : 0 < j₂ + 1); dsimp only at h
      have := Nat.mul_left_cancel hm0 (by omega : m * (j₁ + 1) = m * (j₂ + 1)); omega)
    (fun i ↦ ⟨fun ⟨k, hk⟩ ↦ ⟨k - 1, by
        rcases eq_or_ne k 0 with rfl | hk0; · simp at hk
        have : m * (k - 1 + 1) = i + 1 := by rw [Nat.sub_add_cancel (by omega), ← hk]
        dsimp only; omega⟩,
      fun ⟨k, hk⟩ ↦ ⟨k + 1, by
        have h1 := Nat.mul_pos hm0 (by omega : 0 < k + 1); dsimp only at hk
        rw [← hk, Nat.sub_add_cancel h1]⟩⟩)
    (hg.congr_fun fun j ↦ by rw [Nat.sub_add_cancel (Nat.mul_pos hm0 (by omega : 0 < j + 1))])

private theorem hasProd_one_sub_X_pow_odd_mul_expand {R : Type*} [CommRing R] [TopologicalSpace R]
    {t : ℕ} (ht0 : t ≠ 0) :
    HasProd (fun n : ℕ ↦ (1 - (X : R⟦X⟧) ^ (t * (2 * n + 1))))
      (expand t ht0 (rescale (-1) (Nat.Partition.oddDistinctsSeries R))) :=
  (PowerSeries.hasProd_expand_comp
    (Nat.Partition.hasProd_one_sub_X_pow_odd R) t ht0).congr_fun fun _ ↦ by simp [← pow_mul]

private theorem hasProd_inv_pentagonal {R : Type*} [CommRing R] [TopologicalSpace R]
    [DiscreteTopology R] :
    HasProd (fun n : ℕ ↦ Ring.inverse (1 - (X : R⟦X⟧) ^ (n + 1)))
      (Nat.Partition.partitionSeries R) :=
  (Nat.Partition.hasProd_partitionSeries R).congr_fun fun n ↦ by
    simp_rw [pow_mul]
    exact eq_ringInverse_of_mul_eq_one
      (PowerSeries.WithPiTopology.tsum_pow_mul_one_sub_of_constantCoeff_eq_zero (R := R)
        (f := (X : R⟦X⟧) ^ (n + 1)) (by simp))

private theorem hasProd_inv_expand_pentagonal {R : Type*} [CommRing R] [TopologicalSpace R]
    [DiscreteTopology R] {m : ℕ} (hm : m ≠ 0) :
    HasProd (fun n : ℕ ↦ Ring.inverse (1 - (X : R⟦X⟧) ^ (m * (n + 1))))
      (expand m hm (Nat.Partition.partitionSeries R)) :=
  (PowerSeries.hasProd_expand_comp hasProd_inv_pentagonal m hm).congr_fun fun n ↦
    eq_ringInverse_of_mul_eq_one (by
      simpa only [map_mul, map_sub, map_one, map_pow, PowerSeries.expand_X, ← pow_mul] using
        congrArg (expand m hm) (Ring.inverse_mul_cancel _ (isUnit_one_sub_X_pow (R := R)
          (Nat.succ_ne_zero n))))

private theorem hasProd_sCongruent_filter {R : Type*} [CommRing R] [TopologicalSpace R]
    [DiscreteTopology R] {s : ℕ} (hs : Even s) (hs0 : 0 < s) (g : ℕ → R⟦X⟧) {A B : R⟦X⟧}
    (ho : HasProd (fun j : ℕ ↦ g (2 * j + 1)) A) (hd : HasProd (fun j : ℕ ↦ g (s * (j + 1))) B) :
    HasProd (fun i : ℕ ↦ if Odd (i + 1) ∨ s ∣ (i + 1) then g (i + 1) else 1) (A * B) := by
  have ho' : HasProd (fun i : ℕ ↦ if Odd (i + 1) then g (i + 1) else 1) A :=
    hasProd_ite_of_injective (P := Odd) (g := g) (fun j ↦ 2 * j)
      (fun _ _ h ↦ by dsimp only at h; omega)
      (fun i ↦ ⟨fun ⟨k, hk⟩ ↦ ⟨k, by dsimp only; omega⟩,
        fun ⟨k, hk⟩ ↦ ⟨k, by dsimp only at hk; omega⟩⟩) ho
  refine (ho'.mul (hasProd_ite_dvd hs0 g hd)).congr_fun fun i ↦ (mul_ite_one_eq ?_ _).symm
  rintro ⟨hoi, hdi⟩
  exact absurd (even_iff_two_dvd.mpr ((even_iff_two_dvd.mp hs).trans hdi))
    (Nat.not_even_iff_odd.mpr hoi)

private theorem oddsSeries_mul_rescale_neg_one_oddDistincts {R : Type*} [CommRing R] :
    Nat.Partition.oddsSeries R * rescale (-1) (Nat.Partition.oddDistinctsSeries R) = 1 := by
  let _ : TopologicalSpace R := ⊥; have _ : DiscreteTopology R := ⟨rfl⟩
  rw [← (Nat.Partition.hasProd_one_sub_X_pow_odd R).tprod_eq]
  exact Nat.Partition.oddsSeries_mul_tprod_one_sub_odd R

private theorem rescale_neg_one_oddDistincts_mul_expand_two {R : Type*} [CommRing R] :
    rescale (-1) (Nat.Partition.oddDistinctsSeries R) *
        expand 2 (NeZero.ne 2) (pentagonalSeries R) = pentagonalSeries R := by
  simpa [map_mul, PowerSeries.rescale_rescale, PowerSeries.rescale_expand] using congrArg
    (rescale (-1 : R)) (Nat.Partition.oddDistinctsSeries_mul_expand_two_pentagonalSeries R)

private theorem rescale_neg_one_oddDistincts_mul_expand_four {R : Type*} [CommRing R] :
    rescale (-1) (Nat.Partition.oddDistinctsSeries R) *
        expand 4 (NeZero.ne 4) (pentagonalSeries R) = PowerSeries.signedTriangularSeries R := by
  let _ : TopologicalSpace R := ⊥; have _ : DiscreteTopology R := ⟨rfl⟩
  rw [← (Nat.Partition.hasProd_one_sub_X_pow_odd R).tprod_eq,
    ← PowerSeries.signedTriangularSeries_eq_tprod_odd_mul_expand_four]

private theorem sort_count_le {n : ℕ} (p : Nat.Partition n) (x : ℕ) :
    (p.parts.sort (· ≥ ·)).count x ≤ n := by
  have := List.count_le_length (a := x) (l := p.parts.sort (· ≥ ·))
  have := p.card_parts_le; rw [← Multiset.length_sort (· ≥ ·)] at this; omega

private theorem sort_coe_of_pairwise_ge {l : List ℕ} (h : l.Pairwise (· ≥ ·)) :
    (l : Multiset ℕ).sort (· ≥ ·) = l :=
  List.Perm.eq_of_pairwise (fun _ _ _ _ _ _ ↦ by omega) (Multiset.pairwise_sort _ _) h
    (Multiset.coe_eq_coe.mp (Multiset.sort_eq (l : Multiset ℕ) _))

private def genLists (c : ℕ) : List ℕ → ℕ → List (List ℕ)
  | [], 0 => [[]]
  | [], _ + 1 => []
  | a :: as, rem => (List.range (min c (rem / a) + 1)).flatMap fun k ↦
      (genLists c as (rem - k * a)).map (List.replicate k a ++ ·)

private theorem eq_replicate_append_of_le {a : ℕ} {l : List ℕ}
    (hl : l.Pairwise (· ≥ ·)) (hle : ∀ x ∈ l, x ≤ a) :
    ∃ (k : ℕ) (t : List ℕ), l = List.replicate k a ++ t ∧ ∀ x ∈ t, x < a := by
  induction l with
  | nil => exact ⟨0, [], rfl, by simp⟩
  | cons x xs ih =>
    have hp := List.pairwise_cons.mp hl
    rcases eq_or_lt_of_le (hle x (by simp)) with rfl | hxlt
    · obtain ⟨k, t, ht, hta⟩ := ih hp.2 fun y hy ↦ hle y (by simp [hy])
      exact ⟨k + 1, t, by simp [List.replicate_succ, ht], hta⟩
    · exact ⟨0, x :: xs, rfl, fun y hy ↦ (List.mem_cons.mp hy).elim (· ▸ hxlt)
        fun h ↦ lt_of_le_of_lt (hp.1 y h) hxlt⟩

private theorem mem_genLists {c : ℕ} {parts : List ℕ} (hparts : parts.Pairwise (· > ·))
    (hpos : ∀ x ∈ parts, 0 < x) : ∀ {rem : ℕ} {l : List ℕ},
      l.Pairwise (· ≥ ·) → (∀ x ∈ l, x ∈ parts) → (∀ x ∈ l, l.count x ≤ c) → l.sum = rem →
      l ∈ genLists c parts rem := by
  induction parts with
  | nil =>
    rintro rem (_ | ⟨x, _⟩) _ hmem _ hsum
    · subst hsum; simp [genLists]
    · exact absurd (hmem x (by simp)) List.not_mem_nil
  | cons a as ih =>
    intro rem l hl hmem hcnt hsum
    obtain ⟨k, t, rfl, hta⟩ := eq_replicate_append_of_le hl fun x hx ↦
      (List.mem_cons.mp (hmem x hx)).elim (· ▸ le_rfl)
        fun h ↦ ((List.pairwise_cons.mp hparts).1 x h).le
    have hsum_t : k * a + t.sum = rem := by
      simpa [List.sum_append, List.sum_replicate, smul_eq_mul] using hsum
    have hk_le : k ≤ min c (rem / a) := by
      refine le_min ?_ ((Nat.le_div_iff_mul_le (hpos a (by simp))).mpr (by omega))
      rcases eq_or_ne k 0 with rfl | hk0; · exact Nat.zero_le c
      have hca : (List.replicate k a ++ t).count a = k := by
        simp [List.count_append, List.count_eq_zero.mpr fun h ↦ absurd (hta a h) (lt_irrefl _)]
      simpa [hca] using hcnt a (by simp [List.mem_replicate, hk0])
    rw [genLists, List.mem_flatMap]
    exact ⟨k, List.mem_range.mpr (by omega), List.mem_map.mpr ⟨t,
      ih (List.pairwise_cons.mp hparts).2 (fun x hx ↦ hpos x (by simp [hx]))
        (List.pairwise_append.mp hl).2.1
        (fun x hx ↦ (List.mem_cons.mp (hmem x (by simp [hx]))).elim
          (fun h ↦ absurd (h ▸ hta x hx) (lt_irrefl _)) id)
        (fun x hx ↦ (by simp [List.count_append] :
          t.count x ≤ (List.replicate k a ++ t).count x).trans (hcnt x (by simp [hx])))
        (by omega), rfl⟩⟩

private theorem card_eq_genLists_of_parts {n c : ℕ} (P : Nat.Partition n → Prop) [DecidablePred P]
    (parts : List ℕ) (hparts : parts.Pairwise (· > ·)) (hpos : ∀ x ∈ parts, 0 < x)
    (hfwd : ∀ p : Nat.Partition n, P p →
      (∀ x ∈ p.parts.sort (· ≥ ·), x ∈ parts) ∧
      (∀ x ∈ p.parts.sort (· ≥ ·), (p.parts.sort (· ≥ ·)).count x ≤ c))
    (hbwd : ∀ l ∈ genLists c parts n,
      l.Pairwise (· ≥ ·) ∧ l.sum = n ∧ (∀ x ∈ l, 0 < x) ∧
      ∀ (hp : ∀ {x}, x ∈ (l : Multiset ℕ) → 0 < x) (hs : (l : Multiset ℕ).sum = n),
        P ⟨(l : Multiset ℕ), @hp, hs⟩) :
    (Finset.univ.filter P).card = (genLists c parts n).toFinset.card := by
  refine Finset.card_bij (fun p _ ↦ p.parts.sort (· ≥ ·))
    (fun p hp ↦ List.mem_toFinset.mpr (mem_genLists hparts hpos (Multiset.pairwise_sort _ _)
      (hfwd p (Finset.mem_filter.mp hp).2).1 (hfwd p (Finset.mem_filter.mp hp).2).2
      (Nat.Partition.sum_sort_parts p)))
    (fun _ _ _ _ h ↦ Nat.Partition.sort_parts_injective h) fun l hl ↦ ?_
  obtain ⟨hlpw, hsum, hposl, hP⟩ := hbwd l (List.mem_toFinset.mp hl)
  exact ⟨⟨(l : Multiset ℕ), fun hx ↦ hposl _ (Multiset.mem_coe.mp hx), by simpa using hsum⟩,
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hP _ _⟩, sort_coe_of_pairwise_ge hlpw⟩

/-! ### Part 1: Generating Function for `C_s^t(n)` and `(4, 4, 9)` Witness -/

/-- Ordinary generating series `\sum_{n \ge 0} C_s^t(n) X^n \in R\llbracket X \rrbracket` of
partitions simultaneously `s`-congruent and `t`-distinct. -/
@[expose] noncomputable def sCongruentTDistinctSeries (R : Type*) [Semiring R] (s t : ℕ) :
    R⟦X⟧ :=
  PowerSeries.mk fun n ↦ (sCongruentTDistinctCount s t n : R)

theorem sCongruentTDistinctSeries_def (R : Type*) [Semiring R] (s t : ℕ) :
    sCongruentTDistinctSeries R s t =
      PowerSeries.mk fun n ↦ (sCongruentTDistinctCount s t n : R) := rfl

@[simp, grind =] theorem coeff_sCongruentTDistinctSeries (R : Type*) [Semiring R] (s t n : ℕ) :
    (sCongruentTDistinctSeries R s t).coeff n = (sCongruentTDistinctCount s t n : R) :=
  PowerSeries.coeff_mk n _

@[simp] theorem constantCoeff_sCongruentTDistinctSeries (R : Type*) [Semiring R] (s t : ℕ) :
    (sCongruentTDistinctSeries R s t).constantCoeff = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_sCongruentTDistinctSeries,
    sCongruentTDistinctCount_zero, Nat.cast_one]

@[simp] theorem map_sCongruentTDistinctSeries {R S : Type*} [Semiring R] [Semiring S]
    (f : R →+* S) (s t : ℕ) :
    PowerSeries.map f (sCongruentTDistinctSeries R s t) = sCongruentTDistinctSeries S s t :=
  PowerSeries.ext fun _ ↦ by simp

/-- **Equation `\eqref{gfcongdist}` (denominator-free algebraic form)**. -/
theorem sCongruentTDistinctSeries_mul_oddDistincts_mul_expand (R : Type*) [CommRing R] {s t : ℕ}
    (hs : Even s) (hs0 : 0 < s) (ht : 1 ≤ t) :
    sCongruentTDistinctSeries R s t *
        (rescale (-1) (Nat.Partition.oddDistinctsSeries R) *
          expand s hs0.ne' (pentagonalSeries R)) =
      expand t (by omega) (rescale (-1) (Nat.Partition.oddDistinctsSeries R)) *
        expand (t * s) (Nat.mul_ne_zero (by omega) hs0.ne') (pentagonalSeries R) := by
  let _ : TopologicalSpace R := ⊥; have _ : DiscreteTopology R := ⟨rfl⟩
  let w : ℕ → ℕ → R := fun i c ↦ if c = 0 ∨ ((Odd i ∨ s ∣ i) ∧ c < t) then 1 else 0
  have hgen : sCongruentTDistinctSeries R s t = Nat.Partition.genFun w := by
    ext n; rw [coeff_sCongruentTDistinctSeries, sCongruentTDistinctCount_def,
      sCongruentTDistinctPartitions_def, Finset.card_filter, Nat.Partition.coeff_genFun]
    push_cast; refine Finset.sum_congr rfl fun p _ ↦ ?_
    have hprod : p.parts.toFinsupp.prod w =
        if (∀ a ∈ p.parts, Odd a ∨ s ∣ a) ∧ ∀ a ∈ p.parts, p.parts.count a < t then (1 : R)
        else 0 := by
      rw [Finsupp.prod, Multiset.toFinsupp_support]
      trans ∏ a ∈ p.parts.toFinset, if (Odd a ∨ s ∣ a) ∧ p.parts.count a < t then (1 : R) else 0
      · exact Finset.prod_congr rfl fun a ha ↦ by
          simp [w, Multiset.count_ne_zero.mpr (Multiset.mem_toFinset.mp ha)]
      · rw [Finset.prod_boole]; simp [Multiset.mem_toFinset, forall_and]
    simp only [hprod, isSCongruentTDistinct_iff, isSCongruent_iff_odd_or_dvd hs hs0]
  have hgf := Nat.Partition.hasProd_genFun w; rw [← hgen] at hgf
  have hS_prod : HasProd (fun i : ℕ ↦
      if Odd (i + 1) ∨ s ∣ (i + 1) then ∑ j ∈ Finset.range t, ((X : R⟦X⟧) ^ (i + 1)) ^ j
      else 1) (sCongruentTDistinctSeries R s t) := by
    refine hgf.congr_fun fun i ↦ ?_
    by_cases hi : Odd (i + 1) ∨ s ∣ (i + 1)
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hi h,
        tsum_eq_sum (s := Finset.range (t - 1)) fun j hj ↦ by
          rw [Finset.mem_range] at hj
          have hw0 : w (i + 1) (j + 1) = 0 :=
            ite_eq_right_iff.mpr (by rintro (h0 | ⟨_, hlt⟩) <;> omega)
          rw [hw0, zero_smul]]
      conv_lhs => rw [← show t - 1 + 1 = t by omega, Finset.sum_range_succ', pow_zero, add_comm]
      congr 1; refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Finset.mem_range] at hj
      have hw : w (i + 1) (j + 1) = 1 :=
        ite_eq_left_iff.mpr fun h ↦ absurd (Or.inr ⟨hi, by omega⟩) h
      rw [pow_mul, hw, one_smul]
    · simp [hi, show ∀ j : ℕ, w (i + 1) (j + 1) • (X : R⟦X⟧) ^ ((i + 1) * (j + 1)) = 0 from
        fun j ↦ by simp [w, hi]]
  have hQ_rhs := hasProd_sCongruent_filter hs hs0 (fun m ↦ 1 - (X : R⟦X⟧) ^ m)
    (Nat.Partition.hasProd_one_sub_X_pow_odd R) (hasProd_one_sub_X_pow_mul_succ hs0.ne')
  have hNum_rhs := hasProd_sCongruent_filter hs hs0 (fun m ↦ 1 - (X : R⟦X⟧) ^ (t * m))
    (hasProd_one_sub_X_pow_odd_mul_expand (R := R) (by omega))
    ((hasProd_one_sub_X_pow_mul_succ (Nat.mul_ne_zero (by omega : t ≠ 0) hs0.ne')).congr_fun
      fun n ↦ by rw [show t * s * (n + 1) = t * (s * (n + 1)) by ring])
  refine (hS_prod.mul hQ_rhs).unique (hNum_rhs.congr_fun fun i ↦ ?_)
  by_cases hi : Odd (i + 1) ∨ s ∣ (i + 1)
  · simp only [hi, ↓reduceIte]; rw [sum_range_pow_mul_one_sub, ← pow_mul, mul_comm (i + 1) t]
  · simp [hi]

/-- **Equation `\eqref{gfcongdist}` (quotient form without topology)**. -/
theorem sCongruentTDistinctSeries_eq_ringInverse (R : Type*) [CommRing R] {s t : ℕ}
    (hs : Even s) (hs0 : 0 < s) (ht : 1 ≤ t) :
    sCongruentTDistinctSeries R s t =
      expand t (by omega) (rescale (-1) (Nat.Partition.oddDistinctsSeries R)) *
        expand (t * s) (Nat.mul_ne_zero (by omega) hs0.ne') (pentagonalSeries R) *
        Ring.inverse (rescale (-1) (Nat.Partition.oddDistinctsSeries R) *
          expand s hs0.ne' (pentagonalSeries R)) := by
  rw [← sCongruentTDistinctSeries_mul_oddDistincts_mul_expand R hs hs0 ht, mul_assoc,
    Ring.mul_inverse_cancel _ (isUnit_oddDistincts_mul_expand hs0.ne'), mul_one]

/-- **Equation `\eqref{gfcongdist}` (algebraic inverse form without topology)**. -/
theorem sCongruentTDistinctSeries_eq_mul_odds_partition (R : Type*) [CommRing R] {s t : ℕ}
    (hs : Even s) (hs0 : 0 < s) (ht : 1 ≤ t) :
    sCongruentTDistinctSeries R s t =
      expand t (by omega) (rescale (-1) (Nat.Partition.oddDistinctsSeries R)) *
        expand (t * s) (Nat.mul_ne_zero (by omega) hs0.ne') (pentagonalSeries R) *
        Nat.Partition.oddsSeries R * expand s hs0.ne' (Nat.Partition.partitionSeries R) := by
  have hinv : Ring.inverse (rescale (-1) (Nat.Partition.oddDistinctsSeries R) *
      expand s hs0.ne' (pentagonalSeries R)) =
      Nat.Partition.oddsSeries R * expand s hs0.ne' (Nat.Partition.partitionSeries R) :=
    eq_ringInverse_of_mul_eq_one (by
      rw [mul_mul_mul_comm, oddsSeries_mul_rescale_neg_one_oddDistincts, one_mul, ← map_mul,
        Nat.Partition.partitionSeries_mul_pentagonalSeries, map_one])
  rw [sCongruentTDistinctSeries_eq_ringInverse R hs hs0 ht, hinv]; ring

/-- **Equation `\eqref{gfcongdist}` (`HasProd` form)**. -/
theorem hasProd_sCongruentTDistinctSeries (R : Type*) [CommRing R] [TopologicalSpace R] {s t : ℕ}
    (hs : Even s) (hs0 : 0 < s) (ht : 1 ≤ t) :
    HasProd (fun n : ℕ ↦
        (1 - (X : R⟦X⟧) ^ (t * (2 * n + 1))) * (1 - (X : R⟦X⟧) ^ (t * s * (n + 1))) *
          Ring.inverse ((1 - (X : R⟦X⟧) ^ (2 * n + 1)) * (1 - (X : R⟦X⟧) ^ (s * (n + 1)))))
      (sCongruentTDistinctSeries R s t) := by
  refine hasProd_of_eventually_coeff_eq fun d ↦ ?_
  let _ : TopologicalSpace R := ⊥; have _ : DiscreteTopology R := ⟨rfl⟩
  have hmul := (((hasProd_one_sub_X_pow_odd_mul_expand (R := R) (by omega : t ≠ 0)).mul
    (hasProd_one_sub_X_pow_mul_succ (R := R) (Nat.mul_ne_zero (by omega : t ≠ 0) hs0.ne'))).mul
    (Nat.Partition.hasProd_oddsSeries R)).mul (hasProd_inv_expand_pentagonal (R := R) hs0.ne')
  rw [← sCongruentTDistinctSeries_eq_mul_odds_partition R hs hs0 ht] at hmul
  refine eventually_coeff_of_hasProd_discrete (hmul.congr_fun fun n ↦ ?_) d
  rw [mul_assoc _ (Ring.inverse (1 - (X : R⟦X⟧) ^ (2 * n + 1))),
    ← ringInverse_mul_eq_mul_ringInverse (isUnit_one_sub_X_pow (by omega : 2 * n + 1 ≠ 0))
      (isUnit_one_sub_X_pow (Nat.mul_ne_zero hs0.ne' (Nat.succ_ne_zero n)))]

/-- **Equation `\eqref{gfcongdist}` (`tprod` unit-clearing form)**. -/
theorem sCongruentTDistinctSeries_mul_tprod (R : Type*) [CommRing R] [TopologicalSpace R]
    [T2Space R] {s t : ℕ} (hs : Even s) (hs0 : 0 < s) (ht : 1 ≤ t) :
    sCongruentTDistinctSeries R s t *
        ((∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (2 * n + 1))) *
          expand s hs0.ne' (pentagonalSeries R)) =
      (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (t * (2 * n + 1)))) *
        expand (t * s) (Nat.mul_ne_zero (by omega) hs0.ne') (pentagonalSeries R) := by
  rw [(Nat.Partition.hasProd_one_sub_X_pow_odd R).tprod_eq,
    (hasProd_one_sub_X_pow_odd_mul_expand (R := R) (by omega)).tprod_eq]
  exact sCongruentTDistinctSeries_mul_oddDistincts_mul_expand R hs hs0 ht

/-- **Equation `\eqref{gfcongdist}` (`tprod` quotient form)**. -/
theorem sCongruentTDistinctSeries_eq_tprod (R : Type*) [CommRing R] [TopologicalSpace R]
    [T2Space R] {s t : ℕ} (hs : Even s) (hs0 : 0 < s) (ht : 1 ≤ t) :
    sCongruentTDistinctSeries R s t =
      ((∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (t * (2 * n + 1)))) *
          (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (t * s * (n + 1))))) *
        Ring.inverse ((∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (2 * n + 1))) *
          (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (s * (n + 1))))) := by
  rw [(hasProd_one_sub_X_pow_odd_mul_expand (R := R) (by omega)).tprod_eq,
    (hasProd_one_sub_X_pow_mul_succ (R := R) (Nat.mul_ne_zero (by omega) hs0.ne')).tprod_eq,
    (Nat.Partition.hasProd_one_sub_X_pow_odd R).tprod_eq,
    (hasProd_one_sub_X_pow_mul_succ (R := R) hs0.ne').tprod_eq]
  exact sCongruentTDistinctSeries_eq_ringInverse R hs hs0 ht

/-- **Section 3 Example**: `C_4^4(9) = 9`, enumerated by `(9), (8, 1), (7, 1^2), (5, 4),`
`(5, 3, 1), (4^2, 1), (4, 3, 1^2), (3^3), (3^2, 1^3)`. -/
theorem example_sCongruentTDistinctCount_4_4_9 : sCongruentTDistinctCount 4 4 9 = 9 := by
  let parts : List ℕ := [9, 8, 7, 5, 4, 3, 1]
  have hmem9 : ∀ x, 0 < x → x ≤ 9 → x % 4 ≠ 2 → x ∈ parts := by
    intro x h1 h2 hx; interval_cases x <;> simp_all [parts]
  rw [sCongruentTDistinctCount_def, sCongruentTDistinctPartitions_def,
    card_eq_genLists_of_parts (c := 3) (IsSCongruentTDistinct 4 4) parts (by decide) (by decide)
      (fun p hp ↦ by
        rw [isSCongruentTDistinct_iff, isSCongruent_iff] at hp
        refine ⟨fun x hx ↦ hmem9 x (p.parts_pos ((Multiset.mem_sort _).mp hx))
          (by rw [← Nat.Partition.sum_sort_parts p]; exact List.le_sum_of_mem hx)
          (hp.1 x ((Multiset.mem_sort _).mp hx) 1 le_rfl (by decide)), fun x hx ↦ ?_⟩
        have hlt := hp.2 x ((Multiset.mem_sort (· ≥ ·)).mp hx)
        rw [← Multiset.coe_count, Multiset.sort_eq]; omega)
      (fun l hl ↦ by
        have hok : l.Pairwise (· ≥ ·) ∧ l.sum = 9 ∧ (∀ x ∈ l, 0 < x) ∧
            (∀ x ∈ l, x % 4 ≠ 2) ∧ (∀ x ∈ l, l.count x < 4) := by revert l hl; decide
        exact ⟨hok.1, hok.2.1, hok.2.2.1, fun _ _ ↦ by
          rw [isSCongruentTDistinct_iff, isSCongruent_iff]
          exact ⟨fun a ha k _ _ ↦ by rcases (by omega : k = 1) with rfl; exact hok.2.2.2.1 a ha,
            fun a ha ↦ by simpa using hok.2.2.2.2 a ha⟩⟩)]
  decide

/-! ### Part 2: Theorem 12 — Göllnitz–Gordon Identities -/

/-- Congruence condition from Theorem 12: every part of `p` is congruent to `4` or `±a`
mod `8`. -/
@[expose] def IsGGModEight (a : ℕ) {n : ℕ} (p : Nat.Partition n) : Prop :=
  ∀ x ∈ p.parts, x % 8 = 4 ∨ x % 8 = a % 8 ∨ (x + a) % 8 = 0

theorem isGGModEight_def (a : ℕ) {n : ℕ} (p : Nat.Partition n) :
    IsGGModEight a p ↔ ∀ x ∈ p.parts, x % 8 = 4 ∨ x % 8 = a % 8 ∨ (x + a) % 8 = 0 := Iff.rfl

@[simp] theorem isGGModEight_iff (a : ℕ) {n : ℕ} {p : Nat.Partition n} :
    IsGGModEight a p ↔ ∀ x ∈ p.parts, x % 8 = 4 ∨ x % 8 = a % 8 ∨ (x + a) % 8 = 0 := Iff.rfl

/-- Decidability of `IsGGModEight`. -/
instance instDecidableIsGGModEight (a : ℕ) {n : ℕ} (p : Nat.Partition n) :
    Decidable (IsGGModEight a p) := decidable_of_iff _ (isGGModEight_iff a).symm

/-- Finset of partitions of `n` whose parts are congruent to `4` or `±a` modulo `8`. -/
@[expose] def ggModEightPartitions (a n : ℕ) : Finset (Nat.Partition n) :=
  Finset.univ.filter (IsGGModEight a)

theorem ggModEightPartitions_def (a n : ℕ) :
    ggModEightPartitions a n = Finset.univ.filter (IsGGModEight a) := rfl

@[simp] theorem mem_ggModEightPartitions {a n : ℕ} {p : Nat.Partition n} :
    p ∈ ggModEightPartitions a n ↔ IsGGModEight a p := by simp [ggModEightPartitions_def]

/-- Count of partitions of `n` whose parts are congruent to `4` or `±a` modulo `8`. -/
@[expose] def ggModEightCount (a n : ℕ) : ℕ := (ggModEightPartitions a n).card

theorem ggModEightCount_def (a n : ℕ) :
    ggModEightCount a n = (ggModEightPartitions a n).card := rfl

@[simp] theorem ggModEightCount_zero (a : ℕ) : ggModEightCount a 0 = 1 := by
  rw [ggModEightCount_def, show ggModEightPartitions a 0 = {default} by
    ext p; simp [Subsingleton.elim p default], Finset.card_singleton]

/-- Difference-condition predicate from Theorem 12: all parts `≥ a`, parts non-repeating and
non-consecutive (`l[j] - l[j+1] ≥ 2`), and any two distinct even parts differ by at least `4`. -/
@[expose] def IsGGDiffCond (a : ℕ) {n : ℕ} (p : Nat.Partition n) : Prop :=
  (∀ x ∈ p.parts, a ≤ x ∧ p.parts.count x ≤ 1) ∧
    (∀ j : ℕ, (hj : j + 1 < (p.parts.sort (· ≥ ·)).length) →
      2 ≤ (p.parts.sort (· ≥ ·))[j] - (p.parts.sort (· ≥ ·))[j + 1]) ∧
    (∀ x ∈ p.parts, ∀ y ∈ p.parts, Even x → Even y → y < x → 4 ≤ x - y)

theorem isGGDiffCond_def (a : ℕ) {n : ℕ} (p : Nat.Partition n) :
    IsGGDiffCond a p ↔
      (∀ x ∈ p.parts, a ≤ x ∧ p.parts.count x ≤ 1) ∧
        (∀ j : ℕ, (hj : j + 1 < (p.parts.sort (· ≥ ·)).length) →
          2 ≤ (p.parts.sort (· ≥ ·))[j] - (p.parts.sort (· ≥ ·))[j + 1]) ∧
        (∀ x ∈ p.parts, ∀ y ∈ p.parts, Even x → Even y → y < x → 4 ≤ x - y) := Iff.rfl

@[simp] theorem isGGDiffCond_iff (a : ℕ) {n : ℕ} {p : Nat.Partition n} :
    IsGGDiffCond a p ↔
      (∀ x ∈ p.parts, a ≤ x ∧ p.parts.count x ≤ 1) ∧
        (∀ j : ℕ, (hj : j + 1 < (p.parts.sort (· ≥ ·)).length) →
          2 ≤ (p.parts.sort (· ≥ ·))[j] - (p.parts.sort (· ≥ ·))[j + 1]) ∧
        (∀ x ∈ p.parts, ∀ y ∈ p.parts, Even x → Even y → y < x → 4 ≤ x - y) := Iff.rfl

/-- Decidability of `IsGGDiffCond`. -/
instance instDecidableIsGGDiffCond (a : ℕ) {n : ℕ} (p : Nat.Partition n) :
    Decidable (IsGGDiffCond a p) :=
  decidable_of_iff ((∀ x ∈ p.parts, a ≤ x ∧ p.parts.count x ≤ 1) ∧
    (∀ j : Fin ((p.parts.sort (· ≥ ·)).length - 1),
      2 ≤ (p.parts.sort (· ≥ ·))[j.1] - (p.parts.sort (· ≥ ·))[j.1 + 1]) ∧
    (∀ x ∈ p.parts, ∀ y ∈ p.parts, Even x → Even y → y < x → 4 ≤ x - y))
    (by rw [isGGDiffCond_iff]; refine and_congr_right fun _ ↦ and_congr_left fun _ ↦
      ⟨fun h j hj ↦ h ⟨j, by omega⟩, fun h j ↦ h j.1 (by have := j.isLt; omega)⟩)

/-- Finset of Göllnitz–Gordon difference-condition partitions of `n` with minimum part `≥ a`. -/
@[expose] def ggDiffCondPartitions (a n : ℕ) : Finset (Nat.Partition n) :=
  Finset.univ.filter (IsGGDiffCond a)

theorem ggDiffCondPartitions_def (a n : ℕ) :
    ggDiffCondPartitions a n = Finset.univ.filter (IsGGDiffCond a) := rfl

@[simp] theorem mem_ggDiffCondPartitions {a n : ℕ} {p : Nat.Partition n} :
    p ∈ ggDiffCondPartitions a n ↔ IsGGDiffCond a p := by simp [ggDiffCondPartitions_def]

/-- Count of Göllnitz–Gordon difference-condition partitions of `n` with minimum part `≥ a`. -/
@[expose] def ggDiffCondCount (a n : ℕ) : ℕ := (ggDiffCondPartitions a n).card

theorem ggDiffCondCount_def (a n : ℕ) :
    ggDiffCondCount a n = (ggDiffCondPartitions a n).card := rfl

@[simp] theorem ggDiffCondCount_zero (a : ℕ) : ggDiffCondCount a 0 = 1 := by
  rw [ggDiffCondCount_def, show ggDiffCondPartitions a 0 = {default} by
    ext p; simp [Subsingleton.elim p default], Finset.card_singleton]

private theorem ggModCond_two_two_iff (m : ℕ) :
    Nat.Partition.ggModCond 2 2 m ↔ m % 8 = 1 ∨ m % 8 = 4 ∨ m % 8 = 7 := by
  simp only [Nat.Partition.ggModCond_iff, Nat.ModEq, Nat.dvd_iff_mod_eq_zero,
    Nat.reduceMul, Nat.reduceSub, Nat.reduceMod]
  rcases Nat.eq_zero_or_pos m with rfl | hm0; · decide
  rw [Nat.add_mod m 3 8, show m % 4 = (m % 8) % 4 by omega]
  have hr := Nat.mod_lt m (by decide : 0 < 8); generalize m % 8 = r at hr ⊢
  interval_cases r <;> simp [hm0]

private theorem ggModCond_two_one_iff (m : ℕ) :
    Nat.Partition.ggModCond 2 1 m ↔ m % 8 = 3 ∨ m % 8 = 4 ∨ m % 8 = 5 := by
  simp only [Nat.Partition.ggModCond_iff, Nat.ModEq, Nat.dvd_iff_mod_eq_zero,
    Nat.reduceMul, Nat.reduceSub, Nat.reduceMod]
  rcases Nat.eq_zero_or_pos m with rfl | hm0; · decide
  rw [Nat.add_mod m 1 8, show m % 4 = (m % 8) % 4 by omega]
  have hr := Nat.mod_lt m (by decide : 0 < 8); generalize m % 8 = r at hr ⊢
  interval_cases r <;> simp [hm0]

/-- Equivalence between `IsGGModEight 1` and `Nat.Partition.ggModCond 2 2`. -/
theorem isGGModEight_one_iff_ggModCond {n : ℕ} (p : Nat.Partition n) :
    IsGGModEight 1 p ↔ ∀ j ∈ p.parts, Nat.Partition.ggModCond 2 2 j := by
  rw [isGGModEight_iff]; exact forall₂_congr fun x _ ↦ by rw [ggModCond_two_two_iff]; omega

/-- Equivalence between `IsGGModEight 3` and `Nat.Partition.ggModCond 2 1`. -/
theorem isGGModEight_three_iff_ggModCond {n : ℕ} (p : Nat.Partition n) :
    IsGGModEight 3 p ↔ ∀ j ∈ p.parts, Nat.Partition.ggModCond 2 1 j := by
  rw [isGGModEight_iff]; exact forall₂_congr fun x _ ↦ by rw [ggModCond_two_one_iff]; omega

private theorem getElem_lt_of_step_two {l : List ℕ} (hpw : l.Pairwise (· ≥ ·))
    (hstep : ∀ j : ℕ, (hj : j + 1 < l.length) → 2 ≤ l[j] - l[j + 1])
    {j₁ j₂ : ℕ} (h12 : j₁ < j₂) (hj₂ : j₂ < l.length) : l[j₂] + 2 ≤ l[j₁] := by
  have hj1s : j₁ + 1 < l.length := by omega
  have h1 := hstep j₁ hj1s
  have h2 : l[j₂] ≤ l[j₁ + 1] := (eq_or_lt_of_le (by omega : j₁ + 1 ≤ j₂)).elim
    (fun h ↦ by simp [← h]) (List.pairwise_iff_getElem.mp hpw (j₁ + 1) j₂ hj1s hj₂)
  omega

private theorem ggGap_iff_step_and_even_diff {n : ℕ} (p : Nat.Partition n) :
    ((∀ j : ℕ, (hj : j + 1 < (p.parts.sort (· ≥ ·)).length) →
        2 ≤ (p.parts.sort (· ≥ ·))[j] - (p.parts.sort (· ≥ ·))[j + 1]) ∧
      ∀ x ∈ p.parts, ∀ y ∈ p.parts, Even x → Even y → y < x → 4 ≤ x - y) ↔
      ∀ j : ℕ, (hj : j + 1 < (p.parts.sort (· ≥ ·)).length) →
        let l := p.parts.sort (· ≥ ·)
        if Even l[j] then 2 < l[j] - l[j + 1] else 2 ≤ l[j] - l[j + 1] := by
  have hpw := Multiset.pairwise_sort p.parts (· ≥ ·)
  refine ⟨fun ⟨h2, h4⟩ j hj ↦ ?_, fun hgap ↦
      ⟨fun j hj ↦ by have hg := hgap j hj; dsimp only at hg; split_ifs at hg <;> omega,
       fun x hx y hy hex hey hyx ↦ ?_⟩⟩
  · dsimp only; have hgap := h2 j hj; split_ifs with hev
    · by_contra! hle
      have := List.pairwise_iff_getElem.mp hpw j (j + 1) (by omega) hj (by omega)
      obtain ⟨u, hu⟩ := hev
      have := h4 _ ((Multiset.mem_sort (· ≥ ·)).mp (List.getElem_mem (by omega)))
        _ ((Multiset.mem_sort (· ≥ ·)).mp (List.getElem_mem hj)) ⟨u, hu⟩ ⟨u - 1, by omega⟩
        (by omega)
      omega
    · exact hgap
  · obtain ⟨ix, hix, hxe⟩ := List.mem_iff_getElem.mp ((Multiset.mem_sort (· ≥ ·)).mpr hx)
    obtain ⟨iy, hiy, hye⟩ := List.mem_iff_getElem.mp ((Multiset.mem_sort (· ≥ ·)).mpr hy)
    have hixy : ix < iy := by
      by_contra! hle; rcases eq_or_lt_of_le hle with rfl | hlt; · omega
      have := List.pairwise_iff_getElem.mp hpw iy ix hiy hix hlt; omega
    have h1 := hgap ix (by omega); dsimp only at h1
    rw [ite_eq_left_iff.mpr fun h ↦ absurd (hxe ▸ hex) h] at h1
    have hle : (p.parts.sort (· ≥ ·))[iy] ≤ (p.parts.sort (· ≥ ·))[ix + 1] :=
      (eq_or_lt_of_le (by omega : ix + 1 ≤ iy)).elim (fun h ↦ by simp [← h])
        (List.pairwise_iff_getElem.mp hpw (ix + 1) iy (by omega) hiy)
    rcases hex with ⟨u, _⟩; rcases hey with ⟨v, _⟩; omega

private theorem count_le_one_of_ggGap {n : ℕ} (p : Nat.Partition n)
    (hgap : ∀ j : ℕ, (hj : j + 1 < (p.parts.sort (· ≥ ·)).length) →
      let l := p.parts.sort (· ≥ ·)
      if Even l[j] then 2 < l[j] - l[j + 1] else 2 ≤ l[j] - l[j + 1]) :
    ∀ x ∈ p.parts, p.parts.count x ≤ 1 := fun x _ ↦ by
  have hnodup := List.nodup_iff_count_le_one.mp (List.pairwise_iff_getElem.mpr
    fun i j _ hj hij _ ↦ by
      have := getElem_lt_of_step_two (Multiset.pairwise_sort p.parts (· ≥ ·))
        (fun k hk ↦ by have hg := hgap k hk; dsimp only at hg; split_ifs at hg <;> omega) hij hj
      omega)
  have hcx := hnodup x; rwa [← Multiset.coe_count, Multiset.sort_eq] at hcx

/-- Equivalence between `IsGGDiffCond 1` and `Nat.Partition.IsGGPartition 2 2`. -/
theorem isGGDiffCond_one_iff_isGGPartition {n : ℕ} (p : Nat.Partition n) :
    IsGGDiffCond 1 p ↔ Nat.Partition.IsGGPartition 2 2 p := by
  rw [isGGDiffCond_iff, Nat.Partition.isGGPartition_iff, Nat.Partition.isOddDistinctPart_iff]
  simp only [Nat.reduceSub]; refine ⟨fun ⟨h1, h2, h4⟩ ↦ ?_, fun ⟨_, hgap, _⟩ ↦
    ⟨fun x hx ↦ ⟨p.parts_pos hx, count_le_one_of_ggGap p hgap x hx⟩,
      (ggGap_iff_step_and_even_diff p).mpr hgap⟩⟩
  refine ⟨fun x hx _ ↦ (h1 x hx).2, (ggGap_iff_step_and_even_diff p).mp ⟨h2, h4⟩, ?_⟩
  have hpw := Multiset.pairwise_sort p.parts (· ≥ ·)
  have hnot_both : ¬ (1 ∈ p.parts ∧ 2 ∈ p.parts) := fun ⟨hm1, hm2⟩ ↦ by
    obtain ⟨i1, hi1, _⟩ := List.mem_iff_getElem.mp ((Multiset.mem_sort (· ≥ ·)).mpr hm1)
    obtain ⟨i2, hi2, _⟩ := List.mem_iff_getElem.mp ((Multiset.mem_sort (· ≥ ·)).mpr hm2)
    have hi21 : i2 < i1 := by
      by_contra! hle; rcases eq_or_lt_of_le hle with rfl | hlt; · omega
      have := List.pairwise_iff_getElem.mp hpw i1 i2 hi1 hi2 hlt; omega
    have := getElem_lt_of_step_two hpw h2 hi21 hi1; omega
  have hsub : ∀ k : ℕ, (k = 1 ∨ k = 2) → k ∉ p.parts → p.parts.filter (· ≤ 2) ≤ {3 - k} := by
    intro k hk hno; rw [Multiset.le_iff_count]; intro a; rw [Multiset.count_filter]; split_ifs
    · by_cases hm : a ∈ p.parts
      · have := p.parts_pos hm; rcases (by omega : a = 3 - k ∨ a = k) with rfl | rfl
        · rw [Multiset.count_singleton_self]; exact (h1 _ hm).2
        · exact absurd hm hno
      · simp [Multiset.count_eq_zero.mpr hm]
    · exact Nat.zero_le _
  by_cases hm2 : 2 ∈ p.parts
  · simpa using Multiset.card_le_card (hsub 1 (Or.inl rfl) fun h ↦ hnot_both ⟨h, hm2⟩)
  · simpa using Multiset.card_le_card (hsub 2 (Or.inr rfl) hm2)

/-- Equivalence between `IsGGDiffCond 3` and `Nat.Partition.IsGGPartition 2 1`. -/
theorem isGGDiffCond_three_iff_isGGPartition {n : ℕ} (p : Nat.Partition n) :
    IsGGDiffCond 3 p ↔ Nat.Partition.IsGGPartition 2 1 p := by
  rw [isGGDiffCond_iff, Nat.Partition.isGGPartition_iff, Nat.Partition.isOddDistinctPart_iff]
  simp only [Nat.reduceSub]; constructor
  · rintro ⟨h3, h2, h4⟩
    have hfz : p.parts.filter (· ≤ 2) = 0 := Multiset.eq_zero_iff_forall_notMem.mpr fun x hx ↦ by
      have := (h3 x (Multiset.mem_filter.mp hx).1).1; have := (Multiset.mem_filter.mp hx).2; omega
    exact ⟨fun x hx _ ↦ (h3 x hx).2, (ggGap_iff_step_and_even_diff p).mp ⟨h2, h4⟩, by simp [hfz]⟩
  · rintro ⟨_, hgap, hfilt⟩
    have hfz : p.parts.filter (· ≤ 2) = 0 := by rwa [Nat.le_zero, Multiset.card_eq_zero] at hfilt
    refine ⟨fun x hx ↦ ⟨by_contra fun hlt ↦ Multiset.notMem_zero x
      (hfz ▸ Multiset.mem_filter.mpr ⟨hx, by omega⟩), count_le_one_of_ggGap p hgap x hx⟩,
      (ggGap_iff_step_and_even_diff p).mpr hgap⟩

/-- **Theorem 12 (combinatorial Göllnitz–Gordon identities)**: for `a = 1` or `a = 3`,
`ggModEightCount a n = ggDiffCondCount a n`. -/
theorem thm_12_gollnitzGordon_combinatorial {a : ℕ} (ha : a = 1 ∨ a = 3) (n : ℕ) :
    ggModEightCount a n = ggDiffCondCount a n := by
  have go : ∀ i a, (∀ p : Nat.Partition n, IsGGModEight a p ↔
        ∀ j ∈ p.parts, Nat.Partition.ggModCond 2 i j) →
      (∀ p : Nat.Partition n, IsGGDiffCond a p ↔ Nat.Partition.IsGGPartition 2 i p) →
      1 ≤ i ∧ i ≤ 2 → ggModEightCount a n = ggDiffCondCount a n := fun i a hV hW hi ↦ by
    rw [ggModEightCount_def, ggDiffCondCount_def,
      show ggModEightPartitions a n = Nat.Partition.ggVPartitions 2 i n from Finset.ext fun p ↦ by
        rw [mem_ggModEightPartitions, Nat.Partition.mem_ggVPartitions, hV p],
      show ggDiffCondPartitions a n = Nat.Partition.ggWPartitions 2 i n from Finset.ext fun p ↦ by
        rw [mem_ggDiffCondPartitions, Nat.Partition.mem_ggWPartitions, hW p],
      ← Nat.Partition.ggVCount_def, ← Nat.Partition.ggWCount_def]
    exact Nat.Partition.ggVCount_eq_ggWCount hi.1 hi.2 n
  rcases ha with rfl | rfl
  · exact go 2 1 isGGModEight_one_iff_ggModCond isGGDiffCond_one_iff_isGGPartition (by decide)
  · exact go 1 3 isGGModEight_three_iff_ggModCond isGGDiffCond_three_iff_isGGPartition (by decide)

/-- The `m`-th summand `q^{m^2} (-q; q^2)_m / (q^2; q^2)_m` in the first Göllnitz–Gordon sum. -/
@[expose] noncomputable def ggSumTermOne (R : Type*) [CommRing R] (m : ℕ) : R⟦X⟧ :=
  (X : R⟦X⟧) ^ (m ^ 2) * QAnalogue.qPochhammer (-X) (X ^ 2) m *
    invOfUnit (QAnalogue.qPochhammer (X ^ 2 : R⟦X⟧) (X ^ 2) m) 1

theorem ggSumTermOne_def (R : Type*) [CommRing R] (m : ℕ) :
    ggSumTermOne R m = (X : R⟦X⟧) ^ (m ^ 2) * QAnalogue.qPochhammer (-X) (X ^ 2) m *
      invOfUnit (QAnalogue.qPochhammer (X ^ 2 : R⟦X⟧) (X ^ 2) m) 1 := rfl

/-- First Göllnitz–Gordon `q`-series sum `\sum_{m \ge 0} q^{m^2} (-q; q^2)_m / (q^2; q^2)_m`. -/
@[expose] noncomputable def ggSumSeriesOne (R : Type*) [CommRing R] : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ PowerSeries.coeff n (∑ m ∈ Finset.range (n + 1), ggSumTermOne R m)

theorem ggSumSeriesOne_def (R : Type*) [CommRing R] :
    ggSumSeriesOne R = PowerSeries.mk fun n ↦
      PowerSeries.coeff n (∑ m ∈ Finset.range (n + 1), ggSumTermOne R m) := rfl

@[simp, grind =] theorem coeff_ggSumSeriesOne (R : Type*) [CommRing R] (n : ℕ) :
    (ggSumSeriesOne R).coeff n = PowerSeries.coeff n
      (∑ m ∈ Finset.range (n + 1), ggSumTermOne R m) := PowerSeries.coeff_mk n _

/-- The `m`-th summand `q^{m(m+2)} (-q; q^2)_m / (q^2; q^2)_m` in the 2nd Göllnitz–Gordon sum. -/
@[expose] noncomputable def ggSumTermThree (R : Type*) [CommRing R] (m : ℕ) : R⟦X⟧ :=
  (X : R⟦X⟧) ^ (m * (m + 2)) * QAnalogue.qPochhammer (-X) (X ^ 2) m *
    invOfUnit (QAnalogue.qPochhammer (X ^ 2 : R⟦X⟧) (X ^ 2) m) 1

theorem ggSumTermThree_def (R : Type*) [CommRing R] (m : ℕ) :
    ggSumTermThree R m = (X : R⟦X⟧) ^ (m * (m + 2)) * QAnalogue.qPochhammer (-X) (X ^ 2) m *
      invOfUnit (QAnalogue.qPochhammer (X ^ 2 : R⟦X⟧) (X ^ 2) m) 1 := rfl

/-- Second Göllnitz–Gordon `q`-series sum
`\sum_{m \ge 0} q^{m(m+2)} (-q; q^2)_m / (q^2; q^2)_m`. -/
@[expose] noncomputable def ggSumSeriesThree (R : Type*) [CommRing R] : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ PowerSeries.coeff n (∑ m ∈ Finset.range (n + 1), ggSumTermThree R m)

theorem ggSumSeriesThree_def (R : Type*) [CommRing R] :
    ggSumSeriesThree R = PowerSeries.mk fun n ↦
      PowerSeries.coeff n (∑ m ∈ Finset.range (n + 1), ggSumTermThree R m) := rfl

@[simp, grind =] theorem coeff_ggSumSeriesThree (R : Type*) [CommRing R] (n : ℕ) :
    (ggSumSeriesThree R).coeff n = PowerSeries.coeff n
      (∑ m ∈ Finset.range (n + 1), ggSumTermThree R m) := PowerSeries.coeff_mk n _

private theorem coeff_ggSumTermOne_eq_zero {R : Type*} [CommRing R] {m n : ℕ} (h : n < m) :
    (ggSumTermOne R m).coeff n = 0 := by
  have : m ≤ m ^ 2 := Nat.le_self_pow (by decide) m
  rw [ggSumTermOne_def, mul_assoc, PowerSeries.coeff_X_pow_mul']
  exact ite_eq_right_iff.mpr fun _ ↦ by omega

private theorem coeff_ggSumTermThree_eq_zero {R : Type*} [CommRing R] {m n : ℕ} (h : n < m) :
    (ggSumTermThree R m).coeff n = 0 := by
  have : m ≤ m * (m + 2) := Nat.le_mul_of_pos_right m (by omega)
  rw [ggSumTermThree_def, mul_assoc, PowerSeries.coeff_X_pow_mul']
  exact ite_eq_right_iff.mpr fun _ ↦ by omega

theorem hasSum_ggSumTermOne (R : Type*) [CommRing R] [TopologicalSpace R] :
    HasSum (ggSumTermOne R) (ggSumSeriesOne R) := by
  rw [PowerSeries.WithPiTopology.hasSum_iff_hasSum_coeff]; intro n
  simpa [coeff_ggSumSeriesOne, map_sum] using hasSum_sum_of_ne_finset_zero fun m hm ↦
    coeff_ggSumTermOne_eq_zero (by rw [Finset.mem_range] at hm; omega)

theorem hasSum_ggSumTermThree (R : Type*) [CommRing R] [TopologicalSpace R] :
    HasSum (ggSumTermThree R) (ggSumSeriesThree R) := by
  rw [PowerSeries.WithPiTopology.hasSum_iff_hasSum_coeff]; intro n
  simpa [coeff_ggSumSeriesThree, map_sum] using hasSum_sum_of_ne_finset_zero fun m hm ↦
    coeff_ggSumTermThree_eq_zero (by rw [Finset.mem_range] at hm; omega)

/-- Extracting the `[x^m]` power series in `q` from a bivariate series in `(Polynomial R)⟦X⟧`. -/
@[expose] noncomputable def coeffX (R : Type*) [Semiring R] (f : (Polynomial R)⟦X⟧) (m : ℕ) :
    R⟦X⟧ := PowerSeries.mk fun n ↦ (PowerSeries.coeff n f).coeff m

theorem coeffX_def (R : Type*) [Semiring R] (f : (Polynomial R)⟦X⟧) (m : ℕ) :
    coeffX R f m = PowerSeries.mk fun n ↦ (PowerSeries.coeff n f).coeff m := rfl

@[simp, grind =] theorem coeff_coeffX (R : Type*) [Semiring R] (f : (Polynomial R)⟦X⟧)
    (m n : ℕ) : (coeffX R f m).coeff n = (PowerSeries.coeff n f).coeff m :=
  PowerSeries.coeff_mk n _

theorem coeffX_add (R : Type*) [Semiring R] (f g : (Polynomial R)⟦X⟧) (m : ℕ) :
    coeffX R (f + g) m = coeffX R f m + coeffX R g m := by ext n; simp

theorem coeffX_sub (R : Type*) [Ring R] (f g : (Polynomial R)⟦X⟧) (m : ℕ) :
    coeffX R (f - g) m = coeffX R f m - coeffX R g m := by ext n; simp

theorem coeffX_X_pow_mul (R : Type*) [Semiring R] (d m : ℕ) (f : (Polynomial R)⟦X⟧) :
    coeffX R ((X : (Polynomial R)⟦X⟧) ^ d * f) m = (X : R⟦X⟧) ^ d * coeffX R f m := by
  ext n; rw [coeff_coeffX, PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_X_pow_mul']
  split_ifs <;> simp

theorem coeffX_C_X_mul_succ (R : Type*) [Semiring R] (m : ℕ) (f : (Polynomial R)⟦X⟧) :
    coeffX R (PowerSeries.C (Polynomial.X : Polynomial R) * f) (m + 1) = coeffX R f m := by
  ext n; simp [coeffX_def, Polynomial.coeff_X_mul]

theorem coeffX_shiftXQ2 (R : Type*) [CommRing R] (f : (Polynomial R)⟦X⟧) (m : ℕ) :
    coeffX R (PowerSeries.shiftXQ2 R f) m = (X : R⟦X⟧) ^ (2 * m) * coeffX R f m := by
  ext n; rw [coeff_coeffX, PowerSeries.coeff_coeff_shiftXQ2, PowerSeries.coeff_X_pow_mul']
  split_ifs <;> simp

private theorem constantCoeff_qPochhammer_sq {R : Type*} [CommRing R] (m : ℕ) :
    PowerSeries.constantCoeff (QAnalogue.qPochhammer (X ^ 2 : R⟦X⟧) (X ^ 2) m) = 1 := by
  induction m with
  | zero => simp [QAnalogue.qPochhammer_zero]
  | succ m ih => simp [QAnalogue.qPochhammer_succ_right, ih, PowerSeries.constantCoeff_X]

private theorem coeffX_andrewsGGJ_two_two_recurrence (R : Type*) [CommRing R] (m : ℕ) :
    (1 - (X : R⟦X⟧) ^ (2 * m + 2)) * coeffX R (PowerSeries.andrewsGGJ R 2 2) (m + 1) =
      (X : R⟦X⟧) ^ (2 * m + 1) * (1 + (X : R⟦X⟧) ^ (2 * m + 1)) *
        coeffX R (PowerSeries.andrewsGGJ R 2 2) m := by
  have h1 : ∀ k : ℕ, coeffX R (PowerSeries.andrewsGGJ R 2 1) k =
      (X : R⟦X⟧) ^ (2 * k) * coeffX R (PowerSeries.andrewsGGJ R 2 2) k := fun k ↦ by
    rw [PowerSeries.andrewsGGJ_one_eq R (k := 2) (by decide), coeffX_shiftXQ2]
  have hsub := PowerSeries.andrewsGGJ_sub_pred R (k := 2) (i := 2) (by decide) (by decide)
  simp only [Nat.reduceSub, Nat.reduceMul, Nat.reduceAdd, pow_one] at hsub
  have hcx := congrArg (fun g ↦ coeffX R g (m + 1)) hsub
  rw [coeffX_sub, h1 (m + 1), coeffX_add, mul_assoc (PowerSeries.C (Polynomial.X : Polynomial R)),
    mul_assoc (PowerSeries.C (Polynomial.X : Polynomial R)), coeffX_C_X_mul_succ,
    coeffX_C_X_mul_succ, coeffX_X_pow_mul, ← pow_one (X : (Polynomial R)⟦X⟧), coeffX_X_pow_mul,
    pow_one, coeffX_shiftXQ2, coeffX_shiftXQ2, h1 m] at hcx
  have hp1 : (X : R⟦X⟧) ^ 2 * ((X : R⟦X⟧) ^ (2 * m) * (X : R⟦X⟧) ^ (2 * m)) =
      (X : R⟦X⟧) ^ (2 * m + 1) * (X : R⟦X⟧) ^ (2 * m + 1) := by
    rw [← pow_add, ← pow_add, ← pow_add]; congr 1; ring
  have hp2 : (X : R⟦X⟧) * (X : R⟦X⟧) ^ (2 * m) = (X : R⟦X⟧) ^ (2 * m + 1) := (pow_succ' _ _).symm
  have h2 : (X : R⟦X⟧) ^ (2 * (m + 1)) = (X : R⟦X⟧) ^ (2 * m + 2) := rfl
  linear_combination hcx + coeffX R (PowerSeries.andrewsGGJ R 2 2) m * hp1 +
    coeffX R (PowerSeries.andrewsGGJ R 2 2) m * hp2 +
    coeffX R (PowerSeries.andrewsGGJ R 2 2) (m + 1) * h2

/-- Exact `[x^m]` coefficient of `andrewsGGJ R 2 2` equals `ggSumTermOne R m`. -/
theorem coeffX_andrewsGGJ_two_two (R : Type*) [CommRing R] (m : ℕ) :
    coeffX R (PowerSeries.andrewsGGJ R 2 2) m = ggSumTermOne R m := by
  induction m with
  | zero =>
    have h0 : coeffX R (PowerSeries.andrewsGGJ R 2 2) 0 =
        PowerSeries.map (Polynomial.evalRingHom (0 : R)) (PowerSeries.andrewsGGJ R 2 2) := by
      ext n; rw [coeff_coeffX, PowerSeries.coeff_map, Polynomial.coe_evalRingHom,
        Polynomial.coeff_zero_eq_eval_zero]
    rw [h0, PowerSeries.map_eval_zero_andrewsGGJ R (by decide) (by decide), ggSumTermOne_def]
    simp only [Nat.zero_pow (by decide : 0 < 2), pow_zero, QAnalogue.qPochhammer_zero, one_mul]
    simpa only [one_mul] using (PowerSeries.mul_invOfUnit (1 : R⟦X⟧) 1 (by simp)).symm
  | succ m ih =>
    have hrec := coeffX_andrewsGGJ_two_two_recurrence R m; rw [ih] at hrec
    refine (isUnit_one_sub_X_pow (R := R) (by omega : 2 * m + 2 ≠ 0)).mul_left_cancel
      (hrec.trans ?_)
    have hsucc : QAnalogue.qPochhammer (X ^ 2 : R⟦X⟧) (X ^ 2) m *
        (1 - (X : R⟦X⟧) ^ (2 * m + 2)) =
        QAnalogue.qPochhammer (X ^ 2 : R⟦X⟧) (X ^ 2) (m + 1) := by
      rw [QAnalogue.qPochhammer_succ_right, ← pow_mul, ← pow_add]; congr 2; ring
    have hum : IsUnit (QAnalogue.qPochhammer (X ^ 2 : R⟦X⟧) (X ^ 2) m) :=
      PowerSeries.isUnit_iff_constantCoeff.mpr
        (by rw [constantCoeff_qPochhammer_sq]; exact isUnit_one)
    have hinv : (1 - (X : R⟦X⟧) ^ (2 * m + 2)) *
        invOfUnit (QAnalogue.qPochhammer (X ^ 2 : R⟦X⟧) (X ^ 2) (m + 1)) 1 =
        invOfUnit (QAnalogue.qPochhammer (X ^ 2 : R⟦X⟧) (X ^ 2) m) 1 := by
      refine hum.mul_left_cancel ?_
      rw [← mul_assoc, hsucc,
        PowerSeries.mul_invOfUnit _ 1 (by simp [constantCoeff_qPochhammer_sq]),
        PowerSeries.mul_invOfUnit _ 1 (by simp [constantCoeff_qPochhammer_sq])]
    have hpoch : QAnalogue.qPochhammer (-X : R⟦X⟧) (X ^ 2) (m + 1) =
        QAnalogue.qPochhammer (-X : R⟦X⟧) (X ^ 2) m * (1 + (X : R⟦X⟧) ^ (2 * m + 1)) := by
      rw [QAnalogue.qPochhammer_succ_right, ← pow_mul, neg_mul, sub_neg_eq_add, ← pow_succ']
    have hpow : (X : R⟦X⟧) ^ ((m + 1) ^ 2) = (X : R⟦X⟧) ^ (m ^ 2) * X ^ (2 * m + 1) := by
      rw [← pow_add]; congr 1; ring
    rw [ggSumTermOne_def, ggSumTermOne_def, hpow, hpoch,
      show (1 - (X : R⟦X⟧) ^ (2 * m + 2)) * ((X ^ (m ^ 2) * X ^ (2 * m + 1)) *
        (QAnalogue.qPochhammer (-X) (X ^ 2) m * (1 + X ^ (2 * m + 1))) *
        invOfUnit (QAnalogue.qPochhammer (X ^ 2 : R⟦X⟧) (X ^ 2) (m + 1)) 1) =
        (X ^ (2 * m + 1) * (1 + X ^ (2 * m + 1))) * (X ^ (m ^ 2) *
          QAnalogue.qPochhammer (-X) (X ^ 2) m * ((1 - X ^ (2 * m + 2)) *
            invOfUnit (QAnalogue.qPochhammer (X ^ 2 : R⟦X⟧) (X ^ 2) (m + 1)) 1)) by ring, hinv]

/-- Exact `[x^m]` coefficient of `andrewsGGJ R 2 1` equals `ggSumTermThree R m`. -/
theorem coeffX_andrewsGGJ_two_one (R : Type*) [CommRing R] (m : ℕ) :
    coeffX R (PowerSeries.andrewsGGJ R 2 1) m = ggSumTermThree R m := by
  rw [PowerSeries.andrewsGGJ_one_eq R (k := 2) (by decide), coeffX_shiftXQ2,
    coeffX_andrewsGGJ_two_two, ggSumTermOne_def, ggSumTermThree_def, ← mul_assoc, ← mul_assoc,
    ← pow_add, show 2 * m + m ^ 2 = m * (m + 2) by ring]

private theorem sumSeries_eq_ggVSeries (R : Type*) [CommRing R] {i : ℕ} (hi1 : 1 ≤ i)
    (hi2 : i ≤ 2) (T : ℕ → R⟦X⟧) (hT : ∀ m, coeffX R (PowerSeries.andrewsGGJ R 2 i) m = T m)
    (h0 : ∀ {m n : ℕ}, n < m → (T m).coeff n = 0) :
    PowerSeries.mk (fun n ↦ PowerSeries.coeff n (∑ m ∈ Finset.range (n + 1), T m)) =
      Nat.Partition.ggVSeries R 2 i := by
  rw [← PowerSeries.map_eval_one_andrewsGGJ_eq_ggVSeries R hi1 hi2]
  ext n; rw [PowerSeries.coeff_mk, map_sum, PowerSeries.coeff_map, Polynomial.coe_evalRingHom]
  have hdeg : (PowerSeries.coeff n (PowerSeries.andrewsGGJ R 2 i)).natDegree ≤ n :=
    Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun m hm ↦ by
      rw [← coeff_coeffX, hT m]; exact h0 hm
  rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hdeg)]
  exact Finset.sum_congr rfl fun m _ ↦ by rw [one_pow, mul_one, ← coeff_coeffX, hT m]

/-- First Göllnitz–Gordon sum equals `Nat.Partition.ggVSeries R 2 2`. -/
theorem ggSumSeriesOne_eq_ggVSeries (R : Type*) [CommRing R] :
    ggSumSeriesOne R = Nat.Partition.ggVSeries R 2 2 :=
  sumSeries_eq_ggVSeries R (by decide) (by decide) (ggSumTermOne R)
    (coeffX_andrewsGGJ_two_two R) coeff_ggSumTermOne_eq_zero

/-- Second Göllnitz–Gordon sum equals `Nat.Partition.ggVSeries R 2 1`. -/
theorem ggSumSeriesThree_eq_ggVSeries (R : Type*) [CommRing R] :
    ggSumSeriesThree R = Nat.Partition.ggVSeries R 2 1 :=
  sumSeries_eq_ggVSeries R (by decide) (by decide) (ggSumTermThree R)
    (coeffX_andrewsGGJ_two_one R) coeff_ggSumTermThree_eq_zero

theorem hasSum_ggSumTermOne_ggVSeries (R : Type*) [CommRing R] [TopologicalSpace R] :
    HasSum (ggSumTermOne R) (Nat.Partition.ggVSeries R 2 2) :=
  by rw [← ggSumSeriesOne_eq_ggVSeries R]; exact hasSum_ggSumTermOne R

theorem hasSum_ggSumTermThree_ggVSeries (R : Type*) [CommRing R] [TopologicalSpace R] :
    HasSum (ggSumTermThree R) (Nat.Partition.ggVSeries R 2 1) :=
  by rw [← ggSumSeriesThree_eq_ggVSeries R]; exact hasSum_ggSumTermThree R

private noncomputable def ggTripleProd (R : Type*) [CommRing R] (a b c : ℕ) : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ PowerSeries.coeff n (∏ m ∈ Finset.range n,
    (1 - (X : R⟦X⟧) ^ (8 * m + a)) * (1 - (X : R⟦X⟧) ^ (8 * m + b)) *
      (1 - (X : R⟦X⟧) ^ (8 * m + c)))

private theorem dvd_ggTripleFactor_sub_one {R : Type*} [CommRing R] {a b c n m : ℕ}
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) (hmn : n ≤ m) :
    (X : R⟦X⟧) ^ (n + 1) ∣ (1 - (X : R⟦X⟧) ^ (8 * m + a)) *
      (1 - (X : R⟦X⟧) ^ (8 * m + b)) * (1 - (X : R⟦X⟧) ^ (8 * m + c)) - 1 := by
  set x := (X : R⟦X⟧) ^ (8 * m + a); set y := (X : R⟦X⟧) ^ (8 * m + b)
  set z := (X : R⟦X⟧) ^ (8 * m + c)
  rw [show (1 - x) * (1 - y) * (1 - z) - 1 = -(x * ((1 - y) * (1 - z))) - y * (1 - z) - z by ring]
  exact dvd_sub (dvd_sub (dvd_neg.mpr (dvd_mul_of_dvd_left (pow_dvd_pow X (by omega)) _))
    (dvd_mul_of_dvd_left (pow_dvd_pow X (by omega)) _)) (pow_dvd_pow X (by omega))

private theorem hasProd_ggTripleProd (R : Type*) [CommRing R] [TopologicalSpace R] {a b c : ℕ}
    (h : 1 ≤ a ∧ 1 ≤ b ∧ 1 ≤ c) :
    HasProd (fun m : ℕ ↦ (1 - (X : R⟦X⟧) ^ (8 * m + a)) *
      (1 - (X : R⟦X⟧) ^ (8 * m + b)) * (1 - (X : R⟦X⟧) ^ (8 * m + c))) (ggTripleProd R a b c) :=
  PowerSeries.WithPiTopology.hasProd_of_X_pow_dvd_sub_one Finset.range fun _ _ hm ↦
    dvd_ggTripleFactor_sub_one h.1 h.2.1 h.2.2 (Nat.le_of_not_lt (Finset.mem_range.not.mp hm))

private theorem hasProd_one_sub_X_pow_linear {R : Type*} [CommRing R] [TopologicalSpace R]
    {r : ℕ} (hr1 : 1 ≤ r) :
    HasProd (fun m : ℕ ↦ 1 - (X : R⟦X⟧) ^ (8 * m + r))
      (∏' m : ℕ, (1 - (X : R⟦X⟧) ^ (8 * m + r))) :=
  (PowerSeries.WithPiTopology.hasProd_of_X_pow_dvd_sub_one Finset.range fun _ _ hm ↦ by
    rw [sub_sub_cancel_left]; exact dvd_neg.mpr (pow_dvd_pow X (by
      have := Nat.le_of_not_lt (Finset.mem_range.not.mp hm); omega))).multipliable.hasProd

private theorem hasProd_mod_eight {R : Type*} [CommRing R] [TopologicalSpace R]
    {r : ℕ} (hr1 : 1 ≤ r) (hr8 : r < 8) :
    HasProd (fun i : ℕ ↦ if (i + 1) % 8 = r then (1 - (X : R⟦X⟧) ^ (i + 1)) else 1)
      (∏' m : ℕ, (1 - (X : R⟦X⟧) ^ (8 * m + r))) :=
  hasProd_ite_of_injective (P := fun k ↦ k % 8 = r) (g := fun k ↦ 1 - (X : R⟦X⟧) ^ k)
    (fun m ↦ 8 * m + r - 1) (fun _ _ h ↦ by dsimp only at h; omega)
    (fun i ↦ ⟨fun hi ↦ ⟨i / 8, by dsimp only; omega⟩,
      fun ⟨_, hm⟩ ↦ by dsimp only at hm; omega⟩)
    ((hasProd_one_sub_X_pow_linear hr1).congr_fun fun m ↦ by rw [Nat.sub_add_cancel (by omega)])

private theorem ggVSeries_two_mul_ggTripleProd (R : Type*) [CommRing R] {i a b c : ℕ}
    (h : 1 ≤ a ∧ a < 8 ∧ 1 ≤ b ∧ b < 8 ∧ 1 ≤ c ∧ c < 8 ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c)
    (hmod : ∀ m : ℕ, Nat.Partition.ggModCond 2 i m ↔ m % 8 = a ∨ m % 8 = b ∨ m % 8 = c) :
    Nat.Partition.ggVSeries R 2 i * ggTripleProd R a b c = 1 := by
  rcases h with ⟨ha1, ha8, hb1, hb8, hc1, hc8, hab, hac, hbc⟩
  let _ : TopologicalSpace R := ⊥; have _ : DiscreteTopology R := ⟨rfl⟩
  have htrip : (∏' m : ℕ, (1 - (X : R⟦X⟧) ^ (8 * m + a))) *
      (∏' m : ℕ, (1 - (X : R⟦X⟧) ^ (8 * m + b))) *
      (∏' m : ℕ, (1 - (X : R⟦X⟧) ^ (8 * m + c))) = ggTripleProd R a b c :=
    (((hasProd_one_sub_X_pow_linear ha1).mul (hasProd_one_sub_X_pow_linear hb1)).mul
      (hasProd_one_sub_X_pow_linear hc1)).unique (hasProd_ggTripleProd R ⟨ha1, hb1, hc1⟩)
  have habcp : HasProd (fun m : ℕ ↦
      if ((m + 1) % 8 = a ∨ (m + 1) % 8 = b) ∨ (m + 1) % 8 = c then 1 - (X : R⟦X⟧) ^ (m + 1)
      else 1) (ggTripleProd R a b c) := by
    rw [← htrip]
    refine (((hasProd_mod_eight ha1 ha8).mul (hasProd_mod_eight hb1 hb8)).mul
      (hasProd_mod_eight hc1 hc8)).congr_fun fun m ↦ ?_
    rw [mul_ite_one_eq (P₁ := (m + 1) % 8 = a) (P₂ := (m + 1) % 8 = b)
        (fun ⟨h1, h2⟩ ↦ hab (h1.symm.trans h2)),
      mul_ite_one_eq (P₁ := (m + 1) % 8 = a ∨ (m + 1) % 8 = b) (P₂ := (m + 1) % 8 = c)
        fun ⟨h1, h2⟩ ↦ h1.elim (fun h ↦ hac (h.symm.trans h2))
          (fun h ↦ hbc (h.symm.trans h2))]
  have hres : HasProd (fun m : ℕ ↦
      if Nat.Partition.ggModCond 2 i (m + 1) then ∑' j : ℕ, (X : R⟦X⟧) ^ ((m + 1) * j) else 1)
      (Nat.Partition.ggVSeries R 2 i) := by
    convert Nat.Partition.hasProd_powerSeriesMk_card_restricted R (Nat.Partition.ggModCond 2 i)
      using 1
    ext n; simp [Nat.Partition.ggVCount_def, Nat.Partition.ggVPartitions_def]
  refine (hres.mul habcp).unique (hasProd_one.congr_fun fun m ↦ ?_)
  simpa using tsum_ite_mul_ite_one_sub (R := R) (Q := Nat.Partition.ggModCond 2 i (m + 1))
    (P₁ := ((m + 1) % 8 = a ∨ (m + 1) % 8 = b) ∨ (m + 1) % 8 = c) (P₂ := False) (by simp)
    (by simpa [or_assoc] using (hmod (m + 1)).symm) m

private theorem hasProd_ringInverse_ggTripleProd (R : Type*) [CommRing R] [TopologicalSpace R]
    {a b c : ℕ} (h : 1 ≤ a ∧ 1 ≤ b ∧ 1 ≤ c) {S : R⟦X⟧}
    (hSP : S * ggTripleProd R a b c = 1) :
    HasProd (fun m : ℕ ↦ Ring.inverse ((1 - (X : R⟦X⟧) ^ (8 * m + a)) *
      (1 - (X : R⟦X⟧) ^ (8 * m + b)) * (1 - (X : R⟦X⟧) ^ (8 * m + c)))) S := by
  rcases h with ⟨ha, hb, hc⟩; refine hasProd_of_eventually_coeff_eq fun d ↦ ?_
  let _ : TopologicalSpace R := ⊥; have _ : DiscreteTopology R := ⟨rfl⟩
  let f : ℕ → R⟦X⟧ := fun m ↦ (1 - (X : R⟦X⟧) ^ (8 * m + a)) *
    (1 - (X : R⟦X⟧) ^ (8 * m + b)) * (1 - (X : R⟦X⟧) ^ (8 * m + c))
  have hu : ∀ m : ℕ, IsUnit (f m) := fun m ↦ PowerSeries.isUnit_iff_constantCoeff.mpr (by
    simp [f, zero_pow (by omega : 8 * m + a ≠ 0), zero_pow (by omega : 8 * m + b ≠ 0),
      zero_pow (by omega : 8 * m + c ≠ 0)])
  have hp := (PowerSeries.WithPiTopology.hasProd_of_X_pow_dvd_sub_one Finset.range fun n m hm ↦ by
    have hfm := dvd_ggTripleFactor_sub_one (R := R) ha hb hc
      (Nat.le_of_not_lt (Finset.mem_range.not.mp hm))
    rw [show Ring.inverse (f m) - 1 = -((f m - 1) * Ring.inverse (f m)) by
      rw [sub_mul, one_mul, Ring.mul_inverse_cancel _ (hu m)]; ring]
    exact dvd_neg.mpr (dvd_mul_of_dvd_left hfm _)).multipliable.hasProd
  have hmul : (∏' m : ℕ, Ring.inverse (f m)) * ggTripleProd R a b c = 1 :=
    (hp.mul (hasProd_ggTripleProd R ⟨ha, hb, hc⟩)).unique
      (hasProd_one.congr_fun fun m ↦ Ring.inverse_mul_cancel _ (hu m))
  have hS : ∏' m : ℕ, Ring.inverse (f m) = S := by
    rw [← one_mul S, ← hmul, mul_assoc, mul_comm (ggTripleProd R a b c), hSP, mul_one]
  exact eventually_coeff_of_hasProd_discrete (hS ▸ hp) d

private theorem ggSumSeriesOne_mul_ggTripleProd (R : Type*) [CommRing R] :
    ggSumSeriesOne R * ggTripleProd R 1 4 7 = 1 := by
  rw [ggSumSeriesOne_eq_ggVSeries]
  exact ggVSeries_two_mul_ggTripleProd R (by decide) ggModCond_two_two_iff

private theorem ggSumSeriesThree_mul_ggTripleProd (R : Type*) [CommRing R] :
    ggSumSeriesThree R * ggTripleProd R 3 4 5 = 1 := by
  rw [ggSumSeriesThree_eq_ggVSeries]
  exact ggVSeries_two_mul_ggTripleProd R (by decide) ggModCond_two_one_iff

/-- **Theorem 12 (first Göllnitz–Gordon `q`-series identity)**. -/
theorem thm_12_gollnitzGordon_sum_prod_one (R : Type*) [CommRing R] [TopologicalSpace R]
    [T2Space R] :
    ggSumSeriesOne R * (∏' m : ℕ, (1 - (X : R⟦X⟧) ^ (8 * m + 1)) *
      (1 - (X : R⟦X⟧) ^ (8 * m + 4)) * (1 - (X : R⟦X⟧) ^ (8 * m + 7))) = 1 := by
  rw [(hasProd_ggTripleProd R (by decide)).tprod_eq]; exact ggSumSeriesOne_mul_ggTripleProd R

theorem thm_12_gollnitzGordon_sum_prod_one_ringInverse (R : Type*) [CommRing R]
    [TopologicalSpace R] [T2Space R] :
    ggSumSeriesOne R = Ring.inverse (∏' m : ℕ, (1 - (X : R⟦X⟧) ^ (8 * m + 1)) *
      (1 - (X : R⟦X⟧) ^ (8 * m + 4)) * (1 - (X : R⟦X⟧) ^ (8 * m + 7))) :=
  (eq_ringInverse_of_mul_eq_one (thm_12_gollnitzGordon_sum_prod_one R)).symm

theorem hasProd_ggSumSeriesOne (R : Type*) [CommRing R] [TopologicalSpace R] :
    HasProd (fun m : ℕ ↦ Ring.inverse ((1 - (X : R⟦X⟧) ^ (8 * m + 1)) *
      (1 - (X : R⟦X⟧) ^ (8 * m + 4)) * (1 - (X : R⟦X⟧) ^ (8 * m + 7))))
      (ggSumSeriesOne R) :=
  hasProd_ringInverse_ggTripleProd R (by decide) (ggSumSeriesOne_mul_ggTripleProd R)

/-- **Theorem 12 (second Göllnitz–Gordon `q`-series identity)**. -/
theorem thm_12_gollnitzGordon_sum_prod_three (R : Type*) [CommRing R] [TopologicalSpace R]
    [T2Space R] :
    ggSumSeriesThree R * (∏' m : ℕ, (1 - (X : R⟦X⟧) ^ (8 * m + 3)) *
      (1 - (X : R⟦X⟧) ^ (8 * m + 4)) * (1 - (X : R⟦X⟧) ^ (8 * m + 5))) = 1 := by
  rw [(hasProd_ggTripleProd R (by decide)).tprod_eq]; exact ggSumSeriesThree_mul_ggTripleProd R

theorem thm_12_gollnitzGordon_sum_prod_three_ringInverse (R : Type*) [CommRing R]
    [TopologicalSpace R] [T2Space R] :
    ggSumSeriesThree R = Ring.inverse (∏' m : ℕ, (1 - (X : R⟦X⟧) ^ (8 * m + 3)) *
      (1 - (X : R⟦X⟧) ^ (8 * m + 4)) * (1 - (X : R⟦X⟧) ^ (8 * m + 5))) :=
  (eq_ringInverse_of_mul_eq_one (thm_12_gollnitzGordon_sum_prod_three R)).symm

theorem hasProd_ggSumSeriesThree (R : Type*) [CommRing R] [TopologicalSpace R] :
    HasProd (fun m : ℕ ↦ Ring.inverse ((1 - (X : R⟦X⟧) ^ (8 * m + 3)) *
      (1 - (X : R⟦X⟧) ^ (8 * m + 4)) * (1 - (X : R⟦X⟧) ^ (8 * m + 5))))
      (ggSumSeriesThree R) :=
  hasProd_ringInverse_ggTripleProd R (by decide) (ggSumSeriesThree_mul_ggTripleProd R)

/-! ### Part 3: Theorem 13 — Andrews's Generalized Göllnitz–Gordon Theorem -/

/-- **Theorem 13 (Andrews's generalized Göllnitz–Gordon theorem)**:
for `1 ≤ i ≤ k` and all `n : ℕ`, `V_{k,i}(n) = W_{k,i}(n)`. -/
theorem thm_13_andrews_gollnitzGordon {k i : ℕ} (hi1 : 1 ≤ i) (hik : i ≤ k) (n : ℕ) :
    Nat.Partition.ggVCount k i n = Nat.Partition.ggWCount k i n :=
  Nat.Partition.ggVCount_eq_ggWCount hi1 hik n

theorem thm_13_andrews_gollnitzGordon_series (R : Type*) [CommRing R] {k i : ℕ}
    (hi1 : 1 ≤ i) (hik : i ≤ k) :
    Nat.Partition.ggVSeries R k i = Nat.Partition.ggWSeries R k i :=
  PowerSeries.ggVSeries_eq_ggWSeries R hi1 hik

/-! ### Part 4: Theorems 14–15 and Example `\mathbb{E}_6^3(14)` -/

/-- Ordinary generating series `\sum_{n \ge 0} E_s^t(n) X^n \in R\llbracket X \rrbracket` of
partitions in `\mathbb{E}_s^t(n)`. -/
@[expose] noncomputable def eSetSeries (R : Type*) [Semiring R] (s t : ℕ) : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ (eSetCount s t n : R)

theorem eSetSeries_def (R : Type*) [Semiring R] (s t : ℕ) :
    eSetSeries R s t = PowerSeries.mk fun n ↦ (eSetCount s t n : R) := rfl

@[simp, grind =] theorem coeff_eSetSeries (R : Type*) [Semiring R] (s t n : ℕ) :
    (eSetSeries R s t).coeff n = (eSetCount s t n : R) := PowerSeries.coeff_mk n _

@[simp] theorem constantCoeff_eSetSeries (R : Type*) [Semiring R] (s t : ℕ) :
    (eSetSeries R s t).constantCoeff = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_eSetSeries, eSetCount_zero, Nat.cast_one]

@[simp] theorem map_eSetSeries {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S) (s t : ℕ) :
    PowerSeries.map f (eSetSeries R s t) = eSetSeries S s t := PowerSeries.ext fun _ ↦ by simp

/-- For even `s > 0`, `t ≢ 2, 4, ..., s - 2 (mod s)` is equivalent to `Odd t ∨ s ∣ t`. -/
theorem tNotCongToEven_iff_odd_or_dvd {s t : ℕ} (hs : Even s) (hs0 : 0 < s) :
    (∀ k : ℕ, 1 ≤ k → 2 * k < s → t % s ≠ 2 * k) ↔ Odd t ∨ s ∣ t := by
  rcases Nat.eq_zero_or_pos t with rfl | ht0
  · simp only [Nat.zero_mod, dvd_zero, or_true, iff_true]; intro k hk _; omega
  · have hsc := isSCongruent_iff_odd_or_dvd hs hs0 (p := Nat.Partition.indiscrete t)
    simpa [isSCongruent_iff, Nat.Partition.indiscrete_parts ht0.ne'] using hsc

private theorem exists_mul_two_mul_add_one_iff_mod {t : ℕ} (ht0 : 0 < t) (a : ℕ) :
    (∃ n : ℕ, a = t * (2 * n + 1)) ↔ a % (2 * t) = t := by
  refine ⟨fun ⟨n, h⟩ ↦ ?_, fun ha ↦ ⟨a / (2 * t), ?_⟩⟩
  · rw [h, show t * (2 * n + 1) = (2 * t) * n + t by ring, Nat.mul_add_mod,
      Nat.mod_eq_of_lt (by omega)]
  · conv_lhs => rw [← Nat.div_add_mod a (2 * t), ha]
    ring

private theorem exists_modEq_iff_mod_eq {s t : ℕ} (hs : Even s) (hs0 : 0 < s)
    (ht0 : 0 < t) (a : ℕ) :
    (∃ r < s / 2, a ≡ t * (2 * r + 1) [MOD t * s]) ↔ a % (2 * t) = t := by
  obtain ⟨m, rfl⟩ := hs; have hm0 : 0 < m := by omega
  rw [show m + m = 2 * m by ring, show (2 * m) / 2 = m by omega,
    ← exists_mul_two_mul_add_one_iff_mod ht0]
  refine ⟨fun ⟨r, _, hmod⟩ ↦ ⟨m * (a / (t * (2 * m))) + r, ?_⟩,
    fun ⟨n, h⟩ ↦ ⟨n % m, Nat.mod_lt n hm0, ?_⟩⟩
  · rw [Nat.ModEq, Nat.mod_eq_of_lt (Nat.mul_lt_mul_of_pos_left (by omega) ht0)] at hmod
    conv_lhs => rw [← Nat.div_add_mod a (t * (2 * m)), hmod]
    ring
  · have hsplit : t * (2 * n + 1) = (t * (2 * m)) * (n / m) + t * (2 * (n % m) + 1) := by
      conv_lhs => rw [← Nat.div_add_mod n m]
      ring
    rw [h, hsplit, Nat.ModEq, Nat.mul_add_mod]

private theorem eSetSeries_mul_oddDistincts_mul_expand (R : Type*) [CommRing R] {s t : ℕ}
    (hs : Even s) (hs0 : 0 < s) (ht0 : 0 < t)
    (ht : ∀ k : ℕ, 1 ≤ k → 2 * k < s → t % s ≠ 2 * k) :
    eSetSeries R s t *
        (rescale (-1) (Nat.Partition.oddDistinctsSeries R) *
          expand s hs0.ne' (pentagonalSeries R)) =
      expand t ht0.ne' (rescale (-1) (Nat.Partition.oddDistinctsSeries R)) *
        expand (t * s) (Nat.mul_ne_zero ht0.ne' hs0.ne') (pentagonalSeries R) := by
  let _ : TopologicalSpace R := ⊥; have _ : DiscreteTopology R := ⟨rfl⟩
  have htod : Odd t ∨ s ∣ t := (tNotCongToEven_iff_odd_or_dvd hs hs0).mp ht
  let Q : ℕ → Prop := fun a ↦ (Odd a ∨ s ∣ a) ∧ ¬ (t * s ∣ a) ∧ a % (2 * t) ≠ t
  let R1 : ℕ → Prop := fun a ↦ a % (2 * t) = t
  let R2 : ℕ → Prop := fun a ↦ t * s ∣ a
  have heq_series : eSetSeries R s t =
      PowerSeries.mk fun n ↦ ((Nat.Partition.restricted n Q).card : R) := by
    ext n; rw [coeff_eSetSeries, PowerSeries.coeff_mk, eSetCount_def]; congr 2; ext p
    have hmod_iff : ∀ a,
        (∀ r < s / 2, ¬ (a ≡ t * (2 * r + 1) [MOD t * s])) ↔ a % (2 * t) ≠ t := fun a ↦ by
      simpa [not_exists] using not_iff_not.mpr (exists_modEq_iff_mod_eq hs hs0 ht0 a)
    simp only [mem_eSetPartitions, isESet_iff, isSCongruent_iff_odd_or_dvd hs hs0,
      Nat.Partition.restricted, Finset.mem_filter, Finset.mem_univ, true_and, hmod_iff]
    exact ⟨fun ⟨h1, h2⟩ a ha ↦ ⟨h1 a ha, h2 a ha⟩,
      fun h ↦ ⟨fun a ha ↦ (h a ha).1, fun a ha ↦ (h a ha).2⟩⟩
  have hS := Nat.Partition.hasProd_powerSeriesMk_card_restricted R Q; rw [← heq_series] at hS
  have hQ_rhs := hasProd_sCongruent_filter hs hs0 (fun m ↦ 1 - (X : R⟦X⟧) ^ m)
    (Nat.Partition.hasProd_one_sub_X_pow_odd R) (hasProd_one_sub_X_pow_mul_succ hs0.ne')
  have hR1_prod : HasProd (fun i : ℕ ↦ if R1 (i + 1) then (1 - (X : R⟦X⟧) ^ (i + 1)) else 1)
      (expand t ht0.ne' (rescale (-1) (Nat.Partition.oddDistinctsSeries R))) :=
    hasProd_ite_of_injective (P := R1) (g := fun k ↦ 1 - (X : R⟦X⟧) ^ k)
      (fun n ↦ t * (2 * n + 1) - 1)
      (fun n₁ n₂ h ↦ by
        have := Nat.mul_pos ht0 (by omega : 0 < 2 * n₁ + 1)
        have := Nat.mul_pos ht0 (by omega : 0 < 2 * n₂ + 1); dsimp only at h
        have := Nat.mul_left_cancel ht0 (by omega : t * (2 * n₁ + 1) = t * (2 * n₂ + 1)); omega)
      (fun i ↦ ⟨fun hi ↦
          let ⟨n, hn⟩ := (exists_mul_two_mul_add_one_iff_mod ht0 (i + 1)).mpr hi
          ⟨n, by dsimp only; omega⟩,
        fun ⟨n, hn⟩ ↦ (exists_mul_two_mul_add_one_iff_mod ht0 (i + 1)).mp ⟨n, by
          have := Nat.mul_pos ht0 (by omega : 0 < 2 * n + 1); dsimp only at hn; omega⟩⟩)
      ((hasProd_one_sub_X_pow_odd_mul_expand (R := R) ht0.ne').congr_fun fun n ↦ by
        rw [Nat.sub_add_cancel (Nat.mul_pos ht0 (by omega : 0 < 2 * n + 1))])
  have hR2_prod := hasProd_ite_dvd (Nat.mul_pos ht0 hs0) (fun m ↦ 1 - (X : R⟦X⟧) ^ m)
    (hasProd_one_sub_X_pow_mul_succ (R := R) (Nat.mul_ne_zero ht0.ne' hs0.ne'))
  have hNum_rhs : HasProd (fun i : ℕ ↦
      if R1 (i + 1) ∨ R2 (i + 1) then (1 - (X : R⟦X⟧) ^ (i + 1)) else 1)
      (expand t ht0.ne' (rescale (-1) (Nat.Partition.oddDistinctsSeries R)) *
        expand (t * s) (Nat.mul_ne_zero ht0.ne' hs0.ne') (pentagonalSeries R)) := by
    refine (hR1_prod.mul hR2_prod).congr_fun fun i ↦ (mul_ite_one_eq ?_ _).symm
    rintro ⟨hr1, ⟨k, hk⟩⟩
    obtain ⟨n, hn⟩ := (exists_mul_two_mul_add_one_iff_mod ht0 (i + 1)).mpr hr1
    have hd : s ∣ 2 * n + 1 := ⟨k, Nat.mul_left_cancel ht0 (by rw [← hn, hk, mul_assoc])⟩
    exact absurd (even_iff_two_dvd.mpr ((even_iff_two_dvd.mp hs).trans hd))
      (Nat.not_even_iff_odd.mpr ⟨n, by ring⟩)
  refine (hS.mul hQ_rhs).unique (hNum_rhs.congr_fun fun i ↦ tsum_ite_mul_ite_one_sub ?_ ?_ i)
  · rintro ⟨hq, hr1 | hr2⟩ <;> [exact hq.2.2 hr1; exact hq.2.1 hr2]
  · refine ⟨fun hod ↦ (em (R1 (i + 1) ∨ R2 (i + 1))).elim Or.inr
      fun hr ↦ Or.inl ⟨hod, fun h ↦ hr (Or.inr h), fun h ↦ hr (Or.inl h)⟩, ?_⟩
    rintro (hq | hr1 | ⟨k, hk⟩)
    · exact hq.1
    · obtain ⟨n, hn⟩ := (exists_mul_two_mul_add_one_iff_mod ht0 (i + 1)).mpr hr1
      exact htod.elim (fun hto ↦ Or.inl (hn ▸ hto.mul ⟨n, rfl⟩))
        fun ⟨q, hq⟩ ↦ Or.inr ⟨q * (2 * n + 1), by rw [hn, hq]; ring⟩
    · exact Or.inr ⟨t * k, by rw [hk]; ring⟩

/-- **Theorem 14 (denominator-free pentagonal form)**. -/
theorem thm_14_eSetSeries_pentagonal (R : Type*) [CommRing R] {s t : ℕ}
    (hs : Even s) (hs4 : 4 ≤ s) (ht3 : 3 ≤ t)
    (ht : ∀ k : ℕ, 1 ≤ k → 2 * k < s → t % s ≠ 2 * k) :
    eSetSeries R s t *
        (pentagonalSeries R * expand s (by omega) (pentagonalSeries R) *
          expand (2 * t) (by omega) (pentagonalSeries R)) =
      expand 2 (NeZero.ne 2) (pentagonalSeries R) *
        expand t (by omega) (pentagonalSeries R) *
        expand (t * s) (Nat.mul_ne_zero (by omega) (by omega)) (pentagonalSeries R) := by
  have hts0 : t * s ≠ 0 := Nat.mul_ne_zero (by omega) (by omega)
  have hbase := congrArg (· * (expand 2 (NeZero.ne 2) (pentagonalSeries R) *
      expand (2 * t) (by omega) (pentagonalSeries R)))
    (eSetSeries_mul_oddDistincts_mul_expand R hs (by omega) (by omega) ht)
  have h2t : expand (2 * t) (by omega : 2 * t ≠ 0) (pentagonalSeries R) =
      expand t (by omega : t ≠ 0) (expand 2 (NeZero.ne 2) (pentagonalSeries R)) := by
    have hmul : ∀ p q (hp : p ≠ 0) (hq : q ≠ 0) (_ : p = q) (f : R⟦X⟧),
        expand p hp f = expand q hq f := by rintro p q hp hq rfl _; rfl
    rw [hmul (2 * t) (t * 2) _ (Nat.mul_ne_zero (by omega) (NeZero.ne 2)) (by ring)]
    exact PowerSeries.expand_mul t (by omega) 2 (NeZero.ne 2) (pentagonalSeries R)
  set P2 := expand 2 (NeZero.ne 2) (pentagonalSeries R)
  calc _ = eSetSeries R s t * (rescale (-1) (Nat.Partition.oddDistinctsSeries R) *
            expand s (by omega) (pentagonalSeries R)) *
          (P2 * expand (2 * t) (by omega) (pentagonalSeries R)) := by
          rw [← rescale_neg_one_oddDistincts_mul_expand_two (R := R)]; ring
    _ = P2 * (expand t (by omega) (rescale (-1) (Nat.Partition.oddDistinctsSeries R)) *
            expand t (by omega) P2) * expand (t * s) hts0 (pentagonalSeries R) := by
          rw [hbase, h2t]; ring
    _ = _ := by rw [← map_mul, rescale_neg_one_oddDistincts_mul_expand_two]

/-- **Theorem 14 (`Ring.inverse` quotient form without topology)**. -/
theorem thm_14_eSetSeries_ringInverse (R : Type*) [CommRing R] {s t : ℕ}
    (hs : Even s) (hs4 : 4 ≤ s) (ht3 : 3 ≤ t)
    (ht : ∀ k : ℕ, 1 ≤ k → 2 * k < s → t % s ≠ 2 * k) :
    eSetSeries R s t =
      (expand 2 (NeZero.ne 2) (pentagonalSeries R) *
          expand t (by omega) (pentagonalSeries R) *
          expand (t * s) (Nat.mul_ne_zero (by omega) (by omega)) (pentagonalSeries R)) *
        Ring.inverse (pentagonalSeries R * expand s (by omega) (pentagonalSeries R) *
          expand (2 * t) (by omega) (pentagonalSeries R)) := by
  have hu : IsUnit (pentagonalSeries R * expand s (by omega) (pentagonalSeries R) *
      expand (2 * t) (by omega) (pentagonalSeries R)) :=
    ((PowerSeries.isUnit_pentagonalSeries R).mul
      (PowerSeries.isUnit_expand_pentagonalSeries R (by omega))).mul
      (PowerSeries.isUnit_expand_pentagonalSeries R (by omega))
  rw [← thm_14_eSetSeries_pentagonal R hs hs4 ht3 ht, mul_assoc, Ring.mul_inverse_cancel _ hu,
    mul_one]

private theorem tprod_pent {R : Type*} [CommRing R] [TopologicalSpace R] [T2Space R]
    {m : ℕ} (hm : m ≠ 0) :
    (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (m * (n + 1)))) = expand m hm (pentagonalSeries R) :=
  (PowerSeries.expand_pentagonalSeries_eq_tprod hm).symm

/-- **Theorem 14 (`tprod` unit-clearing form)**. -/
theorem thm_14_eSetSeries_mul_tprod (R : Type*) [CommRing R] [TopologicalSpace R] [T2Space R]
    {s t : ℕ} (hs : Even s) (hs4 : 4 ≤ s) (ht3 : 3 ≤ t)
    (ht : ∀ k : ℕ, 1 ≤ k → 2 * k < s → t % s ≠ 2 * k) :
    eSetSeries R s t *
        ((∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (n + 1))) *
          (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (s * (n + 1)))) *
          (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (2 * t * (n + 1))))) =
      (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (2 * (n + 1)))) *
        (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (t * (n + 1)))) *
        (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (t * s * (n + 1)))) := by
  rw [PowerSeries.WithPiTopology.tprod_one_sub_X_pow R, tprod_pent (by omega : s ≠ 0),
    tprod_pent (by omega : 2 * t ≠ 0), tprod_pent (NeZero.ne 2), tprod_pent (by omega : t ≠ 0),
    tprod_pent (Nat.mul_ne_zero (by omega) (by omega))]
  exact thm_14_eSetSeries_pentagonal R hs hs4 ht3 ht

/-- **Theorem 14 (`tprod` quotient form)**. -/
theorem thm_14_eSetSeries_tprod (R : Type*) [CommRing R] [TopologicalSpace R] [T2Space R]
    {s t : ℕ} (hs : Even s) (hs4 : 4 ≤ s) (ht3 : 3 ≤ t)
    (ht : ∀ k : ℕ, 1 ≤ k → 2 * k < s → t % s ≠ 2 * k) :
    eSetSeries R s t =
      ((∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (2 * (n + 1)))) *
          (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (t * (n + 1)))) *
          (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (t * s * (n + 1))))) *
        Ring.inverse ((∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (n + 1))) *
          (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (s * (n + 1)))) *
          (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (2 * t * (n + 1))))) := by
  rw [PowerSeries.WithPiTopology.tprod_one_sub_X_pow R, tprod_pent (by omega : s ≠ 0),
    tprod_pent (by omega : 2 * t ≠ 0), tprod_pent (NeZero.ne 2), tprod_pent (by omega : t ≠ 0),
    tprod_pent (Nat.mul_ne_zero (by omega) (by omega))]
  exact thm_14_eSetSeries_ringInverse R hs hs4 ht3 ht

/-- **Theorem 14 (`HasProd` form)**. -/
theorem hasProd_eSetSeries (R : Type*) [CommRing R] [TopologicalSpace R] {s t : ℕ}
    (hs : Even s) (hs4 : 4 ≤ s) (ht3 : 3 ≤ t)
    (ht : ∀ k : ℕ, 1 ≤ k → 2 * k < s → t % s ≠ 2 * k) :
    HasProd (fun n : ℕ ↦
        (1 - (X : R⟦X⟧) ^ (2 * (n + 1))) * (1 - (X : R⟦X⟧) ^ (t * (n + 1))) *
          (1 - (X : R⟦X⟧) ^ (t * s * (n + 1))) *
          Ring.inverse ((1 - (X : R⟦X⟧) ^ (n + 1)) * (1 - (X : R⟦X⟧) ^ (s * (n + 1))) *
            (1 - (X : R⟦X⟧) ^ (2 * t * (n + 1)))))
      (eSetSeries R s t) := by
  refine hasProd_of_eventually_coeff_eq fun d ↦ ?_
  let _ : TopologicalSpace R := ⊥; have _ : DiscreteTopology R := ⟨rfl⟩
  have ⟨hs0, ht0, h2t0⟩ : s ≠ 0 ∧ t ≠ 0 ∧ 2 * t ≠ 0 := by omega
  have hmul := ((((hasProd_one_sub_X_pow_mul_succ (R := R) (NeZero.ne 2)).mul
    (hasProd_one_sub_X_pow_mul_succ (R := R) ht0)).mul
    (hasProd_one_sub_X_pow_mul_succ (R := R) (Nat.mul_ne_zero ht0 hs0))).mul
    (hasProd_inv_pentagonal (R := R))).mul
    ((hasProd_inv_expand_pentagonal (R := R) hs0).mul
      (hasProd_inv_expand_pentagonal (R := R) h2t0))
  have hinvP : ∀ {m} (hm : m ≠ 0), Ring.inverse (expand m hm (pentagonalSeries R)) =
      expand m hm (Nat.Partition.partitionSeries R) := fun hm ↦ eq_ringInverse_of_mul_eq_one
    (by rw [← map_mul, Nat.Partition.partitionSeries_mul_pentagonalSeries, map_one])
  have hinv : Ring.inverse (pentagonalSeries R * expand s hs0 (pentagonalSeries R) *
        expand (2 * t) h2t0 (pentagonalSeries R)) =
      Nat.Partition.partitionSeries R * (expand s hs0 (Nat.Partition.partitionSeries R) *
        expand (2 * t) h2t0 (Nat.Partition.partitionSeries R)) := by
    rw [ringInverse_mul_eq_mul_ringInverse ((PowerSeries.isUnit_pentagonalSeries R).mul
          (PowerSeries.isUnit_expand_pentagonalSeries R _))
        (PowerSeries.isUnit_expand_pentagonalSeries R _),
      ringInverse_mul_eq_mul_ringInverse (PowerSeries.isUnit_pentagonalSeries R)
        (PowerSeries.isUnit_expand_pentagonalSeries R _),
      eq_ringInverse_of_mul_eq_one (Nat.Partition.partitionSeries_mul_pentagonalSeries R),
      hinvP hs0, hinvP h2t0, mul_assoc]
  have he := thm_14_eSetSeries_ringInverse R hs hs4 ht3 ht
  rw [hinv, ← mul_assoc _ (Nat.Partition.partitionSeries R)] at he
  refine eventually_coeff_of_hasProd_discrete ((he ▸ hmul).congr_fun fun n ↦ ?_) d
  have hu2 := isUnit_one_sub_X_pow (R := R) (Nat.mul_ne_zero hs0 n.add_one_ne_zero)
  have hu3 := isUnit_one_sub_X_pow (R := R) (Nat.mul_ne_zero h2t0 n.add_one_ne_zero)
  rw [mul_assoc _ (Ring.inverse (1 - (X : R⟦X⟧) ^ (n + 1))),
    ← ringInverse_mul_eq_mul_ringInverse hu2 hu3,
    ← ringInverse_mul_eq_mul_ringInverse (isUnit_one_sub_X_pow n.add_one_ne_zero) (hu2.mul hu3),
    ← mul_assoc (1 - (X : R⟦X⟧) ^ (n + 1))]

/-- **Theorem 15 (partition equinumerosity)**: for even `s ≥ 4`, `t ≥ 3`, and
`t ≢ 2, 4, ..., s - 2 (mod s)`, `C_s^t(n) = E_s^t(n)` for all `n : ℕ`. -/
theorem thm_15_sCongruentTDistinctCount_eq_eSetCount {s t : ℕ}
    (hs : Even s) (hs4 : 4 ≤ s) (ht3 : 3 ≤ t)
    (ht : ∀ k : ℕ, 1 ≤ k → 2 * k < s → t % s ≠ 2 * k) (n : ℕ) :
    sCongruentTDistinctCount s t n = eSetCount s t n := by
  have hc :=
    sCongruentTDistinctSeries_mul_oddDistincts_mul_expand ℤ (t := t) hs (by omega) (by omega)
  have he := eSetSeries_mul_oddDistincts_mul_expand ℤ hs (by omega) (by omega) ht
  simpa using congrArg (fun f : ℤ⟦X⟧ ↦ f.coeff n)
    ((isUnit_oddDistincts_mul_expand (R := ℤ) (by omega)).mul_right_cancel (hc.trans he.symm))

theorem thm_15_sCongruentTDistinctSeries_eq_eSetSeries (R : Type*) [Semiring R] {s t : ℕ}
    (hs : Even s) (hs4 : 4 ≤ s) (ht3 : 3 ≤ t)
    (ht : ∀ k : ℕ, 1 ≤ k → 2 * k < s → t % s ≠ 2 * k) :
    sCongruentTDistinctSeries R s t = eSetSeries R s t := by
  ext n; simp [thm_15_sCongruentTDistinctCount_eq_eSetCount hs hs4 ht3 ht n]

/-- **Example 9 (`paper.tex:1258-1262`)**: `E_6^3(14) = 13`. Note that the source prints `(11, 3)`
as a minor typo for `(11, 1^3)` since `3 ≡ 3 (mod 18)` is excluded from `\mathbb{E}_6^3(14)`. -/
theorem example_eSetCount_6_3_14 : eSetCount 6 3 14 = 13 := by
  let parts : List ℕ := [13, 12, 11, 7, 6, 5, 1]
  have hmem14 : ∀ x, 0 < x → x ≤ 14 → x % 6 ≠ 2 → x % 6 ≠ 4 → ¬ (18 ∣ x) →
      x % 18 ≠ 3 → x % 18 ≠ 9 → x % 18 ≠ 15 → x ∈ parts := by
    intro x h1 h2 h62 h64 hd h3 h9 h15; interval_cases x <;> simp_all [parts]
  rw [eSetCount_def, eSetPartitions_def,
    card_eq_genLists_of_parts (c := 14) (IsESet 6 3) parts (by decide) (by decide)
      (fun p hp ↦ by
        rw [isESet_iff, isSCongruent_iff] at hp
        refine ⟨fun x hx ↦ ?_, fun x _ ↦ sort_count_le p x⟩
        have hx' := (Multiset.mem_sort _).mp hx; have h2 := hp.2 x hx'
        exact hmem14 x (p.parts_pos hx')
          (by rw [← Nat.Partition.sum_sort_parts p]; exact List.le_sum_of_mem hx)
          (hp.1 x hx' 1 le_rfl (by decide)) (hp.1 x hx' 2 (by decide) (by decide)) h2.1
          (h2.2 0 (by decide)) (h2.2 1 (by decide)) (h2.2 2 (by decide)))
      (fun l hl ↦ by
        have hok : l.Pairwise (· ≥ ·) ∧ l.sum = 14 ∧ (∀ x ∈ l, 0 < x) ∧
            (∀ x ∈ l, x % 6 ≠ 2 ∧ x % 6 ≠ 4 ∧ ¬ (18 ∣ x) ∧
              x % 18 ≠ 3 ∧ x % 18 ≠ 9 ∧ x % 18 ≠ 15) := by revert l hl; decide
        exact ⟨hok.1, hok.2.1, hok.2.2.1, fun _ _ ↦ by
          rw [isESet_iff, isSCongruent_iff]
          exact ⟨fun a ha k _ _ ↦ by rcases (by omega : k = 1 ∨ k = 2) with rfl | rfl <;>
              [exact (hok.2.2.2 a ha).1; exact (hok.2.2.2 a ha).2.1],
            fun a ha ↦ ⟨(hok.2.2.2 a ha).2.2.1, fun r _ ↦ by
              rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2) with rfl | rfl | rfl <;>
                [exact (hok.2.2.2 a ha).2.2.2.1; exact (hok.2.2.2 a ha).2.2.2.2.1;
                  exact (hok.2.2.2 a ha).2.2.2.2.2]⟩⟩⟩)]
  decide

/-- **Example 9 (matching `C_6^3(14)`)**: `C_6^3(14) = 13`. -/
theorem example_sCongruentTDistinctCount_6_3_14 : sCongruentTDistinctCount 6 3 14 = 13 := by
  rw [thm_15_sCongruentTDistinctCount_eq_eSetCount (by decide) (by decide) (by decide)
    (fun k hk1 hk2 ↦ by rcases (by omega : k = 1 ∨ k = 2) with rfl | rfl <;> decide) 14]
  exact example_eSetCount_6_3_14

/-! ### Part 5: Corollary 2, Ramanujan Theta Identities, and Table 12 -/

/-- For odd `t ≥ 3`, `\mathbb{E}_4^t(n)` coincides with
`Nat.Partition.ggVPartitions t ((t+1)/2) n`. -/
theorem eSetPartitions_four_eq_ggVPartitions {t : ℕ} (ht : Odd t) (ht3 : 3 ≤ t) (n : ℕ) :
    eSetPartitions 4 t n = Nat.Partition.ggVPartitions t ((t + 1) / 2) n := by
  ext p; rw [mem_eSetPartitions, Nat.Partition.mem_ggVPartitions, isESet_iff]
  have hsc4 : IsSCongruent 4 p ↔ ∀ a ∈ p.parts, a % 4 ≠ 2 := by
    rw [← mem_sCongruentPartitions, sCongruentPartitions_four_eq_notTwoModFour,
      Nat.Partition.mem_notTwoModFour]
  obtain ⟨m, rfl⟩ := ht
  set T := 2 * m + 1; set M := 4 * T
  have hcomm : T * 4 = M := by ring
  have h3T : ∀ j : ℕ, (j + T ≡ 0 [MOD M]) ↔ j ≡ T * (2 * 1 + 1) [MOD T * 4] := fun j ↦ by
    rw [hcomm, Nat.ModEq, Nat.ModEq, Nat.zero_mod,
      Nat.mod_eq_of_lt (by omega : T * (2 * 1 + 1) < M), ← Nat.dvd_iff_mod_eq_zero,
      show j + T = M * (j / M) + (j % M + T) by have := Nat.div_add_mod j M; omega,
      Nat.dvd_add_right ⟨j / M, rfl⟩]
    have hlt := Nat.mod_lt j (by omega : 0 < M)
    exact ⟨fun ⟨q, hq⟩ ↦ by rcases q with _ | _ | q <;> [omega; omega; nlinarith],
      fun _ ↦ ⟨1, by omega⟩⟩
  rw [show (2 * m + 1 + 1) / 2 = m + 1 by omega, hsc4]
  refine ⟨fun ⟨h4, he⟩ j hj ↦ ?_, fun hgg ↦ ⟨?_, fun j hj ↦ ?_⟩⟩
  · rw [Nat.Partition.ggModCond_iff, show 2 * (m + 1) - 1 = T by omega]
    exact ⟨p.parts_pos hj, h4 j hj, by rw [Nat.mul_comm 4 T]; exact (he j hj).1,
      by rw [Nat.mul_comm 4 T]; simpa using (he j hj).2 0 (by decide),
      (h3T j).not.mpr (by simpa [hcomm] using (he j hj).2 1 (by decide))⟩
  · intro j hj; have hjg := hgg j hj; rw [Nat.Partition.ggModCond_iff] at hjg; exact hjg.2.1
  · have hjg := hgg j hj
    rw [Nat.Partition.ggModCond_iff, show 2 * (m + 1) - 1 = T by omega] at hjg
    refine ⟨by rw [Nat.mul_comm T 4]; exact hjg.2.2.1, fun r hr ↦ ?_⟩
    rcases (by omega : r = 0 ∨ r = 1) with rfl | rfl
    · rw [Nat.mul_comm T 4]; simpa using hjg.2.2.2.1
    · exact (h3T j).not.mp hjg.2.2.2.2

theorem eSetCount_four_eq_ggVCount {t : ℕ} (ht : Odd t) (ht3 : 3 ≤ t) (n : ℕ) :
    eSetCount 4 t n = Nat.Partition.ggVCount t ((t + 1) / 2) n := by
  rw [eSetCount_def, Nat.Partition.ggVCount_def, eSetPartitions_four_eq_ggVPartitions ht ht3 n]

/-- **Corollary 2**: for every odd integer `t ≥ 3` and every `n : ℕ`,
`C_4^t(n) = V_{t, (t+1)/2}(n) = W_{t, (t+1)/2}(n)`. -/
theorem cor_2_gollnitzGordon {t : ℕ} (ht : Odd t) (ht3 : 3 ≤ t) (n : ℕ) :
    sCongruentTDistinctCount 4 t n = Nat.Partition.ggVCount t ((t + 1) / 2) n ∧
      Nat.Partition.ggVCount t ((t + 1) / 2) n = Nat.Partition.ggWCount t ((t + 1) / 2) n := by
  have hnot : ∀ k : ℕ, 1 ≤ k → 2 * k < 4 → t % 4 ≠ 2 * k := fun k hk1 hk2 ↦ by
    obtain ⟨m, rfl⟩ := ht; omega
  exact ⟨(thm_15_sCongruentTDistinctCount_eq_eSetCount (by decide : Even 4) (by decide) ht3
      hnot n).trans (eSetCount_four_eq_ggVCount ht ht3 n),
    Nat.Partition.ggVCount_eq_ggWCount (by omega) (by omega) n⟩

/-- **Corollary 2 Ramanujan theta product form**: for all `t ≥ 1` (in particular `t = 3, 5`),
`sCongruentTDistinctSeries R 4 t * signedTriangularSeries R =`
`expand t _ (signedTriangularSeries R)`. -/
theorem sCongruentTDistinctSeries_four_mul_signedTriangularSeries (R : Type*) [CommRing R]
    {t : ℕ} (ht : 1 ≤ t) :
    sCongruentTDistinctSeries R 4 t * PowerSeries.signedTriangularSeries R =
      expand t (by omega) (PowerSeries.signedTriangularSeries R) := by
  have hbase := sCongruentTDistinctSeries_mul_oddDistincts_mul_expand R
    (by decide : Even 4) (by decide : 0 < 4) ht
  rw [rescale_neg_one_oddDistincts_mul_expand_four] at hbase
  rw [hbase, PowerSeries.expand_mul t (by omega) 4 (NeZero.ne 4) (pentagonalSeries R),
    ← map_mul, rescale_neg_one_oddDistincts_mul_expand_four]

/-- **Corollary 2 Ramanujan theta quotient form**:
`sCongruentTDistinctSeries R 4 t = ψ(-X^t) / ψ(-X)`. -/
theorem sCongruentTDistinctSeries_four_eq_expand_signedTriangularSeries (R : Type*) [CommRing R]
    {t : ℕ} (ht : 1 ≤ t) :
    sCongruentTDistinctSeries R 4 t =
      expand t (by omega) (PowerSeries.signedTriangularSeries R) *
        Ring.inverse (PowerSeries.signedTriangularSeries R) := by
  rw [← sCongruentTDistinctSeries_four_mul_signedTriangularSeries R ht, mul_assoc,
    Ring.mul_inverse_cancel _ (PowerSeries.isUnit_signedTriangularSeries R), mul_one]

theorem sCongruentTDistinctSeries_four_three_eq (R : Type*) [CommRing R] :
    sCongruentTDistinctSeries R 4 3 =
      expand 3 (NeZero.ne 3) (PowerSeries.signedTriangularSeries R) *
        Ring.inverse (PowerSeries.signedTriangularSeries R) :=
  sCongruentTDistinctSeries_four_eq_expand_signedTriangularSeries R (by decide)

theorem sCongruentTDistinctSeries_four_five_eq (R : Type*) [CommRing R] :
    sCongruentTDistinctSeries R 4 5 =
      expand 5 (NeZero.ne 5) (PowerSeries.signedTriangularSeries R) *
        Ring.inverse (PowerSeries.signedTriangularSeries R) :=
  sCongruentTDistinctSeries_four_eq_expand_signedTriangularSeries R (by decide)

/-- **Table 12 Witness**: `C_4^3(12) = V_{3,2}(12) = W_{3,2}(12) = 13`. -/
theorem table_12_cor_2_witness :
    sCongruentTDistinctCount 4 3 12 = 13 ∧ Nat.Partition.ggVCount 3 2 12 = 13 ∧
      Nat.Partition.ggWCount 3 2 12 = 13 := by
  have hV : Nat.Partition.ggVCount 3 2 12 = 13 := by
    let parts : List ℕ := [11, 8, 7, 5, 4, 1]
    have hmem12 : ∀ x, 0 < x → x ≤ 12 → x % 4 ≠ 2 → ¬ (12 ∣ x) →
        ¬ (x ≡ 3 [MOD 12]) → ¬ (x + 3 ≡ 0 [MOD 12]) → x ∈ parts := by
      intro x h1 h2 h3 hd h4 h5; interval_cases x <;> simp_all [Nat.ModEq, parts]
    rw [Nat.Partition.ggVCount_def, Nat.Partition.ggVPartitions_def, Nat.Partition.restricted,
      card_eq_genLists_of_parts (c := 12)
        (fun p : Nat.Partition 12 ↦ ∀ j ∈ p.parts, Nat.Partition.ggModCond 3 2 j)
        parts (by decide) (by decide)
        (fun p hp ↦ by
          refine ⟨fun x hx ↦ ?_, fun x _ ↦ sort_count_le p x⟩
          have hc := hp x ((Multiset.mem_sort _).mp hx); rw [Nat.Partition.ggModCond_iff] at hc
          exact hmem12 x hc.1
            (by rw [← Nat.Partition.sum_sort_parts p]; exact List.le_sum_of_mem hx)
            hc.2.1 hc.2.2.1 hc.2.2.2.1 hc.2.2.2.2)
        (fun l hl ↦ by
          have hok : l.Pairwise (· ≥ ·) ∧ l.sum = 12 ∧ (∀ x ∈ l, 0 < x) ∧
              (∀ x ∈ l, x % 4 ≠ 2 ∧ ¬ (12 ∣ x) ∧ x % 12 ≠ 3 ∧ (x + 3) % 12 ≠ 0) := by
            revert l hl; decide
          exact ⟨hok.1, hok.2.1, hok.2.2.1, fun _ _ j hj ↦ by
            rw [Nat.Partition.ggModCond_iff, Nat.ModEq]
            exact ⟨hok.2.2.1 j hj, (hok.2.2.2 j hj).1, (hok.2.2.2 j hj).2.1,
              (hok.2.2.2 j hj).2.2.1, (hok.2.2.2 j hj).2.2.2⟩⟩)]
    decide
  have hcor := cor_2_gollnitzGordon (by decide : Odd 3) (by decide : 3 ≤ 3) 12
  simp only [show (3 + 1) / 2 = 2 by decide] at hcor
  exact ⟨hcor.1.trans hV, hV, hcor.2.symm.trans hV⟩

end Papers.arxiv_2408_13589
