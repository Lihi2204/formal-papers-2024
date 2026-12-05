module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aidan Carlson, Brian Hopkins, James A.
   Sellers, "Enumeration modulo 4 of overpartitions wherein only even parts can be overlined",
   arXiv:2411.03077, https://arxiv.org/abs/2411.03077, DOI:
   https://doi.org/10.47443/dml.2024.130. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Overpartition.GeneratingSeries

import PaperLib.NumberTheory.QSeries.JacobiTripleProduct
import Mathlib.Combinatorics.Enumerative.Partition.Glaisher
import TauCeti.Combinatorics.Enumerative.Partition.Basic
import TauCeti.Combinatorics.Enumerative.Partition.Small
import TauCeti.RingTheory.PowerSeries.Expand

/-!
# Even-Part Overpartitions, Generating Series, and Generalized Pentagonal Numbers

Foundational definitions, bijections, formal power series generating functions, and generalized
pentagonal number arithmetic for overpartitions wherein only even parts may be overlined, proved
under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2411_03077.evens`, `Papers.arxiv_2411_03077.evenDistincts`,
  `Papers.arxiv_2411_03077.evenLengthPartitions`, `Papers.arxiv_2411_03077.oddLengthPartitions`,
  `Papers.arxiv_2411_03077.evenLengthDistincts`, `Papers.arxiv_2411_03077.oddLengthDistincts`,
  `Papers.arxiv_2411_03077.qeCount`, `Papers.arxiv_2411_03077.qoCount`,
  `Papers.arxiv_2411_03077.evenLengthOdds`, `Papers.arxiv_2411_03077.oddLengthOdds`,
  `Papers.arxiv_2411_03077.even_card_parts_iff_of_mem_odds`,
  `Papers.arxiv_2411_03077.odd_card_parts_iff_of_mem_odds`:
  part-parity and length-parity restricted partition finsets, counts, parity-sum characterizations
  on odd-part partitions, and exact evaluations at $n = 4$ (`card_partition_four`,
  `card_distincts_four`, `card_evenLengthPartitions_four`, `card_odds_four`, `qoCount_four`,
  `overpartitionCount_four`).
- `Papers.arxiv_2411_03077.IsEvenOverpartition`, `Papers.arxiv_2411_03077.evenOverpartitions`,
  `Papers.arxiv_2411_03077.evenOverpartitionCount`,
  `Papers.arxiv_2411_03077.evenLenEvenOverpartitions`,
  `Papers.arxiv_2411_03077.oddLenEvenOverpartitions`, `Papers.arxiv_2411_03077.d2eCount`,
  `Papers.arxiv_2411_03077.d2oCount`, `Papers.arxiv_2411_03077.evenOverpartitionsEquiv`,
  `Papers.arxiv_2411_03077.evenOverpartitionCount_eq_sum_antidiagonal`:
  overpartitions $D_2(n)$ with only even parts overlined, length-parity refinements $D_2^e(n)$ and
  $D_2^o(n)$, and the canonical bipartition equivalence into $P(m) \times Q_e(n - m)$.
- `Papers.arxiv_2411_03077.evenOverpartitionSeries`,
  `Papers.arxiv_2411_03077.evenOverpartitionSeries_eq_expand_distincts_mul_partition`,
  `Papers.arxiv_2411_03077.hasProd_evenOverpartitionSeries`,
  `Papers.arxiv_2411_03077.evenOverpartitionSeries_eq_tprod`,
  `Papers.arxiv_2411_03077.hasProd_evenOverpartitionSeries_div`,
  `Papers.arxiv_2411_03077.twoModFourPartitions`,
  `Papers.arxiv_2411_03077.twoModFourColoredPartitions`,
  `Papers.arxiv_2411_03077.card_twoModFourColoredPartitions_eq_evenOverpartitionCount`:
  ordinary generating series of $d_2(n)$, infinite product representation in
  `PowerSeries.WithPiTopology`, and colored-partition equinumerosity for parts congruent to $2$
  modulo $4$.
- `Papers.arxiv_2411_03077.omega`, `Papers.arxiv_2411_03077.omega_eq_pentagonal_neg`,
  `Papers.arxiv_2411_03077.omega_injective`, `Papers.arxiv_2411_03077.natAbs_le_omega`,
  `Papers.arxiv_2411_03077.even_omega_iff`, `Papers.arxiv_2411_03077.odd_omega_iff`:
  generalized pentagonal numbers $\omega_m = m(3m + 1)/2$, residue-class factorizations modulo $4$,
  parity characterizations, and constructive `Decidable` instances.

## Source correspondence

Source file: `main.tex` (arXiv:2411.03077v1):

- §1 (lines 103–116): restricted partition families $P_e(n)$ (`evens`), $Q_e(n)$ (`evenDistincts`),
  $P^e(n)$ (`evenLengthPartitions`), $P^o(n)$ (`oddLengthPartitions`), $Q^e(n)$
  (`evenLengthDistincts`), $Q^o(n)$ (`oddLengthDistincts`), $q^e(n)$ (`qeCount`), $q^o(n)$
  (`qoCount`), $P_o^e(n)$ (`evenLengthOdds`), $P_o^o(n)$ (`oddLengthOdds`), odd-part parity-length
  equivalence (`even_card_parts_iff_of_mem_odds`, `odd_card_parts_iff_of_mem_odds`), and the worked
  examples $p(4) = 5$, $q(4) = 2$, $|P^e(4)| = 3$, $p_o(4) = 2$, $q^o(4) = 1$, and
  $\overline{p}(4) = 14$.
- §1 (lines 121–124) and §4 (line 411): $D_2(n)$ (`evenOverpartitions`), $d_2(n)$
  (`evenOverpartitionCount`), $d_2(4) = 8$ (`evenOverpartitionCount_four`), bipartition
  decomposition $P(m) \times Q_e(n - m)$ (`evenOverpartitionsEquiv`), and length-parity subsets
  $D_2^e(n)$, $D_2^o(n)$, $d_2^e(n)$, $d_2^o(n)$ (`evenLenEvenOverpartitions`,
  `oddLenEvenOverpartitions`, `d2eCount`, `d2oCount`).
- §1 `\eqref{d2gf}` (lines 126–134): formal power series generating function
  `evenOverpartitionSeries`, infinite product `hasProd_evenOverpartitionSeries` /
  `evenOverpartitionSeries_eq_tprod` / `hasProd_evenOverpartitionSeries_div`, and colored-partition
  interpretation (`twoModFourPartitions`, `twoModFourColoredPartitions`,
  `card_twoModFourColoredPartitions_eq_evenOverpartitionCount`,
  `hasProd_evenOverpartitionSeries_colored`).
- §1 (line 148) and §4 (lines 385–408): generalized pentagonal numbers $\omega_m = m(3m + 1)/2$
  (`omega`), modulo-$4$ factorizations (`omega_four_mul`, `omega_four_mul_add_one`,
  `omega_four_mul_add_two`, `omega_four_mul_add_three`), parities (`even_omega_iff`,
  `odd_omega_iff`), and constructive decidability instances.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Finset PowerSeries PowerSeries.WithPiTopology

namespace Papers.arxiv_2411_03077

/-! ### Private Multiset, Partition, and Power-Series Helpers -/

private def ofList (n : ℕ) (l : List ℕ) (hl : ∀ a ∈ l, 0 < a) (hs : l.sum = n) :
    Nat.Partition n where
  parts := l
  parts_pos ha := hl _ (Multiset.mem_coe.mp ha)
  parts_sum := (Multiset.sum_coe l).trans hs

private theorem sort_coe_of_pairwise {l : List ℕ} (h : l.Pairwise (· ≥ ·)) :
    (l : Multiset ℕ).sort (· ≥ ·) = l :=
  List.Perm.eq_of_pairwise (fun _ _ _ _ h1 h2 ↦ by omega)
    (Multiset.pairwise_sort _ _) h (Multiset.coe_eq_coe.mp (Multiset.sort_eq (l : Multiset ℕ) _))

private theorem image_sort_parts_two :
    (Finset.univ : Finset (Nat.Partition 2)).image (fun μ ↦ μ.parts.sort (· ≥ ·)) =
      {[2], [1, 1]} := by
  ext w
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨p, rfl⟩
    have hs := Multiset.pairwise_sort p.parts (· ≥ ·)
    have hp : ∀ x ∈ p.parts.sort (· ≥ ·), 0 < x := fun _ hx ↦ p.parts_pos (by simpa using hx)
    have hsum : (p.parts.sort (· ≥ ·)).sum = 2 := Nat.Partition.sum_sort_parts p
    generalize p.parts.sort (· ≥ ·) = l at hs hp hsum ⊢
    rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, t⟩⟩⟩ <;> simp_all <;> omega
  · rintro (rfl | rfl) <;> exact ⟨ofList 2 _ (by decide) rfl, sort_coe_of_pairwise (by decide)⟩

private theorem image_sort_parts_four :
    (Finset.univ : Finset (Nat.Partition 4)).image (fun μ ↦ μ.parts.sort (· ≥ ·)) =
      {[4], [3, 1], [2, 2], [2, 1, 1], [1, 1, 1, 1]} := by
  ext w
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
  refine ⟨fun ⟨μ, hμ⟩ ↦ hμ ▸ Nat.Partition.sort_parts_four μ, ?_⟩
  rintro (rfl | rfl | rfl | rfl | rfl) <;>
    exact ⟨ofList 4 _ (by decide) rfl, sort_coe_of_pairwise (by decide)⟩

private theorem sum_mod_two_eq_card_mod_two_of_forall_not_even {s : Multiset ℕ}
    (hs : ∀ a ∈ s, ¬ Even a) : s.sum % 2 = s.card % 2 := by
  induction s using Multiset.induction with
  | empty => simp
  | cons a s ih =>
    have ha : ¬ Even a := hs a (Multiset.mem_cons_self a s)
    have hs' : ∀ b ∈ s, ¬ Even b := fun b hb ↦ hs b (Multiset.mem_cons_of_mem hb)
    have ha1 : a % 2 = 1 := by rw [Nat.even_iff] at ha; omega
    have hih := ih hs'
    rw [Multiset.sum_cons, Multiset.card_cons]
    omega

private theorem even_sum_of_forall_even {s : Multiset ℕ} (hs : ∀ a ∈ s, Even a) :
    Even s.sum := by
  induction s using Multiset.induction with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.sum_cons]
    exact (hs a (Multiset.mem_cons_self a s)).add
      (ih fun b hb ↦ hs b (Multiset.mem_cons_of_mem hb))

private theorem val_le_parts_of_subset {n : ℕ} {p : Nat.Partition n} {S : Finset ℕ}
    (hS : S ⊆ p.parts.toFinset) : S.val ≤ p.parts :=
  (Multiset.le_iff_subset S.nodup).mpr fun _ ha ↦ Multiset.mem_toFinset.mp (hS ha)

private theorem sum_sub_add_of_le {s t : Multiset ℕ} (h : t ≤ s) :
    (s - t).sum + t.sum = s.sum := by
  rw [← Multiset.sum_add, Multiset.sub_add_cancel h]

private theorem map_two_mul_div_two_of_even {s : Multiset ℕ} (h : ∀ a ∈ s, Even a) :
    (s.map (· / 2)).map (2 * ·) = s := by
  rw [Multiset.map_map]; conv_rhs => rw [← Multiset.map_id s]
  refine Multiset.map_congr rfl fun a ha ↦ ?_
  obtain ⟨k, rfl⟩ := h a ha; dsimp; omega

private theorem sum_map_div_two_of_even {s : Multiset ℕ} (h : ∀ a ∈ s, Even a) :
    (s.map (· / 2)).sum = s.sum / 2 := by
  have h1 : (Multiset.map (fun i ↦ 2 * i) (s.map (· / 2))).sum =
      2 * (Multiset.map (fun i ↦ i) (s.map (· / 2))).sum := Multiset.sum_map_mul_left
  rw [Multiset.map_id', map_two_mul_div_two_of_even h] at h1
  omega

private theorem map_div_two_map_two_mul (q : Multiset ℕ) :
    (q.map (2 * ·)).map (· / 2) = q := by
  rw [Multiset.map_map]; conv_rhs => rw [← Multiset.map_id q]
  refine Multiset.map_congr rfl fun _ _ ↦ ?_; dsimp; omega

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
  have hd := h d
  rwa [nhds_discrete, Filter.tendsto_pure] at hd

private theorem eq_ringInverse_of_mul_eq_one {R : Type*} [CommRing R] {a b : R⟦X⟧}
    (h : a * b = 1) : Ring.inverse b = a := by
  have hb : IsUnit b := .of_mul_eq_one_right a h
  calc Ring.inverse b = (a * b) * Ring.inverse b := by rw [h, one_mul]
    _ = a * (b * Ring.inverse b) := mul_assoc a b _
    _ = a := by rw [Ring.mul_inverse_cancel b hb, mul_one]

private theorem ringInverse_eq_inv_of_mul_eq_one {K : Type*} [Field K] {a b : K⟦X⟧}
    (h : a * b = 1) : Ring.inverse b = b⁻¹ := by
  have h0 : b.constantCoeff ≠ 0 := fun hc ↦ by
    have h1 := congrArg PowerSeries.constantCoeff h
    simp [hc] at h1
  rw [eq_ringInverse_of_mul_eq_one (R := K) h]
  calc a = a * (b * b⁻¹) := by rw [PowerSeries.mul_inv_cancel b h0, mul_one]
    _ = (a * b) * b⁻¹ := (mul_assoc a b _).symm
    _ = b⁻¹ := by rw [h, one_mul]

private theorem tsum_X_pow_eq_ringInverse {R : Type*} [CommRing R] [TopologicalSpace R]
    [T2Space R] [IsTopologicalRing R] {m : ℕ} (hm : m ≠ 0) :
    (∑' j : ℕ, (PowerSeries.X : R⟦X⟧) ^ (m * j)) =
      Ring.inverse (1 - PowerSeries.X ^ m : R⟦X⟧) := by
  symm
  refine eq_ringInverse_of_mul_eq_one (R := R) ?_
  simp_rw [pow_mul]
  exact PowerSeries.WithPiTopology.tsum_pow_mul_one_sub_of_constantCoeff_eq_zero (by simp [hm])

/-! ### Restricted and Length-Parity Partition Sets and Counts -/

/-- The finite set $P_e(n)$ of partitions of `n` consisting only of even parts. -/
def evens (n : ℕ) : Finset (Nat.Partition n) :=
  Nat.Partition.restricted n Even

/-- Definitional unfolding of `evens`. -/
theorem evens_def (n : ℕ) : evens n = Nat.Partition.restricted n Even := rfl

/-- A partition `p` belongs to `evens n` if and only if all of its parts are even. -/
@[simp, grind =]
theorem mem_evens {n : ℕ} {p : Nat.Partition n} :
    p ∈ evens n ↔ ∀ a ∈ p.parts, Even a := by
  simp [evens_def, Nat.Partition.restricted]

/-- At `n = 0`, `evens 0` consists solely of the empty partition. -/
@[simp]
theorem evens_zero : evens 0 = {default} := by
  ext p
  simp [Subsingleton.elim p default]

/-- The finite set $Q_e(n)$ of partitions of `n` into distinct even parts. -/
def evenDistincts (n : ℕ) : Finset (Nat.Partition n) :=
  evens n ∩ Nat.Partition.distincts n

/-- Definitional unfolding of `evenDistincts`. -/
theorem evenDistincts_def (n : ℕ) :
    evenDistincts n = evens n ∩ Nat.Partition.distincts n := rfl

/-- A partition `p` belongs to `evenDistincts n` if and only if all of its parts are even and
distinct. -/
@[simp, grind =]
theorem mem_evenDistincts {n : ℕ} {p : Nat.Partition n} :
    p ∈ evenDistincts n ↔ (∀ a ∈ p.parts, Even a) ∧ p.parts.Nodup := by
  simp [evenDistincts_def, Nat.Partition.distincts]

/-- At `n = 0`, `evenDistincts 0` consists solely of the empty partition. -/
@[simp]
theorem evenDistincts_zero : evenDistincts 0 = {default} := by
  ext p
  simp [Subsingleton.elim p default]

/-- The finite set $P^e(n)$ of partitions of `n` having an even number of parts. -/
def evenLengthPartitions (n : ℕ) : Finset (Nat.Partition n) :=
  Finset.univ.filter fun p ↦ Even p.parts.card

/-- Definitional unfolding of `evenLengthPartitions`. -/
theorem evenLengthPartitions_def (n : ℕ) :
    evenLengthPartitions n = Finset.univ.filter fun p ↦ Even p.parts.card := rfl

/-- Membership characterization for `evenLengthPartitions`. -/
@[simp, grind =]
theorem mem_evenLengthPartitions {n : ℕ} {p : Nat.Partition n} :
    p ∈ evenLengthPartitions n ↔ Even p.parts.card := by
  simp [evenLengthPartitions_def]

/-- The finite set $P^o(n)$ of partitions of `n` having an odd number of parts. -/
def oddLengthPartitions (n : ℕ) : Finset (Nat.Partition n) :=
  Finset.univ.filter fun p ↦ Odd p.parts.card

/-- Definitional unfolding of `oddLengthPartitions`. -/
theorem oddLengthPartitions_def (n : ℕ) :
    oddLengthPartitions n = Finset.univ.filter fun p ↦ Odd p.parts.card := rfl

/-- Membership characterization for `oddLengthPartitions`. -/
@[simp, grind =]
theorem mem_oddLengthPartitions {n : ℕ} {p : Nat.Partition n} :
    p ∈ oddLengthPartitions n ↔ Odd p.parts.card := by
  simp [oddLengthPartitions_def]

/-- The finite set $Q^e(n)$ of distinct-part partitions of `n` with even length. -/
def evenLengthDistincts (n : ℕ) : Finset (Nat.Partition n) :=
  (Nat.Partition.distincts n).filter fun p ↦ Even p.parts.card

/-- Definitional unfolding of `evenLengthDistincts`. -/
theorem evenLengthDistincts_def (n : ℕ) :
    evenLengthDistincts n = (Nat.Partition.distincts n).filter fun p ↦ Even p.parts.card := rfl

/-- Membership characterization for `evenLengthDistincts`. -/
@[simp, grind =]
theorem mem_evenLengthDistincts {n : ℕ} {p : Nat.Partition n} :
    p ∈ evenLengthDistincts n ↔ p ∈ Nat.Partition.distincts n ∧ Even p.parts.card :=
  Finset.mem_filter

/-- The finite set $Q^o(n)$ of distinct-part partitions of `n` with odd length. -/
def oddLengthDistincts (n : ℕ) : Finset (Nat.Partition n) :=
  (Nat.Partition.distincts n).filter fun p ↦ Odd p.parts.card

/-- Definitional unfolding of `oddLengthDistincts`. -/
theorem oddLengthDistincts_def (n : ℕ) :
    oddLengthDistincts n = (Nat.Partition.distincts n).filter fun p ↦ Odd p.parts.card := rfl

/-- Membership characterization for `oddLengthDistincts`. -/
@[simp, grind =]
theorem mem_oddLengthDistincts {n : ℕ} {p : Nat.Partition n} :
    p ∈ oddLengthDistincts n ↔ p ∈ Nat.Partition.distincts n ∧ Odd p.parts.card :=
  Finset.mem_filter

/-- The number $q^e(n)$ of partitions of `n` into an even number of distinct parts. -/
def qeCount (n : ℕ) : ℕ :=
  (evenLengthDistincts n).card

/-- Definitional unfolding of `qeCount`. -/
theorem qeCount_def (n : ℕ) : qeCount n = (evenLengthDistincts n).card := rfl

/-- The number $q^o(n)$ of partitions of `n` into an odd number of distinct parts. -/
def qoCount (n : ℕ) : ℕ :=
  (oddLengthDistincts n).card

/-- Definitional unfolding of `qoCount`. -/
theorem qoCount_def (n : ℕ) : qoCount n = (oddLengthDistincts n).card := rfl

/-- Even-length and odd-length distinct-part partitions of `n` are disjoint. -/
theorem disjoint_evenLengthDistincts_oddLengthDistincts (n : ℕ) :
    Disjoint (evenLengthDistincts n) (oddLengthDistincts n) :=
  Finset.disjoint_left.mpr fun _ h1 h2 ↦
    (Nat.not_odd_iff_even.mpr (mem_evenLengthDistincts.mp h1).2)
      (mem_oddLengthDistincts.mp h2).2

/-- Every distinct-part partition of `n` has either even or odd length. -/
theorem union_evenLengthDistincts_oddLengthDistincts (n : ℕ) :
    evenLengthDistincts n ∪ oddLengthDistincts n = Nat.Partition.distincts n := by
  ext p
  simp [← and_or_left, Nat.even_or_odd]

/-- Decomposition $q^e(n) + q^o(n) = q(n)$ of distinct-part partition counts by length parity. -/
theorem qeCount_add_qoCount (n : ℕ) :
    qeCount n + qoCount n = (Nat.Partition.distincts n).card := by
  rw [qeCount_def, qoCount_def,
    ← Finset.card_union_of_disjoint (disjoint_evenLengthDistincts_oddLengthDistincts n),
    union_evenLengthDistincts_oddLengthDistincts]

/-- The finite set $P_o^e(n)$ of odd-part partitions of `n` with even length. -/
def evenLengthOdds (n : ℕ) : Finset (Nat.Partition n) :=
  (Nat.Partition.odds n).filter fun p ↦ Even p.parts.card

/-- Definitional unfolding of `evenLengthOdds`. -/
theorem evenLengthOdds_def (n : ℕ) :
    evenLengthOdds n = (Nat.Partition.odds n).filter fun p ↦ Even p.parts.card := rfl

/-- Membership characterization for `evenLengthOdds`. -/
@[simp, grind =]
theorem mem_evenLengthOdds {n : ℕ} {p : Nat.Partition n} :
    p ∈ evenLengthOdds n ↔ p ∈ Nat.Partition.odds n ∧ Even p.parts.card :=
  Finset.mem_filter

/-- The finite set $P_o^o(n)$ of odd-part partitions of `n` with odd length. -/
def oddLengthOdds (n : ℕ) : Finset (Nat.Partition n) :=
  (Nat.Partition.odds n).filter fun p ↦ Odd p.parts.card

/-- Definitional unfolding of `oddLengthOdds`. -/
theorem oddLengthOdds_def (n : ℕ) :
    oddLengthOdds n = (Nat.Partition.odds n).filter fun p ↦ Odd p.parts.card := rfl

/-- Membership characterization for `oddLengthOdds`. -/
@[simp, grind =]
theorem mem_oddLengthOdds {n : ℕ} {p : Nat.Partition n} :
    p ∈ oddLengthOdds n ↔ p ∈ Nat.Partition.odds n ∧ Odd p.parts.card :=
  Finset.mem_filter

/-- For a partition `p` of `n` into odd parts, its length is even if and only if `n` is even. -/
theorem even_card_parts_iff_of_mem_odds {n : ℕ} {p : Nat.Partition n}
    (hp : p ∈ Nat.Partition.odds n) : Even p.parts.card ↔ Even n := by
  have hodd : ∀ a ∈ p.parts, ¬ Even a := by
    simpa [Nat.Partition.odds, Nat.Partition.restricted] using hp
  have hmod := sum_mod_two_eq_card_mod_two_of_forall_not_even hodd
  rw [p.parts_sum] at hmod
  rw [Nat.even_iff, Nat.even_iff]
  omega

/-- For a partition `p` of `n` into odd parts, its length is odd if and only if `n` is odd. -/
theorem odd_card_parts_iff_of_mem_odds {n : ℕ} {p : Nat.Partition n}
    (hp : p ∈ Nat.Partition.odds n) : Odd p.parts.card ↔ Odd n := by
  rw [← Nat.not_even_iff_odd, ← Nat.not_even_iff_odd, even_card_parts_iff_of_mem_odds hp]

/-- When `n` is even, every odd-part partition of `n` has even length. -/
theorem evenLengthOdds_eq_odds_of_even {n : ℕ} (hn : Even n) :
    evenLengthOdds n = Nat.Partition.odds n := by
  ext p
  simp only [mem_evenLengthOdds, and_iff_left_iff_imp]
  exact fun hp ↦ (even_card_parts_iff_of_mem_odds hp).mpr hn

/-- When `n` is odd, no odd-part partition of `n` has even length. -/
theorem evenLengthOdds_eq_empty_of_odd {n : ℕ} (hn : Odd n) :
    evenLengthOdds n = ∅ := by
  ext p
  simp only [mem_evenLengthOdds, Finset.notMem_empty, iff_false, not_and]
  exact fun hp he ↦ (Nat.not_even_iff_odd.mpr hn) ((even_card_parts_iff_of_mem_odds hp).mp he)

/-- When `n` is odd, every odd-part partition of `n` has odd length. -/
theorem oddLengthOdds_eq_odds_of_odd {n : ℕ} (hn : Odd n) :
    oddLengthOdds n = Nat.Partition.odds n := by
  ext p
  simp only [mem_oddLengthOdds, and_iff_left_iff_imp]
  exact fun hp ↦ (odd_card_parts_iff_of_mem_odds hp).mpr hn

/-- When `n` is even, no odd-part partition of `n` has odd length. -/
theorem oddLengthOdds_eq_empty_of_even {n : ℕ} (hn : Even n) :
    oddLengthOdds n = ∅ := by
  ext p
  simp only [mem_oddLengthOdds, Finset.notMem_empty, iff_false, not_and]
  exact fun hp ho ↦ (Nat.not_odd_iff_even.mpr hn) ((odd_card_parts_iff_of_mem_odds hp).mp ho)

/-! ### Worked Examples at $n = 4$ -/

private theorem card_filter_four_eq {P : Nat.Partition 4 → Prop} [DecidablePred P]
    {Q : List ℕ → Prop} [DecidablePred Q]
    (hPQ : ∀ p : Nat.Partition 4, P p ↔ Q (p.parts.sort (· ≥ ·))) :
    (Finset.univ.filter P).card =
      (({[4], [3, 1], [2, 2], [2, 1, 1], [1, 1, 1, 1]} : Finset (List ℕ)).filter Q).card := by
  rw [← Finset.card_image_of_injective _ (Nat.Partition.sort_parts_injective (n := 4))]
  congr 1
  ext w
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨p, hp, rfl⟩
    refine ⟨?_, (hPQ p).mp hp⟩
    rw [← image_sort_parts_four]
    exact Finset.mem_image_of_mem _ (Finset.mem_univ p)
  · rintro ⟨hw, hQw⟩
    rw [← image_sort_parts_four, Finset.mem_image] at hw
    obtain ⟨p, _, hp⟩ := hw
    exact ⟨p, (hPQ p).mpr (hp ▸ hQw), hp⟩

/-- Exact evaluation $p(4) = 5$. -/
theorem card_partition_four : Fintype.card (Nat.Partition 4) = 5 := by
  rw [← Finset.card_univ,
    ← Finset.card_image_of_injective Finset.univ (Nat.Partition.sort_parts_injective (n := 4)),
    image_sort_parts_four]
  decide

/-- Exact evaluation $q(4) = 2$. -/
theorem card_distincts_four : (Nat.Partition.distincts 4).card = 2 := by
  rw [Nat.Partition.distincts, card_filter_four_eq (Q := List.Nodup) fun p ↦ by
    rw [← Multiset.coe_nodup, Multiset.sort_eq]]
  decide

/-- Exact evaluation $|P^e(4)| = 3$. -/
theorem card_evenLengthPartitions_four : (evenLengthPartitions 4).card = 3 := by
  rw [evenLengthPartitions_def,
    card_filter_four_eq (Q := fun l ↦ Even l.length) fun p ↦ by simp [Multiset.length_sort]]
  decide

/-- Exact evaluation $p_o(4) = 2$. -/
theorem card_odds_four : (Nat.Partition.odds 4).card = 2 := by
  rw [Nat.Partition.odds, Nat.Partition.restricted,
    card_filter_four_eq (Q := fun l ↦ ∀ a ∈ l, ¬ Even a) fun p ↦ by simp [Multiset.mem_sort]]
  decide

/-- Exact evaluation $q^o(4) = 1$. -/
theorem qoCount_four : qoCount 4 = 1 := by
  have heq : oddLengthDistincts 4 =
      Finset.univ.filter fun p : Nat.Partition 4 ↦ p.parts.Nodup ∧ Odd p.parts.card := by
    ext p; simp [Nat.Partition.distincts]
  rw [qoCount_def, heq,
    card_filter_four_eq (Q := fun l ↦ l.Nodup ∧ Odd l.length) fun p ↦ by
      rw [← Multiset.coe_nodup, Multiset.sort_eq, Multiset.length_sort]]
  decide

/-- Exact evaluation $\overline{p}(4) = 14$. -/
theorem overpartitionCount_four : Nat.Partition.overpartitionCount 4 = 14 := by
  have hsum :
      ∑ p : Nat.Partition 4, 2 ^ p.parts.toFinset.card =
        ∑ w ∈ (Finset.univ : Finset (Nat.Partition 4)).image (fun p ↦ p.parts.sort (· ≥ ·)),
          2 ^ w.toFinset.card := by
    rw [Finset.sum_image fun a _ b _ h ↦ Nat.Partition.sort_parts_injective h]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    have hfin : p.parts.toFinset = (p.parts.sort (· ≥ ·)).toFinset := by
      ext a; simp [Multiset.mem_sort]
    rw [hfin]
  rw [Nat.Partition.overpartitionCount_eq_sum_two_pow, hsum, image_sort_parts_four]
  decide

/-! ### Even-Part Overpartitions $D_2(n)$, $d_2(n)$, $D_2^e(n)$, and $D_2^o(n)$ -/

/-- A pair `(p, S)` is an overpartition of `n` wherein only even parts may be overlined if
`S ⊆ p.parts.toFinset` and every `a ∈ S` is even. -/
def IsEvenOverpartition {n : ℕ} (p : Nat.Partition n) (S : Finset ℕ) : Prop :=
  S ⊆ p.parts.toFinset ∧ ∀ a ∈ S, Even a

/-- Definitional unfolding of `IsEvenOverpartition`. -/
theorem IsEvenOverpartition_def {n : ℕ} (p : Nat.Partition n) (S : Finset ℕ) :
    IsEvenOverpartition p S ↔ S ⊆ p.parts.toFinset ∧ ∀ a ∈ S, Even a := Iff.rfl

/-- Characterization of `IsEvenOverpartition`. -/
@[simp, grind =]
theorem isEvenOverpartition_iff {n : ℕ} {p : Nat.Partition n} {S : Finset ℕ} :
    IsEvenOverpartition p S ↔ S ⊆ p.parts.toFinset ∧ ∀ a ∈ S, Even a := Iff.rfl

/-- Decidability of `IsEvenOverpartition`. -/
instance instDecidableIsEvenOverpartition {n : ℕ} (p : Nat.Partition n) (S : Finset ℕ) :
    Decidable (IsEvenOverpartition p S) :=
  inferInstanceAs (Decidable (S ⊆ p.parts.toFinset ∧ ∀ a ∈ S, Even a))

/-- Every even-part overpartition is an overpartition. -/
theorem IsEvenOverpartition.isOverpartition {n : ℕ} {p : Nat.Partition n} {S : Finset ℕ}
    (h : IsEvenOverpartition p S) : Nat.Partition.IsOverpartition p S :=
  h.1

/-- The finite set $D_2(n)$ of overpartitions of `n` wherein only even parts may be overlined. -/
def evenOverpartitions (n : ℕ) : Finset (Nat.Partition n × Finset ℕ) :=
  ((Finset.univ : Finset (Nat.Partition n)).sigma
    fun p ↦ (p.parts.toFinset.filter Even).powerset).map
      ⟨fun x ↦ (x.1, x.2), fun ⟨_, _⟩ ⟨_, _⟩ h ↦ by obtain ⟨rfl, rfl⟩ := Prod.mk.inj h; rfl⟩

/-- Definitional unfolding of `evenOverpartitions`. -/
theorem evenOverpartitions_def (n : ℕ) :
    evenOverpartitions n =
      ((Finset.univ : Finset (Nat.Partition n)).sigma
        fun p ↦ (p.parts.toFinset.filter Even).powerset).map
          ⟨fun x ↦ (x.1, x.2),
            fun ⟨_, _⟩ ⟨_, _⟩ h ↦ by obtain ⟨rfl, rfl⟩ := Prod.mk.inj h; rfl⟩ :=
  rfl

/-- Membership characterization for `evenOverpartitions`. -/
@[simp, grind =]
theorem mem_evenOverpartitions {n : ℕ} {x : Nat.Partition n × Finset ℕ} :
    x ∈ evenOverpartitions n ↔ IsEvenOverpartition x.1 x.2 := by
  rw [evenOverpartitions_def, Finset.mem_map]
  constructor
  · rintro ⟨⟨p, S⟩, hmem, rfl⟩
    simp only [Finset.mem_sigma, Finset.mem_univ, true_and, Finset.mem_powerset,
      Finset.subset_iff, Finset.mem_filter] at hmem
    exact ⟨fun a ha ↦ (hmem ha).1, fun a ha ↦ (hmem ha).2⟩
  · intro hx
    refine ⟨⟨x.1, x.2⟩, ?_, rfl⟩
    simp only [Finset.mem_sigma, Finset.mem_univ, true_and, Finset.mem_powerset,
      Finset.subset_iff, Finset.mem_filter]
    exact fun a ha ↦ ⟨hx.1 ha, hx.2 a ha⟩

/-- `evenOverpartitions n` is a subset of `Nat.Partition.overpartitions n`. -/
theorem evenOverpartitions_subset_overpartitions (n : ℕ) :
    evenOverpartitions n ⊆ Nat.Partition.overpartitions n := fun _ hx ↦
  Nat.Partition.mem_overpartitions.mpr (mem_evenOverpartitions.mp hx).isOverpartition

/-- The counting function $d_2(n) = |D_2(n)|$ of overpartitions of `n` wherein only even parts may
be overlined. -/
def evenOverpartitionCount (n : ℕ) : ℕ :=
  (evenOverpartitions n).card

/-- Definitional unfolding of `evenOverpartitionCount`. -/
theorem evenOverpartitionCount_def (n : ℕ) :
    evenOverpartitionCount n = (evenOverpartitions n).card := rfl

/-- Fiberwise formula expressing $d_2(n)$ as the sum over `p : Nat.Partition n` of `2` raised to
the number of distinct even part sizes of `p`. -/
theorem evenOverpartitionCount_eq_sum_two_pow_even (n : ℕ) :
    evenOverpartitionCount n =
      ∑ p : Nat.Partition n, 2 ^ (p.parts.toFinset.filter Even).card := by
  rw [evenOverpartitionCount_def, evenOverpartitions_def, Finset.card_map, Finset.card_sigma]
  exact Finset.sum_congr rfl fun p _ ↦ Finset.card_powerset _

private theorem sum_two_pow_even_eq_sum_image_sort (n : ℕ) :
    ∑ p : Nat.Partition n, 2 ^ (p.parts.toFinset.filter Even).card =
      ∑ w ∈ (Finset.univ : Finset (Nat.Partition n)).image (fun p ↦ p.parts.sort (· ≥ ·)),
        2 ^ (w.toFinset.filter Even).card := by
  rw [Finset.sum_image fun a _ b _ h ↦ Nat.Partition.sort_parts_injective h]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  have hfin : p.parts.toFinset = (p.parts.sort (· ≥ ·)).toFinset := by
    ext a; simp [Multiset.mem_sort]
  rw [hfin]

/-- Exact evaluation $d_2(0) = 1$. -/
@[simp]
theorem evenOverpartitionCount_zero : evenOverpartitionCount 0 = 1 := by
  rw [evenOverpartitionCount_eq_sum_two_pow_even]
  simp

/-- Exact evaluation $d_2(1) = 1$. -/
@[simp]
theorem evenOverpartitionCount_one : evenOverpartitionCount 1 = 1 := by
  rw [evenOverpartitionCount_eq_sum_two_pow_even]
  simp

/-- Exact evaluation $d_2(2) = 3$. -/
theorem evenOverpartitionCount_two : evenOverpartitionCount 2 = 3 := by
  rw [evenOverpartitionCount_eq_sum_two_pow_even, sum_two_pow_even_eq_sum_image_sort,
    image_sort_parts_two]
  decide

/-- Exact evaluation $d_2(4) = 8$. -/
theorem evenOverpartitionCount_four : evenOverpartitionCount 4 = 8 := by
  rw [evenOverpartitionCount_eq_sum_two_pow_even, sum_two_pow_even_eq_sum_image_sort,
    image_sort_parts_four]
  decide

/-- The subset $D_2^e(n)$ of even-part overpartitions of `n` whose underlying partition has even
length. -/
def evenLenEvenOverpartitions (n : ℕ) : Finset (Nat.Partition n × Finset ℕ) :=
  (evenOverpartitions n).filter fun x ↦ Even x.1.parts.card

/-- Definitional unfolding of `evenLenEvenOverpartitions`. -/
theorem evenLenEvenOverpartitions_def (n : ℕ) :
    evenLenEvenOverpartitions n =
      (evenOverpartitions n).filter fun x ↦ Even x.1.parts.card := rfl

/-- Membership characterization for `evenLenEvenOverpartitions`. -/
@[simp, grind =]
theorem mem_evenLenEvenOverpartitions {n : ℕ} {x : Nat.Partition n × Finset ℕ} :
    x ∈ evenLenEvenOverpartitions n ↔ x ∈ evenOverpartitions n ∧ Even x.1.parts.card :=
  Finset.mem_filter

/-- The subset $D_2^o(n)$ of even-part overpartitions of `n` whose underlying partition has odd
length. -/
def oddLenEvenOverpartitions (n : ℕ) : Finset (Nat.Partition n × Finset ℕ) :=
  (evenOverpartitions n).filter fun x ↦ Odd x.1.parts.card

/-- Definitional unfolding of `oddLenEvenOverpartitions`. -/
theorem oddLenEvenOverpartitions_def (n : ℕ) :
    oddLenEvenOverpartitions n =
      (evenOverpartitions n).filter fun x ↦ Odd x.1.parts.card := rfl

/-- Membership characterization for `oddLenEvenOverpartitions`. -/
@[simp, grind =]
theorem mem_oddLenEvenOverpartitions {n : ℕ} {x : Nat.Partition n × Finset ℕ} :
    x ∈ oddLenEvenOverpartitions n ↔ x ∈ evenOverpartitions n ∧ Odd x.1.parts.card :=
  Finset.mem_filter

/-- The number $d_2^e(n) = |D_2^e(n)|$ of even-length overpartitions in $D_2(n)$. -/
def d2eCount (n : ℕ) : ℕ :=
  (evenLenEvenOverpartitions n).card

/-- Definitional unfolding of `d2eCount`. -/
theorem d2eCount_def (n : ℕ) : d2eCount n = (evenLenEvenOverpartitions n).card := rfl

/-- The number $d_2^o(n) = |D_2^o(n)|$ of odd-length overpartitions in $D_2(n)$. -/
def d2oCount (n : ℕ) : ℕ :=
  (oddLenEvenOverpartitions n).card

/-- Definitional unfolding of `d2oCount`. -/
theorem d2oCount_def (n : ℕ) : d2oCount n = (oddLenEvenOverpartitions n).card := rfl

/-- Even-length and odd-length subsets of $D_2(n)$ are disjoint. -/
theorem disjoint_evenLen_oddLen_evenOverpartitions (n : ℕ) :
    Disjoint (evenLenEvenOverpartitions n) (oddLenEvenOverpartitions n) :=
  Finset.disjoint_left.mpr fun _ h1 h2 ↦
    (Nat.not_odd_iff_even.mpr (mem_evenLenEvenOverpartitions.mp h1).2)
      (mem_oddLenEvenOverpartitions.mp h2).2

/-- $D_2(n)$ is the union of its even-length and odd-length subsets. -/
theorem union_evenLen_oddLen_evenOverpartitions (n : ℕ) :
    evenLenEvenOverpartitions n ∪ oddLenEvenOverpartitions n = evenOverpartitions n := by
  ext x
  simp only [Finset.mem_union, evenLenEvenOverpartitions_def, oddLenEvenOverpartitions_def,
    Finset.mem_filter, ← and_or_left, Nat.even_or_odd, and_true]

/-- Length-parity decomposition $d_2(n) = d_2^e(n) + d_2^o(n)$. -/
theorem evenOverpartitionCount_eq_d2eCount_add_d2oCount (n : ℕ) :
    evenOverpartitionCount n = d2eCount n + d2oCount n := by
  rw [evenOverpartitionCount_def, d2eCount_def, d2oCount_def,
    ← union_evenLen_oddLen_evenOverpartitions,
    Finset.card_union_of_disjoint (disjoint_evenLen_oddLen_evenOverpartitions n)]

/-- At `n = 0`, $d_2^e(0) = 1$. -/
@[simp]
theorem d2eCount_zero : d2eCount 0 = 1 := by
  have heq : evenLenEvenOverpartitions 0 = {(default, ∅)} := by
    ext ⟨p, S⟩
    simp only [mem_evenLenEvenOverpartitions, mem_evenOverpartitions, isEvenOverpartition_iff,
      Subsingleton.elim p default, Nat.Partition.partition_zero_parts, Multiset.toFinset_zero,
      Finset.subset_empty, Multiset.card_zero, Even.zero, and_true, Finset.mem_singleton,
      Prod.mk.injEq, true_and]
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, by simp [h]⟩⟩
  rw [d2eCount_def, heq, Finset.card_singleton]

/-- At `n = 0`, $d_2^o(0) = 0$. -/
@[simp]
theorem d2oCount_zero : d2oCount 0 = 0 := by
  have heq : oddLenEvenOverpartitions 0 = ∅ := by
    ext ⟨p, S⟩
    simp [Subsingleton.elim p default]
  rw [d2oCount_def, heq, Finset.card_empty]

private theorem sigma_sub_right_ext {α : Type*} {f g : α → ℕ}
    {P : ∀ a, Nat.Partition (g a) → Prop}
    {x y : Σ a : α, Nat.Partition (f a) × {q : Nat.Partition (g a) // P a q}}
    (h1 : x.1 = y.1) (h2 : x.2.1.parts = y.2.1.parts) (h3 : x.2.2.1.parts = y.2.2.1.parts) :
    x = y := by
  obtain ⟨a₁, p₁, ⟨q₁, _⟩⟩ := x
  obtain ⟨a₂, p₂, ⟨q₂, _⟩⟩ := y
  dsimp at h1 h2 h3
  subst h1
  exact congrArg (Sigma.mk a₁)
    (Prod.ext (Nat.Partition.ext h2) (Subtype.ext (Nat.Partition.ext h3)))

/-- Canonical bipartition equivalence identifying an overpartition `(p, S)` in
`evenOverpartitions n` with a pair `(μ, ν)` where `μ : Nat.Partition m` consists of the
nonoverlined parts `p.parts - S.val` and `ν ∈ evenDistincts (n - m)` consists of the overlined
even parts `S.val`. -/
def evenOverpartitionsEquiv (n : ℕ) :
    {x // x ∈ evenOverpartitions n} ≃
      Σ m : Fin (n + 1), Nat.Partition m.1 × {ν // ν ∈ evenDistincts (n - m.1)} where
  toFun x :=
    let m : Fin (n + 1) :=
      ⟨(x.1.1.parts - x.1.2.val).sum, by
        have hx := mem_evenOverpartitions.mp x.2
        have hadd := sum_sub_add_of_le (val_le_parts_of_subset hx.1)
        have := x.1.1.parts_sum
        omega⟩
    let μ : Nat.Partition m.1 :=
      ⟨x.1.1.parts - x.1.2.val,
        by intro _ hi
           exact x.1.1.parts_pos (Multiset.mem_of_le (Multiset.sub_le_self _ _) hi),
        rfl⟩
    let ν : Nat.Partition (n - m.1) :=
      ⟨x.1.2.val,
        by intro _ hi
           have hx := mem_evenOverpartitions.mp x.2
           exact x.1.1.parts_pos (Multiset.mem_toFinset.mp (hx.1 hi)),
        by change x.1.2.val.sum = n - (x.1.1.parts - x.1.2.val).sum
           have hx := mem_evenOverpartitions.mp x.2
           have hadd := sum_sub_add_of_le (val_le_parts_of_subset hx.1)
           have := x.1.1.parts_sum
           omega⟩
    ⟨m, μ, ⟨ν, by
      have hx := mem_evenOverpartitions.mp x.2
      exact mem_evenDistincts.mpr ⟨hx.2, x.1.2.nodup⟩⟩⟩
  invFun y :=
    let p : Nat.Partition n :=
      ⟨y.2.1.parts + y.2.2.1.parts,
        by intro _ hi
           exact (Multiset.mem_add.mp hi).elim y.2.1.parts_pos y.2.2.1.parts_pos,
        by have hm : y.1.1 ≤ n := Nat.lt_succ_iff.mp y.1.2
           rw [Multiset.sum_add, y.2.1.parts_sum, y.2.2.1.parts_sum, Nat.add_sub_of_le hm]⟩
    ⟨(p, y.2.2.1.parts.toFinset), by
      refine mem_evenOverpartitions.mpr ⟨fun a ha ↦ ?_, fun a ha ↦ ?_⟩
      · exact Multiset.mem_toFinset.mpr
          (Multiset.mem_add.mpr (Or.inr (Multiset.mem_toFinset.mp ha)))
      · exact (mem_evenDistincts.mp y.2.2.2).1 a (Multiset.mem_toFinset.mp ha)⟩
  left_inv x := by
    obtain ⟨⟨p, S⟩, hx⟩ := x
    have hle := val_le_parts_of_subset (mem_evenOverpartitions.mp hx).1
    refine Subtype.ext (Prod.ext (Nat.Partition.ext ?_) ?_)
    · dsimp; exact Multiset.sub_add_cancel hle
    · dsimp; ext a; simp
  right_inv y := by
    obtain ⟨m, μ, ⟨ν, hν⟩⟩ := y
    have hdedup : ν.parts.dedup = ν.parts :=
      Multiset.dedup_eq_self.mpr (mem_evenDistincts.mp hν).2
    refine sigma_sub_right_ext (Fin.ext ?_) ?_ ?_
    · dsimp; rw [hdedup, add_tsub_cancel_right, μ.parts_sum]
    · dsimp; rw [hdedup, add_tsub_cancel_right]
    · dsimp; exact hdedup

/-- The weight index of `evenOverpartitionsEquiv n x` is `(x.1.1.parts - x.1.2.val).sum`. -/
@[simp]
theorem evenOverpartitionsEquiv_apply_fst_val (n : ℕ) (x : {x // x ∈ evenOverpartitions n}) :
    (evenOverpartitionsEquiv n x).1.1 = (x.1.1.parts - x.1.2.val).sum := rfl

/-- The nonoverlined subpartition `μ` in `evenOverpartitionsEquiv n x` has parts
`x.1.1.parts - x.1.2.val`. -/
@[simp]
theorem evenOverpartitionsEquiv_apply_snd_fst_parts (n : ℕ)
    (x : {x // x ∈ evenOverpartitions n}) :
    (evenOverpartitionsEquiv n x).2.1.parts = x.1.1.parts - x.1.2.val := rfl

/-- The overlined subpartition `ν` in `evenOverpartitionsEquiv n x` has parts `x.1.2.val`. -/
@[simp]
theorem evenOverpartitionsEquiv_apply_snd_snd_parts (n : ℕ)
    (x : {x // x ∈ evenOverpartitions n}) :
    (evenOverpartitionsEquiv n x).2.2.1.parts = x.1.2.val := rfl

/-- Reassembling a bipartition `(μ, ν)` via `(evenOverpartitionsEquiv n).symm` adds the multisets of
parts `μ.parts + ν.parts`. -/
@[simp]
theorem evenOverpartitionsEquiv_symm_apply_fst_parts (n : ℕ)
    (y : Σ m : Fin (n + 1), Nat.Partition m.1 × {ν // ν ∈ evenDistincts (n - m.1)}) :
    ((evenOverpartitionsEquiv n).symm y).1.1.parts = y.2.1.parts + y.2.2.1.parts := rfl

/-- Reassembling a bipartition `(μ, ν)` via `(evenOverpartitionsEquiv n).symm` takes
`ν.parts.toFinset` as the set of overlined part sizes. -/
@[simp]
theorem evenOverpartitionsEquiv_symm_apply_snd (n : ℕ)
    (y : Σ m : Fin (n + 1), Nat.Partition m.1 × {ν // ν ∈ evenDistincts (n - m.1)}) :
    ((evenOverpartitionsEquiv n).symm y).1.2 = y.2.2.1.parts.toFinset := rfl

/-- Length additivity under `evenOverpartitionsEquiv`: the length of an overpartition in $D_2(n)$
equals the sum of the lengths of its nonoverlined and overlined subpartitions. -/
theorem card_parts_eq_add_of_evenOverpartitionsEquiv {n : ℕ}
    (x : {x // x ∈ evenOverpartitions n}) :
    x.1.1.parts.card =
      (evenOverpartitionsEquiv n x).2.1.parts.card +
        (evenOverpartitionsEquiv n x).2.2.1.parts.card := by
  rw [evenOverpartitionsEquiv_apply_snd_fst_parts, evenOverpartitionsEquiv_apply_snd_snd_parts,
    ← Multiset.card_add, Multiset.sub_add_cancel
      (val_le_parts_of_subset (mem_evenOverpartitions.mp x.2).1)]

/-- Antidiagonal Cauchy convolution formula $d_2(n) = \sum_{a + b = n} p(a) q_e(b)$. -/
theorem evenOverpartitionCount_eq_sum_antidiagonal (n : ℕ) :
    evenOverpartitionCount n =
      ∑ ab ∈ Finset.antidiagonal n,
        Fintype.card (Nat.Partition ab.1) * (evenDistincts ab.2).card := by
  rw [evenOverpartitionCount_def, ← Fintype.card_coe,
    Fintype.card_congr (evenOverpartitionsEquiv n), Fintype.card_sigma]
  simp only [Fintype.card_prod, Fintype.card_coe]
  rw [Fin.sum_univ_eq_sum_range
    (fun m ↦ Fintype.card (Nat.Partition m) * (evenDistincts (n - m)).card) (n + 1),
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun a b ↦ Fintype.card (Nat.Partition a) * (evenDistincts b).card)]

/-! ### Generating Series, Infinite Product, and Colored-Partition Interpretation -/

private def evenDistinctsHalvingEquiv {m : ℕ} (hm : Even m) :
    {p // p ∈ evenDistincts m} ≃ {q // q ∈ Nat.Partition.distincts (m / 2)} where
  toFun p :=
    have hp := mem_evenDistincts.mp p.2
    ⟨⟨p.1.parts.map (· / 2), fun ha ↦ by
        obtain ⟨b, hb, rfl⟩ := Multiset.mem_map.mp ha
        have hbpos := p.1.parts_pos hb
        obtain ⟨k, rfl⟩ := hp.1 b hb
        omega,
      by rw [sum_map_div_two_of_even hp.1, p.1.parts_sum]⟩,
      by simp only [Nat.Partition.distincts, Finset.mem_filter, Finset.mem_univ, true_and]
         refine Multiset.Nodup.map_on (fun a ha b hb hab ↦ ?_) hp.2
         obtain ⟨k₁, rfl⟩ := hp.1 a ha
         obtain ⟨k₂, rfl⟩ := hp.1 b hb
         omega⟩
  invFun q :=
    have hq : q.1.parts.Nodup := by
      simpa [Nat.Partition.distincts] using q.2
    have hm2 : 2 * (m / 2) = m := by obtain ⟨k, rfl⟩ := hm; omega
    ⟨⟨q.1.parts.map (2 * ·), fun ha ↦ by
        obtain ⟨b, hb, rfl⟩ := Multiset.mem_map.mp ha
        have := q.1.parts_pos hb; omega,
      by have h1 : (Multiset.map (fun i ↦ 2 * i) q.1.parts).sum =
             2 * (Multiset.map (fun i ↦ i) q.1.parts).sum := Multiset.sum_map_mul_left
         rw [Multiset.map_id'] at h1
         rw [h1, q.1.parts_sum, hm2]⟩,
      mem_evenDistincts.mpr
        ⟨fun a ha ↦ by
          obtain ⟨b, _, rfl⟩ := Multiset.mem_map.mp ha
          exact even_two_mul b,
         hq.map fun _ _ h ↦ by omega⟩⟩
  left_inv p := Subtype.ext (Nat.Partition.ext (by
    dsimp; exact map_two_mul_div_two_of_even (mem_evenDistincts.mp p.2).1))
  right_inv q := Subtype.ext (Nat.Partition.ext (by
    dsimp; exact map_div_two_map_two_mul q.1.parts))

/-- Halving parts identifies $q_e(m)$ with $q(m / 2)$ when `m` is even and `0` when `m` is odd. -/
theorem card_evenDistincts (m : ℕ) :
    (evenDistincts m).card = if Even m then (Nat.Partition.distincts (m / 2)).card else 0 := by
  split_ifs with hm
  · rw [← Fintype.card_coe, ← Fintype.card_coe]
    exact Fintype.card_congr (evenDistinctsHalvingEquiv hm)
  · rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro p hp
    have hev := even_sum_of_forall_even (mem_evenDistincts.mp hp).1
    rw [p.parts_sum] at hev
    exact hm hev

/-- Ordinary formal power series generating function $\sum_{n \ge 0} d_2(n) X^n \in R\llbracket X
\rrbracket$ for even-part overpartitions. -/
noncomputable def evenOverpartitionSeries (R : Type*) [Semiring R] : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ (evenOverpartitionCount n : R)

/-- Definitional unfolding of `evenOverpartitionSeries`. -/
theorem evenOverpartitionSeries_def (R : Type*) [Semiring R] :
    evenOverpartitionSeries R = PowerSeries.mk fun n ↦ (evenOverpartitionCount n : R) := rfl

/-- The `n`-th coefficient of `evenOverpartitionSeries R` is `(evenOverpartitionCount n : R)`. -/
@[simp, grind =]
theorem coeff_evenOverpartitionSeries (R : Type*) [Semiring R] (n : ℕ) :
    (evenOverpartitionSeries R).coeff n = (evenOverpartitionCount n : R) :=
  PowerSeries.coeff_mk n _

/-- The constant term of `evenOverpartitionSeries R` is `1`. -/
@[simp]
theorem constantCoeff_evenOverpartitionSeries (R : Type*) [Semiring R] :
    (evenOverpartitionSeries R).constantCoeff = 1 := by
  simp [← PowerSeries.coeff_zero_eq_constantCoeff]

/-- Applying a semiring homomorphism coefficientwise maps `evenOverpartitionSeries R` to
`evenOverpartitionSeries S`. -/
@[simp]
theorem map_evenOverpartitionSeries {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S) :
    PowerSeries.map f (evenOverpartitionSeries R) = evenOverpartitionSeries S :=
  PowerSeries.ext fun _ ↦ by simp

/-- Cauchy factorization of `evenOverpartitionSeries R` into the `2`-expanded distinct-partition
series times the unrestricted partition series. -/
theorem evenOverpartitionSeries_eq_expand_distincts_mul_partition (R : Type*) [CommRing R] :
    evenOverpartitionSeries R =
      PowerSeries.expand 2 (NeZero.ne 2) (Nat.Partition.distinctsSeries R) *
        Nat.Partition.partitionSeries R := by
  rw [mul_comm]
  ext n
  rw [coeff_evenOverpartitionSeries, PowerSeries.coeff_mul,
    evenOverpartitionCount_eq_sum_antidiagonal, Nat.cast_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Nat.cast_mul, Nat.Partition.coeff_partitionSeries, card_evenDistincts,
    PowerSeries.coeff_expand 2 (NeZero.ne 2)]
  congr 1
  split_ifs with h1 h2 h2
  · exact (Nat.Partition.coeff_distinctsSeries R (x.2 / 2)).symm
  · exact absurd (even_iff_two_dvd.mp h1) h2
  · exact absurd (even_iff_two_dvd.mpr h2) h1
  · exact Nat.cast_zero

private theorem hasProd_expand_two_distinctsSeries (R : Type*) [CommRing R] [TopologicalSpace R] :
    HasProd (fun i : ℕ ↦ (1 + PowerSeries.X ^ (2 * (i + 1)) : R⟦X⟧))
      (PowerSeries.expand 2 (NeZero.ne 2) (Nat.Partition.distinctsSeries R)) := by
  refine hasProd_of_eventually_coeff_eq fun d ↦ ?_
  let _ : TopologicalSpace R := ⊥
  have _ : DiscreteTopology R := ⟨rfl⟩
  have hexp : HasProd (fun i : ℕ ↦ (1 + PowerSeries.X ^ (2 * (i + 1)) : R⟦X⟧))
      (PowerSeries.expand 2 (NeZero.ne 2) (Nat.Partition.distinctsSeries R)) :=
    (PowerSeries.hasProd_expand_comp (Nat.Partition.hasProd_distinctsSeries R)
      2 (NeZero.ne 2)).congr_fun fun i ↦ by
        simp [← pow_mul]
  exact eventually_coeff_of_hasProd_discrete hexp d

private theorem hasProd_partitionSeries_ringInverse_discrete (R : Type*) [CommRing R]
    [TopologicalSpace R] [DiscreteTopology R] :
    HasProd (fun i : ℕ ↦ Ring.inverse (1 - PowerSeries.X ^ (i + 1) : R⟦X⟧))
      (Nat.Partition.partitionSeries R) :=
  (Nat.Partition.hasProd_partitionSeries R).congr_fun fun i ↦
    (tsum_X_pow_eq_ringInverse (Nat.succ_ne_zero i)).symm

/-- Infinite product representation
$\prod_{i \ge 1} (1 + X^{2i}) (1 - X^i)^{-1} = \sum_{n \ge 0} d_2(n) X^n$ in
`PowerSeries.WithPiTopology`. -/
theorem hasProd_evenOverpartitionSeries (R : Type*) [CommRing R] [TopologicalSpace R] :
    HasProd
      (fun i : ℕ ↦
        (1 + PowerSeries.X ^ (2 * (i + 1)) : R⟦X⟧) * Ring.inverse (1 - PowerSeries.X ^ (i + 1)))
      (evenOverpartitionSeries R) := by
  refine hasProd_of_eventually_coeff_eq fun d ↦ ?_
  let _ : TopologicalSpace R := ⊥
  have _ : DiscreteTopology R := ⟨rfl⟩
  have hmul := (hasProd_expand_two_distinctsSeries R).mul
    (hasProd_partitionSeries_ringInverse_discrete R)
  rw [← evenOverpartitionSeries_eq_expand_distincts_mul_partition] at hmul
  exact eventually_coeff_of_hasProd_discrete hmul d

/-- Quotient infinite product representation of `evenOverpartitionSeries R` over a Hausdorff
topological commutative ring `R`. -/
theorem evenOverpartitionSeries_eq_tprod (R : Type*) [CommRing R] [TopologicalSpace R]
    [T2Space R] :
    evenOverpartitionSeries R =
      (∏' i : ℕ, (1 + PowerSeries.X ^ (2 * (i + 1)))) *
        Ring.inverse (∏' i : ℕ, (1 - PowerSeries.X ^ (i + 1))) := by
  rw [evenOverpartitionSeries_eq_expand_distincts_mul_partition,
    (hasProd_expand_two_distinctsSeries R).tprod_eq.symm,
    PowerSeries.WithPiTopology.tprod_one_sub_X_pow,
    eq_ringInverse_of_mul_eq_one (Nat.Partition.partitionSeries_mul_pentagonalSeries R)]

/-- Over a topological field `K`, `evenOverpartitionSeries K` is the infinite product of
`(1 + X ^ (2 * (i + 1))) * (1 - X ^ (i + 1))⁻¹`. -/
theorem hasProd_evenOverpartitionSeries_div (K : Type*) [Field K] [TopologicalSpace K] :
    HasProd
      (fun i : ℕ ↦
        (1 + PowerSeries.X ^ (2 * (i + 1)) : K⟦X⟧) * (1 - PowerSeries.X ^ (i + 1))⁻¹)
      (evenOverpartitionSeries K) :=
  (hasProd_evenOverpartitionSeries K).congr_fun fun i ↦ by
    rw [ringInverse_eq_inv_of_mul_eq_one
      (PowerSeries.inv_mul_cancel (1 - PowerSeries.X ^ (i + 1) : K⟦X⟧) (by simp))]

/-- Over a Hausdorff field `K`, `evenOverpartitionSeries K` factors as a quotient of `tprod`s. -/
theorem evenOverpartitionSeries_eq_tprod_inv (K : Type*) [Field K] [TopologicalSpace K]
    [T2Space K] :
    evenOverpartitionSeries K =
      (∏' i : ℕ, (1 + PowerSeries.X ^ (2 * (i + 1)))) *
        (∏' i : ℕ, (1 - PowerSeries.X ^ (i + 1)))⁻¹ := by
  rw [evenOverpartitionSeries_eq_tprod,
    ringInverse_eq_inv_of_mul_eq_one (a := Nat.Partition.partitionSeries K) <| by
      rw [PowerSeries.WithPiTopology.tprod_one_sub_X_pow]
      exact Nat.Partition.partitionSeries_mul_pentagonalSeries K]

/-- The finite set of partitions of `n` whose parts are all congruent to `2` modulo `4`. -/
def twoModFourPartitions (n : ℕ) : Finset (Nat.Partition n) :=
  Nat.Partition.restricted n (fun a ↦ a % 4 = 2)

/-- Definitional unfolding of `twoModFourPartitions`. -/
theorem twoModFourPartitions_def (n : ℕ) :
    twoModFourPartitions n = Nat.Partition.restricted n (fun a ↦ a % 4 = 2) := rfl

/-- Membership characterization for `twoModFourPartitions`. -/
@[simp, grind =]
theorem mem_twoModFourPartitions {n : ℕ} {p : Nat.Partition n} :
    p ∈ twoModFourPartitions n ↔ ∀ a ∈ p.parts, a % 4 = 2 := by
  simp [twoModFourPartitions_def, Nat.Partition.restricted]

private def twoModFourHalvingEquiv {m : ℕ} (hm : Even m) :
    {p // p ∈ twoModFourPartitions m} ≃ {q // q ∈ Nat.Partition.odds (m / 2)} where
  toFun p :=
    have hp : ∀ a ∈ p.1.parts, a % 4 = 2 := mem_twoModFourPartitions.mp p.2
    have hev : ∀ a ∈ p.1.parts, Even a := fun a ha ↦ by
      have h4 := hp a ha; rw [Nat.even_iff]; omega
    ⟨⟨p.1.parts.map (· / 2), fun ha ↦ by
        obtain ⟨b, hb, rfl⟩ := Multiset.mem_map.mp ha
        have h4 := hp b hb; omega,
      by rw [sum_map_div_two_of_even hev, p.1.parts_sum]⟩,
      by simp only [Nat.Partition.odds, Nat.Partition.restricted, Finset.mem_filter,
           Finset.mem_univ, true_and]
         intro a ha
         obtain ⟨b, hb, rfl⟩ := Multiset.mem_map.mp ha
         have h4 := hp b hb
         rw [Nat.even_iff]; omega⟩
  invFun q :=
    have hq : ∀ b ∈ q.1.parts, ¬ Even b := by
      simpa [Nat.Partition.odds, Nat.Partition.restricted] using q.2
    have hm2 : 2 * (m / 2) = m := by obtain ⟨k, rfl⟩ := hm; omega
    ⟨⟨q.1.parts.map (2 * ·), fun ha ↦ by
        obtain ⟨b, hb, rfl⟩ := Multiset.mem_map.mp ha
        have := q.1.parts_pos hb; omega,
      by have h1 : (Multiset.map (fun i ↦ 2 * i) q.1.parts).sum =
             2 * (Multiset.map (fun i ↦ i) q.1.parts).sum := Multiset.sum_map_mul_left
         rw [Multiset.map_id'] at h1
         rw [h1, q.1.parts_sum, hm2]⟩,
      mem_twoModFourPartitions.mpr fun a ha ↦ by
        obtain ⟨b, hb, rfl⟩ := Multiset.mem_map.mp ha
        have hbodd := hq b hb
        rw [Nat.even_iff] at hbodd
        omega⟩
  left_inv p := Subtype.ext (Nat.Partition.ext (by
    dsimp
    refine map_two_mul_div_two_of_even fun a ha ↦ ?_
    have h4 := mem_twoModFourPartitions.mp p.2 a ha
    rw [Nat.even_iff]; omega))
  right_inv q := Subtype.ext (Nat.Partition.ext (by
    dsimp; exact map_div_two_map_two_mul q.1.parts))

/-- Partitions of `m` into parts `≡ 2 (mod 4)` are equinumerous with partitions of `m` into
distinct even parts. -/
theorem card_twoModFourPartitions_eq_card_evenDistincts (m : ℕ) :
    (twoModFourPartitions m).card = (evenDistincts m).card := by
  rw [card_evenDistincts]
  split_ifs with hm
  · rw [← Fintype.card_coe, Fintype.card_congr (twoModFourHalvingEquiv hm), Fintype.card_coe,
      Nat.Partition.card_odds_eq_card_distincts]
  · rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro p hp
    have hev : Even p.parts.sum := even_sum_of_forall_even fun a ha ↦ by
      have h4 := mem_twoModFourPartitions.mp hp a ha
      rw [Nat.even_iff]; omega
    rw [p.parts_sum] at hev
    exact hm hev

/-- Partitions of `n` in which parts congruent to `2` modulo `4` may be colored in a second color,
represented as bipartitions `(μ, ν)` with `μ ∈ P(m)` (first color) and
`ν ∈ twoModFourPartitions (n - m)` (second-color parts `≡ 2 (mod 4)`). -/
def twoModFourColoredPartitions (n : ℕ) :
    Finset (Σ m : Fin (n + 1), Nat.Partition m.1 × Nat.Partition (n - m.1)) :=
  (Finset.univ : Finset (Fin (n + 1))).sigma fun m ↦ Finset.univ ×ˢ twoModFourPartitions (n - m.1)

/-- Definitional unfolding of `twoModFourColoredPartitions`. -/
theorem twoModFourColoredPartitions_def (n : ℕ) :
    twoModFourColoredPartitions n =
      (Finset.univ : Finset (Fin (n + 1))).sigma
        fun m ↦ Finset.univ ×ˢ twoModFourPartitions (n - m.1) :=
  rfl

/-- Membership characterization for `twoModFourColoredPartitions`. -/
@[simp, grind =]
theorem mem_twoModFourColoredPartitions {n : ℕ}
    {x : Σ m : Fin (n + 1), Nat.Partition m.1 × Nat.Partition (n - m.1)} :
    x ∈ twoModFourColoredPartitions n ↔ x.2.2 ∈ twoModFourPartitions (n - x.1.1) := by
  simp [twoModFourColoredPartitions_def]

/-- $d_2(n)$ equals the number of partitions of `n` where parts congruent to `2` modulo `4` are
allowed to be colored in two ways. -/
theorem card_twoModFourColoredPartitions_eq_evenOverpartitionCount (n : ℕ) :
    (twoModFourColoredPartitions n).card = evenOverpartitionCount n := by
  rw [twoModFourColoredPartitions_def, Finset.card_sigma]
  simp only [Finset.card_product, Finset.card_univ,
    card_twoModFourPartitions_eq_card_evenDistincts]
  rw [Fin.sum_univ_eq_sum_range
    (fun m ↦ Fintype.card (Nat.Partition m) * (evenDistincts (n - m)).card) (n + 1),
    ← Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun a b ↦ Fintype.card (Nat.Partition a) * (evenDistincts b).card),
    evenOverpartitionCount_eq_sum_antidiagonal]

/-- Alternative infinite product $\prod_{i \ge 0} (1 - X^{i + 1})^{-1} (1 - X^{4i + 2})^{-1}$ for
`evenOverpartitionSeries R` corresponding to partitions with two-colored `2 (mod 4)` parts. -/
theorem hasProd_evenOverpartitionSeries_colored (R : Type*) [CommRing R] [TopologicalSpace R] :
    HasProd
      (fun i : ℕ ↦
        Ring.inverse (1 - PowerSeries.X ^ (i + 1) : R⟦X⟧) *
          Ring.inverse (1 - PowerSeries.X ^ (4 * i + 2)))
      (evenOverpartitionSeries R) := by
  refine hasProd_of_eventually_coeff_eq fun d ↦ ?_
  let _ : TopologicalSpace R := ⊥
  have _ : DiscreteTopology R := ⟨rfl⟩
  have hexp : HasProd (fun i : ℕ ↦ Ring.inverse (1 - PowerSeries.X ^ (4 * i + 2) : R⟦X⟧))
      (PowerSeries.expand 2 (NeZero.ne 2) (Nat.Partition.distinctsSeries R)) := by
    rw [← Nat.Partition.oddsSeries_eq_distinctsSeries]
    refine (PowerSeries.hasProd_expand_comp (Nat.Partition.hasProd_oddsSeries R)
      2 (NeZero.ne 2)).congr_fun fun i ↦ eq_ringInverse_of_mul_eq_one (R := R) ?_
    have hu : IsUnit (1 - PowerSeries.X ^ (2 * i + 1) : R⟦X⟧) :=
      PowerSeries.isUnit_iff_constantCoeff.mpr (by simp)
    have h1 : PowerSeries.expand 2 (NeZero.ne 2)
        (Ring.inverse (1 - PowerSeries.X ^ (2 * i + 1) : R⟦X⟧) *
          (1 - PowerSeries.X ^ (2 * i + 1))) = 1 := by
      rw [Ring.inverse_mul_cancel _ hu, map_one]
    simpa only [map_mul, map_sub, map_one, map_pow, PowerSeries.expand_X, ← pow_mul,
      show 2 * (2 * i + 1) = 4 * i + 2 by omega] using h1
  have hmul := (hasProd_partitionSeries_ringInverse_discrete R).mul hexp
  rw [mul_comm, ← evenOverpartitionSeries_eq_expand_distincts_mul_partition] at hmul
  exact eventually_coeff_of_hasProd_discrete hmul d

/-! ### Generalized Pentagonal Numbers $\omega_m = m(3m + 1) / 2$ -/

/-- The generalized pentagonal number $\omega_m = m(3m + 1)/2$ for an integer `m`. -/
def omega (m : ℤ) : ℕ :=
  (m * (3 * m + 1) / 2).toNat

/-- Definitional unfolding of `omega`. -/
theorem omega_def (m : ℤ) : omega m = (m * (3 * m + 1) / 2).toNat := rfl

/-- $\omega_m$ coincides with Mathlib's `pentagonal (-m)`. -/
theorem omega_eq_pentagonal_neg (m : ℤ) : omega m = pentagonal (-m) :=
  (pentagonal_neg m).symm

/-- At `m = 0`, $\omega_0 = 0$. -/
@[simp]
theorem omega_zero : omega 0 = 0 := rfl

/-- Integer cast formula `(omega m : ℤ) = m * (3 * m + 1) / 2`. -/
theorem natCast_omega (m : ℤ) : (omega m : ℤ) = m * (3 * m + 1) / 2 := by
  rw [omega_eq_pentagonal_neg, natCast_pentagonal]
  congr 1
  ring

/-- Doubling formula `2 * (omega m : ℤ) = m * (3 * m + 1)`. -/
theorem two_mul_natCast_omega (m : ℤ) : 2 * (omega m : ℤ) = m * (3 * m + 1) := by
  rw [omega_eq_pentagonal_neg, two_mul_natCast_pentagonal_neg]

/-- `omega : ℤ → ℕ` is injective. -/
theorem omega_injective : Function.Injective omega := fun x y h ↦
  neg_inj.mp (pentagonal_injective (by simpa only [omega_eq_pentagonal_neg] using h))

/-- Injectivity characterization `omega x = omega y ↔ x = y`. -/
@[simp]
theorem omega_inj {x y : ℤ} : omega x = omega y ↔ x = y :=
  omega_injective.eq_iff

/-- The range of `omega` equals the range of `pentagonal`. -/
theorem range_omega_eq_range_pentagonal : Set.range omega = Set.range pentagonal := by
  ext n
  simp only [Set.mem_range]
  exact ⟨fun ⟨m, hm⟩ ↦ ⟨-m, (omega_eq_pentagonal_neg m).symm.trans hm⟩,
    fun ⟨k, hk⟩ ↦ ⟨-k, by rw [omega_eq_pentagonal_neg, neg_neg, hk]⟩⟩

/-- For every integer `m`, `m.natAbs ≤ omega m`. -/
theorem natAbs_le_omega (m : ℤ) : m.natAbs ≤ omega m := by
  have h : (-m).natAbs ≤ omega m :=
    natAbs_le_of_pentagonal_le (by rw [← omega_eq_pentagonal_neg])
  rwa [Int.natAbs_neg] at h

/-- Residue-class factorization $\omega_{4k} = (2k)(12k + 1)$. -/
theorem omega_four_mul (k : ℤ) : (omega (4 * k) : ℤ) = (2 * k) * (12 * k + 1) := by
  have h := two_mul_natCast_omega (4 * k)
  linarith

/-- Every generalized pentagonal number of index $4k$ is even. -/
theorem even_omega_four_mul (k : ℤ) : Even (omega (4 * k)) := by
  rw [← Int.even_natCast, omega_four_mul]
  exact ⟨k * (12 * k + 1), by ring⟩

/-- Residue-class factorization $\omega_{4k + 1} = (4k + 1)(6k + 2)$. -/
theorem omega_four_mul_add_one (k : ℤ) : (omega (4 * k + 1) : ℤ) = (4 * k + 1) * (6 * k + 2) := by
  have h := two_mul_natCast_omega (4 * k + 1)
  linarith

/-- Every generalized pentagonal number of index $4k + 1$ is even. -/
theorem even_omega_four_mul_add_one (k : ℤ) : Even (omega (4 * k + 1)) := by
  rw [← Int.even_natCast, omega_four_mul_add_one]
  exact ⟨(4 * k + 1) * (3 * k + 1), by ring⟩

/-- Residue-class factorization $\omega_{4k + 2} = (2k + 1)(12k + 7)$. -/
theorem omega_four_mul_add_two (k : ℤ) :
    (omega (4 * k + 2) : ℤ) = (2 * k + 1) * (12 * k + 7) := by
  have h := two_mul_natCast_omega (4 * k + 2)
  linarith

/-- Every generalized pentagonal number of index $4k + 2$ is odd. -/
theorem odd_omega_four_mul_add_two (k : ℤ) : Odd (omega (4 * k + 2)) := by
  rw [← Int.odd_natCast, omega_four_mul_add_two]
  exact ⟨12 * k ^ 2 + 13 * k + 3, by ring⟩

/-- Residue-class factorization $\omega_{4k + 3} = (4k + 3)(6k + 5)$. -/
theorem omega_four_mul_add_three (k : ℤ) :
    (omega (4 * k + 3) : ℤ) = (4 * k + 3) * (6 * k + 5) := by
  have h := two_mul_natCast_omega (4 * k + 3)
  linarith

/-- Every generalized pentagonal number of index $4k + 3$ is odd. -/
theorem odd_omega_four_mul_add_three (k : ℤ) : Odd (omega (4 * k + 3)) := by
  rw [← Int.odd_natCast, omega_four_mul_add_three]
  exact ⟨12 * k ^ 2 + 19 * k + 7, by ring⟩

/-- Parity characterization: $\omega_m$ is even if and only if $m \equiv 0$ or $1 \pmod{4}$. -/
theorem even_omega_iff (m : ℤ) : Even (omega m) ↔ m % 4 = 0 ∨ m % 4 = 1 := by
  have hdiv : m = 4 * (m / 4) + m % 4 := (Int.mul_ediv_add_emod m 4).symm
  have hmod : m % 4 = 0 ∨ m % 4 = 1 ∨ m % 4 = 2 ∨ m % 4 = 3 := by omega
  rcases hmod with h0 | h1 | h2 | h3
  · rw [h0, add_zero] at hdiv
    simp only [h0, true_or, iff_true]
    rw [hdiv]
    exact even_omega_four_mul (m / 4)
  · rw [h1] at hdiv
    simp only [h1, or_true, iff_true]
    rw [hdiv]
    exact even_omega_four_mul_add_one (m / 4)
  · rw [h2] at hdiv
    have hodd : Odd (omega m) := by rw [hdiv]; exact odd_omega_four_mul_add_two (m / 4)
    rw [← Nat.not_odd_iff_even]
    exact ⟨fun hno ↦ absurd hodd hno, fun h ↦ by omega⟩
  · rw [h3] at hdiv
    have hodd : Odd (omega m) := by rw [hdiv]; exact odd_omega_four_mul_add_three (m / 4)
    rw [← Nat.not_odd_iff_even]
    exact ⟨fun hno ↦ absurd hodd hno, fun h ↦ by omega⟩

/-- Parity characterization: $\omega_m$ is odd if and only if $m \equiv 2$ or $3 \pmod{4}$. -/
theorem odd_omega_iff (m : ℤ) : Odd (omega m) ↔ m % 4 = 2 ∨ m % 4 = 3 := by
  rw [← Nat.not_even_iff_odd, even_omega_iff]
  omega

private theorem mem_Icc_of_eq_omega_four_mul_add {n : ℕ} {k r : ℤ} (hr0 : 0 ≤ r) (hr3 : r ≤ 3)
    (hn : n = omega (4 * k + r)) : k ∈ Finset.Icc (-(n : ℤ) - 1) (n : ℤ) := by
  have hle : (4 * k + r).natAbs ≤ n := hn ▸ natAbs_le_omega (4 * k + r)
  rw [Finset.mem_Icc]
  omega

/-- Constructive decidability of `∃ m : ℤ, n = omega m`. -/
instance instDecidableExistsOmega (n : ℕ) : Decidable (∃ m : ℤ, n = omega m) :=
  decidable_of_iff (∃ m ∈ Finset.Icc (-(n : ℤ)) (n : ℤ), n = omega m) (by
    refine ⟨fun ⟨m, _, hm⟩ ↦ ⟨m, hm⟩, fun ⟨m, hm⟩ ↦ ⟨m, Finset.mem_Icc.mpr ?_, hm⟩⟩
    have := hm ▸ natAbs_le_omega m
    omega)

/-- Constructive decidability of `∃ k : ℤ, n = omega (4 * k) ∨ n = omega (4 * k + 3)`. -/
instance instDecidableExistsOmegaModFourZeroOrThree (n : ℕ) :
    Decidable (∃ k : ℤ, n = omega (4 * k) ∨ n = omega (4 * k + 3)) :=
  decidable_of_iff
    (((Finset.Icc (-(n : ℤ) - 1) (n : ℤ)).filter
      fun k ↦ n = omega (4 * k) ∨ n = omega (4 * k + 3)).Nonempty) (by
      rw [Finset.filter_nonempty_iff]
      refine ⟨fun ⟨k, _, hk⟩ ↦ ⟨k, hk⟩, fun ⟨k, hk⟩ ↦ ⟨k, ?_, hk⟩⟩
      rcases hk with h0 | h3
      · exact mem_Icc_of_eq_omega_four_mul_add (r := 0) (by omega) (by omega) (by simpa using h0)
      · exact mem_Icc_of_eq_omega_four_mul_add (r := 3) (by omega) (by omega) h3)

/-- Constructive decidability of `∃ k : ℤ, n = omega (4 * k + 1) ∨ n = omega (4 * k + 2)`. -/
instance instDecidableExistsOmegaModFourOneOrTwo (n : ℕ) :
    Decidable (∃ k : ℤ, n = omega (4 * k + 1) ∨ n = omega (4 * k + 2)) :=
  decidable_of_iff
    (((Finset.Icc (-(n : ℤ) - 1) (n : ℤ)).filter
      fun k ↦ n = omega (4 * k + 1) ∨ n = omega (4 * k + 2)).Nonempty) (by
      rw [Finset.filter_nonempty_iff]
      refine ⟨fun ⟨k, _, hk⟩ ↦ ⟨k, hk⟩, fun ⟨k, hk⟩ ↦ ⟨k, ?_, hk⟩⟩
      rcases hk with h1 | h2
      · exact mem_Icc_of_eq_omega_four_mul_add (r := 1) (by omega) (by omega) h1
      · exact mem_Icc_of_eq_omega_four_mul_add (r := 2) (by omega) (by omega) h2)

/-- Constructive decidability of `∃ k : ℤ, n = omega (4 * k) ∨ n = omega (4 * k + 1)`. -/
instance instDecidableExistsOmegaModFourZeroOrOne (n : ℕ) :
    Decidable (∃ k : ℤ, n = omega (4 * k) ∨ n = omega (4 * k + 1)) :=
  decidable_of_iff
    (((Finset.Icc (-(n : ℤ) - 1) (n : ℤ)).filter
      fun k ↦ n = omega (4 * k) ∨ n = omega (4 * k + 1)).Nonempty) (by
      rw [Finset.filter_nonempty_iff]
      refine ⟨fun ⟨k, _, hk⟩ ↦ ⟨k, hk⟩, fun ⟨k, hk⟩ ↦ ⟨k, ?_, hk⟩⟩
      rcases hk with h0 | h1
      · exact mem_Icc_of_eq_omega_four_mul_add (r := 0) (by omega) (by omega) (by simpa using h0)
      · exact mem_Icc_of_eq_omega_four_mul_add (r := 1) (by omega) (by omega) h1)

/-- Constructive decidability of `∃ k : ℤ, n = omega (4 * k + 2) ∨ n = omega (4 * k + 3)`. -/
instance instDecidableExistsOmegaModFourTwoOrThree (n : ℕ) :
    Decidable (∃ k : ℤ, n = omega (4 * k + 2) ∨ n = omega (4 * k + 3)) :=
  decidable_of_iff
    (((Finset.Icc (-(n : ℤ) - 1) (n : ℤ)).filter
      fun k ↦ n = omega (4 * k + 2) ∨ n = omega (4 * k + 3)).Nonempty) (by
      rw [Finset.filter_nonempty_iff]
      refine ⟨fun ⟨k, _, hk⟩ ↦ ⟨k, hk⟩, fun ⟨k, hk⟩ ↦ ⟨k, ?_, hk⟩⟩
      rcases hk with h2 | h3
      · exact mem_Icc_of_eq_omega_four_mul_add (r := 2) (by omega) (by omega) h2
      · exact mem_Icc_of_eq_omega_four_mul_add (r := 3) (by omega) (by omega) h3)

end Papers.arxiv_2411_03077
