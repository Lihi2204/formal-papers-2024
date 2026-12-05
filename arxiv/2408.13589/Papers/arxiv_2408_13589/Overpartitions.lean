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

public import PaperLib.Combinatorics.Overpartition.GeneratingSeries
public import Papers.arxiv_2408_13589.Defs
public import Mathlib.Topology.Instances.Int

import PaperLib.NumberTheory.QSeries.JacobiTripleProduct
import Mathlib.Tactic
import TauCeti.Combinatorics.Enumerative.Partition.Small

/-!
# Generating Functions for $s$-Modular, $s$-Congruent, and $s$-Duplicate Overpartitions

Generating series, infinite product factorizations, disproof and sharp repair for
Theorem 16, and full proofs of Theorems 17 and 18 from Section 4 of `arXiv:2408.13589`
(Nadji--Moussa, 2024), proved under standard Lean axioms.

## Main declarations

* `sModularOverpartitionSeries`, `sCongruentOverpartitionSeries`,
  `sDuplicateOverpartitionSeries`, `twoDistinctsSeries`: ordinary generating series for
  `\overline{M}_s(n)`, `\overline{C}_s(n)`, `\overline{D}_s(n)`, and `(-2q; q)_\infty` in `R⟦X⟧`.
* `literalOvermodularSeries`, `literalOvermodularSeriesAlt`,
  `literalOvermodularSeries_eq_alt`, `thmovermodular_literal_disproof`,
  `thmovermodular_literal_disproof_four_five`, `thmovermodular_repaired`,
  `thmovermodular_repaired_tprod`: disproof and sharp repair of Theorem 16
  (`\label{thmovermodular}`).
* `sCongruentOverpartitionCount_eq_sum_antidiagonal`,
  `sCongruentOverpartitionSeries_eq_oddOverpartitionSeries_mul_expand`,
  `sCongruentOverpartitionSeries_eq_tprod`, `sCongruentOverpartitionSeries_eq_tprod_alt`:
  factorizations and both infinite product forms for Theorem 17 (`\label{thmovercongruent}`).
* `distinctIndivisibleOverpartitions`, `distinctIndivisibleOverpartitionSeries`,
  `sDuplicateOverpartitionCount_eq_sum_antidiagonal`,
  `sDuplicateOverpartitionSeries_eq_distinctIndivisible_mul_expand`,
  `sDuplicateOverpartitionSeries_eq_tprod`, `sDuplicateOverpartitionSeries_eq_tprod_alt`:
  factorizations and both infinite product forms for Theorem 18 (`\label{thmoverduplicate}`).

## Source correspondence

Corresponds to `paper.tex` (`arXiv:2408.13589`, `CC BY 4.0`):
Section 4 (`paper.tex:1314-1372`), Theorem 16 (`\label{thmovermodular}`, `paper.tex:1322`),
Theorem 17 (`\label{thmovercongruent}`, `paper.tex:1339`), and Theorem 18
(`\label{thmoverduplicate}`, `paper.tex:1356`).

## Formalization notes

Theorem 16 (`\label{thmovermodular}`, `paper.tex:1324`) asserts that the generating function of
`\overline{M}_s(n)` equals `(-2q; q)_\infty (-q^s; q^s)_\infty / (q^s; q^s)_\infty`, whose
factor for part `m` has numerator `(1 + 2 q^m)(1 + q^{s m}) = 1 + 2 q^m + q^{s m} + 2 q^{(s+1)m}`
rather than `1 + 2 q^m + q^{s m}`. At `q^{s+1}`, the literal RHS exceeds
`\overline{M}_s(s + 1)` by `2` for every `s \ge 2` (in particular `\overline{M}_4(5) = 12` versus
`14`). The repaired identity `\prod_{n \ge 1} (1 + 2 q^n + q^{sn}) / (1 - q^{sn})` is proved in
`thmovermodular_repaired` and `thmovermodular_repaired_tprod`.
-/

public section

open PowerSeries (X expand pentagonalSeries)
open scoped Finset PowerSeries PowerSeries.WithPiTopology

namespace Papers.arxiv_2408_13589

/-! ### Private Helpers -/

private theorem hasProd_of_eventually_coeff_eq {R : Type*} [CommSemiring R] [TopologicalSpace R]
    {f : ℕ → R⟦X⟧} {g : R⟦X⟧}
    (h : ∀ d : ℕ, ∀ᶠ s : Finset ℕ in Filter.atTop, (∏ i ∈ s, f i).coeff d = g.coeff d) :
    HasProd f g :=
  (PowerSeries.WithPiTopology.tendsto_iff_coeff_tendsto R (fun s : Finset ℕ ↦ ∏ i ∈ s, f i)
    Filter.atTop g).mpr fun d ↦ tendsto_nhds_of_eventually_eq (h d)

private theorem eventually_coeff_of_hasProd_discrete {R : Type*} [CommSemiring R]
    [TopologicalSpace R] [DiscreteTopology R] {f : ℕ → R⟦X⟧} {g : R⟦X⟧}
    (h : HasProd f g) (d : ℕ) :
    ∀ᶠ s : Finset ℕ in Filter.atTop, (∏ i ∈ s, f i).coeff d = g.coeff d := by
  have hd := (PowerSeries.WithPiTopology.tendsto_iff_coeff_tendsto R
    (fun s : Finset ℕ ↦ ∏ i ∈ s, f i) Filter.atTop g).mp h d
  rwa [nhds_discrete, Filter.tendsto_pure] at hd

private theorem eq_ringInverse_of_mul_eq_one {R : Type*} [CommRing R] {a b : R⟦X⟧}
    (h : a * b = 1) : Ring.inverse b = a := by
  rw [← one_mul (Ring.inverse b), ← h, mul_assoc,
    Ring.mul_inverse_cancel b (.of_mul_eq_one_right a h), mul_one]

private theorem ringInverse_eq_inv_of_mul_eq_one {K : Type*} [Field K] {a b : K⟦X⟧}
    (h : a * b = 1) : Ring.inverse b = b⁻¹ := by
  have h0 : b.constantCoeff ≠ 0 := fun hc ↦ by
    have h1 := congrArg PowerSeries.constantCoeff h; simp [hc] at h1
  rw [eq_ringInverse_of_mul_eq_one (R := K) h, ← mul_one a, ← PowerSeries.mul_inv_cancel b h0,
    ← mul_assoc, h, one_mul]

private theorem eq_mul_ringInverse_of_mul_eq {R : Type*} [CommRing R] {a num den inv : R⟦X⟧}
    (hnum : a * den = num) (hinv : inv * den = 1) : a = num * Ring.inverse den := by
  rw [eq_ringInverse_of_mul_eq_one hinv, ← hnum, mul_assoc, mul_comm den inv, hinv, mul_one]

private theorem ringInverse_mul_eq_mul_ringInverse {R : Type*} [CommRing R] {u v : R⟦X⟧}
    (hu : IsUnit u) (hv : IsUnit v) : Ring.inverse (u * v) = Ring.inverse u * Ring.inverse v :=
  eq_ringInverse_of_mul_eq_one (by
    rw [mul_mul_mul_comm, Ring.inverse_mul_cancel u hu, Ring.inverse_mul_cancel v hv, mul_one])

private theorem expand_congr_left {R : Type*} [CommRing R] {m n : ℕ} (h : m = n)
    (hm : m ≠ 0) (hn : n ≠ 0) (f : R⟦X⟧) : expand m hm f = expand n hn f := by subst h; rfl

private theorem hasProd_one_sub_X_pow_mul_succ {R : Type*} [CommRing R] [TopologicalSpace R]
    {m : ℕ} (hm : m ≠ 0) :
    HasProd (fun n : ℕ ↦ (1 - X ^ (m * (n + 1)) : R⟦X⟧)) (expand m hm (pentagonalSeries R)) :=
  (PowerSeries.hasProd_expand_comp
    (PowerSeries.WithPiTopology.hasProd_one_sub_X_pow R) m hm).congr_fun fun _ ↦ by
      simp [← pow_mul]

private theorem hasProd_one_add_X_pow_mul_succ {R : Type*} [CommRing R] [TopologicalSpace R]
    {m : ℕ} (hm : m ≠ 0) :
    HasProd (fun n : ℕ ↦ (1 + X ^ (m * (n + 1)) : R⟦X⟧))
      (expand m hm (Nat.Partition.distinctsSeries R)) :=
  (PowerSeries.hasProd_expand_comp (Nat.Partition.hasProd_distinctsSeries R) m hm).congr_fun
    fun _ ↦ by simp [← pow_mul]

private theorem expand_partitionSeries_mul_tprod_one_sub {R : Type*} [CommRing R]
    [TopologicalSpace R] [T2Space R] {m : ℕ} (hm : m ≠ 0) :
    expand m hm (Nat.Partition.partitionSeries R) *
      (∏' n : ℕ, (1 - X ^ (m * (n + 1)) : R⟦X⟧)) = 1 := by
  rw [(hasProd_one_sub_X_pow_mul_succ (R := R) hm).tprod_eq, ← map_mul,
    Nat.Partition.partitionSeries_mul_pentagonalSeries, map_one]

private theorem expand_distinctsSeries_mul_tprod_one_sub {R : Type*} [CommRing R]
    [TopologicalSpace R] [T2Space R] {m : ℕ} (hm : m ≠ 0) :
    (∏' n : ℕ, (1 + X ^ (m * (n + 1)) : R⟦X⟧)) *
      (∏' n : ℕ, (1 - X ^ (m * (n + 1)) : R⟦X⟧)) =
      (∏' n : ℕ, (1 - X ^ (2 * m * (n + 1)) : R⟦X⟧)) := by
  rw [(hasProd_one_add_X_pow_mul_succ (R := R) hm).tprod_eq,
    (hasProd_one_sub_X_pow_mul_succ (R := R) hm).tprod_eq,
    (hasProd_one_sub_X_pow_mul_succ (R := R) (m := 2 * m) (by positivity)).tprod_eq, ← map_mul,
    Nat.Partition.distinctsSeries_mul_pentagonalSeries,
    ← PowerSeries.expand_mul m hm 2 (NeZero.ne 2),
    expand_congr_left (mul_comm m 2) (by positivity) (by positivity)]

private theorem sum_subtype_dvd_eq_antidiagonal {s : ℕ} (n : ℕ) (f g : ℕ → ℕ) :
    ∑ k : {k : Fin (n + 1) // s ∣ n - k.1}, f k.1.1 * g ((n - k.1.1) / s) =
      ∑ x ∈ Finset.antidiagonal n, f x.1 * (if s ∣ x.2 then g (x.2 / s) else 0) := by
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun a b ↦ f a * (if s ∣ b then g (b / s) else 0)),
    ← Fin.sum_univ_eq_sum_range (fun k ↦ f k * (if s ∣ n - k then g ((n - k) / s) else 0))]
  simp only [mul_ite, mul_zero, ← Finset.sum_filter]
  exact (Finset.sum_subtype (Finset.univ.filter fun k : Fin (n + 1) ↦ s ∣ n - k.1)
    (fun _ ↦ by simp) (fun k ↦ f k.1 * g ((n - k.1) / s))).symm

private theorem multiset_sum_map_mul_left (m : ℕ) (q : Multiset ℕ) :
    (q.map (m * ·)).sum = m * q.sum := by
  induction q using Multiset.induction <;> simp_all [mul_add]

private theorem sum_map_div_of_dvd {m : ℕ} (hm : 0 < m) {q : Multiset ℕ}
    (hq : ∀ a ∈ q, m ∣ a) : (q.map (· / m)).sum = q.sum / m := by
  have h : m * (q.map (· / m)).sum = q.sum := by
    rw [← multiset_sum_map_mul_left, Multiset.map_map]
    exact (congrArg Multiset.sum (Multiset.map_congr rfl fun a ha ↦
      Nat.mul_div_cancel' (hq a ha))).trans (by simp)
  rw [← h, Nat.mul_div_cancel_left _ hm]

private theorem map_mul_div_of_dvd {m : ℕ} {q : Multiset ℕ} (hq : ∀ a ∈ q, m ∣ a) :
    (q.map (· / m)).map (m * ·) = q := by
  simpa [Multiset.map_map] using (Multiset.map_congr rfl fun a ha ↦ Nat.mul_div_cancel' (hq a ha))

private theorem map_div_mul_cancel {m : ℕ} (hm : 0 < m) (q : Multiset ℕ) :
    (q.map (m * ·)).map (· / m) = q := by
  simpa [Multiset.map_map] using (Multiset.map_congr rfl fun a _ ↦ Nat.mul_div_cancel_left a hm)

private theorem card_filter_overpartitions_eq_sum (n : ℕ) (P : Nat.Partition n → Prop)
    [DecidablePred P] :
    ((Nat.Partition.overpartitions n).filter fun x ↦ P x.1).card =
      ∑ p ∈ Finset.univ.filter P, 2 ^ p.parts.toFinset.card := by
  rw [Nat.Partition.overpartitions_def]
  have hcard :
      (((Finset.univ.sigma fun p : Nat.Partition n ↦ p.parts.toFinset.powerset).map
          ⟨fun x ↦ (x.1, x.2),
            fun ⟨_, _⟩ ⟨_, _⟩ h ↦ by obtain ⟨rfl, rfl⟩ := Prod.mk.inj h; rfl⟩).filter
          fun x ↦ P x.1).card =
        ((Finset.univ.filter P).sigma fun p ↦ p.parts.toFinset.powerset).card := by
    refine Finset.card_bij (fun x _ ↦ ⟨x.1, x.2⟩) ?_ (fun ⟨_, _⟩ _ ⟨_, _⟩ _ h ↦ by cases h; rfl)
      ?_
    · rintro ⟨p, S⟩ hx
      simp only [Finset.mem_filter, Finset.mem_map, Finset.mem_sigma, Finset.mem_univ, true_and,
        Finset.mem_powerset] at hx ⊢
      rcases hx with ⟨⟨⟨p', S'⟩, hp', ⟨rfl, rfl⟩⟩, hP⟩; exact ⟨hP, hp'⟩
    · rintro ⟨p, S⟩ hmem
      simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_powerset, Finset.mem_map] at hmem ⊢
      exact ⟨(p, S), ⟨⟨⟨p, S⟩, hmem.2, rfl⟩, hmem.1⟩, rfl⟩
  rw [hcard, Finset.card_sigma]; exact Finset.sum_congr rfl fun p _ ↦ Finset.card_powerset _

private theorem overpartitionFilter_eq_genFun {R : Type*} [CommSemiring R]
    (P : ∀ {n}, Nat.Partition n → Prop) [∀ n, DecidablePred (P (n := n))] (w : ℕ → ℕ → R)
    (hw1 : ∀ {n} {p : Nat.Partition n}, P p → ∀ a ∈ p.parts.toFinset, w a (p.parts.count a) = 2)
    (hw0 : ∀ {n} {p : Nat.Partition n}, ¬ P p →
      ∃ a ∈ p.parts.toFinset, w a (p.parts.count a) = 0) :
    PowerSeries.mk
        (fun n ↦ (((Nat.Partition.overpartitions n).filter fun x ↦ P x.1).card : R)) =
      Nat.Partition.genFun w := by
  ext n; rw [PowerSeries.coeff_mk, Nat.Partition.coeff_genFun, card_filter_overpartitions_eq_sum,
    Finset.sum_filter]; push_cast
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  simp only [Finsupp.prod, Multiset.toFinsupp_support, Multiset.toFinsupp_apply]
  split_ifs with hp
  · rw [← Finset.prod_const]; exact Finset.prod_congr rfl fun a ha ↦ (hw1 hp a ha).symm
  · obtain ⟨a, ha, ha0⟩ := hw0 hp; exact (Finset.prod_eq_zero ha ha0).symm

private def ofList (n : ℕ) (l : List ℕ) (hl : ∀ a ∈ l, 0 < a) (hs : l.sum = n) :
    Nat.Partition n where
  parts := l
  parts_pos ha := hl _ (Multiset.mem_coe.mp ha)
  parts_sum := (Multiset.sum_coe l).trans hs

private theorem sort_coe_of_pairwise {l : List ℕ} (h : l.Pairwise (· ≥ ·)) :
    (l : Multiset ℕ).sort (· ≥ ·) = l :=
  List.Perm.eq_of_pairwise (fun a b _ _ h1 h2 ↦ by omega) (Multiset.pairwise_sort _ _) h
    (Multiset.coe_eq_coe.mp (Multiset.sort_eq (l : Multiset ℕ) _))

/-! ### Overpartition Generating Series -/

section GeneratingSeries

/-- Ordinary generating series `\sum_{n \ge 0} \overline{M}_s(n) X^n \in R\llbracket X \rrbracket`
of `s`-modular overpartitions. -/
@[expose] noncomputable def sModularOverpartitionSeries (R : Type*) [Semiring R] (s : ℕ) : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ (sModularOverpartitionCount s n : R)

theorem sModularOverpartitionSeries_def (R : Type*) [Semiring R] (s : ℕ) :
    sModularOverpartitionSeries R s =
      PowerSeries.mk fun n ↦ (sModularOverpartitionCount s n : R) := rfl

@[simp, grind =]
theorem coeff_sModularOverpartitionSeries (R : Type*) [Semiring R] (s n : ℕ) :
    (sModularOverpartitionSeries R s).coeff n = (sModularOverpartitionCount s n : R) :=
  PowerSeries.coeff_mk n _

@[simp]
theorem constantCoeff_sModularOverpartitionSeries (R : Type*) [Semiring R] (s : ℕ) :
    (sModularOverpartitionSeries R s).constantCoeff = 1 := by
  simp [← PowerSeries.coeff_zero_eq_constantCoeff]

@[simp]
theorem map_sModularOverpartitionSeries {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S)
    (s : ℕ) :
    PowerSeries.map f (sModularOverpartitionSeries R s) = sModularOverpartitionSeries S s :=
  PowerSeries.ext fun _ ↦ by simp

/-- Ordinary generating series `\sum_{n \ge 0} \overline{C}_s(n) X^n \in R\llbracket X \rrbracket`
of `s`-congruent overpartitions. -/
@[expose] noncomputable def sCongruentOverpartitionSeries (R : Type*) [Semiring R] (s : ℕ) :
    R⟦X⟧ :=
  PowerSeries.mk fun n ↦ (sCongruentOverpartitionCount s n : R)

theorem sCongruentOverpartitionSeries_def (R : Type*) [Semiring R] (s : ℕ) :
    sCongruentOverpartitionSeries R s =
      PowerSeries.mk fun n ↦ (sCongruentOverpartitionCount s n : R) := rfl

@[simp, grind =]
theorem coeff_sCongruentOverpartitionSeries (R : Type*) [Semiring R] (s n : ℕ) :
    (sCongruentOverpartitionSeries R s).coeff n = (sCongruentOverpartitionCount s n : R) :=
  PowerSeries.coeff_mk n _

@[simp]
theorem constantCoeff_sCongruentOverpartitionSeries (R : Type*) [Semiring R] (s : ℕ) :
    (sCongruentOverpartitionSeries R s).constantCoeff = 1 := by
  simp [← PowerSeries.coeff_zero_eq_constantCoeff]

@[simp]
theorem map_sCongruentOverpartitionSeries {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S)
    (s : ℕ) :
    PowerSeries.map f (sCongruentOverpartitionSeries R s) = sCongruentOverpartitionSeries S s :=
  PowerSeries.ext fun _ ↦ by simp

/-- Ordinary generating series `\sum_{n \ge 0} \overline{D}_s(n) X^n \in R\llbracket X \rrbracket`
of `s`-duplicate overpartitions. -/
@[expose] noncomputable def sDuplicateOverpartitionSeries (R : Type*) [Semiring R] (s : ℕ) :
    R⟦X⟧ :=
  PowerSeries.mk fun n ↦ (sDuplicateOverpartitionCount s n : R)

theorem sDuplicateOverpartitionSeries_def (R : Type*) [Semiring R] (s : ℕ) :
    sDuplicateOverpartitionSeries R s =
      PowerSeries.mk fun n ↦ (sDuplicateOverpartitionCount s n : R) := rfl

@[simp, grind =]
theorem coeff_sDuplicateOverpartitionSeries (R : Type*) [Semiring R] (s n : ℕ) :
    (sDuplicateOverpartitionSeries R s).coeff n = (sDuplicateOverpartitionCount s n : R) :=
  PowerSeries.coeff_mk n _

@[simp]
theorem constantCoeff_sDuplicateOverpartitionSeries (R : Type*) [Semiring R] (s : ℕ) :
    (sDuplicateOverpartitionSeries R s).constantCoeff = 1 := by
  simp [← PowerSeries.coeff_zero_eq_constantCoeff]

@[simp]
theorem map_sDuplicateOverpartitionSeries {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S)
    (s : ℕ) :
    PowerSeries.map f (sDuplicateOverpartitionSeries R s) = sDuplicateOverpartitionSeries S s :=
  PowerSeries.ext fun _ ↦ by simp

/-- The generating series
`(-2X; X)_\infty = \prod_{n \ge 1} (1 + 2 X^n) \in R\llbracket X \rrbracket`. -/
@[expose] noncomputable def twoDistinctsSeries (R : Type*) [CommRing R] : R⟦X⟧ :=
  PowerSeries.mk fun d ↦ (∏ i ∈ Finset.range (d + 1), (1 + 2 * X ^ (i + 1) : R⟦X⟧)).coeff d

theorem twoDistinctsSeries_def (R : Type*) [CommRing R] :
    twoDistinctsSeries R = PowerSeries.mk fun d ↦
      (∏ i ∈ Finset.range (d + 1), (1 + 2 * X ^ (i + 1) : R⟦X⟧)).coeff d := rfl

@[simp, grind =]
theorem coeff_twoDistinctsSeries (R : Type*) [CommRing R] (d : ℕ) :
    (twoDistinctsSeries R).coeff d =
      (∏ i ∈ Finset.range (d + 1), (1 + 2 * X ^ (i + 1) : R⟦X⟧)).coeff d :=
  PowerSeries.coeff_mk d _

@[simp]
theorem constantCoeff_twoDistinctsSeries (R : Type*) [CommRing R] :
    (twoDistinctsSeries R).constantCoeff = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_twoDistinctsSeries, Finset.range_one,
    Finset.prod_singleton, pow_one, PowerSeries.coeff_zero_eq_constantCoeff]
  have hC2 : (2 : R⟦X⟧) = PowerSeries.C (2 : R) := (map_ofNat PowerSeries.C 2).symm
  simp [hC2]

@[simp]
theorem map_twoDistinctsSeries {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) :
    PowerSeries.map f (twoDistinctsSeries R) = twoDistinctsSeries S := by
  ext d; rw [PowerSeries.coeff_map, coeff_twoDistinctsSeries, coeff_twoDistinctsSeries,
    ← PowerSeries.coeff_map, map_prod]
  congr 1; refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hC2R : (2 : R⟦X⟧) = PowerSeries.C (2 : R) := (map_ofNat PowerSeries.C 2).symm
  have hC2S : (2 : S⟦X⟧) = PowerSeries.C (2 : S) := (map_ofNat PowerSeries.C 2).symm
  rw [map_add, map_one, hC2R, hC2S, map_mul, PowerSeries.map_C, map_ofNat, map_pow,
    PowerSeries.map_X]

/-- `twoDistinctsSeries R` is the infinite product `\prod_{n \ge 0} (1 + 2 X^{n + 1})`. -/
theorem hasProd_twoDistinctsSeries (R : Type*) [CommRing R] [TopologicalSpace R] :
    HasProd (fun n : ℕ ↦ (1 + 2 * X ^ (n + 1) : R⟦X⟧)) (twoDistinctsSeries R) := by
  refine PowerSeries.WithPiTopology.hasProd_of_X_pow_dvd_sub_one
    (fun d ↦ Finset.range (d + 1)) fun d i hi ↦ ?_
  have hdi : d + 1 ≤ i + 1 := by simp at hi; omega
  rw [add_sub_cancel_left]; exact dvd_mul_of_dvd_right (pow_dvd_pow X hdi) _

/-- Over a Hausdorff commutative ring `R`,
`twoDistinctsSeries R = \prod' n : \mathbb{N}, (1 + 2 X^{n + 1})`. -/
theorem twoDistinctsSeries_eq_tprod (R : Type*) [CommRing R] [TopologicalSpace R] [T2Space R] :
    twoDistinctsSeries R = ∏' n : ℕ, (1 + 2 * X ^ (n + 1)) :=
  (hasProd_twoDistinctsSeries R).tprod_eq.symm

end GeneratingSeries

/-! ### Theorem 16: Disproof and Sharp Repair for `s`-Modular Overpartitions -/

section Theorem16Overmodular

private theorem sModularOverpartitionSeries_eq_genFun (R : Type*) [CommSemiring R] (s : ℕ) :
    sModularOverpartitionSeries R s =
      Nat.Partition.genFun (fun _ c ↦ if c % s = 0 ∨ c % s = 1 then (2 : R) else 0) := by
  rw [sModularOverpartitionSeries_def,
    show (fun n ↦ (sModularOverpartitionCount s n : R)) = fun n ↦
      (((Nat.Partition.overpartitions n).filter fun x ↦ IsSModular s x.1).card : R) from rfl]
  refine overpartitionFilter_eq_genFun (fun p ↦ IsSModular s p) _ (fun hp a ha ↦ ?_) (fun hp ↦ ?_)
  · simp [(isSModular_iff s).mp hp a (Multiset.mem_toFinset.mp ha)]
  · rw [isSModular_iff] at hp; push Not at hp; obtain ⟨a, ha, hna⟩ := hp
    exact ⟨a, Multiset.mem_toFinset.mpr ha, by simp [hna.1, hna.2]⟩

private theorem hasProd_sModularOverpartition_genFun_discrete {R : Type*} [CommRing R]
    [TopologicalSpace R] [DiscreteTopology R] {s : ℕ} (hs : 2 ≤ s) :
    HasProd (fun i : ℕ ↦ (1 + 2 * X ^ (i + 1) + X ^ (s * (i + 1))) *
        Ring.inverse (1 - X ^ (s * (i + 1)) : R⟦X⟧))
      (sModularOverpartitionSeries R s) := by
  have hgf := Nat.Partition.hasProd_genFun
    (fun (_ c : ℕ) ↦ if c % s = 0 ∨ c % s = 1 then (2 : R) else 0)
  rw [← sModularOverpartitionSeries_eq_genFun] at hgf
  refine hgf.congr_fun fun i ↦ ?_
  let w : ℕ → R := fun c ↦ if c % s = 0 ∨ c % s = 1 then 2 else 0
  let y : R⟦X⟧ := X ^ (i + 1)
  let u : ℕ → R⟦X⟧ := fun j ↦ w (j + 1) • (X : R⟦X⟧) ^ ((i + 1) * (j + 1))
  have hC2 : PowerSeries.C (2 : R) = (2 : R⟦X⟧) := map_ofNat PowerSeries.C 2
  have hsumm : Summable u := Nat.Partition.summable_genFun_term (fun _ c ↦ w c) i
  have hys : y ^ s = X ^ (s * (i + 1)) := by dsimp [y]; rw [← pow_mul, mul_comm]
  have hrange : ∑ j ∈ Finset.range s, u j = 2 * y + 2 * y ^ s := by
    have h0 : 0 ∈ Finset.range s := Finset.mem_range.mpr (by omega)
    have hs1 : s - 1 ∈ (Finset.range s).erase 0 :=
      Finset.mem_erase.mpr ⟨by omega, Finset.mem_range.mpr (by omega)⟩
    rw [← Finset.add_sum_erase _ _ h0, ← Finset.add_sum_erase _ _ hs1]
    have hrest : ∑ j ∈ ((Finset.range s).erase 0).erase (s - 1), u j = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hj0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
      have hj1 := (Finset.mem_erase.mp hj).1
      have hjs := Finset.mem_range.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).2
      have hmod : ¬ ((j + 1) % s = 0 ∨ (j + 1) % s = 1) := by
        rw [Nat.mod_eq_of_lt (by omega)]; omega
      simp [u, w, hmod]
    have hu0 : u 0 = 2 * y := by
      dsimp [u, w, y]; simp [Nat.mod_eq_of_lt (by omega : 1 < s), PowerSeries.smul_eq_C_mul, hC2]
    have hus : u (s - 1) = 2 * y ^ s := by
      dsimp [u, w]; rw [Nat.sub_add_cancel (by omega)]
      simp [PowerSeries.smul_eq_C_mul, hC2, mul_comm (i + 1) s, hys]
    rw [hrest, add_zero, hu0, hus]
  have htail : ∑' j : ℕ, u (j + s) = y ^ s * ∑' j : ℕ, u j := by
    rw [← hsumm.tsum_mul_left]; refine tsum_congr fun j ↦ ?_; dsimp [u, w]
    rw [show j + s + 1 = j + 1 + s by omega, Nat.add_mod_right,
      show (i + 1) * (j + 1 + s) = s * (i + 1) + (i + 1) * (j + 1) by ring, pow_add, ← hys,
      PowerSeries.smul_eq_C_mul, PowerSeries.smul_eq_C_mul]; ring
  have hmul : (1 - y ^ s) * (1 + ∑' j : ℕ, u j) = 1 + 2 * y + y ^ s := by
    have hts : (∑' j : ℕ, u j) - ∑' j : ℕ, u (j + s) = ∑ j ∈ Finset.range s, u j :=
      sub_eq_of_eq_add (hsumm.sum_add_tsum_nat_add s).symm
    calc (1 - y ^ s) * (1 + ∑' j : ℕ, u j)
        = (1 - y ^ s) + (∑' j : ℕ, u j - y ^ s * ∑' j : ℕ, u j) := by ring
      _ = (1 - y ^ s) + (2 * y + 2 * y ^ s) := by rw [← htail, hts, hrange]
      _ = 1 + 2 * y + y ^ s := by ring
  have hu1 : IsUnit (1 - y ^ s) :=
    PowerSeries.isUnit_iff_constantCoeff.mpr (by dsimp [y]; simp [show s ≠ 0 by omega])
  symm; rw [← hys]; change 1 + ∑' j : ℕ, u j = (1 + 2 * y + y ^ s) * Ring.inverse (1 - y ^ s)
  calc 1 + ∑' j : ℕ, u j
      = Ring.inverse (1 - y ^ s) * (1 - y ^ s) * (1 + ∑' j : ℕ, u j) := by
          rw [Ring.inverse_mul_cancel _ hu1, one_mul]
    _ = (1 + 2 * y + y ^ s) * Ring.inverse (1 - y ^ s) := by rw [mul_assoc, hmul, mul_comm]

/-- **Theorem 16 (repaired `HasProd` form)**: for `2 ≤ s`,
`sModularOverpartitionSeries R s` has infinite product
`\prod_{n \ge 0} (1 + 2 X^{n + 1} + X^{s(n + 1)}) (1 - X^{s(n + 1)})^{-1}`. -/
theorem hasProd_sModularOverpartitionSeries (R : Type*) [CommRing R] [TopologicalSpace R]
    {s : ℕ} (hs : 2 ≤ s) :
    HasProd (fun n : ℕ ↦ (1 + 2 * X ^ (n + 1) + X ^ (s * (n + 1))) *
        Ring.inverse (1 - X ^ (s * (n + 1)) : R⟦X⟧))
      (sModularOverpartitionSeries R s) := by
  refine hasProd_of_eventually_coeff_eq fun d ↦ ?_
  let _ : TopologicalSpace R := ⊥
  have _ : DiscreteTopology R := ⟨rfl⟩
  exact eventually_coeff_of_hasProd_discrete
    (hasProd_sModularOverpartition_genFun_discrete (R := R) hs) d

/-- **Theorem 16 (denominator-free `HasProd` form)**: for `2 ≤ s`, multiplying
`sModularOverpartitionSeries R s` by `expand s _ (pentagonalSeries R)` yields
`\prod_{n \ge 0} (1 + 2 X^{n + 1} + X^{s(n + 1)})`. -/
theorem hasProd_sModularOverpartitionSeries_mul_expand (R : Type*) [CommRing R]
    [TopologicalSpace R] {s : ℕ} (hs : 2 ≤ s) :
    HasProd (fun n : ℕ ↦ (1 + 2 * X ^ (n + 1) + X ^ (s * (n + 1)) : R⟦X⟧))
      (sModularOverpartitionSeries R s * expand s (by omega) (pentagonalSeries R)) := by
  refine hasProd_of_eventually_coeff_eq fun d ↦ ?_
  let _ : TopologicalSpace R := ⊥
  have _ : DiscreteTopology R := ⟨rfl⟩
  have hmul := (hasProd_sModularOverpartition_genFun_discrete (R := R) hs).mul
    (hasProd_one_sub_X_pow_mul_succ (R := R) (m := s) (by omega))
  exact eventually_coeff_of_hasProd_discrete (hmul.congr_fun fun n ↦ by
    have hu : IsUnit (1 - X ^ (s * (n + 1)) : R⟦X⟧) :=
      PowerSeries.isUnit_iff_constantCoeff.mpr (by simp [show s * (n + 1) ≠ 0 by positivity])
    rw [mul_assoc, Ring.inverse_mul_cancel _ hu, mul_one]) d

/-- **Theorem 16 (repaired denominator-free form, `\label{thmovermodular}`)**: for `2 ≤ s` (in
particular all even `s \ge 4`), over any Hausdorff commutative ring `R`,
`sModularOverpartitionSeries R s * expand s _ (pentagonalSeries R) =
\prod' n, (1 + 2 X^{n + 1} + X^{s(n + 1)})`. -/
theorem thmovermodular_repaired (R : Type*) [CommRing R] [TopologicalSpace R] [T2Space R]
    {s : ℕ} (hs : 2 ≤ s) :
    sModularOverpartitionSeries R s * expand s (by omega) (pentagonalSeries R) =
      ∏' n : ℕ, (1 + 2 * X ^ (n + 1) + X ^ (s * (n + 1))) :=
  (hasProd_sModularOverpartitionSeries_mul_expand R hs).tprod_eq.symm

/-- **Theorem 16 (repaired `tprod` quotient form)**: over a Hausdorff commutative ring `R`, for
`2 ≤ s`,
`sModularOverpartitionSeries R s =
(\prod' n, (1 + 2 X^{n + 1} + X^{s(n + 1)})) * Ring.inverse (\prod' n, (1 - X^{s(n + 1)}))`. -/
theorem thmovermodular_repaired_tprod (R : Type*) [CommRing R] [TopologicalSpace R] [T2Space R]
    {s : ℕ} (hs : 2 ≤ s) :
    sModularOverpartitionSeries R s =
      (∏' n : ℕ, (1 + 2 * X ^ (n + 1) + X ^ (s * (n + 1)))) *
        Ring.inverse (∏' n : ℕ, (1 - X ^ (s * (n + 1)))) := by
  have hsne : s ≠ 0 := by omega
  rw [← thmovermodular_repaired R hs, (hasProd_one_sub_X_pow_mul_succ (R := R) hsne).tprod_eq]
  exact eq_mul_ringInverse_of_mul_eq rfl
    (by rw [← map_mul, Nat.Partition.partitionSeries_mul_pentagonalSeries, map_one])

/-- **Theorem 16 (repaired field quotient form)**: over a Hausdorff field `K`, for `2 ≤ s`,
`sModularOverpartitionSeries K s =
(\prod' n, (1 + 2 X^{n + 1} + X^{s(n + 1)})) * (\prod' n, (1 - X^{s(n + 1)}))⁻¹`. -/
theorem thmovermodular_repaired_tprod_inv (K : Type*) [Field K] [TopologicalSpace K] [T2Space K]
    {s : ℕ} (hs : 2 ≤ s) :
    sModularOverpartitionSeries K s =
      (∏' n : ℕ, (1 + 2 * X ^ (n + 1) + X ^ (s * (n + 1)))) *
        (∏' n : ℕ, (1 - X ^ (s * (n + 1))))⁻¹ := by
  rw [thmovermodular_repaired_tprod K hs, ringInverse_eq_inv_of_mul_eq_one
    (expand_partitionSeries_mul_tprod_one_sub (R := K) (by omega))]

/-- The literal first RHS expression in Theorem 16 (`paper.tex:1324`),
`(\prod' n, (1 + 2 X^{n + 1}) (1 + X^{s(n + 1)})) * Ring.inverse (\prod' n, (1 - X^{s(n + 1)}))`.
-/
@[expose] noncomputable def literalOvermodularSeries (R : Type*) [CommRing R] [TopologicalSpace R]
    (s : ℕ) : R⟦X⟧ :=
  (∏' n : ℕ, (1 + 2 * X ^ (n + 1)) * (1 + X ^ (s * (n + 1)))) *
    Ring.inverse (∏' n : ℕ, (1 - X ^ (s * (n + 1))))

theorem literalOvermodularSeries_def (R : Type*) [CommRing R] [TopologicalSpace R] (s : ℕ) :
    literalOvermodularSeries R s =
      (∏' n : ℕ, (1 + 2 * X ^ (n + 1)) * (1 + X ^ (s * (n + 1)))) *
        Ring.inverse (∏' n : ℕ, (1 - X ^ (s * (n + 1)))) := rfl

/-- The literal second RHS expression in Theorem 16 (`paper.tex:1324`),
`(\prod' n, (1 + 2 X^{n + 1})) * (\prod' n, (1 - X^{2s(n + 1)})) *
Ring.inverse ((\prod' n, (1 - X^{s(n + 1)})) ^ 2)`. -/
@[expose] noncomputable def literalOvermodularSeriesAlt (R : Type*) [CommRing R]
    [TopologicalSpace R] (s : ℕ) : R⟦X⟧ :=
  (∏' n : ℕ, (1 + 2 * X ^ (n + 1))) * (∏' n : ℕ, (1 - X ^ (2 * s * (n + 1)))) *
    Ring.inverse ((∏' n : ℕ, (1 - X ^ (s * (n + 1)))) ^ 2)

theorem literalOvermodularSeriesAlt_def (R : Type*) [CommRing R] [TopologicalSpace R] (s : ℕ) :
    literalOvermodularSeriesAlt R s =
      (∏' n : ℕ, (1 + 2 * X ^ (n + 1))) * (∏' n : ℕ, (1 - X ^ (2 * s * (n + 1)))) *
        Ring.inverse ((∏' n : ℕ, (1 - X ^ (s * (n + 1)))) ^ 2) := rfl

private theorem tprod_literalOvermodular_num {R : Type*} [CommRing R] [TopologicalSpace R]
    [T2Space R] {s : ℕ} (hs : 1 ≤ s) :
    (∏' n : ℕ, ((1 + 2 * X ^ (n + 1)) * (1 + X ^ (s * (n + 1))) : R⟦X⟧)) =
      (∏' n : ℕ, (1 + 2 * X ^ (n + 1))) * (∏' n : ℕ, (1 + X ^ (s * (n + 1)))) := by
  rw [← twoDistinctsSeries_eq_tprod R,
    (hasProd_one_add_X_pow_mul_succ (R := R) (m := s) (by omega)).tprod_eq]
  refine (hasProd_of_eventually_coeff_eq fun d ↦ ?_).tprod_eq
  let _ : TopologicalSpace R := ⊥; have _ : DiscreteTopology R := ⟨rfl⟩
  exact eventually_coeff_of_hasProd_discrete ((hasProd_twoDistinctsSeries R).mul
    (hasProd_one_add_X_pow_mul_succ (R := R) (m := s) (by omega))) d

/-- Equivalence of the two literal RHS expressions in Theorem 16 (`paper.tex:1324`) for `1 ≤ s`.
-/
theorem literalOvermodularSeries_eq_alt (R : Type*) [CommRing R] [TopologicalSpace R] [T2Space R]
    {s : ℕ} (hs : 1 ≤ s) :
    literalOvermodularSeries R s = literalOvermodularSeriesAlt R s := by
  have hsne : s ≠ 0 := by omega
  rw [literalOvermodularSeries_def, literalOvermodularSeriesAlt_def,
    tprod_literalOvermodular_num (R := R) hs,
    ← expand_distinctsSeries_mul_tprod_one_sub (R := R) hsne]
  have hexp := expand_partitionSeries_mul_tprod_one_sub (R := R) hsne
  rw [eq_ringInverse_of_mul_eq_one hexp,
    eq_ringInverse_of_mul_eq_one (by rw [← mul_pow, hexp, one_pow])]
  calc (∏' n : ℕ, (1 + 2 * X ^ (n + 1))) * (∏' n : ℕ, (1 + X ^ (s * (n + 1)))) *
        expand s hsne (Nat.Partition.partitionSeries R)
      = (∏' n : ℕ, (1 + 2 * X ^ (n + 1))) * (∏' n : ℕ, (1 + X ^ (s * (n + 1)))) *
          (expand s hsne (Nat.Partition.partitionSeries R) *
            (∏' n : ℕ, (1 - X ^ (s * (n + 1))))) *
          expand s hsne (Nat.Partition.partitionSeries R) := by rw [hexp, mul_one]
    _ = _ := by ring

private theorem coeff_lt_eq_of_X_pow_dvd_sub {R : Type*} [CommRing R] {a b : R⟦X⟧} {m : ℕ}
    (h : X ^ m ∣ a - b) {k : ℕ} (hk : k < m) : a.coeff k = b.coeff k := by
  obtain ⟨q, hq⟩ := h
  have hc := congrArg (PowerSeries.coeff k) hq
  rw [map_sub, PowerSeries.coeff_X_pow_mul'] at hc
  simp only [not_le.mpr hk, ↓reduceIte] at hc; exact sub_eq_zero.mp hc

private theorem X_pow_dvd_prod_sub_prod {R : Type*} [CommRing R] {m : ℕ}
    (t : Finset ℕ) (f g : ℕ → R⟦X⟧) (hfg : ∀ i ∈ t, X ^ m ∣ f i - g i) :
    X ^ m ∣ (∏ i ∈ t, f i) - ∏ i ∈ t, g i := by
  induction t using Finset.induction with
  | empty => simp
  | insert a t hat ih =>
    rw [Finset.prod_insert hat, Finset.prod_insert hat,
      show f a * (∏ x ∈ t, f x) - g a * (∏ x ∈ t, g x) =
        (f a - g a) * (∏ x ∈ t, f x) + g a * ((∏ x ∈ t, f x) - ∏ x ∈ t, g x) by ring]
    exact dvd_add (dvd_mul_of_dvd_left (hfg a (Finset.mem_insert_self a t)) _)
      (dvd_mul_of_dvd_right (ih fun x hx ↦ hfg x (Finset.mem_insert_of_mem hx)) _)

private theorem coeff_tprod_truncate {R : Type*} [CommRing R] [TopologicalSpace R] [T2Space R]
    {f : ℕ → R⟦X⟧} {k N : ℕ} (hk : k < N)
    (hf : ∀ d i, i ∉ Finset.range (d + 1) → X ^ (d + 1) ∣ f i - 1) :
    (∏' n : ℕ, f n).coeff k = (∏ i ∈ Finset.range N, f i).coeff k := by
  rw [(PowerSeries.WithPiTopology.hasProd_of_X_pow_dvd_sub_one
    (fun d ↦ Finset.range (d + 1)) hf).tprod_eq, PowerSeries.coeff_mk]
  have hsplit : Finset.range N = Finset.range (k + 1) ∪ Finset.Ico (k + 1) N := by
    ext i; simp; omega
  have hdisj : Disjoint (Finset.range (k + 1)) (Finset.Ico (k + 1) N) :=
    Finset.disjoint_left.mpr fun i h1 h2 ↦ by simp at h1 h2; omega
  rw [hsplit, Finset.prod_union hdisj]
  have hdvd : X ^ (k + 1) ∣ (∏ i ∈ Finset.Ico (k + 1) N, f i) - 1 := by
    simpa using X_pow_dvd_prod_sub_prod (Finset.Ico (k + 1) N) f (fun _ ↦ 1) fun i hi ↦
      hf k i (by simp only [Finset.mem_range, not_lt]; exact (Finset.mem_Ico.mp hi).1)
  have hmul : (∏ i ∈ Finset.range (k + 1), f i) * (∏ i ∈ Finset.Ico (k + 1) N, f i) -
      ∏ i ∈ Finset.range (k + 1), f i =
      (∏ i ∈ Finset.range (k + 1), f i) * ((∏ i ∈ Finset.Ico (k + 1) N, f i) - 1) := by ring
  exact (coeff_lt_eq_of_X_pow_dvd_sub (hmul ▸ dvd_mul_of_dvd_right hdvd _) (by omega)).symm

/-- **Theorem 16 (coefficient discrepancy)**: for every `2 ≤ s`, the `X^{s + 1}` coefficient of
`literalOvermodularSeries R s` exceeds that of `sModularOverpartitionSeries R s` by `2`. -/
theorem coeff_literalOvermodularSeries_eq_add_two (R : Type*) [CommRing R] [TopologicalSpace R]
    [T2Space R] {s : ℕ} (hs : 2 ≤ s) :
    (literalOvermodularSeries R s).coeff (s + 1) =
      (sModularOverpartitionSeries R s).coeff (s + 1) + 2 := by
  let fLit : ℕ → R⟦X⟧ := fun n ↦ (1 + 2 * X ^ (n + 1)) * (1 + X ^ (s * (n + 1)))
  let fRep : ℕ → R⟦X⟧ := fun n ↦ 1 + 2 * X ^ (n + 1) + X ^ (s * (n + 1))
  let P_lit := ∏' n : ℕ, fLit n; let P_rep := ∏' n : ℕ, fRep n
  let E_inv := expand s (by omega) (Nat.Partition.partitionSeries R)
  have hlit_trunc : ∀ k < s + 2, P_lit.coeff k = (∏ i ∈ Finset.range (s + 2), fLit i).coeff k :=
    fun k hk ↦ coeff_tprod_truncate hk fun d i hi ↦ by
      have hdi : d + 1 ≤ i + 1 := by simp at hi; omega
      have hdis : d + 1 ≤ s * (i + 1) := by nlinarith
      rw [show fLit i - 1 = 2 * X ^ (i + 1) + X ^ (s * (i + 1)) +
        2 * X ^ (i + 1) * X ^ (s * (i + 1)) by dsimp [fLit]; ring]
      exact dvd_add (dvd_add (dvd_mul_of_dvd_right (pow_dvd_pow X hdi) _) (pow_dvd_pow X hdis))
        (dvd_mul_of_dvd_right (pow_dvd_pow X hdis) _)
  have hrep_trunc : ∀ k < s + 2, P_rep.coeff k = (∏ i ∈ Finset.range (s + 2), fRep i).coeff k :=
    fun k hk ↦ coeff_tprod_truncate hk fun d i hi ↦ by
      have hdi : d + 1 ≤ i + 1 := by simp at hi; omega
      have hdis : d + 1 ≤ s * (i + 1) := by nlinarith
      rw [show fRep i - 1 = 2 * X ^ (i + 1) + X ^ (s * (i + 1)) by dsimp [fRep]; ring]
      exact dvd_add (dvd_mul_of_dvd_right (pow_dvd_pow X hdi) _) (pow_dvd_pow X hdis)
  let T_lit := ∏ i ∈ Finset.Ico 1 (s + 2), fLit i
  let T_rep := ∏ i ∈ Finset.Ico 1 (s + 2), fRep i
  have hT_dvd : X ^ (s + 2) ∣ T_lit - T_rep :=
    X_pow_dvd_prod_sub_prod _ fLit fRep fun i hi ↦ by
      have hi1 : 1 ≤ i := (Finset.mem_Ico.mp hi).1
      rw [show fLit i - fRep i = 2 * X ^ (i + 1 + s * (i + 1)) by
        dsimp [fLit, fRep]; rw [pow_add]; ring]
      exact dvd_mul_of_dvd_right (pow_dvd_pow X (by nlinarith)) _
  have hP_diff_dvd : X ^ (s + 2) ∣ P_lit - P_rep - 2 * X ^ (s + 1) * T_lit := by
    refine PowerSeries.X_pow_dvd_iff.mpr fun k hk ↦ ?_
    rw [map_sub, map_sub, hlit_trunc k hk, hrep_trunc k hk]
    have hrange : Finset.range (s + 2) = insert 0 (Finset.Ico 1 (s + 2)) := by ext i; simp; omega
    have h0 : (0 : ℕ) ∉ Finset.Ico 1 (s + 2) := by simp
    rw [hrange, Finset.prod_insert h0, Finset.prod_insert h0]
    have hf0 : fLit 0 = fRep 0 + 2 * X ^ (s + 1) := by
      dsimp [fLit, fRep]; rw [pow_one, mul_one, show s + 1 = 1 + s by omega, pow_add]; ring
    have hdiv : X ^ (s + 2) ∣ fRep 0 * T_lit - fRep 0 * T_rep :=
      mul_sub (fRep 0) T_lit T_rep ▸ dvd_mul_of_dvd_right hT_dvd _
    have hsub : fLit 0 * T_lit - fRep 0 * T_rep - 2 * X ^ (s + 1) * T_lit =
        fRep 0 * T_lit - fRep 0 * T_rep := by rw [hf0]; ring
    change (fLit 0 * T_lit).coeff k - (fRep 0 * T_rep).coeff k -
      (2 * X ^ (s + 1) * T_lit).coeff k = 0
    rw [← map_sub, ← map_sub, hsub, map_sub, coeff_lt_eq_of_X_pow_dvd_sub hdiv hk, sub_self]
  have hlit_eq : literalOvermodularSeries R s = P_lit * E_inv := by
    rw [literalOvermodularSeries_def,
      eq_ringInverse_of_mul_eq_one (expand_partitionSeries_mul_tprod_one_sub (R := R) (by omega))]
  have hrep_eq : sModularOverpartitionSeries R s = P_rep * E_inv := by
    dsimp [P_rep, fRep]
    rw [← thmovermodular_repaired R hs, mul_assoc, ← map_mul,
      Nat.Partition.pentagonalSeries_mul_partitionSeries, map_one, mul_one]
  have hmul_diff : X ^ (s + 2) ∣
      (literalOvermodularSeries R s - sModularOverpartitionSeries R s) -
        2 * X ^ (s + 1) * (T_lit * E_inv) := by
    rw [hlit_eq, hrep_eq, show P_lit * E_inv - P_rep * E_inv - 2 * X ^ (s + 1) * (T_lit * E_inv) =
      (P_lit - P_rep - 2 * X ^ (s + 1) * T_lit) * E_inv by ring]
    exact dvd_mul_of_dvd_left hP_diff_dvd E_inv
  have hc_sub := coeff_lt_eq_of_X_pow_dvd_sub hmul_diff (k := s + 1) (by omega)
  have hT_const : T_lit.constantCoeff = 1 := by
    dsimp [T_lit]; rw [map_prod]
    exact Finset.prod_eq_one fun i hi ↦ by
      have hi1 := (Finset.mem_Ico.mp hi).1; dsimp [fLit]
      simp [show s * (i + 1) ≠ 0 by positivity]
  have hc_two : (2 * X ^ (s + 1) * (T_lit * E_inv)).coeff (s + 1) = 2 := by
    rw [show (2 : R⟦X⟧) = PowerSeries.C (2 : R) from (map_ofNat PowerSeries.C 2).symm,
      mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul']
    simp [hT_const, show E_inv.constantCoeff = 1 by dsimp [E_inv]; simp]
  rw [map_sub] at hc_sub; linear_combination hc_sub + hc_two

/-- **Theorem 16 (disproof of literal formula, `\label{thmovermodular}`)**: for every `s \ge 2`
(in particular
all even `s \ge 4`), the `q^{s+1}` coefficient of the paper's literal formula
`literalOvermodularSeries ℤ s` equals `\overline{M}_s(s + 1) + 2`, refuting `paper.tex:1324`. -/
theorem thmovermodular_literal_disproof {s : ℕ} (hs : 2 ≤ s) :
    (literalOvermodularSeries ℤ s).coeff (s + 1) =
        (sModularOverpartitionCount s (s + 1) : ℤ) + 2 ∧
      (literalOvermodularSeries ℤ s).coeff (s + 1) ≠
        (sModularOverpartitionCount s (s + 1) : ℤ) := by
  have h := coeff_literalOvermodularSeries_eq_add_two ℤ hs
  rw [coeff_sModularOverpartitionSeries] at h; exact ⟨h, by omega⟩

/-- Exact count `\overline{M}_4(5) = 12`. -/
theorem sModularOverpartitionCount_four_five : sModularOverpartitionCount 4 5 = 12 := by
  rw [sModularOverpartitionCount_def, sModularOverpartitions_def,
    card_filter_overpartitions_eq_sum]
  have himg : (Finset.univ.filter (IsSModular 4 (n := 5))).image (fun p ↦ p.parts.sort (· ≥ ·)) =
      {[5], [4, 1], [3, 2], [1, 1, 1, 1, 1]} := by
    ext w; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_insert, Finset.mem_singleton]
    refine ⟨?_, ?_⟩
    · rintro ⟨p, hp, rfl⟩
      have hfail : ∀ {l : List ℕ} (a : ℕ), p.parts.sort (· ≥ ·) = l →
          (a ∈ (l : Multiset ℕ) ∧ (l : Multiset ℕ).count a % 4 ≠ 0 ∧
            (l : Multiset ℕ).count a % 4 ≠ 1) → False := by
        intro l a hl ⟨ha, _, _⟩
        have hp_eq : p.parts = (l : Multiset ℕ) :=
          (Multiset.sort_eq p.parts (· ≥ ·)).symm.trans (congrArg ((↑) : List ℕ → Multiset ℕ) hl)
        rcases hp a (hp_eq ▸ ha) with hm | hm <;> rw [hp_eq] at hm <;> contradiction
      rcases Nat.Partition.sort_parts_five p with h | h | h | h | h | h | h <;>
        [exact Or.inl h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr (Or.inl h));
          exact False.elim (hfail 1 h (by decide)); exact False.elim (hfail 2 h (by decide));
          exact False.elim (hfail 1 h (by decide)); exact Or.inr (Or.inr (Or.inr h))]
    · have hmk : ∀ (l : List ℕ), l.Pairwise (· ≥ ·) → (∀ a ∈ l, 0 < a) → l.sum = 5 →
          (∀ a ∈ l, (l : Multiset ℕ).count a % 4 = 0 ∨ (l : Multiset ℕ).count a % 4 = 1) →
          ∃ p : Nat.Partition 5, IsSModular 4 p ∧ p.parts.sort (· ≥ ·) = l :=
        fun l hp hpos hsum hm ↦ ⟨ofList 5 l hpos hsum,
          fun a ha ↦ hm a (by simpa [ofList] using ha), sort_coe_of_pairwise hp⟩
      rintro (rfl | rfl | rfl | rfl) <;> exact hmk _ (by decide) (by decide) rfl (by decide)
  have hsum : ∑ p ∈ Finset.univ.filter (IsSModular 4 (n := 5)), 2 ^ p.parts.toFinset.card =
      ∑ w ∈ (Finset.univ.filter (IsSModular 4 (n := 5))).image (fun p ↦ p.parts.sort (· ≥ ·)),
        2 ^ w.toFinset.card := by
    rw [Finset.sum_image fun a _ b _ h ↦ Nat.Partition.sort_parts_injective h]
    exact Finset.sum_congr rfl fun p _ ↦ by
      rw [show p.parts.toFinset = (p.parts.sort (· ≥ ·)).toFinset by
        ext a; simp [Multiset.mem_sort]]
  rw [hsum, himg]; decide

/-- Concrete counterexample witness for Theorem 16 at `s = 4, n = 5`:
`\overline{M}_4(5) = 12` while the `q^5` coefficient of `literalOvermodularSeries ℤ 4` is `14`. -/
theorem thmovermodular_literal_disproof_four_five :
    sModularOverpartitionCount 4 5 = 12 ∧
      (literalOvermodularSeries ℤ 4).coeff 5 = 14 ∧
      (literalOvermodularSeries ℤ 4).coeff 5 ≠ (sModularOverpartitionCount 4 5 : ℤ) := by
  have h := thmovermodular_literal_disproof (s := 4) (by decide)
  rw [sModularOverpartitionCount_four_five] at h ⊢
  exact ⟨rfl, by simpa using h.1, by simpa using h.2⟩

end Theorem16Overmodular

/-! ### Shared Modular Overpartition Split Bijection -/

section ModularOverpartitionSplit

private theorem modSplit_sigma_ext {n m : ℕ} {B : ∀ k, Finset (Nat.Partition k × Finset ℕ)}
    {x y : Σ k : {k : Fin (n + 1) // m ∣ n - k.1},
      {o // o ∈ B k.1.1} × {q // q ∈ Nat.Partition.overpartitions ((n - k.1.1) / m)}}
    (h1 : x.1 = y.1) (h2p : x.2.1.1.1.parts = y.2.1.1.1.parts) (h2s : x.2.1.1.2 = y.2.1.1.2)
    (h3p : x.2.2.1.1.parts = y.2.2.1.1.parts) (h3s : x.2.2.1.2 = y.2.2.1.2) : x = y := by
  rcases x with ⟨a₁, ⟨⟨⟨p₁, s₁⟩, _⟩, ⟨⟨q₁, t₁⟩, _⟩⟩⟩
  rcases y with ⟨a₂, ⟨⟨⟨p₂, s₂⟩, _⟩, ⟨⟨q₂, t₂⟩, _⟩⟩⟩
  dsimp at h1 h2p h2s h3p h3s; subst h1
  exact congrArg (Sigma.mk a₁) (Prod.ext (Subtype.ext (Prod.ext (Nat.Partition.ext h2p) h2s))
    (Subtype.ext (Prod.ext (Nat.Partition.ext h3p) h3s)))

private def overpartitionModSplitEquiv {n m : ℕ} (hm0 : 0 < m)
    (PFull : Nat.Partition n → Prop) [DecidablePred PFull]
    (B : ∀ k, Finset (Nat.Partition k × Finset ℕ)) (PB : ∀ k, Nat.Partition k → Prop)
    (hB_iff : ∀ k (p : Nat.Partition k) (S : Finset ℕ),
      (p, S) ∈ B k ↔ Nat.Partition.IsOverpartition p S ∧ PB k p)
    (hPB_nd : ∀ {k} {p : Nat.Partition k}, PB k p → ∀ a ∈ p.parts, ¬ m ∣ a)
    (hB_split : ∀ {p : Nat.Partition n}, PFull p → ∀ {k : ℕ} (q : Nat.Partition k),
      q.parts = p.parts.filter (fun a ↦ ¬ m ∣ a) → PB k q)
    (hB_join : ∀ {k : ℕ} {p₁ : Nat.Partition k}, PB k p₁ →
      ∀ {p₂ : Nat.Partition ((n - k) / m)} {p : Nat.Partition n},
      p.parts = p₁.parts + p₂.parts.map (m * ·) → PFull p) :
    {x : Nat.Partition n × Finset ℕ //
        x ∈ (Nat.Partition.overpartitions n).filter fun y ↦ PFull y.1} ≃
      Σ k : {k : Fin (n + 1) // m ∣ n - k.1},
        {o // o ∈ B k.1.1} × {q // q ∈ Nat.Partition.overpartitions ((n - k.1.1) / m)} where
  toFun x :=
    let p := x.1.1; let S := x.1.2
    have hx := Finset.mem_filter.mp x.2; have hOV := Nat.Partition.mem_overpartitions.mp hx.1
    let ndParts := p.parts.filter (fun a ↦ ¬ m ∣ a); let dParts := p.parts.filter (fun a ↦ m ∣ a)
    have hsum : ndParts.sum + dParts.sum = n := by
      rw [← Multiset.sum_add, add_comm, Multiset.filter_add_not (fun a ↦ m ∣ a) p.parts,
        p.parts_sum]
    let k : {k : Fin (n + 1) // m ∣ n - k.1} := ⟨⟨ndParts.sum, Nat.lt_succ_of_le (by omega)⟩,
      (show n - ndParts.sum = dParts.sum by omega) ▸
        Multiset.dvd_sum fun a ha ↦ (Multiset.mem_filter.mp ha).2⟩
    let pND : Nat.Partition k.1.1 :=
      ⟨ndParts, fun ha ↦ p.parts_pos (Multiset.mem_of_mem_filter ha), rfl⟩
    let SND : Finset ℕ := S.filter (fun a ↦ ¬ m ∣ a)
    let pDiv : Nat.Partition ((n - k.1.1) / m) :=
      ⟨dParts.map (· / m), fun ha ↦ by
        obtain ⟨b, hb, rfl⟩ := Multiset.mem_map.mp ha
        have hbpos := p.parts_pos (Multiset.mem_of_mem_filter hb)
        obtain ⟨t, ht⟩ := (Multiset.mem_filter.mp hb).2
        have ht0 : t ≠ 0 := fun h0 ↦ by simp [h0] at ht; omega
        rw [ht, Nat.mul_div_cancel_left t hm0]; exact Nat.pos_of_ne_zero ht0,
        (show n - k.1.1 = dParts.sum by change n - ndParts.sum = dParts.sum; omega) ▸
          sum_map_div_of_dvd hm0 fun a ha ↦ (Multiset.mem_filter.mp ha).2⟩
    let SDiv : Finset ℕ := (S.filter (fun a ↦ m ∣ a)).image (· / m)
    have hOV_ND : Nat.Partition.IsOverpartition pND SND := fun a ha ↦ by
      obtain ⟨haS, haND⟩ := Finset.mem_filter.mp ha
      exact Multiset.mem_toFinset.mpr (Multiset.mem_filter.mpr
        ⟨Multiset.mem_toFinset.mp (hOV haS), haND⟩)
    have hpDiv_mem : (pDiv, SDiv) ∈ Nat.Partition.overpartitions ((n - k.1.1) / m) := by
      rw [Nat.Partition.mem_overpartitions, Nat.Partition.isOverpartition_iff]
      intro a ha; obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨hbS, hbDvd⟩ := Finset.mem_filter.mp hb
      exact Multiset.mem_toFinset.mpr (Multiset.mem_map.mpr
        ⟨b, Multiset.mem_filter.mpr ⟨Multiset.mem_toFinset.mp (hOV hbS), hbDvd⟩, rfl⟩)
    ⟨k, ⟨⟨(pND, SND), (hB_iff k.1.1 pND SND).mpr ⟨hOV_ND, hB_split hx.2 pND rfl⟩⟩,
      ⟨(pDiv, SDiv), hpDiv_mem⟩⟩⟩
  invFun y :=
    have hk_le : y.1.1.1 ≤ n := Nat.lt_succ_iff.mp y.1.1.2
    have hnd_mem := (hB_iff _ _ _).mp y.2.1.2
    have hd_mem := Nat.Partition.mem_overpartitions.mp y.2.2.2
    let pND := y.2.1.1.1; let SND := y.2.1.1.2; let pDiv := y.2.2.1.1; let SDiv := y.2.2.1.2
    let p : Nat.Partition n := ⟨pND.parts + pDiv.parts.map (m * ·), fun ha ↦ by
      rcases Multiset.mem_add.mp ha with ha | ha
      · exact pND.parts_pos ha
      · obtain ⟨b, hb, rfl⟩ := Multiset.mem_map.mp ha; exact Nat.mul_pos hm0 (pDiv.parts_pos hb),
      by rw [Multiset.sum_add, pND.parts_sum, multiset_sum_map_mul_left, pDiv.parts_sum,
          Nat.mul_div_cancel' y.1.2, Nat.add_sub_of_le hk_le]⟩
    ⟨(p, SND ∪ SDiv.image (m * ·)), Finset.mem_filter.mpr ⟨Nat.Partition.mem_overpartitions.mpr
      (fun a ha ↦ by
        rcases Finset.mem_union.mp ha with ha | ha
        · exact Multiset.mem_toFinset.mpr
            (Multiset.mem_add.mpr (Or.inl (Multiset.mem_toFinset.mp (hnd_mem.1 ha))))
        · obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp ha
          exact Multiset.mem_toFinset.mpr (Multiset.mem_add.mpr (Or.inr
            (Multiset.mem_map.mpr ⟨b, Multiset.mem_toFinset.mp (hd_mem hb), rfl⟩)))),
      hB_join hnd_mem.2 rfl⟩⟩
  left_inv := by
    rintro ⟨⟨p, S⟩, hx⟩; refine Subtype.ext (Prod.ext (Nat.Partition.ext ?_) ?_)
    · dsimp; rw [map_mul_div_of_dvd fun a ha ↦ (Multiset.mem_filter.mp ha).2, add_comm]
      exact Multiset.filter_add_not (fun a ↦ m ∣ a) p.parts
    · dsimp; ext a; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_image]
      refine ⟨?_, fun haS ↦ ?_⟩
      · rintro (⟨haS, _⟩ | ⟨_, ⟨x, ⟨hxS, hxDvd⟩, rfl⟩, rfl⟩)
        exacts [haS, by rwa [Nat.mul_div_cancel' hxDvd]]
      · by_cases hm : m ∣ a
        exacts [Or.inr ⟨a / m, ⟨a, ⟨haS, hm⟩, rfl⟩, Nat.mul_div_cancel' hm⟩, Or.inl ⟨haS, hm⟩]
  right_inv := by
    rintro ⟨⟨k, hk⟩, ⟨⟨o, ho⟩, ⟨q, hq⟩⟩⟩
    have ho_mem := (hB_iff _ _ _).mp ho; have hnd_o := hPB_nd ho_mem.2
    have hfilt_nd : (o.1.parts + q.1.parts.map (m * ·)).filter (fun a ↦ ¬ m ∣ a) = o.1.parts := by
      rw [Multiset.filter_add, Multiset.filter_eq_self.mpr hnd_o, Multiset.filter_eq_nil.mpr,
        add_zero]
      rintro a ha; obtain ⟨b, _, rfl⟩ := Multiset.mem_map.mp ha
      exact not_not.mpr (dvd_mul_right m b)
    have hfilt_d : (o.1.parts + q.1.parts.map (m * ·)).filter (fun a ↦ m ∣ a) =
        q.1.parts.map (m * ·) := by
      rw [Multiset.filter_add, Multiset.filter_eq_nil.mpr hnd_o, zero_add,
        Multiset.filter_eq_self.mpr]
      rintro a ha; obtain ⟨b, _, rfl⟩ := Multiset.mem_map.mp ha; exact dvd_mul_right m b
    refine modSplit_sigma_ext (Subtype.ext (Fin.ext ?_)) hfilt_nd ?_ ?_ ?_
    · change ((o.1.parts + q.1.parts.map (m * ·)).filter (fun a ↦ ¬ m ∣ a)).sum = k.1
      rw [hfilt_nd, o.1.parts_sum]
    · dsimp; ext a; simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_image]
      exact ⟨by rintro ⟨ha | ⟨b, _, rfl⟩, hnd⟩; exacts [ha, absurd (dvd_mul_right m b) hnd],
        fun ha ↦ ⟨Or.inl ha, hnd_o a (Multiset.mem_toFinset.mp (ho_mem.1 ha))⟩⟩
    · change ((o.1.parts + q.1.parts.map (m * ·)).filter (fun a ↦ m ∣ a)).map (· / m) = q.1.parts
      rw [hfilt_d, map_div_mul_cancel hm0]
    · dsimp; ext a; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_union]
      refine ⟨fun ⟨b, ⟨hb, hbdvd⟩, hba⟩ ↦ ?_, fun ha ↦
        ⟨m * a, ⟨Or.inr ⟨a, ha, rfl⟩, dvd_mul_right m a⟩, Nat.mul_div_cancel_left a hm0⟩⟩
      subst hba; rcases hb with hb | ⟨c, hc, rfl⟩
      exacts [absurd hbdvd (hnd_o b (Multiset.mem_toFinset.mp (ho_mem.1 hb))),
        by rwa [Nat.mul_div_cancel_left c hm0]]

private theorem card_overpartitionModSplit {n m : ℕ} (hm0 : 0 < m)
    (PFull : Nat.Partition n → Prop) [DecidablePred PFull]
    (B : ∀ k, Finset (Nat.Partition k × Finset ℕ)) (PB : ∀ k, Nat.Partition k → Prop)
    (hB_iff : ∀ k (p : Nat.Partition k) (S : Finset ℕ),
      (p, S) ∈ B k ↔ Nat.Partition.IsOverpartition p S ∧ PB k p)
    (hPB_nd : ∀ {k} {p : Nat.Partition k}, PB k p → ∀ a ∈ p.parts, ¬ m ∣ a)
    (hB_split : ∀ {p : Nat.Partition n}, PFull p → ∀ {k : ℕ} (q : Nat.Partition k),
      q.parts = p.parts.filter (fun a ↦ ¬ m ∣ a) → PB k q)
    (hB_join : ∀ {k : ℕ} {p₁ : Nat.Partition k}, PB k p₁ →
      ∀ {p₂ : Nat.Partition ((n - k) / m)} {p : Nat.Partition n},
      p.parts = p₁.parts + p₂.parts.map (m * ·) → PFull p) :
    ((Nat.Partition.overpartitions n).filter fun y ↦ PFull y.1).card =
      ∑ x ∈ Finset.antidiagonal n,
        (B x.1).card * (if m ∣ x.2 then Nat.Partition.overpartitionCount (x.2 / m) else 0) := by
  have he := Fintype.card_congr
    (overpartitionModSplitEquiv hm0 PFull B PB hB_iff hPB_nd hB_split hB_join)
  rw [Fintype.card_coe, Fintype.card_sigma] at he
  simp only [Fintype.card_prod, Fintype.card_coe, ← Nat.Partition.overpartitionCount_def] at he
  exact he.trans (sum_subtype_dvd_eq_antidiagonal n (fun k ↦ (B k).card)
    Nat.Partition.overpartitionCount)

end ModularOverpartitionSplit

/-! ### Theorem 17: Generating Function of `s`-Congruent Overpartitions -/

section Theorem17Overcongruent

private theorem expand_ringInverse_of_isUnit {R : Type*} [CommRing R] {m : ℕ} (hm : m ≠ 0)
    {u : R⟦X⟧} (hu : IsUnit u) :
    expand m hm (Ring.inverse u) = Ring.inverse (expand m hm u) :=
  (eq_ringInverse_of_mul_eq_one (by rw [← map_mul, Ring.inverse_mul_cancel u hu, map_one])).symm

private theorem overcongruent_den_inv (R : Type*) [CommRing R] [TopologicalSpace R] [T2Space R]
    {s : ℕ} (hsne : s ≠ 0) :
    (Nat.Partition.oddsSeries R * expand s hsne (Nat.Partition.partitionSeries R)) *
      ((∏' n : ℕ, (1 - X ^ (2 * n + 1) : R⟦X⟧)) *
        (∏' n : ℕ, (1 - X ^ (s * (n + 1)) : R⟦X⟧))) = 1 := by
  calc _ = (Nat.Partition.oddsSeries R * (∏' n : ℕ, (1 - X ^ (2 * n + 1) : R⟦X⟧))) *
          (expand s hsne (Nat.Partition.partitionSeries R) *
            (∏' n : ℕ, (1 - X ^ (s * (n + 1)) : R⟦X⟧))) := by ring
    _ = 1 := by
        rw [Nat.Partition.oddsSeries_mul_tprod_one_sub_odd,
          expand_partitionSeries_mul_tprod_one_sub hsne, mul_one]

private theorem overcongruent_den_alt_inv (R : Type*) [CommRing R] {s : ℕ} (hsne : s ≠ 0) :
    (Nat.Partition.partitionSeries R ^ 2 *
        expand 4 (NeZero.ne 4) (Nat.Partition.partitionSeries R) *
        expand s hsne (Nat.Partition.partitionSeries R) ^ 2) *
      (pentagonalSeries R ^ 2 * expand 4 (NeZero.ne 4) (pentagonalSeries R) *
        expand s hsne (pentagonalSeries R) ^ 2) = 1 := by
  have hp1 := Nat.Partition.partitionSeries_mul_pentagonalSeries R
  have hp4 : expand 4 (NeZero.ne 4) (Nat.Partition.partitionSeries R) *
      expand 4 (NeZero.ne 4) (pentagonalSeries R) = 1 := by rw [← map_mul, hp1, map_one]
  have hps : expand s hsne (Nat.Partition.partitionSeries R) *
      expand s hsne (pentagonalSeries R) = 1 := by rw [← map_mul, hp1, map_one]
  calc _ = (Nat.Partition.partitionSeries R * pentagonalSeries R) ^ 2 *
          (expand 4 (NeZero.ne 4) (Nat.Partition.partitionSeries R) *
            expand 4 (NeZero.ne 4) (pentagonalSeries R)) *
          (expand s hsne (Nat.Partition.partitionSeries R) *
            expand s hsne (pentagonalSeries R)) ^ 2 := by ring
    _ = 1 := by rw [hp1, hp4, hps, one_pow, mul_one, mul_one]

/-- Antidiagonal convolution formula for `\overline{C}_s(n)` when `Even s` and `0 < s`. -/
theorem sCongruentOverpartitionCount_eq_sum_antidiagonal {s : ℕ} (hs : Even s) (hs0 : 0 < s)
    (n : ℕ) :
    sCongruentOverpartitionCount s n =
      ∑ x ∈ Finset.antidiagonal n,
        Nat.Partition.oddOverpartitionCount x.1 *
          (if s ∣ x.2 then Nat.Partition.overpartitionCount (x.2 / s) else 0) := by
  rw [sCongruentOverpartitionCount_def, sCongruentOverpartitions_def]
  simp only [Nat.Partition.oddOverpartitionCount_def]
  refine card_overpartitionModSplit hs0 (IsSCongruent s) Nat.Partition.oddOverpartitions
    (fun k p ↦ ∀ a ∈ p.parts, Odd a) ?_ ?_ ?_ ?_
  · intro _ _ _; rw [Nat.Partition.mem_oddOverpartitions, Nat.Partition.isOddOverpartition_iff,
      Nat.Partition.isOverpartition_iff, Nat.Partition.odds, Nat.Partition.restricted,
      Finset.mem_filter, and_comm]; simp only [Finset.mem_univ, true_and, Nat.not_even_iff_odd]
  · exact fun hodd a ha hd ↦ (Nat.not_even_iff_odd.mpr (hodd a ha))
      (even_iff_two_dvd.mpr ((even_iff_two_dvd.mp hs).trans hd))
  · intro p hp _ q hq a ha; rw [hq, Multiset.mem_filter] at ha
    rcases (isSCongruent_iff_odd_or_dvd hs hs0).mp hp a ha.1 with ho | hd
    exacts [ho, absurd hd ha.2]
  · intro _ _ hodd _ _ hp
    refine (isSCongruent_iff_odd_or_dvd hs hs0).mpr fun a ha ↦ ?_
    rw [hp, Multiset.mem_add] at ha
    rcases ha with ha | ha
    · exact Or.inl (hodd a ha)
    · obtain ⟨b, _, rfl⟩ := Multiset.mem_map.mp ha; exact Or.inr (dvd_mul_right s b)

/-- **Theorem 17 (series factorization, `\label{thmovercongruent}`)**: for `Even s` and `0 < s`,
`sCongruentOverpartitionSeries R s` equals
`oddOverpartitionSeries R * expand s _ (overpartitionSeries R)` over any commutative ring `R`. -/
theorem sCongruentOverpartitionSeries_eq_oddOverpartitionSeries_mul_expand (R : Type*)
    [CommRing R] {s : ℕ} (hs : Even s) (hs0 : 0 < s) :
    sCongruentOverpartitionSeries R s =
      Nat.Partition.oddOverpartitionSeries R *
        expand s (Nat.ne_of_gt hs0) (Nat.Partition.overpartitionSeries R) := by
  ext n; rw [coeff_sCongruentOverpartitionSeries, PowerSeries.coeff_mul,
    sCongruentOverpartitionCount_eq_sum_antidiagonal hs hs0 n, Nat.cast_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Nat.cast_mul, Nat.Partition.coeff_oddOverpartitionSeries, PowerSeries.coeff_expand]
  split_ifs <;> simp [Nat.Partition.coeff_overpartitionSeries]

/-- **Theorem 17 (denominator-free product identity)**: over a Hausdorff commutative ring `R`,
`sCongruentOverpartitionSeries R s` multiplied by `(q; q^2)_\infty (q^s; q^s)_\infty` equals
`(-q; q^2)_\infty (-q^s; q^s)_\infty`. -/
theorem sCongruentOverpartitionSeries_mul_pentagonal (R : Type*) [CommRing R]
    [TopologicalSpace R] [T2Space R] {s : ℕ} (hs : Even s) (hs0 : 0 < s) :
    sCongruentOverpartitionSeries R s *
        ((∏' n : ℕ, (1 - X ^ (2 * n + 1) : R⟦X⟧)) *
          (∏' n : ℕ, (1 - X ^ (s * (n + 1)) : R⟦X⟧))) =
      (∏' n : ℕ, (1 + X ^ (2 * n + 1) : R⟦X⟧)) *
        (∏' n : ℕ, (1 + X ^ (s * (n + 1)) : R⟦X⟧)) := by
  have hsne : s ≠ 0 := Nat.ne_of_gt hs0
  have h1 : Nat.Partition.oddOverpartitionSeries R *
      (∏' n : ℕ, (1 - X ^ (2 * n + 1) : R⟦X⟧)) = ∏' n : ℕ, (1 + X ^ (2 * n + 1) : R⟦X⟧) := by
    rw [Nat.Partition.oddOverpartitionSeries_mul_tprod_one_sub_odd,
      Nat.Partition.oddDistinctsSeries_eq_tprod]
  have h2 : expand s hsne (Nat.Partition.overpartitionSeries R) *
      (∏' n : ℕ, (1 - X ^ (s * (n + 1)) : R⟦X⟧)) = ∏' n : ℕ, (1 + X ^ (s * (n + 1)) : R⟦X⟧) := by
    rw [(hasProd_one_sub_X_pow_mul_succ (R := R) hsne).tprod_eq,
      (hasProd_one_add_X_pow_mul_succ (R := R) hsne).tprod_eq,
      Nat.Partition.overpartitionSeries_eq_distinctsSeries_mul_partitionSeries, map_mul,
      mul_assoc, ← map_mul, Nat.Partition.partitionSeries_mul_pentagonalSeries, map_one, mul_one]
  calc _ = (Nat.Partition.oddOverpartitionSeries R * (∏' n : ℕ, (1 - X ^ (2 * n + 1)))) *
          (expand s hsne (Nat.Partition.overpartitionSeries R) *
            (∏' n : ℕ, (1 - X ^ (s * (n + 1))))) := by
          rw [sCongruentOverpartitionSeries_eq_oddOverpartitionSeries_mul_expand R hs hs0]; ring
    _ = _ := by rw [h1, h2]

/-- **Theorem 17 (second denominator-free identity)**: over any commutative ring `R`, for `Even s`
and `0 < s`,
`sCongruentOverpartitionSeries R s * ((q;q)_\infty^2 (q^4;q^4)_\infty (q^s;q^s)_\infty^2) =
(q^2;q^2)_\infty^3 (q^{2s};q^{2s})_\infty`. -/
theorem sCongruentOverpartitionSeries_mul_pentagonal_alt (R : Type*) [CommRing R]
    {s : ℕ} (hs : Even s) (hs0 : 0 < s) :
    sCongruentOverpartitionSeries R s *
        (pentagonalSeries R ^ 2 * expand 4 (NeZero.ne 4) (pentagonalSeries R) *
          expand s (Nat.ne_of_gt hs0) (pentagonalSeries R) ^ 2) =
      expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ 3 *
        expand (2 * s) (by positivity) (pentagonalSeries R) := by
  have hsne : s ≠ 0 := Nat.ne_of_gt hs0
  have hodd : Nat.Partition.oddOverpartitionSeries R *
      (pentagonalSeries R ^ 2 * expand 4 (NeZero.ne 4) (pentagonalSeries R)) =
      expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ 3 := by
    have h1 := Nat.Partition.oddDistinctsSeries_mul_expand_four_pentagonalSeries R
    have h2 := Nat.Partition.distinctsSeries_mul_pentagonalSeries R
    rw [Nat.Partition.oddOverpartitionSeries_eq_oddDistinctsSeries_mul_distinctsSeries]
    linear_combination (Nat.Partition.distinctsSeries R * pentagonalSeries R ^ 2) * h1 +
      (expand 2 (NeZero.ne 2) (pentagonalSeries R) * pentagonalSeries R *
        Nat.Partition.distinctsSeries R + expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ 2) * h2
  have hov : expand s hsne (Nat.Partition.overpartitionSeries R) *
      expand s hsne (pentagonalSeries R) ^ 2 =
      expand (2 * s) (by positivity) (pentagonalSeries R) := by
    rw [← map_pow, ← map_mul, Nat.Partition.overpartitionSeries_mul_pentagonalSeries_sq,
      ← PowerSeries.expand_mul s hsne 2 (NeZero.ne 2),
      expand_congr_left (mul_comm s 2) (by positivity) (by positivity)]
  calc _ = (Nat.Partition.oddOverpartitionSeries R *
          (pentagonalSeries R ^ 2 * expand 4 (NeZero.ne 4) (pentagonalSeries R))) *
          (expand s hsne (Nat.Partition.overpartitionSeries R) *
            expand s hsne (pentagonalSeries R) ^ 2) := by
          rw [sCongruentOverpartitionSeries_eq_oddOverpartitionSeries_mul_expand R hs hs0]; ring
    _ = _ := by rw [hodd, hov]

/-- **Theorem 17 (`HasProd` form)**: for `Even s` and `0 < s`,
`sCongruentOverpartitionSeries R s` has infinite product
`\prod_{n \ge 0} (1 + X^{2n+1})(1 + X^{s(n+1)})((1 - X^{2n+1})(1 - X^{s(n+1)}))^{-1}`. -/
theorem hasProd_sCongruentOverpartitionSeries (R : Type*) [CommRing R] [TopologicalSpace R]
    {s : ℕ} (hs : Even s) (hs0 : 0 < s) :
    HasProd (fun n : ℕ ↦
        (1 + X ^ (2 * n + 1)) * (1 + X ^ (s * (n + 1))) *
          Ring.inverse ((1 - X ^ (2 * n + 1)) * (1 - X ^ (s * (n + 1)) : R⟦X⟧)))
      (sCongruentOverpartitionSeries R s) := by
  refine hasProd_of_eventually_coeff_eq fun d ↦ ?_
  let _ : TopologicalSpace R := ⊥; have _ : DiscreteTopology R := ⟨rfl⟩
  have hsne : s ≠ 0 := Nat.ne_of_gt hs0
  have hmul : HasProd (fun n : ℕ ↦ (1 + X ^ (2 * n + 1)) * (1 + X ^ (s * (n + 1))) *
        Ring.inverse ((1 - X ^ (2 * n + 1)) * (1 - X ^ (s * (n + 1)) : R⟦X⟧)))
      (Nat.Partition.oddOverpartitionSeries R *
        expand s hsne (Nat.Partition.overpartitionSeries R)) :=
    ((Nat.Partition.hasProd_oddOverpartitionSeries R).mul
      (PowerSeries.hasProd_expand_comp
        (Nat.Partition.hasProd_overpartitionSeries R) s hsne)).congr_fun fun n ↦ by
      have hu_n1 : IsUnit (1 - X ^ (n + 1) : R⟦X⟧) :=
        PowerSeries.isUnit_iff_constantCoeff.mpr (by simp)
      have hu1 : IsUnit (1 - X ^ (2 * n + 1) : R⟦X⟧) :=
        PowerSeries.isUnit_iff_constantCoeff.mpr (by simp)
      have hu2 : IsUnit (1 - X ^ (s * (n + 1)) : R⟦X⟧) :=
        PowerSeries.isUnit_iff_constantCoeff.mpr (by simp [show s * (n + 1) ≠ 0 by positivity])
      rw [map_mul, map_add, map_one, map_pow, PowerSeries.expand_X, ← pow_mul,
        expand_ringInverse_of_isUnit hsne hu_n1, map_sub, map_one, map_pow, PowerSeries.expand_X,
        ← pow_mul, ringInverse_mul_eq_mul_ringInverse hu1 hu2]; ring
  rw [← sCongruentOverpartitionSeries_eq_oddOverpartitionSeries_mul_expand R hs hs0] at hmul
  exact eventually_coeff_of_hasProd_discrete hmul d

/-- **Theorem 17 (first `tprod` form, `\label{thmovercongruent}`)**: over a Hausdorff commutative
ring `R`, for `Even s` and `0 < s`, `sCongruentOverpartitionSeries R s` equals
`((-q; q^2)_\infty (-q^s; q^s)_\infty) / ((q; q^2)_\infty (q^s; q^s)_\infty)`. -/
theorem sCongruentOverpartitionSeries_eq_tprod (R : Type*) [CommRing R] [TopologicalSpace R]
    [T2Space R] {s : ℕ} (hs : Even s) (hs0 : 0 < s) :
    sCongruentOverpartitionSeries R s =
      ((∏' n : ℕ, (1 + X ^ (2 * n + 1))) * (∏' n : ℕ, (1 + X ^ (s * (n + 1))))) *
        Ring.inverse ((∏' n : ℕ, (1 - X ^ (2 * n + 1))) *
          (∏' n : ℕ, (1 - X ^ (s * (n + 1))))) :=
  eq_mul_ringInverse_of_mul_eq (sCongruentOverpartitionSeries_mul_pentagonal R hs hs0)
    (overcongruent_den_inv R (Nat.ne_of_gt hs0))

/-- **Theorem 17 (second `tprod` form, `\label{thmovercongruent}`)**: over a Hausdorff commutative
ring `R`, for `Even s` and `0 < s`, `sCongruentOverpartitionSeries R s` equals
`((q^2; q^2)_\infty^3 (q^{2s}; q^{2s})_\infty) /
((q; q)_\infty^2 (q^4; q^4)_\infty (q^s; q^s)_\infty^2)`. -/
theorem sCongruentOverpartitionSeries_eq_tprod_alt (R : Type*) [CommRing R] [TopologicalSpace R]
    [T2Space R] {s : ℕ} (hs : Even s) (hs0 : 0 < s) :
    sCongruentOverpartitionSeries R s =
      ((∏' n : ℕ, (1 - X ^ (2 * (n + 1)))) ^ 3 * (∏' n : ℕ, (1 - X ^ (2 * s * (n + 1))))) *
        Ring.inverse ((∏' n : ℕ, (1 - X ^ (n + 1))) ^ 2 *
          (∏' n : ℕ, (1 - X ^ (4 * (n + 1)))) * (∏' n : ℕ, (1 - X ^ (s * (n + 1)))) ^ 2) := by
  have hsne : s ≠ 0 := Nat.ne_of_gt hs0
  rw [(hasProd_one_sub_X_pow_mul_succ (R := R) (NeZero.ne 2)).tprod_eq,
    (hasProd_one_sub_X_pow_mul_succ (R := R) (NeZero.ne 4)).tprod_eq,
    (hasProd_one_sub_X_pow_mul_succ (R := R) hsne).tprod_eq,
    (hasProd_one_sub_X_pow_mul_succ (R := R) (m := 2 * s) (by positivity)).tprod_eq,
    (PowerSeries.WithPiTopology.hasProd_one_sub_X_pow R).tprod_eq]
  exact eq_mul_ringInverse_of_mul_eq (sCongruentOverpartitionSeries_mul_pentagonal_alt R hs hs0)
    (overcongruent_den_alt_inv R hsne)

/-- **Theorem 17 (field quotient forms)**: over a Hausdorff field `K`, both infinite product
representations hold with `⁻¹`. -/
theorem sCongruentOverpartitionSeries_eq_tprod_inv (K : Type*) [Field K] [TopologicalSpace K]
    [T2Space K] {s : ℕ} (hs : Even s) (hs0 : 0 < s) :
    sCongruentOverpartitionSeries K s =
        ((∏' n : ℕ, (1 + X ^ (2 * n + 1))) * (∏' n : ℕ, (1 + X ^ (s * (n + 1))))) *
          ((∏' n : ℕ, (1 - X ^ (2 * n + 1))) * (∏' n : ℕ, (1 - X ^ (s * (n + 1)))))⁻¹ ∧
      sCongruentOverpartitionSeries K s =
        ((∏' n : ℕ, (1 - X ^ (2 * (n + 1)))) ^ 3 * (∏' n : ℕ, (1 - X ^ (2 * s * (n + 1))))) *
          ((∏' n : ℕ, (1 - X ^ (n + 1))) ^ 2 * (∏' n : ℕ, (1 - X ^ (4 * (n + 1)))) *
            (∏' n : ℕ, (1 - X ^ (s * (n + 1)))) ^ 2)⁻¹ := by
  have hsne : s ≠ 0 := Nat.ne_of_gt hs0; refine ⟨?_, ?_⟩
  · rw [sCongruentOverpartitionSeries_eq_tprod K hs hs0,
      ringInverse_eq_inv_of_mul_eq_one (overcongruent_den_inv K hsne)]
  · have hinv := overcongruent_den_alt_inv K hsne
    rw [← (hasProd_one_sub_X_pow_mul_succ (R := K) (NeZero.ne 4)).tprod_eq,
      ← (hasProd_one_sub_X_pow_mul_succ (R := K) hsne).tprod_eq,
      ← (PowerSeries.WithPiTopology.hasProd_one_sub_X_pow K).tprod_eq] at hinv
    rw [sCongruentOverpartitionSeries_eq_tprod_alt K hs hs0,
      ringInverse_eq_inv_of_mul_eq_one hinv]

end Theorem17Overcongruent

/-! ### Theorem 18: Generating Function of `s`-Duplicate Overpartitions -/

section Theorem18Overduplicate

/-- Overpartitions of `n` into distinct parts indivisible by `m`. -/
@[expose] def distinctIndivisibleOverpartitions (m n : ℕ) :
    Finset (Nat.Partition n × Finset ℕ) :=
  (Nat.Partition.overpartitions n).filter fun x ↦ x.1.parts.Nodup ∧ ∀ a ∈ x.1.parts, ¬ m ∣ a

theorem distinctIndivisibleOverpartitions_def (m n : ℕ) :
    distinctIndivisibleOverpartitions m n =
      (Nat.Partition.overpartitions n).filter fun x ↦
        x.1.parts.Nodup ∧ ∀ a ∈ x.1.parts, ¬ m ∣ a := rfl

@[simp]
theorem mem_distinctIndivisibleOverpartitions {m n : ℕ} {x : Nat.Partition n × Finset ℕ} :
    x ∈ distinctIndivisibleOverpartitions m n ↔
      Nat.Partition.IsOverpartition x.1 x.2 ∧ x.1.parts.Nodup ∧ ∀ a ∈ x.1.parts, ¬ m ∣ a := by
  simp [distinctIndivisibleOverpartitions_def, Nat.Partition.mem_overpartitions]

/-- Count of overpartitions of `n` into distinct parts indivisible by `m`. -/
@[expose] def distinctIndivisibleOverpartitionCount (m n : ℕ) : ℕ :=
  (distinctIndivisibleOverpartitions m n).card

theorem distinctIndivisibleOverpartitionCount_def (m n : ℕ) :
    distinctIndivisibleOverpartitionCount m n =
      (distinctIndivisibleOverpartitions m n).card := rfl

@[simp]
theorem distinctIndivisibleOverpartitionCount_zero (m : ℕ) :
    distinctIndivisibleOverpartitionCount m 0 = 1 := by
  rw [distinctIndivisibleOverpartitionCount_def, show distinctIndivisibleOverpartitions m 0 =
    {(default, ∅)} by ext ⟨p, S⟩; simp [Subsingleton.elim p default], Finset.card_singleton]

/-- Ordinary generating series `\sum_{n \ge 0} \overline{Q}_m(n) X^n` of overpartitions into
distinct parts indivisible by `m`. -/
@[expose] noncomputable def distinctIndivisibleOverpartitionSeries (R : Type*) [Semiring R]
    (m : ℕ) : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ (distinctIndivisibleOverpartitionCount m n : R)

theorem distinctIndivisibleOverpartitionSeries_def (R : Type*) [Semiring R] (m : ℕ) :
    distinctIndivisibleOverpartitionSeries R m =
      PowerSeries.mk fun n ↦ (distinctIndivisibleOverpartitionCount m n : R) := rfl

@[simp, grind =]
theorem coeff_distinctIndivisibleOverpartitionSeries (R : Type*) [Semiring R] (m n : ℕ) :
    (distinctIndivisibleOverpartitionSeries R m).coeff n =
      (distinctIndivisibleOverpartitionCount m n : R) := PowerSeries.coeff_mk n _

@[simp]
theorem constantCoeff_distinctIndivisibleOverpartitionSeries (R : Type*) [Semiring R] (m : ℕ) :
    (distinctIndivisibleOverpartitionSeries R m).constantCoeff = 1 := by
  simp [← PowerSeries.coeff_zero_eq_constantCoeff]

@[simp]
theorem map_distinctIndivisibleOverpartitionSeries {R S : Type*} [Semiring R] [Semiring S]
    (f : R →+* S) (m : ℕ) :
    PowerSeries.map f (distinctIndivisibleOverpartitionSeries R m) =
      distinctIndivisibleOverpartitionSeries S m := PowerSeries.ext fun _ ↦ by simp

private theorem hasProd_expand_filter_of {R : Type*} [CommRing R] [TopologicalSpace R]
    {m : ℕ} (hm : m ≠ 0) {g : ℕ → R⟦X⟧} {S : R⟦X⟧}
    (hg : HasProd (fun j ↦ g (m * (j + 1))) S) :
    HasProd (fun i : ℕ ↦ if m ∣ (i + 1) then g (i + 1) else 1) S := by
  let e : ℕ → ℕ := fun j ↦ m * (j + 1) - 1; have hmpos : 1 ≤ m := Nat.pos_of_ne_zero hm
  have he : Function.Injective e := fun j₁ j₂ h ↦ by
    have h' := congrArg (· + 1) h; dsimp [e] at h'
    rw [Nat.sub_add_cancel (by nlinarith), Nat.sub_add_cancel (by nlinarith)] at h'
    exact Nat.succ_injective (Nat.mul_left_cancel hmpos h')
  refine (he.hasProd_iff (a := S) (f := fun i : ℕ ↦ if m ∣ (i + 1) then g (i + 1) else 1)
    fun i hi ↦ by
      have hnd : ¬ m ∣ (i + 1) := by
        rintro ⟨k, hk⟩; rcases eq_or_ne k 0 with rfl | hk0
        · simp at hk
        · exact hi ⟨k - 1, by dsimp [e]; rw [Nat.sub_add_cancel (by omega), ← hk]; omega⟩
      simp [hnd]).mp (hg.congr_fun fun j ↦ ?_)
  dsimp [e]
  rw [Nat.sub_add_cancel (by nlinarith), ite_eq_left_iff.mpr fun h ↦ absurd (dvd_mul_right m _) h]

private theorem distinctIndivisibleOverpartitionSeries_eq_genFun (R : Type*) [CommRing R]
    (m : ℕ) :
    distinctIndivisibleOverpartitionSeries R m =
      Nat.Partition.genFun (fun a c ↦ if ¬ m ∣ a ∧ c = 1 then (2 : R) else 0) := by
  rw [distinctIndivisibleOverpartitionSeries_def]
  refine overpartitionFilter_eq_genFun
    (fun p ↦ p.parts.Nodup ∧ ∀ a ∈ p.parts, ¬ m ∣ a) _ (fun hp a ha ↦ ?_) (fun {_ p} hp ↦ ?_)
  · have hap := Multiset.mem_toFinset.mp ha
    have hc := le_antisymm (Multiset.nodup_iff_count_le_one.mp hp.1 a)
      (Multiset.count_pos.mpr hap)
    simp [hp.2 a hap, hc]
  · rw [Multiset.nodup_iff_count_le_one] at hp; push Not at hp
    by_cases hnd : ∀ a, p.parts.count a ≤ 1
    · obtain ⟨a, ha, hd⟩ := hp hnd; exact ⟨a, Multiset.mem_toFinset.mpr ha, by simp [hd]⟩
    · push Not at hnd; obtain ⟨a, ha⟩ := hnd
      have hap := Multiset.count_pos.mp (by omega : 0 < p.parts.count a)
      exact ⟨a, Multiset.mem_toFinset.mpr hap, by simp [show p.parts.count a ≠ 1 by omega]⟩

private theorem hasProd_distinctIndivisible (R : Type*) [CommRing R]
    [TopologicalSpace R] [DiscreteTopology R] (m : ℕ) :
    HasProd (fun i : ℕ ↦ if m ∣ (i + 1) then (1 : R⟦X⟧) else 1 + 2 * X ^ (i + 1))
      (distinctIndivisibleOverpartitionSeries R m) := by
  have hgf := Nat.Partition.hasProd_genFun
    (fun (a c : ℕ) ↦ if ¬ m ∣ a ∧ c = 1 then (2 : R) else 0)
  rw [← distinctIndivisibleOverpartitionSeries_eq_genFun] at hgf
  have hC2 : PowerSeries.C (2 : R) = (2 : R⟦X⟧) := map_ofNat PowerSeries.C 2
  refine hgf.congr_fun fun i ↦ ?_
  by_cases hi : m ∣ (i + 1)
  · simp [hi]
  · have ht : ∑' j : ℕ, (if ¬ m ∣ (i + 1) ∧ j + 1 = 1 then (2 : R) else 0) •
        (X : R⟦X⟧) ^ ((i + 1) * (j + 1)) = 2 * X ^ (i + 1) := by
      rw [tsum_eq_single 0 fun j hj ↦ by simp [hj],
        ite_eq_left_iff.mpr fun h ↦ absurd ⟨hi, rfl⟩ h,
        show (i + 1) * ((0 : ℕ) + 1) = i + 1 from mul_one _, PowerSeries.smul_eq_C_mul, hC2]
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hi, ht]

private theorem hasProd_expand_twoDistincts_filter (R : Type*) [CommRing R] [TopologicalSpace R]
    {m : ℕ} (hm : m ≠ 0) :
    HasProd (fun i : ℕ ↦ if m ∣ (i + 1) then 1 + 2 * X ^ (i + 1) else (1 : R⟦X⟧))
      (expand m hm (twoDistinctsSeries R)) :=
  hasProd_expand_filter_of hm (g := fun k ↦ (1 + 2 * X ^ k : R⟦X⟧))
    ((PowerSeries.hasProd_expand_comp (hasProd_twoDistinctsSeries R) m hm).congr_fun fun _ ↦ by
      rw [map_add, map_one, map_mul, map_ofNat, map_pow, PowerSeries.expand_X, ← pow_mul])

private theorem distinctIndivisibleOverpartitionSeries_mul_expand_aux (R : Type*) [CommRing R]
    [TopologicalSpace R] [DiscreteTopology R] {m : ℕ} (hm : m ≠ 0) :
    distinctIndivisibleOverpartitionSeries R m * expand m hm (twoDistinctsSeries R) =
      twoDistinctsSeries R := by
  have h12 : HasProd (fun i : ℕ ↦ (1 + 2 * X ^ (i + 1) : R⟦X⟧))
      (distinctIndivisibleOverpartitionSeries R m * expand m hm (twoDistinctsSeries R)) :=
    ((hasProd_distinctIndivisible R m).mul
      (hasProd_expand_twoDistincts_filter R hm)).congr_fun fun i ↦ by
      by_cases hi : m ∣ (i + 1)
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hi h, ite_eq_left_iff.mpr fun h ↦ absurd hi h,
          one_mul]
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hi, ite_eq_right_iff.mpr fun h ↦ absurd h hi,
          mul_one]
  ext d
  obtain ⟨_, hs1, hs2⟩ := ((eventually_coeff_of_hasProd_discrete h12 d).and
    (eventually_coeff_of_hasProd_discrete (hasProd_twoDistinctsSeries R) d)).exists
  exact hs1.symm.trans hs2

/-- Factorization of `(-2q; q)_\infty` into distinct overpartitions indivisible by `m` and
`(-2q^m; q^m)_\infty`. -/
theorem distinctIndivisibleOverpartitionSeries_mul_expand (R : Type*) [CommRing R]
    {m : ℕ} (hm : m ≠ 0) :
    distinctIndivisibleOverpartitionSeries R m * expand m hm (twoDistinctsSeries R) =
      twoDistinctsSeries R := by
  let _ : TopologicalSpace R := ⊥; have _ : DiscreteTopology R := ⟨rfl⟩
  exact distinctIndivisibleOverpartitionSeries_mul_expand_aux R hm

/-- Antidiagonal convolution formula for `\overline{D}_s(n)` when `2 ≤ s`. -/
theorem sDuplicateOverpartitionCount_eq_sum_antidiagonal {s : ℕ} (hs2 : 2 ≤ s) (n : ℕ) :
    sDuplicateOverpartitionCount s n =
      ∑ x ∈ Finset.antidiagonal n,
        distinctIndivisibleOverpartitionCount (s / 2) x.1 *
          (if (s / 2) ∣ x.2 then Nat.Partition.overpartitionCount (x.2 / (s / 2)) else 0) := by
  rw [sDuplicateOverpartitionCount_def, sDuplicateOverpartitions_def]
  simp only [distinctIndivisibleOverpartitionCount_def]
  refine card_overpartitionModSplit (by omega) (IsSDuplicate s)
    (distinctIndivisibleOverpartitions (s / 2))
    (fun _ p ↦ p.parts.Nodup ∧ ∀ a ∈ p.parts, ¬ (s / 2) ∣ a)
    (fun _ _ _ ↦ mem_distinctIndivisibleOverpartitions) (fun hp ↦ hp.2) ?_ ?_
  · intro p hp _ q hq
    refine ⟨Multiset.nodup_iff_count_le_one.mpr fun a ↦ ?_, fun a ha ↦ ?_⟩
    · by_cases haq : a ∈ q.parts
      · have hfilt : a ∈ p.parts ∧ ¬ (s / 2) ∣ a := by rwa [hq, Multiset.mem_filter] at haq
        have hcle := (isSDuplicate_iff_count_le_one s).mp hp a hfilt.1 hfilt.2
        have hcnt := hq ▸ Multiset.count_le_of_le a (Multiset.filter_le _ _)
        omega
      · simp [Multiset.count_eq_zero.mpr haq]
    · rw [hq, Multiset.mem_filter] at ha; exact ha.2
  · intro _ p₁ hp₁ p₂ p hp
    refine (isSDuplicate_iff_count_le_one s).mpr fun a _ hnd ↦ ?_
    have hnd_map : a ∉ p₂.parts.map ((s / 2) * ·) := fun h ↦ by
      obtain ⟨b, _, rfl⟩ := Multiset.mem_map.mp h; exact hnd (dvd_mul_right (s / 2) b)
    rw [hp, Multiset.count_add, Multiset.count_eq_zero.mpr hnd_map, add_zero]
    exact Multiset.nodup_iff_count_le_one.mp hp₁.1 a

/-- **Theorem 18 (series factorization, `\label{thmoverduplicate}`)**: for `2 ≤ s`,
`sDuplicateOverpartitionSeries R s = distinctIndivisibleOverpartitionSeries R (s / 2) *
expand (s / 2) _ (overpartitionSeries R)`. -/
theorem sDuplicateOverpartitionSeries_eq_distinctIndivisible_mul_expand (R : Type*) [CommRing R]
    {s : ℕ} (hs2 : 2 ≤ s) :
    sDuplicateOverpartitionSeries R s =
      distinctIndivisibleOverpartitionSeries R (s / 2) *
        expand (s / 2) (by omega) (Nat.Partition.overpartitionSeries R) := by
  ext n; rw [coeff_sDuplicateOverpartitionSeries, PowerSeries.coeff_mul,
    sDuplicateOverpartitionCount_eq_sum_antidiagonal hs2 n, Nat.cast_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Nat.cast_mul, coeff_distinctIndivisibleOverpartitionSeries, PowerSeries.coeff_expand]
  split_ifs <;> simp [Nat.Partition.coeff_overpartitionSeries]

/-- **Theorem 18 (first denominator-free product identity)**: for `2 ≤ s`,
`sDuplicateOverpartitionSeries R s` multiplied by
`(-2q^{s/2}; q^{s/2})_\infty (q^{s/2}; q^{s/2})_\infty` equals
`(-2q; q)_\infty (-q^{s/2}; q^{s/2})_\infty`. -/
theorem sDuplicateOverpartitionSeries_mul_expand_first (R : Type*) [CommRing R]
    {s : ℕ} (hs2 : 2 ≤ s) :
    sDuplicateOverpartitionSeries R s *
        (expand (s / 2) (by omega) (twoDistinctsSeries R) *
          expand (s / 2) (by omega) (pentagonalSeries R)) =
      twoDistinctsSeries R * expand (s / 2) (by omega) (Nat.Partition.distinctsSeries R) := by
  have hm : s / 2 ≠ 0 := by omega
  calc _ = (distinctIndivisibleOverpartitionSeries R (s / 2) *
          expand (s / 2) hm (twoDistinctsSeries R)) *
          (expand (s / 2) hm (Nat.Partition.overpartitionSeries R) *
            expand (s / 2) hm (pentagonalSeries R)) := by
          rw [sDuplicateOverpartitionSeries_eq_distinctIndivisible_mul_expand R hs2]; ring
    _ = _ := by
          rw [distinctIndivisibleOverpartitionSeries_mul_expand R hm,
            ← map_mul, Nat.Partition.overpartitionSeries_mul_pentagonalSeries]

/-- **Theorem 18 (second denominator-free product identity)**: for `Even s` and `4 ≤ s`,
`sDuplicateOverpartitionSeries R s` multiplied by
`(-2q^{s/2}; q^{s/2})_\infty (q^{s/2}; q^{s/2})_\infty^2` equals
`(-2q; q)_\infty (q^s; q^s)_\infty`. -/
theorem sDuplicateOverpartitionSeries_mul_expand_second (R : Type*) [CommRing R]
    {s : ℕ} (hs : Even s) (hs4 : 4 ≤ s) :
    sDuplicateOverpartitionSeries R s *
        (expand (s / 2) (by omega) (twoDistinctsSeries R) *
          expand (s / 2) (by omega) (pentagonalSeries R) ^ 2) =
      twoDistinctsSeries R * expand s (by omega) (pentagonalSeries R) := by
  have hm : s / 2 ≠ 0 := by omega
  have h2m : s / 2 * 2 = s := by obtain ⟨k, rfl⟩ := hs; omega
  calc _ = (distinctIndivisibleOverpartitionSeries R (s / 2) *
          expand (s / 2) hm (twoDistinctsSeries R)) *
          expand (s / 2) hm (Nat.Partition.overpartitionSeries R * pentagonalSeries R ^ 2) := by
          rw [sDuplicateOverpartitionSeries_eq_distinctIndivisible_mul_expand R (by omega),
            map_mul, map_pow]; ring
    _ = _ := by
          rw [distinctIndivisibleOverpartitionSeries_mul_expand R hm,
            Nat.Partition.overpartitionSeries_mul_pentagonalSeries_sq,
            ← PowerSeries.expand_mul (s / 2) hm 2 (NeZero.ne 2),
            expand_congr_left h2m (by positivity) (by omega)]

private theorem isUnit_one_add_two_X_pow (R : Type*) [CommRing R] {k : ℕ} (hk : k ≠ 0) :
    IsUnit (1 + 2 * X ^ k : R⟦X⟧) := by
  refine PowerSeries.isUnit_iff_constantCoeff.mpr ?_
  have hC2 : (2 : R⟦X⟧) = PowerSeries.C (2 : R) := (map_ofNat PowerSeries.C 2).symm
  simp [hC2, hk]

private theorem hasProd_expand_twoDistinctsSeries {R : Type*} [CommRing R] [TopologicalSpace R]
    {m : ℕ} (hm : m ≠ 0) :
    HasProd (fun n : ℕ ↦ (1 + 2 * X ^ (m * (n + 1)) : R⟦X⟧))
      (expand m hm (twoDistinctsSeries R)) :=
  (PowerSeries.hasProd_expand_comp (hasProd_twoDistinctsSeries R) m hm).congr_fun fun _ ↦ by
    rw [map_add, map_one, map_mul, map_ofNat, map_pow, PowerSeries.expand_X, ← pow_mul]

private theorem hasProd_ringInverse_one_add_two_X_pow_mul_succ {R : Type*} [CommRing R]
    [TopologicalSpace R] [DiscreteTopology R] {m : ℕ} (hm : m ≠ 0) :
    HasProd (fun n : ℕ ↦ Ring.inverse (1 + 2 * X ^ (m * (n + 1)) : R⟦X⟧))
      (Ring.inverse (expand m hm (twoDistinctsSeries R))) := by
  have hmpos : 1 ≤ m := Nat.pos_of_ne_zero hm
  have hdiv : ∀ d n : ℕ, d ≤ n →
      X ^ (d + 1) ∣ Ring.inverse (1 + 2 * X ^ (m * (n + 1)) : R⟦X⟧) - 1 := fun d n hdn ↦ by
    have hcan := Ring.mul_inverse_cancel (1 + 2 * X ^ (m * (n + 1)) : R⟦X⟧)
      (isUnit_one_add_two_X_pow R (by positivity))
    have hsub : Ring.inverse (1 + 2 * X ^ (m * (n + 1)) : R⟦X⟧) - 1 =
        -(2 * X ^ (m * (n + 1)) * Ring.inverse (1 + 2 * X ^ (m * (n + 1)) : R⟦X⟧)) := by
      calc Ring.inverse (1 + 2 * X ^ (m * (n + 1)) : R⟦X⟧) - 1
          = Ring.inverse (1 + 2 * X ^ (m * (n + 1)) : R⟦X⟧) -
              (1 + 2 * X ^ (m * (n + 1)) : R⟦X⟧) *
                Ring.inverse (1 + 2 * X ^ (m * (n + 1)) : R⟦X⟧) := by rw [hcan]
        _ = _ := by ring
    exact hsub ▸ dvd_neg.mpr (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_right (pow_dvd_pow X (by nlinarith)) _) _)
  have hp := (PowerSeries.WithPiTopology.hasProd_of_X_pow_dvd_sub_one
    (fun n ↦ Finset.range n) (fun d n hn ↦ hdiv d n (by simpa using hn))).multipliable.hasProd
  have h1 : (∏' n : ℕ, Ring.inverse (1 + 2 * X ^ (m * (n + 1)) : R⟦X⟧)) *
      expand m hm (twoDistinctsSeries R) = 1 :=
    (hp.mul (hasProd_expand_twoDistinctsSeries (R := R) hm)).unique (hasProd_one.congr_fun fun _ ↦
      Ring.inverse_mul_cancel _ (isUnit_one_add_two_X_pow R (by positivity)))
  rwa [← eq_ringInverse_of_mul_eq_one h1] at hp

private theorem overduplicate_den_inv_pow (R : Type*) [CommRing R] {m : ℕ} (hm : m ≠ 0)
    (k : ℕ) :
    (Ring.inverse (expand m hm (twoDistinctsSeries R)) *
        expand m hm (Nat.Partition.partitionSeries R) ^ k) *
      (expand m hm (twoDistinctsSeries R) * expand m hm (pentagonalSeries R) ^ k) = 1 := by
  have hu : IsUnit (expand m hm (twoDistinctsSeries R)) :=
    PowerSeries.isUnit_iff_constantCoeff.mpr (by simp)
  have hup : expand m hm (Nat.Partition.partitionSeries R) *
      expand m hm (pentagonalSeries R) = 1 := by
    rw [← map_mul, Nat.Partition.partitionSeries_mul_pentagonalSeries, map_one]
  calc _ = (Ring.inverse (expand m hm (twoDistinctsSeries R)) *
          expand m hm (twoDistinctsSeries R)) *
          (expand m hm (Nat.Partition.partitionSeries R) *
            expand m hm (pentagonalSeries R)) ^ k := by ring
    _ = 1 := by rw [Ring.inverse_mul_cancel _ hu, hup, one_pow, mul_one]

/-- **Theorem 18 (`HasProd` form)**: for `2 ≤ s`, `sDuplicateOverpartitionSeries R s` has infinite
product `\prod_{n \ge 0} (1 + 2 X^{n + 1}) (1 + X^{(s/2)(n + 1)})
((1 + 2 X^{(s/2)(n + 1)}) (1 - X^{(s/2)(n + 1)}))^{-1}`. -/
theorem hasProd_sDuplicateOverpartitionSeries (R : Type*) [CommRing R] [TopologicalSpace R]
    {s : ℕ} (hs2 : 2 ≤ s) :
    HasProd (fun n : ℕ ↦
        (1 + 2 * X ^ (n + 1)) * (1 + X ^ ((s / 2) * (n + 1))) *
          Ring.inverse ((1 + 2 * X ^ ((s / 2) * (n + 1))) *
            (1 - X ^ ((s / 2) * (n + 1)) : R⟦X⟧)))
      (sDuplicateOverpartitionSeries R s) := by
  refine hasProd_of_eventually_coeff_eq fun d ↦ ?_
  let _ : TopologicalSpace R := ⊥; have _ : DiscreteTopology R := ⟨rfl⟩
  have hm : s / 2 ≠ 0 := by omega
  have hu : IsUnit (expand (s / 2) hm (twoDistinctsSeries R)) :=
    PowerSeries.isUnit_iff_constantCoeff.mpr (by simp)
  have hlim : twoDistinctsSeries R * expand (s / 2) hm (Nat.Partition.overpartitionSeries R) *
      Ring.inverse (expand (s / 2) hm (twoDistinctsSeries R)) =
      sDuplicateOverpartitionSeries R s := by
    nth_rw 1 [← distinctIndivisibleOverpartitionSeries_mul_expand R hm]
    rw [mul_right_comm _ (expand (s / 2) hm (twoDistinctsSeries R)),
      mul_assoc _ (expand (s / 2) hm (twoDistinctsSeries R)), Ring.mul_inverse_cancel _ hu,
      mul_one, ← sDuplicateOverpartitionSeries_eq_distinctIndivisible_mul_expand R hs2]
  have hmul' : HasProd (fun n : ℕ ↦ (1 + 2 * X ^ (n + 1)) * (1 + X ^ ((s / 2) * (n + 1))) *
        Ring.inverse ((1 + 2 * X ^ ((s / 2) * (n + 1))) *
          (1 - X ^ ((s / 2) * (n + 1)) : R⟦X⟧)))
      (twoDistinctsSeries R * expand (s / 2) hm (Nat.Partition.overpartitionSeries R) *
        Ring.inverse (expand (s / 2) hm (twoDistinctsSeries R))) :=
    (((hasProd_twoDistinctsSeries R).mul (PowerSeries.hasProd_expand_comp
        (Nat.Partition.hasProd_overpartitionSeries R) (s / 2) hm)).mul
      (hasProd_ringInverse_one_add_two_X_pow_mul_succ (R := R) hm)).congr_fun fun n ↦ by
      have hu_n1 : IsUnit (1 - X ^ (n + 1) : R⟦X⟧) :=
        PowerSeries.isUnit_iff_constantCoeff.mpr (by simp)
      have hu1 := isUnit_one_add_two_X_pow R (by positivity : (s / 2) * (n + 1) ≠ 0)
      have hu2 : IsUnit (1 - X ^ ((s / 2) * (n + 1)) : R⟦X⟧) :=
        PowerSeries.isUnit_iff_constantCoeff.mpr
          (by simp [show (s / 2) * (n + 1) ≠ 0 by positivity])
      rw [map_mul, map_add, map_one, map_pow, PowerSeries.expand_X, ← pow_mul,
        expand_ringInverse_of_isUnit hm hu_n1, map_sub, map_one, map_pow, PowerSeries.expand_X,
        ← pow_mul, ringInverse_mul_eq_mul_ringInverse hu1 hu2]; ring
  rw [hlim] at hmul'; exact eventually_coeff_of_hasProd_discrete hmul' d

/-- **Theorem 18 (first `tprod` form, `\label{thmoverduplicate}`)**: over a Hausdorff commutative
ring `R`, for `2 ≤ s`, `sDuplicateOverpartitionSeries R s` equals
`((-2q; q)_\infty (-q^{s/2}; q^{s/2})_\infty) /
((-2q^{s/2}; q^{s/2})_\infty (q^{s/2}; q^{s/2})_\infty)`. -/
theorem sDuplicateOverpartitionSeries_eq_tprod (R : Type*) [CommRing R] [TopologicalSpace R]
    [T2Space R] {s : ℕ} (hs2 : 2 ≤ s) :
    sDuplicateOverpartitionSeries R s =
      ((∏' n : ℕ, (1 + 2 * X ^ (n + 1))) * (∏' n : ℕ, (1 + X ^ ((s / 2) * (n + 1))))) *
        Ring.inverse ((∏' n : ℕ, (1 + 2 * X ^ ((s / 2) * (n + 1)))) *
          (∏' n : ℕ, (1 - X ^ ((s / 2) * (n + 1))))) := by
  have hm : s / 2 ≠ 0 := by omega
  have hinv := overduplicate_den_inv_pow R hm 1
  simp only [pow_one] at hinv
  rw [← twoDistinctsSeries_eq_tprod R, (hasProd_expand_twoDistinctsSeries (R := R) hm).tprod_eq,
    (hasProd_one_add_X_pow_mul_succ (R := R) hm).tprod_eq,
    (hasProd_one_sub_X_pow_mul_succ (R := R) hm).tprod_eq]
  exact eq_mul_ringInverse_of_mul_eq (sDuplicateOverpartitionSeries_mul_expand_first R hs2) hinv

/-- **Theorem 18 (second `tprod` form, `\label{thmoverduplicate}`)**: over a Hausdorff commutative
ring `R`, for `Even s` and `4 ≤ s`, `sDuplicateOverpartitionSeries R s` equals
`((-2q; q)_\infty (q^s; q^s)_\infty) /
((-2q^{s/2}; q^{s/2})_\infty (q^{s/2}; q^{s/2})_\infty^2)`. -/
theorem sDuplicateOverpartitionSeries_eq_tprod_alt (R : Type*) [CommRing R] [TopologicalSpace R]
    [T2Space R] {s : ℕ} (hs : Even s) (hs4 : 4 ≤ s) :
    sDuplicateOverpartitionSeries R s =
      ((∏' n : ℕ, (1 + 2 * X ^ (n + 1))) * (∏' n : ℕ, (1 - X ^ (s * (n + 1))))) *
        Ring.inverse ((∏' n : ℕ, (1 + 2 * X ^ ((s / 2) * (n + 1)))) *
          (∏' n : ℕ, (1 - X ^ ((s / 2) * (n + 1)))) ^ 2) := by
  have hm : s / 2 ≠ 0 := by omega
  rw [← twoDistinctsSeries_eq_tprod R, (hasProd_expand_twoDistinctsSeries (R := R) hm).tprod_eq,
    (hasProd_one_sub_X_pow_mul_succ (R := R) (by omega : s ≠ 0)).tprod_eq,
    (hasProd_one_sub_X_pow_mul_succ (R := R) hm).tprod_eq]
  exact eq_mul_ringInverse_of_mul_eq (sDuplicateOverpartitionSeries_mul_expand_second R hs hs4)
    (overduplicate_den_inv_pow R hm 2)

/-- **Theorem 18 (field quotient forms)**: over a Hausdorff field `K`, both infinite product
representations hold with `⁻¹`. -/
theorem sDuplicateOverpartitionSeries_eq_tprod_inv (K : Type*) [Field K] [TopologicalSpace K]
    [T2Space K] {s : ℕ} (hs : Even s) (hs4 : 4 ≤ s) :
    sDuplicateOverpartitionSeries K s =
        ((∏' n : ℕ, (1 + 2 * X ^ (n + 1))) * (∏' n : ℕ, (1 + X ^ ((s / 2) * (n + 1))))) *
          ((∏' n : ℕ, (1 + 2 * X ^ ((s / 2) * (n + 1)))) *
            (∏' n : ℕ, (1 - X ^ ((s / 2) * (n + 1)))))⁻¹ ∧
      sDuplicateOverpartitionSeries K s =
        ((∏' n : ℕ, (1 + 2 * X ^ (n + 1))) * (∏' n : ℕ, (1 - X ^ (s * (n + 1))))) *
          ((∏' n : ℕ, (1 + 2 * X ^ ((s / 2) * (n + 1)))) *
            (∏' n : ℕ, (1 - X ^ ((s / 2) * (n + 1)))) ^ 2)⁻¹ := by
  have hm : s / 2 ≠ 0 := by omega
  have hexp := (hasProd_expand_twoDistinctsSeries (R := K) hm).tprod_eq
  have hpm := (hasProd_one_sub_X_pow_mul_succ (R := K) hm).tprod_eq
  refine ⟨?_, ?_⟩
  · have hinv := overduplicate_den_inv_pow K hm 1
    simp only [pow_one] at hinv; rw [← hexp, ← hpm] at hinv
    rw [sDuplicateOverpartitionSeries_eq_tprod K (by omega),
      ringInverse_eq_inv_of_mul_eq_one hinv]
  · have hinv := overduplicate_den_inv_pow K hm 2; rw [← hexp, ← hpm] at hinv
    rw [sDuplicateOverpartitionSeries_eq_tprod_alt K hs hs4,
      ringInverse_eq_inv_of_mul_eq_one hinv]

end Theorem18Overduplicate

end Papers.arxiv_2408_13589

end
