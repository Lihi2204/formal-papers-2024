module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ariel Edery, "Two types of series
   expansions valid at strong coupling", arXiv:2406.01454 (v1),
   https://arxiv.org/abs/2406.01454, DOI: https://doi.org/10.1007/JHEP09(2024)063. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.Enumerative.Partition.Basic
public import Mathlib.Data.Nat.Choose.Multinomial
public import Papers.arxiv_2406_01454.HypergeometricGenerating
public import Papers.arxiv_2406_01454.SecondSeriesConvergence

import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Data.Fintype.Perm
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Combinatorics.Enumerative.Partition.Basic

/-!
# Integer-Partition and `f`-Table Combinatorics for the Second Series

Formalization of the general `Â^m` integer-partition expansion and the foundational `f`-table,
edge-multiplicity parity, and vertex-disjoint block placement combinatorics for the second
(strong-coupling) series of Ariel Edery, *Two types of series expansions valid at strong coupling*
(`arXiv:2406.01454v1`), proven under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2406_01454

open MeasureTheory

/-! ### 1. General `Â^m` Expansion via Integer Partitions -/

/-- Number of distinct permutations `P[Q]` of the parts of an integer partition
`Q : Nat.Partition m`. -/
def partitionPermCount {m : ℕ} (Q : Nat.Partition m) : ℕ :=
  Q.parts.card.factorial / ∏ c ∈ Q.parts.toFinset, (Q.parts.count c).factorial

/-- Unfolding lemma for `partitionPermCount`. -/
theorem partitionPermCount_def {m : ℕ} (Q : Nat.Partition m) :
    partitionPermCount Q =
      Q.parts.card.factorial / ∏ c ∈ Q.parts.toFinset, (Q.parts.count c).factorial := by rfl

/-- Set-partition multinomial factor `F` associated with an integer partition
`Q : Nat.Partition m`. -/
def partitionFactor {m : ℕ} (Q : Nat.Partition m) : ℕ :=
  m.factorial /
    ((Q.parts.map Nat.factorial).prod * ∏ c ∈ Q.parts.toFinset, (Q.parts.count c).factorial)

/-- Unfolding lemma for `partitionFactor`. -/
theorem partitionFactor_def {m : ℕ} (Q : Nat.Partition m) :
    partitionFactor Q =
      m.factorial /
        ((Q.parts.map Nat.factorial).prod *
          ∏ c ∈ Q.parts.toFinset, (Q.parts.count c).factorial) := by rfl

/-- Decreasingly sorted `i`-th part of an integer partition `Q : Nat.Partition m`. -/
def sortedPartsFun {m : ℕ} (Q : Nat.Partition m) (i : Fin Q.parts.card) : ℕ :=
  (Q.parts.sort (· ≥ ·))[i.val]'(by rw [Multiset.length_sort]; exact i.isLt)

/-- Unfolding lemma for `sortedPartsFun`. -/
theorem sortedPartsFun_def {m : ℕ} (Q : Nat.Partition m) (i : Fin Q.parts.card) :
    sortedPartsFun Q i =
      (Q.parts.sort (· ≥ ·))[i.val]'(by rw [Multiset.length_sort]; exact i.isLt) := by rfl

private lemma wreath_factorial_dvd {k d : ℕ} (hd : 1 ≤ d) :
    k.factorial * (d.factorial) ^ k ∣ (k * d).factorial := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hpred : (k + 1) * d = (k * d + (d - 1)) + 1 := by rw [Nat.succ_mul]; omega
    have hd_eq : d.factorial = d * (d - 1).factorial := by
      cases d with | zero => omega | succ d' => exact Nat.factorial_succ d'
    have hstep : (k + 1) * d.factorial * (k * d).factorial ∣ ((k + 1) * d).factorial := by
      rw [show (k + 1) * d.factorial * (k * d).factorial =
          (k + 1) * d * ((k * d).factorial * (d - 1).factorial) by rw [hd_eq]; ring,
        hpred, Nat.factorial_succ, ← hpred]
      exact Nat.mul_dvd_mul_left _ (Nat.factorial_mul_factorial_dvd_factorial_add (k * d) (d - 1))
    rw [show (k + 1).factorial * (d.factorial) ^ (k + 1) =
      (k + 1) * d.factorial * (k.factorial * (d.factorial) ^ k) by
        rw [Nat.factorial_succ, pow_succ]; ring]
    exact (Nat.mul_dvd_mul_left ((k + 1) * d.factorial) ih).trans hstep

private lemma partitionFactor_denom_dvd {m : ℕ} (Q : Nat.Partition m) :
    ((Q.parts.map Nat.factorial).prod *
      ∏ c ∈ Q.parts.toFinset, (Q.parts.count c).factorial) ∣ m.factorial := by
  rw [Finset.prod_multiset_map_count Q.parts Nat.factorial, ← Finset.prod_mul_distrib]
  have hsum : ∑ c ∈ Q.parts.toFinset, Q.parts.count c * c = m := by
    simpa [smul_eq_mul, Q.parts_sum] using (Finset.sum_multiset_count Q.parts).symm
  refine (Finset.prod_dvd_prod_of_dvd _ _ fun c hc ↦ ?_).trans
    (hsum ▸ Nat.prod_factorial_dvd_factorial_sum Q.parts.toFinset fun c ↦ Q.parts.count c * c)
  rw [mul_comm]; exact wreath_factorial_dvd (Q.parts_pos (Multiset.mem_toFinset.mp hc))

/-- Multiplicative identity for `partitionPermCount`. -/
theorem partitionPermCount_mul_prod_count_factorial {m : ℕ} (Q : Nat.Partition m) :
    partitionPermCount Q * (∏ c ∈ Q.parts.toFinset, (Q.parts.count c).factorial) =
      Q.parts.card.factorial := by
  rw [partitionPermCount_def, ← Multiset.toFinset_sum_count_eq Q.parts]
  exact Nat.div_mul_cancel (Nat.prod_factorial_dvd_factorial_sum Q.parts.toFinset Q.parts.count)

/-- Multiplicative identity for `partitionFactor`. -/
theorem partitionFactor_mul_denom {m : ℕ} (Q : Nat.Partition m) :
    partitionFactor Q *
        ((Q.parts.map Nat.factorial).prod *
          ∏ c ∈ Q.parts.toFinset, (Q.parts.count c).factorial) = m.factorial := by
  rw [partitionFactor_def]; exact Nat.div_mul_cancel (partitionFactor_denom_dvd Q)

/-- Real identity relating `partitionFactor` to `(m! / ∏ c!) * (P[Q] / q!)`. -/
theorem partitionFactor_eq_paper {m : ℕ} (Q : Nat.Partition m) :
    (partitionFactor Q : ℝ) =
      (m.factorial : ℝ) / ((Q.parts.map Nat.factorial).prod : ℝ) *
        ((partitionPermCount Q : ℝ) / (Q.parts.card.factorial : ℝ)) := by
  have hp : ((Q.parts.map Nat.factorial).prod : ℝ) ≠ 0 := by
    exact_mod_cast Multiset.prod_ne_zero fun h ↦ by
      rcases Multiset.mem_map.mp h with ⟨c, _, hc⟩; exact Nat.factorial_ne_zero c hc
  have h1 : (partitionPermCount Q : ℝ) *
      ((∏ c ∈ Q.parts.toFinset, (Q.parts.count c).factorial : ℕ) : ℝ) =
      (Q.parts.card.factorial : ℝ) := by
    exact_mod_cast partitionPermCount_mul_prod_count_factorial Q
  have hperm_ne : (partitionPermCount Q : ℝ) ≠ 0 := fun h0 ↦ by
    rw [h0, zero_mul] at h1; exact (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)) h1.symm
  have h2 : (partitionFactor Q : ℝ) *
      (((Q.parts.map Nat.factorial).prod : ℝ) *
        ((∏ c ∈ Q.parts.toFinset, (Q.parts.count c).factorial : ℕ) : ℝ)) =
      (m.factorial : ℝ) := by exact_mod_cast partitionFactor_mul_denom Q
  have hq : (Q.parts.card.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [← h2, ← h1]; field_simp

/-- Benchmark check on the partition `{3, 1, 1}` of `m = 5`: `P[{3, 1, 1}] = 3` and `F = 10`. -/
theorem partitionFactor_five_311 :
    let Q : Nat.Partition 5 := Nat.Partition.ofSums 5 {3, 1, 1} rfl
    partitionPermCount Q = 3 ∧ partitionFactor Q = 10 := by
  intro Q
  have hparts : Q.parts = {3, 1, 1} := by simp [Q, Nat.Partition.ofSums, Multiset.filter_eq_self]
  rw [partitionPermCount_def, partitionFactor_def, hparts]; decide

/-- The integer partition of `m` induced by the non-empty fiber sizes of a tuple `f : Fin m → α`. -/
def fiberPartition {m : ℕ} {α : Type*} [DecidableEq α] (f : Fin m → α) :
    Nat.Partition m where
  parts := ((Finset.univ : Finset (Fin m)).image f).val.map
    fun a ↦ (Finset.univ.filter (fun j ↦ f j = a)).card
  parts_pos := by
    intro _ hc; rcases Multiset.mem_map.mp hc with ⟨a, ha, rfl⟩
    rcases Finset.mem_image.mp (Finset.mem_def.mpr ha) with ⟨j, _, rfl⟩
    exact Finset.card_pos.mpr ⟨j, by simp⟩
  parts_sum := by
    change ∑ a ∈ (Finset.univ : Finset (Fin m)).image f,
      (Finset.univ.filter (fun j ↦ f j = a)).card = m
    simpa using (Finset.card_eq_sum_card_fiberwise (f := f) (s := Finset.univ)
      (t := (Finset.univ : Finset (Fin m)).image f)
      (fun _ hj ↦ Finset.mem_image_of_mem f hj)).symm

/-- Unfolding lemma for the underlying multiset of parts of `fiberPartition`. -/
theorem fiberPartition_parts {m : ℕ} {α : Type*} [DecidableEq α] (f : Fin m → α) :
    (fiberPartition f).parts =
      ((Finset.univ : Finset (Fin m)).image f).val.map
        fun a ↦ (Finset.univ.filter (fun j ↦ f j = a)).card := by rfl

/-- Product of factorials over `Fin M` restricted to nonzero entries. -/
theorem prod_factorial_eq_filter_ne_zero {M : ℕ} (w : Fin M → ℕ) :
    ∏ v : Fin M, (w v).factorial =
      ((Finset.univ.filter fun v : Fin M ↦ w v ≠ 0).val.map (Nat.factorial ∘ w)).prod := by
  have h0 : ∏ v ∈ Finset.univ.filter (fun v : Fin M ↦ ¬ w v ≠ 0), (w v).factorial = 1 :=
    Finset.prod_eq_one fun v hv ↦ by
      rw [show w v = 0 by simpa using (Finset.mem_filter.mp hv).2]; rfl
  rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun v ↦ w v ≠ 0), h0, mul_one]
  rfl

/-- Mapping `sortedPartsFun Q` over `Fin Q.parts.card` recovers `Q.parts`, and it is antitone. -/
theorem multiset_map_sortedPart {m : ℕ} (Q : Nat.Partition m) :
    Multiset.map (sortedPartsFun Q) Finset.univ.val = Q.parts ∧ Antitone (sortedPartsFun Q) := by
  have hofFn : List.ofFn (sortedPartsFun Q) = Q.parts.sort (· ≥ ·) := List.ext_getElem
    (by rw [List.length_ofFn, Multiset.length_sort]) fun _ _ _ ↦ List.getElem_ofFn _
  have hval : (Finset.univ : Finset (Fin Q.parts.card)).val = ↑(List.finRange Q.parts.card) := rfl
  refine ⟨by rw [hval, Multiset.map_coe, ← List.ofFn_eq_map, hofFn, Multiset.sort_eq],
    fun i j hij ↦ (eq_or_lt_of_le hij).elim (fun h ↦ h ▸ le_rfl) fun hlt ↦ ?_⟩
  have hp := Q.parts.pairwise_sort (· ≥ ·); rw [← hofFn, List.pairwise_iff_getElem] at hp
  simpa using hp i.val j.val (by simp) (by simp) hlt

/-- Every entry of `sortedPartsFun Q` is strictly positive. -/
theorem sortedPartsFun_pos {m : ℕ} (Q : Nat.Partition m) (i : Fin Q.parts.card) :
    0 < sortedPartsFun Q i :=
  Q.parts_pos ((Multiset.mem_sort _).mp (List.getElem_mem _))

/-- The sum of `sortedPartsFun Q` over `Fin Q.parts.card` equals `m`. -/
theorem sortedPartsFun_sum {m : ℕ} (Q : Nat.Partition m) :
    ∑ i : Fin Q.parts.card, sortedPartsFun Q i = m := by
  change (Multiset.map (sortedPartsFun Q) Finset.univ.val).sum = m
  rw [(multiset_map_sortedPart Q).1, Q.parts_sum]

/-- Any tuple `c : Fin Q.parts.card → ℕ` whose multiset of values equals `Q.parts` is a
permutation of `sortedPartsFun Q`. -/
theorem exists_perm_of_multiset_map_eq {m : ℕ} (Q : Nat.Partition m)
    {c : Fin Q.parts.card → ℕ} (hc : Multiset.map c Finset.univ.val = Q.parts) :
    ∃ τ : Equiv.Perm (Fin Q.parts.card), sortedPartsFun Q ∘ τ = c := by
  rcases multiset_map_sortedPart Q with ⟨hcA_map, hcA_anti⟩; let σ := Tuple.sortDesc c
  have hval : (Finset.univ : Finset (Fin Q.parts.card)).val = ↑(List.finRange Q.parts.card) := rfl
  have hperm : List.Perm (List.ofFn (c ∘ σ)) (List.ofFn (sortedPartsFun Q)) :=
    (σ.ofFn_comp_perm c).trans <| by
      rw [← Multiset.coe_eq_coe, List.ofFn_eq_map, List.ofFn_eq_map, ← Multiset.map_coe,
        ← Multiset.map_coe, ← hval, hc, hcA_map]
  have hfn : c ∘ σ = sortedPartsFun Q := List.ofFn_injective <|
    hperm.eq_of_pairwise' (Tuple.antitone_sortDesc c).sortedGE_ofFn.pairwise
      hcA_anti.sortedGE_ofFn.pairwise
  exact ⟨σ.symm, funext fun i ↦ by simpa using (congrFun hfn (σ.symm i)).symm⟩

/-- Size of the permutation stabilizer of `sortedPartsFun Q` equals `∏ c, (mult_Q(c))!`. -/
theorem card_perm_stabilizer_sort {m : ℕ} (Q : Nat.Partition m) :
    (Finset.univ.filter fun σ : Equiv.Perm (Fin Q.parts.card) ↦
      sortedPartsFun Q ∘ σ = sortedPartsFun Q).card =
      ∏ c ∈ Q.parts.toFinset, (Q.parts.count c).factorial := by
  set cA := sortedPartsFun Q
  have hmem (i : Fin Q.parts.card) : cA i ∈ Q.parts.toFinset :=
    Multiset.mem_toFinset.mpr ((Multiset.mem_sort _).mp (List.getElem_mem _))
  have hfib_card (c : ↥Q.parts.toFinset) :
      Fintype.card {i : Fin Q.parts.card // cA i = c.val} = Q.parts.count c.val := by
    have hm := congrArg (Multiset.count c.val) (multiset_map_sortedPart Q).1
    rw [Multiset.count_map] at hm
    simpa [Fintype.card_subtype, Finset.card_def, eq_comm] using hm.symm
  rw [← Finset.prod_coe_sort, show (∏ c : ↥Q.parts.toFinset, (Q.parts.count c.val).factorial) =
      (Finset.univ : Finset (∀ c : ↥Q.parts.toFinset,
        Equiv.Perm {i : Fin Q.parts.card // cA i = c.val})).card by
      simp [Fintype.card_pi, Fintype.card_perm, hfib_card]]
  refine Finset.card_bij
    (fun σ hσ c ↦
      ⟨fun x ↦ ⟨σ x.1, by simpa using (congrFun (Finset.mem_filter.mp hσ).2 x.1).trans x.2⟩,
       fun x ↦ ⟨σ.symm x.1, by
         have h := congrFun (Finset.mem_filter.mp hσ).2 (σ.symm x.1)
         simpa using h.symm.trans (by simpa using x.2)⟩,
       fun x ↦ Subtype.ext (σ.symm_apply_apply x.1),
       fun x ↦ Subtype.ext (σ.apply_symm_apply x.1)⟩)
    (fun _ _ ↦ Finset.mem_univ _)
    (fun σ₁ _ σ₂ _ h ↦ Equiv.ext fun i ↦
      congrArg Subtype.val (Equiv.congr_fun (congrFun h ⟨cA i, hmem i⟩) ⟨i, rfl⟩))
    (fun f _ ↦ ?_)
  let g (i : Fin Q.parts.card) : Fin Q.parts.card := (f ⟨cA i, hmem i⟩ ⟨i, rfl⟩).1
  let g' (i : Fin Q.parts.card) : Fin Q.parts.card := ((f ⟨cA i, hmem i⟩).symm ⟨i, rfl⟩).1
  have hfg (c : ↥Q.parts.toFinset) (x : {i // cA i = c.val}) : g x.1 = (f c x).1 := by
    rcases c with ⟨v, hv⟩; rcases x with ⟨i, hi⟩; dsimp only at hi; subst hi; rfl
  have hfg' (c : ↥Q.parts.toFinset) (x : {i // cA i = c.val}) : g' x.1 = ((f c).symm x).1 := by
    rcases c with ⟨v, hv⟩; rcases x with ⟨i, hi⟩; dsimp only at hi; subst hi; rfl
  let σ : Equiv.Perm (Fin Q.parts.card) := ⟨g, g',
    fun i ↦ by rw [hfg' ⟨cA i, hmem i⟩ (f ⟨cA i, hmem i⟩ ⟨i, rfl⟩)]; simp,
    fun i ↦ by rw [hfg ⟨cA i, hmem i⟩ ((f ⟨cA i, hmem i⟩).symm ⟨i, rfl⟩)]; simp⟩
  refine ⟨σ, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      funext fun i ↦ (f ⟨cA i, hmem i⟩ ⟨i, rfl⟩).2⟩,
    funext fun c ↦ Equiv.ext fun x ↦ Subtype.ext (hfg c x)⟩

/-- Integer partition of `m` formed by the nonzero entries of a count vector `w : Fin M → ℕ`
(defaulting to `Nat.Partition.indiscrete m` when `∑ v, w v ≠ m`). -/
def multisetPartition {m M : ℕ} (w : Fin M → ℕ) : Nat.Partition m :=
  if h : ∑ v : Fin M, w v = m then
    { parts := (Finset.univ.filter fun v ↦ w v ≠ 0).val.map w
      parts_pos := by
        intro _ hc; rcases Multiset.mem_map.mp hc with ⟨v, hv, rfl⟩
        exact Nat.pos_of_ne_zero (Finset.mem_filter.mp (Finset.mem_def.mpr hv)).2
      parts_sum := by
        change ∑ v ∈ Finset.univ.filter (fun v ↦ w v ≠ 0), w v = m
        rwa [Finset.sum_filter_ne_zero] }
  else Nat.Partition.indiscrete m

/-- Underlying multiset of parts of `multisetPartition w` when `∑ v, w v = m`. -/
theorem multisetPartition_parts_of_sum {m M : ℕ} {w : Fin M → ℕ} (h : ∑ v : Fin M, w v = m) :
    (multisetPartition (m := m) w).parts = (Finset.univ.filter fun v ↦ w v ≠ 0).val.map w := by
  dsimp only [multisetPartition]; simp only [h, ↓reduceDIte]

/-- Multinomial sum over count vectors `w ∈ piAntidiag univ m` with `multisetPartition w = Q`
reduces to `partitionFactor Q` times the sum over embeddings `Fin Q.parts.card ↪ Fin M`. -/
theorem sum_piAntidiag_partition_eq {m M : ℕ} (Q : Nat.Partition m) (Φ : (Fin M → ℕ) → ℝ) :
    ∑ w ∈ (Finset.piAntidiag (Finset.univ : Finset (Fin M)) m).filter
        (fun w ↦ multisetPartition (m := m) w = Q),
        (Nat.multinomial Finset.univ w : ℝ) * Φ w =
      (partitionFactor Q : ℝ) *
        ∑ g : Fin Q.parts.card ↪ Fin M,
          Φ (fun v ↦ ∑ i ∈ Finset.univ.filter (fun i ↦ g i = v), sortedPartsFun Q i) := by
  set q := Q.parts.card; set cA := sortedPartsFun Q
  set CW := (Finset.piAntidiag (Finset.univ : Finset (Fin M)) m).filter
    fun w ↦ multisetPartition (m := m) w = Q
  let embProf : (Fin q ↪ Fin M) → (Fin M → ℕ) :=
    fun g v ↦ ∑ i ∈ Finset.univ.filter (fun i ↦ g i = v), cA i
  have hemb_val (g : Fin q ↪ Fin M) (i : Fin q) : embProf g (g i) = cA i := by
    dsimp only [embProf]
    rw [show Finset.univ.filter (fun i' ↦ g i' = g i) = {i} by ext i'; simp [g.injective.eq_iff],
      Finset.sum_singleton]
  have hcA_pos (i : Fin q) : 0 < cA i := sortedPartsFun_pos Q i
  have hemb_map (g : Fin q ↪ Fin M) : embProf g ∈ CW := by
    have hsupp : Finset.univ.filter (fun v ↦ embProf g v ≠ 0) = Finset.univ.map g := by
      ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
      exact ⟨fun hv ↦ by_contra fun hno ↦ hv <| Finset.sum_eq_zero fun i hi ↦
        absurd ⟨i, (Finset.mem_filter.mp hi).2⟩ hno,
        fun ⟨i, hi⟩ ↦ by rw [← hi, hemb_val g i]; exact (hcA_pos i).ne'⟩
    have hparts : (Finset.univ.filter fun v ↦ embProf g v ≠ 0).val.map (embProf g) = Q.parts := by
      rw [hsupp, Finset.map_val, Multiset.map_map,
        show embProf g ∘ g = cA from funext (hemb_val g), (multiset_map_sortedPart Q).1]
    have hsum : ∑ v : Fin M, embProf g v = m := by
      rw [← Finset.sum_filter_ne_zero]
      change ((Finset.univ.filter fun v ↦ embProf g v ≠ 0).val.map (embProf g)).sum = m
      rw [hparts, Q.parts_sum]
    exact Finset.mem_filter.mpr ⟨Finset.mem_piAntidiag.mpr ⟨hsum, fun _ _ ↦ Finset.mem_univ _⟩,
      Nat.Partition.ext (by rw [multisetPartition_parts_of_sum hsum, hparts])⟩
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := CW) (g := embProf)
    (fun g _ ↦ hemb_map g), Finset.mul_sum]
  refine Finset.sum_congr rfl fun w hw ↦ ?_
  rw [Finset.sum_congr rfl (fun g hg ↦ show Φ (embProf g) = Φ w by
      rw [(Finset.mem_filter.mp hg).2]),
    Finset.sum_const, nsmul_eq_mul, ← mul_assoc]
  congr 1
  rcases Finset.mem_filter.mp hw with ⟨hw_pi, hw_part⟩
  have hw_sum : ∑ v : Fin M, w v = m := (Finset.mem_piAntidiag.mp hw_pi).1
  have hw_parts : (Finset.univ.filter fun v ↦ w v ≠ 0).val.map w = Q.parts := by
    rw [← multisetPartition_parts_of_sum hw_sum, hw_part]
  have hcard_g : (Finset.univ.filter (fun g ↦ embProf g = w)).card =
      ∏ c ∈ Q.parts.toFinset, (Q.parts.count c).factorial := by
    set S := Finset.univ.filter (fun v ↦ w v ≠ 0)
    have hS_card : S.card = q := by simpa using congrArg Multiset.card hw_parts
    have hex_g₀ : ∃ g₀ : Fin q ↪ Fin M, embProf g₀ = w := by
      let eS : Fin q ≃ ↥S := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hS_card])).symm
      have hmap_w : Multiset.map (fun i : Fin q ↦ w (eS i).val) Finset.univ.val = Q.parts := by
        rw [← hw_parts, ← show Multiset.map Subtype.val (Finset.univ : Finset ↥S).val = S.val by
          rw [Finset.univ_eq_attach, Finset.attach_val, Multiset.attach_map_val], Multiset.map_map,
          ← show Multiset.map eS Finset.univ.val = Finset.univ.val by simp, Multiset.map_map]; rfl
      rcases exists_perm_of_multiset_map_eq Q hmap_w with ⟨σ₀, hσ₀⟩
      let g₀ : Fin q ↪ Fin M :=
        ⟨fun i ↦ (eS (σ₀.symm i)).val, fun _ _ h ↦ σ₀.symm.injective (eS.injective (Subtype.ext h))⟩
      refine ⟨g₀, funext fun v ↦ ?_⟩
      by_cases hv : v ∈ S
      · obtain ⟨j, hj⟩ := eS.surjective ⟨v, hv⟩
        have hgv : g₀ (σ₀ j) = v := by
          change (eS (σ₀.symm (σ₀ j))).val = v; rw [Equiv.symm_apply_apply]; exact congrArg _ hj
        rw [← hgv, hemb_val g₀ (σ₀ j), hgv]; have hσj := congrFun hσ₀ j; rwa [hj] at hσj
      · rw [show w v = 0 by
          rw [Finset.mem_filter] at hv; push Not at hv; exact hv (Finset.mem_univ v)]
        exact Finset.sum_eq_zero fun i hi ↦
          absurd ((Finset.mem_filter.mp hi).2 ▸ (eS (σ₀.symm i)).2) hv
    rcases hex_g₀ with ⟨g₀, rfl⟩
    rw [← card_perm_stabilizer_sort Q]; symm
    refine Finset.card_bij (fun (σ : Equiv.Perm (Fin q)) _ ↦ σ.toEmbedding.trans g₀)
      (fun σ hσ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, funext fun v ↦
        Finset.sum_bij (fun i _ ↦ σ i)
          (fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩)
          (fun _ _ _ _ h ↦ σ.injective h)
          (fun j hj ↦ ⟨σ.symm j, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            by simp [(Finset.mem_filter.mp hj).2]⟩, by simp⟩)
          (fun i _ ↦ (congrFun (Finset.mem_filter.mp hσ).2 i).symm)⟩)
      (fun _ _ _ _ h ↦ Equiv.ext fun i ↦ g₀.injective (DFunLike.congr_fun h i))
      (fun (g : Fin q ↪ Fin M) hg ↦ ?_)
    have hrange (i : Fin q) : ∃ j : Fin q, g₀ j = g i := by_contra fun hno ↦ by
      push Not at hno
      have : embProf g₀ (g i) = 0 := Finset.sum_eq_zero fun j hj ↦
        absurd (Finset.mem_filter.mp hj).2 (hno j)
      have := hemb_val g i; have := congrFun (Finset.mem_filter.mp hg).2 (g i); have := hcA_pos i
      omega
    let fσ (i : Fin q) : Fin q := Classical.choose (hrange i)
    have hfσ_eq (i : Fin q) : g₀ (fσ i) = g i := Classical.choose_spec (hrange i)
    let σ : Equiv.Perm (Fin q) := Equiv.ofBijective fσ <|
      Finite.injective_iff_bijective.mp fun _ _ h ↦
        g.injective ((hfσ_eq _).symm.trans ((congrArg g₀ h).trans (hfσ_eq _)))
    refine ⟨σ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, funext fun i ↦ ?_⟩,
      DFunLike.ext _ _ hfσ_eq⟩
    have h1 := hemb_val g₀ (σ i); rw [show g₀ (σ i) = g i from hfσ_eq i] at h1
    exact h1.symm.trans ((congrFun (Finset.mem_filter.mp hg).2 (g i)).symm.trans (hemb_val g i))
  rw [hcard_g]
  have hw_prod : ∏ v : Fin M, (w v).factorial = (Q.parts.map Nat.factorial).prod := by
    rw [prod_factorial_eq_filter_ne_zero w, ← Multiset.map_map, hw_parts]
  have hp_pos : 0 < (Q.parts.map Nat.factorial).prod :=
    Nat.pos_of_ne_zero (Multiset.prod_ne_zero fun h ↦ by
      rcases Multiset.mem_map.mp h with ⟨x, _, hx⟩; exact Nat.factorial_ne_zero x hx)
  have hspec := Nat.multinomial_spec (Finset.univ : Finset (Fin M)) w
  rw [hw_sum, hw_prod] at hspec
  exact_mod_cast Nat.mul_left_cancel hp_pos <| by
    rw [hspec, ← partitionFactor_mul_denom Q]; ring

private lemma card_tuples_with_fiber_eq {m M : ℕ} {w : Fin M → ℕ}
    (hw : w ∈ Finset.piAntidiag (Finset.univ : Finset (Fin M)) m) :
    (Finset.univ.filter fun f : Fin m → Fin M ↦
      (fun v ↦ (Finset.univ.filter fun j ↦ f j = v).card) = w).card =
      Nat.multinomial Finset.univ w := by
  let toF : (Fin M → ℕ) → (Fin M →₀ ℕ) := fun c ↦ Finsupp.indicator Finset.univ fun i _ ↦ c i
  have htoF_inj : Function.Injective toF := fun c₁ c₂ h ↦ funext fun v ↦ by
    simpa [toF, Finsupp.indicator] using DFunLike.congr_fun h v
  have hpow : (∑ v : Fin M, (MvPolynomial.X v : MvPolynomial (Fin M) ℕ)) ^ m =
      ∑ f : Fin m → Fin M, MvPolynomial.monomial
        (toF fun v ↦ (Finset.univ.filter fun j ↦ f j = v).card) 1 := by
    rw [Fintype.sum_pow]; refine Finset.sum_congr rfl fun f _ ↦ ?_
    rw [← MvPolynomial.prod_X_pow, ← Finset.prod_fiberwise_of_maps_to (t := Finset.univ) (g := f)
      (fun _ _ ↦ Finset.mem_univ _)]
    exact Finset.prod_congr rfl fun v _ ↦ by
      rw [Finset.prod_congr rfl fun j hj ↦ by rw [(Finset.mem_filter.mp hj).2], Finset.prod_const]
  have hrhs : (∑ v : Fin M, (MvPolynomial.X v : MvPolynomial (Fin M) ℕ)) ^ m =
      ∑ c ∈ Finset.piAntidiag (Finset.univ : Finset (Fin M)) m,
        MvPolynomial.monomial (toF c) (Nat.multinomial Finset.univ c) := by
    rw [Finset.sum_pow_eq_sum_piAntidiag]; refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [MvPolynomial.prod_X_pow, ← nsmul_eq_mul, MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
  have hcoeff := congrArg (MvPolynomial.coeffAddMonoidHom (toF w)) (hpow.symm.trans hrhs)
  simp only [map_sum, MvPolynomial.coeffAddMonoidHom_apply, MvPolynomial.coeff_monomial,
    htoF_inj.eq_iff, Finset.sum_boole, Nat.cast_id, Finset.sum_ite_eq', hw, ↓reduceIte] at hcoeff
  exact hcoeff

/-- Exact counting theorem for functions `Fin m → Fin (N - 1)` grouped by their fiber-size
partition `Q : Nat.Partition m`. -/
theorem card_tuples_with_partition {m N : ℕ} (Q : Nat.Partition m) :
    (Finset.univ.filter fun f : Fin m → Fin (N - 1) ↦ fiberPartition f = Q).card =
      (N - 1).descFactorial Q.parts.card * partitionFactor Q := by
  let fib : (Fin m → Fin (N - 1)) → (Fin (N - 1) → ℕ) :=
    fun f v ↦ (Finset.univ.filter fun j ↦ f j = v).card
  have hfib_mem (f : Fin m → Fin (N - 1)) :
      fib f ∈ Finset.piAntidiag (Finset.univ : Finset (Fin (N - 1))) m :=
    Finset.mem_piAntidiag.mpr ⟨by simpa [fib] using (Finset.card_eq_sum_card_fiberwise
      (f := f) (s := Finset.univ) (t := Finset.univ) fun _ _ ↦ Finset.mem_univ _).symm,
      fun _ _ ↦ Finset.mem_univ _⟩
  have hfib_part (f : Fin m → Fin (N - 1)) :
      multisetPartition (m := m) (fib f) = fiberPartition f := by
    apply Nat.Partition.ext
    rw [multisetPartition_parts_of_sum (Finset.mem_piAntidiag.mp (hfib_mem f)).1,
      fiberPartition_parts]
    rw [show Finset.univ.filter (fun v ↦ fib f v ≠ 0) = Finset.univ.image f by
      ext v; simp [fib, Finset.card_eq_zero, Finset.filter_eq_empty_iff]]
  have hcard : (Finset.univ.filter fun f : Fin m → Fin (N - 1) ↦ fiberPartition f = Q).card =
      ∑ w ∈ (Finset.piAntidiag (Finset.univ : Finset (Fin (N - 1))) m).filter
          (fun w ↦ multisetPartition (m := m) w = Q), Nat.multinomial Finset.univ w := by
    rw [Finset.card_eq_sum_card_fiberwise (f := fib)
      (t := (Finset.piAntidiag (Finset.univ : Finset (Fin (N - 1))) m).filter
        fun w ↦ multisetPartition (m := m) w = Q)
      (fun f hf ↦ Finset.mem_coe.mpr <|
        Finset.mem_filter.mpr ⟨hfib_mem f, (hfib_part f).trans (Finset.mem_filter.mp hf).2⟩)]
    refine Finset.sum_congr rfl fun w hw ↦ ?_
    rw [show (Finset.univ.filter fun f ↦ fiberPartition f = Q).filter (fun f ↦ fib f = w) =
        Finset.univ.filter (fun f ↦ fib f = w) by
      ext f; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨(hfib_part f).symm.trans (h ▸ (Finset.mem_filter.mp hw).2), h⟩⟩]
    exact card_tuples_with_fiber_eq (Finset.mem_filter.mp hw).1
  have hR := sum_piAntidiag_partition_eq (M := N - 1) Q (fun _ ↦ (1 : ℝ))
  simp only [mul_one, Finset.sum_const, nsmul_eq_mul, Finset.card_univ,
    Fintype.card_embedding_eq, Fintype.card_fin] at hR
  rw [hcard, mul_comm]; exact_mod_cast hR

private lemma descFactorial_sub_one_eq_prod_Icc {N : ℕ} (hN : 1 ≤ N) (q : ℕ) :
    (((N - 1).descFactorial q : ℕ) : ℝ) = ∏ i ∈ Finset.Icc 1 q, ((N : ℝ) - (i : ℝ)) := by
  induction q with
  | zero => rw [Nat.descFactorial_zero, Nat.cast_one, show Finset.Icc 1 0 = ∅ by decide]; simp
  | succ q ih =>
    rw [Nat.descFactorial_succ, Nat.cast_mul, ih, Finset.prod_Icc_succ_top (by omega)]
    rcases le_or_gt (q + 1) N with hle | hgt
    · have hr : (((N - 1 - q : ℕ) : ℝ)) + ((q + 1 : ℕ) : ℝ) = (N : ℝ) := by
        exact_mod_cast (by omega)
      rw [show (((N - 1 - q : ℕ) : ℝ)) = (N : ℝ) - ((q + 1 : ℕ) : ℝ) by linarith, mul_comm]
    · rw [Finset.prod_eq_zero (Finset.mem_Icc.mpr ⟨hN, by omega⟩) (by simp), mul_zero, zero_mul]

/-- Integrability of any multivariate monomial against the decoupled quartic weight
`exp (-α ∑ x_i^4)` for `α > 0`. -/
theorem integrable_monomial_exp_quartic {M : ℕ} {α : ℝ} (hα : 0 < α) (d : Fin M → ℕ) :
    Integrable (fun x : Fin M → ℝ ↦
      (∏ i : Fin M, (x i) ^ (d i)) * Real.exp (-α * ∑ i : Fin M, (x i) ^ 4)) := by
  have hfun : (fun x : Fin M → ℝ ↦
      (∏ i : Fin M, (x i) ^ (d i)) * Real.exp (-α * ∑ i : Fin M, (x i) ^ 4)) =
      fun x : Fin M → ℝ ↦ ∏ i : Fin M, ((x i) ^ (d i) * Real.exp (-α * (x i) ^ 4 + 0 * (x i))) := by
    ext x; simp_rw [zero_mul, add_zero]; rw [Finset.mul_sum, Real.exp_sum, Finset.prod_mul_distrib]
  rw [hfun]
  exact Integrable.fintype_prod (μ := fun _ : Fin M ↦ (volume : Measure ℝ)) fun i ↦
    integrable_pow_mul_exp_neg_quartic_add_linear hα 0 (d i)

/-- Factorized quartic expectation of an even multivariate monomial `∏ x_i^{2 c_i}` in terms of
`Z[0]`, `I[0]^{-|supp c|}`, and the active-site moments `∏_{c_i ≠ 0} G(c_i)`. -/
theorem even_monomial_expectation_eq_z0_mul_prod {N : ℕ} {α : ℝ} (hα : 0 < α)
    (c : Fin (N - 1) → ℕ) :
    ∫ x : Fin (N - 1) → ℝ,
      (∏ i : Fin (N - 1), (x i) ^ (2 * c i)) * Real.exp (-α * ∑ i : Fin (N - 1), (x i) ^ 4) =
      generatingFunctional N α 0 *
        (quarticGenIntegral α 0) ^ (-((Finset.univ.filter (fun i ↦ c i ≠ 0)).card : ℤ)) *
        ∏ i ∈ Finset.univ.filter (fun i ↦ c i ≠ 0), quarticMoment α (c i) := by
  rw [monomial_expectation_eq_prod hα (fun i ↦ 2 * c i)]
  simp_rw [show ∀ i : Fin (N - 1), (if Even (2 * c i) then quarticMoment α (2 * c i / 2) else 0) =
    quarticMoment α (c i) from fun i ↦ by
      rw [ite_eq_left_iff.mpr fun h ↦ absurd (even_two_mul (c i)) h,
        Nat.mul_div_right _ (by omega : 0 < 2)]]
  set S := Finset.univ.filter fun i : Fin (N - 1) ↦ c i ≠ 0
  rw [← Finset.prod_filter_mul_prod_filter_not
    (Finset.univ : Finset (Fin (N - 1))) (fun i ↦ c i ≠ 0)]
  have h0_eq : quarticMoment α 0 = quarticGenIntegral α 0 := by
    rw [quarticMoment_eq_ratio hα 0]; simp [quarticMomentRatio_def]
  have hcompl : ∏ i ∈ Finset.univ.filter (fun i : Fin (N - 1) ↦ ¬ c i ≠ 0), quarticMoment α (c i) =
      (quarticGenIntegral α 0) ^ (N - 1 - S.card) := by
    rw [Finset.prod_congr rfl fun i hi ↦ by
      rw [show c i = 0 by simpa using (Finset.mem_filter.mp hi).2, h0_eq], Finset.prod_const]
    have hadd : S.card + (Finset.univ.filter (fun i : Fin (N - 1) ↦ ¬ c i ≠ 0)).card = N - 1 := by
      simpa [S] using Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Fin (N - 1)))) (fun i ↦ c i ≠ 0)
    rw [show (Finset.univ.filter (fun i : Fin (N - 1) ↦ ¬ c i ≠ 0)).card = N - 1 - S.card by omega]
  rw [hcompl, generatingFunctional_eq_prod]; simp only [Pi.zero_apply, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]
  have hle : S.card ≤ N - 1 := by simpa using Finset.card_le_univ S
  have hzpow : (quarticGenIntegral α 0) ^ (N - 1) * (quarticGenIntegral α 0) ^ (-(S.card : ℤ)) =
      (quarticGenIntegral α 0) ^ (N - 1 - S.card) := by
    rw [← zpow_natCast _ (N - 1), ← zpow_natCast _ (N - 1 - S.card),
      ← zpow_add₀ (quarticGenIntegral_zero_pos hα).ne']; congr 1; omega
  rw [← hzpow]; ring

/-- General `Â^m` partition expansion formula at `J = 0`: sums the contributions of all integer
partitions `Q : Nat.Partition m` weighted by `(N - 1)...(N - q)` and `partitionFactor Q`. -/
theorem opA_iter_generatingFunctional_zero_eq_partition_sum {N : ℕ} (hN : 1 ≤ N) (ω ε : ℝ)
    {α : ℝ} (hα : 0 < α) (m : ℕ) :
    (opA N ω ε)^[m] (generatingFunctional N α) 0 =
      (2 + ω ^ 2 * ε ^ 2) ^ m *
        ∑ Q : Nat.Partition m,
          generatingFunctional N α 0 *
            (quarticGenIntegral α 0) ^ (-(Q.parts.card : ℤ)) *
            (∏ i ∈ Finset.Icc 1 Q.parts.card, ((N : ℝ) - (i : ℝ))) *
            (Q.parts.map (quarticMoment α)).prod *
            (partitionFactor Q : ℝ) := by
  have hbase := opA_iter_opB_iter_generatingFunctional_zero_eq_integral N (ω := ω) (ε := ε) hα m 0
  simp only [Function.iterate_zero_apply, pow_zero, mul_one] at hbase; rw [hbase]; congr 1
  simp_rw [Finset.sum_pow_eq_sum_piAntidiag, ← pow_mul, Finset.sum_mul, mul_assoc]
  rw [integral_finsetSum _ fun _ _ ↦ (integrable_monomial_exp_quartic hα _).const_mul _]
  simp_rw [integral_const_mul, even_monomial_expectation_eq_z0_mul_prod hα]
  rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.univ) (g := multisetPartition (m := m))
    (fun _ _ ↦ Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun Q _ ↦ ?_
  have hconst : ∀ w ∈ (Finset.piAntidiag (Finset.univ : Finset (Fin (N - 1))) m).filter
      (fun w ↦ multisetPartition (m := m) w = Q),
      (Nat.multinomial Finset.univ w : ℝ) *
        (generatingFunctional N α 0 *
          (quarticGenIntegral α 0) ^ (-((Finset.univ.filter fun i ↦ w i ≠ 0).card : ℤ)) *
          ∏ i ∈ Finset.univ.filter (fun i ↦ w i ≠ 0), quarticMoment α (w i)) =
      (Nat.multinomial Finset.univ w : ℝ) *
        (generatingFunctional N α 0 *
          (quarticGenIntegral α 0) ^ (-(Q.parts.card : ℤ)) *
          (Q.parts.map (quarticMoment α)).prod) := fun w hw ↦ by
    rcases Finset.mem_filter.mp hw with ⟨hw_pi, hw_part⟩
    have hwp : (Finset.univ.filter fun v ↦ w v ≠ 0).val.map w = Q.parts := by
      rw [← multisetPartition_parts_of_sum (Finset.mem_piAntidiag.mp hw_pi).1, hw_part]
    have hcard : (Finset.univ.filter fun v ↦ w v ≠ 0).card = Q.parts.card := by
      rw [Finset.card_def, ← Multiset.card_map w, hwp]
    rw [hcard, ← hwp, Multiset.map_map]; rfl
  have hsum := sum_piAntidiag_partition_eq (M := N - 1) Q (fun _ ↦ (1 : ℝ))
  simp only [mul_one, Finset.sum_const, nsmul_eq_mul, Finset.card_univ,
    Fintype.card_embedding_eq, Fintype.card_fin] at hsum
  rw [Finset.sum_congr rfl hconst, ← Finset.sum_mul, hsum,
    descFactorial_sub_one_eq_prod_Icc hN Q.parts.card]; ring

/-- Simplified Gamma-function expansion of `Â^m Z[J]|_{J=0}` for `α = λ ε / ħ`, exhibiting the
explicit `λ^{-m/2} (ħ / ε)^{m/2}` scaling and Gamma factors. -/
theorem opA_iter_generatingFunctional_zero_eq_gamma_sum {N : ℕ} (hN : 1 ≤ N) (ω : ℝ)
    {ħ ε lam : ℝ} (hħ : 0 < ħ) (hε : 0 < ε) (hlam : 0 < lam) (m : ℕ) :
    (opA N ω ε)^[m] (generatingFunctional N (lam * ε / ħ)) 0 =
      (2 + ω ^ 2 * ε ^ 2) ^ m *
        ∑ Q : Nat.Partition m,
          generatingFunctional N (lam * ε / ħ) 0 * lam ^ (-((m : ℝ) / 2)) *
            (∏ i ∈ Finset.Icc 1 Q.parts.card, ((N : ℝ) - (i : ℝ))) *
            (Q.parts.map (fun c : ℕ ↦ Real.Gamma ((2 * (c : ℝ) + 1) / 4))).prod *
            (4 * Real.Gamma (5 / 4)) ^ (-(Q.parts.card : ℤ)) *
            (ħ / ε) ^ ((m : ℝ) / 2) * (partitionFactor Q : ℝ) := by
  set α : ℝ := lam * ε / ħ; have hα : 0 < α := by positivity
  have hI0_ne : quarticGenIntegral α 0 ≠ 0 := (quarticGenIntegral_zero_pos hα).ne'
  have hg54_ne : (4 * Real.Gamma (5 / 4) : ℝ) ≠ 0 :=
    mul_ne_zero (by norm_num) (Real.Gamma_pos_of_pos (by norm_num)).ne'
  have hprod_parts : ∀ s : Multiset ℕ,
      (quarticGenIntegral α 0) ^ (-(s.card : ℤ)) * (s.map (quarticMoment α)).prod =
        α ^ (-((s.sum : ℝ) / 2)) * (4 * Real.Gamma (5 / 4)) ^ (-(s.card : ℤ)) *
          (s.map (fun c : ℕ ↦ Real.Gamma ((2 * (c : ℝ) + 1) / 4))).prod := fun s ↦ by
    induction s using Multiset.induction_on with
    | empty => simp
    | cons c s ih =>
      rw [Multiset.card_cons, Multiset.map_cons, Multiset.prod_cons, Multiset.sum_cons,
        Multiset.map_cons, Multiset.prod_cons,
        show -((s.card + 1 : ℕ) : ℤ) = (-1 : ℤ) + -(s.card : ℤ) by omega,
        zpow_add₀ hI0_ne, zpow_neg_one, zpow_add₀ hg54_ne, zpow_neg_one,
        show -(((c + s.sum : ℕ) : ℝ) / 2) = -((c : ℝ) / 2) + -((s.sum : ℝ) / 2) by push_cast; ring,
        Real.rpow_add hα]
      have hmc : (quarticGenIntegral α 0)⁻¹ * quarticMoment α c =
          α ^ (-((c : ℝ) / 2)) * (4 * Real.Gamma (5 / 4))⁻¹ *
            Real.Gamma ((2 * (c : ℝ) + 1) / 4) := by
        rw [quarticMoment_eq_ratio hα c, quarticMomentRatio_eq_div]; field_simp
      linear_combination (quarticGenIntegral α 0) ^ (-(s.card : ℤ)) *
        (s.map (quarticMoment α)).prod * hmc + α ^ (-((c : ℝ) / 2)) *
        (4 * Real.Gamma (5 / 4))⁻¹ * Real.Gamma ((2 * (c : ℝ) + 1) / 4) * ih
  rw [opA_iter_generatingFunctional_zero_eq_partition_sum hN ω ε hα m]
  congr 1; refine Finset.sum_congr rfl fun Q _ ↦ ?_
  have hhe : 0 < ħ / ε := by positivity
  have hQ := hprod_parts Q.parts
  rw [Q.parts_sum, show α = lam * (ħ / ε)⁻¹ by dsimp only [α]; field_simp,
    Real.mul_rpow hlam.le (inv_nonneg.mpr hhe.le), Real.inv_rpow hhe.le,
    ← Real.rpow_neg hhe.le, neg_neg] at hQ
  rw [show lam * (ħ / ε)⁻¹ = α from (show α = lam * (ħ / ε)⁻¹ by dsimp only [α]; field_simp).symm]
    at hQ
  linear_combination generatingFunctional N α 0 *
    (∏ i ∈ Finset.Icc 1 Q.parts.card, ((N : ℝ) - (i : ℝ))) * (partitionFactor Q : ℝ) * hQ

/-! ### 2. General `B̂^{2r}` Expansion via `f`-Tables and Vertex-Disjoint Block Placements -/

/-- Multiplicity `c_e(j)` of edge `(j, j + 1)` in an edge tuple `e : Fin k → Fin (N - 2)`. -/
def edgeMultiplicity {k N : ℕ} (e : Fin k → Fin (N - 2)) (j : Fin (N - 2)) : ℕ :=
  (Finset.univ.filter (fun l ↦ e l = j)).card

/-- Unfolding lemma for `edgeMultiplicity`. -/
@[simp]
theorem edgeMultiplicity_apply {k N : ℕ} (e : Fin k → Fin (N - 2)) (j : Fin (N - 2)) :
    edgeMultiplicity e j = (Finset.univ.filter (fun l ↦ e l = j)).card := by rfl

/-- Vertex-degree profile `v ↦ w(v) + w(v - 1)` induced by an edge-multiplicity function
`w : Fin (N - 2) → ℕ`. -/
def edgeVertexFromMult {N : ℕ} (w : Fin (N - 2) → ℕ) (v : Fin (N - 1)) : ℕ :=
  (if hv : v.val < N - 2 then w ⟨v.val, hv⟩ else 0) +
    (if hv0 : 0 < v.val then w ⟨v.val - 1, by omega⟩ else 0)

/-- Unfolding lemma for `edgeVertexFromMult`. -/
theorem edgeVertexFromMult_def {N : ℕ} (w : Fin (N - 2) → ℕ) (v : Fin (N - 1)) :
    edgeVertexFromMult w v =
      (if hv : v.val < N - 2 then w ⟨v.val, hv⟩ else 0) +
        (if hv0 : 0 < v.val then w ⟨v.val - 1, by omega⟩ else 0) := by rfl

/-- Parity characterization of `edgeVertexFromMult`: all induced vertex degrees are even if and
only if every edge multiplicity is even. -/
theorem even_edgeVertexFromMult_iff {N : ℕ} (w : Fin (N - 2) → ℕ) :
    (∀ v : Fin (N - 1), Even (edgeVertexFromMult w v)) ↔ ∀ j : Fin (N - 2), Even (w j) := by
  refine ⟨fun hdeg ⟨j, hj⟩ ↦ ?_, fun hedge v ↦ ?_⟩
  · induction j with
    | zero => simpa [edgeVertexFromMult, hj] using hdeg ⟨0, by omega⟩
    | succ j ih =>
      have hv := hdeg ⟨j + 1, by omega⟩
      simp only [edgeVertexFromMult, hj, ↓reduceDIte, Nat.zero_lt_succ, Nat.add_sub_cancel] at hv
      rcases hv with ⟨m₁, hm₁⟩; rcases ih (by omega) with ⟨m₂, hm₂⟩; exact ⟨m₁ - m₂, by omega⟩
  · exact (by split_ifs with hv; exacts [hedge ⟨v.val, hv⟩, Even.zero] : Even _).add
      (by split_ifs with hv0; exacts [hedge ⟨v.val - 1, by omega⟩, Even.zero] : Even _)

/-- Total degree `d_e(v)` of interior vertex `v : Fin (N - 1)` induced by an edge tuple
`e : Fin k → Fin (N - 2)`. -/
def edgeVertexDegree {k N : ℕ} (e : Fin k → Fin (N - 2)) (v : Fin (N - 1)) : ℕ :=
  (if hv : v.val < N - 2 then edgeMultiplicity e ⟨v.val, hv⟩ else 0) +
    (if hv0 : 0 < v.val then edgeMultiplicity e ⟨v.val - 1, by omega⟩ else 0)

/-- Unfolding lemma for `edgeVertexDegree`. -/
theorem edgeVertexDegree_def {k N : ℕ} (e : Fin k → Fin (N - 2)) (v : Fin (N - 1)) :
    edgeVertexDegree e v =
      (if hv : v.val < N - 2 then edgeMultiplicity e ⟨v.val, hv⟩ else 0) +
        (if hv0 : 0 < v.val then edgeMultiplicity e ⟨v.val - 1, by omega⟩ else 0) := by rfl

/-- **Edge-multiplicity parity theorem**: every vertex degree `d_e(v)` is even if and only if
every edge multiplicity `c_e(j)` is even. -/
theorem even_vertex_deg_iff_even_edge_mult {k N : ℕ} (e : Fin k → Fin (N - 2)) :
    (∀ v : Fin (N - 1), Even (edgeVertexDegree e v)) ↔
      ∀ j : Fin (N - 2), Even (edgeMultiplicity e j) :=
  even_edgeVertexFromMult_iff (edgeMultiplicity e)

/-- Symmetry factor `S(L) = ∏_{ℓ} (mult_L(ℓ))!` of the `f`-table row indexed by block-length
partition `L : Nat.Partition t`. -/
def ftableSymmetryFactor {t : ℕ} (L : Nat.Partition t) : ℕ :=
  ∏ l ∈ L.parts.toFinset, (L.parts.count l).factorial

/-- Unfolding lemma for `ftableSymmetryFactor`. -/
theorem ftableSymmetryFactor_def {t : ℕ} (L : Nat.Partition t) :
    ftableSymmetryFactor L = ∏ l ∈ L.parts.toFinset, (L.parts.count l).factorial := by rfl

/-- Explicit enumeration of `Nat.Partition t` for `t ∈ {1, 2, 3}`. -/
theorem partition_univ_small :
    (Finset.univ : Finset (Nat.Partition 1)) = {Nat.Partition.indiscrete 1} ∧
    (Finset.univ : Finset (Nat.Partition 2)) =
      {Nat.Partition.indiscrete 2, Nat.Partition.ofSums 2 {1, 1} rfl} ∧
    (Finset.univ : Finset (Nat.Partition 3)) =
      {Nat.Partition.indiscrete 3, Nat.Partition.ofSums 3 {2, 1} rfl,
        Nat.Partition.ofSums 3 {1, 1, 1} rfl} := by
  have hno1 {n : ℕ} (hn1 : 1 ≤ n) (hn3 : n ≤ 3) (P : Nat.Partition n) (h : 1 ∉ P.parts) :
      P.parts = {n} := by
    have h2m : P.parts.card * 2 ≤ n := by
      simpa [smul_eq_mul, P.parts_sum] using P.parts.card_nsmul_le_sum (a := 2) fun x hx ↦ by
        have := P.parts_pos hx; have : x ≠ 1 := fun h1x ↦ h (h1x ▸ hx); omega
    have hpos : 0 < P.parts.card := Multiset.card_pos.mpr fun h0 ↦ by
      have hs := P.parts_sum; rw [h0, Multiset.sum_zero] at hs; omega
    rcases Multiset.card_eq_one.mp (by omega : P.parts.card = 1) with ⟨x, hx⟩
    have hs := P.parts_sum; rw [hx, Multiset.sum_singleton] at hs; exact hx.trans (by rw [hs])
  have h2 (P : Nat.Partition 2) : P.parts = {2} ∨ P.parts = {1, 1} := by
    by_cases h : 1 ∈ P.parts
    · right; have he := congrArg (1 ::ₘ ·) (Nat.Partition.partition_one_parts
        (Nat.Partition.partitionWithPartEquiv (by omega) (by omega) ⟨P, h⟩))
      rwa [Nat.Partition.partitionWithPartEquiv_apply_parts, Multiset.cons_erase h] at he
    · exact Or.inl (hno1 (by omega) (by omega) P h)
  have h3 (P : Nat.Partition 3) : P.parts = {3} ∨ P.parts = {2, 1} ∨ P.parts = {1, 1, 1} := by
    by_cases h : 1 ∈ P.parts
    · rcases h2 (Nat.Partition.partitionWithPartEquiv (by omega) (by omega) ⟨P, h⟩) with he | he
      · right; left; have hc := congrArg (1 ::ₘ ·) he
        rw [Nat.Partition.partitionWithPartEquiv_apply_parts, Multiset.cons_erase h] at hc
        rw [show (1 ::ₘ ({2} : Multiset ℕ)) = ({1, 2} : Multiset ℕ) from rfl,
          Multiset.pair_comm] at hc
        exact hc
      · right; right; have hc := congrArg (1 ::ₘ ·) he
        rwa [Nat.Partition.partitionWithPartEquiv_apply_parts, Multiset.cons_erase h] at hc
    · exact Or.inl (hno1 (by omega) (by omega) P h)
  have hp2 : (Nat.Partition.indiscrete 2).parts = {2} := Nat.Partition.indiscrete_parts (by decide)
  have hp11 : (Nat.Partition.ofSums 2 {1, 1} rfl).parts = {1, 1} := by
    simp [Nat.Partition.ofSums_parts, Multiset.filter_eq_self]
  have hp3 : (Nat.Partition.indiscrete 3).parts = {3} := Nat.Partition.indiscrete_parts (by decide)
  have hp21 : (Nat.Partition.ofSums 3 {2, 1} rfl).parts = {2, 1} := by
    simp [Nat.Partition.ofSums_parts, Multiset.filter_eq_self]
  have hp111 : (Nat.Partition.ofSums 3 {1, 1, 1} rfl).parts = {1, 1, 1} := by
    simp [Nat.Partition.ofSums_parts, Multiset.filter_eq_self]
  refine ⟨by ext P; simp [Nat.Partition.ext_iff],
    by ext P; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton,
         Nat.Partition.ext_iff, hp2, hp11, true_iff]; exact h2 P,
    by ext P; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton,
         Nat.Partition.ext_iff, hp3, hp21, hp111, true_iff]; exact h3 P⟩

/-- At `k = 6` (`r = 3`, `t ∈ {1, 2, 3}`), the total number of canonical `f`-table rows is `6`,
matching `[1]`, `[2]`, `[1, 1]`, `[3]`, `[2, 1]`, `[1, 1, 1]`. -/
theorem ftable_row_count_k6 :
    ∑ t ∈ Finset.Icc 1 3, Fintype.card (Nat.Partition t) = 6 := by
  rcases partition_univ_small with ⟨_, u2, u3⟩
  have hp2 : (Nat.Partition.indiscrete 2).parts = {2} := Nat.Partition.indiscrete_parts (by decide)
  have hp11 : (Nat.Partition.ofSums 2 {1, 1} rfl).parts = {1, 1} := by
    simp [Nat.Partition.ofSums_parts, Multiset.filter_eq_self]
  have hp3 : (Nat.Partition.indiscrete 3).parts = {3} := Nat.Partition.indiscrete_parts (by decide)
  have hp21 : (Nat.Partition.ofSums 3 {2, 1} rfl).parts = {2, 1} := by
    simp [Nat.Partition.ofSums_parts, Multiset.filter_eq_self]
  have hp111 : (Nat.Partition.ofSums 3 {1, 1, 1} rfl).parts = {1, 1, 1} := by
    simp [Nat.Partition.ofSums_parts, Multiset.filter_eq_self]
  have c2 : Fintype.card (Nat.Partition 2) = 2 := by
    rw [← Finset.card_univ, u2, Finset.card_pair]
    intro h; have := congrArg Nat.Partition.parts h; rw [hp2, hp11] at this; revert this; decide
  have c3 : Fintype.card (Nat.Partition 3) = 3 := by
    rw [← Finset.card_univ, u3, Finset.card_insert_of_notMem, Finset.card_pair]
    · intro h; have := congrArg Nat.Partition.parts h; rw [hp21, hp111] at this
      revert this; decide
    · simp only [Finset.mem_insert, Finset.mem_singleton, Nat.Partition.ext_iff, hp3, hp21, hp111]
      decide
  rw [show Finset.Icc 1 3 = {1, 2, 3} by decide]; simp [c2, c3]

/-- Discrepancy witness for the `f`-table symmetry factor prose at `k = 12` (`t = 6`):
for `L = {2, 2, 1, 1}`, `ftableSymmetryFactor L = 2! * 2! = 4 ≠ z!` for all `z : ℕ`. -/
theorem ftable_symmetry_factor_k12_counterexample :
    let L : Nat.Partition 6 := Nat.Partition.ofSums 6 {2, 2, 1, 1} rfl
    ftableSymmetryFactor L = 4 ∧ ∀ z : ℕ, z.factorial ≠ 4 := by
  intro L
  have hparts : L.parts = {2, 2, 1, 1} := by simp [L, Nat.Partition.ofSums, Multiset.filter_eq_self]
  refine ⟨by rw [ftableSymmetryFactor_def, hparts]; decide, fun z hz ↦ ?_⟩
  rcases z with _ | _ | _ | z <;> try simp at hz
  linarith [show 6 ≤ (z + 3).factorial from (show 6 = (3 : ℕ).factorial by decide) ▸
    Nat.factorial_le (by omega)]

/-- Vertex-degree extraction for a single contiguous edge block `[a_0, ..., a_{ℓ-1}]`. -/
def blockVertexDegrees : List ℕ → List ℕ
  | [] => []
  | a :: as => a :: (List.zipWith (· + ·) (a :: as) as ++ [(a :: as).getLast (by simp)])

/-- Empty-block evaluation of `blockVertexDegrees`. -/
@[simp]
theorem blockVertexDegrees_nil : blockVertexDegrees [] = [] := by rfl

/-- Nonempty-block evaluation of `blockVertexDegrees`. -/
@[simp]
theorem blockVertexDegrees_cons (a : ℕ) (as : List ℕ) :
    blockVertexDegrees (a :: as) =
      a :: (List.zipWith (· + ·) (a :: as) as ++ [(a :: as).getLast (by simp)]) := by rfl

/-- Auxiliary recursion extracting the concatenated vertex-degree list `P` across consecutive
blocks of lengths `ls` from an edge-multiplicity list `as`. -/
def ftableVertexDegreesAux : List ℕ → List ℕ → List ℕ
  | [], _ => []
  | l :: ls, as => blockVertexDegrees (as.take l) ++ ftableVertexDegreesAux ls (as.drop l)

/-- Base-case evaluation of `ftableVertexDegreesAux`. -/
@[simp]
theorem ftableVertexDegreesAux_nil (as : List ℕ) : ftableVertexDegreesAux [] as = [] := by rfl

/-- Step evaluation of `ftableVertexDegreesAux`. -/
@[simp]
theorem ftableVertexDegreesAux_cons (l : ℕ) (ls as : List ℕ) :
    ftableVertexDegreesAux (l :: ls) as =
      blockVertexDegrees (as.take l) ++ ftableVertexDegreesAux ls (as.drop l) := by rfl

/-- Vertex-degree list `P = (b_1, ..., b_q)` extracted from an `f`-table row `L : Nat.Partition t`
and an ordered list `as` of `t` edge multiplicities. -/
def ftableVertexDegrees {t : ℕ} (L : Nat.Partition t) (as : List ℕ) : List ℕ :=
  ftableVertexDegreesAux (L.parts.sort (· ≥ ·)) as

/-- Unfolding lemma for `ftableVertexDegrees`. -/
theorem ftableVertexDegrees_def {t : ℕ} (L : Nat.Partition t) (as : List ℕ) :
    ftableVertexDegrees L as = ftableVertexDegreesAux (L.parts.sort (· ≥ ·)) as := by rfl

private lemma blockVertexDegrees_props {xs : List ℕ} (hxs : xs ≠ [])
    (hpos : ∀ x ∈ xs, 0 < x) (heven : ∀ x ∈ xs, Even x) :
    (blockVertexDegrees xs).length = xs.length + 1 ∧ (blockVertexDegrees xs).sum = 2 * xs.sum ∧
      (∀ b ∈ blockVertexDegrees xs, 0 < b ∧ Even b) := by
  cases xs with | nil => contradiction | cons a as =>
    have hzip : ∀ (x : ℕ) (ys : List ℕ), (∀ z ∈ x :: ys, 0 < z) → (∀ z ∈ x :: ys, Even z) →
        (List.zipWith (· + ·) (x :: ys) ys).sum + (x :: ys).getLast (by simp) = x + 2 * ys.sum ∧
          ∀ b ∈ List.zipWith (· + ·) (x :: ys) ys, 0 < b ∧ Even b := fun x ys ↦ by
      induction ys generalizing x with
      | nil => simp
      | cons y ys ih =>
        intro hp he
        rcases ih y (fun z hz ↦ hp z (List.mem_cons_of_mem x hz))
          (fun z hz ↦ he z (List.mem_cons_of_mem x hz)) with ⟨ihs, ihm⟩
        simp only [List.zipWith_cons_cons, List.sum_cons, List.getLast_cons_cons, List.mem_cons]
        refine ⟨by omega, fun b hb ↦ hb.elim (fun h ↦ h ▸ ⟨?_, ?_⟩) (ihm b)⟩
        · have := hp x List.mem_cons_self
          have := hp y (List.mem_cons_of_mem x List.mem_cons_self); omega
        · exact (he x List.mem_cons_self).add (he y (List.mem_cons_of_mem x List.mem_cons_self))
    rcases hzip a as hpos heven with ⟨hsum, hmem⟩
    refine ⟨by simp [blockVertexDegrees, List.length_zipWith],
      by simp only [blockVertexDegrees, List.sum_cons, List.sum_append, List.sum_nil]; omega,
      fun b hb ↦ ?_⟩
    simp only [blockVertexDegrees, List.mem_cons, List.mem_append, List.mem_nil_iff, or_false] at hb
    rcases hb with h | h | h
    · exact h ▸ ⟨hpos a List.mem_cons_self, heven a List.mem_cons_self⟩
    · exact hmem b h
    · exact h ▸ ⟨hpos _ (List.getLast_mem (by simp)), heven _ (List.getLast_mem (by simp))⟩

/-- Structural properties of `ftableVertexDegrees`: length `t + L.parts.card`, sum `4 * r`, and
positive even entries. -/
theorem ftableVertexDegrees_props {t r : ℕ} (L : Nat.Partition t) {as : List ℕ}
    (hlen : as.length = t) (hsum : as.sum = 2 * r)
    (hpos : ∀ a ∈ as, 0 < a) (heven : ∀ a ∈ as, Even a) :
    (ftableVertexDegrees L as).length = t + L.parts.card ∧
      (ftableVertexDegrees L as).sum = 4 * r ∧
      (∀ b ∈ ftableVertexDegrees L as, 0 < b ∧ Even b) := by
  rw [ftableVertexDegrees_def]
  suffices haux : ∀ (ls bs : List ℕ), (∀ l ∈ ls, 0 < l) → bs.length = ls.sum →
      (∀ a ∈ bs, 0 < a) → (∀ a ∈ bs, Even a) →
      (ftableVertexDegreesAux ls bs).length = ls.sum + ls.length ∧
        (ftableVertexDegreesAux ls bs).sum = 2 * bs.sum ∧
        (∀ b ∈ ftableVertexDegreesAux ls bs, 0 < b ∧ Even b) by
    rcases haux (L.parts.sort (· ≥ ·)) as (fun l hl ↦ L.parts_pos ((Multiset.mem_sort _).mp hl))
      (hlen.trans L.sum_sort_parts.symm) hpos heven with ⟨h1, h2, h3⟩
    rw [L.sum_sort_parts, Multiset.length_sort] at h1; rw [hsum] at h2; exact ⟨h1, by omega, h3⟩
  intro ls; induction ls with
  | nil =>
    intro bs _ hbs _ _; have hnil : bs = [] := List.eq_nil_of_length_eq_zero (by simpa using hbs)
    subst hnil; simp [ftableVertexDegreesAux]
  | cons l ls ih =>
    intro bs hpl hbs hpb heb; simp only [List.sum_cons, List.length_cons] at hbs ⊢
    have hl0 : 0 < l := hpl l List.mem_cons_self; have hle : l ≤ bs.length := by omega
    have htake_ne : bs.take l ≠ [] := fun hnil ↦ by
      have := congrArg List.length hnil; rw [List.length_take_of_le hle, List.length_nil] at this
      omega
    rcases blockVertexDegrees_props htake_ne (fun a ha ↦ hpb a (List.mem_of_mem_take ha))
      (fun a ha ↦ heb a (List.mem_of_mem_take ha)) with ⟨blen, bsum, bmem⟩
    rcases ih (bs.drop l) (fun x hx ↦ hpl x (List.mem_cons_of_mem l hx))
      (by rw [List.length_drop]; omega) (fun a ha ↦ hpb a (List.mem_of_mem_drop ha))
      (fun a ha ↦ heb a (List.mem_of_mem_drop ha)) with ⟨ih_len, ih_sum, ih_mem⟩
    simp only [ftableVertexDegreesAux, List.length_append, List.sum_append, blen,
      List.length_take_of_le hle, ih_len, bsum, ih_sum]
    have hsp : (bs.take l).sum + (bs.drop l).sum = bs.sum := by
      rw [← List.sum_append, List.take_append_drop]
    exact ⟨by omega, by omega, fun b hb ↦ (List.mem_append.mp hb).elim (bmem b) (ih_mem b)⟩

/-- Predicate stating that `s : Fin u → Fin (N - 1)` places `u` blocks of positive edge lengths
`ls : Fin u → ℕ` as pairwise vertex-disjoint intervals inside `Fin (N - 1)`. -/
def IsVertexDisjointPlacement {u N : ℕ} (ls : Fin u → ℕ) (s : Fin u → Fin (N - 1)) : Prop :=
  (∀ r : Fin u, (s r).val + ls r < N - 1) ∧
    ∀ r₁ r₂ : Fin u, r₁ ≠ r₂ →
      (s r₁).val + ls r₁ < (s r₂).val ∨ (s r₂).val + ls r₂ < (s r₁).val

/-- Unfolding equivalence for `IsVertexDisjointPlacement`. -/
theorem isVertexDisjointPlacement_iff {u N : ℕ} {ls : Fin u → ℕ} {s : Fin u → Fin (N - 1)} :
    IsVertexDisjointPlacement ls s ↔
      (∀ r : Fin u, (s r).val + ls r < N - 1) ∧
        ∀ r₁ r₂ : Fin u, r₁ ≠ r₂ →
          (s r₁).val + ls r₁ < (s r₂).val ∨ (s r₂).val + ls r₂ < (s r₁).val := by rfl

instance instDecidablePredIsVertexDisjointPlacement {u N : ℕ} (ls : Fin u → ℕ) :
    DecidablePred (IsVertexDisjointPlacement (N := N) ls) := fun s ↦
  inferInstanceAs (Decidable
    ((∀ r : Fin u, (s r).val + ls r < N - 1) ∧
      ∀ r₁ r₂ : Fin u, r₁ ≠ r₂ →
        (s r₁).val + ls r₁ < (s r₂).val ∨ (s r₂).val + ls r₂ < (s r₁).val))

/-- Prefix sums of a finite length function `ls : Fin u → ℕ`. -/
def prefixSumFin {u : ℕ} (ls : Fin u → ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => prefixSumFin ls k + if hk : k < u then ls ⟨k, hk⟩ else 0

/-- Base-case evaluation of `prefixSumFin`. -/
@[simp]
theorem prefixSumFin_zero {u : ℕ} (ls : Fin u → ℕ) : prefixSumFin ls 0 = 0 := by rfl

/-- Step evaluation of `prefixSumFin`. -/
@[simp]
theorem prefixSumFin_succ {u : ℕ} (ls : Fin u → ℕ) (k : ℕ) :
    prefixSumFin ls (k + 1) = prefixSumFin ls k + if hk : k < u then ls ⟨k, hk⟩ else 0 := by rfl

/-- Monotonicity of `prefixSumFin`. -/
theorem prefixSumFin_mono {u : ℕ} (ls : Fin u → ℕ) : Monotone (prefixSumFin ls) :=
  monotone_nat_of_le_succ fun k ↦ by simp [prefixSumFin]

/-- Total prefix sum equals the sum over `Fin u`. -/
theorem prefixSumFin_eq_sum {u : ℕ} (ls : Fin u → ℕ) :
    prefixSumFin ls u = ∑ r : Fin u, ls r := by
  let g : ℕ → ℕ := fun i ↦ if hi : i < u then ls ⟨i, hi⟩ else 0
  rw [show ∑ r : Fin u, ls r = ∑ i ∈ Finset.range u, g i by
    rw [← Fin.sum_univ_eq_sum_range]; exact Finset.sum_congr rfl fun r _ ↦ by simp [g, r.isLt]]
  suffices ∀ k ≤ u, prefixSumFin ls k = ∑ i ∈ Finset.range k, g i from this u le_rfl
  intro k hk; induction k with
  | zero => simp [prefixSumFin]
  | succ k ih => rw [prefixSumFin, Finset.sum_range_succ, ih (by omega)]

/-- Strict bound for an offset `d < ls p` inside block `p`. -/
theorem prefixSumFin_add_lt {u : ℕ} (ls : Fin u → ℕ) (p : Fin u) {d : ℕ} (hd : d < ls p) :
    prefixSumFin ls p.val + d < ∑ r : Fin u, ls r := by
  have h1 : prefixSumFin ls (p.val + 1) = prefixSumFin ls p.val + ls p := by
    simp [prefixSumFin, p.isLt]
  have h2 := prefixSumFin_mono ls (show p.val + 1 ≤ u by omega)
  rw [prefixSumFin_eq_sum] at h2; omega

/-- Canonical flattening bijection from block-offset pairs `(p, d)` to `Fin (∑ r, ls r)`. -/
theorem block_slice_bijective_gen {u : ℕ} (ls : Fin u → ℕ) :
    Function.Bijective (fun q : Σ p : Fin u, Fin (ls p) ↦
      (⟨prefixSumFin ls q.1.val + q.2.val, prefixSumFin_add_lt ls q.1 q.2.isLt⟩ :
        Fin (∑ r : Fin u, ls r))) := by
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨fun ⟨p₁, d₁⟩ ⟨p₂, d₂⟩ heq ↦ ?_,
    by simp [Fintype.card_sigma]⟩
  have hv : prefixSumFin ls p₁.val + d₁.val = prefixSumFin ls p₂.val + d₂.val :=
    congrArg Fin.val heq
  have hp : p₁ = p₂ := by_contra fun hne ↦ by
    rcases lt_or_gt_of_ne hne with h | h
    · have h1 : prefixSumFin ls (p₁.val + 1) = prefixSumFin ls p₁.val + ls p₁ := by
        simp [prefixSumFin, p₁.isLt]
      have := prefixSumFin_mono ls (show p₁.val + 1 ≤ p₂.val by omega); have := d₁.isLt; omega
    · have h1 : prefixSumFin ls (p₂.val + 1) = prefixSumFin ls p₂.val + ls p₂ := by
        simp [prefixSumFin, p₂.isLt]
      have := prefixSumFin_mono ls (show p₂.val + 1 ≤ p₁.val by omega); have := d₂.isLt; omega
  subst hp; exact Sigma.ext rfl (heq_of_eq (Fin.ext (by dsimp only; omega)))

private lemma card_strictMono_placements {u N : ℕ} (ls : Fin u → ℕ) :
    (Finset.univ.filter fun x : Fin u → Fin (N - 1) ↦
      (∀ r : Fin u, (x r).val + ls r < N - 1) ∧
        ∀ r₁ r₂ : Fin u, r₁ < r₂ → (x r₁).val + ls r₁ < (x r₂).val).card =
      (N - 1 - ∑ r : Fin u, ls r).choose u := by
  set Lsum := ∑ r : Fin u, ls r
  let pref : Fin u → ℕ := fun r ↦ prefixSumFin ls r.val
  have hpref_step : ∀ {r₁ r₂ : Fin u}, r₁ < r₂ → pref r₁ + ls r₁ ≤ pref r₂ := fun {r₁ _} hlt ↦ by
    rw [← show prefixSumFin ls (r₁.val + 1) = pref r₁ + ls r₁ by simp [pref, prefixSumFin, r₁.isLt]]
    exact prefixSumFin_mono ls hlt
  have hpref_add_le : ∀ r : Fin u, pref r + ls r ≤ Lsum := fun r ↦ by
    dsimp only [Lsum]
    rw [← show prefixSumFin ls (r.val + 1) = pref r + ls r by simp [pref, prefixSumFin, r.isLt],
      ← prefixSumFin_eq_sum ls]; exact prefixSumFin_mono ls r.isLt
  have hge_of : ∀ x : Fin u → Fin (N - 1),
      (∀ r₁ r₂ : Fin u, r₁ < r₂ → (x r₁).val + ls r₁ < (x r₂).val) →
      (∀ r : Fin u, pref r ≤ (x r).val) ∧ StrictMono (fun r : Fin u ↦ (x r).val - pref r) := by
    intro x hgap
    have hge : ∀ r : Fin u, pref r ≤ (x r).val := fun ⟨r, hr⟩ ↦ by
      induction r with
      | zero => simp [pref, prefixSumFin]
      | succ r ih =>
        have := ih (by omega); have := hgap ⟨r, by omega⟩ ⟨r + 1, hr⟩ (by simp [Fin.lt_def])
        have : pref ⟨r + 1, hr⟩ = pref ⟨r, by omega⟩ + ls ⟨r, by omega⟩ := by
          simp [pref, show r < u by omega]
        omega
    refine ⟨hge, fun ⟨r₁, hr₁⟩ ⟨r₂, hr₂⟩ hlt ↦ ?_⟩
    change r₁ < r₂ at hlt; induction r₂ with
    | zero => omega
    | succ k ih =>
      have hs : (x ⟨k, by omega⟩).val - pref ⟨k, by omega⟩ <
          (x ⟨k + 1, hr₂⟩).val - pref ⟨k + 1, hr₂⟩ := by
        have := hge ⟨k, by omega⟩; have := hgap ⟨k, by omega⟩ ⟨k + 1, hr₂⟩ (by simp [Fin.lt_def])
        have : pref ⟨k + 1, hr₂⟩ = pref ⟨k, by omega⟩ + ls ⟨k, by omega⟩ := by
          simp [pref, show k < u by omega]
        omega
      exact (eq_or_lt_of_le (Nat.lt_succ_iff.mp hlt)).elim (· ▸ hs)
        fun h ↦ (ih (by omega) h).trans hs
  rw [← Finset.card_range (N - 1 - Lsum), ← Finset.card_powersetCard]
  refine Finset.card_bij (fun x _ ↦ Finset.univ.image fun r : Fin u ↦ (x r).val - pref r)
    (fun x hx ↦ ?_) (fun x₁ hx₁ x₂ hx₂ heq ↦ ?_) (fun Y hY ↦ ?_)
  · rcases hge_of x (Finset.mem_filter.mp hx).2.2 with ⟨hx_ge, hy_strict⟩
    refine Finset.mem_powersetCard.mpr ⟨fun z hz ↦ ?_, by
      rw [Finset.card_image_of_injective _ hy_strict.injective, Finset.card_univ, Fintype.card_fin]⟩
    rcases Finset.mem_image.mp hz with ⟨r, _, rfl⟩; rw [Finset.mem_range]
    rcases u with _ | u'
    · exact r.elim0
    · have hle := hy_strict.monotone (Fin.le_last r)
      have hb := (Finset.mem_filter.mp hx).2.1 (Fin.last u'); have hg := hx_ge (Fin.last u')
      have hl : pref (Fin.last u') + ls (Fin.last u') = Lsum := by
        dsimp only [Lsum]; rw [← prefixSumFin_eq_sum ls]
        change prefixSumFin ls u' + ls ⟨u', _⟩ = prefixSumFin ls (u' + 1)
        simp [prefixSumFin]
      omega
  · rcases hge_of x₁ (Finset.mem_filter.mp hx₁).2.2 with ⟨hge₁, hsm₁⟩
    rcases hge_of x₂ (Finset.mem_filter.mp hx₂).2.2 with ⟨hge₂, hsm₂⟩
    have hYc : (Finset.univ.image fun r : Fin u ↦ (x₁ r).val - pref r).card = u := by
      rw [Finset.card_image_of_injective _ hsm₁.injective, Finset.card_univ, Fintype.card_fin]
    have hy_eq := (Finset.orderEmbOfFin_unique hYc
        (fun r ↦ Finset.mem_image_of_mem _ (Finset.mem_univ r)) hsm₁).trans
      (Finset.orderEmbOfFin_unique hYc
        (fun r ↦ heq ▸ Finset.mem_image_of_mem _ (Finset.mem_univ r)) hsm₂).symm
    ext r; have := congrFun hy_eq r; have := hge₁ r; have := hge₂ r; omega
  · rcases Finset.mem_powersetCard.mp hY with ⟨hY_sub, hY_card⟩; set y := Y.orderEmbOfFin hY_card
    have hy_lt : ∀ r : Fin u, y r + pref r + ls r < N - 1 := fun r ↦ by
      have hym : y r < N - 1 - Lsum :=
        Finset.mem_range.mp (hY_sub (Finset.orderEmbOfFin_mem Y hY_card r))
      have hple := hpref_add_le r
      omega
    let x : Fin u → Fin (N - 1) := fun r ↦ ⟨y r + pref r,
      Nat.lt_of_le_of_lt (Nat.le_add_right _ (ls r)) (hy_lt r)⟩
    refine ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨hy_lt, fun r₁ r₂ hlt ↦ by
      have := y.strictMono hlt; have := hpref_step hlt; dsimp only [x]; omega⟩⟩,
      Finset.Subset.antisymm (fun z hz ↦ by
        rcases Finset.mem_image.mp hz with ⟨r, _, rfl⟩
        dsimp only [x]; rw [Nat.add_sub_cancel]; exact Finset.orderEmbOfFin_mem Y hY_card r)
      (fun z hz ↦ by
        rcases (Finset.range_orderEmbOfFin Y hY_card ▸ hz : z ∈ Set.range y) with ⟨r, rfl⟩
        exact Finset.mem_image.mpr ⟨r, Finset.mem_univ r, Nat.add_sub_cancel _ _⟩)⟩

/-- **Vertex-disjoint block placement theorem**: placing `u` labeled vertex-disjoint intervals
of edge lengths `ls` inside `Fin (N - 1)` has cardinality
`(N - 1 - ∑ r, ls r).descFactorial u` for all `N : ℕ`. -/
theorem card_vertexDisjoint_placements {u N : ℕ} {ls : Fin u → ℕ} :
    (Finset.univ.filter (IsVertexDisjointPlacement (N := N) ls)).card =
      (N - 1 - ∑ r : Fin u, ls r).descFactorial u := by
  set P := Finset.univ.filter (IsVertexDisjointPlacement (N := N) ls)
  rw [Finset.card_eq_sum_card_fiberwise (f := Tuple.sort) (t := Finset.univ)
    (fun _ _ ↦ Finset.mem_coe.mpr (Finset.mem_univ _))]
  have hσ_card : ∀ σ : Equiv.Perm (Fin u),
      (P.filter fun s ↦ Tuple.sort s = σ).card = (N - 1 - ∑ r : Fin u, ls r).choose u := fun σ ↦ by
    rw [← Equiv.Perm.sum_comp σ Finset.univ ls (by simp),
      ← card_strictMono_placements (fun r ↦ ls (σ r))]
    refine Finset.card_bij (fun s _ r ↦ s (σ r))
      (fun s hs ↦ ?_) (fun _ _ _ _ heq ↦ funext fun i ↦ by simpa using congrFun heq (σ.symm i))
      (fun x hx ↦ ?_)
    · rcases Finset.mem_filter.mp hs with ⟨hsP, hsort⟩
      rcases (Finset.mem_filter.mp hsP).2 with ⟨hs_bnd, hs_disj⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨fun r ↦ hs_bnd (σ r), fun r₁ r₂ hlt ↦ ?_⟩⟩
      have hle : (s (σ r₁)).val ≤ (s (σ r₂)).val := (hsort ▸ Tuple.monotone_sort s) hlt.le
      exact (hs_disj (σ r₁) (σ r₂) (σ.injective.ne hlt.ne)).elim id fun h2 ↦ by omega
    · rcases (Finset.mem_filter.mp hx).2 with ⟨hx_bnd, hx_gap⟩
      let s : Fin u → Fin (N - 1) := fun i ↦ x (σ.symm i)
      have hx_strict : StrictMono x := fun r₁ r₂ hlt ↦ by have := hx_gap r₁ r₂ hlt; omega
      refine ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        ⟨fun i ↦ by simpa [s] using hx_bnd (σ.symm i), fun i₁ i₂ hne ↦ ?_⟩⟩, ?_⟩,
        by ext r; simp [s]⟩
      · exact (lt_or_gt_of_ne (σ.symm.injective.ne hne)).elim
          (fun h ↦ Or.inl (by simpa [s] using hx_gap _ _ h))
          (fun h ↦ Or.inr (by simpa [s] using hx_gap _ _ h))
      · symm; rw [Tuple.eq_sort_iff]
        refine ⟨(show s ∘ σ = x by ext r; simp [s]) ▸ hx_strict.monotone, fun r₁ r₂ _ hseq ↦ ?_⟩
        rw [hx_strict.injective (by simpa [s] using hseq : x r₁ = x r₂)]
  rw [Finset.sum_congr rfl fun σ _ ↦ hσ_card σ, Finset.sum_const, Finset.card_univ,
    Fintype.card_perm, Fintype.card_fin, smul_eq_mul, ← Nat.descFactorial_eq_factorial_mul_choose]

/-- Real product evaluation of the vertex-disjoint block placement count. -/
theorem descFactorial_placement_eq_prod_Icc {N t u : ℕ} (hu : 1 ≤ u) :
    let q := t + u
    let B := u - 1
    (q - B ≤ N →
      (((N - (q - B)).descFactorial (B + 1) : ℕ) : ℝ) =
        ∏ h ∈ Finset.Icc (q - B) q, ((N : ℝ) - (h : ℝ))) ∧
    (N < q - B → (N - (q - B)).descFactorial (B + 1) = 0) := by
  intro q B; rw [show q - B = t + 1 by omega, show B + 1 = u by omega]
  refine ⟨fun hle ↦ ?_, fun hlt ↦ ?_⟩
  · have hbij : ∏ h ∈ Finset.Icc (t + 1) (t + u), ((N : ℝ) - (h : ℝ)) =
        ∏ i ∈ Finset.Icc 1 u, (((N - t : ℕ) : ℝ) - (i : ℝ)) := by
      refine (Finset.prod_bij (fun i _ ↦ t + i)
        (fun i hi ↦ by rw [Finset.mem_Icc] at hi ⊢; omega) (fun _ _ _ _ h ↦ by omega)
        (fun h hh ↦ ⟨h - t, by rw [Finset.mem_Icc] at hh ⊢; omega,
          by rw [Finset.mem_Icc] at hh; omega⟩) (fun i _ ↦ ?_)).symm
      have hr : ((N - t : ℕ) : ℝ) + (t : ℝ) = (N : ℝ) := by exact_mod_cast (by omega)
      rw [show ((N - t : ℕ) : ℝ) = (N : ℝ) - (t : ℝ) by linarith]; push_cast; ring
    rw [hbij, ← descFactorial_sub_one_eq_prod_Icc (N := N - t) (by omega) u,
      show N - t - 1 = N - (t + 1) by omega]
  · rw [show N - (t + 1) = 0 by omega, Nat.descFactorial_eq_zero_iff_lt]; omega

/-- Combinatorial `f`-table multinomial-symmetry factor `F_B = k! / ((∏_i a_i!) * S(L))`. -/
noncomputable def ftableFactor (k : ℕ) {t : ℕ} (L : Nat.Partition t) (a : Fin t → ℕ) : ℝ :=
  (k.factorial : ℝ) / (((∏ i : Fin t, (a i).factorial : ℕ) : ℝ) * (ftableSymmetryFactor L : ℝ))

/-- Unfolding lemma for `ftableFactor`. -/
theorem ftableFactor_def (k : ℕ) {t : ℕ} (L : Nat.Partition t) (a : Fin t → ℕ) :
    ftableFactor k L a =
      (k.factorial : ℝ) /
        (((∏ i : Fin t, (a i).factorial : ℕ) : ℝ) * (ftableSymmetryFactor L : ℝ)) := by rfl

/-- Finite set of ordered `t`-tuples of positive even integers summing to `2 * r`. -/
def evenTupleFinset (t r : ℕ) : Finset (Fin t → ℕ) :=
  (Fintype.piFinset fun _ : Fin t ↦ (Finset.Icc 1 (2 * r)).filter Even).filter
    fun a ↦ ∑ i : Fin t, a i = 2 * r

/-- Unfolding lemma for `evenTupleFinset`. -/
theorem evenTupleFinset_def (t r : ℕ) :
    evenTupleFinset t r =
      (Fintype.piFinset fun _ : Fin t ↦ (Finset.Icc 1 (2 * r)).filter Even).filter
        fun a ↦ ∑ i : Fin t, a i = 2 * r := by rfl


end Papers.arxiv_2406_01454
