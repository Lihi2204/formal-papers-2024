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

import PaperLib.Combinatorics.Enumerative.Partition
import PaperLib.NumberTheory.QSeries.JacobiTripleProduct
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Tactic
import TauCeti.Combinatorics.Enumerative.Partition.Basic
import TauCeti.RingTheory.PowerSeries.Expand

/-!
# Generating Functions and Bijections for $s$-Modular, $s$-Congruent, and $s$-Duplicate Partitions

Ordinary generating series in `R⟦X⟧`, product factorizations, infinite product expansions,
equinumerosity, constructive bijections, and literal-map counterexamples for Section 2 of
`arXiv:2408.13589` (Nadji--Moussa, 2024), proved under standard Lean axioms.

## Main declarations

* `sModularSeries`, `sCongruentSeries`, `sDuplicateSeries`: ordinary generating series for
  `M_s(n)`, `C_s(n)`, and `D_s(n)` in `R⟦X⟧` (plus `_def`, `coeff_*`, `constantCoeff_*`,
  `map_*`, and `s = 4` bridges to `notTwoModFourSeries` / `podSeries`).
* `sModularSeries_eq_distinctsSeries_mul_expand`, `sModularSeries_mul_expand_pentagonalSeries`,
  `hasProd_sModularSeries`, `sModularSeries_eq_tprod`: Theorem 2 generating series and infinite
  product for `M_s(n)`.
* `sCongruentCount_eq_sum_antidiagonal`, `sCongruentSeries_eq_oddsSeries_mul_expand`,
  `hasProd_sCongruentSeries`, `sCongruentSeries_eq_tprod`: Theorem 3 generating series and
  infinite product for `C_s(n)`.
* `sDuplicateSeries_mul_expand_distincts_mul_pentagonal`, `hasProd_sDuplicateSeries`,
  `sDuplicateSeries_eq_tprod`: Theorem 4 generating series and infinite product for `D_s(n)`.
* `sModularSeries_eq_sCongruentSeries`, `sCongruentSeries_eq_sDuplicateSeries`,
  `sModularCount_eq_sCongruentCount_eq_sDuplicateCount`: Theorem 5 (`M_s(n) = C_s(n) = D_s(n)`),
  plus Section 2 examples `M_4(8) = 10`, `C_6(8) = 7`, `D_6(6) = 5`.
* `sModularEquivSDuplicate`, `sModularEquivSDuplicateFour`: constructive bijections between
  `sModularPartitions s n` and `sDuplicatePartitions s n`.
* `literalF`, `literalF_not_injective`, `literalGInv_fails_six_on_half`, `literalH`,
  `literalH_not_injective_six_thirtysix`, `literalHInv`, `literalHInv_not_mem_six_sixty`,
  `literalHInv_not_right_inv_six_thirty`, `literalW`, `literalW_not_injective_six_eighteen`:
  formalizations and counterexamples for the paper's literal Section 2 maps.

## Source correspondence

Corresponds to `paper.tex` (`arXiv:2408.13589`, `CC BY 4.0`):
Theorems 2--5 (`paper.tex:294-354`), constructive bijection proofs (`paper.tex:358-578`), and
Section 2 examples (`paper.tex:311-340`, Tables 1--4).
-/

public section

open PowerSeries (X expand pentagonalSeries)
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
    [TopologicalSpace R] [DiscreteTopology R] {f : ℕ → R⟦X⟧} {g : R⟦X⟧} (h : HasProd f g)
    (d : ℕ) : ∀ᶠ s : Finset ℕ in Filter.atTop, (∏ i ∈ s, f i).coeff d = g.coeff d := by
  rw [HasProd, PowerSeries.WithPiTopology.tendsto_iff_coeff_tendsto] at h
  have hd := h d; rwa [nhds_discrete, Filter.tendsto_pure] at hd
private theorem eq_of_hasProd_discrete {R : Type*} [CommSemiring R] [TopologicalSpace R]
    [DiscreteTopology R] {f g : ℕ → R⟦X⟧} {A B : R⟦X⟧} (hf : HasProd f A) (hg : HasProd g B)
    (hfg : ∀ i, f i = g i) : A = B := by
  ext d; obtain ⟨_, h⟩ := ((eventually_coeff_of_hasProd_discrete hf d).and
    (eventually_coeff_of_hasProd_discrete (hg.congr_fun hfg) d)).exists; exact h.1.symm.trans h.2
private theorem eq_ringInverse_of_mul_eq_one {R : Type*} [CommRing R] {a b : R⟦X⟧}
    (h : a * b = 1) : Ring.inverse b = a := by
  rw [← one_mul (Ring.inverse b), ← h, mul_assoc,
    Ring.mul_inverse_cancel b (.of_mul_eq_one_right a h), mul_one]
private theorem ringInverse_mul_eq_mul_ringInverse {R : Type*} [CommRing R] {u v : R⟦X⟧}
    (hu : IsUnit u) (hv : IsUnit v) : Ring.inverse (u * v) = Ring.inverse u * Ring.inverse v :=
  eq_ringInverse_of_mul_eq_one <| by
    rw [mul_mul_mul_comm, Ring.inverse_mul_cancel u hu, Ring.inverse_mul_cancel v hv, one_mul]
private theorem isUnit_one_add_X_pow {R : Type*} [CommRing R] {k : ℕ} (hk : k ≠ 0) :
    IsUnit (1 + X ^ k : R⟦X⟧) :=
  PowerSeries.isUnit_iff_constantCoeff.mpr (by simp [PowerSeries.constantCoeff_X, zero_pow hk])
private theorem isUnit_one_sub_X_pow {R : Type*} [CommRing R] {k : ℕ} (hk : k ≠ 0) :
    IsUnit (1 - X ^ k : R⟦X⟧) :=
  PowerSeries.isUnit_iff_constantCoeff.mpr (by simp [PowerSeries.constantCoeff_X, zero_pow hk])
private theorem summable_ite_X_pow_mul {R : Type*} [CommRing R] [TopologicalSpace R]
    (P : ℕ → Prop) [DecidablePred P] {k : ℕ} (hk : k ≠ 0) :
    Summable (fun j : ℕ ↦ if P j then (X : R⟦X⟧) ^ (k * j) else 0) :=
  PowerSeries.WithPiTopology.summable_of_tendsto_order_atTop_nhds_top R (ι := ℕ)
    (ENat.tendsto_nhds_top_iff_natCast_lt.mpr fun d ↦ Filter.eventually_atTop.mpr
      ⟨d + 1, fun m _ ↦ by
        split_ifs
        · nontriviality R using Subsingleton.eq_zero (α := R⟦X⟧)
          rw [PowerSeries.order_X_pow]; norm_cast; nlinarith [Nat.pos_of_ne_zero hk]
        · simp⟩)
private theorem tsum_X_pow_mul_eq_ringInverse {R : Type*} [CommRing R] [TopologicalSpace R]
    [DiscreteTopology R] {k : ℕ} (hk : k ≠ 0) :
    (∑' j : ℕ, (X : R⟦X⟧) ^ (k * j)) = Ring.inverse (1 - X ^ k) :=
  (eq_ringInverse_of_mul_eq_one <| by
    simp_rw [pow_mul]
    exact PowerSeries.WithPiTopology.tsum_pow_mul_one_sub_of_constantCoeff_eq_zero (R := R)
      (by rw [map_pow, PowerSeries.constantCoeff_X, zero_pow hk])).symm
private theorem one_add_tsum_X_pow_eq_ringInverse {R : Type*} [CommRing R] [TopologicalSpace R]
    [DiscreteTopology R] (i : ℕ) :
    (1 : R⟦X⟧) + ∑' j : ℕ, (1 : R) • (X : R⟦X⟧) ^ ((i + 1) * (j + 1)) =
      Ring.inverse (1 - X ^ (i + 1)) := by
  have hs := (summable_ite_X_pow_mul (R := R) (fun _ ↦ True) (Nat.succ_ne_zero i)).congr
    fun _ ↦ ite_eq_left trivial
  rw [← tsum_X_pow_mul_eq_ringInverse (Nat.succ_ne_zero i), hs.tsum_eq_zero_add]; simp
private theorem hasProd_expand_partitionSeries {R : Type*} [CommRing R] [TopologicalSpace R]
    [DiscreteTopology R] {m : ℕ} (hm : m ≠ 0) :
    HasProd (fun n : ℕ ↦ Ring.inverse (1 - X ^ (m * (n + 1)) : R⟦X⟧))
      (expand m hm (Nat.Partition.partitionSeries R)) :=
  (PowerSeries.hasProd_expand_comp ((Nat.Partition.hasProd_partitionSeries R).congr_fun
    fun n ↦ (tsum_X_pow_mul_eq_ringInverse (Nat.succ_ne_zero n)).symm) m hm).congr_fun fun n ↦
    eq_ringInverse_of_mul_eq_one <| by
      simpa only [map_mul, map_sub, map_one, map_pow, PowerSeries.expand_X, ← pow_mul] using
        congrArg (expand m hm)
          (Ring.inverse_mul_cancel _ (isUnit_one_sub_X_pow (R := R) (Nat.succ_ne_zero n)))
private theorem hasProd_one_sub_X_pow_mul_succ {R : Type*} [CommRing R] [TopologicalSpace R]
    {m : ℕ} (hm : m ≠ 0) :
    HasProd (fun n : ℕ ↦ (1 - X ^ (m * (n + 1)) : R⟦X⟧)) (expand m hm (pentagonalSeries R)) :=
  (PowerSeries.hasProd_expand_comp (PowerSeries.WithPiTopology.hasProd_one_sub_X_pow R) m hm
    ).congr_fun fun _ ↦ by simp [← pow_mul]
private theorem hasProd_one_add_X_pow_mul_succ {R : Type*} [CommRing R] [TopologicalSpace R]
    {m : ℕ} (hm : m ≠ 0) :
    HasProd (fun n : ℕ ↦ (1 + X ^ (m * (n + 1)) : R⟦X⟧))
      (expand m hm (Nat.Partition.distinctsSeries R)) :=
  (PowerSeries.hasProd_expand_comp (Nat.Partition.hasProd_distinctsSeries R) m hm).congr_fun
    fun _ ↦ by simp [← pow_mul]
private theorem hasProd_ringInverse_one_add_X_pow_mul_succ {R : Type*} [CommRing R]
    [TopologicalSpace R] [DiscreteTopology R] {m : ℕ} (hm : m ≠ 0) :
    HasProd (fun n : ℕ ↦ Ring.inverse (1 + X ^ (m * (n + 1)) : R⟦X⟧))
      (Ring.inverse (expand m hm (Nat.Partition.distinctsSeries R))) := by
  have hu (n : ℕ) := isUnit_one_add_X_pow (R := R) (Nat.mul_ne_zero hm (Nat.add_one_ne_zero n))
  have hp := (PowerSeries.WithPiTopology.hasProd_of_X_pow_dvd_sub_one (fun n ↦ Finset.range n)
    fun d n hn ↦ by
      rw [show Ring.inverse (1 + X ^ (m * (n + 1)) : R⟦X⟧) - 1 = -(X ^ (m * (n + 1)) *
        Ring.inverse (1 + X ^ (m * (n + 1)) : R⟦X⟧)) by
          linear_combination Ring.mul_inverse_cancel _ (hu n)]
      exact dvd_neg.mpr (dvd_mul_of_dvd_left (pow_dvd_pow X ((Nat.succ_le_succ
        (by simpa using hn)).trans (Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero hm)))) _)
    ).multipliable.hasProd
  rwa [← eq_ringInverse_of_mul_eq_one ((hp.mul (hasProd_one_add_X_pow_mul_succ (R := R)
    hm)).unique (hasProd_one.congr_fun fun n ↦ Ring.inverse_mul_cancel _ (hu n)))] at hp
private theorem hasProd_expand_filter_of {R : Type*} [CommRing R] [TopologicalSpace R]
    {m : ℕ} (hm : m ≠ 0) (g : ℕ → R⟦X⟧) {S : R⟦X⟧} (hg : HasProd (fun j ↦ g (m * (j + 1))) S) :
    HasProd (fun i : ℕ ↦ if m ∣ (i + 1) then g (i + 1) else 1) S := by
  have he1 (j : ℕ) : m * (j + 1) - 1 + 1 = m * (j + 1) :=
    Nat.sub_add_cancel (by nlinarith [Nat.pos_of_ne_zero hm])
  have he : Function.Injective (fun j ↦ m * (j + 1) - 1) := fun j₁ j₂ h ↦ by
    have h' := congrArg (· + 1) h; rw [he1, he1] at h'
    exact Nat.succ_inj.mp (Nat.mul_left_cancel (Nat.pos_of_ne_zero hm) h')
  rw [← he.hasProd_iff fun i hi ↦ ite_eq_right fun ⟨k, hk⟩ ↦ by
    rcases k with _ | k <;> [simp at hk; exact hi ⟨k, by dsimp; rw [← hk]; simp⟩]]
  exact hg.congr_fun fun j ↦ by rw [Function.comp_apply, he1 j, ite_eq_left (dvd_mul_right _ _)]
private theorem series_eq_genFun {R : Type*} [CommSemiring R] (f : ℕ → ℕ → Prop)
    [∀ i c, Decidable (f i c)] (P : ∀ {n : ℕ}, Nat.Partition n → Prop) [∀ n, DecidablePred (@P n)]
    (hP : ∀ {n : ℕ} (p : Nat.Partition n), P p ↔ ∀ a ∈ p.parts.toFinset, f a (p.parts.count a))
    (S : R⟦X⟧) (hS : ∀ n, S.coeff n = ((Finset.univ.filter (@P n)).card : R)) :
    S = Nat.Partition.genFun (fun i c ↦ if f i c then (1 : R) else 0) := by
  ext n; rw [hS, Nat.Partition.coeff_genFun, Finset.card_filter]; push_cast
  refine Finset.sum_congr rfl fun p _ ↦ ?_; rw [Finsupp.prod, Multiset.toFinsupp_support]
  by_cases hp : P p
  · rw [ite_eq_left hp]; exact (Finset.prod_eq_one fun a ha ↦ by
      rw [Multiset.toFinsupp_apply, ite_eq_left (((hP p).mp hp) a ha)]).symm
  · obtain ⟨a, ha, hfa⟩ := by simpa only [hP p, not_forall] using hp
    rw [ite_eq_right hp]
    exact (Finset.prod_eq_zero ha (by rw [Multiset.toFinsupp_apply, ite_eq_right hfa])).symm

/-! ### Canonical Generating Series -/

section GeneratingSeries

/-- Ordinary generating series `\sum_{n \ge 0} M_s(n) X^n \in R\llbracket X \rrbracket` of
`s`-modular partitions. -/
@[expose] noncomputable def sModularSeries (R : Type*) [Semiring R] (s : ℕ) : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ (sModularCount s n : R)
theorem sModularSeries_def (R : Type*) [Semiring R] (s : ℕ) :
    sModularSeries R s = PowerSeries.mk fun n ↦ (sModularCount s n : R) := rfl
@[simp, grind =] theorem coeff_sModularSeries (R : Type*) [Semiring R] (s n : ℕ) :
    (sModularSeries R s).coeff n = (sModularCount s n : R) := PowerSeries.coeff_mk n _
@[simp] theorem constantCoeff_sModularSeries (R : Type*) [Semiring R] (s : ℕ) :
    (sModularSeries R s).constantCoeff = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff]; simp
@[simp] theorem map_sModularSeries {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S)
    (s : ℕ) : PowerSeries.map f (sModularSeries R s) = sModularSeries S s :=
  PowerSeries.ext fun _ ↦ by simp

/-- Ordinary generating series `\sum_{n \ge 0} C_s(n) X^n \in R\llbracket X \rrbracket` of
`s`-congruent partitions. -/
@[expose] noncomputable def sCongruentSeries (R : Type*) [Semiring R] (s : ℕ) : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ (sCongruentCount s n : R)
theorem sCongruentSeries_def (R : Type*) [Semiring R] (s : ℕ) :
    sCongruentSeries R s = PowerSeries.mk fun n ↦ (sCongruentCount s n : R) := rfl
@[simp, grind =] theorem coeff_sCongruentSeries (R : Type*) [Semiring R] (s n : ℕ) :
    (sCongruentSeries R s).coeff n = (sCongruentCount s n : R) := PowerSeries.coeff_mk n _
@[simp] theorem constantCoeff_sCongruentSeries (R : Type*) [Semiring R] (s : ℕ) :
    (sCongruentSeries R s).constantCoeff = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff]; simp
@[simp] theorem map_sCongruentSeries {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S)
    (s : ℕ) : PowerSeries.map f (sCongruentSeries R s) = sCongruentSeries S s :=
  PowerSeries.ext fun _ ↦ by simp

/-- At `s = 4`, `sCongruentSeries R 4` coincides with `Nat.Partition.notTwoModFourSeries R`. -/
theorem sCongruentSeries_four_eq_notTwoModFourSeries (R : Type*) [Semiring R] :
    sCongruentSeries R 4 = Nat.Partition.notTwoModFourSeries R := by
  ext n; simp [sCongruentCount_four_eq_notTwoModFourCount]

/-- At `s = 4`, `sCongruentSeries R 4` coincides with `Nat.Partition.podSeries R`. -/
theorem sCongruentSeries_four_eq_podSeries (R : Type*) [Semiring R] :
    sCongruentSeries R 4 = Nat.Partition.podSeries R := by
  rw [sCongruentSeries_four_eq_notTwoModFourSeries,
    Nat.Partition.notTwoModFourSeries_eq_podSeries]

/-- Ordinary generating series `\sum_{n \ge 0} D_s(n) X^n \in R\llbracket X \rrbracket` of
`s`-duplicate partitions. -/
@[expose] noncomputable def sDuplicateSeries (R : Type*) [Semiring R] (s : ℕ) : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ (sDuplicateCount s n : R)
theorem sDuplicateSeries_def (R : Type*) [Semiring R] (s : ℕ) :
    sDuplicateSeries R s = PowerSeries.mk fun n ↦ (sDuplicateCount s n : R) := rfl
@[simp, grind =] theorem coeff_sDuplicateSeries (R : Type*) [Semiring R] (s n : ℕ) :
    (sDuplicateSeries R s).coeff n = (sDuplicateCount s n : R) := PowerSeries.coeff_mk n _
@[simp] theorem constantCoeff_sDuplicateSeries (R : Type*) [Semiring R] (s : ℕ) :
    (sDuplicateSeries R s).constantCoeff = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff]; simp
@[simp] theorem map_sDuplicateSeries {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S)
    (s : ℕ) : PowerSeries.map f (sDuplicateSeries R s) = sDuplicateSeries S s :=
  PowerSeries.ext fun _ ↦ by simp

/-- At `s = 4`, `sDuplicateSeries R 4` coincides with `Nat.Partition.podSeries R`. -/
theorem sDuplicateSeries_four_eq_podSeries (R : Type*) [Semiring R] :
    sDuplicateSeries R 4 = Nat.Partition.podSeries R := by
  ext n; simp [sDuplicateCount_four_eq_podCount]

end GeneratingSeries

/-! ### Generating Functions and Infinite Products (Theorems 2--4) -/

section GeneratingProductIdentities

private theorem hasProd_sModular_genFun_discrete {R : Type*} [CommRing R] [TopologicalSpace R]
    [DiscreteTopology R] {s : ℕ} (hs : 2 ≤ s) :
    HasProd (fun i : ℕ ↦
        (1 + X ^ (i + 1) : R⟦X⟧) * Ring.inverse (1 - X ^ (s * (i + 1)) : R⟦X⟧))
      (sModularSeries R s) := by
  have hgf := Nat.Partition.hasProd_genFun
    (fun (_ c : ℕ) ↦ if c % s = 0 ∨ c % s = 1 then (1 : R) else 0)
  rw [← series_eq_genFun (R := R) (fun _ c ↦ c % s = 0 ∨ c % s = 1) (IsSModular s)
    (fun p ↦ by simp [isSModular_iff]) (sModularSeries R s)
    (fun _ ↦ coeff_sModularSeries R s _)] at hgf
  refine hgf.congr_fun fun i ↦ ?_
  let u : ℕ → R⟦X⟧ := fun c ↦ if c % s = 0 ∨ c % s = 1 then X ^ ((i + 1) * c) else 0
  have hu : Summable u := summable_ite_X_pow_mul _ (Nat.succ_ne_zero i)
  have hrange : ∑ c ∈ Finset.range s, u c = 1 + X ^ (i + 1) := by
    rw [← Finset.add_sum_erase _ u (Finset.mem_range.mpr (by omega : 0 < s)),
      ← Finset.add_sum_erase _ u (Finset.mem_erase.mpr ⟨by decide, Finset.mem_range.mpr hs⟩),
      Finset.sum_eq_zero fun c hc ↦ ite_eq_right fun h ↦ by
        simp only [Finset.mem_erase, Finset.mem_range] at hc
        rw [Nat.mod_eq_of_lt hc.2.2] at h; omega, add_zero]
    simp [u, Nat.mod_eq_of_lt (by omega : 1 < s)]
  have htail : ∑' c : ℕ, u (c + s) = X ^ (s * (i + 1)) * ∑' c : ℕ, u c := by
    rw [← hu.tsum_mul_left]; refine tsum_congr fun c ↦ ?_; dsimp [u]; rw [Nat.add_mod_right]
    split_ifs <;> [rw [← pow_add, show s * (i + 1) + (i + 1) * c = (i + 1) * (c + s) by ring];
      rw [mul_zero]]
  have hmul : (1 - X ^ (s * (i + 1))) * ∑' c : ℕ, u c = 1 + X ^ (i + 1) := by
    have hs' := hu.sum_add_tsum_nat_add s; rw [hrange, htail] at hs'; linear_combination -hs'
  rw [show (1 : R⟦X⟧) + ∑' j : ℕ, (if (j + 1) % s = 0 ∨ (j + 1) % s = 1 then
      (1 : R) else 0) • X ^ ((i + 1) * (j + 1)) = ∑' c : ℕ, u c from by
    rw [hu.tsum_eq_zero_add, show u 0 = 1 by simp [u]]
    exact congrArg (1 + ·) (tsum_congr fun j ↦ by dsimp [u]; split_ifs <;> simp),
    ← hmul, mul_right_comm, Ring.mul_inverse_cancel _
      (isUnit_one_sub_X_pow (Nat.mul_ne_zero (by omega) (Nat.succ_ne_zero i))), one_mul]
private theorem expand_partition_mul_tprod {R : Type*} [CommRing R] [TopologicalSpace R]
    [T2Space R] {m : ℕ} (hm : m ≠ 0) :
    expand m hm (Nat.Partition.partitionSeries R) *
      (∏' n : ℕ, (1 - X ^ (m * (n + 1)) : R⟦X⟧)) = 1 := by
  rw [(hasProd_one_sub_X_pow_mul_succ (R := R) hm).tprod_eq, ← map_mul,
    Nat.Partition.partitionSeries_mul_pentagonalSeries, map_one]

/-- **Theorem 2** (`\label{thmmodular}`): for `2 ≤ s`, the `s`-modular generating series
factors as `distinctsSeries R * expand s _ (partitionSeries R)`. -/
theorem sModularSeries_eq_distinctsSeries_mul_expand (R : Type*) [CommRing R] {s : ℕ}
    (hs : 2 ≤ s) :
    sModularSeries R s = Nat.Partition.distinctsSeries R *
      expand s (by omega) (Nat.Partition.partitionSeries R) := by
  let _ : TopologicalSpace R := ⊥; have _ : DiscreteTopology R := ⟨rfl⟩
  exact (hasProd_sModular_genFun_discrete (R := R) hs).unique
    ((Nat.Partition.hasProd_distinctsSeries R).mul
      (hasProd_expand_partitionSeries (R := R) (m := s) (by omega)))

/-- **Theorem 2** (denominator-free pentagonal form): for `2 ≤ s`,
`sModularSeries R s * expand s _ (pentagonalSeries R) = Nat.Partition.distinctsSeries R`. -/
theorem sModularSeries_mul_expand_pentagonalSeries (R : Type*) [CommRing R] {s : ℕ}
    (hs : 2 ≤ s) :
    sModularSeries R s * expand s (by omega) (pentagonalSeries R) =
      Nat.Partition.distinctsSeries R := by
  rw [sModularSeries_eq_distinctsSeries_mul_expand R hs, mul_assoc, ← map_mul,
    Nat.Partition.partitionSeries_mul_pentagonalSeries, map_one, mul_one]

/-- **Theorem 2** (infinite product): for `2 ≤ s`, `sModularSeries R s` has product
`\prod_{n \ge 0} (1 + X^{n + 1}) (1 - X^{s(n + 1)})^{-1}`. -/
theorem hasProd_sModularSeries (R : Type*) [CommRing R] [TopologicalSpace R] {s : ℕ}
    (hs : 2 ≤ s) :
    HasProd (fun n : ℕ ↦ (1 + X ^ (n + 1)) * Ring.inverse (1 - X ^ (s * (n + 1)) : R⟦X⟧))
      (sModularSeries R s) := by
  refine hasProd_of_eventually_coeff_eq fun d ↦ ?_
  let _ : TopologicalSpace R := ⊥; have _ : DiscreteTopology R := ⟨rfl⟩
  exact eventually_coeff_of_hasProd_discrete (hasProd_sModular_genFun_discrete (R := R) hs) d

/-- **Theorem 2** (`tprod` quotient form): over a Hausdorff commutative ring `R`,
`sModularSeries R s = (\prod' n, (1 + X^{n+1})) * Ring.inverse (\prod' n, (1 - X^{s(n+1)}))`. -/
theorem sModularSeries_eq_tprod (R : Type*) [CommRing R] [TopologicalSpace R] [T2Space R]
    {s : ℕ} (hs : 2 ≤ s) :
    sModularSeries R s =
      (∏' n : ℕ, (1 + X ^ (n + 1))) * Ring.inverse (∏' n : ℕ, (1 - X ^ (s * (n + 1)))) := by
  rw [sModularSeries_eq_distinctsSeries_mul_expand R hs, Nat.Partition.distinctsSeries_eq_tprod,
    eq_ringInverse_of_mul_eq_one (expand_partition_mul_tprod (R := R) (m := s) (by omega))]

private theorem hasProd_oddsSeries_filter {R : Type*} [CommRing R] [TopologicalSpace R] :
    HasProd (fun i : ℕ ↦ if Odd (i + 1) then Ring.inverse (1 - X ^ (i + 1) : R⟦X⟧) else 1)
      (Nat.Partition.oddsSeries R) := by
  have hinj : Function.Injective (2 * ·) := fun _ _ h ↦ Nat.mul_left_cancel (by decide : 0 < 2) h
  rw [← hinj.hasProd_iff fun i hi ↦
    ite_eq_right fun ho ↦ hi ⟨i / 2, by dsimp; have := Nat.odd_iff.mp ho; omega⟩]
  exact (Nat.Partition.hasProd_oddsSeries R).congr_fun fun j ↦ by
    rw [Function.comp_apply, ite_eq_left ⟨j, rfl⟩]
private theorem hasProd_sCongruent_genFun_discrete {R : Type*} [CommRing R] [TopologicalSpace R]
    [DiscreteTopology R] {s : ℕ} (hs : Even s) (hs4 : 4 ≤ s) :
    HasProd (fun i : ℕ ↦
        if Odd (i + 1) ∨ s ∣ (i + 1) then Ring.inverse (1 - X ^ (i + 1) : R⟦X⟧) else 1)
      (sCongruentSeries R s) := by
  have hgf := Nat.Partition.hasProd_genFun
    (fun (i c : ℕ) ↦ if c = 0 ∨ Odd i ∨ s ∣ i then (1 : R) else 0)
  rw [← series_eq_genFun (R := R) (fun i c ↦ c = 0 ∨ Odd i ∨ s ∣ i) (IsSCongruent s)
    (fun p ↦ by rw [isSCongruent_iff_odd_or_dvd hs (by omega)]; simp only [Multiset.mem_toFinset]
                exact forall₂_congr fun a ha ↦ by simp [ha])
    (sCongruentSeries R s) (fun _ ↦ coeff_sCongruentSeries R s _)] at hgf
  refine hgf.congr_fun fun i ↦ ?_; by_cases hi : Odd (i + 1) ∨ s ∣ (i + 1)
  · rw [ite_eq_left hi, ← one_add_tsum_X_pow_eq_ringInverse (R := R) i]
    exact congrArg (1 + ·) (tsum_congr fun j ↦ by rw [ite_eq_left (Or.inr hi)])
  · rw [ite_eq_right hi]; simp [hi]

/-- **Theorem 3** (`\label{thmcongruent}`): for `Even s` and `4 ≤ s`,
`sCongruentSeries R s = oddsSeries R * expand s _ (partitionSeries R)`. -/
theorem sCongruentSeries_eq_oddsSeries_mul_expand (R : Type*) [CommRing R] {s : ℕ}
    (hs : Even s) (hs4 : 4 ≤ s) :
    sCongruentSeries R s =
      Nat.Partition.oddsSeries R * expand s (by omega) (Nat.Partition.partitionSeries R) := by
  let _ : TopologicalSpace R := ⊥; have _ : DiscreteTopology R := ⟨rfl⟩
  refine eq_of_hasProd_discrete (hasProd_sCongruent_genFun_discrete (R := R) hs hs4)
    ((hasProd_oddsSeries_filter (R := R)).mul (hasProd_expand_filter_of (R := R) (m := s)
      (by omega) (fun k ↦ Ring.inverse (1 - X ^ k : R⟦X⟧))
      (hasProd_expand_partitionSeries (R := R) (m := s) (by omega)))) fun i ↦ ?_
  by_cases ho : Odd (i + 1) <;> by_cases hd : s ∣ (i + 1)
  · exact absurd (even_iff_two_dvd.mpr ((even_iff_two_dvd.mp hs).trans hd))
      (Nat.not_even_iff_odd.mpr ho)
  all_goals simp [ho, hd]

/-- Antidiagonal convolution formula for `C_s(n)` when `Even s` and `4 ≤ s`. -/
theorem sCongruentCount_eq_sum_antidiagonal {s : ℕ} (hs : Even s) (hs4 : 4 ≤ s) (n : ℕ) :
    sCongruentCount s n =
      ∑ x ∈ Finset.antidiagonal n, (Nat.Partition.odds x.1).card *
        (if s ∣ x.2 then Fintype.card (Nat.Partition (x.2 / s)) else 0) := by
  have hc := congrArg (PowerSeries.coeff n) (sCongruentSeries_eq_oddsSeries_mul_expand ℤ hs hs4)
  rw [coeff_sCongruentSeries, PowerSeries.coeff_mul] at hc
  refine Nat.cast_injective (R := ℤ) (hc.trans ?_)
  rw [Nat.cast_sum]; refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Nat.cast_mul, Nat.Partition.coeff_oddsSeries, PowerSeries.coeff_expand]
  split_ifs <;> simp [Nat.Partition.coeff_partitionSeries]

/-- **Theorem 3** (infinite product): for `Even s` and `4 ≤ s`, `sCongruentSeries R s` has product
`\prod_{n \ge 0} ((1 - X^{2n + 1}) (1 - X^{s(n + 1)}))^{-1}`. -/
theorem hasProd_sCongruentSeries (R : Type*) [CommRing R] [TopologicalSpace R] {s : ℕ}
    (hs : Even s) (hs4 : 4 ≤ s) :
    HasProd (fun n : ℕ ↦
        Ring.inverse ((1 - X ^ (2 * n + 1)) * (1 - X ^ (s * (n + 1)) : R⟦X⟧)))
      (sCongruentSeries R s) := by
  refine hasProd_of_eventually_coeff_eq fun d ↦ ?_
  let _ : TopologicalSpace R := ⊥; have _ : DiscreteTopology R := ⟨rfl⟩
  have hmul := (sCongruentSeries_eq_oddsSeries_mul_expand R hs hs4).symm ▸
    (Nat.Partition.hasProd_oddsSeries R).mul
      (hasProd_expand_partitionSeries (R := R) (m := s) (by omega))
  exact eventually_coeff_of_hasProd_discrete (hmul.congr_fun fun n ↦
    ringInverse_mul_eq_mul_ringInverse
      (isUnit_one_sub_X_pow (R := R) (by omega : 2 * n + 1 ≠ 0))
      (isUnit_one_sub_X_pow (R := R) (Nat.mul_ne_zero (by omega) (Nat.succ_ne_zero n)))) d

/-- **Theorem 3** (`tprod` quotient form): over a Hausdorff commutative ring `R`,
`sCongruentSeries R s = Ring.inverse ((\prod' n, (1 - X^{2n+1})) * (\prod' n, (1 - X^{s(n+1)})))`.
-/
theorem sCongruentSeries_eq_tprod (R : Type*) [CommRing R] [TopologicalSpace R] [T2Space R]
    {s : ℕ} (hs : Even s) (hs4 : 4 ≤ s) :
    sCongruentSeries R s =
      Ring.inverse
        ((∏' n : ℕ, (1 - X ^ (2 * n + 1))) * (∏' n : ℕ, (1 - X ^ (s * (n + 1))))) := by
  refine (eq_ringInverse_of_mul_eq_one ?_).symm
  rw [sCongruentSeries_eq_oddsSeries_mul_expand R hs hs4, mul_mul_mul_comm,
    Nat.Partition.oddsSeries_mul_tprod_one_sub_odd R,
    expand_partition_mul_tprod (R := R) (m := s) (by omega), mul_one]

private theorem hasProd_sDuplicate_genFun_discrete {R : Type*} [CommRing R] [TopologicalSpace R]
    [DiscreteTopology R] {s : ℕ} :
    HasProd (fun i : ℕ ↦
        if s / 2 ∣ (i + 1) then Ring.inverse (1 - X ^ (i + 1) : R⟦X⟧) else (1 + X ^ (i + 1)))
      (sDuplicateSeries R s) := by
  have hgf := Nat.Partition.hasProd_genFun
    (fun (i c : ℕ) ↦ if s / 2 ∣ i ∨ c ≤ 1 then (1 : R) else 0)
  rw [← series_eq_genFun (R := R) (fun i c ↦ s / 2 ∣ i ∨ c ≤ 1) (IsSDuplicate s)
    (fun p ↦ by simp only [isSDuplicate_iff, Multiset.mem_toFinset]
                exact forall₂_congr fun _ _ ↦ by rw [imp_iff_not_or, not_lt, or_comm])
    (sDuplicateSeries R s) (fun _ ↦ coeff_sDuplicateSeries R s _)] at hgf
  refine hgf.congr_fun fun i ↦ ?_; by_cases hi : s / 2 ∣ (i + 1)
  · rw [ite_eq_left hi, ← one_add_tsum_X_pow_eq_ringInverse (R := R) i]
    exact congrArg (1 + ·) (tsum_congr fun j ↦ by rw [ite_eq_left (Or.inl hi)])
  · rw [ite_eq_right hi, tsum_eq_single 0 (fun j hj ↦ by rw [ite_eq_right (by omega), zero_smul]),
      ite_eq_left (Or.inr le_rfl), one_smul, zero_add, mul_one]

/-- **Theorem 4** (`\label{thmduplicate}`): for `Even s` and `4 ≤ s`,
`sDuplicateSeries R s * expand (s / 2) _ (distinctsSeries R) *`
`expand (s / 2) _ (pentagonalSeries R) = distinctsSeries R`. -/
theorem sDuplicateSeries_mul_expand_distincts_mul_pentagonal (R : Type*) [CommRing R] {s : ℕ}
    (_hs : Even s) (hs4 : 4 ≤ s) :
    sDuplicateSeries R s * expand (s / 2) (by omega) (Nat.Partition.distinctsSeries R) *
        expand (s / 2) (by omega) (pentagonalSeries R) =
      Nat.Partition.distinctsSeries R := by
  let _ : TopologicalSpace R := ⊥; have _ : DiscreteTopology R := ⟨rfl⟩
  have hm : s / 2 ≠ 0 := by omega
  refine eq_of_hasProd_discrete (((hasProd_sDuplicate_genFun_discrete (R := R) (s := s)).mul
    (hasProd_expand_filter_of hm (fun k ↦ (1 + X ^ k : R⟦X⟧))
      (hasProd_one_add_X_pow_mul_succ hm))).mul (hasProd_expand_filter_of hm
        (fun k ↦ (1 - X ^ k : R⟦X⟧)) (hasProd_one_sub_X_pow_mul_succ hm)))
    (Nat.Partition.hasProd_distinctsSeries R) fun i ↦ ?_
  by_cases hi : s / 2 ∣ (i + 1) <;> [rw [ite_eq_left hi, ite_eq_left hi, ite_eq_left hi,
    mul_right_comm, Ring.inverse_mul_cancel _ (isUnit_one_sub_X_pow (Nat.succ_ne_zero i)),
    one_mul]; simp [hi]]

/-- **Theorem 4** (infinite product): for `Even s` and `4 ≤ s`, `sDuplicateSeries R s` has product
`\prod_{n \ge 0} (1 + X^{n + 1}) ((1 + X^{(s/2)(n + 1)}) (1 - X^{(s/2)(n + 1)}))^{-1}`. -/
theorem hasProd_sDuplicateSeries (R : Type*) [CommRing R] [TopologicalSpace R] {s : ℕ}
    (hs : Even s) (hs4 : 4 ≤ s) :
    HasProd (fun n : ℕ ↦
        (1 + X ^ (n + 1)) *
          Ring.inverse ((1 + X ^ ((s / 2) * (n + 1))) * (1 - X ^ ((s / 2) * (n + 1)) : R⟦X⟧)))
      (sDuplicateSeries R s) := by
  refine hasProd_of_eventually_coeff_eq fun d ↦ ?_
  let _ : TopologicalSpace R := ⊥; have _ : DiscreteTopology R := ⟨rfl⟩
  let E : R⟦X⟧ := expand (s / 2) (by omega) (Nat.Partition.distinctsSeries R)
  have hmul := (Nat.Partition.hasProd_distinctsSeries R).mul
    ((hasProd_ringInverse_one_add_X_pow_mul_succ (R := R) (m := s / 2) (by omega)).mul
      (hasProd_expand_partitionSeries (R := R) (m := s / 2) (by omega)))
  have hlim : Nat.Partition.distinctsSeries R * (Ring.inverse E *
      expand (s / 2) (by omega) (Nat.Partition.partitionSeries R)) = sDuplicateSeries R s := by
    rw [← sDuplicateSeries_mul_expand_distincts_mul_pentagonal R hs hs4,
      show ∀ a b : R⟦X⟧, (sDuplicateSeries R s * E * a) * (Ring.inverse E * b) =
        sDuplicateSeries R s * (E * Ring.inverse E) * (a * b) from fun _ _ ↦ by ring,
      Ring.mul_inverse_cancel _ (PowerSeries.isUnit_iff_constantCoeff.mpr (by simp [E])),
      mul_one, ← map_mul, Nat.Partition.pentagonalSeries_mul_partitionSeries, map_one, mul_one]
  refine eventually_coeff_of_hasProd_discrete ((hlim ▸ hmul).congr_fun fun n ↦ ?_) d
  have hne : (s / 2) * (n + 1) ≠ 0 := Nat.mul_ne_zero (by omega) (Nat.succ_ne_zero n)
  rw [ringInverse_mul_eq_mul_ringInverse (isUnit_one_add_X_pow hne) (isUnit_one_sub_X_pow hne)]

/-- **Theorem 4** (`tprod` quotient form): over a Hausdorff commutative ring `R`,
`sDuplicateSeries R s = (\prod' n, (1 + X^{n + 1})) *`
`Ring.inverse ((\prod' n, (1 + X^{(s/2)(n + 1)})) * (\prod' n, (1 - X^{(s/2)(n + 1)})))`. -/
theorem sDuplicateSeries_eq_tprod (R : Type*) [CommRing R] [TopologicalSpace R] [T2Space R]
    {s : ℕ} (hs : Even s) (hs4 : 4 ≤ s) :
    sDuplicateSeries R s =
      (∏' n : ℕ, (1 + X ^ (n + 1))) *
        Ring.inverse ((∏' n : ℕ, (1 + X ^ ((s / 2) * (n + 1)))) *
          (∏' n : ℕ, (1 - X ^ ((s / 2) * (n + 1))))) := by
  rw [← Nat.Partition.distinctsSeries_eq_tprod,
    (hasProd_one_add_X_pow_mul_succ (R := R) (m := s / 2) (by omega)).tprod_eq,
    (hasProd_one_sub_X_pow_mul_succ (R := R) (m := s / 2) (by omega)).tprod_eq]
  let E : R⟦X⟧ := expand (s / 2) (by omega) (Nat.Partition.distinctsSeries R)
  let P : R⟦X⟧ := expand (s / 2) (by omega) (pentagonalSeries R)
  have hu : IsUnit (E * P) := (PowerSeries.isUnit_iff_constantCoeff.mpr (by simp [E])).mul
    (IsUnit.of_mul_eq_one _ (by rw [← map_mul, Nat.Partition.pentagonalSeries_mul_partitionSeries,
      map_one] : P * expand (s / 2) (by omega) (Nat.Partition.partitionSeries R) = 1))
  change sDuplicateSeries R s = Nat.Partition.distinctsSeries R * Ring.inverse (E * P)
  rw [← sDuplicateSeries_mul_expand_distincts_mul_pentagonal R hs hs4,
    mul_assoc _ E P, mul_assoc _ (E * P), Ring.mul_inverse_cancel _ hu, mul_one]

end GeneratingProductIdentities

/-! ### Theorem 5: Equinumerosity and Section 2 Examples -/

section EquinumerosityAndExamples

private theorem expand_half_distincts_mul_pentagonal (R : Type*) [CommRing R] {s : ℕ}
    (hs : Even s) (hs4 : 4 ≤ s) :
    expand (s / 2) (by omega) (Nat.Partition.distinctsSeries R) *
        expand (s / 2) (by omega) (pentagonalSeries R) =
      expand s (by omega) (pentagonalSeries R) := by
  have hm : s / 2 * 2 = s := by obtain ⟨k, rfl⟩ := hs; omega
  rw [← map_mul, Nat.Partition.distinctsSeries_mul_pentagonalSeries,
    ← PowerSeries.expand_mul (s / 2) (by omega) 2 (NeZero.ne 2)]; simp only [hm]
private theorem eq_of_mul_expand_pentagonal_eq {s : ℕ} (hs : 2 ≤ s) {A B : ℤ⟦X⟧}
    (h : A * expand s (by omega) (pentagonalSeries ℤ) =
      B * expand s (by omega) (pentagonalSeries ℤ)) : A = B := by
  have hexp : expand s (by omega) (pentagonalSeries ℤ) *
      expand s (by omega) (Nat.Partition.partitionSeries ℤ) = 1 := by
    rw [← map_mul, Nat.Partition.pentagonalSeries_mul_partitionSeries, map_one]
  simpa only [mul_assoc, hexp, mul_one] using
    congrArg (· * expand s (by omega) (Nat.Partition.partitionSeries ℤ)) h

/-- **Theorem 5** (`\label{thmequivalence}`): equality of `M_s(n)` and `C_s(n)` generating series
over any semiring `R`. -/
theorem sModularSeries_eq_sCongruentSeries (R : Type*) [Semiring R] {s : ℕ}
    (hs : Even s) (hs4 : 4 ≤ s) : sModularSeries R s = sCongruentSeries R s := by
  have hZ : sModularSeries ℤ s = sCongruentSeries ℤ s := eq_of_mul_expand_pentagonal_eq
    (by omega : 2 ≤ s) (by rw [sModularSeries_mul_expand_pentagonalSeries ℤ (by omega),
      sCongruentSeries_eq_oddsSeries_mul_expand ℤ hs hs4, mul_assoc, ← map_mul,
      Nat.Partition.partitionSeries_mul_pentagonalSeries, map_one, mul_one,
      Nat.Partition.oddsSeries_eq_distinctsSeries])
  ext n; simp [show sModularCount s n = sCongruentCount s n from
    Nat.cast_injective (R := ℤ) (by simpa using congrArg (PowerSeries.coeff n) hZ)]

/-- **Theorem 5** (`\label{thmequivalence}`): equality of `C_s(n)` and `D_s(n)` generating series
over any semiring `R`. -/
theorem sCongruentSeries_eq_sDuplicateSeries (R : Type*) [Semiring R] {s : ℕ}
    (hs : Even s) (hs4 : 4 ≤ s) : sCongruentSeries R s = sDuplicateSeries R s := by
  have hZ : sModularSeries ℤ s = sDuplicateSeries ℤ s := eq_of_mul_expand_pentagonal_eq
    (by omega : 2 ≤ s) (by rw [sModularSeries_mul_expand_pentagonalSeries ℤ (by omega),
      ← expand_half_distincts_mul_pentagonal ℤ hs hs4, ← mul_assoc,
      sDuplicateSeries_mul_expand_distincts_mul_pentagonal ℤ hs hs4])
  refine (sModularSeries_eq_sCongruentSeries R hs hs4).symm.trans ?_
  ext n; simp [show sModularCount s n = sDuplicateCount s n from
    Nat.cast_injective (R := ℤ) (by simpa using congrArg (PowerSeries.coeff n) hZ)]

/-- **Theorem 5** (`\label{thmequivalence}`): for every even `s ≥ 4` and `n : ℕ`,
`M_s(n) = C_s(n) = D_s(n)`. -/
theorem sModularCount_eq_sCongruentCount_eq_sDuplicateCount {s : ℕ}
    (hs : Even s) (hs4 : 4 ≤ s) (n : ℕ) :
    sModularCount s n = sCongruentCount s n ∧ sCongruentCount s n = sDuplicateCount s n :=
  ⟨Nat.cast_injective (R := ℤ) (by
      simpa using congrArg (PowerSeries.coeff n) (sModularSeries_eq_sCongruentSeries ℤ hs hs4)),
   Nat.cast_injective (R := ℤ) (by
      simpa using congrArg (PowerSeries.coeff n) (sCongruentSeries_eq_sDuplicateSeries ℤ hs hs4))⟩

private theorem coeff_mul_range {R : Type*} [Semiring R] (a b : R⟦X⟧) (n : ℕ) :
    (a * b).coeff n = ∑ k ∈ Finset.range (n + 1), a.coeff k * b.coeff (n - k) :=
  (PowerSeries.coeff_mul n a b).trans
    (Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun x y ↦ a.coeff x * b.coeff y) n)
private def pentCoeff8 : ℕ → ℤ | 0 => 1 | 1 => -1 | 2 => -1 | 5 => 1 | 7 => 1 | _ => 0
private def dist8 : ℕ → ℕ
  | 0 | 1 | 2 => 1 | 3 | 4 => 2 | 5 => 3 | 6 => 4 | 7 => 5 | _ => 6
private theorem coeff_pentagonal_eq_of_le_eight {k : ℕ} (hk : k ≤ 8) :
    (pentagonalSeries ℤ).coeff k = pentCoeff8 k := by
  have hp (j : ℤ) (c) (hc : (j * (3 * j - 1) / 2).toNat = c)
      (hv : (j.negOnePow : ℤ) = pentCoeff8 c) : (pentagonalSeries ℤ).coeff c = pentCoeff8 c := by
    rw [← pentagonal_def] at hc; subst hc
    rw [PowerSeries.coeff_pentagonalSeries_pentagonal, Int.cast_id]; exact hv
  have hnot : ∀ a ≤ 8, a ∉ ({0, 1, 2, 5, 7} : Finset ℕ) → a ∉ Set.range pentagonal := by
    rintro a ha hmem ⟨j, hj⟩; obtain ⟨_, _⟩ := neg_le_and_le_of_pentagonal_le (hj ▸ ha)
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hmem
    interval_cases j <;> simp only [pentagonal_def] at hj <;> omega
  interval_cases k <;> first
    | exact PowerSeries.coeff_pentagonalSeries_eq_zero ℤ (hnot _ (by decide) (by decide))
    | exact hp 0 _ (by decide) (by decide) | exact hp 1 _ (by decide) (by decide)
    | exact hp (-1) _ (by decide) (by decide) | exact hp 2 _ (by decide) (by decide)
    | exact hp (-2) _ (by decide) (by decide)
private theorem card_distincts_eq_dist8 :
    ∀ n ≤ 8, (Nat.Partition.distincts n).card = dist8 n := fun n hn ↦ by
  induction n using Nat.strongRecOn with | ind n ih =>
    have hc := congrArg (PowerSeries.coeff n)
      (Nat.Partition.distinctsSeries_mul_pentagonalSeries ℤ)
    rw [coeff_mul_range, Finset.sum_range_succ] at hc
    simp only [Nat.Partition.coeff_distinctsSeries, PowerSeries.coeff_expand, tsub_self] at hc
    rw [coeff_pentagonal_eq_of_le_eight (k := 0) (by decide), show pentCoeff8 0 = 1 by decide,
      mul_one, Finset.sum_congr rfl fun k hk ↦ by
        rw [ih k (Finset.mem_range.mp hk) ((Finset.mem_range.mp hk).le.trans hn),
          coeff_pentagonal_eq_of_le_eight (by omega)],
      show (if 2 ∣ n then (pentagonalSeries ℤ).coeff (n / 2) else 0) =
        if 2 ∣ n then pentCoeff8 (n / 2) else 0 from by
          split_ifs; exacts [coeff_pentagonal_eq_of_le_eight (by omega), rfl]] at hc
    have hval : (dist8 n : ℤ) = (if 2 ∣ n then pentCoeff8 (n / 2) else 0) -
        ∑ k ∈ Finset.range n, (dist8 k : ℤ) * pentCoeff8 (n - k) := by interval_cases n <;> decide
    exact Nat.cast_injective (R := ℤ) (by omega)
private theorem sModularCount_step {s n : ℕ} (hs : 2 ≤ s) (hn : n ≤ 8) :
    (sModularCount s n : ℤ) = (dist8 n : ℤ) -
      ∑ k ∈ (Finset.range n).filter (fun k ↦ s ∣ (n - k)),
        (sModularCount s k : ℤ) * pentCoeff8 ((n - k) / s) := by
  have hc := congrArg (PowerSeries.coeff n) (sModularSeries_mul_expand_pentagonalSeries ℤ hs)
  rw [coeff_mul_range, Finset.sum_range_succ] at hc
  simp only [coeff_sModularSeries, PowerSeries.coeff_expand, Nat.Partition.coeff_distinctsSeries,
    tsub_self, Nat.zero_div, card_distincts_eq_dist8 n hn, ite_eq_left (dvd_zero s),
    coeff_pentagonal_eq_of_le_eight (k := 0) (by decide), show pentCoeff8 0 = 1 by decide,
    mul_one, mul_ite, mul_zero] at hc
  rw [← Finset.sum_filter, Finset.sum_congr rfl fun k hk ↦ by
    have := Finset.mem_range.mp (Finset.mem_filter.mp hk).1
    rw [coeff_pentagonal_eq_of_le_eight ((Nat.div_le_self _ _).trans (by omega))]] at hc; omega

/-- Section 2 example (`paper.tex:311`): `M_4(8) = 10`. -/
theorem sModularCount_four_eight : sModularCount 4 8 = 10 := by
  have h8 := sModularCount_step (s := 4) (n := 8) (by decide) (by decide)
  rw [show (Finset.range 8).filter (fun k ↦ 4 ∣ (8 - k)) = {0, 4} by decide,
    Finset.sum_pair (by decide), sModularCount_zero, sModularCount_four_four,
    show dist8 8 = 6 by decide, show pentCoeff8 ((8 - 0) / 4) = -1 by decide,
    show pentCoeff8 ((8 - 4) / 4) = -1 by decide] at h8; omega

/-- Section 2 example (`paper.tex:323`): `C_6(8) = 7`. -/
theorem sCongruentCount_six_eight : sCongruentCount 6 8 = 7 := by
  have h2 := sModularCount_step (s := 6) (n := 2) (by decide) (by decide)
  have h8 := sModularCount_step (s := 6) (n := 8) (by decide) (by decide)
  rw [show (Finset.range 2).filter (fun k ↦ 6 ∣ (2 - k)) = ∅ by decide, Finset.sum_empty,
    show dist8 2 = 1 by decide] at h2
  rw [show (Finset.range 8).filter (fun k ↦ 6 ∣ (8 - k)) = {2} by decide, Finset.sum_singleton,
    show dist8 8 = 6 by decide, show pentCoeff8 ((8 - 2) / 6) = -1 by decide] at h8
  have := (sModularCount_eq_sCongruentCount_eq_sDuplicateCount
    (s := 6) (by decide) (by decide) 8).1; omega

/-- Section 2 example (`paper.tex:340`): `D_6(6) = 5`. -/
theorem sDuplicateCount_six_six : sDuplicateCount 6 6 = 5 := by
  have h6 := sModularCount_step (s := 6) (n := 6) (by decide) (by decide)
  rw [show (Finset.range 6).filter (fun k ↦ 6 ∣ (6 - k)) = {0} by decide, Finset.sum_singleton,
    sModularCount_zero, show dist8 6 = 4 by decide,
    show pentCoeff8 ((6 - 0) / 6) = -1 by decide] at h6
  have := sModularCount_eq_sCongruentCount_eq_sDuplicateCount (s := 6) (by decide) (by decide) 6
  omega

end EquinumerosityAndExamples

/-! ### Shared Partwise Construction Helpers -/

section PartwiseHelpers

private def ofParts {n : ℕ} (M : Multiset ℕ) (hpos : ∀ a ∈ M, 0 < a) (hsum : M.sum = n) :
    Nat.Partition n where parts := M; parts_pos ha := hpos _ ha; parts_sum := hsum
@[simp] private theorem ofParts_parts {n : ℕ} (M : Multiset ℕ) (hpos : ∀ a ∈ M, 0 < a)
    (hsum : M.sum = n) : (ofParts M hpos hsum).parts = M := rfl
private def repPart {n : ℕ} (u a : ℕ) (ha : 0 < a) (hsum : u * a = n) : Nat.Partition n :=
  ofParts (Multiset.replicate u a) (fun _ h ↦ (Multiset.mem_replicate.mp h).2 ▸ ha)
    (by simpa [smul_eq_mul] using hsum)
@[simp] private theorem repPart_parts {n u a : ℕ} (ha : 0 < a) (hsum : u * a = n) :
    (repPart u a ha hsum).parts = Multiset.replicate u a := rfl
private theorem sum_count_mul_parts {n : ℕ} (p : Nat.Partition n) :
    ∑ a ∈ p.parts.toFinset, p.parts.count a * a = n := by
  simpa [smul_eq_mul] using (Finset.sum_multiset_count p.parts).symm.trans p.parts_sum
private def partitionOfPartMap {n : ℕ} (p : Nat.Partition n) (F : ℕ → ℕ → Multiset ℕ)
    (hpos : ∀ a ∈ p.parts, ∀ b ∈ F a (p.parts.count a), 0 < b)
    (hsum : ∀ a ∈ p.parts, (F a (p.parts.count a)).sum = p.parts.count a * a) :
    Nat.Partition n :=
  ofParts (∑ a ∈ p.parts.toFinset, F a (p.parts.count a))
    (fun _ hb ↦ let ⟨a, ha, hb'⟩ := Multiset.mem_sum.mp hb
      hpos a (Multiset.mem_toFinset.mp ha) _ hb')
    (by rw [Multiset.sum_sum, Finset.sum_congr rfl fun a ha ↦
      hsum a (Multiset.mem_toFinset.mp ha), sum_count_mul_parts])
@[simp] private theorem partitionOfPartMap_parts {n : ℕ} (p : Nat.Partition n)
    (F : ℕ → ℕ → Multiset ℕ) hpos hsum :
    (partitionOfPartMap p F hpos hsum).parts =
      ∑ a ∈ p.parts.toFinset, F a (p.parts.count a) := rfl
private theorem sum_toFinset_count_eq {n : ℕ} (p : Nat.Partition n) (f : ℕ → ℕ → ℕ)
    (hf0 : ∀ x, f x 0 = 0) (b : ℕ) :
    ∑ a ∈ p.parts.toFinset, (if a = b then f a (p.parts.count a) else 0) =
      f b (p.parts.count b) := by
  rw [Finset.sum_ite_eq']; split_ifs with h
  exacts [rfl, by rw [Multiset.count_eq_zero.mpr (mt Multiset.mem_toFinset.mpr h), hf0]]
private theorem sum_toFinset_count_mul {n : ℕ} (p : Nat.Partition n) {m : ℕ} (hm : 0 < m)
    (f : ℕ → ℕ → ℕ) (hf0 : ∀ x, f x 0 = 0) (b : ℕ) :
    ∑ a ∈ p.parts.toFinset, (if m * a = b then f a (p.parts.count a) else 0) =
      if m ∣ b then f (b / m) (p.parts.count (b / m)) else 0 := by
  by_cases hd : m ∣ b
  · rw [ite_eq_left hd, ← sum_toFinset_count_eq p f hf0 (b / m)]
    exact Finset.sum_congr rfl fun a _ ↦ by simp only [show m * a = b ↔ a = b / m from
      ⟨fun h ↦ h ▸ (Nat.mul_div_cancel_left a hm).symm, fun h ↦ h ▸ Nat.mul_div_cancel' hd⟩]
  · rw [ite_eq_right hd]
    exact Finset.sum_eq_zero fun a _ ↦ ite_eq_right fun (h : m * a = b) ↦ hd ⟨a, h.symm⟩
private theorem count_ite_replicate {P : Prop} [Decidable P] (k x b : ℕ) :
    (if P then Multiset.replicate k x else 0).count b = if P ∧ x = b then k else 0 := by
  split_ifs <;> simp_all [Multiset.count_replicate]
private theorem eq_mul_iff_dvd_div {m a b : ℕ} (hm : 0 < m) : b = m * a ↔ m ∣ b ∧ b / m = a :=
  ⟨fun h ↦ h ▸ ⟨dvd_mul_right _ _, Nat.mul_div_cancel_left a hm⟩,
   fun ⟨hd, hdiv⟩ ↦ hdiv ▸ (Nat.mul_div_cancel' hd).symm⟩
private theorem isSModular_ofParts_replicate {s n u a : ℕ} {p : Nat.Partition n}
    (hp : p.parts = Multiset.replicate u a) (hmod : u = 0 ∨ u % s = 0 ∨ u % s = 1) :
    p ∈ sModularPartitions s n := by
  rw [mem_sModularPartitions, isSModular_iff_forall]; intro x; rw [hp, Multiset.count_replicate]
  split_ifs; exacts [by rcases hmod with rfl | h0 | h1 <;> simp [*], by simp [Nat.zero_mod]]
private theorem sum_partMap_replicate {n u a : ℕ} {p : Nat.Partition n}
    (hp : p.parts = Multiset.replicate u a) (hu : u ≠ 0) (F : ℕ → ℕ → Multiset ℕ) :
    (∑ x ∈ p.parts.toFinset, F x (p.parts.count x)) = F a u := by
  rw [show p.parts.toFinset = {a} by ext y; simp [hp, hu], Finset.sum_singleton, hp,
    Multiset.count_replicate_self]

end PartwiseHelpers

/-! ### Constructive Bijections Between `sModularPartitions` and `sDuplicatePartitions` -/

section ConstructiveBijections

private def sModularToCell (s a u : ℕ) : Multiset ℕ :=
  Multiset.replicate (2 * (u / s)) (s / 2 * a) + Multiset.replicate (u % s) a
private def sModularToPart {s n : ℕ} (hs : Even s) (hs4 : 4 ≤ s) (p : Nat.Partition n) :
    Nat.Partition n :=
  partitionOfPartMap p (sModularToCell s)
    (fun a ha _ hb ↦ by
      rcases Multiset.mem_add.mp hb with h | h <;> rw [(Multiset.mem_replicate.mp h).2]
      exacts [Nat.mul_pos (by omega) (p.parts_pos ha), p.parts_pos ha])
    (fun a _ ↦ by
      have h2m : 2 * (s / 2) = s := by obtain ⟨k, rfl⟩ := hs; omega
      simp only [sModularToCell, Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul]
      rw [show 2 * (p.parts.count a / s) * (s / 2 * a) + p.parts.count a % s * a =
        (2 * (s / 2) * (p.parts.count a / s) + p.parts.count a % s) * a by ring,
        h2m, Nat.div_add_mod])
private theorem count_sModularToPart {s n : ℕ} (_hs : Even s) (hs4 : 4 ≤ s) (p : Nat.Partition n)
    (b : ℕ) : (sModularToPart _hs hs4 p).parts.count b =
      (if s / 2 ∣ b then 2 * (p.parts.count (b / (s / 2)) / s) else 0) + p.parts.count b % s := by
  simp only [sModularToPart, partitionOfPartMap_parts, sModularToCell, Multiset.count_sum',
    Multiset.count_add, Multiset.count_replicate, Finset.sum_add_distrib]
  rw [sum_toFinset_count_mul p (by omega) (fun _ c ↦ 2 * (c / s)) (by simp) b,
    sum_toFinset_count_eq p (fun _ c ↦ c % s) (by simp) b]
private def sModularFromCell (s b u : ℕ) : Multiset ℕ :=
  (if s / 2 ∣ b then Multiset.replicate (s * (u / 2)) (b / (s / 2)) else 0) +
    Multiset.replicate (u % 2) b
private def sModularFromPart {s n : ℕ} (hs : Even s) (hs4 : 4 ≤ s) {q : Nat.Partition n}
    (hq : q ∈ sDuplicatePartitions s n) : Nat.Partition n :=
  partitionOfPartMap q (sModularFromCell s)
    (fun b hb _ ha ↦ (Multiset.mem_add.mp ha).elim
      (fun h ↦ by split_ifs at h with hd <;> [exact (Multiset.mem_replicate.mp h).2 ▸
        Nat.div_pos (Nat.le_of_dvd (q.parts_pos hb) hd) (by omega); simp at h])
      fun h ↦ (Multiset.mem_replicate.mp h).2 ▸ q.parts_pos hb)
    (fun b hb ↦ by
      obtain ⟨m, rfl⟩ := hs; have hm : (m + m) / 2 = m := by omega
      have hdup := (isSDuplicate_iff_count_le_one (m + m)).mp (mem_sDuplicatePartitions.mp hq)
      dsimp [sModularFromCell]; rw [hm]; by_cases hd : m ∣ b
      · rw [ite_eq_left hd]; simp only [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul]
        rw [show (m + m) * (q.parts.count b / 2) * (b / m) + q.parts.count b % 2 * b =
          2 * (q.parts.count b / 2) * (m * (b / m)) + q.parts.count b % 2 * b by ring,
          Nat.mul_div_cancel' hd, ← add_mul, Nat.div_add_mod]
      · rw [ite_eq_right hd, zero_add, Multiset.sum_replicate, smul_eq_mul,
          Nat.mod_eq_of_lt (by have := hdup b hb (by rwa [hm]); omega)])
private theorem count_sModularFromPart {s n : ℕ} (_hs : Even s) (hs4 : 4 ≤ s)
    {q : Nat.Partition n} (hq : q ∈ sDuplicatePartitions s n) (a : ℕ) :
    (sModularFromPart _hs hs4 hq).parts.count a =
      s * (q.parts.count (s / 2 * a) / 2) + q.parts.count a % 2 := by
  simp only [sModularFromPart, partitionOfPartMap_parts, sModularFromCell, Multiset.count_sum',
    Multiset.count_add, Multiset.count_replicate, Finset.sum_add_distrib]
  rw [sum_toFinset_count_eq q (fun _ c ↦ c % 2) (by simp) a]; congr 1
  simp only [count_ite_replicate, ← eq_mul_iff_dvd_div (by omega : 0 < s / 2)]
  exact sum_toFinset_count_eq q (fun _ c ↦ s * (c / 2)) (by simp) (s / 2 * a)
private theorem sModularToPart_mem {s n : ℕ} (hs : Even s) (hs4 : 4 ≤ s) {p : Nat.Partition n}
    (hp : p ∈ sModularPartitions s n) : sModularToPart hs hs4 p ∈ sDuplicatePartitions s n := by
  rw [mem_sDuplicatePartitions, isSDuplicate_iff_count_le_one]; intro b _ hnd
  rw [count_sModularToPart, ite_eq_right hnd, zero_add]
  have := isSModular_iff_forall.mp (mem_sModularPartitions.mp hp) b; omega
private theorem sModularFromPart_mem {s n : ℕ} (hs : Even s) (hs4 : 4 ≤ s) {q : Nat.Partition n}
    (hq : q ∈ sDuplicatePartitions s n) :
    sModularFromPart hs hs4 hq ∈ sModularPartitions s n := by
  rw [mem_sModularPartitions, isSModular_iff_forall]; intro a
  rw [count_sModularFromPart, Nat.mul_add_mod_self_left,
    Nat.mod_eq_of_lt ((Nat.mod_lt _ Nat.zero_lt_two).trans (by omega))]
  have := Nat.mod_lt (q.parts.count a) Nat.zero_lt_two; omega

/-- Repaired constructive bijection `M_s(n) ≃ D_s(n)` for every even `s ≥ 4` and `n : ℕ`:
`a^{sq + r} ↦ (s a / 2)^{2q}, a^r` (`r ∈ {0, 1}`). Matches Table 3 (`paper.tex:655`). -/
def sModularEquivSDuplicate {s : ℕ} (hs : Even s) (hs4 : 4 ≤ s) (n : ℕ) :
    {p // p ∈ sModularPartitions s n} ≃ {q // q ∈ sDuplicatePartitions s n} where
  toFun p := ⟨sModularToPart hs hs4 p.1, sModularToPart_mem hs hs4 p.2⟩
  invFun q := ⟨sModularFromPart hs hs4 q.2, sModularFromPart_mem hs hs4 q.2⟩
  left_inv p := Subtype.ext (Nat.Partition.ext (Nat.Partition.parts_eq_of_count_succ fun k ↦ by
    change (sModularFromPart hs hs4 (sModularToPart_mem hs hs4 p.2)).parts.count (k + 1) = _
    rw [count_sModularFromPart, count_sModularToPart, count_sModularToPart,
      ite_eq_left (dvd_mul_right (s / 2) (k + 1)), Nat.mul_div_cancel_left (k + 1) (by omega)]
    have := isSModular_iff_forall.mp (mem_sModularPartitions.mp p.2) (s / 2 * (k + 1))
    have := isSModular_iff_forall.mp (mem_sModularPartitions.mp p.2) (k + 1)
    rw [show (2 * (p.1.parts.count (k + 1) / s) + p.1.parts.count (s / 2 * (k + 1)) % s) / 2 =
        p.1.parts.count (k + 1) / s by omega,
      show ((if s / 2 ∣ (k + 1) then 2 * (p.1.parts.count ((k + 1) / (s / 2)) / s) else 0) +
        p.1.parts.count (k + 1) % s) % 2 = p.1.parts.count (k + 1) % s by split_ifs <;> omega,
      Nat.div_add_mod]))
  right_inv q := Subtype.ext (Nat.Partition.ext (Nat.Partition.parts_eq_of_count_succ fun k ↦ by
    change (sModularToPart hs hs4 (sModularFromPart hs hs4 q.2)).parts.count (k + 1) = _
    rw [count_sModularToPart, count_sModularFromPart, count_sModularFromPart,
      Nat.mul_add_mod_self_left,
      Nat.mod_eq_of_lt ((Nat.mod_lt _ Nat.zero_lt_two).trans (by omega))]
    by_cases hd : s / 2 ∣ (k + 1)
    · rw [ite_eq_left hd, Nat.mul_div_cancel' hd, Nat.mul_add_div (by omega),
        Nat.div_eq_of_lt ((Nat.mod_lt _ Nat.zero_lt_two).trans (by omega)), add_zero,
        Nat.div_add_mod]
    · rw [ite_eq_right hd, zero_add]
      have hdup := (isSDuplicate_iff_count_le_one s).mp (mem_sDuplicatePartitions.mp q.2)
      exact Nat.mod_eq_of_lt (if hm : k + 1 ∈ q.1.parts then by have := hdup _ hm hd; omega
        else by simp [Multiset.count_eq_zero.mpr hm])))

@[simp] theorem sModularEquivSDuplicate_apply_count {s : ℕ} (hs : Even s) (hs4 : 4 ≤ s) (n b : ℕ)
    (p : {p // p ∈ sModularPartitions s n}) :
    (sModularEquivSDuplicate hs hs4 n p).1.parts.count b =
      (if s / 2 ∣ b then 2 * (p.1.parts.count (b / (s / 2)) / s) else 0) +
        p.1.parts.count b % s :=
  count_sModularToPart hs hs4 p.1 b

/-- Table 3 verification (`paper.tex:655`): `sModularEquivSDuplicate` maps `(3^6)` to `(9^2)` at
`(s, n) = (6, 18)`. -/
theorem sModularEquivSDuplicate_table3_row :
    ∃ (p q : Nat.Partition 18) (hp : p ∈ sModularPartitions 6 18),
      p.parts = Multiset.replicate 6 3 ∧ q.parts = Multiset.replicate 2 9 ∧
      (sModularEquivSDuplicate (by decide) (by decide) 18 ⟨p, hp⟩).1 = q := by
  let p := repPart 6 3 (by decide) (by decide : 6 * 3 = 18)
  refine ⟨p, repPart 2 9 (by decide) (by decide),
    isSModular_ofParts_replicate rfl (by decide), rfl, rfl, Nat.Partition.ext ?_⟩
  change (∑ a ∈ p.parts.toFinset, sModularToCell 6 a (p.parts.count a)) = _
  rw [sum_partMap_replicate (p := p) rfl (by decide)]; decide

private def twoPowPart : ℕ → ℕ
  | 0 => 0 | n + 1 => if (n + 1) % 2 = 0 then twoPowPart ((n + 1) / 2) + 1 else 0
private def oddPartOf : ℕ → ℕ
  | 0 => 0 | n + 1 => if (n + 1) % 2 = 0 then oddPartOf ((n + 1) / 2) else n + 1
private theorem two_pow_succ_mul_even {j ℓ : ℕ} : Even (2 ^ (j + 1) * ℓ) :=
  even_iff_two_dvd.mpr ⟨2 ^ j * ℓ, by rw [pow_succ']; ring⟩
private theorem two_pow_mul_oddPartOf (b : ℕ) : 2 ^ twoPowPart b * oddPartOf b = b := by
  induction b using Nat.strongRecOn with | ind b ih =>
    rcases b with _ | m; · simp [twoPowPart, oddPartOf]
    by_cases he : (m + 1) % 2 = 0
    · rw [twoPowPart, oddPartOf, ite_eq_left he, ite_eq_left he, pow_succ', mul_assoc,
        ih _ (Nat.div_lt_self (by omega) (by decide)),
        Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero he)]
    · simp [twoPowPart, oddPartOf, he]
private theorem odd_oddPartOf {b : ℕ} (hb : 0 < b) : Odd (oddPartOf b) := by
  induction b using Nat.strongRecOn with | ind b ih =>
    rcases b with _ | m; · omega
    by_cases he : (m + 1) % 2 = 0
    · rw [oddPartOf, ite_eq_left he]
      exact ih _ (Nat.div_lt_self (by omega) (by decide)) (Nat.div_pos (by omega) (by decide))
    · rw [oddPartOf, ite_eq_right he]; exact Nat.odd_iff.mpr (by omega)
private theorem twoPowPart_pos_of_even {b : ℕ} (hb : 0 < b) (he : Even b) : 0 < twoPowPart b := by
  rcases b with _ | m; · omega
  simp [twoPowPart, Nat.even_iff.mp he]
private theorem eq_of_two_pow_mul_eq_odd {j₁ a₁ j₂ a₂ : ℕ} (h1 : Odd a₁) (h2 : Odd a₂)
    (h : 2 ^ j₁ * a₁ = 2 ^ j₂ * a₂) : j₁ = j₂ ∧ a₁ = a₂ := by
  wlog hij : j₁ ≤ j₂; · exact (this h2 h1 h.symm (le_of_not_ge hij)).imp Eq.symm Eq.symm
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij; rw [pow_add, mul_assoc] at h
  have ha := Nat.eq_of_mul_eq_mul_left (by positivity) h
  rcases d with _ | d; · simp_all
  · exact absurd (even_iff_two_dvd.mpr ⟨_, by rw [pow_succ', mul_assoc] at ha; exact ha⟩)
      (Nat.not_even_iff_odd.mpr h1)
private theorem twoPowPart_two_pow_mul {j a : ℕ} (ha : Odd a) : twoPowPart (2 ^ j * a) = j :=
  (eq_of_two_pow_mul_eq_odd (odd_oddPartOf (Nat.mul_pos (by positivity) ha.pos)) ha
    (two_pow_mul_oddPartOf _)).1
private theorem oddPartOf_two_pow_mul {j a : ℕ} (ha : Odd a) : oddPartOf (2 ^ j * a) = a :=
  (eq_of_two_pow_mul_eq_odd (odd_oddPartOf (Nat.mul_pos (by positivity) ha.pos)) ha
    (two_pow_mul_oddPartOf _)).2
private theorem eq_two_pow_succ_mul_iff {b ℓ j : ℕ} (hb : 0 < b) (hbe : Even b) (hℓ : Odd ℓ) :
    2 ^ (j + 1) * ℓ = b ↔ ℓ = oddPartOf b ∧ j = twoPowPart b - 1 := by
  refine ⟨fun heq ↦ ?_, fun ⟨hl, hj⟩ ↦ ?_⟩
  · have := eq_of_two_pow_mul_eq_odd hℓ (odd_oddPartOf hb)
      (heq.trans (two_pow_mul_oddPartOf b).symm); exact ⟨this.2, by omega⟩
  · rw [hl, hj, Nat.sub_add_cancel (twoPowPart_pos_of_even hb hbe), two_pow_mul_oddPartOf]
private theorem sum_range_bit_mul_two_pow {m N : ℕ} (hm : m < 2 ^ N) :
    ∑ j ∈ Finset.range N, ((m / 2 ^ j) % 2) * 2 ^ j = m := by
  induction N generalizing m with | zero => simp_all | succ N ih =>
    rw [Finset.sum_range_succ', Finset.sum_congr rfl (fun k _ ↦ by
      rw [pow_succ', ← Nat.div_div_eq_div_mul, mul_left_comm]), ← Finset.mul_sum,
      ih (by rw [pow_succ'] at hm; omega)]; simp; omega
private theorem div_two_pow_mod_two_sum_finset (S : Finset ℕ) (j₀ : ℕ) :
    ((∑ j ∈ S, 2 ^ j) / 2 ^ j₀) % 2 = if j₀ ∈ S then 1 else 0 := by
  rw [← Finset.sum_filter_add_sum_filter_not S (· < j₀)]; simp_rw [not_lt]
  have hlt : ∑ j ∈ S.filter (· < j₀), 2 ^ j < 2 ^ j₀ :=
    (Finset.sum_le_sum_of_subset fun _ hj ↦ Finset.mem_range.mpr
      (Finset.mem_filter.mp hj).2).trans_lt (by induction j₀ with
        | zero => simp | succ _ _ => rw [Finset.sum_range_succ, pow_succ']; omega)
  have hge : ∑ j ∈ S.filter (j₀ ≤ ·), 2 ^ j =
      2 ^ j₀ * ∑ j ∈ S.filter (j₀ ≤ ·), 2 ^ (j - j₀) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j hj ↦ by
      rw [← pow_add, Nat.add_sub_cancel' (Finset.mem_filter.mp hj).2]
  obtain ⟨k, hk⟩ : 2 ∣ ∑ j ∈ (S.filter (j₀ ≤ ·)).erase j₀, 2 ^ (j - j₀) :=
    Finset.dvd_sum fun j hj ↦ dvd_pow_self 2
      (by simp only [Finset.mem_erase, Finset.mem_filter] at hj; omega)
  rw [hge, add_comm, Nat.mul_add_div (by positivity), Nat.div_eq_of_lt hlt, add_zero]
  by_cases hj : j₀ ∈ S
  · rw [← Finset.add_sum_erase _ _ (Finset.mem_filter.mpr ⟨hj, le_rfl⟩), Nat.sub_self,
      pow_zero, ite_eq_left hj, hk]; omega
  · rw [← Finset.erase_eq_of_notMem (by simp [hj] : j₀ ∉ S.filter (j₀ ≤ ·)),
      ite_eq_right hj, hk]; omega
private theorem ite_mod_two_eq_mul (k c : ℕ) : (if k % 2 = 1 then c else 0) = (k % 2) * c := by
  rcases Nat.mod_two_eq_zero_or_one k with h | h <;> simp [h]
private theorem bit_eq_zero_of_le {m j : ℕ} (hm : m ≤ j) : (m / 4 / 2 ^ j) % 2 = 0 := by
  rw [Nat.div_eq_of_lt ((Nat.div_le_self _ _).trans_lt (lt_of_le_of_lt hm Nat.lt_two_pow_self)),
    Nat.zero_mod]
private theorem half_four_dvd_iff {a : ℕ} : 4 / 2 ∣ a ↔ Even a := even_iff_two_dvd.symm

private def sModular4ToMultiset {n : ℕ} (p : Nat.Partition n) : Multiset ℕ :=
  (∑ a ∈ p.parts.toFinset,
      Multiset.replicate (if Even a then p.parts.count a else p.parts.count a % 4) a) +
    ∑ ℓ ∈ p.parts.toFinset.filter Odd, ∑ j ∈ Finset.range (p.parts.count ℓ),
      if (p.parts.count ℓ / 4 / 2 ^ j) % 2 = 1 then Multiset.replicate 2 (2 ^ (j + 1) * ℓ)
      else 0
private theorem count_sModular4ToMultiset {n : ℕ} (p : Nat.Partition n) {b : ℕ} (hb : 0 < b) :
    (sModular4ToMultiset p).count b = if Even b then p.parts.count b +
        2 * ((p.parts.count (oddPartOf b) / 4 / 2 ^ (twoPowPart b - 1)) % 2)
      else p.parts.count b % 4 := by
  simp only [sModular4ToMultiset, Multiset.count_add, Multiset.count_sum',
    Multiset.count_replicate]
  rw [sum_toFinset_count_eq p (fun a c ↦ if Even a then c else c % 4)
    (fun _ ↦ by split_ifs <;> simp)]
  by_cases he : Even b
  · rw [ite_eq_left he, ite_eq_left he]; congr 1
    rw [Finset.sum_eq_single (oddPartOf b), Finset.sum_eq_single (twoPowPart b - 1)]
    · simp only [count_ite_replicate, eq_two_pow_succ_mul_iff hb he (odd_oddPartOf hb),
        and_self, and_true]; exact (ite_mod_two_eq_mul _ 2).trans (mul_comm _ 2)
    · intro j _ hj; rw [count_ite_replicate, ite_eq_right]
      exact fun h ↦ hj ((eq_two_pow_succ_mul_iff hb he (odd_oddPartOf hb)).mp h.2).2
    · intro hj; simp only [Finset.mem_range, not_lt] at hj; simp [bit_eq_zero_of_le hj]
    · intro ℓ hℓ hne; exact Finset.sum_eq_zero fun j _ ↦ by
        rw [count_ite_replicate, ite_eq_right]; exact fun h ↦ hne
          ((eq_two_pow_succ_mul_iff hb he (Finset.mem_filter.mp hℓ).2).mp h.2).1
    · intro hnot; simp [Multiset.count_eq_zero.mpr fun hm ↦
        hnot (Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr hm, odd_oddPartOf hb⟩)]
  · rw [ite_eq_right he, ite_eq_right he, add_eq_left]
    exact Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ by
      rw [count_ite_replicate, ite_eq_right]; exact fun h ↦ he (h.2 ▸ two_pow_succ_mul_even)
private def oddDupEvenSupport {n : ℕ} (q : Nat.Partition n) (a : ℕ) : Finset ℕ :=
  (q.parts.toFinset.filter Even).filter fun b ↦ 2 ≤ q.parts.count b % 4 ∧ oddPartOf b = a
private def sModular4FromMultiset {n : ℕ} (q : Nat.Partition n) : Multiset ℕ :=
  (∑ a ∈ q.parts.toFinset, Multiset.replicate (if Even a then
      4 * (q.parts.count a / 4) + q.parts.count a % 2 else q.parts.count a % 2) a) +
    ∑ b ∈ q.parts.toFinset.filter Even, if 2 ≤ q.parts.count b % 4 then
      Multiset.replicate (4 * 2 ^ (twoPowPart b - 1)) (oddPartOf b) else 0
private theorem count_sModular4FromMultiset {n : ℕ} (q : Nat.Partition n) (a : ℕ) :
    (sModular4FromMultiset q).count a =
      if Even a then 4 * (q.parts.count a / 4) + q.parts.count a % 2
      else q.parts.count a % 2 +
        4 * ∑ j ∈ (oddDupEvenSupport q a).image (fun b ↦ twoPowPart b - 1), 2 ^ j := by
  simp only [sModular4FromMultiset, Multiset.count_add, Multiset.count_sum',
    Multiset.count_replicate]
  rw [sum_toFinset_count_eq q (fun x c ↦ if Even x then 4 * (c / 4) + c % 2 else c % 2)
    (fun x ↦ by split_ifs <;> simp)]
  by_cases he : Even a
  · rw [ite_eq_left he, ite_eq_left he, add_eq_left]
    exact Finset.sum_eq_zero fun b hb ↦ by
      rw [count_ite_replicate, ite_eq_right]
      exact fun h ↦ Nat.not_even_iff_odd.mpr (odd_oddPartOf
        (q.parts_pos (Multiset.mem_toFinset.mp (Finset.mem_filter.mp hb).1))) (h.2 ▸ he)
  · rw [ite_eq_right he, ite_eq_right he]; congr 1
    rw [show ∑ b ∈ q.parts.toFinset.filter Even, (if 2 ≤ q.parts.count b % 4 then
          Multiset.replicate (4 * 2 ^ (twoPowPart b - 1)) (oddPartOf b) else 0).count a =
        ∑ b ∈ oddDupEvenSupport q a, 4 * 2 ^ (twoPowPart b - 1) by
      symm; rw [oddDupEvenSupport, Finset.sum_filter]
      exact Finset.sum_congr rfl fun b _ ↦ (count_ite_replicate _ _ _).symm, ← Finset.mul_sum]
    refine congrArg _ (Finset.sum_image fun b₁ hb₁ b₂ hb₂ _ ↦ ?_).symm
    simp only [Finset.mem_coe, oddDupEvenSupport, Finset.mem_filter,
      Multiset.mem_toFinset] at hb₁ hb₂
    rw [← two_pow_mul_oddPartOf b₁, ← two_pow_mul_oddPartOf b₂, hb₁.2.2, hb₂.2.2]
    congr 2; have := twoPowPart_pos_of_even (q.parts_pos hb₁.1.1) hb₁.1.2
    have := twoPowPart_pos_of_even (q.parts_pos hb₂.1.1) hb₂.1.2; omega
private theorem sModular4ToMultiset_pos {n : ℕ} (p : Nat.Partition n) :
    ∀ b ∈ sModular4ToMultiset p, 0 < b := fun b hb ↦ by
  simp only [sModular4ToMultiset, Multiset.mem_add, Multiset.mem_sum, Multiset.mem_toFinset,
    Multiset.mem_replicate, Finset.mem_filter, Finset.mem_range] at hb
  rcases hb with ⟨a, ha, _, rfl⟩ | ⟨ℓ, hℓ, j, _, hj⟩; · exact p.parts_pos ha
  · split_ifs at hj <;> [exact (Multiset.mem_replicate.mp hj).2 ▸
      Nat.mul_pos (by positivity) hℓ.2.pos; simp at hj]
private theorem sModular4ToMultiset_sum {n : ℕ} (p : Nat.Partition n) :
    (sModular4ToMultiset p).sum = n := by
  simp only [sModular4ToMultiset, Multiset.sum_add, Multiset.sum_sum, apply_ite Multiset.sum,
    Multiset.sum_zero, Multiset.sum_replicate, smul_eq_mul, Finset.sum_filter,
    ← Finset.sum_add_distrib]
  refine (Finset.sum_congr rfl fun a _ ↦ ?_).trans (sum_count_mul_parts p)
  by_cases ha : Even a; · simp [ha, Nat.not_odd_iff_even.mpr ha]
  · rw [ite_eq_right ha, ite_eq_left (Nat.not_even_iff_odd.mp ha),
      Finset.sum_congr rfl (fun j _ ↦ by
        rw [ite_mod_two_eq_mul, pow_succ', show p.parts.count a / 4 / 2 ^ j % 2 *
          (2 * (2 * 2 ^ j * a)) = 4 * a * (p.parts.count a / 4 / 2 ^ j % 2 * 2 ^ j) by ring]),
      ← Finset.mul_sum,
      sum_range_bit_mul_two_pow ((Nat.div_le_self _ 4).trans_lt Nat.lt_two_pow_self)]
    nlinarith [Nat.div_add_mod (p.parts.count a) 4]
private theorem sModular4FromMultiset_pos {n : ℕ} (q : Nat.Partition n) :
    ∀ a ∈ sModular4FromMultiset q, 0 < a := fun a ha ↦ by
  simp only [sModular4FromMultiset, Multiset.mem_add, Multiset.mem_sum, Finset.mem_filter,
    Multiset.mem_toFinset, Multiset.mem_replicate] at ha
  rcases ha with ⟨x, hx, _, rfl⟩ | ⟨b, hb, h2⟩; · exact q.parts_pos hx
  · split_ifs at h2 <;> [exact (Multiset.mem_replicate.mp h2).2 ▸
      (odd_oddPartOf (q.parts_pos hb.1)).pos; simp at h2]
private theorem sModular4FromMultiset_sum {n : ℕ} {q : Nat.Partition n}
    (hq : q ∈ sDuplicatePartitions 4 n) : (sModular4FromMultiset q).sum = n := by
  have hdup := (isSDuplicate_iff_count_le_one 4).mp (mem_sDuplicatePartitions.mp hq)
  simp only [sModular4FromMultiset, Multiset.sum_add, Multiset.sum_sum, Multiset.sum_replicate,
    smul_eq_mul, Finset.sum_filter, ← Finset.sum_add_distrib]
  simp_rw [apply_ite Multiset.sum, Multiset.sum_zero]
  refine (Finset.sum_congr rfl fun a ha ↦ ?_).trans (sum_count_mul_parts q)
  by_cases he : Even a
  · have hpow : 4 * 2 ^ (twoPowPart a - 1) * oddPartOf a = 2 * a := by
      have hp := twoPowPart_pos_of_even (q.parts_pos (Multiset.mem_toFinset.mp ha)) he
      rw [show 4 * 2 ^ (twoPowPart a - 1) = 2 * 2 ^ (twoPowPart a - 1 + 1) by ring, mul_assoc,
        Nat.sub_add_cancel hp, two_pow_mul_oddPartOf]
    simp only [ite_eq_left he]
    split_ifs <;> simp only [Multiset.sum_replicate, smul_eq_mul, hpow, add_zero, ← add_mul] <;>
      exact congrArg (· * a) (by omega)
  · have hlt := hdup a (Multiset.mem_toFinset.mp ha) (mt half_four_dvd_iff.mp he)
    simp only [ite_eq_right he, add_zero]; rw [Nat.mod_eq_of_lt (by omega)]

/-- Glaisher-style constructive bijection `M_4(n) ≃ D_4(n)` matching the paper's `g / g⁻¹`
(`paper.tex:430-485`) at `s = 4` (with `n = 2` for `u_i ≡ 2, 3 mod 4`) and Table 1. -/
def sModularEquivSDuplicateFour (n : ℕ) :
    {p // p ∈ sModularPartitions 4 n} ≃ {q // q ∈ sDuplicatePartitions 4 n} where
  toFun p := ⟨ofParts (sModular4ToMultiset p.1) (sModular4ToMultiset_pos p.1)
    (sModular4ToMultiset_sum p.1), by
      rw [mem_sDuplicatePartitions, isSDuplicate_iff_count_le_one]; intro b hb hnd
      rw [ofParts_parts, count_sModular4ToMultiset _ (sModular4ToMultiset_pos p.1 b hb),
        ite_eq_right (mt half_four_dvd_iff.mpr hnd)]
      have := isSModular_iff_forall.mp (mem_sModularPartitions.mp p.2) b; omega⟩
  invFun q := ⟨ofParts (sModular4FromMultiset q.1) (sModular4FromMultiset_pos q.1)
    (sModular4FromMultiset_sum q.2), by
      rw [mem_sModularPartitions, isSModular_iff_forall]; intro a
      rw [ofParts_parts, count_sModular4FromMultiset q.1]
      have hlt2 := Nat.mod_lt (q.1.parts.count a) Nat.zero_lt_two
      split_ifs <;> [rw [Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt (by omega)];
        rw [add_comm, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt (by omega)]] <;> omega⟩
  left_inv p := Subtype.ext (Nat.Partition.ext (Nat.Partition.parts_eq_of_count_succ fun k ↦ by
    rw [ofParts_parts, count_sModular4FromMultiset]
    have hm := isSModular_iff_forall.mp (mem_sModularPartitions.mp p.2) (k + 1)
    by_cases he : Even (k + 1)
    · rw [ite_eq_left he, ofParts_parts, count_sModular4ToMultiset _ (by omega), ite_eq_left he]
      have := Nat.mod_lt (p.1.parts.count (oddPartOf (k + 1)) / 4 /
        2 ^ (twoPowPart (k + 1) - 1)) Nat.zero_lt_two; omega
    · rw [ite_eq_right he, ofParts_parts, count_sModular4ToMultiset _ (by omega), ite_eq_right he]
      have ho := Nat.not_even_iff_odd.mp he
      have himg : (oddDupEvenSupport (ofParts (sModular4ToMultiset p.1)
              (sModular4ToMultiset_pos p.1) (sModular4ToMultiset_sum p.1)) (k + 1)).image
            (fun b ↦ twoPowPart b - 1) = (Finset.range (p.1.parts.count (k + 1))).filter
            (fun j ↦ (p.1.parts.count (k + 1) / 4 / 2 ^ j) % 2 = 1) := by
        ext j; simp only [Finset.mem_image, oddDupEvenSupport, Finset.mem_filter,
          Multiset.mem_toFinset, Finset.mem_range]; simp only [ofParts_parts]
        refine ⟨?_, fun ⟨_, hbit⟩ ↦ ?_⟩
        · rintro ⟨b, ⟨⟨hbm, hbe⟩, h2, hodd⟩, rfl⟩
          rw [count_sModular4ToMultiset _ (sModular4ToMultiset_pos p.1 b hbm),
            ite_eq_left hbe, hodd] at h2
          have := isSModular_iff_forall.mp (mem_sModularPartitions.mp p.2) b
          have hbit : (p.1.parts.count (k + 1) / 4 / 2 ^ (twoPowPart b - 1)) % 2 = 1 := by omega
          exact ⟨by by_contra! hge; rw [bit_eq_zero_of_le hge] at hbit; omega, hbit⟩
        · have := isSModular_iff_forall.mp (mem_sModularPartitions.mp p.2) (2 ^ (j + 1) * (k + 1))
          have hcnt : (sModular4ToMultiset p.1).count (2 ^ (j + 1) * (k + 1)) =
              p.1.parts.count (2 ^ (j + 1) * (k + 1)) + 2 := by
            rw [count_sModular4ToMultiset _ (Nat.mul_pos (by positivity) (by omega)),
              ite_eq_left two_pow_succ_mul_even, oddPartOf_two_pow_mul ho,
              twoPowPart_two_pow_mul ho, Nat.add_sub_cancel, hbit]
          refine ⟨2 ^ (j + 1) * (k + 1), ⟨⟨Multiset.count_pos.mp (by omega),
            two_pow_succ_mul_even⟩, by omega, oddPartOf_two_pow_mul ho⟩, ?_⟩
          rw [twoPowPart_two_pow_mul ho]; omega
      rw [himg, Finset.sum_filter, Finset.sum_congr rfl (fun j _ ↦ ite_mod_two_eq_mul _ (2 ^ j)),
        sum_range_bit_mul_two_pow ((Nat.div_le_self _ _).trans_lt Nat.lt_two_pow_self)]; omega))
  right_inv q := Subtype.ext (Nat.Partition.ext (Nat.Partition.parts_eq_of_count_succ fun k ↦ by
    rw [ofParts_parts, count_sModular4ToMultiset _ (by omega), ofParts_parts]
    by_cases he : Even (k + 1)
    · rw [ite_eq_left he, count_sModular4FromMultiset, ite_eq_left he]
      rw [count_sModular4FromMultiset,
        ite_eq_right (Nat.not_even_iff_odd.mpr (odd_oddPartOf (by omega : 0 < k + 1))),
        add_comm (q.1.parts.count (oddPartOf (k + 1)) % 2), Nat.mul_add_div (by decide : 0 < 4),
        Nat.div_eq_of_lt ((Nat.mod_lt _ Nat.zero_lt_two).trans (by decide)), add_zero,
        div_two_pow_mod_two_sum_finset]
      have hmem : twoPowPart (k + 1) - 1 ∈ (oddDupEvenSupport q.1 (oddPartOf (k + 1))).image
            (fun b ↦ twoPowPart b - 1) ↔ 2 ≤ q.1.parts.count (k + 1) % 4 := by
        simp only [Finset.mem_image, oddDupEvenSupport, Finset.mem_filter, Multiset.mem_toFinset]
        refine ⟨?_, fun h2 ↦ ⟨k + 1, ⟨⟨Multiset.count_pos.mp (by omega), he⟩, h2, rfl⟩, rfl⟩⟩
        rintro ⟨b, ⟨⟨hmem, hbe⟩, h2, hodd_eq⟩, _⟩
        have := twoPowPart_pos_of_even (q.1.parts_pos hmem) hbe
        have := twoPowPart_pos_of_even (by omega : 0 < k + 1) he
        rwa [show b = k + 1 from by rw [← two_pow_mul_oddPartOf b, hodd_eq,
          show twoPowPart b = twoPowPart (k + 1) by omega, two_pow_mul_oddPartOf]] at h2
      split_ifs with h1 <;> [have := hmem.mp h1; have := mt hmem.mpr h1] <;> omega
    · rw [ite_eq_right he, count_sModular4FromMultiset, ite_eq_right he, add_comm,
        Nat.mul_add_mod_self_left,
        Nat.mod_eq_of_lt ((Nat.mod_lt _ Nat.zero_lt_two).trans (by decide))]
      have hdup := (isSDuplicate_iff_count_le_one 4).mp (mem_sDuplicatePartitions.mp q.2)
      exact Nat.mod_eq_of_lt (if hm : k + 1 ∈ q.1.parts then by
        have := hdup _ hm (mt half_four_dvd_iff.mp he); omega
        else by simp [Multiset.count_eq_zero.mpr hm])))

@[simp] theorem sModularEquivSDuplicateFour_apply_count_odd {n b : ℕ} (hb : Odd b)
    (p : {p // p ∈ sModularPartitions 4 n}) :
    (sModularEquivSDuplicateFour n p).1.parts.count b = p.1.parts.count b % 4 := by
  change (sModular4ToMultiset p.1).count b = _
  rw [count_sModular4ToMultiset _ hb.pos, ite_eq_right (Nat.not_even_iff_odd.mpr hb)]

@[simp] theorem sModularEquivSDuplicateFour_apply_count_two_pow_mul {n j ℓ : ℕ} (hℓ : Odd ℓ)
    (p : {p // p ∈ sModularPartitions 4 n}) :
    (sModularEquivSDuplicateFour n p).1.parts.count (2 ^ (j + 1) * ℓ) =
      p.1.parts.count (2 ^ (j + 1) * ℓ) + 2 * ((p.1.parts.count ℓ / 4 / 2 ^ j) % 2) := by
  change (sModular4ToMultiset p.1).count (2 ^ (j + 1) * ℓ) = _
  rw [count_sModular4ToMultiset _ (Nat.mul_pos (by positivity) hℓ.pos),
    ite_eq_left two_pow_succ_mul_even, oddPartOf_two_pow_mul hℓ,
    twoPowPart_two_pow_mul hℓ, Nat.add_sub_cancel]

/-- Table 1 verification (`paper.tex:598`): `sModularEquivSDuplicateFour` maps `(2, 1^8)` to
`(4^2, 2)` at `(s, n) = (4, 10)`. -/
theorem sModularEquivSDuplicateFour_table1_row :
    ∃ (p q : Nat.Partition 10) (hp : p ∈ sModularPartitions 4 10),
      p.parts = 2 ::ₘ Multiset.replicate 8 1 ∧ q.parts = 2 ::ₘ Multiset.replicate 2 4 ∧
      (sModularEquivSDuplicateFour 10 ⟨p, hp⟩).1 = q := by
  let p : Nat.Partition 10 := ofParts (2 ::ₘ Multiset.replicate 8 1) (by decide) (by decide)
  refine ⟨p, ofParts (2 ::ₘ Multiset.replicate 2 4) (by decide) (by decide),
    mem_sModularPartitions.mpr (isSModular_iff_forall.mpr fun a ↦ by
      simp only [p, ofParts_parts, Multiset.count_cons, Multiset.count_replicate]
      split_ifs <;> decide), rfl, rfl, Nat.Partition.ext ?_⟩
  change sModular4ToMultiset p = _
  rw [sModular4ToMultiset, show p.parts.toFinset = {1, 2} by decide,
    show Finset.filter Odd ({1, 2} : Finset ℕ) = {1} by decide]; decide

end ConstructiveBijections

/-! ### Literal-Map Counterexamples (`paper.tex:358-578`) -/

section LiteralCounterexamples

private abbrev isEvenResMod (s a : ℕ) : Prop := 0 < a % s ∧ a % s < s ∧ (a % s) % 2 = 0
private def evenResCell (s a u : ℕ) : Multiset ℕ :=
  if u % s = 0 then Multiset.replicate a u
  else (if u ≤ 1 then 0 else Multiset.replicate a (u - 1)) +
    Multiset.replicate (2 ^ twoPowPart a) (oddPartOf a)
private theorem evenResCell_pos {s a u : ℕ} (ha : 0 < a) (hu : 1 ≤ u) :
    ∀ b ∈ evenResCell s a u, 0 < b := fun b hb ↦ by
  dsimp [evenResCell] at hb; split_ifs at hb <;>
    simp only [Multiset.mem_add, Multiset.mem_replicate, Multiset.notMem_zero, false_or] at hb
  exacts [hb.2 ▸ hu, hb.2 ▸ (odd_oddPartOf ha).pos,
    hb.elim (fun h ↦ by omega) (fun h ↦ h.2 ▸ (odd_oddPartOf ha).pos)]
private theorem evenResCell_sum {s a u : ℕ} (hu : 1 ≤ u) : (evenResCell s a u).sum = u * a := by
  dsimp [evenResCell]; split_ifs with _ h1
  exacts [by simp [mul_comm], by simp [show u = 1 by omega, two_pow_mul_oddPartOf], by
    simp only [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, two_pow_mul_oddPartOf]
    rw [← mul_add_one, Nat.sub_add_cancel hu, mul_comm]]
private def splitToHalfMulCell (s a u : ℕ) : Multiset ℕ :=
  if u % s = 0 then Multiset.replicate (2 * u / s) (s * a / 2)
  else Multiset.replicate (2 * (u - 1) / s) (s * a / 2) + {a}
private theorem splitToHalfMulCell_pos {s a u : ℕ} (_hs : Even s) (hs4 : 4 ≤ s) (ha : 0 < a) :
    ∀ b ∈ splitToHalfMulCell s a u, 0 < b := fun b hb ↦ by
  have hdiv : 0 < s * a / 2 := Nat.div_pos (by nlinarith) (by decide)
  dsimp [splitToHalfMulCell] at hb; split_ifs at hb
  · exact (Multiset.mem_replicate.mp hb).2 ▸ hdiv
  · rcases Multiset.mem_add.mp hb with h | h <;>
      [exact (Multiset.mem_replicate.mp h).2 ▸ hdiv; exact (Multiset.mem_singleton.mp h) ▸ ha]
private theorem splitToHalfMulCell_sum {s a u : ℕ} (hs : Even s) (hs4 : 4 ≤ s) (hu : 1 ≤ u)
    (hmod : u % s = 0 ∨ u % s = 1) : (splitToHalfMulCell s a u).sum = u * a := by
  obtain ⟨m, rfl⟩ := hs
  have hdiv : (m + m) * a / 2 = m * a := by rw [← two_mul, mul_assoc]; simp
  have hq2 (q) : 2 * ((m + m) * q) / (m + m) = 2 * q := by
    rw [mul_left_comm, Nat.mul_div_cancel_left _ (by omega)]
  dsimp [splitToHalfMulCell]; split_ifs with h0
  · obtain ⟨q, hq⟩ := Nat.dvd_of_mod_eq_zero h0
    simp only [Multiset.sum_replicate, smul_eq_mul, hq, hq2, hdiv]; ring
  · have hq : u - 1 = (m + m) * (u / (m + m)) := by
      have := hmod.resolve_left h0; have := Nat.div_add_mod u (m + m); omega
    simp only [Multiset.sum_add, Multiset.sum_replicate, Multiset.sum_singleton, smul_eq_mul,
      hq, hq2, hdiv]
    rw [show 2 * (u / (m + m)) * (m * a) + a = ((m + m) * (u / (m + m)) + 1) * a by ring,
      ← hq, Nat.sub_add_cancel hu]
private theorem replicate_not_inj_of_cell_eq {s n : ℕ} (u₁ a₁ u₂ a₂ : ℕ)
    (F : {p // p ∈ sModularPartitions s n} → Nat.Partition n) (cell : ℕ → ℕ → Multiset ℕ)
    (hF : ∀ p, (F p).parts = ∑ a ∈ p.1.parts.toFinset, cell a (p.1.parts.count a))
    (ha1 : 0 < a₁) (ha2 : 0 < a₂) (hs1 : u₁ * a₁ = n) (hs2 : u₂ * a₂ = n)
    (hm1 : u₁ % s = 0 ∨ u₁ % s = 1) (hu1 : u₁ ≠ 0) (hm2 : u₂ % s = 0 ∨ u₂ % s = 1)
    (hu2 : u₂ ≠ 0) (hne : a₁ ≠ a₂) (hcell : cell a₁ u₁ = cell a₂ u₂) :
    ¬ Function.Injective F := fun hinj ↦ by
  let p₁ := repPart u₁ a₁ ha1 hs1; let p₂ := repPart u₂ a₂ ha2 hs2
  have hc := congrArg (fun x : {p // p ∈ sModularPartitions s n} ↦ x.1.parts.count a₁)
    (@hinj ⟨p₁, isSModular_ofParts_replicate rfl (.inr hm1)⟩
      ⟨p₂, isSModular_ofParts_replicate rfl (.inr hm2)⟩ (Nat.Partition.ext (by
        rw [hF _, hF _, sum_partMap_replicate (p := p₁) rfl hu1,
          sum_partMap_replicate (p := p₂) rfl hu2, hcell])))
  simp only [p₁, p₂, repPart_parts, Multiset.count_replicate, hne.symm, ↓reduceIte] at hc
  exact hu1 hc
private def literalFCell (s a u : ℕ) : Multiset ℕ :=
  if isEvenResMod s a then evenResCell s a u else Multiset.replicate u a

/-- Literal map `f` from `paper.tex:360-370` as a map `M_s(n) → Nat.Partition n`. -/
def literalF (s n : ℕ) (_hs : Even s) (_hs4 : 4 ≤ s)
    (p : {p // p ∈ sModularPartitions s n}) : Nat.Partition n :=
  partitionOfPartMap p.1 (literalFCell s)
    (fun a ha b hb ↦ by dsimp [literalFCell] at hb; split_ifs at hb <;>
      [exact evenResCell_pos (p.1.parts_pos ha) (Multiset.one_le_count_iff_mem.mpr ha) b hb;
       exact (Multiset.mem_replicate.mp hb).2 ▸ p.1.parts_pos ha])
    (fun a ha ↦ by dsimp [literalFCell]; split_ifs <;>
      [exact evenResCell_sum (Multiset.one_le_count_iff_mem.mpr ha);
       simp [Multiset.sum_replicate, smul_eq_mul]])
private theorem literalF_parts {s n : ℕ} {hs : Even s} {hs4 : 4 ≤ s}
    (p : {p // p ∈ sModularPartitions s n}) : (literalF s n hs hs4 p).parts =
      ∑ a ∈ p.1.parts.toFinset, literalFCell s a (p.1.parts.count a) := rfl

/-- Counterexample (`paper.tex:360`): for every even `s ≥ 4`, literal `f` is NOT injective on
`M_s(s^2 + 2s)` — the distinct partitions `(s^s, 2^s)` and `((s+2)^s)` collide at `(s^{s+2})`. -/
theorem literalF_not_injective {s : ℕ} (hs : Even s) (hs4 : 4 ≤ s) :
    ¬ Function.Injective (literalF s (s ^ 2 + 2 * s) hs hs4) := fun hinj ↦ by
  let p₁ : Nat.Partition (s ^ 2 + 2 * s) :=
    ofParts (Multiset.replicate s s + Multiset.replicate s 2) (fun _ h ↦ by
      rcases Multiset.mem_add.mp h with h | h <;> rw [(Multiset.mem_replicate.mp h).2] <;> omega)
      (by simp; ring)
  let p₂ := repPart s (s + 2) (by omega) (by ring : s * (s + 2) = s ^ 2 + 2 * s)
  have hp1 : p₁ ∈ sModularPartitions s (s ^ 2 + 2 * s) := mem_sModularPartitions.mpr
    (isSModular_iff_forall.mpr fun a ↦ by
      simp only [p₁, ofParts_parts, Multiset.count_add, Multiset.count_replicate]
      split_ifs <;> simp)
  have hp2 := isSModular_ofParts_replicate (s := s) (p := p₂) rfl (.inr (.inl (Nat.mod_self s)))
  have hs2 : s ≠ 2 := by omega
  have hev2 : isEvenResMod s 2 := by
    rw [isEvenResMod, Nat.mod_eq_of_lt (by omega)]; exact ⟨by decide, by omega, by decide⟩
  have hevs2 : isEvenResMod s (s + 2) := by simpa [isEvenResMod, Nat.add_mod_left] using hev2
  have hc := congrArg (fun x : {p // p ∈ sModularPartitions s _} ↦ x.1.parts.count 2)
    (@hinj ⟨p₁, hp1⟩ ⟨p₂, hp2⟩ (Nat.Partition.ext (by
      have ⟨hc2, hcs, hns⟩ : p₁.parts.count 2 = s ∧ p₁.parts.count s = s ∧ ¬ isEvenResMod s s :=
        ⟨by simp [p₁, Multiset.count_replicate, hs2],
         by simp [p₁, Multiset.count_replicate, hs2.symm], by simp [isEvenResMod]⟩
      rw [literalF_parts, literalF_parts, sum_partMap_replicate (p := p₂) rfl (by omega),
        show p₁.parts.toFinset = {2, s} by simp [p₁, show s ≠ 0 by omega, Finset.pair_comm],
        Finset.sum_pair hs2.symm, hc2, hcs, literalFCell, ite_eq_left hev2, literalFCell,
        ite_eq_right hns, literalFCell, ite_eq_left hevs2, evenResCell,
        ite_eq_left (Nat.mod_self s), evenResCell, ite_eq_left (Nat.mod_self s),
        ← Multiset.replicate_add, add_comm 2 s])))
  simp [p₁, p₂, Multiset.count_replicate, hs2] at hc; omega

/-- Power-of-two specialization (`s = 2^p ≥ 4`): literal `f` is not injective on
`M_{2^p}(2^{2p} + 2^{p+1})`. -/
theorem literalF_not_injective_pow_two {p : ℕ} (hp : 2 ≤ p) :
    ¬ Function.Injective (literalF (2 ^ p) ((2 ^ p) ^ 2 + 2 * 2 ^ p)
      (even_iff_two_dvd.mpr (dvd_pow_self 2 (by omega)))
      ((by decide : 4 ≤ 2 ^ 2).trans (Nat.pow_le_pow_right (by decide) hp))) :=
  literalF_not_injective _ _

/-- Concrete specialization at `s = 4, n = 24`: `(4^4, 2^4)` and `(6^4)` collide under
`literalF`. -/
theorem literalF_not_injective_four_twentyfour :
    ¬ Function.Injective (literalF 4 24 (by decide) (by decide)) :=
  literalF_not_injective (by decide : Even 4) (by decide : 4 ≤ 4)

/-- Counterexample (`paper.tex:468`): for every `s = 2^p ≥ 8`, `q = ((s/2)^6) ∈ D_s(3s)` has
a multiple of `s/2` with multiplicity `u = 6 ≢ 0, 1 (mod s)` admitting NO `n ∈ {2, 4}` with
`u - n ≡ 0, 1 (mod s)` as required by literal `g⁻¹`. -/
theorem literalGInv_fails_six_on_half {p : ℕ} (hp : 3 ≤ p) :
    let s := 2 ^ p
    ∃ q ∈ sDuplicatePartitions s (3 * s), ∃ a ∈ q.parts, (s / 2) ∣ a ∧
      ¬ (q.parts.count a % s = 0 ∨ q.parts.count a % s = 1) ∧
      ¬ ∃ m ∈ ({2, 4} : Finset ℕ),
          (q.parts.count a - m) % s = 0 ∨ (q.parts.count a - m) % s = 1 := by
  intro s
  have hs8 : 8 ≤ s := (by decide : 8 ≤ 2 ^ 3).trans (Nat.pow_le_pow_right (by decide) hp)
  have h2m : 2 * (s / 2) = s := Nat.mul_div_cancel' (dvd_pow_self 2 (by omega))
  let q := repPart 6 (s / 2) (by omega) (by linarith : 6 * (s / 2) = 3 * s)
  refine ⟨q, mem_sDuplicatePartitions.mpr (fun _ ha _ ↦ by rw [(Multiset.mem_replicate.mp ha).2]),
    s / 2, by simp [q], dvd_refl _, by simp [q, Nat.mod_eq_of_lt (by omega : 6 < s)], ?_⟩
  rintro ⟨m, hm, hmod⟩; simp only [q, repPart_parts, Multiset.count_replicate, ↓reduceIte,
    Finset.mem_insert, Finset.mem_singleton] at hm hmod
  rcases hm with rfl | rfl <;> rw [Nat.mod_eq_of_lt (by omega)] at hmod <;> omega

private def literalHCell (s a u : ℕ) : Multiset ℕ :=
  if isEvenResMod s a then evenResCell s a u else splitToHalfMulCell s a u

/-- Literal map `h` from `paper.tex:489-502` on `M_s(n)`. -/
def literalH (s n : ℕ) (hs : Even s) (hs4 : 4 ≤ s)
    (p : {p // p ∈ sModularPartitions s n}) : Nat.Partition n :=
  partitionOfPartMap p.1 (literalHCell s)
    (fun a ha b hb ↦ by dsimp [literalHCell] at hb; split_ifs at hb <;>
      [exact evenResCell_pos (p.1.parts_pos ha) (Multiset.one_le_count_iff_mem.mpr ha) b hb;
       exact splitToHalfMulCell_pos hs hs4 (p.1.parts_pos ha) b hb])
    (fun a ha ↦ by dsimp [literalHCell]; split_ifs <;> solve
      | exact evenResCell_sum (Multiset.one_le_count_iff_mem.mpr ha)
      | exact splitToHalfMulCell_sum hs hs4 (Multiset.one_le_count_iff_mem.mpr ha)
          ((isSModular_iff s).mp (mem_sModularPartitions.mp p.2) a ha))
private theorem literalH_parts {s n : ℕ} {hs : Even s} {hs4 : 4 ≤ s}
    (p : {p // p ∈ sModularPartitions s n}) : (literalH s n hs hs4 p).parts =
      ∑ a ∈ p.1.parts.toFinset, literalHCell s a (p.1.parts.count a) := rfl

/-- Counterexample (`paper.tex:489`): literal `h` collides at `s = 6, n = 36` on `(6^6)` vs
`(2^{18})`, mapping both to `(18^2)`. -/
theorem literalH_not_injective_six_thirtysix :
    ¬ Function.Injective (literalH 6 36 (by decide) (by decide)) :=
  replicate_not_inj_of_cell_eq 6 6 18 2 _ (literalHCell 6) literalH_parts (by decide) (by decide)
    rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

private def oddTail (M : Multiset ℕ) (a u : ℕ) : Multiset ℕ := (if u ≤ 1 then 0 else M) + {a}
private theorem oddTail_pos {M : Multiset ℕ} {a u : ℕ} (ha : 0 < a)
    (hM : 1 < u → ∀ b ∈ M, 0 < b) : ∀ b ∈ oddTail M a u, 0 < b := fun b hb ↦ by
  dsimp [oddTail] at hb; split_ifs at hb <;> rcases Multiset.mem_add.mp hb with h | h <;> solve
    | simp at h | exact (Multiset.mem_singleton.mp h) ▸ ha | exact hM (by omega) b h
private theorem oddTail_sum {M : Multiset ℕ} {a u : ℕ} (hu : 1 ≤ u)
    (hM : 1 < u → M.sum = (u - 1) * a) : (oddTail M a u).sum = u * a := by
  dsimp [oddTail]; split_ifs with h
  exacts [by simp [show u = 1 by omega], by
    rw [Multiset.sum_add, hM (by omega), Multiset.sum_singleton, ← add_one_mul,
      Nat.sub_add_cancel hu]]
private def literalHInvCell (s a u : ℕ) : Multiset ℕ :=
  if a % s = 0 then
    if Even u then Multiset.replicate a u else oddTail (Multiset.replicate a (u - 1)) a u
  else if a = 1 then ∑ j ∈ Finset.range (u + 1), if (u / 2 ^ j) % 2 = 1 then {2 ^ j} else 0
  else if 3 ≤ a then
    if (s / 2) ∣ a ∧ Odd (a / (s / 2)) then
      let l := a / (s / 2)
      if Even u then Multiset.replicate (u * s / 2) l
      else Multiset.replicate ((u - 1) * s / 2) l + {a}
    else if Even u then {u * a} else oddTail {(u - 1) * a} a u
  else Multiset.replicate u a
private theorem literalHInvCell_pos {s a u : ℕ} (hs : Even s) (hs4 : 4 ≤ s)
    (ha : 0 < a) (hu : 1 ≤ u) : ∀ b ∈ literalHInvCell s a u, 0 < b := fun b hb ↦ by
  obtain ⟨m, rfl⟩ := hs
  have hdiv : m ∣ a → 0 < a / m := fun hd ↦ Nat.div_pos (Nat.le_of_dvd ha hd) (by omega)
  dsimp [literalHInvCell] at hb; rw [show (m + m) / 2 = m by omega] at hb
  split_ifs at hb with _ _ _ _ hd <;> solve
    | exact (Multiset.mem_replicate.mp hb).2 ▸ (by omega)
    | exact oddTail_pos ha (fun hu1 _ h ↦ by
        simp only [Multiset.mem_replicate, Multiset.mem_singleton] at h
        first | omega | nlinarith [show 0 < u - 1 by omega]) b hb
    | (obtain ⟨j, _, hj⟩ := Multiset.mem_sum.mp hb; split_ifs at hj
       exacts [(Multiset.mem_singleton.mp hj) ▸ by positivity, by simp at hj])
    | (rcases Multiset.mem_add.mp hb with h | h; exacts
        [(Multiset.mem_replicate.mp h).2 ▸ hdiv hd.1, (Multiset.mem_singleton.mp h) ▸ ha])
    | exact (Multiset.mem_singleton.mp hb) ▸ Nat.mul_pos hu ha
private theorem literalHInvCell_sum {s a u : ℕ} (hs : Even s) (hs4 : 4 ≤ s) (hu : 1 ≤ u) :
    (literalHInvCell s a u).sum = u * a := by
  obtain ⟨m, rfl⟩ := hs
  have hmul : ∀ t, t * (m + m) / 2 = t * m := fun t ↦ by rw [← two_mul, mul_left_comm]; simp
  dsimp [literalHInvCell]; rw [show (m + m) / 2 = m by omega]
  split_ifs with _ _ ha1 _ hd <;> solve
    | simp [mul_comm]
    | exact oddTail_sum hu (fun _ ↦ by simp [mul_comm])
    | simp [hmul, mul_assoc, Nat.mul_div_cancel' hd.1, ← add_one_mul, Nat.sub_add_cancel hu]
    | (rw [ha1, Multiset.sum_sum, mul_one]; refine (Finset.sum_congr rfl fun j _ ↦ ?_).trans
         (sum_range_bit_mul_two_pow ((Nat.lt_succ_self _).trans Nat.lt_two_pow_self))
       rcases Nat.mod_two_eq_zero_or_one (u / 2 ^ j) with h | h <;> simp [h])

/-- Literal map `h⁻¹` from `paper.tex:512-531` as a map `Nat.Partition n → Nat.Partition n`. -/
def literalHInv (s n : ℕ) (hs : Even s) (hs4 : 4 ≤ s) (q : Nat.Partition n) : Nat.Partition n :=
  partitionOfPartMap q (literalHInvCell s)
    (fun _ ha ↦ literalHInvCell_pos hs hs4 (q.parts_pos ha)
      (Multiset.one_le_count_iff_mem.mpr ha))
    (fun _ ha ↦ literalHInvCell_sum hs hs4 (Multiset.one_le_count_iff_mem.mpr ha))
private theorem literalHInv_parts {s n : ℕ} {hs : Even s} {hs4 : 4 ≤ s} (q : Nat.Partition n) :
    (literalHInv s n hs hs4 q).parts =
      ∑ a ∈ q.parts.toFinset, literalHInvCell s a (q.parts.count a) := rfl

/-- Counterexample (`paper.tex:512`): at `s = 6, n = 60`, `h⁻¹((30, 5^6)) = (30^2) ∉ M_6(60)`. -/
theorem literalHInv_not_mem_six_sixty :
    ∃ q ∈ sCongruentPartitions 6 60,
      literalHInv 6 60 (by decide) (by decide) q ∉ sModularPartitions 6 60 := by
  let q : Nat.Partition 60 := ofParts (30 ::ₘ Multiset.replicate 6 5) (by decide) (by decide)
  refine ⟨q, mem_sCongruentPartitions.mpr ((isSCongruent_iff_odd_or_dvd (by decide)
    (by decide)).mpr fun a ha ↦ by rcases (by simpa [q] using ha : a = 30 ∨ a = 5) with
      rfl | rfl <;> decide), ?_⟩
  rw [mem_sModularPartitions, isSModular_iff_forall]; push Not; refine ⟨30, ?_⟩
  rw [literalHInv_parts, show q.parts.toFinset = {5, 30} by decide, Finset.sum_pair (by decide),
    show q.parts.count 5 = 6 by decide, show q.parts.count 30 = 1 by decide]; decide

/-- Counterexample (`paper.tex:512`): at `s = 6, n = 30`, `h(h⁻¹(5^6)) = (30) ≠ (5^6)`. -/
theorem literalHInv_not_right_inv_six_thirty :
    ∃ q ∈ sCongruentPartitions 6 30,
      ∃ hp : literalHInv 6 30 (by decide) (by decide) q ∈ sModularPartitions 6 30,
      literalH 6 30 (by decide) (by decide)
        ⟨literalHInv 6 30 (by decide) (by decide) q, hp⟩ ≠ q := by
  let q := repPart 6 5 (by decide) (by decide : 6 * 5 = 30)
  let q' := literalHInv 6 30 (by decide) (by decide) q
  have hparts : q'.parts = Multiset.replicate 1 30 := by
    rw [literalHInv_parts, sum_partMap_replicate (p := q) rfl (by decide)]; decide
  have hp := isSModular_ofParts_replicate (s := 6) hparts (by decide)
  refine ⟨q, mem_sCongruentPartitions.mpr ((isSCongruent_iff_odd_or_dvd (by decide)
    (by decide)).mpr fun a ha ↦ by rw [show a = 5 by simpa [q] using ha]; decide), hp, fun h ↦ ?_⟩
  have hc := congrArg (fun p : Nat.Partition 30 ↦ p.parts.count 30) h
  rw [literalH_parts, sum_partMap_replicate hparts (by decide)] at hc; revert hc; decide

private def literalWCell (s a u : ℕ) : Multiset ℕ :=
  if ¬ (s / 2) ∣ a ∧ 1 < u then splitToHalfMulCell s a u else Multiset.replicate u a

/-- Literal map `w` from `paper.tex:543-553` on `M_s(n)`. -/
def literalW (s n : ℕ) (hs : Even s) (hs4 : 4 ≤ s)
    (p : {p // p ∈ sModularPartitions s n}) : Nat.Partition n :=
  partitionOfPartMap p.1 (literalWCell s)
    (fun a ha b hb ↦ by dsimp [literalWCell] at hb; split_ifs at hb <;>
      [exact splitToHalfMulCell_pos hs hs4 (p.1.parts_pos ha) b hb;
       exact (Multiset.mem_replicate.mp hb).2 ▸ p.1.parts_pos ha])
    (fun a ha ↦ by dsimp [literalWCell]; split_ifs <;> solve
      | exact splitToHalfMulCell_sum hs hs4 (Multiset.one_le_count_iff_mem.mpr ha)
          ((isSModular_iff s).mp (mem_sModularPartitions.mp p.2) a ha)
      | simp [Multiset.sum_replicate, smul_eq_mul])
private theorem literalW_parts {s n : ℕ} {hs : Even s} {hs4 : 4 ≤ s}
    (p : {p // p ∈ sModularPartitions s n}) : (literalW s n hs hs4 p).parts =
      ∑ a ∈ p.1.parts.toFinset, literalWCell s a (p.1.parts.count a) := rfl

/-- Counterexample (`paper.tex:543`): literal `w` collides at `s = 6, n = 18` on `(3^6)` vs
`(1^{18})`, mapping both to `(3^6)` and contradicting Table 3 (`(3^6) ↔ (9^2)`). -/
theorem literalW_not_injective_six_eighteen :
    ¬ Function.Injective (literalW 6 18 (by decide) (by decide)) :=
  replicate_not_inj_of_cell_eq 6 3 18 1 _ (literalWCell 6) literalW_parts (by decide) (by decide)
    rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- Table 3 discrepancy (`paper.tex:543, 655`): `literalW` fixes `(3^6)` instead of mapping it to
`(9^2)` as listed in Table 3 and achieved by `sModularEquivSDuplicate`. -/
theorem literalW_three_pow_six_ne :
    ∃ (p q : Nat.Partition 18) (hp : p ∈ sModularPartitions 6 18),
      p.parts = Multiset.replicate 6 3 ∧ q.parts = Multiset.replicate 2 9 ∧
      literalW 6 18 (by decide) (by decide) ⟨p, hp⟩ ≠ q := by
  let p := repPart 6 3 (by decide) (by decide : 6 * 3 = 18)
  refine ⟨p, repPart 2 9 (by decide) (by decide),
    isSModular_ofParts_replicate (s := 6) rfl (by decide), rfl, rfl, fun h ↦ ?_⟩
  have hc := congrArg (fun x : Nat.Partition 18 ↦ x.parts.count 9) h
  rw [literalW_parts, sum_partMap_replicate (p := p) rfl (by decide)] at hc; revert hc; decide

end LiteralCounterexamples

end Papers.arxiv_2408_13589

end
