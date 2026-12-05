module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dong-Dong Hou, Yan-Quan Feng, Dimitri
   Leemans, Hai-Peng Qu, "String C-groups of order $4p^m$", arXiv:2407.10388,
   https://arxiv.org/abs/2407.10388, DOI: https://doi.org/10.1080/00927872.2025.2459858.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.PGroup
public import Mathlib.GroupTheory.SemidirectProduct
public import Papers.arxiv_2407_10388.GroupPrelims

import Mathlib.Algebra.Group.Equiv.TypeTags
import Mathlib.Algebra.Group.Hom.End
import Mathlib.Algebra.Group.Pi.Lemmas
import Mathlib.Algebra.Group.TypeTags.Finite
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Explicit Nonabelian Maximal-Class $p$-Group of Order $p^m$

Constructs the explicit nonabelian finite $p$-group $P$ of order $p^m$ ($p$ odd prime, $m \ge 3$)
from Section 5 of Hou–Feng–Leemans–Qu (`arXiv:2407.10388`, lines 457–487) as
`Multiplicative (MaximalClassAbelian p m) ⋊[mcAction p m] Multiplicative (ZMod p)` under
standard Lean axioms, with presentation relations, maximal abelian subgroup, Hughes subgroup
characterization, and automorphism builders.

## Main declarations

* `mcRank`, `mcExpBase`, `mcAbelianExp`, `mcExpBase_mul_mcRank_add`, `sum_mcAbelianExp`
* `MaximalClassAbelian`, `mcShiftHom`, `sum_range_iterate_mcShiftHom`,
  `iterate_mcShiftHom_prime`, `mcShiftAut`, `mcAction`
* `MaximalClassPGroup`, `natCard_maximalClassPGroup`, `isPGroup_maximalClassPGroup`,
  `mcGenS`, `mcBeta`, `mcSeq`, `mcMaximalAbelian`, `index_mcMaximalAbelian`,
  `natCard_mcMaximalAbelian`, `orderOf_mcGenS`, `orderOf_mcBeta`, `invCommutator_mcGenS_mcBeta_lt`,
  `invCommutator_mcGenS_last_mcBeta`, `mcSeq_prime`, `mcSeq_prime_add_one`,
  `closure_mcGenS_zero_mcBeta`, `orderOf_eq_prime_of_notMem_mcMaximalAbelian`,
  `not_isMulCommutative_maximalClassPGroup`
* `hughesSubgroup`, `hughesSubgroup_eq_mcMaximalAbelian_of_two_le_mcExpBase`,
  `hughesSubgroup_eq_bot_of_mcExpBase_eq_one`
* `mcAddEquivOfInvolutive`, `mcMulAutOfEquiv`, `mcMulAutIdRight`, `mcMulAutInvRight`

## Source correspondence

* `main.tex` (`arXiv:2407.10388`, lines 457–487,
  and lines 500–505): `mcRank`, `mcExpBase`, `mcExpBase_mul_mcRank_add`, `MaximalClassPGroup`,
  `natCard_maximalClassPGroup`, `mcGenS`, `mcBeta`, `mcSeq`, `mcMaximalAbelian`,
  `invCommutator_mcGenS_mcBeta_lt`, `invCommutator_mcGenS_last_mcBeta`, `mcSeq_prime`,
  `mcSeq_prime_add_one`, `closure_mcGenS_zero_mcBeta`,
  `orderOf_eq_prime_of_notMem_mcMaximalAbelian`, `hughesSubgroup`,
  `hughesSubgroup_eq_mcMaximalAbelian_of_two_le_mcExpBase`.

## Formalization Notes

* None.
-/

public section
namespace Papers.arxiv_2407_10388

/-! ### 1. Exponent parameters for the abelian maximal subgroup -/

section Parameters
/-- Rank cutoff $r = (m - 2) \bmod (p - 1) + 1 \in \{1, \dots, p - 1\}$. -/
def mcRank (p m : ℕ) : ℕ := (m - 2) % (p - 1) + 1
theorem mcRank_def (p m : ℕ) : mcRank p m = (m - 2) % (p - 1) + 1 := by rfl
/-- Base exponent $e = \lfloor (m - 2) / (p - 1) \rfloor + 1 \ge 1$. -/
def mcExpBase (p m : ℕ) : ℕ := (m - 2) / (p - 1) + 1
theorem mcExpBase_def (p m : ℕ) : mcExpBase p m = (m - 2) / (p - 1) + 1 := by rfl
/-- Coordinatewise exponent $e_i$: `mcExpBase p m` for $i < r$, else `mcExpBase p m - 1`. -/
def mcAbelianExp (p m : ℕ) (i : Fin (p - 1)) : ℕ :=
  if i.1 < mcRank p m then mcExpBase p m else mcExpBase p m - 1
theorem mcAbelianExp_def (p m : ℕ) : mcAbelianExp p m =
    fun i ↦ if i.1 < mcRank p m then mcExpBase p m else mcExpBase p m - 1 := by rfl
@[simp, grind =] theorem mcAbelianExp_apply (p m : ℕ) (i : Fin (p - 1)) :
    mcAbelianExp p m i = if i.1 < mcRank p m then mcExpBase p m else mcExpBase p m - 1 := by rfl
theorem one_le_mcRank (p m : ℕ) : 1 ≤ mcRank p m := Nat.le_add_left 1 _
theorem mcRank_le {p : ℕ} (hp : 2 ≤ p) (m : ℕ) : mcRank p m ≤ p - 1 := by
  have := Nat.mod_lt (m - 2) (by omega : 0 < p - 1); rw [mcRank_def]; omega
theorem one_le_mcExpBase (p m : ℕ) : 1 ≤ mcExpBase p m := Nat.le_add_left 1 _
theorem mcAbelianExp_lt_mcRank {p m : ℕ} {i : Fin (p - 1)} (hi : i.1 < mcRank p m) :
    mcAbelianExp p m i = mcExpBase p m := by simp [hi]
theorem mcAbelianExp_ge_mcRank {p m : ℕ} {i : Fin (p - 1)} (hi : mcRank p m ≤ i.1) :
    mcAbelianExp p m i = mcExpBase p m - 1 := by simp [Nat.not_lt.mpr hi]
theorem mcAbelianExp_antitone (p m : ℕ) : Antitone (mcAbelianExp p m) := fun i j hij ↦ by
  have : i.1 ≤ j.1 := hij; simp only [mcAbelianExp_apply]; split_ifs <;> omega
/-- Parameter identity $e r + (e - 1)(p - r - 1) + 1 = m$ for $p \ge 2$ and $m \ge 3$. -/
theorem mcExpBase_mul_mcRank_add {p m : ℕ} (hp : 2 ≤ p) (hm : 3 ≤ m) :
    mcExpBase p m * mcRank p m + (mcExpBase p m - 1) * (p - mcRank p m - 1) + 1 = m := by
  have hr := mcRank_le hp m; have he1 := one_le_mcExpBase p m
  have hdiv := Nat.div_add_mod (m - 2) (p - 1)
  have h1 : mcExpBase p m * mcRank p m + (mcExpBase p m - 1) * (p - mcRank p m - 1) =
      (mcExpBase p m - 1) * (p - 1) + mcRank p m := by
    rw [show p - mcRank p m - 1 = p - 1 - mcRank p m by omega]
    zify [he1, hr, show 1 ≤ p by omega]; ring
  rw [h1, mcExpBase_def, mcRank_def, Nat.add_sub_cancel, mul_comm ((m - 2) / (p - 1)) _]; omega
/-- Sum of coordinate exponents $\sum_{i=0}^{p-2} e_i = m - 1$. -/
theorem sum_mcAbelianExp {p m : ℕ} (hp : 2 ≤ p) (hm : 3 ≤ m) :
    (∑ i : Fin (p - 1), mcAbelianExp p m i) = m - 1 := by
  have hr := mcRank_le hp m; have hmul := mcExpBase_mul_mcRank_add hp hm
  simp_rw [mcAbelianExp_apply]
  rw [Fin.sum_univ_eq_sum_range
      (fun k ↦ if k < mcRank p m then mcExpBase p m else mcExpBase p m - 1),
    Finset.sum_ite, Finset.sum_const, Finset.sum_const, Finset.filter_not,
    show (Finset.range (p - 1)).filter (· < mcRank p m) = Finset.range (mcRank p m) by
      ext k; simp only [Finset.mem_filter, Finset.mem_range]; omega,
    Finset.card_sdiff_of_subset (Finset.range_mono hr), Finset.card_range (mcRank p m),
    Finset.card_range (p - 1), smul_eq_mul, smul_eq_mul, mul_comm _ (mcExpBase p m),
    mul_comm _ (mcExpBase p m - 1), show p - 1 - mcRank p m = p - mcRank p m - 1 by omega]
  omega
theorem one_le_mcAbelianExp_zero {p m : ℕ} (hp : 2 ≤ p) :
    1 ≤ mcAbelianExp p m ⟨0, Nat.sub_pos_of_lt hp⟩ := by
  rw [mcAbelianExp_lt_mcRank (Nat.lt_of_lt_of_le Nat.zero_lt_one (one_le_mcRank p m))]
  exact one_le_mcExpBase p m
theorem one_le_mcAbelianExp_one {p m : ℕ} (hp : 3 ≤ p) (hm : 3 ≤ m) :
    1 ≤ mcAbelianExp p m ⟨1, by omega⟩ := by
  have hdiv := Nat.div_add_mod (m - 2) (p - 1)
  by_cases h0 : (m - 2) / (p - 1) = 0
  · rw [h0, mul_zero, zero_add] at hdiv
    rw [mcAbelianExp_lt_mcRank (by dsimp; rw [mcRank_def, hdiv]; omega)]
    exact one_le_mcExpBase p m
  · have hpos : 1 ≤ (m - 2) / (p - 1) := Nat.pos_of_ne_zero h0
    simp only [mcAbelianExp_apply, mcExpBase_def]; split_ifs <;> omega
end Parameters

/-! ### 2. Abelian maximal subgroup carrier and shift action -/

section ShiftAction
/-- Underlying additive group $A \cong \prod_{i=1}^{p-1} \mathbb{Z}/p^{e_i}\mathbb{Z}$. -/
abbrev MaximalClassAbelian (p m : ℕ) : Type := (i : Fin (p - 1)) → ZMod (p ^ mcAbelianExp p m i)

private lemma prime_two_le {p : ℕ} [Fact p.Prime] : 2 ≤ p := (Fact.out : p.Prime).two_le
private lemma prime_sub_one_pos {p : ℕ} [Fact p.Prime] : 0 < p - 1 :=
  Nat.sub_pos_of_lt (Fact.out : p.Prime).one_lt
private lemma prime_sub_two_lt {p : ℕ} [Fact p.Prime] : p - 2 < p - 1 := by
  have := prime_two_le (p := p); omega
private lemma pow_exp_dvd_pow_last_mul_choose {p : ℕ} (m : ℕ) [Fact p.Prime] (j : Fin (p - 1)) :
    p ^ mcAbelianExp p m j ∣
      p ^ mcAbelianExp p m ⟨p - 2, prime_sub_two_lt⟩ * Nat.choose p (j.1 + 1) := by
  rcases eq_or_lt_of_le (Nat.le_of_lt_succ (show j.1 < (p - 2) + 1 by omega)) with hj | hj
  · exact (Fin.ext hj : j = ⟨p - 2, prime_sub_two_lt⟩) ▸ dvd_mul_right _ _
  · have hexp : mcAbelianExp p m j ≤ mcAbelianExp p m ⟨p - 2, prime_sub_two_lt⟩ + 1 := by
      have := one_le_mcExpBase p m; simp only [mcAbelianExp_apply]; split_ifs <;> omega
    exact (pow_dvd_pow p hexp).trans <| by
      rw [pow_succ]
      exact mul_dvd_mul_left _ ((Fact.out : p.Prime).dvd_choose_self (by omega) (by omega))
private def intBasis (n : ℕ) (i : Fin n) : Fin n → ℤ := Pi.single i 1
private def mcIntShift (p : ℕ) [Fact p.Prime] : AddMonoid.End (Fin (p - 1) → ℤ) where
  toFun v j := v j + (if h : 0 < j.1 then v ⟨j.1 - 1, by omega⟩ else 0) -
    (Nat.choose p (j.1 + 1) : ℤ) * v ⟨p - 2, prime_sub_two_lt⟩
  map_zero' := by ext j; simp
  map_add' u v := by ext j; simp only [Pi.add_apply]; split_ifs <;> ring
private lemma mcIntShift_apply {p : ℕ} [Fact p.Prime] (v : Fin (p - 1) → ℤ) (j : Fin (p - 1)) :
    mcIntShift p v j = v j + (if h : 0 < j.1 then v ⟨j.1 - 1, by omega⟩ else 0) -
      (Nat.choose p (j.1 + 1) : ℤ) * v ⟨p - 2, prime_sub_two_lt⟩ := rfl
private lemma mcIntShift_intBasis_lt {p : ℕ} [Fact p.Prime] {i : Fin (p - 1)}
    (hi : i.1 + 1 < p - 1) : mcIntShift p (intBasis (p - 1) i) =
      intBasis (p - 1) i + intBasis (p - 1) ⟨i.1 + 1, hi⟩ := by
  ext j; simp only [mcIntShift_apply, intBasis, Pi.add_apply, Pi.single_apply, Fin.ext_iff]
  split_ifs <;> simp_all <;> omega
private lemma mcIntShift_intBasis_last (p : ℕ) [Fact p.Prime] :
    mcIntShift p (intBasis (p - 1) ⟨p - 2, prime_sub_two_lt⟩) =
      intBasis (p - 1) ⟨p - 2, prime_sub_two_lt⟩ -
        ∑ j : Fin (p - 1), (Nat.choose p (j.1 + 1) : ℤ) • intBasis (p - 1) j := by
  ext j; simp only [mcIntShift_apply, intBasis, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, Pi.single_apply]
  rw [Finset.sum_eq_single j (fun x _ hxj ↦ by simp [hxj.symm]) (by simp)]
  split_ifs <;> simp_all [Fin.ext_iff] <;> omega
private lemma sum_range_add_one_pow {R : Type*} [Semiring R] (d : R) (n : ℕ) :
    (∑ k ∈ Finset.range n, (d + 1) ^ k) =
      ∑ j ∈ Finset.range n, (n.choose (j + 1) : R) * d ^ j := by
  induction n with | zero => simp | succ n ih =>
    rw [Finset.sum_range_succ, ih, (Commute.one_right d).add_pow n]
    simp only [one_pow, mul_one, Finset.sum_range_succ, ← add_assoc, ← Finset.sum_add_distrib]
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun j _ ↦ ?_) (by simp)
    rw [← (Nat.cast_commute (n.choose j) (d ^ j)).eq, ← add_mul, ← Nat.cast_add,
      Nat.add_comm (n.choose (j + 1)), ← Nat.choose_succ_succ]
private lemma end_sum_apply {M ι : Type*} [AddCommGroup M] (s : Finset ι)
    (f : ι → AddMonoid.End M) (v : M) : (∑ i ∈ s, f i) v = ∑ i ∈ s, f i v := by
  classical induction s using Finset.induction with | empty => simp | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]; exact AddMonoidHom.add_apply _ _ v
private lemma sum_range_mcIntShift_pow_eq_zero (p : ℕ) [Fact p.Prime] (v : Fin (p - 1) → ℤ) :
    (∑ k ∈ Finset.range p, mcIntShift p ^ k) v = 0 := by
  let D : AddMonoid.End (Fin (p - 1) → ℤ) := mcIntShift p - 1
  let e0 := intBasis (p - 1) ⟨0, prime_sub_one_pos⟩
  have hD : ∀ (k : ℕ) (hk : k < p - 1), (D ^ k) e0 = intBasis (p - 1) ⟨k, hk⟩ := fun k ↦ by
    induction k with | zero => intro _; rfl | succ k ih =>
      intro hk; rw [pow_succ']; change mcIntShift p ((D ^ k) e0) - (D ^ k) e0 = _
      rw [ih (Nat.lt_of_succ_lt hk), mcIntShift_intBasis_lt hk, add_sub_cancel_left]
  have hp2 : 2 ≤ p := prime_two_le
  have he0 : (∑ k ∈ Finset.range p, mcIntShift p ^ k) e0 = 0 := by
    have hpow := sum_range_add_one_pow D p; rw [sub_add_cancel] at hpow
    rw [hpow, end_sum_apply, show Finset.range p = Finset.range ((p - 1) + 1) by
        rw [Nat.sub_add_cancel (by omega)], Finset.sum_range_succ, ← Fin.sum_univ_eq_sum_range,
      Finset.sum_congr rfl fun j _ ↦ show ((p.choose (j.1 + 1) : _) * D ^ j.1) e0 =
          (p.choose (j.1 + 1) : ℤ) • intBasis (p - 1) j by
        change p.choose (j.1 + 1) • (D ^ j.1) e0 = _; rw [hD j.1 j.2, natCast_zsmul]]
    change _ + p.choose ((p - 1) + 1) • (D ^ (p - 1)) e0 = 0
    rw [Nat.sub_add_cancel (by omega), Nat.choose_self, one_nsmul,
      show D ^ (p - 1) = D * D ^ (p - 2) by rw [← pow_succ', show p - 2 + 1 = p - 1 by omega]]
    change _ + (mcIntShift p ((D ^ (p - 2)) e0) - (D ^ (p - 2)) e0) = 0
    rw [hD (p - 2) prime_sub_two_lt, mcIntShift_intBasis_last, sub_sub_cancel_left, add_neg_cancel]
  have hv : v = ∑ i : Fin (p - 1), v i • intBasis (p - 1) i := by
    ext j; simp only [intBasis, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single j
      (fun _ _ hxj ↦ by rw [Pi.single_eq_of_ne hxj.symm, mul_zero])
      (fun h ↦ absurd (Finset.mem_univ j) h)]
    simp
  rw [hv, map_sum]; refine Finset.sum_eq_zero fun i _ ↦ ?_
  have hcomm : Commute (∑ k ∈ Finset.range p, mcIntShift p ^ k) (D ^ i.1) :=
    Commute.sum_left _ _ _ fun _ _ ↦
      ((Commute.sub_right (Commute.refl _) (Commute.one_right _)).pow_left _).pow_right _
  rw [map_zsmul, ← hD i.1 i.2]
  change v i • ((∑ k ∈ Finset.range p, mcIntShift p ^ k) * D ^ i.1) e0 = 0
  rw [hcomm.eq]; exact smul_eq_zero_of_right _ (congrArg (D ^ i.1) he0 |>.trans (map_zero _))
private lemma mcIntShift_pow_prime (p : ℕ) [Fact p.Prime] (v : Fin (p - 1) → ℤ) :
    (mcIntShift p ^ p) v = v := by
  have hz := DFunLike.congr_fun (mul_geom_sum (mcIntShift p) p) v
  change (mcIntShift p - 1) ((∑ k ∈ Finset.range p, mcIntShift p ^ k) v) =
    (mcIntShift p ^ p) v - v at hz
  rw [sum_range_mcIntShift_pow_eq_zero, map_zero] at hz; exact sub_eq_zero.mp hz.symm
private def mcIntProj (p m : ℕ) : (Fin (p - 1) → ℤ) →+ MaximalClassAbelian p m where
  toFun v i := (v i : ZMod (p ^ mcAbelianExp p m i))
  map_zero' := by ext i; simp
  map_add' u v := by ext i; simp
private lemma mcIntProj_surjective (p m : ℕ) : Function.Surjective (mcIntProj p m) := fun a ↦ by
  choose v hv using fun i ↦ ZMod.intCast_surjective (a i); exact ⟨v, funext hv⟩
private def mcLastCastHom (p m : ℕ) [Fact p.Prime] (j : Fin (p - 1)) :
    ZMod (p ^ mcAbelianExp p m ⟨p - 2, prime_sub_two_lt⟩) →+ ZMod (p ^ mcAbelianExp p m j) :=
  ZMod.lift _
    ⟨{ toFun := fun k ↦ (k : ZMod (p ^ mcAbelianExp p m j)) * (Nat.choose p (j.1 + 1) : ℕ)
       map_zero' := by simp
       map_add' := fun a b ↦ by push_cast; ring }, by
      dsimp; norm_cast; rw [ZMod.natCast_eq_zero_iff]
      exact pow_exp_dvd_pow_last_mul_choose m j⟩
private lemma mcLastCastHom_intCast (p m : ℕ) [Fact p.Prime] (j : Fin (p - 1)) (k : ℤ) :
    mcLastCastHom p m j (k : ZMod (p ^ mcAbelianExp p m ⟨p - 2, prime_sub_two_lt⟩)) =
      (k : ZMod (p ^ mcAbelianExp p m j)) *
        ((Nat.choose p (j.1 + 1) : ℕ) : ZMod (p ^ mcAbelianExp p m j)) := by
  dsimp [mcLastCastHom]; rw [ZMod.lift_coe]; rfl
private lemma mcShiftHom_cast_dvd {p : ℕ} (m : ℕ) {j : Fin (p - 1)} (h : 0 < j.1) :
    p ^ mcAbelianExp p m j ∣ p ^ mcAbelianExp p m ⟨j.1 - 1, by omega⟩ :=
  pow_dvd_pow p (mcAbelianExp_antitone p m (Fin.mk_le_mk.mpr (Nat.sub_le j.1 1)))
private abbrev mcEval (p m : ℕ) (j : Fin (p - 1)) :
    MaximalClassAbelian p m →+ ZMod (p ^ mcAbelianExp p m j) :=
  Pi.evalAddMonoidHom (fun i ↦ ZMod (p ^ mcAbelianExp p m i)) j

/-- Shift endomorphism $T$ on `MaximalClassAbelian p m`. -/
def mcShiftHom (p m : ℕ) [Fact p.Prime] : MaximalClassAbelian p m →+ MaximalClassAbelian p m :=
  AddMonoidHom.pi fun j ↦ mcEval p m j +
    (if h : 0 < j.1 then (ZMod.castHom (mcShiftHom_cast_dvd m h) _).toAddMonoidHom.comp
      (mcEval p m ⟨j.1 - 1, by omega⟩) else 0) -
    (mcLastCastHom p m j).comp (mcEval p m ⟨p - 2, prime_sub_two_lt⟩)
@[simp] theorem mcShiftHom_apply (p m : ℕ) [Fact p.Prime] (a : MaximalClassAbelian p m)
    (j : Fin (p - 1)) : mcShiftHom p m a j =
      a j + (if h : 0 < j.1 then
        ZMod.castHom (pow_dvd_pow p (mcAbelianExp_antitone p m
          (Fin.mk_le_mk.mpr (Nat.sub_le j.1 1) : (⟨j.1 - 1, by omega⟩ : Fin (p - 1)) ≤ j)))
          (ZMod (p ^ mcAbelianExp p m j)) (a ⟨j.1 - 1, by omega⟩)
      else 0) - ((a ⟨p - 2, by have := (Fact.out : p.Prime).two_le; omega⟩).val :
        ZMod (p ^ mcAbelianExp p m j)) * ((Nat.choose p (j.1 + 1) : ℕ) :
          ZMod (p ^ mcAbelianExp p m j)) := by
  dsimp [mcShiftHom]; simp only [AddMonoidHom.pi_apply, AddMonoidHom.sub_apply,
    AddMonoidHom.add_apply, AddMonoidHom.comp_apply, Pi.evalAddMonoidHom_apply]
  have hlast := mcLastCastHom_intCast p m j ((a ⟨p - 2, prime_sub_two_lt⟩).val : ℤ)
  simp only [Int.cast_natCast, ZMod.natCast_zmod_val] at hlast; split_ifs <;> simp [hlast]
private lemma mcShiftHom_mcIntProj (p m : ℕ) [Fact p.Prime] (v : Fin (p - 1) → ℤ) :
    mcShiftHom p m (mcIntProj p m v) = mcIntProj p m (mcIntShift p v) := by
  ext j; dsimp [mcShiftHom, mcIntProj, mcEval]
  simp only [AddMonoidHom.pi_apply, AddMonoidHom.sub_apply, AddMonoidHom.add_apply,
    AddMonoidHom.comp_apply, Pi.evalAddMonoidHom_apply, mcLastCastHom_intCast, mcIntShift_apply]
  split_ifs with h
  · dsimp [Pi.evalAddMonoidHom]
    rw [ZMod.cast_intCast (mcShiftHom_cast_dvd m h)]; push_cast; simp [mul_comm]
  · push_cast; simp [mul_comm]
private lemma mcIntProj_single {p m : ℕ} (i : Fin (p - 1)) :
    (Pi.single i 1 : MaximalClassAbelian p m) = mcIntProj p m (intBasis (p - 1) i) := by
  ext j; by_cases h : j = i
  · subst h; simp [mcIntProj, intBasis]
  · simp [mcIntProj, intBasis, h]
/-- Action of `mcShiftHom` on a non-last standard basis vector `Pi.single i 1`. -/
theorem mcShiftHom_single_lt {p m : ℕ} [Fact p.Prime] {i : Fin (p - 1)} (hi : i.1 + 1 < p - 1) :
    mcShiftHom p m (Pi.single i 1) = Pi.single i 1 + Pi.single ⟨i.1 + 1, hi⟩ 1 := by
  rw [mcIntProj_single i, mcShiftHom_mcIntProj, mcIntShift_intBasis_lt hi, map_add,
    ← mcIntProj_single i, ← mcIntProj_single ⟨i.1 + 1, hi⟩]
/-- Action of `mcShiftHom` on the last standard basis vector `Pi.single ⟨p - 2, _⟩ 1`. -/
theorem mcShiftHom_single_last (p m : ℕ) [Fact p.Prime] :
    mcShiftHom p m (Pi.single ⟨p - 2, by have := (Fact.out : p.Prime).two_le; omega⟩ 1) =
      Pi.single ⟨p - 2, by have := (Fact.out : p.Prime).two_le; omega⟩ 1 -
        ∑ j : Fin (p - 1), (Nat.choose p (j.1 + 1) : ℤ) • Pi.single j 1 := by
  rw [mcIntProj_single ⟨p - 2, prime_sub_two_lt⟩, mcShiftHom_mcIntProj, mcIntShift_intBasis_last,
    map_sub, map_sum, ← mcIntProj_single ⟨p - 2, prime_sub_two_lt⟩]
  simp_rw [map_zsmul, ← mcIntProj_single]
private lemma mcShiftHom_iterate_mcIntProj (p m : ℕ) [Fact p.Prime] (k : ℕ)
    (v : Fin (p - 1) → ℤ) :
    (mcShiftHom p m)^[k] (mcIntProj p m v) = mcIntProj p m ((mcIntShift p ^ k) v) := by
  induction k generalizing v with | zero => simp | succ k ih =>
    rw [Function.iterate_succ_apply', pow_succ', ih, mcShiftHom_mcIntProj]; rfl
/-- Cyclotomic norm annihilation $\sum_{k=0}^{p-1} T^k(a) = 0$ on `MaximalClassAbelian p m`. -/
theorem sum_range_iterate_mcShiftHom (p m : ℕ) [Fact p.Prime] (a : MaximalClassAbelian p m) :
    (∑ k ∈ Finset.range p, (mcShiftHom p m)^[k] a) = 0 := by
  obtain ⟨v, rfl⟩ := mcIntProj_surjective p m a; simp_rw [mcShiftHom_iterate_mcIntProj, ← map_sum]
  change mcIntProj p m (∑ k ∈ Finset.range p, (mcIntShift p ^ k) v) = 0
  rw [← end_sum_apply, sum_range_mcIntShift_pow_eq_zero, map_zero]
/-- $T^p = \mathrm{id}$ on `MaximalClassAbelian p m`. -/
theorem iterate_mcShiftHom_prime (p m : ℕ) [Fact p.Prime] (a : MaximalClassAbelian p m) :
    (mcShiftHom p m)^[p] a = a := by
  obtain ⟨v, rfl⟩ := mcIntProj_surjective p m a
  rw [mcShiftHom_iterate_mcIntProj, mcIntShift_pow_prime]
private lemma iterate_map_add {A : Type*} [AddMonoid A] (f : A →+ A) (n : ℕ) (x y : A) :
    f^[n] (x + y) = f^[n] x + f^[n] y := by
  induction n with | zero => rfl | succ n ih => simp [Function.iterate_succ_apply', ih]
private def mcShiftInvHom (p m : ℕ) [Fact p.Prime] :
    MaximalClassAbelian p m →+ MaximalClassAbelian p m where
  toFun := (mcShiftHom p m)^[p - 1]
  map_zero' := Function.iterate_fixed (map_zero _) _; map_add' := iterate_map_add _ _
private lemma mcShiftHom_mcShiftInvHom (p m : ℕ) [Fact p.Prime] (a : MaximalClassAbelian p m) :
    mcShiftHom p m (mcShiftInvHom p m a) = a := by
  change mcShiftHom p m ((mcShiftHom p m)^[p - 1] a) = a
  rw [← Function.iterate_succ_apply' (mcShiftHom p m) (p - 1) a, Nat.succ_eq_add_one,
    Nat.sub_add_cancel (Fact.out : p.Prime).pos, iterate_mcShiftHom_prime]
private lemma mcShiftInvHom_mcShiftHom (p m : ℕ) [Fact p.Prime] (a : MaximalClassAbelian p m) :
    mcShiftInvHom p m (mcShiftHom p m a) = a := by
  change (mcShiftHom p m)^[p - 1] (mcShiftHom p m a) = a
  rw [← Function.iterate_succ_apply (mcShiftHom p m) (p - 1) a, Nat.succ_eq_add_one,
    Nat.sub_add_cancel (Fact.out : p.Prime).pos, iterate_mcShiftHom_prime]

/-- Multiplicative automorphism `mcShiftAut` on `Multiplicative (MaximalClassAbelian p m)`. -/
def mcShiftAut (p m : ℕ) [Fact p.Prime] : MulAut (Multiplicative (MaximalClassAbelian p m)) :=
  ({ toFun := mcShiftHom p m, invFun := mcShiftInvHom p m
     left_inv := mcShiftInvHom_mcShiftHom p m, right_inv := mcShiftHom_mcShiftInvHom p m
     map_add' := (mcShiftHom p m).map_add } :
    MaximalClassAbelian p m ≃+ MaximalClassAbelian p m).toMultiplicative
@[simp] theorem mcShiftAut_apply (p m : ℕ) [Fact p.Prime]
    (x : Multiplicative (MaximalClassAbelian p m)) :
    mcShiftAut p m x = Multiplicative.ofAdd (mcShiftHom p m x.toAdd) := by rfl
/-- Inverse action of `mcShiftAut p m`. -/
theorem mcShiftAut_symm_apply (p m : ℕ) [Fact p.Prime]
    (x : Multiplicative (MaximalClassAbelian p m)) :
    (mcShiftAut p m)⁻¹ x = Multiplicative.ofAdd ((mcShiftHom p m)^[p - 1] x.toAdd) := by rfl
private lemma mcShiftAut_pow_apply {p m : ℕ} [Fact p.Prime] (k : ℕ)
    (x : Multiplicative (MaximalClassAbelian p m)) :
    (mcShiftAut p m ^ k) x = Multiplicative.ofAdd ((mcShiftHom p m)^[k] x.toAdd) := by
  induction k with | zero => simp | succ k ih =>
    simp [pow_succ', ih, Function.iterate_succ_apply']
private lemma mcShiftAut_inv_pow_apply {p m : ℕ} [Fact p.Prime] (k : ℕ)
    (x : Multiplicative (MaximalClassAbelian p m)) :
    ((mcShiftAut p m)⁻¹ ^ k) x = Multiplicative.ofAdd ((mcShiftInvHom p m)^[k] x.toAdd) := by
  induction k with | zero => simp | succ k ih =>
    rw [pow_succ', MulAut.mul_apply, ih, mcShiftAut_symm_apply, toAdd_ofAdd]
    exact congrArg _ (Function.iterate_succ_apply' (mcShiftInvHom p m) k _).symm
private lemma mcShiftAut_pow_prime (p m : ℕ) [Fact p.Prime] : mcShiftAut p m ^ p = 1 := by
  ext x; rw [mcShiftAut_pow_apply, iterate_mcShiftHom_prime, ofAdd_toAdd, MulAut.one_apply]
private lemma mcShiftAut_inv_pow_neg {p m : ℕ} [Fact p.Prime] (t : ZMod p) :
    ((mcShiftAut p m)⁻¹) ^ (-t).val = (mcShiftAut p m) ^ t.val := by
  refine mul_right_cancel (b := ((mcShiftAut p m)⁻¹) ^ t.val) ?_
  have h1 : ((mcShiftAut p m)⁻¹) ^ t.val * (mcShiftAut p m) ^ t.val = 1 := by
    rw [← (Commute.inv_left (Commute.refl _)).mul_pow, inv_mul_cancel, one_pow]
  have hcomm := ((Commute.refl (mcShiftAut p m)).inv_right.pow_left t.val).pow_right t.val |>.eq
  rw [← pow_add, add_comm (-t).val, ZMod.neg_val, hcomm, h1]
  split_ifs with h <;> [simp [h];
    rw [Nat.add_sub_of_le (ZMod.val_lt t).le, inv_pow, mcShiftAut_pow_prime, inv_one]]
/-- Group action `Multiplicative (ZMod p) →* MulAut (Multiplicative (MaximalClassAbelian p m))`
sending `ofAdd t` to `(mcShiftAut p m)⁻¹ ^ t.val`. -/
def mcAction (p m : ℕ) [Fact p.Prime] :
    Multiplicative (ZMod p) →* MulAut (Multiplicative (MaximalClassAbelian p m)) where
  toFun g := (mcShiftAut p m)⁻¹ ^ (Multiplicative.toAdd g).val
  map_one' := by simp
  map_mul' g₁ g₂ := by
    have hu : ((mcShiftAut p m)⁻¹) ^ p = 1 := by rw [inv_pow, mcShiftAut_pow_prime, inv_one]
    change _ ^ (g₁.toAdd + g₂.toAdd).val = _ ^ g₁.toAdd.val * _ ^ g₂.toAdd.val
    rw [ZMod.val_add, ← pow_add]; conv_rhs =>
      rw [← Nat.div_add_mod (g₁.toAdd.val + g₂.toAdd.val) p, pow_add, pow_mul, hu, one_pow, one_mul]
theorem mcAction_apply (p m : ℕ) [Fact p.Prime] (g : Multiplicative (ZMod p)) :
    mcAction p m g = (mcShiftAut p m)⁻¹ ^ (Multiplicative.toAdd g).val := by rfl
@[simp] theorem mcAction_ofAdd_one (p m : ℕ) [Fact p.Prime] :
    mcAction p m (Multiplicative.ofAdd (1 : ZMod p)) = (mcShiftAut p m)⁻¹ := by
  rw [mcAction_apply, toAdd_ofAdd, ZMod.val_one p, pow_one]
theorem mcAction_ofAdd_one_inv (p m : ℕ) [Fact p.Prime] :
    (mcAction p m (Multiplicative.ofAdd (1 : ZMod p)))⁻¹ = mcShiftAut p m := by
  rw [mcAction_ofAdd_one, inv_inv]
end ShiftAction

/-! ### 3. The maximal-class $p$-group $P$, generators, relations, and maximal abelian subgroup -/

section MaximalClassPGroupSection
/-- Explicit nonabelian maximal-class $p$-group $P$ of order $p^m$ from Section 5. -/
abbrev MaximalClassPGroup (p m : ℕ) [Fact p.Prime] : Type :=
  Multiplicative (MaximalClassAbelian p m) ⋊[mcAction p m] Multiplicative (ZMod p)
theorem finite_maximalClassPGroup (p m : ℕ) [Fact p.Prime] : Finite (MaximalClassPGroup p m) :=
  Finite.of_equiv _ SemidirectProduct.equivProd.symm
private lemma natCard_maximalClassAbelian {p m : ℕ} [Fact p.Prime] (hm : 3 ≤ m) :
    Nat.card (MaximalClassAbelian p m) = p ^ (m - 1) := by
  simp_rw [Nat.card_pi, Nat.card_eq_fintype_card, ZMod.card, Finset.prod_pow_eq_pow_sum,
    sum_mcAbelianExp prime_two_le hm]
/-- The order of `MaximalClassPGroup p m` is $p^m$ for $m \ge 3$. -/
theorem natCard_maximalClassPGroup (p m : ℕ) [Fact p.Prime] (hm : 3 ≤ m) :
    Nat.card (MaximalClassPGroup p m) = p ^ m := by
  rw [SemidirectProduct.card, Nat.card_congr Multiplicative.toAdd,
    Nat.card_congr Multiplicative.toAdd, natCard_maximalClassAbelian hm,
    Nat.card_eq_fintype_card, ZMod.card, ← pow_succ, Nat.sub_add_cancel (by omega)]
/-- `MaximalClassPGroup p m` is a $p$-group. -/
theorem isPGroup_maximalClassPGroup (p m : ℕ) [Fact p.Prime] :
    IsPGroup p (MaximalClassPGroup p m) :=
  IsPGroup.of_card (n := (∑ i : Fin (p - 1), mcAbelianExp p m i) + 1) <| by
    simp_rw [SemidirectProduct.card, Nat.card_congr Multiplicative.toAdd, Nat.card_pi,
      Nat.card_eq_fintype_card, ZMod.card, Finset.prod_pow_eq_pow_sum, pow_succ]
/-- Generators $s_1, \dots, s_{p-1}$ of $A \le P$ (indexed 0-based by `Fin (p - 1)`). -/
def mcGenS (p m : ℕ) [Fact p.Prime] (i : Fin (p - 1)) : MaximalClassPGroup p m :=
  SemidirectProduct.inl (Multiplicative.ofAdd (Pi.single i 1))
theorem mcGenS_def (p m : ℕ) [Fact p.Prime] (i : Fin (p - 1)) :
    mcGenS p m i = SemidirectProduct.inl (Multiplicative.ofAdd (Pi.single i 1)) := by rfl
/-- Generator $\beta \in P \setminus A$ of order $p$. -/
def mcBeta (p m : ℕ) [Fact p.Prime] : MaximalClassPGroup p m :=
  SemidirectProduct.inr (Multiplicative.ofAdd (1 : ZMod p))
theorem mcBeta_def (p m : ℕ) [Fact p.Prime] :
    mcBeta p m = SemidirectProduct.inr (Multiplicative.ofAdd (1 : ZMod p)) := by rfl
/-- Extended commutator sequence $s_k$ for $k \ge 1$ (`mcGenS 0`, $s_{k+1} = [s_k, \beta]$). -/
def mcSeq (p m : ℕ) [Fact p.Prime] : ℕ → MaximalClassPGroup p m
  | 0 => 1
  | 1 => mcGenS p m ⟨0, Nat.sub_pos_of_lt (Fact.out : p.Prime).one_lt⟩
  | k + 2 => invCommutator (mcSeq p m (k + 1)) (mcBeta p m)
@[simp] theorem mcSeq_zero (p m : ℕ) [Fact p.Prime] : mcSeq p m 0 = 1 := mcSeq.eq_1 p m
@[simp] theorem mcSeq_one (p m : ℕ) [Fact p.Prime] :
    mcSeq p m 1 = mcGenS p m ⟨0, Nat.sub_pos_of_lt (Fact.out : p.Prime).one_lt⟩ := mcSeq.eq_2 p m
theorem mcSeq_succ_of_pos (p m : ℕ) [Fact p.Prime] {k : ℕ} (hk : 1 ≤ k) :
    mcSeq p m (k + 1) = invCommutator (mcSeq p m k) (mcBeta p m) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk); exact mcSeq.eq_3 p m j
@[simp] theorem rightConj_inl_mul_mcBeta (p m : ℕ) [Fact p.Prime]
    (x : Multiplicative (MaximalClassAbelian p m)) :
    rightConj (SemidirectProduct.inl x : MaximalClassPGroup p m) (mcBeta p m) =
      SemidirectProduct.inl (mcShiftAut p m x) := by
  rw [rightConj_def, mcBeta_def, ← SemidirectProduct.inr.map_inv,
    ← SemidirectProduct.inl_aut_inv, mcAction_ofAdd_one_inv]
theorem rightConj_inl_mcBeta (p m : ℕ) [Fact p.Prime] (a : MaximalClassAbelian p m) :
    rightConj (SemidirectProduct.inl (Multiplicative.ofAdd a) : MaximalClassPGroup p m)
      (mcBeta p m) = SemidirectProduct.inl (Multiplicative.ofAdd (mcShiftHom p m a)) := by simp
theorem invCommutator_inl_mcBeta (p m : ℕ) [Fact p.Prime] (a : MaximalClassAbelian p m) :
    invCommutator (SemidirectProduct.inl (Multiplicative.ofAdd a) : MaximalClassPGroup p m)
      (mcBeta p m) = SemidirectProduct.inl (Multiplicative.ofAdd (mcShiftHom p m a - a)) := by
  rw [invCommutator_eq_mul_rightConj, rightConj_inl_mcBeta, ← map_inv, ← map_mul,
    ← ofAdd_neg, ← ofAdd_add, neg_add_eq_sub]

/-- Abelian normal maximal subgroup $A = \langle s_1, \dots, s_{p-1} \rangle$. -/
def mcMaximalAbelian (p m : ℕ) [Fact p.Prime] : Subgroup (MaximalClassPGroup p m) :=
  (SemidirectProduct.inl :
    Multiplicative (MaximalClassAbelian p m) →* MaximalClassPGroup p m).range
theorem mcMaximalAbelian_def (p m : ℕ) [Fact p.Prime] : mcMaximalAbelian p m =
    (SemidirectProduct.inl :
      Multiplicative (MaximalClassAbelian p m) →* MaximalClassPGroup p m).range := by rfl
@[simp, grind =] theorem mem_mcMaximalAbelian {p m : ℕ} [Fact p.Prime]
    {x : MaximalClassPGroup p m} : x ∈ mcMaximalAbelian p m ↔ x.right = 1 := by
  rw [mcMaximalAbelian_def, SemidirectProduct.range_inl_eq_ker_rightHom, MonoidHom.mem_ker,
    SemidirectProduct.rightHom_eq_right]
theorem mcMaximalAbelian_normal (p m : ℕ) [Fact p.Prime] : (mcMaximalAbelian p m).Normal :=
  (mcMaximalAbelian_def p m ▸ SemidirectProduct.range_inl_eq_ker_rightHom) ▸
    MonoidHom.normal_ker _
theorem isMulCommutative_mcMaximalAbelian (p m : ℕ) [Fact p.Prime] :
    IsMulCommutative ↥(mcMaximalAbelian p m) := ⟨⟨fun ⟨_, hx⟩ ⟨_, hy⟩ ↦ Subtype.ext <| by
  obtain ⟨ax, rfl⟩ := mcMaximalAbelian_def p m ▸ hx
  obtain ⟨ay, rfl⟩ := mcMaximalAbelian_def p m ▸ hy
  simp only [Subgroup.coe_mul, ← map_mul, mul_comm ax ay]⟩⟩
theorem mcGenS_mem_mcMaximalAbelian (p m : ℕ) [Fact p.Prime] (i : Fin (p - 1)) :
    mcGenS p m i ∈ mcMaximalAbelian p m := by simp [mcGenS_def]
theorem mcSeq_mem_mcMaximalAbelian (p m : ℕ) [Fact p.Prime] :
    ∀ k : ℕ, mcSeq p m k ∈ mcMaximalAbelian p m
  | 0 => by simp
  | 1 => by rw [mcSeq_one]; exact mcGenS_mem_mcMaximalAbelian p m _
  | k + 2 => by
    obtain ⟨a, ha⟩ := mcMaximalAbelian_def p m ▸ mcSeq_mem_mcMaximalAbelian p m (k + 1)
    rw [mcSeq_succ_of_pos p m (by omega), ← ha, ← ofAdd_toAdd a, invCommutator_inl_mcBeta]
    exact mem_mcMaximalAbelian.mpr rfl
theorem mcBeta_notMem_mcMaximalAbelian (p m : ℕ) [Fact p.Prime] :
    mcBeta p m ∉ mcMaximalAbelian p m := fun h ↦ one_ne_zero
  (congrArg Multiplicative.toAdd (mem_mcMaximalAbelian.mp h) : (1 : ZMod p) = 0)
/-- `mcMaximalAbelian p m` equals `Subgroup.closure (Set.range (mcGenS p m))`. -/
theorem mcMaximalAbelian_eq_closure (p m : ℕ) [Fact p.Prime] :
    mcMaximalAbelian p m = Subgroup.closure (Set.range (mcGenS p m)) := by
  refine le_antisymm ?_ ((Subgroup.closure_le _).mpr <| Set.range_subset_iff.mpr <|
    mcGenS_mem_mcMaximalAbelian p m)
  rintro _ ⟨u, rfl⟩
  have ha : u.toAdd = ∑ i : Fin (p - 1),
      (u.toAdd i).val • Pi.single i (1 : ZMod (p ^ mcAbelianExp p m i)) := by
    ext j; rw [Finset.sum_apply, Finset.sum_eq_single j (fun _ _ h ↦ by simp [h.symm]) (by simp)]
    simp [nsmul_eq_mul]
  have hin : ∀ (s : Finset (Fin (p - 1))),
      (SemidirectProduct.inl (Multiplicative.ofAdd
        (∑ i ∈ s, (u.toAdd i).val • Pi.single i 1)) : MaximalClassPGroup p m) ∈
        Subgroup.closure (Set.range (mcGenS p m)) := by
    intro s; classical induction s using Finset.induction with
    | empty => simp
    | @insert i s hi ih =>
      rw [Finset.sum_insert hi, ofAdd_add, map_mul, ofAdd_nsmul, map_pow, ← mcGenS_def]
      exact mul_mem (pow_mem (Subgroup.subset_closure (Set.mem_range_self i)) _) ih
  rw [← ofAdd_toAdd u, ha]; exact hin Finset.univ
/-- The index of `mcMaximalAbelian p m` in `MaximalClassPGroup p m` is $p$. -/
theorem index_mcMaximalAbelian (p m : ℕ) [Fact p.Prime] : (mcMaximalAbelian p m).index = p := by
  let π := SemidirectProduct.rightHom (N := Multiplicative (MaximalClassAbelian p m))
    (G := Multiplicative (ZMod p)) (φ := mcAction p m)
  have _ : π.ker.Normal := MonoidHom.normal_ker _
  rw [show mcMaximalAbelian p m = π.ker from
      mcMaximalAbelian_def p m ▸ SemidirectProduct.range_inl_eq_ker_rightHom,
    Subgroup.index_eq_card, Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective π
      SemidirectProduct.rightHom_surjective).toEquiv,
    Nat.card_congr Multiplicative.toAdd, Nat.card_eq_fintype_card, ZMod.card]
/-- The cardinality of `mcMaximalAbelian p m` is $p^{m - 1}$. -/
theorem natCard_mcMaximalAbelian (p m : ℕ) [Fact p.Prime] (hm : 3 ≤ m) :
    Nat.card ↥(mcMaximalAbelian p m) = p ^ (m - 1) := by
  have hcard := (mcMaximalAbelian p m).card_mul_index
  rw [index_mcMaximalAbelian, natCard_maximalClassPGroup p m hm] at hcard
  rw [← mul_left_inj' (Fact.out : p.Prime).ne_zero, hcard, ← pow_succ,
    Nat.sub_add_cancel (by omega)]

/-- The order of `mcGenS p m i` is $p^{e_i}$. -/
theorem orderOf_mcGenS (p m : ℕ) [Fact p.Prime] (i : Fin (p - 1)) :
    orderOf (mcGenS p m i) = p ^ mcAbelianExp p m i := by
  rw [mcGenS_def, orderOf_injective _ SemidirectProduct.inl_injective,
    orderOf_ofAdd_eq_addOrderOf]
  change addOrderOf ((AddMonoidHom.single (fun j ↦ ZMod (p ^ mcAbelianExp p m j)) i) 1) = _
  rw [addOrderOf_injective (AddMonoidHom.single (fun j ↦ ZMod (p ^ mcAbelianExp p m j)) i)
      (fun _ _ h ↦ by simpa using congrFun h i) 1, ZMod.addOrderOf_one]
theorem orderOf_mcGenS_lt_mcRank {p m : ℕ} [Fact p.Prime] {i : Fin (p - 1)}
    (hi : i.1 < mcRank p m) : orderOf (mcGenS p m i) = p ^ mcExpBase p m :=
  (orderOf_mcGenS p m i).trans (congrArg (p ^ ·) (mcAbelianExp_lt_mcRank hi))
theorem orderOf_mcGenS_ge_mcRank {p m : ℕ} [Fact p.Prime] {i : Fin (p - 1)}
    (hi : mcRank p m ≤ i.1) : orderOf (mcGenS p m i) = p ^ (mcExpBase p m - 1) :=
  (orderOf_mcGenS p m i).trans (congrArg (p ^ ·) (mcAbelianExp_ge_mcRank hi))
theorem orderOf_mcBeta (p m : ℕ) [Fact p.Prime] : orderOf (mcBeta p m) = p := by
  rw [mcBeta_def, orderOf_injective _ SemidirectProduct.inr_injective,
    orderOf_ofAdd_eq_addOrderOf, ZMod.addOrderOf_one]
theorem commute_mcGenS (p m : ℕ) [Fact p.Prime] (i j : Fin (p - 1)) :
    Commute (mcGenS p m i) (mcGenS p m j) :=
  congrArg Subtype.val ((isMulCommutative_mcMaximalAbelian p m).is_comm.comm
    ⟨_, mcGenS_mem_mcMaximalAbelian p m i⟩ ⟨_, mcGenS_mem_mcMaximalAbelian p m j⟩)
theorem commute_mcSeq (p m : ℕ) [Fact p.Prime] (k l : ℕ) :
    Commute (mcSeq p m k) (mcSeq p m l) :=
  congrArg Subtype.val ((isMulCommutative_mcMaximalAbelian p m).is_comm.comm
    ⟨_, mcSeq_mem_mcMaximalAbelian p m k⟩ ⟨_, mcSeq_mem_mcMaximalAbelian p m l⟩)
theorem invCommutator_mcGenS_mcGenS (p m : ℕ) [Fact p.Prime] (i j : Fin (p - 1)) :
    invCommutator (mcGenS p m i) (mcGenS p m j) = 1 :=
  invCommutator_eq_one_iff_commute.mpr (commute_mcGenS p m i j)
/-- Commutator relation $[s_k, \beta] = s_{k+1}$ for $1 \le k \le p - 2$ (0-based). -/
theorem invCommutator_mcGenS_mcBeta_lt (p m : ℕ) [Fact p.Prime] {i : Fin (p - 1)}
    (hi : i.1 + 1 < p - 1) :
    invCommutator (mcGenS p m i) (mcBeta p m) = mcGenS p m ⟨i.1 + 1, hi⟩ := by
  rw [mcGenS_def, invCommutator_inl_mcBeta, mcShiftHom_single_lt hi, add_sub_cancel_left,
    mcGenS_def]
/-- Commutator relation $[s_{p-1}, \beta] = \prod_{i=1}^{p-1} s_i^{-\binom{p}{i}}$. -/
theorem invCommutator_mcGenS_last_mcBeta (p m : ℕ) [Fact p.Prime] :
    invCommutator (mcGenS p m ⟨p - 2, by have := (Fact.out : p.Prime).two_le; omega⟩)
      (mcBeta p m) = (List.ofFn fun i : Fin (p - 1) ↦
        (mcGenS p m i) ^ (-(Nat.choose p (i.1 + 1) : ℤ))).prod := by
  rw [mcGenS_def, invCommutator_inl_mcBeta, mcShiftHom_single_last, sub_sub_cancel_left,
    ← Finset.sum_neg_distrib, ofAdd_sum]
  simp_rw [← neg_smul, ofAdd_zsmul, ← Fin.prod_ofFn, map_list_prod, List.map_ofFn]
  congr 1; exact congrArg List.ofFn (funext fun i ↦ by simp [mcGenS_def])
theorem mcSeq_add_one_eq_mcGenS (p m : ℕ) [Fact p.Prime] (i : Fin (p - 1)) :
    mcSeq p m (i.1 + 1) = mcGenS p m i := by
  obtain ⟨k, hk⟩ := i; induction k with | zero => exact mcSeq_one p m | succ k ih =>
    rw [mcSeq_succ_of_pos p m (Nat.succ_pos k), ih (Nat.lt_of_succ_lt hk),
      invCommutator_mcGenS_mcBeta_lt p m hk]
/-- Explicit formula for $s_p = [s_{p-1}, \beta]$. -/
theorem mcSeq_prime (p m : ℕ) [Fact p.Prime] :
    mcSeq p m p = (List.ofFn fun i : Fin (p - 1) ↦
        (mcGenS p m i) ^ (-(Nat.choose p (i.1 + 1) : ℤ))).prod := by
  rw [show mcSeq p m p = mcSeq p m ((p - 2 + 1) + 1) from
      congrArg (mcSeq p m) (by have := prime_two_le (p := p); omega),
    mcSeq_succ_of_pos p m (Nat.succ_pos _),
    mcSeq_add_one_eq_mcGenS p m ⟨p - 2, prime_sub_two_lt⟩, invCommutator_mcGenS_last_mcBeta]
/-- Explicit formula $s_{p+1} = [s_p, \beta] = \prod_{i=1}^{p-1} s_{i+1}^{-\binom{p}{i}}$. -/
theorem mcSeq_prime_add_one (p m : ℕ) [Fact p.Prime] :
    mcSeq p m (p + 1) = (List.ofFn fun i : Fin (p - 1) ↦
      (mcSeq p m (i.1 + 2)) ^ (-(Nat.choose p (i.1 + 1) : ℤ))).prod := by
  rw [mcSeq_succ_of_pos p m (Fact.out : p.Prime).one_le, mcSeq_prime]
  let f : Multiplicative (MaximalClassAbelian p m) →* MaximalClassPGroup p m :=
    { toFun := fun x ↦ invCommutator (SemidirectProduct.inl x) (mcBeta p m), map_one' := by simp
      map_mul' := fun x y ↦ by
        rw [← ofAdd_toAdd x, ← ofAdd_toAdd y, ← ofAdd_add, invCommutator_inl_mcBeta,
          map_add, add_sub_add_comm, ofAdd_add, map_mul, invCommutator_inl_mcBeta,
          invCommutator_inl_mcBeta] }
  have hprod : (List.ofFn fun i : Fin (p - 1) ↦
      (mcGenS p m i) ^ (-(Nat.choose p (i.1 + 1) : ℤ))).prod = SemidirectProduct.inl
      (List.ofFn fun i : Fin (p - 1) ↦ (Multiplicative.ofAdd (Pi.single i 1)) ^
        (-(Nat.choose p (i.1 + 1) : ℤ))).prod := by
    rw [map_list_prod, List.map_ofFn]; congr 1
    exact congrArg List.ofFn (funext fun i ↦ by simp [mcGenS_def])
  rw [hprod]; change f _ = _; rw [map_list_prod, List.map_ofFn]; congr 1
  refine congrArg List.ofFn (funext fun i ↦ ?_)
  dsimp only [Function.comp_def]; rw [map_zpow]; congr 1
  change invCommutator (mcGenS p m i) (mcBeta p m) = _
  rw [← mcSeq_add_one_eq_mcGenS, ← mcSeq_succ_of_pos p m (Nat.succ_pos _)]
theorem rightConj_mcSeq_mcBeta (p m : ℕ) [Fact p.Prime] {k : ℕ} (hk : 1 ≤ k) :
    rightConj (mcSeq p m k) (mcBeta p m) = mcSeq p m k * mcSeq p m (k + 1) := by
  rw [mcSeq_succ_of_pos p m hk, rightConj_eq_mul_invCommutator]

/-- $P$ is generated by $s_1$ and $\beta$. -/
theorem closure_mcGenS_zero_mcBeta (p m : ℕ) [Fact p.Prime] :
    Subgroup.closure {mcGenS p m ⟨0, Nat.sub_pos_of_lt (Fact.out : p.Prime).one_lt⟩, mcBeta p m} =
      ⊤ := by
  let H := Subgroup.closure ({mcGenS p m ⟨0, prime_sub_one_pos⟩, mcBeta p m} :
    Set (MaximalClassPGroup p m))
  have hs0 : mcGenS p m ⟨0, prime_sub_one_pos⟩ ∈ H := Subgroup.subset_closure (by simp)
  have hβ : mcBeta p m ∈ H := Subgroup.subset_closure (by simp)
  have hs_all : ∀ i : Fin (p - 1), mcGenS p m i ∈ H := fun ⟨k, hk⟩ ↦ by
    induction k with | zero => exact hs0 | succ k ih =>
      have hp := ih (Nat.lt_of_succ_lt hk)
      rw [← invCommutator_mcGenS_mcBeta_lt p m (i := ⟨k, Nat.lt_of_succ_lt hk⟩) hk,
        invCommutator_def]
      exact mul_mem (mul_mem (mul_mem (inv_mem hp) (inv_mem hβ)) hp) hβ
  have hA : mcMaximalAbelian p m ≤ H :=
    mcMaximalAbelian_eq_closure p m ▸ (Subgroup.closure_le _).mpr (Set.range_subset_iff.mpr hs_all)
  rw [eq_top_iff]; refine fun x _ ↦ SemidirectProduct.inl_left_mul_inr_right x ▸
    mul_mem (hA (by simp)) ?_
  change SemidirectProduct.inr x.right ∈ H
  rw [← ofAdd_toAdd x.right, show Multiplicative.ofAdd x.right.toAdd =
      (Multiplicative.ofAdd (1 : ZMod p)) ^ x.right.toAdd.val by
    rw [← ofAdd_nsmul, nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val], map_pow, ← mcBeta_def]
  exact Subgroup.pow_mem H hβ _

private lemma semidirectProduct_pow_eq {N G : Type*} [CommGroup N] [Group G] {φ : G →* MulAut N}
    (n : N) (g : G) (k : ℕ) :
    (⟨n, g⟩ : N ⋊[φ] G) ^ k = ⟨∏ i ∈ Finset.range k, φ (g ^ i) n, g ^ k⟩ := by
  induction k with | zero => simp | succ k ih =>
    rw [pow_succ, ih, SemidirectProduct.mul_def]; simp [Finset.prod_range_succ, pow_succ]

/-- Every element $x \in P \setminus A$ has order $p$. -/
theorem orderOf_eq_prime_of_notMem_mcMaximalAbelian {p m : ℕ} [Fact p.Prime]
    {x : MaximalClassPGroup p m} (hx : x ∉ mcMaximalAbelian p m) : orderOf x = p := by
  have hx1 : x ≠ 1 := fun h ↦ hx (h ▸ one_mem _)
  let t : ZMod p := x.right.toAdd
  have ht0 : t ≠ 0 := fun h ↦ mem_mcMaximalAbelian.not.mp hx (by
    rw [← ofAdd_toAdd x.right]; change Multiplicative.ofAdd t = 1; rw [h, ofAdd_zero])
  have hpow_right : x.right ^ p = 1 := by
    rw [← ofAdd_toAdd x.right, ← ofAdd_nsmul, nsmul_eq_mul, ZMod.natCast_self, zero_mul,
      ofAdd_zero]
  have hpow_left : (∏ i ∈ Finset.range p, mcAction p m (x.right ^ i) x.left) = 1 := by
    have hterm : ∀ i : ℕ, mcAction p m (x.right ^ i) x.left = Multiplicative.ofAdd
        ((mcShiftHom p m)^[(-((i : ZMod p) * t)).val] x.left.toAdd) := fun i ↦ by
      have hact : x.right ^ i = Multiplicative.ofAdd ((i : ZMod p) * t) := by
        change (Multiplicative.ofAdd t) ^ i = _; rw [← ofAdd_nsmul, nsmul_eq_mul]
      have hneg := mcShiftAut_inv_pow_neg (p := p) (m := m) (-((i : ZMod p) * t))
      rw [neg_neg] at hneg; rw [hact, mcAction_apply, toAdd_ofAdd, hneg, mcShiftAut_pow_apply]
    simp_rw [hterm, ← ofAdd_sum, ← Fin.sum_univ_eq_sum_range]
    let eFin : Fin p ≃ ZMod p :=
      { toFun := fun j ↦ (j : ZMod p), invFun := fun z ↦ ⟨z.val, ZMod.val_lt z⟩
        left_inv := fun j ↦ by simp [Nat.mod_eq_of_lt j.2], right_inv := fun z ↦ by simp }
    let ePerm : Fin p ≃ ZMod p := eFin.trans (Equiv.ofBijective _
      ((Equiv.neg (ZMod p)).bijective.comp (Equiv.mulRight₀ t ht0).bijective))
    change Multiplicative.ofAdd (∑ i : Fin p, (mcShiftHom p m)^[(ePerm i).val] x.left.toAdd) = 1
    rw [Equiv.sum_comp ePerm (fun z : ZMod p ↦ (mcShiftHom p m)^[z.val] x.left.toAdd)]
    change Multiplicative.ofAdd
      (∑ z : ZMod p, (mcShiftHom p m)^[(eFin.symm z).1] x.left.toAdd) = 1
    rw [Equiv.sum_comp eFin.symm (fun k : Fin p ↦ (mcShiftHom p m)^[k.1] x.left.toAdd),
      Fin.sum_univ_eq_sum_range (fun k ↦ (mcShiftHom p m)^[k] x.left.toAdd),
      sum_range_iterate_mcShiftHom, ofAdd_zero]
  have hxp : x ^ p = 1 := by
    rw [show x = ⟨x.left, x.right⟩ from rfl, semidirectProduct_pow_eq, hpow_left, hpow_right]; rfl
  exact (Nat.Prime.eq_one_or_self_of_dvd Fact.out _ (orderOf_dvd_of_pow_eq_one hxp)).resolve_left
    (mt orderOf_eq_one_iff.mp hx1)

/-- For an odd prime $p$ and $m \ge 3$, `MaximalClassPGroup p m` is nonabelian. -/
theorem not_isMulCommutative_maximalClassPGroup {p m : ℕ} [Fact p.Prime]
    (hp_odd : Odd p) (hm : 3 ≤ m) : ¬ IsMulCommutative (MaximalClassPGroup p m) := by
  have hp3 : 3 ≤ p :=
    (eq_or_lt_of_le prime_two_le).elim (fun h2 ↦ absurd (h2 ▸ hp_odd) (by decide)) id
  intro hcomm
  have h1 : invCommutator (mcGenS p m ⟨0, prime_sub_one_pos⟩) (mcBeta p m) = 1 :=
    invCommutator_eq_one_iff_commute.mpr (hcomm.is_comm.comm _ _)
  rw [invCommutator_mcGenS_mcBeta_lt p m (i := ⟨0, prime_sub_one_pos⟩)
    (show (0 : ℕ) + 1 < p - 1 by omega)] at h1
  have hord := orderOf_mcGenS p m ⟨1, by omega⟩; rw [h1, orderOf_one] at hord
  have hpge := Nat.le_self_pow (Nat.ne_of_gt (one_le_mcAbelianExp_one hp3 hm)) p; omega
end MaximalClassPGroupSection

/-! ### 4. Hughes subgroup and automorphism builders -/

section HughesAndAut
/-- Hughes subgroup $H_p(G)$ generated by all elements of order $\ne p$. -/
def hughesSubgroup (p : ℕ) (G : Type*) [Group G] : Subgroup G :=
  Subgroup.closure {g : G | orderOf g ≠ p}
theorem hughesSubgroup_def (p : ℕ) (G : Type*) [Group G] :
    hughesSubgroup p G = Subgroup.closure {g : G | orderOf g ≠ p} := by rfl
theorem mem_hughesSubgroup_of_orderOf_ne {p : ℕ} {G : Type*} [Group G] {g : G}
    (hg : orderOf g ≠ p) : g ∈ hughesSubgroup p G := Subgroup.subset_closure hg
theorem hughesSubgroup_le_mcMaximalAbelian (p m : ℕ) [Fact p.Prime] :
    hughesSubgroup p (MaximalClassPGroup p m) ≤ mcMaximalAbelian p m := by
  rw [hughesSubgroup_def, Subgroup.closure_le]
  exact fun _ hg ↦ by_contra fun hnot ↦ hg (orderOf_eq_prime_of_notMem_mcMaximalAbelian hnot)
/-- When `2 ≤ mcExpBase p m` (i.e., $e \ge 2$), `hughesSubgroup = mcMaximalAbelian p m`. -/
theorem hughesSubgroup_eq_mcMaximalAbelian_of_two_le_mcExpBase {p m : ℕ} [Fact p.Prime]
    (he : 2 ≤ mcExpBase p m) :
    hughesSubgroup p (MaximalClassPGroup p m) = mcMaximalAbelian p m := by
  refine le_antisymm (hughesSubgroup_le_mcMaximalAbelian p m) ?_
  rw [mcMaximalAbelian_eq_closure, Subgroup.closure_le]; rintro _ ⟨i, rfl⟩
  let s0 := mcGenS p m ⟨0, prime_sub_one_pos⟩
  have h0lt : (⟨0, prime_sub_one_pos⟩ : Fin (p - 1)).1 < mcRank p m :=
    Nat.lt_of_lt_of_le Nat.zero_lt_one (one_le_mcRank p m)
  have hlt_pow : p < p ^ mcExpBase p m := lt_of_lt_of_le
    (by have := prime_two_le (p := p); rw [sq]; nlinarith)
    (Nat.pow_le_pow_right (Fact.out : p.Prime).pos he)
  have hs0_mem : s0 ∈ hughesSubgroup p (MaximalClassPGroup p m) :=
    mem_hughesSubgroup_of_orderOf_ne
      (by rw [orderOf_mcGenS_lt_mcRank h0lt]; exact ne_of_gt hlt_pow)
  by_cases hi : i.1 = 0
  · exact congrArg (mcGenS p m) (Fin.ext hi : i = ⟨0, prime_sub_one_pos⟩) ▸ hs0_mem
  · have hpow_p : (s0 * mcGenS p m i) ^ p ≠ 1 := fun hmul ↦ by
      have hne : i ≠ ⟨0, prime_sub_one_pos⟩ := fun h ↦ hi (congrArg Fin.val h)
      have hzero := congrArg (fun z : MaximalClassPGroup p m ↦
        z.left.toAdd ⟨0, prime_sub_one_pos⟩) hmul
      dsimp only [s0] at hzero
      rw [mcGenS_def, mcGenS_def, ← map_mul, ← ofAdd_add, ← map_pow, ← ofAdd_nsmul,
        SemidirectProduct.left_inl, toAdd_ofAdd, Pi.smul_apply, Pi.add_apply, nsmul_eq_mul,
        Pi.single_eq_same, Pi.single_eq_of_ne hne.symm, add_zero, mul_one,
        SemidirectProduct.one_left, toAdd_one, Pi.zero_apply, ZMod.natCast_eq_zero_iff,
        mcAbelianExp_lt_mcRank h0lt] at hzero
      exact absurd (Nat.le_of_dvd (Fact.out : p.Prime).pos hzero) (not_le_of_gt hlt_pow)
    rw [← inv_mul_cancel_left s0 (mcGenS p m i)]
    exact mul_mem (inv_mem hs0_mem) (mem_hughesSubgroup_of_orderOf_ne
      fun h ↦ hpow_p (orderOf_dvd_iff_pow_eq_one.mp h.dvd))
/-- When `mcExpBase p m = 1`, `hughesSubgroup p (MaximalClassPGroup p m) = ⊥`. -/
theorem hughesSubgroup_eq_bot_of_mcExpBase_eq_one {p m : ℕ} [Fact p.Prime]
    (he : mcExpBase p m = 1) : hughesSubgroup p (MaximalClassPGroup p m) = ⊥ := by
  rw [hughesSubgroup_def, eq_bot_iff, Subgroup.closure_le]
  intro g hg; rw [Set.mem_ofPred_eq] at hg; rw [SetLike.mem_coe, Subgroup.mem_bot]; by_contra hg1
  obtain ⟨u, rfl⟩ := mcMaximalAbelian_def p m ▸
    by_contra fun hnot ↦ hg (orderOf_eq_prime_of_notMem_mcMaximalAbelian hnot)
  have hp_pow : (SemidirectProduct.inl u : MaximalClassPGroup p m) ^ p = 1 := by
    rw [← map_pow, ← ofAdd_toAdd u, ← ofAdd_nsmul, show p • u.toAdd = 0 from funext fun i ↦ by
      have hdvd : p ^ mcAbelianExp p m i ∣ p := (pow_dvd_pow p (show mcAbelianExp p m i ≤ 1 by
        simp only [mcAbelianExp_apply, he]; split_ifs <;> omega)).trans (by simp)
      rw [← ZMod.natCast_eq_zero_iff] at hdvd; simp [nsmul_eq_mul, mul_eq_zero_of_left hdvd],
      ofAdd_zero, map_one]
  rcases (Fact.out : p.Prime).eq_one_or_self_of_dvd _ (orderOf_dvd_of_pow_eq_one hp_pow) with
    h1 | hp <;> [exact hg1 (orderOf_eq_one_iff.mp h1); exact hg hp]

/-- Promote an involutive additive endomorphism of `MaximalClassAbelian p m` to an `AddEquiv`. -/
def mcAddEquivOfInvolutive {p m : ℕ}
    (f : MaximalClassAbelian p m →+ MaximalClassAbelian p m) (hf : ∀ a, f (f a) = a) :
    MaximalClassAbelian p m ≃+ MaximalClassAbelian p m :=
  ⟨⟨f, f, hf, hf⟩, f.map_add⟩
/-- Construct an automorphism of `MaximalClassPGroup p m` from an equivariant pair `(fA, fZ)`. -/
def mcMulAutOfEquiv {p m : ℕ} [Fact p.Prime]
    (fA : MaximalClassAbelian p m ≃+ MaximalClassAbelian p m)
    (fZ : Multiplicative (ZMod p) ≃* Multiplicative (ZMod p))
    (heq : ∀ (g : Multiplicative (ZMod p)) (x : Multiplicative (MaximalClassAbelian p m)),
      fA.toMultiplicative (mcAction p m g x) = mcAction p m (fZ g) (fA.toMultiplicative x)) :
    MulAut (MaximalClassPGroup p m) :=
  SemidirectProduct.congr fA.toMultiplicative fZ fun g ↦ MulEquiv.ext fun x ↦ heq g x
section AutLemmas
variable {p m : ℕ} [Fact p.Prime] (fA : MaximalClassAbelian p m ≃+ MaximalClassAbelian p m)
  (fZ : Multiplicative (ZMod p) ≃* Multiplicative (ZMod p))
  (heq : ∀ g x, fA.toMultiplicative (mcAction p m g x) =
    mcAction p m (fZ g) (fA.toMultiplicative x))
@[simp] theorem mcMulAutOfEquiv_apply_inl (a : MaximalClassAbelian p m) :
    mcMulAutOfEquiv fA fZ heq (SemidirectProduct.inl (Multiplicative.ofAdd a)) =
      SemidirectProduct.inl (Multiplicative.ofAdd (fA a)) := by ext <;> simp [mcMulAutOfEquiv]
@[simp] theorem mcMulAutOfEquiv_apply_inr (g : Multiplicative (ZMod p)) :
    mcMulAutOfEquiv fA fZ heq (SemidirectProduct.inr g) = SemidirectProduct.inr (fZ g) := by
  ext <;> simp [mcMulAutOfEquiv]
end AutLemmas
private lemma iterate_addHom_comm {A : Type*} [AddGroup A] (f g₁ g₂ : A →+ A)
    (h : ∀ a, f (g₁ a) = g₂ (f a)) (k : ℕ) (a : A) : f (g₁^[k] a) = g₂^[k] (f a) := by
  induction k with | zero => rfl | succ k ih => simp [Function.iterate_succ_apply', h, ih]
/-- Build an automorphism of `MaximalClassPGroup p m` fixing `mcBeta` from an `AddEquiv` `fA`
commuting with `mcShiftHom p m`. -/
def mcMulAutIdRight {p m : ℕ} [Fact p.Prime]
    (fA : MaximalClassAbelian p m ≃+ MaximalClassAbelian p m)
    (hcomm : ∀ a, fA (mcShiftHom p m a) = mcShiftHom p m (fA a)) :
    MulAut (MaximalClassPGroup p m) :=
  mcMulAutOfEquiv fA (MulEquiv.refl _) fun g x ↦ by
    have hinv : ∀ a, fA (mcShiftInvHom p m a) = mcShiftInvHom p m (fA a) := fun a ↦ by
      conv_lhs => rw [← mcShiftInvHom_mcShiftHom p m (fA _), ← hcomm, mcShiftHom_mcShiftInvHom]
    change Multiplicative.ofAdd (fA (mcAction p m g x).toAdd) =
      mcAction p m g (Multiplicative.ofAdd (fA x.toAdd))
    rw [mcAction_apply, mcShiftAut_inv_pow_apply, toAdd_ofAdd, mcShiftAut_inv_pow_apply,
      toAdd_ofAdd]
    exact congrArg Multiplicative.ofAdd
      (iterate_addHom_comm fA.toAddMonoidHom _ _ hinv g.toAdd.val x.toAdd)
section IdRightLemmas
variable {p m : ℕ} [Fact p.Prime] (fA : MaximalClassAbelian p m ≃+ MaximalClassAbelian p m)
  (hcomm : ∀ a, fA (mcShiftHom p m a) = mcShiftHom p m (fA a))
@[simp] theorem mcMulAutIdRight_apply_inl (a : MaximalClassAbelian p m) :
    mcMulAutIdRight fA hcomm (SemidirectProduct.inl (Multiplicative.ofAdd a)) =
      SemidirectProduct.inl (Multiplicative.ofAdd (fA a)) := mcMulAutOfEquiv_apply_inl fA _ _ a
@[simp] theorem mcMulAutIdRight_apply_mcGenS (i : Fin (p - 1)) :
    mcMulAutIdRight fA hcomm (mcGenS p m i) =
      SemidirectProduct.inl (Multiplicative.ofAdd (fA (Pi.single i 1))) :=
  mcMulAutIdRight_apply_inl fA hcomm (Pi.single i 1)
@[simp] theorem mcMulAutIdRight_apply_mcBeta :
    mcMulAutIdRight fA hcomm (mcBeta p m) = mcBeta p m :=
  (mcMulAutOfEquiv_apply_inr fA _ _ _).trans (by simp [mcBeta_def])
end IdRightLemmas
/-- Build an automorphism of `MaximalClassPGroup p m` sending `mcBeta ↦ mcBeta⁻¹` from an
`AddEquiv` `fA` satisfying `mcShiftHom (fA (mcShiftHom a)) = fA a`. -/
def mcMulAutInvRight {p m : ℕ} [Fact p.Prime]
    (fA : MaximalClassAbelian p m ≃+ MaximalClassAbelian p m)
    (hconj : ∀ a, mcShiftHom p m (fA (mcShiftHom p m a)) = fA a) :
    MulAut (MaximalClassPGroup p m) :=
  mcMulAutOfEquiv fA (MulEquiv.inv _) fun g x ↦ by
    have hswap : ∀ a, fA (mcShiftInvHom p m a) = mcShiftHom p m (fA a) := fun a ↦ by
      rw [← hconj (mcShiftInvHom p m a), mcShiftHom_mcShiftInvHom]
    change Multiplicative.ofAdd (fA (mcAction p m g x).toAdd) =
      mcAction p m ((MulEquiv.inv _) g) (Multiplicative.ofAdd (fA x.toAdd))
    have hg_inv : ((MulEquiv.inv (Multiplicative (ZMod p))) g).toAdd = -g.toAdd := rfl
    rw [mcAction_apply, mcAction_apply, hg_inv, mcShiftAut_inv_pow_apply, toAdd_ofAdd,
      mcShiftAut_inv_pow_neg, mcShiftAut_pow_apply, toAdd_ofAdd]
    exact congrArg Multiplicative.ofAdd
      (iterate_addHom_comm fA.toAddMonoidHom _ _ hswap g.toAdd.val x.toAdd)
section InvRightLemmas
variable {p m : ℕ} [Fact p.Prime] (fA : MaximalClassAbelian p m ≃+ MaximalClassAbelian p m)
  (hconj : ∀ a, mcShiftHom p m (fA (mcShiftHom p m a)) = fA a)
@[simp] theorem mcMulAutInvRight_apply_inl (a : MaximalClassAbelian p m) :
    mcMulAutInvRight fA hconj (SemidirectProduct.inl (Multiplicative.ofAdd a)) =
      SemidirectProduct.inl (Multiplicative.ofAdd (fA a)) := mcMulAutOfEquiv_apply_inl fA _ _ a
@[simp] theorem mcMulAutInvRight_apply_mcGenS (i : Fin (p - 1)) :
    mcMulAutInvRight fA hconj (mcGenS p m i) =
      SemidirectProduct.inl (Multiplicative.ofAdd (fA (Pi.single i 1))) :=
  mcMulAutInvRight_apply_inl fA hconj (Pi.single i 1)
@[simp] theorem mcMulAutInvRight_apply_mcBeta :
    mcMulAutInvRight fA hconj (mcBeta p m) = (mcBeta p m)⁻¹ :=
  (mcMulAutOfEquiv_apply_inr fA _ _ _).trans (by simp [mcBeta_def])
end InvRightLemmas
end HughesAndAut

end Papers.arxiv_2407_10388
