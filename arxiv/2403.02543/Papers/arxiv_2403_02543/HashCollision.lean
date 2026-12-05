module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Scott Aaronson, Sabee Grewal, Vishnu Iyer,
   Simon C. Marshall, Ronak Ramachandran, "PDQMA = DQMA = NEXP: QMA With Hidden Variables and
   Non-collapsing Measurements", arXiv:2403.02543, https://arxiv.org/abs/2403.02543. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Data.BitString.Basic
public import CslibFrontier.Foundations.Data.Finset.Density
public import CslibFrontier.Probability.KWiseIndependent
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2403_02543.Defs

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Rat.Cast.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Unique-Collision Counterexample for Pairwise Independence and Sharp 3-Wise Independent Repair

This module formalizes Fact `fact:one-collision` (`main.tex:585–589`):

1. **Counterexample to the literal pairwise-independent statement** (`fact_one_collision_disproof`):
   for `ℓ = 3`, `R = ZMod 11`, `S ⊆ {0, 1}^3` of size `5` (satisfying
   `2 |S| - 4 = 6 ≤ 11 ≤ 12 = 3 |S| - 3`), and the pairwise independent affine hash family
   `h (a, b) x = a * x + b` over `ZMod 11`, every fixed `x ∈ S` has exact unique-collision
   probability `0 < 1 / 6` (every nonzero `a` gives `0` collisions; `a = 0` gives `4` collisions).
2. **Sharp 3-wise independent repair** (`fact_one_collision_threeWise`): assuming `3`-wise
   independence (`Cslib.Probability.IsKWiseIndependentHash 3 h`), Bonferroni inclusion-exclusion
   yields the exact lower bound `((|S| - 1) / |R|) * (1 - (|S| - 2) / |R|) ≥ 1 / 6`.
3. **Per-pair unique-collision lower bound** (`unique_pair_collision_threeWise`): for any
   `y ≠ z ∈ S` and `2 |S| - 4 ≤ |R| ≤ 4 |S| - 4`, `y` and `z` form an isolated 2-element hash
   bucket with probability at least `1 / (8 |S|)`.

## Main results

* `Papers.arxiv_2403_02543.fact_one_collision_disproof`: public counterexample disproving
  the literal pairwise-independent formulation of `fact:one-collision`.
* `Papers.arxiv_2403_02543.fact_one_collision_threeWise`: sharp `3`-wise independent repair
  achieving probability `≥ 1 / 6`.
* `Papers.arxiv_2403_02543.unique_pair_collision_threeWise`: per-pair isolated-collision bound
  used by the generalized juggle subroutine.
-/

public section

namespace Papers.arxiv_2403_02543

open Cslib Cslib.BitString Cslib.Probability Finset

/-! ### Counterexample to Literal `fact:one-collision` Under Pairwise Independence -/

/-- Affine hash family `h (a, b) x = a * (equivFin 3 x) + b` from `{0, 1}^3` to `ZMod 11`. -/
@[expose] def counterexampleHash : (ZMod 11 × ZMod 11) → (Fin 3 → Bool) → ZMod 11 :=
  fun ab x => ab.1 * ((BitString.equivFin 3 x).val : ZMod 11) + ab.2

/-- The 5-element subset `S ⊆ {0, 1}^3` of strings with binary value `< 5`. -/
@[expose] def counterexampleSet : Finset (Fin 3 → Bool) :=
  Finset.univ.filter fun x => (BitString.equivFin 3 x).val < 5

/-- Distinguished element `x₀ ∈ counterexampleSet` with binary value `0`. -/
@[expose] def counterexampleElem : Fin 3 → Bool :=
  (BitString.equivFin 3).symm ⟨0, by norm_num⟩

private theorem cast_equivFin_injective :
    Function.Injective (fun x : Fin 3 → Bool => ((BitString.equivFin 3 x).val : ZMod 11)) := by
  intro x y h
  have hx : (BitString.equivFin 3 x).val < 11 := (BitString.equivFin 3 x).isLt.trans (by norm_num)
  have hy : (BitString.equivFin 3 y).val < 11 := (BitString.equivFin 3 y).isLt.trans (by norm_num)
  have hval : (BitString.equivFin 3 x).val = (BitString.equivFin 3 y).val := by
    have := congrArg ZMod.val h
    rwa [ZMod.val_natCast_of_lt hx, ZMod.val_natCast_of_lt hy] at this
  exact (BitString.equivFin 3).injective (Fin.ext hval)

theorem counterexampleHash_pairwiseIndependent :
    PairwiseIndependentHash counterexampleHash := by
  have : Fact (Nat.Prime 11) := ⟨by decide⟩
  refine ⟨fun x a => ?_, fun {x y} hxy a₁ a₂ => ?_⟩
  · -- Uniform marginal: for fixed `x` and `a`, `b = a - ab.1 * x'` gives 11 solutions.
    have hbij :
        (Finset.univ.filter fun ab : ZMod 11 × ZMod 11 => counterexampleHash ab x = a).card =
          11 := by
      let e : ZMod 11 ≃
          {ab : ZMod 11 × ZMod 11 // counterexampleHash ab x = a} :=
        { toFun := fun k => ⟨(k, a - k * ((BitString.equivFin 3 x).val : ZMod 11)), by
            dsimp only [counterexampleHash]; ring⟩
          invFun := fun ab => ab.1.1
          left_inv := fun _ => rfl
          right_inv := fun ⟨⟨k, b⟩, h⟩ => by
            apply Subtype.ext
            ext1
            · rfl
            · dsimp only [counterexampleHash] at h ⊢
              linear_combination -h }
      have hcard :
          Fintype.card {ab : ZMod 11 × ZMod 11 // counterexampleHash ab x = a} = 11 := by
        rw [← Fintype.card_congr e, ZMod.card]
      simpa only [Fintype.card_subtype] using hcard
    unfold dens
    rw [hbij]
    simp only [Fintype.card_prod, ZMod.card, Nat.cast_mul, Nat.cast_ofNat]
    norm_num
  · have hdiff : ((BitString.equivFin 3 x).val : ZMod 11) -
        ((BitString.equivFin 3 y).val : ZMod 11) ≠ 0 :=
      sub_ne_zero.mpr fun h => hxy (cast_equivFin_injective h)
    let a₀ : ZMod 11 :=
      (a₁ - a₂) * (((BitString.equivFin 3 x).val : ZMod 11) -
        ((BitString.equivFin 3 y).val : ZMod 11))⁻¹
    let b₀ : ZMod 11 := a₁ - a₀ * ((BitString.equivFin 3 x).val : ZMod 11)
    have hfilt :
        (Finset.univ.filter fun ab : ZMod 11 × ZMod 11 =>
          counterexampleHash ab x = a₁ ∧ counterexampleHash ab y = a₂) = {(a₀, b₀)} := by
      apply Finset.ext
      rintro ⟨a, b⟩
      rw [Finset.mem_filter, Finset.mem_singleton, Prod.mk.injEq]
      simp only [Finset.mem_univ, true_and, counterexampleHash]
      constructor
      · rintro ⟨h1, h2⟩
        have ha : a = a₀ := by
          have hsub : a * (((BitString.equivFin 3 x).val : ZMod 11) -
              ((BitString.equivFin 3 y).val : ZMod 11)) = a₁ - a₂ := by
            linear_combination h1 - h2
          calc a = a * (((BitString.equivFin 3 x).val : ZMod 11) -
                    ((BitString.equivFin 3 y).val : ZMod 11)) *
                  (((BitString.equivFin 3 x).val : ZMod 11) -
                    ((BitString.equivFin 3 y).val : ZMod 11))⁻¹ := by
                rw [mul_assoc, mul_inv_cancel₀ hdiff, mul_one]
            _ = a₀ := by rw [hsub]
        refine ⟨ha, ?_⟩
        subst ha
        linear_combination h1
      · rintro ⟨rfl, rfl⟩
        refine ⟨by dsimp only [b₀]; ring, ?_⟩
        dsimp only [b₀, a₀]
        have hsub : (a₁ - a₂) * (((BitString.equivFin 3 x).val : ZMod 11) -
            ((BitString.equivFin 3 y).val : ZMod 11))⁻¹ *
            (((BitString.equivFin 3 x).val : ZMod 11) -
              ((BitString.equivFin 3 y).val : ZMod 11)) = a₁ - a₂ := by
          rw [mul_assoc, inv_mul_cancel₀ hdiff, mul_one]
        linear_combination -hsub
    unfold dens
    rw [hfilt, Finset.card_singleton]
    simp only [Fintype.card_prod, ZMod.card, Nat.cast_one, Nat.cast_mul, Nat.cast_ofNat]
    norm_num

theorem card_counterexampleSet : counterexampleSet.card = 5 := by
  have hbij : counterexampleSet.card = (Finset.univ.filter fun k : Fin (2 ^ 3) => k.val < 5).card :=
    Finset.card_bij (fun x _ => BitString.equivFin 3 x)
      (fun x hx => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩)
      (fun _ _ _ _ h => (BitString.equivFin 3).injective h)
      (fun k hk => ⟨(BitString.equivFin 3).symm k,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using (Finset.mem_filter.mp hk).2⟩,
        (BitString.equivFin 3).apply_symm_apply k⟩)
  rw [hbij]
  decide

theorem counterexampleElem_mem : counterexampleElem ∈ counterexampleSet := by
  simp [counterexampleElem, counterexampleSet]

/-- **Disproof of literal `fact:one-collision` (`main.tex:585–589`)**:
pairwise independence does NOT guarantee unique-collision probability `≥ 1 / 6` when
`2 |S| - 4 ≤ |R| ≤ 3 |S| - 3`. On `counterexampleHash : (ZMod 11 × ZMod 11) → (Fin 3 → Bool) →
ZMod 11` and `counterexampleSet` (`|S| = 5`, `|R| = 11`, `6 ≤ 11 ≤ 12`), the exact probability
that `counterexampleElem` collides with exactly one other `y ∈ counterexampleSet` is `0 < 1 / 6`. -/
theorem fact_one_collision_disproof :
    PairwiseIndependentHash counterexampleHash ∧
    counterexampleElem ∈ counterexampleSet ∧
    2 * counterexampleSet.card - 4 ≤ Fintype.card (ZMod 11) ∧
    Fintype.card (ZMod 11) ≤ 3 * counterexampleSet.card - 3 ∧
    (dens {ab : ZMod 11 × ZMod 11 |
      (counterexampleSet.filter fun y =>
        y ≠ counterexampleElem ∧
          counterexampleHash ab y =
            counterexampleHash ab counterexampleElem).card = 1} : ℝ) = 0 := by
  have : Fact (Nat.Prime 11) := ⟨by decide⟩
  refine ⟨counterexampleHash_pairwiseIndependent, counterexampleElem_mem,
    by rw [card_counterexampleSet, ZMod.card]; norm_num,
    by rw [card_counterexampleSet, ZMod.card]; norm_num, ?_⟩
  have hempty :
      (Finset.univ.filter fun ab : ZMod 11 × ZMod 11 =>
        (counterexampleSet.filter fun y =>
          y ≠ counterexampleElem ∧
            counterexampleHash ab y = counterexampleHash ab counterexampleElem).card = 1) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    rintro ⟨a, b⟩ _
    by_cases ha : a = 0
    · subst ha
      have hall :
          (counterexampleSet.filter fun y =>
            y ≠ counterexampleElem ∧
              counterexampleHash (0, b) y = counterexampleHash (0, b) counterexampleElem) =
          counterexampleSet.erase counterexampleElem := by
        ext y
        simp [counterexampleHash, Finset.mem_erase, and_comm]
      rw [hall, Finset.card_erase_of_mem counterexampleElem_mem, card_counterexampleSet]
      norm_num
    · have hzero :
          (counterexampleSet.filter fun y =>
            y ≠ counterexampleElem ∧
              counterexampleHash (a, b) y = counterexampleHash (a, b) counterexampleElem) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        rintro y _ ⟨hne, heq⟩
        simp only [counterexampleHash] at heq
        exact hne (cast_equivFin_injective (mul_left_cancel₀ ha (add_right_cancel heq)))
      rw [hzero, Finset.card_empty]
      norm_num
  unfold dens
  rw [hempty]
  simp

/-! ### Sharp 3-Wise Independent Repair of `fact:one-collision` -/

/-- Under `3`-wise independence, the exact collision density for any two distinct inputs `x ≠ y`
is `1 / |R|`. -/
theorem dens_collision_eq {ι X R : Type*} [Fintype ι] [Fintype R] [DecidableEq R]
    {h : ι → X → R} (hh : IsKWiseIndependentHash 3 h) (hR : 0 < Fintype.card R)
    {x y : X} (hxy : x ≠ y) :
    (dens {i : ι | h i x = h i y} : ℝ) = (Fintype.card R : ℝ)⁻¹ := by
  classical
  have h2 : IsPairwiseIndependentHash h := hh.isPairwiseIndependentHash (by norm_num)
  have hpart :
      (Finset.univ.filter fun i : ι => h i x = h i y) =
      Finset.univ.biUnion fun a : R => Finset.univ.filter fun i : ι => h i x = a ∧ h i y = a := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
    exact ⟨fun heq => ⟨h i x, rfl, heq.symm⟩, fun ⟨a, h1, h2⟩ => h1.trans h2.symm⟩
  have hdisj :
      Set.PairwiseDisjoint (↑(Finset.univ : Finset R))
        (fun a : R => Finset.univ.filter fun i : ι => h i x = a ∧ h i y = a) := by
    intro a _ b _ hab
    exact Finset.disjoint_left.mpr fun i hi1 hi2 =>
      hab ((Finset.mem_filter.mp hi1).2.1.symm.trans (Finset.mem_filter.mp hi2).2.1)
  have : Nonempty ι := hh.nonempty
  have hcard :
      ((Finset.univ.filter fun i : ι => h i x = h i y).card : ℝ) =
      ∑ a : R, ((Finset.univ.filter fun i : ι => h i x = a ∧ h i y = a).card : ℝ) := by
    rw [hpart, Finset.card_biUnion hdisj, Nat.cast_sum]
  have hterm (a : R) :
      (dens {i : ι | h i x = a ∧ h i y = a} : ℝ) = ((Fintype.card R : ℝ) ^ 2)⁻¹ := by
    have hq := h2.dens_filter_apply_eq_and_apply_eq hxy a a
    have hcast := congrArg (fun q : ℚ≥0 => (q : ℝ)) hq
    simpa [NNRat.cast_inv, NNRat.cast_pow, NNRat.cast_natCast] using hcast
  have hdens :
      (dens {i : ι | h i x = h i y} : ℝ) = ∑ a : R, (dens {i : ι | h i x = a ∧ h i y = a} : ℝ) := by
    simp only [dens, NNRat.cast_div, NNRat.cast_natCast, ← Finset.sum_div]
    rw [hcard]
  rw [hdens]
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hR_pos : (0 : ℝ) < (Fintype.card R : ℝ) := by exact_mod_cast hR
  field_simp [hR_pos.ne']

/-- Under `3`-wise independence, the triple-collision density `h i x = h i y ∧ h i x = h i z`
for pairwise distinct `x, y, z` is `1 / |R|^2`. -/
theorem dens_triple_collision_eq {ι X R : Type*} [Fintype ι]
    [Fintype R] [DecidableEq R] {h : ι → X → R} (hh : IsKWiseIndependentHash 3 h)
    (hR : 0 < Fintype.card R) {x y z : X} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    (dens {i : ι | h i x = h i y ∧ h i x = h i z} : ℝ) = ((Fintype.card R : ℝ) ^ 2)⁻¹ := by
  classical
  let T : Finset X := {x, y, z}
  have hT_card : T.card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [hyz]
    · simp [hxy, hxz]
  have hpart :
      (Finset.univ.filter fun i : ι => h i x = h i y ∧ h i x = h i z) =
      Finset.univ.biUnion fun a : R =>
        Finset.univ.filter fun i : ι => T.restrict (h i) = fun _ => a := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨h i x, funext fun ⟨w, hw⟩ => ?_⟩
      simp only [T, Finset.mem_insert, Finset.mem_singleton] at hw
      change h i w = h i x
      rcases hw with rfl | rfl | rfl
      · rfl
      · exact h1.symm
      · exact h2.symm
    · rintro ⟨a, ha⟩
      have hx : h i x = a := congrFun ha ⟨x, by simp [T]⟩
      have hy : h i y = a := congrFun ha ⟨y, by simp [T]⟩
      have hz : h i z = a := congrFun ha ⟨z, by simp [T]⟩
      exact ⟨hx.trans hy.symm, hx.trans hz.symm⟩
  have hdisj :
      Set.PairwiseDisjoint (↑(Finset.univ : Finset R))
        (fun a : R => Finset.univ.filter fun i : ι => T.restrict (h i) = fun _ => a) := by
    intro a _ b _ hab
    exact Finset.disjoint_left.mpr fun i hi1 hi2 => by
      have h1 : h i x = a := congrFun (Finset.mem_filter.mp hi1).2 ⟨x, by simp [T]⟩
      have h2 : h i x = b := congrFun (Finset.mem_filter.mp hi2).2 ⟨x, by simp [T]⟩
      exact hab (h1.symm.trans h2)
  have hterm (a : R) :
      (dens {i : ι | T.restrict (h i) = fun _ => a} : ℝ) = ((Fintype.card R : ℝ) ^ 3)⁻¹ := by
    have hq := hh.dens_filter_restrict_eq (T := T) (by omega) (fun _ => a)
    rw [hT_card] at hq
    have hcast := congrArg (fun q : ℚ≥0 => (q : ℝ)) hq
    simpa [NNRat.cast_inv, NNRat.cast_pow, NNRat.cast_natCast] using hcast
  have hdens :
      (dens {i : ι | h i x = h i y ∧ h i x = h i z} : ℝ) =
      ∑ a : R, (dens {i : ι | T.restrict (h i) = fun _ => a} : ℝ) := by
    simp only [dens, NNRat.cast_div, NNRat.cast_natCast, ← Finset.sum_div]
    congr 1
    rw [hpart, Finset.card_biUnion hdisj, Nat.cast_sum]
  rw [hdens]
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hR_pos : (0 : ℝ) < (Fintype.card R : ℝ) := by exact_mod_cast hR
  field_simp [hR_pos.ne']

/-- **Per-pair isolated collision lower bound** under `3`-wise independence:
for any `y ≠ z` in `S`, the probability that `h i y = h i z` and no other `w ∈ S` collides with
`y` is at least `(1 / |R|) * (1 - (|S| - 2) / |R|)`. -/
theorem unique_pair_collision_threeWise {ι X R : Type*} [Fintype ι] [DecidableEq X]
    [Fintype R] [DecidableEq R] {h : ι → X → R} (hh : IsKWiseIndependentHash 3 h)
    (hR : 0 < Fintype.card R) (S : Finset X) {y z : X} (hy : y ∈ S) (hz : z ∈ S) (hyz : y ≠ z) :
    (1 / (Fintype.card R : ℝ)) * (1 - ((S.card - 2 : ℕ) : ℝ) / (Fintype.card R : ℝ)) ≤
      (dens {i : ι | h i y = h i z ∧ ∀ w ∈ S, w ≠ y → w ≠ z → h i w ≠ h i y} : ℝ) := by
  classical
  have : Nonempty ι := hh.nonempty
  have hι_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := by exact_mod_cast Fintype.card_pos (α := ι)
  let rest : Finset X := (S.erase y).erase z
  have hrest_card : rest.card = S.card - 2 := by
    have hz' : z ∈ S.erase y := Finset.mem_erase.mpr ⟨hyz.symm, hz⟩
    rw [Finset.card_erase_of_mem hz', Finset.card_erase_of_mem hy]
    omega
  let E_yz : Finset ι := Finset.univ.filter fun i => h i y = h i z
  let E_iso : Finset ι :=
    Finset.univ.filter fun i => h i y = h i z ∧ ∀ w ∈ S, w ≠ y → w ≠ z → h i w ≠ h i y
  let bad (w : X) : Finset ι := Finset.univ.filter fun i => h i y = h i z ∧ h i y = h i w
  have hcov : E_yz ⊆ E_iso ∪ rest.biUnion bad := by
    intro i hi
    have heq : h i y = h i z := (Finset.mem_filter.mp hi).2
    by_cases hall : ∀ w ∈ S, w ≠ y → w ≠ z → h i w ≠ h i y
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq, hall⟩)
    · push Not at hall
      obtain ⟨w, hwS, hwy, hwz, hweq⟩ := hall
      refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨w, ?_, ?_⟩)
      · exact Finset.mem_erase.mpr ⟨hwz, Finset.mem_erase.mpr ⟨hwy, hwS⟩⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq, hweq.symm⟩
  have hcard_le : E_yz.card ≤ E_iso.card + ∑ w ∈ rest, (bad w).card := by
    calc E_yz.card ≤ (E_iso ∪ rest.biUnion bad).card := Finset.card_le_card hcov
      _ ≤ E_iso.card + (rest.biUnion bad).card := Finset.card_union_le _ _
      _ ≤ E_iso.card + ∑ w ∈ rest, (bad w).card :=
          Nat.add_le_add_left (Finset.card_biUnion_le) _
  have hdens_le :
      (dens {i : ι | h i y = h i z} : ℝ) ≤
      (dens {i : ι | h i y = h i z ∧ ∀ w ∈ S, w ≠ y → w ≠ z → h i w ≠ h i y} : ℝ) +
        ∑ w ∈ rest, (dens {i : ι | h i y = h i z ∧ h i y = h i w} : ℝ) := by
    simp only [dens, NNRat.cast_div, NNRat.cast_natCast, ← Finset.sum_div, ← add_div]
    rw [div_le_div_iff_of_pos_right hι_pos]
    exact_mod_cast hcard_le
  rw [dens_collision_eq hh hR hyz] at hdens_le
  have hsum_bad :
      (∑ w ∈ rest, (dens {i : ι | h i y = h i z ∧ h i y = h i w} : ℝ)) =
      ((S.card - 2 : ℕ) : ℝ) * ((Fintype.card R : ℝ) ^ 2)⁻¹ := by
    have hterm : ∀ w ∈ rest,
        (dens {i : ι | h i y = h i z ∧ h i y = h i w} : ℝ) = ((Fintype.card R : ℝ) ^ 2)⁻¹ := by
      intro w hw
      have hwz : w ≠ z := (Finset.mem_erase.mp hw).1
      have hwy : w ≠ y := (Finset.mem_erase.mp (Finset.mem_erase.mp hw).2).1
      exact dens_triple_collision_eq hh hR hyz hwy.symm hwz.symm
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, hrest_card, nsmul_eq_mul]
  rw [hsum_bad] at hdens_le
  have hR_pos : (0 : ℝ) < (Fintype.card R : ℝ) := by exact_mod_cast hR
  have hrew : (1 / (Fintype.card R : ℝ)) * (1 - ((S.card - 2 : ℕ) : ℝ) / (Fintype.card R : ℝ)) =
      (Fintype.card R : ℝ)⁻¹ - ((S.card - 2 : ℕ) : ℝ) * ((Fintype.card R : ℝ) ^ 2)⁻¹ := by
    field_simp [hR_pos.ne']
  linarith

/-- **Sharp 3-wise independent repair of `fact:one-collision` (`main.tex:585–589`)**:
for any subset `S` with `|S| ≥ 2`, `x ∈ S`, and a `3`-wise independent hash family `h : ι → X → R`
with `1 ≤ |R|` and `2 |S| - 4 ≤ |R| ≤ 3 |S| - 3`, the probability that `x` collides with exactly
one other `y ∈ S` is at least `1 / 6`. -/
theorem fact_one_collision_threeWise {ι X R : Type*} [Fintype ι] [DecidableEq X]
    [Fintype R] [DecidableEq R] {h : ι → X → R} (hh : IsKWiseIndependentHash 3 h)
    (S : Finset X) {x : X} (hx : x ∈ S) (hS : 2 ≤ S.card) (hR : 1 ≤ Fintype.card R)
    (hlo : 2 * S.card - 4 ≤ Fintype.card R) (hhi : Fintype.card R ≤ 3 * S.card - 3) :
    (1 / 6 : ℝ) ≤
      (dens {i : ι | (S.filter fun y => y ≠ x ∧ h i y = h i x).card = 1} : ℝ) := by
  classical
  have : Nonempty ι := hh.nonempty
  have hι_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := by exact_mod_cast Fintype.card_pos (α := ι)
  let iso (y : X) : Finset ι :=
    Finset.univ.filter fun i => h i x = h i y ∧ ∀ w ∈ S, w ≠ x → w ≠ y → h i w ≠ h i x
  have hdisj : Set.PairwiseDisjoint (↑(S.erase x)) iso := by
    intro y₁ hy₁ y₂ hy₂ hne
    exact Finset.disjoint_left.mpr fun i hi1 hi2 => by
      have h1 := (Finset.mem_filter.mp hi1).2
      have h2 := (Finset.mem_filter.mp hi2).2
      have hy₂S : y₂ ∈ S := (Finset.mem_erase.mp hy₂).2
      have hy₂x : y₂ ≠ x := (Finset.mem_erase.mp hy₂).1
      exact h1.2 y₂ hy₂S hy₂x hne.symm h2.1.symm
  have hsub : (S.erase x).biUnion iso ⊆
      Finset.univ.filter fun i : ι => (S.filter fun y => y ≠ x ∧ h i y = h i x).card = 1 := by
    intro i hi
    obtain ⟨y, hy, hiy⟩ := Finset.mem_biUnion.mp hi
    have h1 := (Finset.mem_filter.mp hiy).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    have hfilt : (S.filter fun w => w ≠ x ∧ h i w = h i x) = {y} := by
      ext w
      simp only [Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨hwS, hwx, hweq⟩
        by_contra hwy
        exact h1.2 w hwS hwx hwy hweq
      · rintro rfl
        exact ⟨(Finset.mem_erase.mp hy).2, (Finset.mem_erase.mp hy).1, h1.1.symm⟩
    rw [hfilt, Finset.card_singleton]
  have hdens_ge :
      (∑ y ∈ S.erase x,
        (dens {i : ι | h i x = h i y ∧ ∀ w ∈ S, w ≠ x → w ≠ y → h i w ≠ h i x} : ℝ)) ≤
      (dens {i : ι | (S.filter fun y => y ≠ x ∧ h i y = h i x).card = 1} : ℝ) := by
    simp only [dens, NNRat.cast_div, NNRat.cast_natCast, ← Finset.sum_div]
    rw [div_le_div_iff_of_pos_right hι_pos]
    have hnat : ∑ y ∈ S.erase x, (iso y).card ≤
        (Finset.univ.filter fun i : ι =>
          (S.filter fun y => y ≠ x ∧ h i y = h i x).card = 1).card := by
      rw [← Finset.card_biUnion hdisj]
      exact Finset.card_le_card hsub
    exact_mod_cast hnat
  have hsum_lb :
      ((S.card - 1 : ℕ) : ℝ) *
        ((1 / (Fintype.card R : ℝ)) * (1 - ((S.card - 2 : ℕ) : ℝ) / (Fintype.card R : ℝ))) ≤
      ∑ y ∈ S.erase x,
        (dens {i : ι | h i x = h i y ∧ ∀ w ∈ S, w ≠ x → w ≠ y → h i w ≠ h i x} : ℝ) := by
    calc _ = ∑ _y ∈ S.erase x,
              ((1 / (Fintype.card R : ℝ)) *
                (1 - ((S.card - 2 : ℕ) : ℝ) / (Fintype.card R : ℝ))) := by
            rw [Finset.sum_const, Finset.card_erase_of_mem hx, nsmul_eq_mul]
      _ ≤ _ := Finset.sum_le_sum fun y hy =>
            unique_pair_collision_threeWise hh hR S hx (Finset.mem_erase.mp hy).2
              (Finset.mem_erase.mp hy).1.symm
  have hR_pos : (0 : ℝ) < (Fintype.card R : ℝ) := by exact_mod_cast hR
  have h1 : (1 / 3 : ℝ) ≤ ((S.card - 1 : ℕ) : ℝ) / (Fintype.card R : ℝ) := by
    rw [div_le_div_iff₀ (by norm_num) hR_pos]
    have : 1 * Fintype.card R ≤ (S.card - 1) * 3 := by omega
    exact_mod_cast this
  have h2 : (1 / 2 : ℝ) ≤ 1 - ((S.card - 2 : ℕ) : ℝ) / (Fintype.card R : ℝ) := by
    have : 2 * (S.card - 2) ≤ Fintype.card R := by omega
    have hcast : 2 * ((S.card - 2 : ℕ) : ℝ) ≤ (Fintype.card R : ℝ) := by exact_mod_cast this
    have hdiv : ((S.card - 2 : ℕ) : ℝ) / (Fintype.card R : ℝ) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ hR_pos (by norm_num)]; linarith
    linarith
  have hprod : (1 / 6 : ℝ) ≤
      (((S.card - 1 : ℕ) : ℝ) / (Fintype.card R : ℝ)) *
        (1 - ((S.card - 2 : ℕ) : ℝ) / (Fintype.card R : ℝ)) := by
    have := mul_le_mul h1 h2 (by norm_num) (by positivity)
    linarith
  have hrew :
      ((S.card - 1 : ℕ) : ℝ) *
        ((1 / (Fintype.card R : ℝ)) * (1 - ((S.card - 2 : ℕ) : ℝ) / (Fintype.card R : ℝ))) =
      (((S.card - 1 : ℕ) : ℝ) / (Fintype.card R : ℝ)) *
        (1 - ((S.card - 2 : ℕ) : ℝ) / (Fintype.card R : ℝ)) := by ring
  linarith

end Papers.arxiv_2403_02543
