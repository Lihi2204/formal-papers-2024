module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bela Bajnok, "The spanning number and the
   independence number of a subset of an abelian group", arXiv:2406.04011 (v1),
   https://arxiv.org/abs/2406.04011. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_04011.ThreeIndependent

import Mathlib.GroupTheory.Coset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Tight `t`-Independent Sets and Spanning–Independence Duality

Formalization of Section 3 (`\label{indep-bound}` through `main.tex:447–470`) and Examples 1 and 3
of Section 1 (`main.tex:57–62`, `74–79`) of Béla Bajnok, *"The spanning number and the
independence number of a subset of an abelian group"* (`arXiv:2406.04011v1`), under standard Lean
axioms:

1. **General group-order lower bound (`indepBound`)**: `q(m, t)` and
   `indepBound_le_card_of_isIndependent` ($q(|A|, t) \le |G|$).
2. **Cyclic monotone regimes and non-monotonicity**: `maxIndependentSize_zmod_eq_zero_of_le`,
   `maxIndependentSize_zmod_eq_one`, `two_le_maxIndependentSize_zmod_even`,
   `maxIndependentSize_zmod_eq_two_odd`, and `maxIndependentSize_zmod_19_five`.
3. **Tight `t`-independent sets (`IsTightIndependent`)**: all six cyclic families including
   `isTightIndependent_zmod_38_five`.
4. **Spanning–independence duality**: `spanning_independence_even_thm` for even $t$.
5. **Extremal subsets in `ZMod 25`**: `ex1Set`, `ex3Set`,
   `exists_three_independent_card_five_zmod_iff`, `isIndependent_three_card_five_zmod_25_unique`,
   and `exists_three_spanning_card_two_zmod_iff`.

## Main declarations

* `Papers.«arxiv-2406.04011».indepBound`,
  `Papers.«arxiv-2406.04011».indepBound_le_card_of_isIndependent`: group-order lower bound
  $q(m, t) \le |G|$ for nonempty $t$-independent subsets.
* `Papers.«arxiv-2406.04011».IsTightIndependent`,
  `Papers.«arxiv-2406.04011».isTightIndependent_zmod_38_five`: tight $t$-independent sets and
  explicit cyclic constructions.
* `Papers.«arxiv-2406.04011».spanning_independence_even_thm`: duality between perfect
  $s$-spanning sets and tight $t$-independent sets for even $t$.
* `Papers.«arxiv-2406.04011».ex1Set`, `Papers.«arxiv-2406.04011».ex3Set`,
  `Papers.«arxiv-2406.04011».isIndependent_three_card_five_zmod_25_unique`: optimality and
  uniqueness of $\{1, 4, 6, 9, 11\}$ and $\{3, 4\}$ in $\mathbb{Z}_{25}$.

## Source correspondence

* Theorem 10 (`\label{indep-bound}`): `indepBound`, `indepBound_le_card_of_isIndependent`.
* Equation (`\label{s5}`) and `main.tex:356`: `maxIndependentSize_zmod_19_five`.
* Proposition 11 (`\label{monot}`): `maxIndependentSize_zmod_eq_zero_of_le`,
  `isIndependent_zmod_singleton_one`, `maxIndependentSize_zmod_eq_one`,
  `isIndependent_zmod_pair_half_succ`, `two_le_maxIndependentSize_zmod_even`,
  `isIndependent_zmod_pair_one_t`, `maxIndependentSize_zmod_eq_two_odd`.
* Definition 12 (`\label{tight}`) and Proposition 13 (`\label{tightex}`): `IsTightIndependent`,
  `isTightIndependent_zmod_two_one`, `isTightIndependent_zmod_Icc_two`,
  `isTightIndependent_zmod_odd_Ico_three`, `isTightIndependent_zmod_singleton`,
  `isTightIndependent_zmod_pair_even`, `isTightIndependent_zmod_pair_odd`,
  `isTightIndependent_zmod_38_five`.
* Theorem 14 (`main.tex:447–470`): `spanning_independence_even_thm`.
* Section 1 Examples 1 and 3 (`main.tex:57–62`, `74–82`): `ex1Set`, `isIndependent_ex1`,
  `independenceNumber_ex1`, `maxIndependentSize_zmod_25_three`,
  `no_higher_indep_card_five_zmod_25`, `exists_three_independent_card_five_zmod_iff`,
  `ex1_min_odd_cyclic`, `isIndependent_three_card_five_zmod_25_unique`, `ex3Set`,
  `isSpanning_ex3`, `spanningNumber_ex3`, `minSpanningSize_zmod_25_three`,
  `exists_three_spanning_card_le_two_zmod_iff`, `exists_three_spanning_card_two_zmod_iff`,
  `isPerfectSpanning_iff_unique_rep`, `no_lt_three_spanning_card_two_zmod_25`,
  `isPerfectSpanning_ex3`, `isTightIndependent_ex3`, `independenceNumber_ex3`,
  `maxIndependentSize_zmod_25_six`.
-/

@[expose] public section

namespace Papers.arxiv_2406_04011

open Finset

section Helpers

private lemma delannoyBound_one_right (m : ℕ) : delannoyBound m 1 = 2 * m + 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [delannoyBound_succ_succ, ih, delannoyBound_zero_right, delannoyBound_zero_right]; omega

private lemma delannoyBound_two_right (m : ℕ) : delannoyBound m 2 = 2 * m ^ 2 + 2 * m + 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [delannoyBound_succ_succ, ih, delannoyBound_one_right, delannoyBound_one_right]; ring

private lemma int_bounds_natAbs (x : ℤ) : -(x.natAbs : ℤ) ≤ x ∧ x ≤ x.natAbs := by omega

private lemma eq_zero_of_dvd_of_natAbs_lt {m : ℕ} {x : ℤ}
    (hdvd : (m : ℤ) ∣ x) (hlt : x.natAbs < m) : x = 0 := by
  obtain ⟨q, hq⟩ := hdvd
  rcases eq_or_ne q 0 with rfl | hq0
  · simpa using hq
  · have hge : m ≤ x.natAbs := calc
      m = m * 1 := (mul_one m).symm
      _ ≤ m * q.natAbs := Nat.mul_le_mul_left m (Int.natAbs_pos.mpr hq0)
      _ = ((m : ℤ) * q).natAbs := by rw [Int.natAbs_mul, Int.natAbs_natCast]
      _ = x.natAbs := by rw [← hq]
    omega

private lemma zmod_one_ne_natCast {n k : ℕ} (hk1 : 2 ≤ k) (hkn : k ≤ n) :
    (1 : ZMod n) ≠ (k : ZMod n) := by
  intro h
  have hdvd : n ∣ k - 1 := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub (by omega), Nat.cast_one]
    exact sub_eq_zero.mpr h.symm
  have := Nat.le_of_dvd (by omega) hdvd; omega

private lemma zmod_natCast_ne_succ {n : ℕ} (hn : 2 ≤ n) (k : ℕ) :
    (k : ZMod n) ≠ ((k + 1 : ℕ) : ZMod n) := by
  intro h
  have h1 : ((k + 1 : ℕ) : ZMod n) - (k : ZMod n) = 0 := sub_eq_zero.mpr h.symm
  push_cast at h1
  have hdvd : n ∣ 1 := by rw [← ZMod.natCast_eq_zero_iff, Nat.cast_one]; linear_combination h1
  have := Nat.le_of_dvd Nat.zero_lt_one hdvd; omega

private lemma isIndependent_zmod_pair_of {n t u v : ℕ}
    (hne : (u : ZMod n) ≠ (v : ZMod n))
    (hprop : ∀ x y : ℤ, x.natAbs + y.natAbs ≤ t →
      (n : ℤ) ∣ x * (u : ℤ) + y * (v : ℤ) → x = 0 ∧ y = 0) :
    IsIndependent (ZMod n) t {(u : ZMod n), (v : ZMod n)} := by
  let A : Finset (ZMod n) := {(u : ZMod n), (v : ZMod n)}
  let a₁ : A := ⟨(u : ZMod n), mem_insert_self _ _⟩
  let a₂ : A := ⟨(v : ZMod n), mem_insert_of_mem (mem_singleton_self _)⟩
  have ha12 : a₁ ≠ a₂ := fun h ↦ hne (congrArg Subtype.val h)
  have huniv : (univ : Finset A) = {a₁, a₂} := by
    ext ⟨x, hx⟩; simp only [A, mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl <;> simp [a₁, a₂]
  intro c hsum hc a
  have hnorm : (c a₁).natAbs + (c a₂).natAbs ≤ t := by
    have hc' := hc; rw [huniv, sum_pair ha12] at hc'; exact hc'
  have hdvd : (n : ℤ) ∣ c a₁ * (u : ℤ) + c a₂ * (v : ℤ) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    have hsum' := hsum; rw [huniv, sum_pair ha12] at hsum'
    rw [Int.cast_add, Int.cast_mul, Int.cast_mul, Int.cast_natCast, Int.cast_natCast,
      ← zsmul_eq_mul, ← zsmul_eq_mul]
    exact hsum'
  obtain ⟨h1, h2⟩ := hprop (c a₁) (c a₂) hnorm hdvd
  have ha_mem : a ∈ ({a₁, a₂} : Finset A) := by rw [← huniv]; exact mem_univ a
  rcases (by simpa using ha_mem : a = a₁ ∨ a = a₂) with rfl | rfl <;> assumption

private lemma eq_of_eval_eq_of_isIndependent {G : Type*} [AddCommGroup G] {m t : ℕ}
    {A : Finset G} (hA : IsIndependent G t A) (e : Fin m ≃ A) {c₁ c₂ : Fin m → ℤ}
    (hf : ∑ i : Fin m, c₁ i • (e i : G) = ∑ i : Fin m, c₂ i • (e i : G))
    (hc : ∑ i : Fin m, (c₁ i - c₂ i).natAbs ≤ t) : c₁ = c₂ := by
  let d : A → ℤ := fun a ↦ c₁ (e.symm a) - c₂ (e.symm a)
  have hsum_d : ∑ a : A, d a • (a : G) = 0 := by
    have hcomp : ∑ a : A, d a • (a : G) = ∑ i : Fin m, (c₁ i - c₂ i) • (e i : G) := by
      simpa [d] using (Equiv.sum_comp e (fun a : A ↦ d a • (a : G))).symm
    rw [hcomp]; simp only [sub_smul, Finset.sum_sub_distrib]; exact sub_eq_zero.mpr hf
  have hnorm_d : ∑ a : A, (d a).natAbs ≤ t := by
    have hcomp : ∑ a : A, (d a).natAbs = ∑ i : Fin m, (c₁ i - c₂ i).natAbs := by
      simpa [d] using (Equiv.sum_comp e (fun a : A ↦ (d a).natAbs)).symm
    rwa [hcomp]
  have hd0 := (isIndependent_iff.mp hA) d hsum_d hnorm_d
  ext i
  have hi := hd0 (e i); simp only [d, Equiv.symm_apply_apply] at hi; exact sub_eq_zero.mp hi

private lemma injOn_intL1Ball_of_isIndependent {G : Type*} [AddCommGroup G] {m t : ℕ}
    {A : Finset G} (hA : IsIndependent G t A) (e : Fin m ≃ A) :
    Set.InjOn (fun c : Fin m → ℤ ↦ ∑ i : Fin m, c i • (e i : G)) (intL1Ball m (t / 2)) := by
  intro c₁ hc₁ c₂ hc₂ hf
  rw [mem_coe, mem_intL1Ball] at hc₁ hc₂
  have hsum_abs : ∑ i : Fin m, (c₁ i - c₂ i).natAbs ≤ t := calc
    ∑ i : Fin m, (c₁ i - c₂ i).natAbs ≤ ∑ i : Fin m, ((c₁ i).natAbs + (c₂ i).natAbs) :=
      sum_le_sum fun i _ ↦ by omega
    _ = (∑ i : Fin m, (c₁ i).natAbs) + (∑ i : Fin m, (c₂ i).natAbs) := Finset.sum_add_distrib
    _ ≤ t / 2 + t / 2 := Nat.add_le_add hc₁ hc₂
    _ ≤ t := by omega
  exact eq_of_eval_eq_of_isIndependent hA e hf hsum_abs

private lemma sum_natAbs_update_le {m : ℕ} (f : Fin m → ℤ) (i₀ : Fin m) (y : ℤ)
    (hy : y.natAbs ≤ (f i₀).natAbs + 1) :
    ∑ i : Fin m, (Function.update f i₀ y i).natAbs ≤ ∑ i : Fin m, (f i).natAbs + 1 := by
  have h1 := Finset.add_sum_erase (univ : Finset (Fin m))
    (fun i ↦ (Function.update f i₀ y i).natAbs) (mem_univ i₀)
  have h2 := Finset.add_sum_erase (univ : Finset (Fin m)) (fun i ↦ (f i).natAbs) (mem_univ i₀)
  have heq : ∑ i ∈ univ.erase i₀, (Function.update f i₀ y i).natAbs =
      ∑ i ∈ univ.erase i₀, (f i).natAbs :=
    sum_congr rfl fun i hi ↦ by simp only [Function.update_of_ne (mem_erase.mp hi).1]
  rw [Function.update_self] at h1; omega

end Helpers

section IndepBound

/-- The group-order lower bound `q(m, t)` for a `t`-independent set of cardinality `m`. -/
def indepBound (m t : ℕ) : ℕ :=
  if Even t then delannoyBound m (t / 2)
  else delannoyBound m ((t - 1) / 2) + delannoyBound (m - 1) ((t - 1) / 2)

/-- Definitional unfolding of `indepBound`. -/
theorem indepBound_def (m t : ℕ) :
    indepBound m t =
      if Even t then delannoyBound m (t / 2)
      else delannoyBound m ((t - 1) / 2) + delannoyBound (m - 1) ((t - 1) / 2) :=
  rfl

/-- Evaluation of `indepBound m t` for even `t`. -/
@[simp]
theorem indepBound_of_even {m t : ℕ} (ht : Even t) :
    indepBound m t = delannoyBound m (t / 2) := by simp [indepBound_def, ht]

/-- Evaluation of `indepBound m t` for odd `t`. -/
@[simp]
theorem indepBound_of_odd {m t : ℕ} (ht : Odd t) :
    indepBound m t = delannoyBound m ((t - 1) / 2) + delannoyBound (m - 1) ((t - 1) / 2) := by
  simp [indepBound_def, Nat.not_even_iff_odd.mpr ht]

/-- `indepBound 1 t = t + 1`. -/
theorem indepBound_one_left (t : ℕ) : indepBound 1 t = t + 1 := by
  rcases Nat.even_or_odd t with hev | hodd
  · rw [indepBound_of_even hev, delannoyBound_one_left]
    have h2 : 2 * (t / 2) = t := Nat.mul_div_cancel' (even_iff_two_dvd.mp hev); omega
  · rw [indepBound_of_odd hodd, delannoyBound_one_left, Nat.sub_self, delannoyBound_zero_left]
    have := Nat.odd_iff.mp hodd; omega

/-- `indepBound 2 t = t ^ 2 / 2 + t + 1`. -/
theorem indepBound_two_left (t : ℕ) : indepBound 2 t = t ^ 2 / 2 + t + 1 := by
  rcases Nat.even_or_odd t with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · rw [indepBound_of_even ⟨k, rfl⟩, delannoyBound_two_left, show k + k = 2 * k by ring,
      Nat.mul_div_cancel_left k (by omega), show (2 * k) ^ 2 = 2 * (2 * k ^ 2) by ring,
      Nat.mul_div_cancel_left _ (by omega)]
  · rw [indepBound_of_odd ⟨k, rfl⟩, delannoyBound_two_left, show (2 - 1 : ℕ) = 1 by rfl,
      delannoyBound_one_left, show 2 * k + 1 - 1 = 2 * k by omega,
      Nat.mul_div_cancel_left k (by omega),
      show (2 * k + 1) ^ 2 = 2 * (2 * k ^ 2 + 2 * k) + 1 by ring]
    omega

/-- For fixed `t`, `m ↦ indepBound m t` is monotone. -/
theorem indepBound_mono_left (t : ℕ) : Monotone (fun m ↦ indepBound m t) := by
  intro m₁ m₂ hm; dsimp only
  rcases Nat.even_or_odd t with hev | hodd
  · rw [indepBound_of_even hev, indepBound_of_even hev]; exact delannoyBound_mono_left _ hm
  · rw [indepBound_of_odd hodd, indepBound_of_odd hodd]
    exact Nat.add_le_add (delannoyBound_mono_left _ hm)
      (delannoyBound_mono_left _ (Nat.sub_le_sub_right hm 1))

/-- **Group-order lower bound**: if a finite abelian group `G` contains a nonempty `t`-independent
subset `A`, then `indepBound #A t ≤ Fintype.card G`. -/
theorem indepBound_le_card_of_isIndependent {G : Type*} [AddCommGroup G] [Fintype G]
    {t : ℕ} {A : Finset G} (hA_ne : A.Nonempty) (hA : IsIndependent G t A) :
    indepBound #A t ≤ Fintype.card G := by
  classical
  obtain ⟨m', hm'⟩ := Nat.exists_eq_succ_of_ne_zero hA_ne.card_pos.ne'
  rw [Nat.succ_eq_add_one] at hm'
  let e : Fin (m' + 1) ≃ A := (A.equivFin.trans (finCongr hm')).symm
  let f : (Fin (m' + 1) → ℤ) → G := fun c ↦ ∑ i : Fin (m' + 1), c i • (e i : G)
  let I := intL1Ball (m' + 1) (t / 2)
  have hinj_I : Set.InjOn f I := injOn_intL1Ball_of_isIndependent hA e
  rcases Nat.even_or_odd t with hev | hodd
  · rw [indepBound_of_even hev, hm', ← card_intL1Ball, ← card_image_of_injOn hinj_I]
    exact (card_le_univ _).trans_eq card_univ
  · have hhalf : (t - 1) / 2 = t / 2 := by have := Nat.odd_iff.mp hodd; omega
    let I' := (intL1Ball (m' + 1) (t / 2 + 1)).filter
      fun c ↦ 1 ≤ c 0 ∧ ∑ i : Fin (m' + 1), (c i).natAbs = t / 2 + 1
    have hcard_I' : #I' = delannoyBound m' (t / 2) := by
      rw [← card_intL1Ball]
      refine Finset.card_bij (fun c _ ↦ Fin.tail c) (fun c hc ↦ ?_)
        (fun c₁ hc₁ c₂ hc₂ htail ↦ ?_) (fun d hd ↦ ?_)
      · simp only [I', mem_filter, mem_intL1Ball, Fin.sum_univ_succ] at hc ⊢
        change ∑ i : Fin m', (c i.succ).natAbs ≤ t / 2; omega
      · simp only [I', mem_filter, mem_intL1Ball, Fin.sum_univ_succ] at hc₁ hc₂
        have htail' : ∀ i : Fin m', c₁ i.succ = c₂ i.succ := fun i ↦ congrFun htail i
        have hsum_eq : ∑ i : Fin m', (c₁ i.succ).natAbs = ∑ i : Fin m', (c₂ i.succ).natAbs :=
          sum_congr rfl fun i _ ↦ by rw [htail' i]
        ext i; refine Fin.cases ?_ htail' i; omega
      · rw [mem_intL1Ball] at hd
        refine ⟨Fin.cons ((t / 2 + 1 - ∑ i : Fin m', (d i).natAbs : ℕ) : ℤ) d, ?_,
          Fin.tail_cons _ _⟩
        simp only [I', mem_filter, mem_intL1Ball, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
        refine ⟨by omega, by omega, ?_⟩; rw [Int.natAbs_natCast]; omega
    have hinj_I' : Set.InjOn f I' := fun c₁ hc₁ c₂ hc₂ hf ↦ by
      simp only [mem_coe, I', mem_filter] at hc₁ hc₂
      have h0 : (c₁ 0 - c₂ 0).natAbs + 2 ≤ (c₁ 0).natAbs + (c₂ 0).natAbs := by
        have := hc₁.2.1; have := hc₂.2.1; omega
      have htail_le : ∑ i : Fin m', (c₁ i.succ - c₂ i.succ).natAbs ≤
          ∑ i : Fin m', (c₁ i.succ).natAbs + ∑ i : Fin m', (c₂ i.succ).natAbs := by
        rw [← Finset.sum_add_distrib]; exact sum_le_sum fun i _ ↦ by omega
      have h1 := hc₁.2.2; have h2 := hc₂.2.2; rw [Fin.sum_univ_succ] at h1 h2
      exact eq_of_eval_eq_of_isIndependent hA e hf (by rw [Fin.sum_univ_succ]; omega)
    have hdisj : Disjoint (I.image f) (I'.image f) := by
      rw [disjoint_left]; intro g hg₁ hg₂
      obtain ⟨c₁, hc₁, rfl⟩ := mem_image.mp hg₁; obtain ⟨c₂, hc₂, hf⟩ := mem_image.mp hg₂
      rw [mem_intL1Ball] at hc₁; simp only [I', mem_filter] at hc₂
      have hsum_abs : ∑ i : Fin (m' + 1), (c₁ i - c₂ i).natAbs ≤ t := calc
        ∑ i : Fin (m' + 1), (c₁ i - c₂ i).natAbs ≤
            ∑ i : Fin (m' + 1), ((c₁ i).natAbs + (c₂ i).natAbs) := sum_le_sum fun i _ ↦ by omega
        _ = (∑ i : Fin (m' + 1), (c₁ i).natAbs) + (∑ i : Fin (m' + 1), (c₂ i).natAbs) :=
          Finset.sum_add_distrib
        _ ≤ t / 2 + (t / 2 + 1) := by rw [hc₂.2.2]; exact Nat.add_le_add_right hc₁ _
        _ = t := by have := Nat.odd_iff.mp hodd; omega
      have heq := eq_of_eval_eq_of_isIndependent hA e hf.symm hsum_abs
      rw [heq, hc₂.2.2] at hc₁; omega
    rw [indepBound_of_odd hodd, hhalf, hm', Nat.add_sub_cancel, ← card_intL1Ball, ← hcard_I',
      ← card_image_of_injOn hinj_I, ← card_image_of_injOn hinj_I', ← card_union_of_disjoint hdisj]
    exact (card_le_univ _).trans_eq card_univ

end IndepBound

section CyclicMonotone

/-- If `n ≤ t` (`[NeZero n]`), then `q(ZMod n, t) = 0`. -/
theorem maxIndependentSize_zmod_eq_zero_of_le {n t : ℕ} [NeZero n] (hn : n ≤ t) :
    maxIndependentSize (ZMod n) t = 0 :=
  maxIndependentSize_of_card_le (G := ZMod n) (by simpa [ZMod.card] using hn)

/-- If `t + 1 ≤ n`, then `{1}` is `t`-independent in `ZMod n`. -/
theorem isIndependent_zmod_singleton_one {n t : ℕ} (hn : t + 1 ≤ n) :
    IsIndependent (ZMod n) t {(1 : ZMod n)} := by
  intro c hsum hc a
  let a₀ : ({1} : Finset (ZMod n)) := ⟨1, mem_singleton_self 1⟩
  rw [show a = a₀ from Subtype.ext (mem_singleton.mp a.2)]
  have hsum1 : c a₀ • (1 : ZMod n) = 0 := by
    rw [Finset.sum_eq_single a₀ (fun b _ hb ↦
      False.elim (hb (Subtype.ext (mem_singleton.mp b.2))))
      (fun hm ↦ False.elim (hm (mem_univ a₀)))] at hsum
    exact hsum
  have hc1 : (c a₀).natAbs ≤ t :=
    (Finset.single_le_sum (fun x _ ↦ Nat.zero_le (c x).natAbs) (mem_univ a₀)).trans hc
  have hdvd : (n : ℤ) ∣ c a₀ := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; simpa [zsmul_eq_mul] using hsum1
  exact eq_zero_of_dvd_of_natAbs_lt hdvd (by omega)

/-- If `t + 1 ≤ n ≤ t ^ 2 / 2 + t` (`[NeZero n]`), then `q(ZMod n, t) = 1`. -/
theorem maxIndependentSize_zmod_eq_one {n t : ℕ} [NeZero n]
    (hn1 : t + 1 ≤ n) (hn2 : n ≤ t ^ 2 / 2 + t) :
    maxIndependentSize (ZMod n) t = 1 := by
  apply le_antisymm
  · refine maxIndependentSize_le fun A hA ↦ ?_
    by_contra hlt
    have hbound := indepBound_le_card_of_isIndependent (Finset.card_pos.mp (by omega)) hA
    have hmono := indepBound_mono_left t (by omega : 2 ≤ #A)
    dsimp only at hmono; rw [indepBound_two_left] at hmono; rw [ZMod.card n] at hbound; omega
  · simpa using le_maxIndependentSize (isIndependent_zmod_singleton_one hn1)

/-- For even `t ≥ 2` and `n ≥ t ^ 2 / 2 + t + 1`, `{t / 2, t / 2 + 1}` is `t`-independent in
`ZMod n`. -/
theorem isIndependent_zmod_pair_half_succ {n t : ℕ} (ht : 2 ≤ t) (ht_ev : Even t)
    (hn : t ^ 2 / 2 + t + 1 ≤ n) :
    IsIndependent (ZMod n) t {((t / 2 : ℕ) : ZMod n), ((t / 2 + 1 : ℕ) : ZMod n)} := by
  obtain ⟨k, rfl⟩ := ht_ev
  have hk : 1 ≤ k := by omega
  have h2k : (k + k) / 2 = k := by omega
  have hn_bound : 2 * k ^ 2 + 2 * k + 1 ≤ n := by
    rw [show (k + k) ^ 2 = 2 * (2 * k ^ 2) by ring, Nat.mul_div_cancel_left _ (by omega)] at hn
    omega
  have hne : (k : ZMod n) ≠ ((k + 1 : ℕ) : ZMod n) := zmod_natCast_ne_succ (by nlinarith) k
  rw [h2k]
  refine isIndependent_zmod_pair_of hne fun x y hnorm hdvd ↦ ?_
  have hlt : (x * (k : ℤ) + y * ((k + 1 : ℕ) : ℤ)).natAbs < n := by
    obtain ⟨hxlo, hxhi⟩ := int_bounds_natAbs x; obtain ⟨hylo, hyhi⟩ := int_bounds_natAbs y
    have hxy : (x.natAbs : ℤ) + y.natAbs ≤ 2 * k := by omega
    have hnz : 2 * (k : ℤ) * (k + 1) < n := by exact_mod_cast (by nlinarith : 2 * k * (k + 1) < n)
    have : -(n : ℤ) < x * (k : ℤ) + y * ((k + 1 : ℕ) : ℤ) ∧
        x * (k : ℤ) + y * ((k + 1 : ℕ) : ℤ) < n := by push_cast; constructor <;> nlinarith
    omega
  have hsum_z : x * (k : ℤ) + y * ((k + 1 : ℕ) : ℤ) = 0 := eq_zero_of_dvd_of_natAbs_lt hdvd hlt
  have hx_eq : x = (x + y) * ((k : ℤ) + 1) := by push_cast at hsum_z; linarith
  have hy_eq : y = -(x + y) * (k : ℤ) := by push_cast at hsum_z; linarith
  have hsum0 : x + y = 0 := by
    by_contra hne0
    have hq_pos : 1 ≤ (x + y).natAbs := Int.natAbs_pos.mpr hne0
    have habs1 : x.natAbs = (x + y).natAbs * (k + 1) := by
      conv_lhs => rw [hx_eq]
      rw [Int.natAbs_mul, show ((k : ℤ) + 1).natAbs = k + 1 by omega]
    have habs2 : y.natAbs = (x + y).natAbs * k := by
      conv_lhs => rw [hy_eq]
      rw [Int.natAbs_mul, Int.natAbs_neg, Int.natAbs_natCast]
    nlinarith
  exact ⟨by rw [hsum0, zero_mul] at hx_eq; exact hx_eq,
    by rw [hsum0, neg_zero, zero_mul] at hy_eq; exact hy_eq⟩

/-- For even `t ≥ 2` and `n ≥ t ^ 2 / 2 + t + 1` (`[NeZero n]`), `2 ≤ q(ZMod n, t)`. -/
theorem two_le_maxIndependentSize_zmod_even {n t : ℕ} [NeZero n] (ht : 2 ≤ t) (ht_ev : Even t)
    (hn : t ^ 2 / 2 + t + 1 ≤ n) :
    2 ≤ maxIndependentSize (ZMod n) t := by
  have hne : ((t / 2 : ℕ) : ZMod n) ≠ ((t / 2 + 1 : ℕ) : ZMod n) :=
    zmod_natCast_ne_succ (by omega) (t / 2)
  have hle := le_maxIndependentSize (isIndependent_zmod_pair_half_succ ht ht_ev hn)
  rwa [card_pair hne] at hle

/-- For odd `t ≥ 2` and `n = (t ^ 2 - 1) / 2 + t + 1` (`[NeZero n]`), `{1, t}` is `t`-independent
in `ZMod n`. -/
theorem isIndependent_zmod_pair_one_t {n t : ℕ} [NeZero n] (ht : 2 ≤ t) (ht_odd : Odd t)
    (hn : n = (t ^ 2 - 1) / 2 + t + 1) :
    IsIndependent (ZMod n) t {(1 : ZMod n), (t : ZMod n)} := by
  obtain ⟨k, rfl⟩ := ht_odd
  have hk : 1 ≤ k := by omega
  have hn_eq : n = 2 * (k + 1) ^ 2 := by
    have hsub : (2 * k + 1) ^ 2 - 1 = 2 * (2 * k ^ 2 + 2 * k) := by
      zify [show 1 ≤ (2 * k + 1) ^ 2 by nlinarith]; ring
    rw [hn, hsub, Nat.mul_div_cancel_left _ (by omega)]; ring
  have hne : ((1 : ℕ) : ZMod n) ≠ ((2 * k + 1 : ℕ) : ZMod n) := by
    simpa using zmod_one_ne_natCast (n := n) (k := 2 * k + 1) (by omega) (by rw [hn_eq]; nlinarith)
  rw [show (1 : ZMod n) = ((1 : ℕ) : ZMod n) by simp]
  refine isIndependent_zmod_pair_of hne fun x y hnorm hdvd ↦ ?_
  rw [Nat.cast_one, mul_one] at hdvd; obtain ⟨q, hq⟩ := hdvd
  have hbound : (x + y * ((2 * k + 1 : ℕ) : ℤ)).natAbs < 2 * n := by
    obtain ⟨hxlo, hxhi⟩ := int_bounds_natAbs x; obtain ⟨hylo, hyhi⟩ := int_bounds_natAbs y
    have hxy : (x.natAbs : ℤ) + y.natAbs ≤ 2 * k + 1 := by exact_mod_cast hnorm
    have hnz : ((2 * k + 1 : ℕ) : ℤ) ^ 2 < 2 * n := by
      exact_mod_cast (by rw [hn_eq]; nlinarith : (2 * k + 1) ^ 2 < 2 * n)
    have : -(2 * (n : ℤ)) < x + y * ((2 * k + 1 : ℕ) : ℤ) ∧
        x + y * ((2 * k + 1 : ℕ) : ℤ) < 2 * n := by push_cast at hnz ⊢; constructor <;> nlinarith
    omega
  have hq_cases : q = -1 ∨ q = 0 ∨ q = 1 := by
    have hq_lt : q.natAbs < 2 := by
      have : (n : ℤ).natAbs * q.natAbs < 2 * n := by rw [← Int.natAbs_mul, ← hq]; exact hbound
      rw [Int.natAbs_natCast] at this; have := NeZero.pos n; nlinarith
    omega
  have hlin : x + y * (2 * (k : ℤ) + 1) = q * (2 * ((k : ℤ) + 1) ^ 2) := by
    have hnz : (n : ℤ) = 2 * ((k : ℤ) + 1) ^ 2 := by exact_mod_cast hn_eq
    push_cast at hq; rw [hq, hnz, mul_comm]
  have hq_one : ∀ a b : ℤ, a.natAbs + b.natAbs ≤ 2 * k + 1 →
      a + b * (2 * (k : ℤ) + 1) = 2 * ((k : ℤ) + 1) ^ 2 → False := fun a b hab heq ↦ by
    rcases (by omega : b ≤ (k : ℤ) ∨ b = (k : ℤ) + 1 ∨ (k : ℤ) + 2 ≤ b) with hb | hb | hb
    · have : 3 * (k : ℤ) + 2 ≤ a := by nlinarith
      omega
    · have : a = (k : ℤ) + 1 := by rw [hb] at heq; linarith
      omega
    · have : a ≤ -(k : ℤ) := by nlinarith
      omega
  rcases hq_cases with rfl | rfl | rfl
  · exact False.elim (hq_one (-x) (-y) (by simpa using hnorm) (by linear_combination -hlin))
  · have hx_eq : x = -y * (2 * (k : ℤ) + 1) := by linarith
    have hy0 : y = 0 := by
      by_contra hne0
      have hx_abs : x.natAbs = y.natAbs * (2 * k + 1) := by
        rw [hx_eq, Int.natAbs_mul, Int.natAbs_neg,
          show (2 * (k : ℤ) + 1).natAbs = 2 * k + 1 by omega]
      have : 1 ≤ y.natAbs := Int.natAbs_pos.mpr hne0
      nlinarith
    rw [hy0, zero_mul, add_zero, zero_mul] at hlin; exact ⟨hlin, hy0⟩
  · exact False.elim (hq_one x y hnorm (by linear_combination hlin))

/-- For odd `t ≥ 2` and `n = (t ^ 2 - 1) / 2 + t + 1` (`[NeZero n]`), `q(ZMod n, t) = 2`. -/
theorem maxIndependentSize_zmod_eq_two_odd {n t : ℕ} [NeZero n] (ht : 2 ≤ t) (ht_odd : Odd t)
    (hn : n = (t ^ 2 - 1) / 2 + t + 1) :
    maxIndependentSize (ZMod n) t = 2 := by
  have hk_eq : (t ^ 2 - 1) / 2 = t ^ 2 / 2 := by
    obtain ⟨k, rfl⟩ := ht_odd
    rw [show (2 * k + 1) ^ 2 = 2 * (2 * k ^ 2 + 2 * k) + 1 by ring]; omega
  have hsq4 : 4 ≤ t ^ 2 := by nlinarith
  have hne : (1 : ZMod n) ≠ (t : ZMod n) := zmod_one_ne_natCast ht (by omega)
  apply le_antisymm
  · refine maxIndependentSize_le fun A hA ↦ ?_
    by_contra hlt
    have hbound := indepBound_le_card_of_isIndependent (Finset.card_pos.mp (by omega)) hA
    have hmono := indepBound_mono_left t (by omega : 3 ≤ #A)
    dsimp only at hmono
    have h3_gt : n < indepBound 3 t := by
      have hm1 : 1 ≤ (t - 1) / 2 := by have := Nat.odd_iff.mp ht_odd; omega
      have hlt_del : delannoyBound 1 ((t - 1) / 2) < delannoyBound 2 ((t - 1) / 2) := by
        rw [delannoyBound_one_left, delannoyBound_two_left]; nlinarith
      have hle_del : delannoyBound 2 ((t - 1) / 2) ≤ delannoyBound 3 ((t - 1) / 2) :=
        delannoyBound_mono_left _ (by omega : 2 ≤ 3)
      have h2 := indepBound_two_left t
      rw [indepBound_of_odd ht_odd, show (2 - 1 : ℕ) = 1 by rfl] at h2
      rw [indepBound_of_odd ht_odd, show (3 - 1 : ℕ) = 2 by rfl]; omega
    rw [ZMod.card n] at hbound; omega
  · have hle := le_maxIndependentSize (isIndependent_zmod_pair_one_t ht ht_odd hn)
    rwa [card_pair hne] at hle

/-- `q(ZMod 19, 5) = 1 < 2 = q(ZMod 18, 5)`, witnessing non-monotonicity of `q(ZMod n, 5)`. -/
theorem maxIndependentSize_zmod_19_five :
    maxIndependentSize (ZMod 19) 5 = 1 ∧
      maxIndependentSize (ZMod 18) 5 = 2 ∧
      ¬ Monotone (fun n ↦ maxIndependentSize (ZMod n) 5) := by
  have h18 : maxIndependentSize (ZMod 18) 5 = 2 :=
    maxIndependentSize_zmod_eq_two_odd (n := 18) (t := 5) (by omega) (by decide) (by decide)
  have hinv : ∀ a : ZMod 19, a ≠ 0 → ∃ u : ZMod 19, u * a = 1 := by decide
  have hrel : ∀ b : ZMod 19, b ≠ 0 → b ≠ 1 →
      ∃ p ∈ ([((2 : ℤ), (-1 : ℤ)), (3, -1), (4, -1), (-1, 4), (1, 3), (2, -3),
        (3, 2), (1, 2), (1, -2), (3, -2), (2, 3), (1, -3), (-1, -4),
        (4, 1), (3, 1), (2, 1), (1, 1)] : List (ℤ × ℤ)),
        p.1.natAbs + p.2.natAbs ≤ 5 ∧ p.1 ≠ 0 ∧
          (p.1 : ZMod 19) + (p.2 : ZMod 19) * b = 0 := by decide
  have h19 : maxIndependentSize (ZMod 19) 5 = 1 := by
    apply le_antisymm
    · refine maxIndependentSize_le fun A hA ↦ ?_
      by_contra hlt
      obtain ⟨B, hBA, hBcard⟩ := Finset.exists_subset_card_eq (by omega : 2 ≤ #A)
      have hBind : IsIndependent (ZMod 19) 5 B := hA.subset hBA
      obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hBcard
      have h0not : (0 : ZMod 19) ∉ ({a, b} : Finset (ZMod 19)) := hBind.zero_notMem (by omega)
      have ha0 : a ≠ 0 := fun h ↦ h0not (by simp [h])
      have hb0 : b ≠ 0 := fun h ↦ h0not (by simp [h])
      obtain ⟨u, hua⟩ := hinv a ha0
      have hub0 : u * b ≠ 0 := fun h ↦ hb0 <| by
        calc b = 1 * b := (one_mul b).symm
          _ = (u * a) * b := by rw [hua]
          _ = a * (u * b) := by ring
          _ = 0 := by rw [h, mul_zero]
      have hub1 : u * b ≠ 1 := fun h ↦ hab <| by
        calc a = a * 1 := (mul_one a).symm
          _ = a * (u * b) := by rw [h]
          _ = (u * a) * b := by ring
          _ = b := by rw [hua, one_mul]
      obtain ⟨⟨c₁, c₂⟩, _, hnorm, hc1_ne, heq⟩ := hrel (u * b) hub0 hub1
      let x₁ : ({a, b} : Finset (ZMod 19)) := ⟨a, mem_insert_self _ _⟩
      let x₂ : ({a, b} : Finset (ZMod 19)) := ⟨b, mem_insert_of_mem (mem_singleton_self _)⟩
      have hx12 : x₁ ≠ x₂ := fun h ↦ hab (congrArg Subtype.val h)
      have huniv : (univ : Finset ({a, b} : Finset (ZMod 19))) = {x₁, x₂} := by
        ext ⟨v, hv⟩; simp only [mem_insert, mem_singleton] at hv
        rcases hv with rfl | rfl <;> simp [x₁, x₂]
      let c : ({a, b} : Finset (ZMod 19)) → ℤ := fun x ↦ if x = x₁ then c₁ else c₂
      have hsum : ∑ x : ({a, b} : Finset (ZMod 19)), c x • (x : ZMod 19) = 0 := by
        rw [huniv, sum_pair hx12]
        simp only [c, ↓reduceIte, ne_comm.mp hx12, x₁, x₂, zsmul_eq_mul]
        calc (c₁ : ZMod 19) * a + (c₂ : ZMod 19) * b
            = (c₁ : ZMod 19) * a + (c₂ : ZMod 19) * ((u * a) * b) := by rw [hua, one_mul]
          _ = a * ((c₁ : ZMod 19) + (c₂ : ZMod 19) * (u * b)) := by ring
          _ = 0 := by rw [heq, mul_zero]
      have hc_le : ∑ x : ({a, b} : Finset (ZMod 19)), (c x).natAbs ≤ 5 := by
        rw [huniv, sum_pair hx12]
        simpa [c, ↓reduceIte, ne_comm.mp hx12] using hnorm
      have h0 := hBind c hsum hc_le x₁
      simp only [c, ↓reduceIte] at h0
      exact hc1_ne h0
    · simpa using
        le_maxIndependentSize (isIndependent_zmod_singleton_one (n := 19) (t := 5) (by omega))
  refine ⟨h19, h18, fun hmono ↦ ?_⟩
  have hle : maxIndependentSize (ZMod 18) 5 ≤ maxIndependentSize (ZMod 19) 5 :=
    hmono (by omega : 18 ≤ 19)
  omega

end CyclicMonotone

section TightIndependence

/-- A nonempty `t`-independent subset `A` (`1 ≤ t`) of a finite abelian group `G` is **tight**
if `Fintype.card G = indepBound #A t`. -/
def IsTightIndependent (G : Type*) [AddCommGroup G] [Fintype G] (t : ℕ) (A : Finset G) : Prop :=
  IsIndependent G t A ∧ A.Nonempty ∧ 1 ≤ t ∧ Fintype.card G = indepBound #A t

/-- Definitional unfolding of `IsTightIndependent`. -/
theorem isTightIndependent_def (G : Type*) [AddCommGroup G] [Fintype G] (t : ℕ) (A : Finset G) :
    IsTightIndependent G t A =
      (IsIndependent G t A ∧ A.Nonempty ∧ 1 ≤ t ∧ Fintype.card G = indepBound #A t) :=
  rfl

/-- Logical characterization of `IsTightIndependent`. -/
@[simp]
theorem isTightIndependent_iff {G : Type*} [AddCommGroup G] [Fintype G] {t : ℕ} {A : Finset G} :
    IsTightIndependent G t A ↔
      IsIndependent G t A ∧ A.Nonempty ∧ 1 ≤ t ∧ Fintype.card G = indepBound #A t :=
  Iff.rfl

/-- `{1}` is a tight `1`-independent set in `ZMod 2`. -/
theorem isTightIndependent_zmod_two_one :
    IsTightIndependent (ZMod 2) 1 {(1 : ZMod 2)} := by
  refine ⟨isIndependent_zmod_singleton_one (n := 2) (t := 1) le_rfl, singleton_nonempty _, le_rfl,
    ?_⟩
  rw [ZMod.card 2, card_singleton, indepBound_one_left 1]

/-- For `1 ≤ m`, `{1, 2, ..., m}` is a tight `2`-independent set in `ZMod (2 * m + 1)`. -/
theorem isTightIndependent_zmod_Icc_two {m : ℕ} (hm : 1 ≤ m) :
    IsTightIndependent (ZMod (2 * m + 1)) 2
      ((Finset.Icc 1 m).image (Nat.cast : ℕ → ZMod (2 * m + 1))) := by
  let n := 2 * m + 1; have : NeZero n := ⟨by omega⟩
  let A := (Finset.Icc 1 m).image (Nat.cast : ℕ → ZMod n)
  have hinj : Set.InjOn (Nat.cast : ℕ → ZMod n) (Finset.Icc 1 m) := fun a ha b hb hab ↦ by
    simp only [mem_coe, mem_Icc] at ha hb
    rw [← ZMod.val_natCast_of_lt (by omega : a < n),
      ← ZMod.val_natCast_of_lt (by omega : b < n), hab]
  have hcard : #A = m := by rw [card_image_of_injOn hinj, Nat.card_Icc]; omega
  have hind : IsIndependent (ZMod n) 2 A := by
    rw [isIndependent_two_iff]; refine ⟨?_, ?_, ?_⟩
    · intro h0; obtain ⟨k, hk, hkz⟩ := mem_image.mp h0; rw [mem_Icc] at hk
      rw [ZMod.natCast_eq_zero_iff] at hkz; exact Nat.not_dvd_of_pos_of_lt hk.1 (by omega) hkz
    · intro a ha h2a; obtain ⟨k, hk, rfl⟩ := mem_image.mp ha; rw [mem_Icc] at hk
      have hdvd : n ∣ 2 * k := by
        rw [← ZMod.natCast_eq_zero_iff]; simpa [two_nsmul, two_mul] using h2a
      exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega) hdvd
    · rw [disjoint_left]; intro a ha hneg
      obtain ⟨k₁, hk₁, rfl⟩ := mem_image.mp ha; obtain ⟨b, hb, hba⟩ := mem_image.mp hneg
      obtain ⟨k₂, hk₂, rfl⟩ := mem_image.mp hb; rw [mem_Icc] at hk₁ hk₂
      have hdvd : n ∣ k₁ + k₂ := by
        rw [← ZMod.natCast_eq_zero_iff]; push_cast; exact eq_neg_iff_add_eq_zero.mp hba.symm
      exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega) hdvd
  refine ⟨hind, ⟨(1 : ZMod n), mem_image.mpr ⟨1, mem_Icc.mpr ⟨le_rfl, hm⟩, rfl⟩⟩, by omega, ?_⟩
  rw [ZMod.card n, hcard, indepBound_of_even (by decide : Even 2), show 2 / 2 = 1 by rfl,
    delannoyBound_one_right]

/-- For `1 ≤ m`, `{1, 3, ..., 2 * m - 1}` is a tight `3`-independent set in `ZMod (4 * m)`. -/
theorem isTightIndependent_zmod_odd_Ico_three {m : ℕ} [NeZero m] (hm : 1 ≤ m) :
    IsTightIndependent (ZMod (4 * m)) 3
      ((Finset.range m).image fun i ↦ ((2 * i + 1 : ℕ) : ZMod (4 * m))) := by
  have hev : Even (4 * m) := ⟨2 * m, by ring⟩
  have hset : ((Finset.range m).image fun i ↦ ((2 * i + 1 : ℕ) : ZMod (4 * m))) =
      oddLtHalfSet (4 * m) := by
    rw [oddLtHalfSet_def]; ext x; simp only [mem_image, mem_range, mem_filter]
    exact ⟨fun ⟨i, hi, heq⟩ ↦ ⟨2 * i + 1, ⟨by omega, by omega, by omega⟩, heq⟩,
      fun ⟨k, ⟨_, _, _⟩, heq⟩ ↦ ⟨k / 2, by omega, by rwa [show 2 * (k / 2) + 1 = k by omega]⟩⟩
  have hcard : #((Finset.range m).image fun i ↦ ((2 * i + 1 : ℕ) : ZMod (4 * m))) = m := by
    rw [hset, card_oddLtHalfSet hev]; omega
  refine ⟨hset ▸ isIndependent_oddLtHalfSet (n := 4 * m) hev,
    ⟨((1 : ℕ) : ZMod (4 * m)), mem_image.mpr ⟨0, mem_range.mpr hm, by simp⟩⟩, by omega, ?_⟩
  rw [ZMod.card (4 * m), hcard, indepBound_of_odd (by decide : Odd 3),
    show (3 - 1) / 2 = 1 by rfl, delannoyBound_one_right, delannoyBound_one_right]
  omega

/-- For `1 ≤ t`, `{1}` is a tight `t`-independent set in `ZMod (t + 1)`. -/
theorem isTightIndependent_zmod_singleton {t : ℕ} (ht : 1 ≤ t) :
    IsTightIndependent (ZMod (t + 1)) t {(1 : ZMod (t + 1))} := by
  refine ⟨isIndependent_zmod_singleton_one le_rfl, singleton_nonempty _, ht, ?_⟩
  rw [ZMod.card (t + 1), card_singleton, indepBound_one_left]

/-- For even `t ≥ 2`, `{t / 2, t / 2 + 1}` is a tight `t`-independent set in
`ZMod (t ^ 2 / 2 + t + 1)`. -/
theorem isTightIndependent_zmod_pair_even {t : ℕ} (ht : 2 ≤ t) (ht_ev : Even t) :
    IsTightIndependent (ZMod (t ^ 2 / 2 + t + 1)) t
      {((t / 2 : ℕ) : ZMod (t ^ 2 / 2 + t + 1)),
       ((t / 2 + 1 : ℕ) : ZMod (t ^ 2 / 2 + t + 1))} := by
  let n := t ^ 2 / 2 + t + 1; have : NeZero n := ⟨by omega⟩
  have hne : ((t / 2 : ℕ) : ZMod n) ≠ ((t / 2 + 1 : ℕ) : ZMod n) :=
    zmod_natCast_ne_succ (by dsimp [n]; omega) (t / 2)
  refine ⟨isIndependent_zmod_pair_half_succ ht ht_ev le_rfl, insert_nonempty _ _, by omega, ?_⟩
  rw [ZMod.card n, card_pair hne, indepBound_two_left]

/-- For odd `t ≥ 2`, `{1, t}` is a tight `t`-independent set in
`ZMod ((t ^ 2 - 1) / 2 + t + 1)`. -/
theorem isTightIndependent_zmod_pair_odd {t : ℕ} (ht : 2 ≤ t) (ht_odd : Odd t) :
    IsTightIndependent (ZMod ((t ^ 2 - 1) / 2 + t + 1)) t
      {(1 : ZMod ((t ^ 2 - 1) / 2 + t + 1)), (t : ZMod ((t ^ 2 - 1) / 2 + t + 1))} := by
  let n := (t ^ 2 - 1) / 2 + t + 1; have : NeZero n := ⟨by omega⟩
  have hsq : (t ^ 2 - 1) / 2 = t ^ 2 / 2 := by
    obtain ⟨k, rfl⟩ := ht_odd
    rw [show (2 * k + 1) ^ 2 = 2 * (2 * k ^ 2 + 2 * k) + 1 by ring]; omega
  have hsq4 : 4 ≤ t ^ 2 := by nlinarith
  have hne : (1 : ZMod n) ≠ (t : ZMod n) := zmod_one_ne_natCast ht (by dsimp [n]; omega)
  refine ⟨isIndependent_zmod_pair_one_t ht ht_odd rfl, insert_nonempty _ _, by omega, ?_⟩
  rw [ZMod.card n, card_pair hne, indepBound_two_left]; dsimp [n]; omega

/-- `{1, 7, 11}` is a tight `5`-independent set in `ZMod 38`. -/
theorem isTightIndependent_zmod_38_five :
    IsTightIndependent (ZMod 38) 5 ({1, 7, 11} : Finset (ZMod 38)) := by
  let A : Finset (ZMod 38) := {1, 7, 11}
  let a₁ : A := ⟨1, by decide⟩; let a₂ : A := ⟨7, by decide⟩; let a₃ : A := ⟨11, by decide⟩
  have huniv : (univ : Finset A) = {a₁, a₂, a₃} := by
    ext ⟨v, hv⟩; simp only [A, mem_insert, mem_singleton] at hv
    rcases hv with rfl | rfl | rfl <;> simp [a₁, a₂, a₃]
  have hind : IsIndependent (ZMod 38) 5 A := by
    intro c hsum hc a
    have hc' : (c a₁).natAbs + (c a₂).natAbs + (c a₃).natAbs ≤ 5 := by
      have h0 := hc; rw [huniv, sum_insert (by decide), sum_pair (by decide)] at h0; omega
    have hdvd : ((38 : ℕ) : ℤ) ∣ c a₁ + 7 * c a₂ + 11 * c a₃ := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      have hsum' := hsum; rw [huniv, sum_insert (by decide), sum_pair (by decide)] at hsum'
      change c a₁ • (1 : ZMod 38) + (c a₂ • (7 : ZMod 38) + c a₃ • (11 : ZMod 38)) = 0 at hsum'
      push_cast; simpa [zsmul_eq_mul, add_assoc, mul_comm] using hsum'
    obtain ⟨q, hq⟩ := hdvd
    have hq_cases : q = 0 ∨ q = 1 ∨ q = -1 := by
      have : (38 : ℤ) * q = c a₁ + 7 * c a₂ + 11 * c a₃ := hq.symm; omega
    have hc3 : c a₃ = -5 ∨ c a₃ = -4 ∨ c a₃ = -3 ∨ c a₃ = -2 ∨ c a₃ = -1 ∨ c a₃ = 0 ∨
        c a₃ = 1 ∨ c a₃ = 2 ∨ c a₃ = 3 ∨ c a₃ = 4 ∨ c a₃ = 5 := by omega
    have hzero : c a₁ = 0 ∧ c a₂ = 0 ∧ c a₃ = 0 := by
      rcases hq_cases with rfl | rfl | rfl <;>
        rcases hc3 with h3 | h3 | h3 | h3 | h3 | h3 | h3 | h3 | h3 | h3 | h3 <;> omega
    have ha_mem : a ∈ ({a₁, a₂, a₃} : Finset A) := by rw [← huniv]; exact mem_univ a
    rcases (by simpa using ha_mem : a = a₁ ∨ a = a₂ ∨ a = a₃) with rfl | rfl | rfl <;> tauto
  refine ⟨hind, ⟨1, by decide⟩, by omega, ?_⟩
  have hcard : #A = 3 := by decide
  rw [ZMod.card 38, hcard, indepBound_of_odd (by decide : Odd 5), show (5 - 1) / 2 = 2 by rfl,
    show 3 - 1 = 2 by rfl, delannoyBound_two_right, delannoyBound_two_right]; norm_num

end TightIndependence

section DualityTheorem

/-- Any integer vector `d : Fin m → ℤ` with `∑ i, |d i| ≤ 2 * s` can be decomposed as
`d = c₁ - c₂` with `c₁, c₂ ∈ intL1Ball m s`. -/
theorem exists_sub_intL1Ball_of_sum_le_two_mul (m s : ℕ) {d : Fin m → ℤ}
    (hd : ∑ i : Fin m, (d i).natAbs ≤ 2 * s) :
    ∃ c₁ c₂, c₁ ∈ intL1Ball m s ∧ c₂ ∈ intL1Ball m s ∧ d = c₁ - c₂ := by
  suffices h : ∀ n : ℕ, ∀ d : Fin m → ℤ,
      ∑ i : Fin m, (d i).natAbs = n → n ≤ 2 * s →
      ∃ c₁ c₂ : Fin m → ℤ,
        ∑ i : Fin m, (c₁ i).natAbs ≤ s ∧ ∑ i : Fin m, (c₂ i).natAbs ≤ s ∧
        d = c₁ - c₂ ∧ ∑ i : Fin m, (c₁ i).natAbs + ∑ i : Fin m, (c₂ i).natAbs ≤ n by
    obtain ⟨c₁, c₂, h1, h2, hdiff, _⟩ := h (∑ i : Fin m, (d i).natAbs) d rfl hd
    exact ⟨c₁, c₂, mem_intL1Ball.mpr h1, mem_intL1Ball.mpr h2, hdiff⟩
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro d hd_eq hn
    by_cases hle : n ≤ s
    · exact ⟨d, 0, hd_eq.le.trans hle, by simp, by simp, by simp [hd_eq]⟩
    · have hex : ∃ i₀ : Fin m, d i₀ ≠ 0 := by
        by_contra hall; push Not at hall
        have : ∑ i : Fin m, (d i).natAbs = 0 := sum_eq_zero fun i _ ↦ by simp [hall i]
        omega
      obtain ⟨i₀, hi₀⟩ := hex
      let sgn : ℤ := if 0 < d i₀ then 1 else -1
      let d' : Fin m → ℤ := Function.update d i₀ (d i₀ - sgn)
      have hsum_d' : ∑ i : Fin m, (d' i).natAbs = n - 1 := by
        have h1 := Finset.add_sum_erase (univ : Finset (Fin m)) (fun i ↦ (d i).natAbs)
          (mem_univ i₀)
        have h2 := Finset.add_sum_erase (univ : Finset (Fin m)) (fun i ↦ (d' i).natAbs)
          (mem_univ i₀)
        have heq : ∑ i ∈ univ.erase i₀, (d' i).natAbs = ∑ i ∈ univ.erase i₀, (d i).natAbs :=
          sum_congr rfl fun i hi ↦ by simp only [d', Function.update_of_ne (mem_erase.mp hi).1]
        have hstep : (d' i₀).natAbs + 1 = (d i₀).natAbs := by
          dsimp [d', sgn]; rw [Function.update_self]; split_ifs <;> omega
        omega
      obtain ⟨c₁', c₂', hc1', hc2', hdiff', htot'⟩ :=
        ih (n - 1) (by omega) d' hsum_d' (by omega)
      rcases (by omega : ∑ i : Fin m, (c₁' i).natAbs < s ∨
          ∑ i : Fin m, (c₂' i).natAbs < s) with hc1_lt | hc2_lt
      · let c₁ : Fin m → ℤ := Function.update c₁' i₀ (c₁' i₀ + sgn)
        have hsum_c1 : ∑ i : Fin m, (c₁ i).natAbs ≤ ∑ i : Fin m, (c₁' i).natAbs + 1 :=
          sum_natAbs_update_le c₁' i₀ (c₁' i₀ + sgn) (by dsimp [sgn]; split_ifs <;> omega)
        refine ⟨c₁, c₂', by omega, hc2', ?_, by omega⟩
        ext i; have hdi := congrFun hdiff' i
        by_cases hi : i = i₀
        · subst hi; simp only [d', c₁, Pi.sub_apply, Function.update_self] at hdi ⊢; omega
        · simp only [d', c₁, Pi.sub_apply, Function.update_of_ne hi] at hdi ⊢; exact hdi
      · let c₂ : Fin m → ℤ := Function.update c₂' i₀ (c₂' i₀ - sgn)
        have hsum_c2 : ∑ i : Fin m, (c₂ i).natAbs ≤ ∑ i : Fin m, (c₂' i).natAbs + 1 :=
          sum_natAbs_update_le c₂' i₀ (c₂' i₀ - sgn) (by dsimp [sgn]; split_ifs <;> omega)
        refine ⟨c₁', c₂, hc1', by omega, ?_, by omega⟩
        ext i; have hdi := congrFun hdiff' i
        by_cases hi : i = i₀
        · subst hi; simp only [d', c₂, Pi.sub_apply, Function.update_self] at hdi ⊢; omega
        · simp only [d', c₂, Pi.sub_apply, Function.update_of_ne hi] at hdi ⊢; exact hdi

/-- **Spanning–independence duality for even `t`**: if `A ⊆ G` has `spanningNumber G A = s ≥ 1`
and `independenceNumber G A = t ≥ 1` with `Even t`, then:
1. `delannoyBound #A (t / 2) ≤ Fintype.card G ≤ delannoyBound #A s`,
2. `t ≤ 2 * s`, and
3. `t = 2 * s ↔ IsPerfectSpanning G s A ↔ IsTightIndependent G t A`. -/
theorem spanning_independence_even_thm {G : Type*} [AddCommGroup G] [Fintype G]
    {s t : ℕ} (hs : 1 ≤ s) (ht : 1 ≤ t) (ht_ev : Even t) {A : Finset G}
    (hspan : spanningNumber G A = s) (hind : independenceNumber G A = t) :
    (delannoyBound #A (t / 2) ≤ Fintype.card G ∧ Fintype.card G ≤ delannoyBound #A s) ∧
      t ≤ 2 * s ∧
      ((t = 2 * s ↔ IsPerfectSpanning G s A) ∧
       (IsPerfectSpanning G s A ↔ IsTightIndependent G t A)) := by
  classical
  have hA_ne : A.Nonempty := nonempty_of_one_le_spanningNumber (hspan ▸ hs)
  have hIsSpan : IsSpanning G s A :=
    hspan ▸ spanningNumber_spec (exists_isSpanning_of_spanningNumber_ne_zero (by omega))
  have hIsInd : IsIndependent G t A := hind ▸ independenceNumber_spec hA_ne
  have hlow : delannoyBound #A (t / 2) ≤ Fintype.card G := by
    have hb := indepBound_le_card_of_isIndependent hA_ne hIsInd
    rwa [indepBound_of_even ht_ev] at hb
  have hup : Fintype.card G ≤ delannoyBound #A s := card_le_delannoyBound_of_isSpanning hIsSpan
  have hhalf_le : t / 2 ≤ s :=
    (delannoyBound_strictMono_right hA_ne.card_pos).le_iff_le.mp (hlow.trans hup)
  have ht_le_2s : t ≤ 2 * s := by
    have h2 : 2 * (t / 2) = t := Nat.mul_div_cancel' (even_iff_two_dvd.mp ht_ev); omega
  let e : Fin #A ≃ A := A.equivFin.symm
  let f : (Fin #A → ℤ) → G := fun c ↦ ∑ i : Fin #A, c i • (e i : G)
  have h12 : t = 2 * s → IsPerfectSpanning G s A := fun hts ↦ by
    rw [show t / 2 = s by omega] at hlow
    exact isPerfectSpanning_iff.mpr ⟨hIsSpan, le_antisymm hup hlow⟩
  have h23 : IsPerfectSpanning G s A → IsTightIndependent G t A := fun hperf ↦ by
    rw [isPerfectSpanning_iff] at hperf
    have hsurj : (intL1Ball #A s).image f = Finset.univ := by
      refine Finset.eq_univ_iff_forall.mpr fun g ↦ ?_
      obtain ⟨c, hc, hsum⟩ := (isSpanning_iff.mp hperf.1) g
      refine mem_image.mpr ⟨fun i ↦ c (e i), mem_intL1Ball.mpr ?_, ?_⟩
      · simpa [Equiv.sum_comp e (fun a : A ↦ (c a).natAbs)] using hc
      · simpa [f, Equiv.sum_comp e (fun a : A ↦ c a • (a : G))] using hsum
    have hinj : Set.InjOn f (intL1Ball #A s) := Finset.card_image_iff.mp
      (by rw [hsurj, card_univ, hperf.2, card_intL1Ball])
    have hInd2s : IsIndependent G (2 * s) A := fun c hsum hc a ↦ by
      let d : Fin #A → ℤ := fun i ↦ c (e i)
      have hd_norm : ∑ i : Fin #A, (d i).natAbs ≤ 2 * s := by
        simpa [d, Equiv.sum_comp e (fun x : A ↦ (c x).natAbs)] using hc
      obtain ⟨c₁, c₂, hc₁, hc₂, hdiff⟩ := exists_sub_intL1Ball_of_sum_le_two_mul #A s hd_norm
      have hf_eq : f c₁ = f c₂ := sub_eq_zero.mp <| calc
        f c₁ - f c₂ = ∑ i : Fin #A, (c₁ i - c₂ i) • (e i : G) := by
          simp only [f, sub_smul, Finset.sum_sub_distrib]
        _ = ∑ i : Fin #A, d i • (e i : G) := sum_congr rfl fun i _ ↦ by
          have hcon := congrFun hdiff i; simp only [Pi.sub_apply] at hcon; rw [← hcon]
        _ = ∑ x : A, c x • (x : G) := Equiv.sum_comp e (fun x : A ↦ c x • (x : G))
        _ = 0 := hsum
      have hd0 := congrFun hdiff (e.symm a)
      simp only [hinj hc₁ hc₂ hf_eq, Pi.sub_apply, sub_self] at hd0
      simpa [d] using hd0
    have h2s_le_t : 2 * s ≤ t := hind ▸ le_independenceNumber hA_ne hInd2s
    refine isTightIndependent_iff.mpr ⟨hIsInd, hA_ne, ht, ?_⟩
    rw [indepBound_of_even ht_ev, show t / 2 = s by omega, hperf.2]
  have h31 : IsTightIndependent G t A → t = 2 * s := fun htight ↦ by
    rw [isTightIndependent_iff] at htight
    have hcard_eq : Fintype.card G = delannoyBound #A (t / 2) := by
      rw [htight.2.2.2, indepBound_of_even ht_ev]
    have himg_univ : (intL1Ball #A (t / 2)).image f = Finset.univ := Finset.eq_univ_of_card _
      (by rw [card_image_of_injOn (injOn_intL1Ball_of_isIndependent hIsInd e), card_intL1Ball,
        ← hcard_eq])
    have hspan_half : IsSpanning G (t / 2) A := fun g ↦ by
      obtain ⟨c, hc, rfl⟩ := mem_image.mp (himg_univ ▸ mem_univ g)
      rw [mem_intL1Ball] at hc
      have hcomp1 := Equiv.sum_comp e (fun a : A ↦ (c (e.symm a)).natAbs)
      have hcomp2 := Equiv.sum_comp e (fun a : A ↦ c (e.symm a) • (a : G))
      simp only [Equiv.symm_apply_apply] at hcomp1 hcomp2
      exact ⟨fun a ↦ c (e.symm a), hcomp1.symm.trans_le hc, hcomp2.symm⟩
    have hs_le : s ≤ t / 2 := hspan ▸ spanningNumber_le hspan_half
    omega
  exact ⟨⟨hlow, hup⟩, ht_le_2s,
    ⟨fun h ↦ h12 h, fun h ↦ h31 (h23 h)⟩, ⟨fun h ↦ h23 h, fun h ↦ h12 (h31 h)⟩⟩

end DualityTheorem

section ExamplesOneAndThree

open scoped Pointwise

/-- The `5`-element subset `A = {1, 4, 6, 9, 11} ⊆ ZMod 25`. -/
def ex1Set : Finset (ZMod 25) := {1, 4, 6, 9, 11}

/-- Definitional unfolding of `ex1Set`. -/
theorem ex1Set_def : ex1Set = {1, 4, 6, 9, 11} := rfl

/-- `#ex1Set = 5`. -/
theorem card_ex1Set : #ex1Set = 5 := by decide

private lemma ex1_int_eq_zero {c₁ c₂ c₃ c₄ c₅ : ℤ}
    (hc : c₁.natAbs + c₂.natAbs + c₃.natAbs + c₄.natAbs + c₅.natAbs ≤ 3)
    (hdvd : (25 : ℤ) ∣ c₁ + 4 * c₂ + 6 * c₃ + 9 * c₄ + 11 * c₅) :
    c₁ = 0 ∧ c₂ = 0 ∧ c₃ = 0 ∧ c₄ = 0 ∧ c₅ = 0 := by
  obtain ⟨h1lo, h1hi⟩ := int_bounds_natAbs c₁; obtain ⟨h2lo, h2hi⟩ := int_bounds_natAbs c₂
  obtain ⟨h3lo, h3hi⟩ := int_bounds_natAbs c₃; obtain ⟨h4lo, h4hi⟩ := int_bounds_natAbs c₄
  obtain ⟨h5lo, h5hi⟩ := int_bounds_natAbs c₅
  set n₁ := c₁.natAbs; set n₂ := c₂.natAbs; set n₃ := c₃.natAbs
  set n₄ := c₄.natAbs; set n₅ := c₅.natAbs
  have h5_dvd : ((5 : ℕ) : ℤ) ∣ c₁ - c₂ + c₃ - c₄ + c₅ := by
    have h5 : (5 : ℤ) ∣ c₁ + 4 * c₂ + 6 * c₃ + 9 * c₄ + 11 * c₅ :=
      dvd_trans ⟨5, by norm_num⟩ hdvd
    have hdiff : (5 : ℤ) ∣ (c₁ + 4 * c₂ + 6 * c₃ + 9 * c₄ + 11 * c₅) -
        (c₁ - c₂ + c₃ - c₄ + c₅) := ⟨c₂ + c₃ + 2 * c₄ + 2 * c₅, by ring⟩
    simpa using dvd_sub h5 hdiff
  have hmod5 : c₁ - c₂ + c₃ - c₄ + c₅ = 0 := eq_zero_of_dvd_of_natAbs_lt h5_dvd <| by
    have : -((n₁ + n₂ + n₃ + n₄ + n₅ : ℕ) : ℤ) ≤ c₁ - c₂ + c₃ - c₄ + c₅ ∧
        c₁ - c₂ + c₃ - c₄ + c₅ ≤ (n₁ + n₂ + n₃ + n₄ + n₅ : ℕ) := by
      push_cast; constructor <;> linarith
    omega
  have hL_eq : c₁ + 4 * c₂ + 6 * c₃ + 9 * c₄ + 11 * c₅ = 5 * (c₂ + c₃ + 2 * c₄ + 2 * c₅) := by
    linarith
  rw [hL_eq, show (25 : ℤ) = 5 * 5 by norm_num] at hdvd
  obtain ⟨q, hq⟩ := Int.dvd_of_mul_dvd_mul_left (by norm_num) hdvd
  have hnc : (n₁ : ℤ) + n₂ + n₃ + n₄ + n₅ ≤ 3 := by exact_mod_cast hc
  have hq0 : q = 0 := by
    have : -(6 : ℤ) ≤ 5 * q ∧ 5 * q ≤ 6 := ⟨by linarith, by linarith⟩
    rcases (by omega : q = 0 ∨ q = -1 ∨ q = 1) with rfl | hq_nz
    · rfl
    · exfalso
      have h5_abs : (5 : ℤ) ≤ n₂ + n₃ + 2 * n₄ + 2 * n₅ := by
        rcases hq_nz with rfl | rfl <;> linarith
      have hc1_0 : c₁ = 0 := by
        have hle : (n₁ : ℤ) ≤ 0 := by linarith
        dsimp [n₁] at hle
        exact Int.natAbs_eq_zero.mp (by omega)
      have hne23 : c₂ + c₃ ≠ 0 := fun h0 ↦ by rcases hq_nz with rfl | rfl <;> omega
      have hn23_pos : (1 : ℤ) ≤ n₂ + n₃ := by
        by_contra hlt; have : n₂ = 0 ∧ n₃ = 0 := ⟨by omega, by omega⟩; apply hne23; linarith
      have hpar : 2 ∣ 5 * q - (c₄ + c₅) := ⟨c₂ + c₄, by linarith⟩
      have hodd5 : ¬ (2 : ℤ) ∣ 5 * q := by rcases hq_nz with rfl | rfl <;> decide
      have hodd45 : ¬ (2 : ℤ) ∣ c₄ + c₅ := fun h2 ↦ hodd5 (by simpa using dvd_add hpar h2)
      have hmod2 : (c₄ + c₅) % 2 ≠ 0 := fun hm ↦ hodd45 ⟨(c₄ + c₅) / 2, by omega⟩
      have hx_bnd : -(1 : ℤ) ≤ c₄ + c₅ ∧ c₄ + c₅ ≤ 1 := by
        have : -(2 : ℤ) ≤ c₄ + c₅ ∧ c₄ + c₅ ≤ 2 := ⟨by linarith, by linarith⟩; omega
      have h23_bnd : -(1 : ℤ) ≤ c₂ + c₃ ∧ c₂ + c₃ ≤ 1 := ⟨by linarith, by linarith⟩
      rcases hq_nz with rfl | rfl <;> linarith
  rw [hq0, mul_zero] at hq
  have heven : (2 : ℤ) ∣ (n₁ + n₂ + n₃ + n₄ + n₅ : ℕ) := by
    have hsub : (2 : ℤ) ∣ ((n₁ + n₂ + n₃ + n₄ + n₅ : ℕ) : ℤ) - (c₁ - c₂ + c₃ - c₄ + c₅) :=
      ⟨(if 0 ≤ c₁ then 0 else -c₁) + (if c₂ ≤ 0 then 0 else c₂) + (if 0 ≤ c₃ then 0 else -c₃) +
        (if c₄ ≤ 0 then 0 else c₄) + (if 0 ≤ c₅ then 0 else -c₅), by
        dsimp [n₁, n₂, n₃, n₄, n₅]; split_ifs <;> omega⟩
    rwa [hmod5, sub_zero] at hsub
  have hsum2 : (n₁ : ℤ) + n₂ + n₃ + n₄ + n₅ ≤ 2 := by
    obtain ⟨m, hm⟩ := heven; have hle3 : n₁ + n₂ + n₃ + n₄ + n₅ ≤ 3 := hc; omega
  have hc4_0 : c₄ = 0 := by
    by_contra hne4; have hn4 : (1 : ℤ) ≤ n₄ := by dsimp [n₄]; omega
    have : -(3 : ℤ) ≤ 4 * c₄ ∧ 4 * c₄ ≤ 3 := ⟨by linarith, by linarith⟩; omega
  have hc5_0 : c₅ = 0 := by
    by_contra hne5; have hn5 : (1 : ℤ) ≤ n₅ := by dsimp [n₅]; omega
    have : -(2 : ℤ) ≤ 3 * c₅ ∧ 3 * c₅ ≤ 2 := ⟨by linarith, by linarith⟩; omega
  rw [hc4_0, hc5_0] at hq hmod5
  have hc1_3 : c₁ = -2 * c₃ := by linarith
  have hc2_3 : c₂ = -c₃ := by linarith
  have ha1 : n₁ = 2 * n₃ := by dsimp [n₁, n₃]; rw [hc1_3, Int.natAbs_mul, Int.natAbs_neg]; rfl
  have ha2 : n₂ = n₃ := by dsimp [n₂, n₃]; rw [hc2_3, Int.natAbs_neg]
  have hc3_0 : c₃ = 0 := Int.natAbs_eq_zero.mp (by omega : n₃ = 0)
  exact ⟨by linarith, by linarith, hc3_0, hc4_0, hc5_0⟩

private lemma ex1Set_univ :
    (univ : Finset ex1Set) =
      {⟨1, by decide⟩, ⟨4, by decide⟩, ⟨6, by decide⟩, ⟨9, by decide⟩, ⟨11, by decide⟩} := by
  ext ⟨v, hv⟩; simp only [ex1Set_def, mem_insert, mem_singleton] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl <;> simp

/-- `ex1Set` is `3`-independent in `ZMod 25`. -/
theorem isIndependent_ex1 : IsIndependent (ZMod 25) 3 ex1Set := by
  let a₁ : ex1Set := ⟨1, by decide⟩; let a₂ : ex1Set := ⟨4, by decide⟩
  let a₃ : ex1Set := ⟨6, by decide⟩; let a₄ : ex1Set := ⟨9, by decide⟩
  let a₅ : ex1Set := ⟨11, by decide⟩
  intro c hsum hc a
  have hc' : (c a₁).natAbs + (c a₂).natAbs + (c a₃).natAbs + (c a₄).natAbs +
      (c a₅).natAbs ≤ 3 := by
    have h0 := hc
    rw [ex1Set_univ, sum_insert (by decide), sum_insert (by decide), sum_insert (by decide),
      sum_pair (by decide)] at h0
    dsimp only [a₁, a₂, a₃, a₄, a₅] at h0 ⊢; omega
  have hdvd : (25 : ℤ) ∣ c a₁ + 4 * c a₂ + 6 * c a₃ + 9 * c a₄ + 11 * c a₅ := by
    change ((25 : ℕ) : ℤ) ∣ _; rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    have hsum' := hsum
    rw [ex1Set_univ, sum_insert (by decide), sum_insert (by decide), sum_insert (by decide),
      sum_pair (by decide)] at hsum'
    change c a₁ • (1 : ZMod 25) + (c a₂ • (4 : ZMod 25) + (c a₃ • (6 : ZMod 25) +
      (c a₄ • (9 : ZMod 25) + c a₅ • (11 : ZMod 25)))) = 0 at hsum'
    push_cast; simpa [zsmul_eq_mul, add_assoc, mul_comm] using hsum'
  obtain ⟨h1, h2, h3, h4, h5⟩ := ex1_int_eq_zero hc' hdvd
  have ha_mem : a ∈ ({a₁, a₂, a₃, a₄, a₅} : Finset ex1Set) := by
    rw [← ex1Set_univ]; exact mem_univ a
  rcases (by simpa using ha_mem : a = a₁ ∨ a = a₂ ∨ a = a₃ ∨ a = a₄ ∨ a = a₅) with
    rfl | rfl | rfl | rfl | rfl <;> assumption

/-- The independence number of `ex1Set` in `ZMod 25` equals `3`. -/
theorem independenceNumber_ex1 : independenceNumber (ZMod 25) ex1Set = 3 := by
  have hne : ex1Set.Nonempty := ⟨1, by decide⟩
  rw [independenceNumber_eq_iff hne 3]
  refine ⟨isIndependent_ex1, fun h4 ↦ ?_⟩
  let c : ex1Set → ℤ := fun a ↦
    if a.1 = 1 then 1 else if a.1 = 4 then 2 else if a.1 = 9 then -1 else 0
  have hsum : ∑ a : ex1Set, c a • (a : ZMod 25) = 0 := by
    rw [ex1Set_univ, sum_insert (by decide), sum_insert (by decide), sum_insert (by decide),
      sum_pair (by decide)]; decide
  have hnorm : ∑ a : ex1Set, (c a).natAbs ≤ 4 := by
    rw [ex1Set_univ, sum_insert (by decide), sum_insert (by decide), sum_insert (by decide),
      sum_pair (by decide)]; decide
  have h0 := h4 c hsum hnorm ⟨1, by decide⟩; simp [c] at h0

/-- `q(ZMod 25, 3) = 5`. -/
theorem maxIndependentSize_zmod_25_three : maxIndependentSize (ZMod 25) 3 = 5 := by
  have hex : ∃ p, Nat.Prime p ∧ p ∣ 25 ∧ p % 6 = 5 := ⟨5, by decide, by decide, by decide⟩
  have hfind : Nat.find hex = 5 := by
    have hspec := Nat.find_spec hex
    exact ((Nat.dvd_prime (by decide : Nat.Prime 5)).mp
      (hspec.1.dvd_of_dvd_pow
        (show Nat.find hex ∣ 5 ^ 2 from by simpa using hspec.2.1))).resolve_left
      hspec.1.ne_one
  have h := maxIndependentSize_zmod_three_of_odd_exists_prime (n := 25) (by decide) hex
  dsimp only at h; rw [hfind] at h; simpa using h

/-- No `5`-element subset of `ZMod 25` is `t`-independent for `t ≥ 4`. -/
theorem no_higher_indep_card_five_zmod_25 {t : ℕ} (ht : 4 ≤ t) (A : Finset (ZMod 25))
    (hcard : #A = 5) :
    ¬ IsIndependent (ZMod 25) t A := by
  intro hA
  have hb := indepBound_le_card_of_isIndependent (Finset.card_pos.mp (by omega)) (hA.anti ht)
  rw [hcard, ZMod.card 25, indepBound_of_even (by decide : Even 4), show 4 / 2 = 2 by rfl,
    delannoyBound_two_right] at hb
  omega

/-- `ZMod n` (`[NeZero n]`) contains a `3`-independent subset of cardinality `5` if and only if
`n = 20 ∨ n = 22 ∨ n = 24 ∨ n = 25 ∨ n = 26 ∨ 28 ≤ n`. -/
theorem exists_three_independent_card_five_zmod_iff (n : ℕ) [NeZero n] :
    (∃ A : Finset (ZMod n), IsIndependent (ZMod n) 3 A ∧ #A = 5) ↔
      n = 20 ∨ n = 22 ∨ n = 24 ∨ n = 25 ∨ n = 26 ∨ 28 ≤ n := by
  have hge5_iff : (∃ A : Finset (ZMod n), IsIndependent (ZMod n) 3 A ∧ #A = 5) ↔
      5 ≤ maxIndependentSize (ZMod n) 3 := ⟨fun ⟨A, hA, hc⟩ ↦ hc ▸ le_maxIndependentSize hA,
    fun hle ↦ by
      obtain ⟨B, hcard, hB⟩ := maxIndependentSize_spec (G := ZMod n) 3
      obtain ⟨A, hAB, hA_card⟩ := Finset.exists_subset_card_eq (hcard.symm ▸ hle)
      exact ⟨A, hB.subset hAB, hA_card⟩⟩
  rw [hge5_iff]
  rcases Nat.even_or_odd n with hev | hodd
  · rw [maxIndependentSize_zmod_three_of_even hev]; obtain ⟨k, rfl⟩ := hev; omega
  · by_cases hex : ∃ p, Nat.Prime p ∧ p ∣ n ∧ p % 6 = 5
    · have hval := maxIndependentSize_zmod_three_of_odd_exists_prime hodd hex
      dsimp only at hval
      obtain ⟨p, hp_eq⟩ : ∃ p, p = Nat.find hex := ⟨_, rfl⟩
      have hp_spec := Nat.find_spec hex
      rw [← hp_eq] at hval hp_spec
      obtain ⟨hp_prime, hp_dvd, hp5⟩ := hp_spec
      have hp_ge5 : 5 ≤ p := by have := hp_prime.two_le; omega
      set x := (n / p) * ((p + 1) / 6)
      have hnp_mul : (n / p) * p = n := Nat.div_mul_cancel hp_dvd
      have hsix_eq : 6 * x = n + n / p := by
        have hp1 : 6 * ((p + 1) / 6) = p + 1 := by omega
        rw [show 6 * x = (n / p) * (6 * ((p + 1) / 6)) by dsimp [x]; ring, hp1, mul_add, mul_one,
          hnp_mul]
      have hnp_odd : Odd (n / p) := hodd.of_dvd_nat (Nat.div_dvd_of_dvd hp_dvd)
      have hn_mod : n % 2 = 1 := Nat.odd_iff.mp hodd
      rw [show maxIndependentSize (ZMod n) 3 = x from hval]
      constructor
      · intro hge5; by_contra hnot
        have hn_ne27 : n ≠ 27 := fun h27 ↦ by
          subst h27
          have hp3 := hp_prime.dvd_of_dvd_pow (by simpa using hp_dvd : p ∣ 3 ^ 3)
          have hp_eq3 := ((Nat.dvd_prime (by decide : Nat.Prime 3)).mp
            hp3).resolve_left hp_prime.ne_one
          omega
        have hn_lt25 : n < 25 := by omega
        have hnp_lt5 : n / p < 5 := by nlinarith
        rcases (by have := Nat.odd_iff.mp hnp_odd; omega : n / p = 1 ∨ n / p = 3) with h1 | h3
        · rw [h1, one_mul] at hnp_mul; dsimp [x] at hge5; rw [h1, one_mul, hnp_mul] at hge5; omega
        · rw [h3] at hnp_mul; have hp_eq5 : p = 5 := by omega
          dsimp [x] at hge5; rw [h3, hp_eq5] at hge5; omega
      · rintro (rfl | rfl | rfl | rfl | rfl | h28) <;>
          first
          | exact absurd hodd (by decide)
          | (have hdvd25 : p ∣ 5 ^ 2 := by simpa using hp_dvd
             have hp_eq5 := ((Nat.dvd_prime (by decide : Nat.Prime 5)).mp
               (hp_prime.dvd_of_dvd_pow hdvd25)).resolve_left hp_prime.ne_one
             dsimp [x]; rw [hp_eq5])
          | (have hnp_pos : 1 ≤ n / p := Nat.div_pos (Nat.le_of_dvd (by omega) hp_dvd) hp_prime.pos
             omega)
    · rw [maxIndependentSize_zmod_three_of_odd_not_exists_prime hodd hex]
      constructor
      · intro hge5; omega
      · rintro (rfl | rfl | rfl | rfl | rfl | h28) <;>
          first
          | exact absurd hodd (by decide)
          | exact absurd ⟨5, by decide, by decide, by decide⟩ hex
          | (have hn29 : n ≠ 29 := fun h29 ↦ hex ⟨29, by decide, h29 ▸ dvd_rfl, by decide⟩
             have := Nat.odd_iff.mp hodd; omega)

/-- The smallest odd integer `n` such that `ZMod n` contains a `3`-independent set of size `5`
is `n = 25`. -/
theorem ex1_min_odd_cyclic (n : ℕ) [NeZero n] (hodd : Odd n)
    (h : ∃ A : Finset (ZMod n), IsIndependent (ZMod n) 3 A ∧ #A = 5) :
    25 ≤ n := by
  rw [exists_three_independent_card_five_zmod_iff] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | h28 <;>
    first | exact absurd hodd (by decide) | exact le_rfl | omega

/-- The `2`-element subset `A = {3, 4} ⊆ ZMod 25`. -/
def ex3Set : Finset (ZMod 25) := {3, 4}

/-- Definitional unfolding of `ex3Set`. -/
theorem ex3Set_def : ex3Set = {3, 4} := rfl

/-- `#ex3Set = 2`. -/
theorem card_ex3Set : #ex3Set = 2 := by decide

/-- `ex3Set` is `3`-spanning in `ZMod 25`. -/
theorem isSpanning_ex3 : IsSpanning (ZMod 25) 3 ex3Set :=
  isSpanning_zmod_pair_succ (n := 25) (s := 3) (by omega) (by omega) (by decide)

/-- The spanning number of `ex3Set` in `ZMod 25` equals `3`. -/
theorem spanningNumber_ex3 : spanningNumber (ZMod 25) ex3Set = 3 := by
  rw [spanningNumber_eq_iff ⟨3, isSpanning_ex3⟩ 3]
  refine ⟨isSpanning_ex3, fun s' hs' hs_span ↦ ?_⟩
  have hbound := card_le_delannoyBound_of_isSpanning hs_span
  rw [ZMod.card 25, card_ex3Set] at hbound
  have hle : delannoyBound 2 s' ≤ delannoyBound 2 2 := delannoyBound_mono_right 2 (by omega)
  rw [delannoyBound_two_left] at hbound hle; norm_num at hle; nlinarith

/-- `p(ZMod 25, 3) = 2`. -/
theorem minSpanningSize_zmod_25_three : minSpanningSize (ZMod 25) 3 = 2 :=
  minSpanningSize_zmod_eq_two (n := 25) (s := 3) (by decide) (by decide)

/-- `p(ZMod n, 3) ≤ 2` if and only if `n ≤ 25` (`[NeZero n]`). -/
theorem exists_three_spanning_card_le_two_zmod_iff (n : ℕ) [NeZero n] :
    minSpanningSize (ZMod n) 3 ≤ 2 ↔ n ≤ 25 := by
  have hn1 := NeZero.pos n
  constructor
  · intro hle; by_contra h26
    have h3 := three_le_minSpanningSize_zmod (n := n) (s := 3) (by omega) (by omega); omega
  · intro hn25
    rcases (by omega : n = 1 ∨ (2 ≤ n ∧ n ≤ 7) ∨ (8 ≤ n ∧ n ≤ 25)) with rfl | h27 | h825
    · have h0 : IsSpanning (ZMod 1) 3 (∅ : Finset (ZMod 1)) :=
        fun g ↦ ⟨fun _ ↦ 0, by simp, Subsingleton.elim _ g⟩
      have hmin := minSpanningSize_le h0; simp only [card_empty] at hmin; omega
    · rw [minSpanningSize_zmod_eq_one h27.1 (by omega)]; omega
    · rw [minSpanningSize_zmod_eq_two (by omega) h825.2]

/-- `ZMod n` (`[NeZero n]`) contains a `3`-spanning subset of cardinality `2` if and only if
`2 ≤ n ∧ n ≤ 25`. -/
theorem exists_three_spanning_card_two_zmod_iff (n : ℕ) [NeZero n] :
    (∃ A : Finset (ZMod n), IsSpanning (ZMod n) 3 A ∧ #A = 2) ↔ 2 ≤ n ∧ n ≤ 25 := by
  constructor
  · rintro ⟨A, hA, hcard⟩
    have hn2 : 2 ≤ n := by have hle := hcard ▸ Finset.card_le_univ A; rwa [ZMod.card n] at hle
    exact ⟨hn2, (exists_three_spanning_card_le_two_zmod_iff n).mp (hcard ▸ minSpanningSize_le hA)⟩
  · rintro ⟨hn2, hn25⟩
    have hne : (3 : ZMod n) ≠ ((3 + 1 : ℕ) : ZMod n) := zmod_natCast_ne_succ hn2 3
    exact ⟨{(3 : ZMod n), ((3 + 1 : ℕ) : ZMod n)},
      isSpanning_zmod_pair_succ (n := n) (s := 3) (by omega) hn2 (by omega), card_pair hne⟩

/-- Every `5`-element `3`-independent subset `B` of `ZMod 25` agrees with `ex1Set` up to scaling
by a unit `u : (ZMod 25)ˣ` and negating individual elements. -/
theorem isIndependent_three_card_five_zmod_25_unique {B : Finset (ZMod 25)}
    (hB : IsIndependent (ZMod 25) 3 B) (hcard : #B = 5) :
    ∃ u : (ZMod 25)ˣ,
      (B ∪ B.image Neg.neg) =
        (ex1Set ∪ ex1Set.image Neg.neg).image (fun x ↦ (u : ZMod 25) * x) ∧
      ∀ a ∈ ex1Set,
        (((u : ZMod 25) * a ∈ B ∧ -((u : ZMod 25) * a) ∉ B) ∨
         (-((u : ZMod 25) * a) ∈ B ∧ (u : ZMod 25) * a ∉ B)) := by
  classical
  set S : Finset (ZMod 25) := B ∪ B.image Neg.neg
  have hB2 : IsIndependent (ZMod 25) 2 B := hB.anti (by omega)
  have hdisjB : Disjoint B (B.image Neg.neg) := (isIndependent_two_iff.mp hB2).2.2
  have hS_card : #S = 10 := by
    rw [show S = B ∪ B.image Neg.neg by rfl, card_union_neg_of_isIndependent hB2, hcard]
  have hS_ne : S.Nonempty := Finset.card_pos.mp (by omega)
  have hS_kl : S.IsKLFree 2 1 := isKLFree_two_one_union_neg_of_isIndependent hB
  rw [Finset.isKLFree_two_one_iff_isSumFree, Set.isSumFree_iff] at hS_kl
  have hSS_disj : Disjoint (S + S) S := by
    rw [disjoint_left]; intro z hzSS hzS
    obtain ⟨x, hx, y, hy, rfl⟩ := mem_add.mp hzSS
    exact hS_kl hx hy hzS
  have hSS_card_le : #(S + S) ≤ 15 := by
    have hu := (card_union_of_disjoint hSS_disj).symm ▸
      Finset.card_le_univ ((S + S) ∪ S)
    rw [ZMod.card 25, hS_card] at hu; omega
  have hSS_ne : (S + S).Nonempty := hS_ne.add hS_ne
  set H : Finset (ZMod 25) := (S + S).addStabilizer
  have h0H : (0 : ZMod 25) ∈ H := Finset.zero_mem_addStabilizer hSS_ne
  have hS_sub_SH : S ⊆ S + H := fun s hs ↦ mem_add.mpr ⟨s, hs, 0, h0H, add_zero s⟩
  have hSH_ge : 10 ≤ #(S + H) := hS_card ▸ Finset.card_le_card hS_sub_SH
  have hkneser := Finset.card_add_stabilizer_add_le hS_ne hS_ne
  change #(S + H) + #(S + H) ≤ #(S + S) + #H at hkneser
  have hH_ge : 5 ≤ #H := by omega
  have hH_dvd_SS : #H ∣ #(S + S) := Finset.card_addStabilizer_dvd_card hSS_ne
  have hH_le15 : #H ≤ 15 := (Nat.le_of_dvd hSS_ne.card_pos hH_dvd_SS).trans hSS_card_le
  let Hsub : AddSubgroup (ZMod 25) := AddAction.stabilizer (ZMod 25) (S + S)
  have hH_dvd_25 : #H ∣ 25 := by
    rw [Finset.card_addStabilizer_eq_natCard hSS_ne]
    exact ⟨Nat.card (ZMod 25 ⧸ Hsub), by
      have hc := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup Hsub
      rw [Nat.card_zmod] at hc
      linarith⟩
  have hH_eq5 : #H = 5 := by
    obtain ⟨k, hk⟩ := hH_dvd_25
    have hknz : k ≠ 0 := by intro h0; rw [h0, mul_zero] at hk; omega
    have hk_le5 : k ≤ 5 := by nlinarith
    rcases (by omega : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5) with rfl | rfl | rfl | rfl | rfl <;>
      omega
  have hSH_card : #(S + H) = 10 := by omega
  have hSH_eq : S + H = S := (Finset.eq_of_subset_of_card_le hS_sub_SH (by omega)).symm
  have hH_sub5 : ∀ h ∈ H, 5 • h = 0 := fun h hh ↦ by
    have hmem : h ∈ Hsub := (Finset.mem_addStabilizer_iff_mem_stabilizer hSS_ne).mp hh
    have hcard_stab : Nat.card Hsub = 5 := by
      rw [← Finset.card_addStabilizer_eq_natCard hSS_ne]; exact hH_eq5
    have hord : addOrderOf (⟨h, hmem⟩ : Hsub) ∣ 5 := by
      rw [← hcard_stab]; exact addOrderOf_dvd_natCard _
    obtain ⟨m, hm⟩ := hord
    have hns : (5 : ℕ) • (⟨h, hmem⟩ : Hsub) = 0 := by
      rw [hm, mul_nsmul, addOrderOf_nsmul_eq_zero, smul_zero]
    exact congrArg Subtype.val hns
  let H0 : Finset (ZMod 25) := {0, 5, 10, 15, 20}
  have hH_sub_H0 : H ⊆ H0 := fun h hh ↦ by
    have h5 := hH_sub5 h hh
    have hdvd : 25 ∣ 5 * h.val := by
      rw [← ZMod.natCast_eq_zero_iff]; simpa [nsmul_eq_mul, ZMod.natCast_zmod_val] using h5
    have hlt : h.val < 25 := ZMod.val_lt h
    have h5h : 5 ∣ h.val := by obtain ⟨q, hq⟩ := hdvd; exact ⟨q, by omega⟩
    have hv : h.val = 0 ∨ h.val = 5 ∨ h.val = 10 ∨ h.val = 15 ∨ h.val = 20 := by omega
    rw [← ZMod.natCast_zmod_val h]
    rcases hv with he | he | he | he | he <;> simp [H0, he]
  have hH_eq_H0 : H = H0 := Finset.eq_of_subset_of_card_le hH_sub_H0 (by rw [hH_eq5]; decide)
  let π : ZMod 25 →+* ZMod 5 := ZMod.castHom (by decide : 5 ∣ 25) (ZMod 5)
  have hker : ∀ z : ZMod 25, π z = 0 ↔ z ∈ H := fun z ↦ by
    rw [hH_eq_H0]
    have hlt : z.val < 25 := ZMod.val_lt z
    have hpi : π z = ((z.val : ℕ) : ZMod 5) := by
      rw [← ZMod.natCast_zmod_val z]; simp [π]
    rw [hpi, ZMod.natCast_eq_zero_iff]
    constructor
    · intro h5
      have hv : z.val = 0 ∨ z.val = 5 ∨ z.val = 10 ∨ z.val = 15 ∨ z.val = 20 := by omega
      rw [← ZMod.natCast_zmod_val z]
      rcases hv with he | he | he | he | he <;> simp [H0, he]
    · intro hz
      simp only [H0, mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl | rfl | rfl | rfl <;> decide
  obtain ⟨s₀, hs₀⟩ := hS_ne
  have hs₀_neg : -s₀ ∈ S := by
    rw [show S = B ∪ B.image Neg.neg by rfl] at hs₀ ⊢
    rcases mem_union.mp hs₀ with hsB | hsNeg
    · exact mem_union_right _ (mem_image.mpr ⟨s₀, hsB, rfl⟩)
    · obtain ⟨b, hb, hbeq⟩ := mem_image.mp hsNeg
      exact mem_union_left _ (by simpa [← hbeq] using hb)
  have hpi_ne : π s₀ ≠ 0 := fun h0 ↦ by
    have hs0H : s₀ ∈ H := (hker s₀).mp h0
    have hnegH : -s₀ ∈ H := by
      rw [hH_eq_H0] at hs0H ⊢
      simp only [H0, mem_insert, mem_singleton] at hs0H ⊢
      rcases hs0H with rfl | rfl | rfl | rfl | rfl <;> decide
    have h0S : (0 : ZMod 25) ∈ S := by
      rw [← hSH_eq]
      exact mem_add.mpr ⟨s₀, hs₀, -s₀, hnegH, add_neg_cancel s₀⟩
    exact hS_kl h0S h0S (by simpa using h0S)
  have hcop : Nat.Coprime (π s₀).val 25 := by
    have hlt5 : (π s₀).val < 5 := ZMod.val_lt (π s₀)
    have hpos5 : 0 < (π s₀).val :=
      Nat.pos_of_ne_zero fun hv ↦ hpi_ne ((ZMod.val_eq_zero (π s₀)).mp hv)
    have hc4 : (π s₀).val = 1 ∨ (π s₀).val = 2 ∨ (π s₀).val = 3 ∨ (π s₀).val = 4 := by omega
    rcases hc4 with h | h | h | h <;> rw [h] <;> decide
  let u : (ZMod 25)ˣ := ZMod.unitOfCoprime (π s₀).val hcop
  have hpi_u : π (u : ZMod 25) = π s₀ := by
    change π (((π s₀).val : ℕ) : ZMod 25) = π s₀
    simp only [map_natCast, ZMod.natCast_zmod_val]
  let E : Finset (ZMod 25) := ex1Set ∪ ex1Set.image Neg.neg
  let U : Finset (ZMod 25) := E.image (fun x ↦ (u : ZMod 25) * x)
  have hU_sub : U ⊆ S := fun z hz ↦ by
    obtain ⟨y, hy, hyz⟩ := mem_image.mp hz
    have hpi_y : π y = 1 ∨ π y = -1 := by
      have hE : ∀ x ∈ E, π x = 1 ∨ π x = -1 := by decide
      exact hE y hy
    have hz_in : ∀ t ∈ S, π z = π t → z ∈ S := fun t ht hpt ↦ by
      have hdiffH : z - t ∈ H := (hker (z - t)).mp (by rw [map_sub, hpt, sub_self])
      rw [← hSH_eq]
      exact mem_add.mpr ⟨t, ht, z - t, hdiffH, add_sub_cancel t z⟩
    rcases hpi_y with hy1 | hy1
    · exact hz_in s₀ hs₀ (by rw [← hyz, map_mul, hpi_u, hy1, mul_one])
    · exact hz_in (-s₀) hs₀_neg (by rw [← hyz, map_mul, hpi_u, hy1, mul_neg_one, map_neg])
  have hU_inj : Function.Injective (fun x : ZMod 25 ↦ (u : ZMod 25) * x) := fun _ _ hxy ↦
    u.isUnit.mul_left_cancel hxy
  have hU_card : #U = 10 := by
    rw [Finset.card_image_of_injective E hU_inj]
    decide
  have hSU : S = U := (Finset.eq_of_subset_of_card_le hU_sub (by omega)).symm
  refine ⟨u, hSU, fun a ha ↦ ?_⟩
  have huaS : (u : ZMod 25) * a ∈ S := by
    rw [hSU]
    exact mem_image.mpr ⟨a, mem_union_left _ ha, rfl⟩
  rw [show S = B ∪ B.image Neg.neg by rfl] at huaS
  rcases mem_union.mp huaS with hmemB | hmemNeg
  · refine Or.inl ⟨hmemB, fun hnegB ↦ ?_⟩
    exact Finset.disjoint_left.mp hdisjB hnegB (mem_image.mpr ⟨_, hmemB, rfl⟩)
  · obtain ⟨b, hbB, hbeq⟩ := mem_image.mp hmemNeg
    have hnb : -((u : ZMod 25) * a) ∈ B := by simpa [← hbeq] using hbB
    refine Or.inr ⟨hnb, fun hposB ↦ ?_⟩
    exact Finset.disjoint_left.mp hdisjB hposB hmemNeg

/-- A subset `A` of a finite abelian group `G` is a perfect `s`-spanning set if and only if
every `g : G` admits a unique coefficient vector `c : A → ℤ` with `∑ a, |c a| ≤ s` and
`∑ a, c a • (a : G) = g`. -/
theorem isPerfectSpanning_iff_unique_rep {G : Type*} [AddCommGroup G] [Fintype G]
    {s : ℕ} {A : Finset G} :
    IsPerfectSpanning G s A ↔
      ∀ g : G, ∃! c : A → ℤ, ∑ a : A, (c a).natAbs ≤ s ∧ ∑ a : A, c a • (a : G) = g := by
  classical
  let e : Fin #A ≃ A := A.equivFin.symm
  let f : (Fin #A → ℤ) → G := fun c ↦ ∑ i : Fin #A, c i • (e i : G)
  have hbij : ∀ c : A → ℤ, (∑ a : A, (c a).natAbs ≤ s ↔ (fun i ↦ c (e i)) ∈ intL1Ball #A s) ∧
      ∑ a : A, c a • (a : G) = f (fun i ↦ c (e i)) := fun c ↦ by
    rw [mem_intL1Ball]
    exact ⟨by rw [Equiv.sum_comp e (fun a : A ↦ (c a).natAbs)],
      (Equiv.sum_comp e (fun a : A ↦ c a • (a : G))).symm⟩
  constructor
  · intro hperf
    rw [isPerfectSpanning_iff] at hperf
    have hsurj : (intL1Ball #A s).image f = Finset.univ := by
      refine Finset.eq_univ_iff_forall.mpr fun g ↦ ?_
      obtain ⟨c, hc, hsum⟩ := (isSpanning_iff.mp hperf.1) g
      exact mem_image.mpr ⟨fun i ↦ c (e i), (hbij c).1.mp hc, (hbij c).2.symm.trans hsum⟩
    have hinj : Set.InjOn f (intL1Ball #A s) := Finset.card_image_iff.mp
      (by rw [hsurj, card_univ, hperf.2, card_intL1Ball])
    intro g
    obtain ⟨c₀, hc₀, hsum₀⟩ := (isSpanning_iff.mp hperf.1) g
    refine ⟨c₀, ⟨hc₀, hsum₀⟩, fun c ⟨hc, hsum⟩ ↦ ?_⟩
    have hf_eq : f (fun i ↦ c (e i)) = f (fun i ↦ c₀ (e i)) := by
      rw [← (hbij c).2, ← (hbij c₀).2, hsum, hsum₀]
    have hfun := hinj ((hbij c).1.mp hc) ((hbij c₀).1.mp hc₀) hf_eq
    ext a
    simpa using congrFun hfun (e.symm a)
  · intro huniq
    have hspan : IsSpanning G s A := fun g ↦ by
      obtain ⟨c, hc, _⟩ := huniq g
      exact ⟨c, hc⟩
    have hsurj : (intL1Ball #A s).image f = Finset.univ := by
      refine Finset.eq_univ_iff_forall.mpr fun g ↦ ?_
      obtain ⟨c, hc, hsum⟩ := (isSpanning_iff.mp hspan) g
      exact mem_image.mpr ⟨fun i ↦ c (e i), (hbij c).1.mp hc, (hbij c).2.symm.trans hsum⟩
    have hinj : Set.InjOn f (intL1Ball #A s) := fun x hx y hy hxy ↦ by
      let cx : A → ℤ := fun a ↦ x (e.symm a)
      let cy : A → ℤ := fun a ↦ y (e.symm a)
      have hx' : ∑ a : A, (cx a).natAbs ≤ s ∧ ∑ a : A, cx a • (a : G) = f x := by
        simpa [cx] using hbij cx |>.imp (fun h ↦ h.mpr (by simpa [cx] using hx)) id
      have hy' : ∑ a : A, (cy a).natAbs ≤ s ∧ ∑ a : A, cy a • (a : G) = f x := by
        have := hbij cy
        refine ⟨this.1.mpr (by simpa [cy] using hy), ?_⟩
        simpa [cy, hxy] using this.2
      obtain ⟨c₀, _, huc⟩ := huniq (f x)
      have hceq : cx = cy := (huc cx hx').trans (huc cy hy').symm
      ext i
      simpa [cx, cy] using congrFun hceq (e i)
    refine isPerfectSpanning_iff.mpr ⟨hspan, ?_⟩
    rw [← card_intL1Ball, ← Finset.card_image_iff.mpr hinj, hsurj, card_univ]

/-- No `2`-element subset of `ZMod 25` is `s`-spanning for `s < 3`. -/
theorem no_lt_three_spanning_card_two_zmod_25 {s : ℕ} (hs : s < 3) (A : Finset (ZMod 25))
    (hcard : #A = 2) : ¬ IsSpanning (ZMod 25) s A := by
  intro hA
  have hbound := card_le_delannoyBound_of_isSpanning hA
  have hle : delannoyBound 2 s ≤ delannoyBound 2 2 := delannoyBound_mono_right 2 (by omega)
  rw [ZMod.card 25, hcard] at hbound
  rw [delannoyBound_two_left] at hbound hle
  norm_num at hle
  omega

/-- `ex3Set` is a perfect `3`-spanning set in `ZMod 25`. -/
theorem isPerfectSpanning_ex3 : IsPerfectSpanning (ZMod 25) 3 ex3Set :=
  isPerfectSpanning_zmod_pair (s := 3) (by omega)

/-- `ex3Set` is a tight `6`-independent set in `ZMod 25`. -/
theorem isTightIndependent_ex3 : IsTightIndependent (ZMod 25) 6 ex3Set :=
  isTightIndependent_zmod_pair_even (t := 6) (by omega) (by decide)

/-- The independence number of `ex3Set` in `ZMod 25` equals `6`. -/
theorem independenceNumber_ex3 : independenceNumber (ZMod 25) ex3Set = 6 := by
  have hne : ex3Set.Nonempty := ⟨3, by decide⟩
  rw [independenceNumber_eq_iff hne 6]
  refine ⟨isTightIndependent_ex3.1, fun h7 ↦ ?_⟩
  have hb := indepBound_le_card_of_isIndependent hne h7
  rw [card_ex3Set, ZMod.card 25, indepBound_two_left] at hb; omega

/-- `q(ZMod 25, 6) = 2`. -/
theorem maxIndependentSize_zmod_25_six : maxIndependentSize (ZMod 25) 6 = 2 := by
  apply le_antisymm
  · refine maxIndependentSize_le fun A hA ↦ ?_
    by_contra hlt
    have hbound := indepBound_le_card_of_isIndependent (Finset.card_pos.mp (by omega)) hA
    have hmono := indepBound_mono_left 6 (by omega : 3 ≤ #A)
    dsimp only at hmono
    rw [indepBound_of_even (by decide : Even 6), show 6 / 2 = 3 by rfl, delannoyBound_succ_succ,
      delannoyBound_two_left, delannoyBound_two_right, delannoyBound_two_left] at hmono
    rw [ZMod.card 25] at hbound; omega
  · simpa [card_ex3Set] using le_maxIndependentSize isTightIndependent_ex3.1

end ExamplesOneAndThree

end Papers.arxiv_2406_04011
