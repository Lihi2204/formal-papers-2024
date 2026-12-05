module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ivan Titov, "Extending the Limit Theorem of Barmpalias and Lewis-Pye to all reals",
arXiv:2407.14445 (2024), https://arxiv.org/abs/2407.14445. Original paper copyright (c) 2024
the author, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import PaperLib.Computability.AlgorithmicRandomness.RealRandomness
public import Papers.arxiv_2407_14445.Defs

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Computability.PartrecCode
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Measure.NullMeasurable
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Computability.RE

/-!
# Left-c.e. Martin-Löf Randomness Transfer, Existence of $\Omega$, and Boundary Counterexamples

This module formalizes the left-c.e. Martin-Löf randomness and boundary infrastructure supporting
Section 1 of Ivan Titov, "Extending the Limit Theorem of Barmpalias and Lewis-Pye to all reals"
(`arXiv:2407.14445`), under standard Lean axioms:

- Strict below-bound and eventual constancy dichotomy for arbitrary left-c.e. approximations
  (`isLeftCEApprox_le`, `isLeftCEApprox_lt_or_eventually_eq`, `isLeftCEApprox_lt_of_irrational`),
  plus affine rescaling into `(0, 1)` preserving strict unit-interval left-c.e. approximations,
  Martin-Löf randomness, and difference quotients (`exists_strictUnitLeftCEApprox_affine`).
- Solovay / Kučera–Slaman upward transfer of `IsRealMartinLofRandom` under left-c.e. dominance
  (`isRealMartinLofRandom_of_leftCE_dom`) and the zero-limit criterion for non-randomness
  (`tendsto_quotient_eq_zero_iff_not_isRealMartinLofRandom`).
- Existence of an $\Omega$-like Martin-Löf random left-computable real in `(0, 1)` via the
  leftmost non-covered point of a $\Pi^0_1$ closed set of positive measure
  (`exists_isLeftComputableReal_and_isRealMartinLofRandom_Ioo`).
- Section 1 boundary counterexamples separating non-strict index comparisons and the left endpoint
  $q = 0$ from `SolovayRedWithConst` (`solovayRed_index_nonStrict_counterexample`,
  `solovayRed_zero_leftEndpoint_counterexample`).

## Main declarations

- `isLeftCEApprox_le`, `isLeftCEApprox_lt_or_eventually_eq`, `isLeftCEApprox_lt_of_irrational`,
  `exists_strictUnitLeftCEApprox_affine`.
- `isRealMartinLofRandom_of_leftCE_dom`,
  `tendsto_quotient_eq_zero_iff_not_isRealMartinLofRandom`.
- `exists_isLeftComputableReal_and_isRealMartinLofRandom_Ioo`.
- `solovayRed_index_nonStrict_counterexample`, `solovayRed_zero_leftEndpoint_counterexample`.

## Source correspondence

- `main.tex` (`arXiv:2407.14445`), Section 1:
  - `\label{Solovay-reducibility}`,
    `\label{eq:Solovay-reducibility}`: boundary counterexamples
    `solovayRed_index_nonStrict_counterexample` and
    `solovayRed_zero_leftEndpoint_counterexample`.
  - `\label{KS-LEFT-CE}`, `\label{BLP-LEFT-CE-index-form}`: affine rescaling
    `exists_strictUnitLeftCEApprox_affine`, upward randomness transfer
    `isRealMartinLofRandom_of_leftCE_dom`, zero-limit equivalence
    `tendsto_quotient_eq_zero_iff_not_isRealMartinLofRandom`, and $\Omega$-like witness
    `exists_isLeftComputableReal_and_isRealMartinLofRandom_Ioo`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2407_14445

open scoped Topology ENNReal
open Computability MeasureTheory

/-! ### Shared computability helpers -/

section ComputableHelpers

private lemma foldr_and_map_eq_all {β : Type*} (xs : List β) (p : β → Bool) :
    (xs.map p).foldr (· && ·) true = xs.all p := by
  induction xs with
  | nil => rfl
  | cons x xs ih => exact congrArg (p x && ·) ih

private lemma foldr_or_map_eq_any {β : Type*} (xs : List β) (p : β → Bool) :
    (xs.map p).foldr (· || ·) false = xs.any p := by
  induction xs with
  | nil => rfl
  | cons x xs ih => exact congrArg (p x || ·) ih

private lemma computable_list_all {α β : Type*} [Primcodable α] [Primcodable β]
    {L : α → List β} {P : α → β → Bool} (hL : Computable L) (hP : Computable₂ P) :
    Computable fun a ↦ (L a).all (P a) := by
  have hand : Primrec₂ fun (_ : List Bool) (sb : Bool × Bool) ↦ sb.1 && sb.2 :=
    Primrec₂.mk <| (Primrec.cond (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)
      (Primrec.const false)).of_eq fun x ↦ by cases x.2.1 <;> rfl
  exact ((Primrec.list_foldr Primrec.id (Primrec.const true) hand).to_comp.comp
    (Computable.list_map hL hP)).of_eq fun a ↦ foldr_and_map_eq_all (L a) (P a)

private lemma computable_list_any {α β : Type*} [Primcodable α] [Primcodable β]
    {L : α → List β} {P : α → β → Bool} (hL : Computable L) (hP : Computable₂ P) :
    Computable fun a ↦ (L a).any (P a) := by
  have hor : Primrec₂ fun (_ : List Bool) (sb : Bool × Bool) ↦ sb.1 || sb.2 :=
    Primrec₂.mk <| (Primrec.cond (Primrec.fst.comp Primrec.snd) (Primrec.const true)
      (Primrec.snd.comp Primrec.snd)).of_eq fun x ↦ by cases x.2.1 <;> rfl
  exact ((Primrec.list_foldr Primrec.id (Primrec.const false) hor).to_comp.comp
    (Computable.list_map hL hP)).of_eq fun a ↦ foldr_or_map_eq_any (L a) (P a)

private lemma computable_bool_or {α : Type*} [Primcodable α] {p q : α → Bool}
    (hp : Computable p) (hq : Computable q) : Computable fun x ↦ p x || q x :=
  (Computable.cond hp (Computable.const true) hq).of_eq fun x ↦ by cases p x <;> rfl

private lemma computable_rat_max : Computable₂ (Max.max : ℚ → ℚ → ℚ) := by
  classical
  exact Computable₂.mk <| (Computable.cond computablePred_rat_le.decide
    Computable.snd Computable.fst).of_eq fun p ↦ by
    by_cases h : p.1 ≤ p.2 <;> simp [h, le_of_not_ge]

private lemma computable_rat_min : Computable₂ (Min.min : ℚ → ℚ → ℚ) := by
  classical
  exact Computable₂.mk <| (Computable.cond computablePred_rat_le.decide
    Computable.fst Computable.snd).of_eq fun p ↦ by
    by_cases h : p.1 ≤ p.2 <;> simp [h, le_of_not_ge]

private lemma ofReal_two_inv_pow (n : ℕ) :
    ENNReal.ofReal ((2 : ℝ)⁻¹ ^ n) = (2 : ℝ≥0∞)⁻¹ ^ n := by
  rw [ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_inv_of_pos (by norm_num),
    ENNReal.ofReal_ofNat]

private lemma ennreal_two_inv_pow_mul_two (k : ℕ) :
    (2 : ℝ≥0∞)⁻¹ ^ (k + 1) * 2 = (2 : ℝ≥0∞)⁻¹ ^ k := by
  rw [pow_succ, mul_assoc, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top, mul_one]

private def encodeRatPrim (q : ℚ) : ℕ := @Encodable.encode ℚ Primcodable.toEncodable q

private lemma ofNat_encodeRatPrim (q : ℚ) : Denumerable.ofNat ℚ (encodeRatPrim q) = q :=
  @Denumerable.ofNat_encode ℚ _ q

private lemma exists_code_of_rePred {α : Type*} [Primcodable α] {p : α → Prop} (hp : REPred p) :
    ∃ c : Nat.Partrec.Code,
      ∀ a : α, p a ↔ (c.eval (@Encodable.encode α Primcodable.toEncodable a)).Dom := by
  obtain ⟨c, hc⟩ := Nat.Partrec.Code.exists_code.mp hp
  refine ⟨c, fun a ↦ ?_⟩
  have ha := congr_fun hc (@Encodable.encode α Primcodable.toEncodable a)
  simp only [Encodable.encodek] at ha
  rw [ha, Part.dom_iff_mem]; simp

end ComputableHelpers

/-! ### Strict below-bound and affine rescaling of left-c.e. approximations -/

section AffineRescaling

/-- Every term of a left-c.e. approximation `a` to `α` satisfies `(a n : ℝ) ≤ α`. -/
theorem isLeftCEApprox_le {a : ℕ → ℚ} {α : ℝ} (ha : IsLeftCEApprox a α) (n : ℕ) :
    (a n : ℝ) ≤ α := by
  obtain ⟨_, ha_mono, ha_tend⟩ := isLeftCEApprox_iff.mp ha
  exact ge_of_tendsto ha_tend
    ((Filter.eventually_ge_atTop n).mono fun _ hm ↦ Rat.cast_le.mpr (ha_mono hm))

/-- Any left-c.e. approximation `a` to `α` either stays strictly below `α` at every index or
reaches `α` at some index `N` and remains constant thereafter. -/
theorem isLeftCEApprox_lt_or_eventually_eq {a : ℕ → ℚ} {α : ℝ} (ha : IsLeftCEApprox a α) :
    (∀ n : ℕ, (a n : ℝ) < α) ∨ ∃ N : ℕ, α = (a N : ℝ) ∧ ∀ n ≥ N, a n = a N := by
  by_cases h : ∀ n : ℕ, (a n : ℝ) < α
  · exact Or.inl h
  · push Not at h
    obtain ⟨N, hN⟩ := h
    have hα : α = (a N : ℝ) := le_antisymm hN (isLeftCEApprox_le ha N)
    obtain ⟨_, ha_mono, _⟩ := isLeftCEApprox_iff.mp ha
    refine Or.inr ⟨N, hα, fun n hn ↦ Rat.cast_injective (α := ℝ) ?_⟩
    exact le_antisymm (hα ▸ isLeftCEApprox_le ha n) (Rat.cast_le.mpr (ha_mono hn))

/-- A left-c.e. approximation to an irrational real stays strictly below the limit at every index.
-/
theorem isLeftCEApprox_lt_of_irrational {a : ℕ → ℚ} {α : ℝ}
    (ha : IsLeftCEApprox a α) (hirr : Irrational α) (n : ℕ) : (a n : ℝ) < α := by
  rcases isLeftCEApprox_lt_or_eventually_eq ha with hlt | ⟨N, hEq, _⟩
  · exact hlt n
  · exact absurd ⟨a N, hEq.symm⟩ hirr

/-- Affine rescaling of strict left-c.e. approximations: given `a ↗ α` and `b ↗ β` with
`(a n : ℝ) < α` and `(b n : ℝ) < β` for all `n`, shifting by `pα, pβ : ℚ` and dividing by
`K > 0` places both limits into `(0, 1)` with strict unit-interval left-c.e. approximations,
preserving left-computability, real Martin-Löf randomness, and every difference quotient. -/
theorem exists_strictUnitLeftCEApprox_affine {a b : ℕ → ℚ} {α β : ℝ}
    (ha : IsLeftCEApprox a α) (hb : IsLeftCEApprox b β)
    (ha_lt : ∀ n : ℕ, (a n : ℝ) < α) (hb_lt : ∀ n : ℕ, (b n : ℝ) < β) :
    ∃ pα pβ K : ℚ, 0 < K ∧
      (α - (pα : ℝ)) / (K : ℝ) ∈ Set.Ioo (0 : ℝ) 1 ∧
      (β - (pβ : ℝ)) / (K : ℝ) ∈ Set.Ioo (0 : ℝ) 1 ∧
      IsStrictUnitLeftCEApprox (fun n ↦ (a n - pα) / K) ((α - (pα : ℝ)) / (K : ℝ)) ∧
      IsStrictUnitLeftCEApprox (fun n ↦ (b n - pβ) / K) ((β - (pβ : ℝ)) / (K : ℝ)) ∧
      IsLeftComputableReal ((α - (pα : ℝ)) / (K : ℝ)) ∧
      IsLeftComputableReal ((β - (pβ : ℝ)) / (K : ℝ)) ∧
      (IsRealMartinLofRandom ((α - (pα : ℝ)) / (K : ℝ)) ↔ IsRealMartinLofRandom α) ∧
      (IsRealMartinLofRandom ((β - (pβ : ℝ)) / (K : ℝ)) ↔ IsRealMartinLofRandom β) ∧
      ∀ n : ℕ,
        (((α - (pα : ℝ)) / (K : ℝ) - (((a n - pα) / K : ℚ) : ℝ)) /
          ((β - (pβ : ℝ)) / (K : ℝ) - (((b n - pβ) / K : ℚ) : ℝ))) =
        (α - (a n : ℝ)) / (β - (b n : ℝ)) := by
  obtain ⟨ha_comp, ha_mono, ha_tend⟩ := isLeftCEApprox_iff.mp ha
  obtain ⟨hb_comp, hb_mono, hb_tend⟩ := isLeftCEApprox_iff.mp hb
  let pα : ℚ := a 0
  let pβ : ℚ := b 0
  obtain ⟨K, hK_gt⟩ := exists_rat_gt (max (α - (pα : ℝ)) (β - (pβ : ℝ)))
  have hα_pos : 0 < α - (pα : ℝ) := sub_pos.mpr (ha_lt 0)
  have hβ_pos : 0 < β - (pβ : ℝ) := sub_pos.mpr (hb_lt 0)
  have hK_real : 0 < (K : ℝ) := hα_pos.trans_le ((le_max_left _ _).trans hK_gt.le)
  have hK : 0 < K := Rat.cast_pos.mp hK_real
  have hα_lt_K : α - (pα : ℝ) < (K : ℝ) := (le_max_left _ _).trans_lt hK_gt
  have hβ_lt_K : β - (pβ : ℝ) < (K : ℝ) := (le_max_right _ _).trans_lt hK_gt
  let a' : ℕ → ℚ := fun n ↦ (a n - pα) / K
  let b' : ℕ → ℚ := fun n ↦ (b n - pβ) / K
  let α' : ℝ := (α - (pα : ℝ)) / (K : ℝ)
  let β' : ℝ := (β - (pβ : ℝ)) / (K : ℝ)
  have ha'_approx : IsStrictUnitLeftCEApprox a' α' := by
    refine isStrictUnitLeftCEApprox_iff.mpr ⟨?_, ?_, fun n ↦ ⟨?_, ?_⟩, ?_⟩
    · exact computable_rat_div.comp (computable_rat_sub.comp ha_comp (Computable.const pα))
        (Computable.const K)
    · exact fun m n hmn ↦
        div_le_div_of_nonneg_right (sub_le_sub_right (ha_mono hmn) pα) hK.le
    · exact div_nonneg (sub_nonneg.mpr (ha_mono (Nat.zero_le n))) hK.le
    · simp only [a', α', Rat.cast_div, Rat.cast_sub]
      exact div_lt_div_of_pos_right (sub_lt_sub_right (ha_lt n) (pα : ℝ)) hK_real
    · simpa only [a', α', Rat.cast_div, Rat.cast_sub] using
        (ha_tend.sub tendsto_const_nhds).div_const (K : ℝ)
  have hb'_approx : IsStrictUnitLeftCEApprox b' β' := by
    refine isStrictUnitLeftCEApprox_iff.mpr ⟨?_, ?_, fun n ↦ ⟨?_, ?_⟩, ?_⟩
    · exact computable_rat_div.comp (computable_rat_sub.comp hb_comp (Computable.const pβ))
        (Computable.const K)
    · exact fun m n hmn ↦
        div_le_div_of_nonneg_right (sub_le_sub_right (hb_mono hmn) pβ) hK.le
    · exact div_nonneg (sub_nonneg.mpr (hb_mono (Nat.zero_le n))) hK.le
    · simp only [b', β', Rat.cast_div, Rat.cast_sub]
      exact div_lt_div_of_pos_right (sub_lt_sub_right (hb_lt n) (pβ : ℝ)) hK_real
    · simpa only [b', β', Rat.cast_div, Rat.cast_sub] using
        (hb_tend.sub tendsto_const_nhds).div_const (K : ℝ)
  have ha'_ce := isStrictUnitLeftCEApprox_iff.mp ha'_approx
  have hb'_ce := isStrictUnitLeftCEApprox_iff.mp hb'_approx
  have hα'_rand : IsRealMartinLofRandom α' ↔ IsRealMartinLofRandom α := by
    have hEq : α' = ((K⁻¹ : ℚ) : ℝ) * (α + ((-pα : ℚ) : ℝ)) := by
      simp only [α', Rat.cast_inv, Rat.cast_neg]; ring
    rw [hEq, isRealMartinLofRandom_mul_rat_pos_iff (inv_pos.mpr hK),
      isRealMartinLofRandom_add_rat_iff]
  have hβ'_rand : IsRealMartinLofRandom β' ↔ IsRealMartinLofRandom β := by
    have hEq : β' = ((K⁻¹ : ℚ) : ℝ) * (β + ((-pβ : ℚ) : ℝ)) := by
      simp only [β', Rat.cast_inv, Rat.cast_neg]; ring
    rw [hEq, isRealMartinLofRandom_mul_rat_pos_iff (inv_pos.mpr hK),
      isRealMartinLofRandom_add_rat_iff]
  refine ⟨pα, pβ, K, hK, ⟨div_pos hα_pos hK_real, (div_lt_one hK_real).mpr hα_lt_K⟩,
    ⟨div_pos hβ_pos hK_real, (div_lt_one hK_real).mpr hβ_lt_K⟩,
    ha'_approx, hb'_approx,
    isLeftComputableReal_iff.mpr ⟨a', ha'_ce.1, ha'_ce.2.1, ha'_ce.2.2.2⟩,
    isLeftComputableReal_iff.mpr ⟨b', hb'_ce.1, hb'_ce.2.1, hb'_ce.2.2.2⟩,
    hα'_rand, hβ'_rand, fun n ↦ ?_⟩
  have hKne : (K : ℝ) ≠ 0 := hK_real.ne'
  push_cast
  field_simp
  ring

end AffineRescaling

/-! ### Upward transfer of Martin-Löf randomness under left-c.e. dominance -/

section RandomnessTransfer

private def subInt (c d u v : ℚ) : List (ℚ × ℚ) :=
  bif !decide (u < v) then []
  else bif !decide (c < d) || decide (v ≤ c) || decide (d ≤ u) then [(u, v)]
  else (bif decide (u < c) then [(u, c)] else []) ++
    (bif decide (d < v) then [(d, v)] else [])

private lemma computable_subInt {α : Type*} [Primcodable α] {fc fd fu fv : α → ℚ}
    (hc : Computable fc) (hd : Computable fd) (hu : Computable fu) (hv : Computable fv) :
    Computable fun a ↦ subInt (fc a) (fd a) (fu a) (fv a) := by
  have hdisj := computable_bool_or
    (computable_bool_or (Primrec.not.to_comp.comp (computable_decide_rat_lt hc hd))
      (computable_decide_rat_le hv hc))
    (computable_decide_rat_le hd hu)
  have hleft := Computable.cond (computable_decide_rat_lt hu hc)
    (Computable.list_cons.comp (hu.pair hc) (Computable.const [])) (Computable.const [])
  have hright := Computable.cond (computable_decide_rat_lt hd hv)
    (Computable.list_cons.comp (hd.pair hv) (Computable.const [])) (Computable.const [])
  exact Computable.cond (Primrec.not.to_comp.comp (computable_decide_rat_lt hu hv))
    (Computable.const [])
    (Computable.cond hdisj (Computable.list_cons.comp (hu.pair hv) (Computable.const []))
      (Computable.list_append.comp hleft hright))

private lemma subInt_spec {c d u v : ℚ} {p : ℚ × ℚ} (hp : p ∈ subInt c d u v) :
    p.1 < p.2 ∧ Set.Ioo (p.1 : ℝ) (p.2 : ℝ) ⊆ Set.Ioo (u : ℝ) (v : ℝ) ∧
      Disjoint (Set.Ioo (p.1 : ℝ) (p.2 : ℝ)) (Set.Ioo (c : ℝ) (d : ℝ)) := by
  dsimp only [subInt] at hp
  by_cases huv : u < v
  · simp only [huv, decide_true, Bool.not_true, Bool.cond_false] at hp
    by_cases hdisj : ¬ (c < d) ∨ v ≤ c ∨ d ≤ u
    · have hb : (!decide (c < d) || decide (v ≤ c) || decide (d ≤ u)) = true := by
        rcases hdisj with h | h | h <;> simp [h]
      rw [hb, Bool.cond_true, List.mem_singleton] at hp; subst hp
      refine ⟨huv, subset_rfl, Set.disjoint_left.mpr fun x h1 h2 ↦ ?_⟩
      rcases hdisj with h | h | h
      · exact h (Rat.cast_lt.mp (h2.1.trans h2.2))
      · exact not_lt.mpr (Rat.cast_le.mpr h) (h2.1.trans h1.2)
      · exact not_lt.mpr (Rat.cast_le.mpr h) (h1.1.trans h2.2)
    · push Not at hdisj
      have hb : (!decide (c < d) || decide (v ≤ c) || decide (d ≤ u)) = false := by
        simp [hdisj.1, hdisj.2.1, hdisj.2.2]
      rw [hb, Bool.cond_false, List.mem_append] at hp
      rcases hp with hL | hR
      · by_cases huc : u < c
        · simp only [huc, decide_true, Bool.cond_true, List.mem_singleton] at hL; subst hL
          exact ⟨huc, Set.Ioo_subset_Ioo le_rfl (Rat.cast_le.mpr hdisj.2.1.le),
            Set.disjoint_left.mpr fun x h1 h2 ↦ not_lt.mpr h1.2.le h2.1⟩
        · simp [huc] at hL
      · by_cases hdv : d < v
        · simp only [hdv, decide_true, Bool.cond_true, List.mem_singleton] at hR; subst hR
          exact ⟨hdv, Set.Ioo_subset_Ioo (Rat.cast_le.mpr hdisj.2.2.le) le_rfl,
            Set.disjoint_left.mpr fun x h1 h2 ↦ not_lt.mpr h2.2.le h1.1⟩
        · simp [hdv] at hR
  · simp [huv] at hp

private lemma subInt_pairwise (c d u v : ℚ) :
    (subInt c d u v).Pairwise
      (fun p q ↦ Disjoint (Set.Ioo (p.1 : ℝ) (p.2 : ℝ)) (Set.Ioo (q.1 : ℝ) (q.2 : ℝ))) := by
  dsimp only [subInt]
  by_cases huv : u < v
  · simp only [huv, decide_true, Bool.not_true, Bool.cond_false]
    by_cases hdisj : ¬ (c < d) ∨ v ≤ c ∨ d ≤ u
    · have hb : (!decide (c < d) || decide (v ≤ c) || decide (d ≤ u)) = true := by
        rcases hdisj with h | h | h <;> simp [h]
      rw [hb]; simp
    · push Not at hdisj
      have hb : (!decide (c < d) || decide (v ≤ c) || decide (d ≤ u)) = false := by
        simp [hdisj.1, hdisj.2.1, hdisj.2.2]
      rw [hb]; simp only [Bool.cond_false]
      by_cases huc : u < c <;> by_cases hdv : d < v <;> simp [huc, hdv, hdisj.1.le]
  · simp [huv]

private lemma subInt_cover_of_irrational {c d u v : ℚ} {x : ℝ} (hirr : Irrational x)
    (hxuv : x ∈ Set.Ioo (u : ℝ) (v : ℝ)) (hxcd : x ∉ Set.Ioo (c : ℝ) (d : ℝ)) :
    ∃ p ∈ subInt c d u v, x ∈ Set.Ioo (p.1 : ℝ) (p.2 : ℝ) := by
  have huv : u < v := Rat.cast_lt.mp (hxuv.1.trans hxuv.2)
  dsimp only [subInt]
  simp only [huv, decide_true, Bool.not_true, Bool.cond_false]
  by_cases hdisj : ¬ (c < d) ∨ v ≤ c ∨ d ≤ u
  · have hb : (!decide (c < d) || decide (v ≤ c) || decide (d ≤ u)) = true := by
      rcases hdisj with h | h | h <;> simp [h]
    rw [hb, Bool.cond_true]; exact ⟨(u, v), List.mem_singleton_self _, hxuv⟩
  · push Not at hdisj
    have hb : (!decide (c < d) || decide (v ≤ c) || decide (d ≤ u)) = false := by
      simp [hdisj.1, hdisj.2.1, hdisj.2.2]
    rw [hb, Bool.cond_false]
    simp only [Set.mem_Ioo, not_and, not_lt] at hxcd
    rcases le_or_gt x (c : ℝ) with hxc | hcx
    · have hlt : x < (c : ℝ) := lt_of_le_of_ne hxc fun hEq ↦ hirr ⟨c, hEq.symm⟩
      have huc : u < c := Rat.cast_lt.mp (hxuv.1.trans hlt)
      refine ⟨(u, c), List.mem_append_left _ (by simp [huc]), hxuv.1, hlt⟩
    · have hdx : (d : ℝ) < x := lt_of_le_of_ne (hxcd hcx) fun hEq ↦ hirr ⟨d, hEq⟩
      have hdv : d < v := Rat.cast_lt.mp (hdx.trans hxuv.2)
      refine ⟨(d, v), List.mem_append_right _ (by simp [hdv]), hdx, hxuv.2⟩

private lemma pairwise_flatMap_disjoint
    {xs : List (ℚ × ℚ)} {g : ℚ × ℚ → List (ℚ × ℚ)}
    (hxs : xs.Pairwise (fun p q ↦ Disjoint (Set.Ioo (p.1 : ℝ) (p.2 : ℝ))
      (Set.Ioo (q.1 : ℝ) (q.2 : ℝ))))
    (hgp : ∀ p ∈ xs, (g p).Pairwise (fun a b ↦ Disjoint (Set.Ioo (a.1 : ℝ) (a.2 : ℝ))
      (Set.Ioo (b.1 : ℝ) (b.2 : ℝ))))
    (hgsub : ∀ p ∈ xs, ∀ q ∈ g p, Set.Ioo (q.1 : ℝ) (q.2 : ℝ) ⊆ Set.Ioo (p.1 : ℝ) (p.2 : ℝ)) :
    (xs.flatMap g).Pairwise
      (fun p q ↦ Disjoint (Set.Ioo (p.1 : ℝ) (p.2 : ℝ)) (Set.Ioo (q.1 : ℝ) (q.2 : ℝ))) := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    rw [List.pairwise_cons] at hxs
    rw [List.flatMap_cons, List.pairwise_append]
    refine ⟨hgp a List.mem_cons_self,
      ih hxs.2 (fun p hp ↦ hgp p (List.mem_cons_of_mem _ hp))
        (fun p hp ↦ hgsub p (List.mem_cons_of_mem _ hp)), fun x hx y hy ↦ ?_⟩
    rw [List.mem_flatMap] at hy
    rcases hy with ⟨b, hb, hyb⟩
    exact (hxs.1 b hb).mono (hgsub a List.mem_cons_self x hx)
      (hgsub b (List.mem_cons_of_mem _ hb) y hyb)

private def diffPrefix (u v : ℚ) (f : ℕ → ℚ × ℚ) : ℕ → List (ℚ × ℚ)
  | 0 => bif decide (u < v) then [(u, v)] else []
  | k + 1 => (diffPrefix u v f k).flatMap fun uv ↦ subInt (f k).1 (f k).2 uv.1 uv.2

private lemma computable_diffPrefix {α : Type*} [Primcodable α]
    {fu fv : α → ℚ} {ff : α → ℕ → ℚ × ℚ} {fk : α → ℕ}
    (hu : Computable fu) (hv : Computable fv) (hf : Computable₂ ff) (hk : Computable fk) :
    Computable fun a ↦ diffPrefix (fu a) (fv a) (ff a) (fk a) := by
  have hbase : Computable fun a ↦ bif decide (fu a < fv a) then [(fu a, fv a)] else [] :=
    Computable.cond (computable_decide_rat_lt hu hv)
      (Computable.list_cons.comp (hu.pair hv) (Computable.const [])) (Computable.const [])
  have hff : Computable fun q : (α × (ℕ × List (ℚ × ℚ))) × (ℚ × ℚ) ↦
      ff q.1.1 q.1.2.1 :=
    hf.comp (Computable.fst.comp Computable.fst)
      (Computable.fst.comp (Computable.snd.comp Computable.fst))
  have hstep : Computable₂ fun (a : α) (kl : ℕ × List (ℚ × ℚ)) ↦
      kl.2.flatMap fun uv ↦ subInt (ff a kl.1).1 (ff a kl.1).2 uv.1 uv.2 :=
    Computable₂.mk <| Primrec.list_flatten.to_comp.comp <|
      Computable.list_map (Computable.snd.comp Computable.snd) <| Computable₂.mk <|
        computable_subInt (Computable.fst.comp hff) (Computable.snd.comp hff)
          (Computable.fst.comp Computable.snd) (Computable.snd.comp Computable.snd)
  refine (Computable.nat_rec hk hbase hstep).of_eq fun a ↦ ?_
  dsimp only
  induction fk a with
  | zero => rfl
  | succ k ih => rw [diffPrefix, ← ih]

private lemma diffPrefix_spec (u v : ℚ) (f : ℕ → ℚ × ℚ) (k : ℕ) :
    (∀ p ∈ diffPrefix u v f k,
      p.1 < p.2 ∧ Set.Ioo (p.1 : ℝ) (p.2 : ℝ) ⊆ Set.Ioo (u : ℝ) (v : ℝ)) ∧
    (∀ j < k, ∀ p ∈ diffPrefix u v f k,
      Disjoint (Set.Ioo (p.1 : ℝ) (p.2 : ℝ)) (Set.Ioo ((f j).1 : ℝ) ((f j).2 : ℝ))) ∧
    ((diffPrefix u v f k).Pairwise fun p q ↦
      Disjoint (Set.Ioo (p.1 : ℝ) (p.2 : ℝ)) (Set.Ioo (q.1 : ℝ) (q.2 : ℝ))) := by
  induction k with
  | zero =>
    dsimp only [diffPrefix]
    by_cases huv : u < v <;> simp [huv]
  | succ k ih =>
    obtain ⟨ih_sub, ih_disj, ih_pw⟩ := ih
    refine ⟨fun p hp ↦ ?_, fun j hj p hp ↦ ?_, ?_⟩
    · rw [diffPrefix, List.mem_flatMap] at hp
      obtain ⟨uv, huv, hpuv⟩ := hp
      obtain ⟨h1, h2, _⟩ := subInt_spec hpuv
      exact ⟨h1, h2.trans (ih_sub uv huv).2⟩
    · rw [diffPrefix, List.mem_flatMap] at hp
      obtain ⟨uv, huv, hpuv⟩ := hp
      obtain ⟨_, h2, h3⟩ := subInt_spec hpuv
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hjk | rfl
      · exact (ih_disj j hjk uv huv).mono_left h2
      · exact h3
    · rw [diffPrefix]
      exact pairwise_flatMap_disjoint ih_pw
        (fun uv _ ↦ subInt_pairwise (f k).1 (f k).2 uv.1 uv.2)
        (fun uv _ q hq ↦ (subInt_spec hq).2.1)

private lemma diffPrefix_cover_of_irrational {u v : ℚ} {f : ℕ → ℚ × ℚ} {k : ℕ} {x : ℝ}
    (hirr : Irrational x) (hxuv : x ∈ Set.Ioo (u : ℝ) (v : ℝ))
    (hxnot : ∀ j < k, x ∉ Set.Ioo ((f j).1 : ℝ) ((f j).2 : ℝ)) :
    ∃ p ∈ diffPrefix u v f k, x ∈ Set.Ioo (p.1 : ℝ) (p.2 : ℝ) := by
  induction k with
  | zero =>
    have huv : u < v := Rat.cast_lt.mp (hxuv.1.trans hxuv.2)
    refine ⟨(u, v), by simp [diffPrefix, huv], hxuv⟩
  | succ k ih =>
    obtain ⟨uv, huv, hx_uv⟩ := ih fun j hj ↦ hxnot j (Nat.lt_succ_of_lt hj)
    obtain ⟨p, hp, hxp⟩ :=
      subInt_cover_of_irrational hirr hx_uv (hxnot k (Nat.lt_succ_self k))
    exact ⟨p, by rw [diffPrefix, List.mem_flatMap]; exact ⟨uv, huv, hp⟩, hxp⟩

private def rawIntOfCode (cR : Nat.Partrec.Code) (m s : ℕ) : ℚ × ℚ :=
  let p := Denumerable.ofNat (ℚ × ℚ) s.unpair.2
  bif (cR.evaln s.unpair.1 (@Encodable.encode (ℕ × ℚ × ℚ) Primcodable.toEncodable (m, p))).isSome
    && decide (p.1 < p.2)
  then p else (1, 0)

private lemma computable_rawIntOfCode (cR : Nat.Partrec.Code) :
    Computable₂ (rawIntOfCode cR) := by
  have hp : Primrec fun ms : ℕ × ℕ ↦ Denumerable.ofNat (ℚ × ℚ) ms.2.unpair.2 :=
    (Primrec.ofNat (ℚ × ℚ)).comp (Primrec.snd.comp (Primrec.unpair.comp Primrec.snd))
  have heval : Primrec fun ms : ℕ × ℕ ↦
      (cR.evaln ms.2.unpair.1
        (@Encodable.encode (ℕ × ℚ × ℚ) Primcodable.toEncodable (ms.1,
          Denumerable.ofNat (ℚ × ℚ) ms.2.unpair.2))).isSome :=
    Primrec.option_isSome.comp <|
      Nat.Partrec.Code.primrec_evaln.comp <|
        (((Primrec.fst.comp (Primrec.unpair.comp Primrec.snd)).pair
          (Primrec.const cR)).pair
          (Primrec.encode.comp (Primrec.fst.pair hp)))
  have hlt := computable_decide_rat_lt
    (Computable.fst.comp hp.to_comp) (Computable.snd.comp hp.to_comp)
  exact Computable₂.mk <|
    Computable.cond (computable_bool_and heval.to_comp hlt) hp.to_comp (Computable.const (1, 0))

private def piecesOfCode (cR : Nat.Partrec.Code) (m s : ℕ) : List (ℚ × ℚ) :=
  diffPrefix (rawIntOfCode cR m s).1 (rawIntOfCode cR m s).2 (rawIntOfCode cR m) s

private lemma computable_piecesOfCode (cR : Nat.Partrec.Code) :
    Computable₂ (piecesOfCode cR) := by
  have hraw := computable_rawIntOfCode cR
  exact Computable₂.mk <| computable_diffPrefix
    (Computable.fst.comp hraw) (Computable.snd.comp hraw)
    (Computable₂.mk <| hraw.comp (Computable.fst.comp Computable.fst) Computable.snd)
    Computable.snd

private def pieceOfCodeOpt (cR : Nat.Partrec.Code) (j : ℕ) : Option (ℚ × ℚ) :=
  (piecesOfCode cR j.unpair.1 j.unpair.2.unpair.1)[j.unpair.2.unpair.2]?

private lemma computable_pieceOfCodeOpt (cR : Nat.Partrec.Code) :
    Computable (pieceOfCodeOpt cR) :=
  Computable.list_getElem?.comp
    ((computable_piecesOfCode cR).comp (Computable.fst.comp Computable.unpair)
      (Computable.fst.comp (Computable.unpair.comp (Computable.snd.comp Computable.unpair))))
    (Computable.snd.comp (Computable.unpair.comp (Computable.snd.comp Computable.unpair)))

private def pieceSetOfOpt (opt : Option (ℚ × ℚ)) : Set ℝ :=
  match opt with
  | none => ∅
  | some pq => Set.Ioo (pq.1 : ℝ) (pq.2 : ℝ)

private lemma exists_disjoint_ce_cover_of_isRealMartinLofTest
    {U : ℕ → Set ℝ} (hU : IsRealMartinLofTest U) :
    ∃ pieceOpt : ℕ → Option (ℚ × ℚ), Computable pieceOpt ∧
      (∑' j : ℕ, volume (pieceSetOfOpt (pieceOpt j))) ≤ 2 ∧
      ∀ {x : ℝ}, Irrational x → x ∈ ⋂ m : ℕ, U m →
        ∀ M : ℕ, ∃ j ≥ M, ∃ pq : ℚ × ℚ,
          pieceOpt j = some pq ∧ x ∈ Set.Ioo (pq.1 : ℝ) (pq.2 : ℝ) := by
  obtain ⟨hU_ce, hU_meas⟩ := isRealMartinLofTest_iff.mp hU
  obtain ⟨R, hR, hUEq⟩ := isUniformCEOpenRealSeq_iff.mp hU_ce
  obtain ⟨cR, hR_dom⟩ := exists_code_of_rePred hR
  have hraw_sub : ∀ m s : ℕ,
      Set.Ioo ((rawIntOfCode cR m s).1 : ℝ) ((rawIntOfCode cR m s).2 : ℝ) ⊆ U m :=
    fun m s x hx ↦ by
      dsimp only [rawIntOfCode] at hx
      cases hcond : (cR.evaln s.unpair.1
          (@Encodable.encode (ℕ × ℚ × ℚ) Primcodable.toEncodable
            (m, Denumerable.ofNat (ℚ × ℚ) s.unpair.2))).isSome &&
          decide ((Denumerable.ofNat (ℚ × ℚ) s.unpair.2).1 <
            (Denumerable.ofNat (ℚ × ℚ) s.unpair.2).2)
      · simp only [hcond, Bool.cond_false, Rat.cast_one, Rat.cast_zero] at hx
        linarith [hx.1, hx.2]
      · simp only [hcond, Bool.cond_true] at hx
        simp only [Bool.and_eq_true, Option.isSome_iff_exists] at hcond
        obtain ⟨y, hy⟩ := hcond.1
        rw [hUEq m]
        exact Set.mem_iUnion₂.mpr ⟨_, (hR_dom _).mpr
          (Part.dom_iff_mem.mpr ⟨y, Nat.Partrec.Code.evaln_sound hy⟩), hx⟩
  have hraw_cov : ∀ m : ℕ, ∀ x ∈ U m,
      ∃ s : ℕ, x ∈ Set.Ioo ((rawIntOfCode cR m s).1 : ℝ) ((rawIntOfCode cR m s).2 : ℝ) :=
    fun m x hx ↦ by
      rw [hUEq m] at hx
      rcases Set.mem_iUnion₂.mp hx with ⟨p, hRp, hxp⟩
      obtain ⟨y, hy⟩ := Part.dom_iff_mem.mp ((hR_dom (m, p)).mp hRp)
      obtain ⟨t, ht⟩ := Nat.Partrec.Code.evaln_complete.mp hy
      have hlt : p.1 < p.2 := Rat.cast_lt.mp (hxp.1.trans hxp.2)
      let encp := @Encodable.encode (ℚ × ℚ) Primcodable.toEncodable p
      refine ⟨Nat.pair t encp, ?_⟩
      have hu1 : (Nat.pair t encp).unpair.1 = t := by simp [Nat.unpair_pair]
      have hdp : Denumerable.ofNat (ℚ × ℚ) (Nat.pair t encp).unpair.2 = p := by
        rw [Nat.unpair_pair]; exact Denumerable.ofNat_encode p
      have hcond : ((cR.evaln (Nat.pair t encp).unpair.1
          (@Encodable.encode (ℕ × ℚ × ℚ) Primcodable.toEncodable
            (m, Denumerable.ofNat (ℚ × ℚ) (Nat.pair t encp).unpair.2))).isSome &&
          decide ((Denumerable.ofNat (ℚ × ℚ) (Nat.pair t encp).unpair.2).1 <
            (Denumerable.ofNat (ℚ × ℚ) (Nat.pair t encp).unpair.2).2)) = true := by
        rw [hu1, hdp, Bool.and_eq_true_iff]
        exact ⟨Option.isSome_iff_exists.mpr ⟨y, ht⟩, decide_eq_true hlt⟩
      dsimp only [rawIntOfCode]
      rw [hcond, Bool.cond_true, hdp]
      exact hxp
  refine ⟨pieceOfCodeOpt cR, computable_pieceOfCodeOpt cR, ?_, ?_⟩
  · have hm_le : ∀ m : ℕ,
        (∑' n : ℕ, volume (pieceSetOfOpt (pieceOfCodeOpt cR (Nat.pair m n)))) ≤
          (2 : ℝ≥0∞)⁻¹ ^ m := fun m ↦ by
      let g : ℕ → Set ℝ := fun n ↦ pieceSetOfOpt (pieceOfCodeOpt cR (Nat.pair m n))
      have hdisj : Pairwise fun n₁ n₂ ↦ Disjoint (g n₁) (g n₂) := fun n₁ n₂ hne ↦ by
        dsimp only [g, pieceSetOfOpt, pieceOfCodeOpt]
        rw [Nat.unpair_pair, Nat.unpair_pair]
        cases h1 : (piecesOfCode cR m n₁.unpair.1)[n₁.unpair.2]? with
        | none => simp
        | some p₁ =>
          cases h2 : (piecesOfCode cR m n₂.unpair.1)[n₂.unpair.2]? with
          | none => simp
          | some p₂ =>
            rcases lt_trichotomy n₁.unpair.1 n₂.unpair.1 with hs | hs | hs
            · have hp₁ := (diffPrefix_spec (rawIntOfCode cR m n₁.unpair.1).1
                (rawIntOfCode cR m n₁.unpair.1).2 (rawIntOfCode cR m) n₁.unpair.1).1 p₁
                (List.mem_of_getElem? h1)
              have hp₂ := (diffPrefix_spec (rawIntOfCode cR m n₂.unpair.1).1
                (rawIntOfCode cR m n₂.unpair.1).2 (rawIntOfCode cR m) n₂.unpair.1).2.1
                n₁.unpair.1 hs p₂ (List.mem_of_getElem? h2)
              exact hp₂.symm.mono_left hp₁.2
            · have hidx : n₁.unpair.2 ≠ n₂.unpair.2 := fun heq ↦
                hne (by rw [← Nat.pair_unpair n₁, ← Nat.pair_unpair n₂, hs, heq])
              have hpw : (piecesOfCode cR m n₁.unpair.1).Pairwise fun p q ↦
                  Disjoint (Set.Ioo (p.1 : ℝ) (p.2 : ℝ)) (Set.Ioo (q.1 : ℝ) (q.2 : ℝ)) :=
                (diffPrefix_spec (rawIntOfCode cR m n₁.unpair.1).1
                  (rawIntOfCode cR m n₁.unpair.1).2 (rawIntOfCode cR m) n₁.unpair.1).2.2
              obtain ⟨hl₁, hget₁⟩ := List.getElem?_eq_some_iff.mp h1
              obtain ⟨hl₂, hget₂⟩ := List.getElem?_eq_some_iff.mp h2
              rw [hs] at hpw hl₁
              rcases lt_or_gt_of_ne hidx with hlt | hgt
              · have hr := List.pairwise_iff_getElem.mp hpw n₁.unpair.2 n₂.unpair.2 hl₁ hl₂ hlt
                simpa only [← hget₁, ← hget₂, hs] using hr
              · have hr := List.pairwise_iff_getElem.mp hpw n₂.unpair.2 n₁.unpair.2 hl₂ hl₁ hgt
                exact (by simpa only [← hget₁, ← hget₂, hs] using hr : Disjoint _ _).symm
            · have hp₂ := (diffPrefix_spec (rawIntOfCode cR m n₂.unpair.1).1
                (rawIntOfCode cR m n₂.unpair.1).2 (rawIntOfCode cR m) n₂.unpair.1).1 p₂
                (List.mem_of_getElem? h2)
              have hp₁ := (diffPrefix_spec (rawIntOfCode cR m n₁.unpair.1).1
                (rawIntOfCode cR m n₁.unpair.1).2 (rawIntOfCode cR m) n₁.unpair.1).2.1
                n₂.unpair.1 hs p₁ (List.mem_of_getElem? h1)
              exact hp₁.mono_right hp₂.2
      have hmeas : ∀ n : ℕ, MeasurableSet (g n) := fun n ↦ by
        dsimp only [g, pieceSetOfOpt]; cases pieceOfCodeOpt cR (Nat.pair m n)
        · exact MeasurableSet.empty
        · exact measurableSet_Ioo
      have hunion_sub : (⋃ n : ℕ, g n) ⊆ U m := fun x hx ↦ by
        rcases Set.mem_iUnion.mp hx with ⟨n, hxn⟩
        dsimp only [g, pieceSetOfOpt, pieceOfCodeOpt] at hxn
        rw [Nat.unpair_pair] at hxn
        cases hopt : (piecesOfCode cR m n.unpair.1)[n.unpair.2]? with
        | none => simp [hopt] at hxn
        | some pq =>
          simp only [hopt] at hxn
          exact hraw_sub m n.unpair.1 ((diffPrefix_spec (rawIntOfCode cR m n.unpair.1).1
            (rawIntOfCode cR m n.unpair.1).2 (rawIntOfCode cR m) n.unpair.1).1 pq
            (List.mem_of_getElem? hopt) |>.2 hxn)
      rw [← MeasureTheory.measure_iUnion hdisj hmeas]
      exact (MeasureTheory.measure_mono hunion_sub).trans (hU_meas m)
    calc (∑' j : ℕ, volume (pieceSetOfOpt (pieceOfCodeOpt cR j)))
        = ∑' p : ℕ × ℕ, volume (pieceSetOfOpt (pieceOfCodeOpt cR (Nat.pair p.1 p.2))) :=
          (Equiv.tsum_eq Nat.pairEquiv _).symm
      _ = ∑' (m : ℕ) (n : ℕ), volume (pieceSetOfOpt (pieceOfCodeOpt cR (Nat.pair m n))) :=
          tsum_prod (f := fun m n ↦ volume (pieceSetOfOpt (pieceOfCodeOpt cR (Nat.pair m n))))
      _ ≤ ∑' m : ℕ, (2 : ℝ≥0∞)⁻¹ ^ m := tsum_le_tsum hm_le
      _ = 2 := ENNReal.tsum_geometric_two
  · intro x hirr hx_mem M
    classical
    obtain ⟨s₀, hs₀⟩ := hraw_cov M x (Set.mem_iInter.mp hx_mem M)
    have hex_s : ∃ s : ℕ, x ∈ Set.Ioo ((rawIntOfCode cR M s).1 : ℝ)
        ((rawIntOfCode cR M s).2 : ℝ) := ⟨s₀, hs₀⟩
    let s := Nat.find hex_s
    obtain ⟨pq, hpq_mem, hx_pq⟩ := diffPrefix_cover_of_irrational hirr
      (Nat.find_spec hex_s) (fun i hi ↦ Nat.find_min hex_s hi)
    obtain ⟨idx, hidx_lt, hidx_eq⟩ := List.getElem_of_mem hpq_mem
    refine ⟨Nat.pair M (Nat.pair s idx), Nat.left_le_pair M (Nat.pair s idx), pq, ?_, hx_pq⟩
    dsimp only [pieceOfCodeOpt]
    rw [Nat.unpair_pair, Nat.unpair_pair, List.getElem?_eq_some_iff]
    exact ⟨hidx_lt, hidx_eq⟩

private def allLe (a : ℕ → ℚ) (p : ℚ) : ℕ → Bool
  | 0 => true
  | n + 1 => allLe a p n && decide (a n ≤ p)

private lemma allLe_eq_true_iff (a : ℕ → ℚ) (p : ℚ) (n : ℕ) :
    allLe a p n = true ↔ ∀ i < n, a i ≤ p := by
  induction n with
  | zero => simp [allLe]
  | succ n ih =>
    rw [allLe, Bool.and_eq_true, ih, decide_eq_true_eq]
    exact ⟨fun ⟨h₁, h₂⟩ i hi ↦ (Nat.lt_succ_iff_lt_or_eq.mp hi).elim (h₁ i) (· ▸ h₂),
      fun h ↦ ⟨fun i hi ↦ h i (Nat.lt_succ_of_lt hi), h n (Nat.lt_succ_self n)⟩⟩

private lemma computable_allLe {a : ℕ → ℚ} (ha : Computable a) : Computable₂ (allLe a) := by
  have hstep : Computable₂ fun (qn : ℚ × ℕ) (kb : ℕ × Bool) ↦ kb.2 && decide (a kb.1 ≤ qn.1) :=
    Computable₂.mk <| computable_bool_and (Computable.snd.comp Computable.snd)
      (computable_decide_rat_le (ha.comp (Computable.fst.comp Computable.snd))
        (Computable.fst.comp Computable.fst))
  refine Computable₂.mk <|
    (Computable.nat_rec Computable.snd (Computable.const true) hstep).of_eq fun ⟨p, n⟩ ↦ ?_
  dsimp only
  induction n with
  | zero => rfl
  | succ n ih => rw [allLe, ← ih]

private lemma isRealMartinLofRandom_of_leftCE_dom_rat {a b : ℕ → ℚ} {q : ℚ} {β : ℝ} {C : ℚ}
    (ha : IsLeftCEApprox a (q : ℝ)) (hb : IsLeftCEApprox b β)
    (hβ : IsRealMartinLofRandom β) (hC : 0 < C)
    (hdom : ∀ n : ℕ, β - (b n : ℝ) ≤ (C : ℝ) * ((q : ℝ) - (a n : ℝ))) :
    False := by
  classical
  have hβ_lt : ∀ n : ℕ, (b n : ℝ) < β := isLeftCEApprox_lt_of_irrational hb hβ.irrational
  have ha_lt : ∀ n : ℕ, a n < q := fun n ↦ by
    rcases lt_trichotomy (a n) q with h | h | h
    · exact h
    · have hle := hdom n; rw [h, sub_self, mul_zero] at hle; linarith [hβ_lt n]
    · exact absurd (Rat.cast_lt (K := ℝ).mpr h) (not_lt.mpr (isLeftCEApprox_le ha n))
  obtain ⟨ha_comp, _, ha_tend⟩ := isLeftCEApprox_iff.mp ha
  obtain ⟨hb_comp, _, _⟩ := isLeftCEApprox_iff.mp hb
  have hex : ∀ k : ℕ, ∃ n : ℕ, q - a n < (2⁻¹ : ℚ) ^ k := fun k ↦ by
    have hpos : (0 : ℝ) < (2 : ℝ)⁻¹ ^ k := by positivity
    obtain ⟨n, hn⟩ :=
      (ha_tend.eventually (lt_mem_nhds (show (q : ℝ) - (2 : ℝ)⁻¹ ^ k < (q : ℝ) by linarith))).exists
    exact ⟨n, Rat.cast_lt (K := ℝ).mp (by push_cast; linarith)⟩
  have hpred : ComputablePred fun kn : ℕ × ℕ ↦ q - a kn.2 < (2⁻¹ : ℚ) ^ kn.1 :=
    Computable.computablePred <| computable_decide_rat_lt
      (computable_rat_sub.comp (Computable.const q) (ha_comp.comp Computable.snd))
      (computable_rat_pow.comp (Computable.const (2⁻¹ : ℚ)) Computable.fst)
  let nSeq : ℕ → ℕ := fun k ↦ Nat.find (hex k)
  have hn_comp : Computable nSeq := Computable.find hpred hex
  let f : ℕ → ℚ × ℚ := fun k ↦ (b (nSeq k), b (nSeq k) + C * (2⁻¹ : ℚ) ^ k)
  have hf_comp : Computable f := (hb_comp.comp hn_comp).pair
    (computable_rat_add.comp (hb_comp.comp hn_comp)
      (computable_rat_mul.comp (Computable.const C)
        (computable_rat_pow.comp (Computable.const (2⁻¹ : ℚ)) Computable.id)))
  have hsum : (∑' k : ℕ, volume (Set.Icc ((f k).1 : ℝ) ((f k).2 : ℝ))) ≠ ⊤ := by
    have hvol : ∀ k : ℕ, volume (Set.Icc ((f k).1 : ℝ) ((f k).2 : ℝ)) =
        ENNReal.ofReal (C : ℝ) * (2 : ℝ≥0∞)⁻¹ ^ k := fun k ↦ by
      rw [Real.volume_Icc]
      have hsub : ((f k).2 : ℝ) - ((f k).1 : ℝ) = (C : ℝ) * (2 : ℝ)⁻¹ ^ k := by
        simp only [f]; push_cast; ring
      rw [hsub, ENNReal.ofReal_mul (by exact_mod_cast hC.le), ofReal_two_inv_pow]
    simp_rw [hvol, ENNReal.tsum_mul_left, ENNReal.tsum_geometric_two]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (by norm_num)
  refine not_frequently_mem_Icc_of_isRealMartinLofRandom hf_comp hsum hβ ?_
  refine Filter.Frequently.of_forall fun k ↦ ⟨(hβ_lt (nSeq k)).le, ?_⟩
  have hspec : ((q - a (nSeq k) : ℚ) : ℝ) < (((2⁻¹ : ℚ) ^ k : ℚ) : ℝ) :=
    Rat.cast_lt.mpr (Nat.find_spec (hex k))
  dsimp only [f]; push_cast at hspec ⊢
  have hle := hdom (nSeq k)
  have hmul : (C : ℝ) * ((q : ℝ) - (a (nSeq k) : ℝ)) < (C : ℝ) * (2 : ℝ)⁻¹ ^ k :=
    mul_lt_mul_of_pos_left hspec (by exact_mod_cast hC)
  linarith

/-- Solovay / Kučera–Slaman upward transfer of Martin-Löf randomness on left-c.e. reals: if
`a ↗ α` and `b ↗ β` are left-c.e. approximations with `IsRealMartinLofRandom β` and
`β - b n ≤ C * (α - a n)` for some `C > 0` and all `n`, then `IsRealMartinLofRandom α`. -/
theorem isRealMartinLofRandom_of_leftCE_dom {a b : ℕ → ℚ} {α β : ℝ} {C : ℚ}
    (ha : IsLeftCEApprox a α) (hb : IsLeftCEApprox b β)
    (hβ : IsRealMartinLofRandom β) (hC : 0 < C)
    (hdom : ∀ n : ℕ, β - (b n : ℝ) ≤ (C : ℝ) * (α - (a n : ℝ))) :
    IsRealMartinLofRandom α := by
  by_contra hα_not
  by_cases hirr : Irrational α
  · obtain ⟨U, hU_test, hU_mem⟩ : ∃ U : ℕ → Set ℝ, IsRealMartinLofTest U ∧ α ∈ ⋂ m : ℕ, U m := by
      by_contra hno; push Not at hno; exact hα_not (isRealMartinLofRandom_iff.mpr hno)
    obtain ⟨pieceOpt, hpiece_comp, hpiece_tsum, hpiece_cov⟩ :=
      exists_disjoint_ce_cover_of_isRealMartinLofTest hU_test
    have ha_comp := (isLeftCEApprox_iff.mp ha).1
    have hb_comp := (isLeftCEApprox_iff.mp hb).1
    let testIcc : ℕ → ℚ × ℚ := fun k ↦
      Option.casesOn (pieceOpt k.unpair.1) (1, 0) fun pq ↦
        bif decide (pq.1 < a k.unpair.2) && allLe a pq.1 k.unpair.2
        then (b k.unpair.2, b k.unpair.2 + C * Max.max (pq.2 - pq.1) 0) else (1, 0)
    have htestIcc_comp : Computable testIcc := by
      have hk2 : Computable fun p : ℕ × (ℚ × ℚ) ↦ p.1.unpair.2 :=
        Computable.snd.comp (Computable.unpair.comp Computable.fst)
      have hp2 : Computable fun p : ℕ × (ℚ × ℚ) ↦ p.2 := Computable.snd
      have hcond := computable_bool_and
        (computable_decide_rat_lt (Computable.fst.comp hp2) (ha_comp.comp hk2))
        ((computable_allLe ha_comp).comp (Computable.fst.comp hp2) hk2)
      have hbn := hb_comp.comp hk2
      have hwidth := computable_rat_mul.comp (Computable.const C)
        (computable_rat_max.comp
          (computable_rat_sub.comp (Computable.snd.comp hp2) (Computable.fst.comp hp2))
          (Computable.const 0))
      exact Computable.option_casesOn
        (hpiece_comp.comp (Computable.fst.comp Computable.unpair))
        (Computable.const (1, 0))
        (Computable₂.mk <| Computable.cond hcond
          (hbn.pair (computable_rat_add.comp hbn hwidth)) (Computable.const (1, 0)))
    have htest_tsum :
        (∑' k : ℕ, volume (Set.Icc ((testIcc k).1 : ℝ) ((testIcc k).2 : ℝ))) ≠ ⊤ := by
      have hj_le : ∀ j : ℕ,
          (∑' n : ℕ, volume (Set.Icc ((testIcc (Nat.pair j n)).1 : ℝ)
            ((testIcc (Nat.pair j n)).2 : ℝ))) ≤
          ENNReal.ofReal (C : ℝ) * volume (pieceSetOfOpt (pieceOpt j)) := by
        intro j
        cases hopt : pieceOpt j with
        | none =>
          have h0 : ∀ n : ℕ, volume (Set.Icc ((testIcc (Nat.pair j n)).1 : ℝ)
              ((testIcc (Nat.pair j n)).2 : ℝ)) = 0 := fun n ↦ by
            simp [testIcc, Nat.unpair_pair, hopt]
          simp [h0]
        | some pq =>
          by_cases hex : ∃ n : ℕ, pq.1 < a n ∧ allLe a pq.1 n = true
          · obtain ⟨n₀, hn₀_lt, hn₀_all⟩ := hex
            have huniq : ∀ n ≠ n₀, volume (Set.Icc ((testIcc (Nat.pair j n)).1 : ℝ)
                ((testIcc (Nat.pair j n)).2 : ℝ)) = 0 := fun n hne ↦ by
              have hnot : (decide (pq.1 < a n) && allLe a pq.1 n) = false := by
                rcases lt_or_gt_of_ne hne with hlt | hgt
                · simp [not_lt.mpr ((allLe_eq_true_iff a pq.1 n₀).mp hn₀_all n hlt)]
                · have hfalse : allLe a pq.1 n = false := by
                    by_contra htrue
                    rw [Bool.not_eq_false] at htrue
                    exact not_lt.mpr ((allLe_eq_true_iff a pq.1 n).mp htrue n₀ hgt) hn₀_lt
                  simp [hfalse]
              have hval : testIcc (Nat.pair j n) = (1, 0) := by
                dsimp only [testIcc]; rw [Nat.unpair_pair, hopt]; dsimp only; rw [hnot]; rfl
              rw [hval, Rat.cast_one, Rat.cast_zero, Set.Icc_eq_empty_of_lt zero_lt_one,
                measure_empty]
            rw [tsum_eq_single n₀ huniq]
            have htrue : (decide (pq.1 < a n₀) && allLe a pq.1 n₀) = true := by
              simp [hn₀_lt, hn₀_all]
            have hval : testIcc (Nat.pair j n₀) = (b n₀, b n₀ + C * Max.max (pq.2 - pq.1) 0) := by
              dsimp only [testIcc]; rw [Nat.unpair_pair, hopt]; dsimp only; rw [htrue]; rfl
            rw [hval]
            simp only [pieceSetOfOpt, Real.volume_Icc, Real.volume_Ioo]
            have hsub : ((b n₀ + C * Max.max (pq.2 - pq.1) 0 : ℚ) : ℝ) - (b n₀ : ℝ) =
                (C : ℝ) * max ((pq.2 : ℝ) - (pq.1 : ℝ)) 0 := by push_cast; ring
            rw [hsub, ENNReal.ofReal_mul (by exact_mod_cast hC.le)]
            rcases lt_or_ge pq.1 pq.2 with hpq | hpq
            · rw [max_eq_left (sub_nonneg.mpr (Rat.cast_le.mpr hpq.le))]
            · rw [max_eq_right (sub_nonpos.mpr (Rat.cast_le.mpr hpq)),
                ENNReal.ofReal_zero, mul_zero]
              exact bot_le
          · push Not at hex
            have h0 : ∀ n : ℕ, volume (Set.Icc ((testIcc (Nat.pair j n)).1 : ℝ)
                ((testIcc (Nat.pair j n)).2 : ℝ)) = 0 := fun n ↦ by
              have hnot : (decide (pq.1 < a n) && allLe a pq.1 n) = false := by
                by_cases h1 : pq.1 < a n
                · simp [h1, Bool.eq_false_iff.mpr (hex n h1)]
                · simp [h1]
              have hval : testIcc (Nat.pair j n) = (1, 0) := by
                dsimp only [testIcc]; rw [Nat.unpair_pair, hopt]; dsimp only; rw [hnot]; rfl
              rw [hval, Rat.cast_one, Rat.cast_zero, Set.Icc_eq_empty_of_lt zero_lt_one,
                measure_empty]
            simp [h0]
      have htot : (∑' k : ℕ, volume (Set.Icc ((testIcc k).1 : ℝ) ((testIcc k).2 : ℝ))) ≤
          ENNReal.ofReal (C : ℝ) * 2 := by
        calc (∑' k : ℕ, volume (Set.Icc ((testIcc k).1 : ℝ) ((testIcc k).2 : ℝ)))
            = ∑' p : ℕ × ℕ, volume (Set.Icc ((testIcc (Nat.pair p.1 p.2)).1 : ℝ)
                ((testIcc (Nat.pair p.1 p.2)).2 : ℝ)) :=
              (Equiv.tsum_eq Nat.pairEquiv _).symm
          _ = ∑' (j : ℕ) (n : ℕ), volume (Set.Icc ((testIcc (Nat.pair j n)).1 : ℝ)
                ((testIcc (Nat.pair j n)).2 : ℝ)) :=
              tsum_prod (f := fun j n ↦ volume (Set.Icc ((testIcc (Nat.pair j n)).1 : ℝ)
                ((testIcc (Nat.pair j n)).2 : ℝ)))
          _ ≤ ∑' j : ℕ, ENNReal.ofReal (C : ℝ) * volume (pieceSetOfOpt (pieceOpt j)) :=
              tsum_le_tsum hj_le
          _ = ENNReal.ofReal (C : ℝ) * ∑' j : ℕ, volume (pieceSetOfOpt (pieceOpt j)) :=
              ENNReal.tsum_mul_left
          _ ≤ ENNReal.ofReal (C : ℝ) * 2 := by gcongr
      exact ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (by norm_num)) htot
    refine not_frequently_mem_Icc_of_isRealMartinLofRandom htestIcc_comp htest_tsum hβ ?_
    rw [Filter.frequently_atTop]
    intro M
    obtain ⟨j, hjM, pq, hj_opt, hα_pq⟩ := hpiece_cov hirr hU_mem M
    classical
    have hex_n : ∃ n : ℕ, pq.1 < a n := by
      obtain ⟨n, hn⟩ := ((isLeftCEApprox_iff.mp ha).2.2.eventually (lt_mem_nhds hα_pq.1)).exists
      exact ⟨n, Rat.cast_lt.mp hn⟩
    let n := Nat.find hex_n
    have hn_lt : pq.1 < a n := Nat.find_spec hex_n
    have hn_all : allLe a pq.1 n = true := (allLe_eq_true_iff a pq.1 n).mpr fun i hi ↦
      not_lt.mp (Nat.find_min hex_n hi)
    refine ⟨Nat.pair j n, hjM.trans (Nat.left_le_pair j n), ?_⟩
    have htest_eq : testIcc (Nat.pair j n) = (b n, b n + C * Max.max (pq.2 - pq.1) 0) := by
      dsimp only [testIcc]; rw [Nat.unpair_pair, hj_opt]; simp [hn_lt, hn_all]
    rw [htest_eq]
    have hβ_lt := isLeftCEApprox_lt_of_irrational hb hβ.irrational n
    have hdiff_lt : α - (a n : ℝ) < (pq.2 : ℝ) - (pq.1 : ℝ) := by
      have : (pq.1 : ℝ) < (a n : ℝ) := Rat.cast_lt.mpr hn_lt
      linarith [hα_pq.2]
    have hC_pos : (0 : ℝ) < (C : ℝ) := by exact_mod_cast hC
    have hupper : β ≤ ((b n + C * Max.max (pq.2 - pq.1) 0 : ℚ) : ℝ) := by
      push_cast
      rw [max_eq_left (sub_nonneg.mpr (hα_pq.1.trans hα_pq.2).le)]
      linarith [hdom n, mul_lt_mul_of_pos_left hdiff_lt hC_pos]
    exact ⟨hβ_lt.le, hupper⟩
  · rw [Irrational, Set.mem_range, not_not] at hirr
    obtain ⟨q, rfl⟩ := hirr
    exact False.elim (isRealMartinLofRandom_of_leftCE_dom_rat ha hb hβ hC hdom)

/-- Zero-limit criterion for non-randomness: given left-c.e. approximations `a ↗ α` and `b ↗ β`
with `IsRealMartinLofRandom β`, if `(α - a n) / (β - b n) → d` and randomness of `α` guarantees
existence of `(β - b n) / (α - a n) → d'`, then `d = 0 ↔ ¬ IsRealMartinLofRandom α`. -/
theorem tendsto_quotient_eq_zero_iff_not_isRealMartinLofRandom
    {a b : ℕ → ℚ} {α β d : ℝ}
    (ha : IsLeftCEApprox a α) (hb : IsLeftCEApprox b β)
    (hβ : IsRealMartinLofRandom β)
    (htend : Filter.Tendsto (fun n ↦ (α - (a n : ℝ)) / (β - (b n : ℝ)))
      Filter.atTop (nhds d))
    (hswap : IsRealMartinLofRandom α →
      ∃ d' : ℝ, Filter.Tendsto (fun n ↦ (β - (b n : ℝ)) / (α - (a n : ℝ)))
        Filter.atTop (nhds d')) :
    d = 0 ↔ ¬ IsRealMartinLofRandom α := by
  have hb_lt : ∀ n : ℕ, (b n : ℝ) < β := isLeftCEApprox_lt_of_irrational hb hβ.irrational
  constructor
  · rintro rfl hα
    obtain ⟨d', hd'⟩ := hswap hα
    have ha_lt : ∀ n : ℕ, (a n : ℝ) < α := isLeftCEApprox_lt_of_irrational ha hα.irrational
    have hprod : (fun n : ℕ ↦ ((α - (a n : ℝ)) / (β - (b n : ℝ))) *
        ((β - (b n : ℝ)) / (α - (a n : ℝ)))) = fun _ ↦ (1 : ℝ) := by
      ext n
      have h1 : α - (a n : ℝ) ≠ 0 := (sub_pos.mpr (ha_lt n)).ne'
      have h2 : β - (b n : ℝ) ≠ 0 := (sub_pos.mpr (hb_lt n)).ne'
      field_simp
    have h01 : (0 : ℝ) * d' = 1 :=
      tendsto_nhds_unique (htend.mul hd') (hprod ▸ tendsto_const_nhds)
    norm_num at h01
  · intro hα_not
    have hnonneg : ∀ n : ℕ, 0 ≤ (α - (a n : ℝ)) / (β - (b n : ℝ)) := fun n ↦
      div_nonneg (sub_nonneg.mpr (isLeftCEApprox_le ha n)) (sub_pos.mpr (hb_lt n)).le
    have hd_nonneg : 0 ≤ d := ge_of_tendsto htend (Filter.Eventually.of_forall hnonneg)
    by_contra hd_ne
    have hd_pos : 0 < d := lt_of_le_of_ne hd_nonneg (Ne.symm hd_ne)
    obtain ⟨N, hN⟩ := (htend.eventually (lt_mem_nhds (half_lt_self hd_pos))).exists_forall_of_atTop
    obtain ⟨C, hC_gt⟩ := exists_rat_gt (2 / d)
    have hC_pos_real : 0 < (C : ℝ) := (div_pos two_pos hd_pos).trans hC_gt
    have hC : 0 < C := Rat.cast_pos.mp hC_pos_real
    have hCd : 1 ≤ (C : ℝ) * (d / 2) := by
      have h1 : 1 = (2 / d) * (d / 2) := by field_simp
      rw [h1]
      exact mul_le_mul_of_nonneg_right hC_gt.le (half_pos hd_pos).le
    obtain ⟨ha_comp, ha_mono, ha_tend⟩ := isLeftCEApprox_iff.mp ha
    obtain ⟨hb_comp, hb_mono, hb_tend⟩ := isLeftCEApprox_iff.mp hb
    have haN : IsLeftCEApprox (fun n ↦ a (n + N)) α := isLeftCEApprox_iff.mpr
      ⟨ha_comp.comp (Primrec.nat_add.to_comp.comp Computable.id (Computable.const N)),
        fun _ _ hmn ↦ ha_mono (Nat.add_le_add_right hmn N),
        ha_tend.comp (Filter.tendsto_add_atTop_nat N)⟩
    have hbN : IsLeftCEApprox (fun n ↦ b (n + N)) β := isLeftCEApprox_iff.mpr
      ⟨hb_comp.comp (Primrec.nat_add.to_comp.comp Computable.id (Computable.const N)),
        fun _ _ hmn ↦ hb_mono (Nat.add_le_add_right hmn N),
        hb_tend.comp (Filter.tendsto_add_atTop_nat N)⟩
    have hdomN : ∀ n : ℕ, β - (b (n + N) : ℝ) ≤ (C : ℝ) * (α - (a (n + N) : ℝ)) := fun n ↦ by
      have hden : 0 < β - (b (n + N) : ℝ) := sub_pos.mpr (hb_lt (n + N))
      have hq : d / 2 * (β - (b (n + N) : ℝ)) ≤ α - (a (n + N) : ℝ) :=
        ((lt_div_iff₀ hden).mp (hN (n + N) (Nat.le_add_left N n))).le
      calc β - (b (n + N) : ℝ)
          ≤ ((C : ℝ) * (d / 2)) * (β - (b (n + N) : ℝ)) := le_mul_of_one_le_left hden.le hCd
        _ = (C : ℝ) * ((d / 2) * (β - (b (n + N) : ℝ))) := mul_assoc _ _ _
        _ ≤ (C : ℝ) * (α - (a (n + N) : ℝ)) := mul_le_mul_of_nonneg_left hq hC_pos_real.le
    exact hα_not (isRealMartinLofRandom_of_leftCE_dom haN hbN hβ hC hdomN)

end RandomnessTransfer

/-! ### Existence of a Martin-Löf random left-computable real in `(0, 1)` -/

section OmegaWitness

private lemma dyadicLeft_le_of_prefix {u v : List Bool} (h : u <+: v) :
    dyadicLeft u ≤ dyadicLeft v := by
  rcases h with ⟨r, rfl⟩
  induction u with
  | nil => simp [dyadicLeft_nonneg]
  | cons a u' ih => simp only [List.cons_append, dyadicLeft_cons]; linarith

private lemma dyadicRight_le_of_prefix {u v : List Bool} (h : u <+: v) :
    dyadicRight v ≤ dyadicRight u := by
  rcases h with ⟨r, rfl⟩
  induction u with
  | nil => simp [dyadicRight_le_one]
  | cons a u' ih => simp only [List.cons_append, dyadicRight_cons]; linarith

private def omegaCoverRat (k : ℕ) : ℚ × ℚ :=
  (Denumerable.ofNat ℚ k - (2⁻¹ : ℚ) ^ (k + 5), Denumerable.ofNat ℚ k + (2⁻¹ : ℚ) ^ (k + 5))

private def omegaCoverML (k : ℕ) : ℚ × ℚ :=
  match (trimmedStageList k.unpair.1 (3 + k.unpair.1 + 1)
      k.unpair.2.unpair.1)[k.unpair.2.unpair.2]? with
  | none => (1, 0)
  | some σ => (dyadicLeft σ, dyadicRight σ)

private def omegaCoverSeq (n : ℕ) : ℚ × ℚ :=
  if n % 2 = 0 then omegaCoverRat (n / 2) else omegaCoverML (n / 2)

private lemma computable_omegaCoverML : Computable omegaCoverML := by
  have he : Primrec fun k : ℕ ↦ k.unpair.1 := Primrec.fst.comp Primrec.unpair
  have hs : Primrec fun k : ℕ ↦ k.unpair.2.unpair.1 :=
    Primrec.fst.comp (Primrec.unpair.comp (Primrec.snd.comp Primrec.unpair))
  have hidx : Primrec fun k : ℕ ↦ k.unpair.2.unpair.2 :=
    Primrec.snd.comp (Primrec.unpair.comp (Primrec.snd.comp Primrec.unpair))
  have hr : Primrec fun k : ℕ ↦ 3 + k.unpair.1 + 1 :=
    Primrec.succ.comp (Primrec.nat_add.comp (Primrec.const 3) he)
  have hlist : Computable fun k : ℕ ↦
      trimmedStageList k.unpair.1 (3 + k.unpair.1 + 1) k.unpair.2.unpair.1 :=
    (primrec_trimmedStageList.comp ((he.pair hr).pair hs)).to_comp
  have hsnd : Computable fun p : ℕ × List Bool ↦ p.2 := Computable.snd
  have hg : Computable₂ fun (_ : ℕ) (σ : List Bool) ↦ (dyadicLeft σ, dyadicRight σ) :=
    Computable₂.mk <| (computable_dyadicLeft.comp hsnd).pair (computable_dyadicRight.comp hsnd)
  have hcases := Computable.option_casesOn (Computable.list_getElem?.comp hlist hidx.to_comp)
    (Computable.const (1, 0)) hg
  refine hcases.of_eq fun k ↦ ?_
  dsimp only [omegaCoverML]
  cases (trimmedStageList k.unpair.1 (3 + k.unpair.1 + 1)
      k.unpair.2.unpair.1)[k.unpair.2.unpair.2]? <;> rfl

private lemma computable_omegaCoverSeq : Computable omegaCoverSeq := by
  have hrat : Computable omegaCoverRat :=
    (computable_rat_sub.comp (Computable.ofNat ℚ)
      (computable_rat_pow.comp (Computable.const (2⁻¹ : ℚ))
        (Primrec.nat_add.to_comp.comp Computable.id (Computable.const 5)))).pair
    (computable_rat_add.comp (Computable.ofNat ℚ)
      (computable_rat_pow.comp (Computable.const (2⁻¹ : ℚ))
        (Primrec.nat_add.to_comp.comp Computable.id (Computable.const 5))))
  have hmod : Computable fun n : ℕ ↦ decide (n % 2 = 0) :=
    (Primrec.eq.decide.comp (Primrec.nat_mod.comp Primrec.id (Primrec.const 2))
      (Primrec.const 0)).to_comp
  have hdiv : Computable fun n : ℕ ↦ n / 2 :=
    Primrec.nat_div.to_comp.comp Computable.id (Computable.const 2)
  exact (Computable.cond hmod (hrat.comp hdiv) (computable_omegaCoverML.comp hdiv)).of_eq fun n ↦ by
    by_cases h : n % 2 = 0 <;> simp [omegaCoverSeq, h]

private def coveredMidpoints (L : List (ℚ × ℚ)) (u v : ℚ) : Bool :=
  let pts := u :: v :: (L.map Prod.fst ++ L.map Prod.snd)
  let inOpen (r : ℚ) : Bool := L.any fun p ↦ decide (p.1 < r) && decide (r < p.2)
  pts.all (fun r ↦ !decide (u ≤ r && r ≤ v) || inOpen r) &&
  pts.all fun r₁ ↦ pts.all fun r₂ ↦
    !decide (u ≤ (r₁ + r₂) / 2 && (r₁ + r₂) / 2 ≤ v) || inOpen ((r₁ + r₂) / 2)

private lemma computable_coveredMidpoints {α : Type*} [Primcodable α]
    {fL : α → List (ℚ × ℚ)} {fu fv : α → ℚ}
    (hL : Computable fL) (hu : Computable fu) (hv : Computable fv) :
    Computable fun a ↦ coveredMidpoints (fL a) (fu a) (fv a) := by
  let pts : α → List ℚ := fun a ↦
    fu a :: fv a :: ((fL a).map Prod.fst ++ (fL a).map Prod.snd)
  have hpts : Computable pts :=
    Computable.list_cons.comp hu <| Computable.list_cons.comp hv <|
      Computable.list_append.comp
        (Computable.list_map hL (Computable.fst.comp Computable.snd).to₂)
        (Computable.list_map hL (Computable.snd.comp Computable.snd).to₂)
  have hinOpen : Computable₂ fun (a : α) (r : ℚ) ↦
      (fL a).any fun p ↦ decide (p.1 < r) && decide (r < p.2) :=
    Computable₂.mk <| computable_list_any (hL.comp Computable.fst) <| Computable₂.mk <|
      computable_bool_and
        (computable_decide_rat_lt (Computable.fst.comp Computable.snd)
          (Computable.snd.comp Computable.fst))
        (computable_decide_rat_lt (Computable.snd.comp Computable.fst)
          (Computable.snd.comp Computable.snd))
  have hinIcc : Computable₂ fun (a : α) (r : ℚ) ↦
      decide (fu a ≤ r) && decide (r ≤ fv a) :=
    Computable₂.mk <| computable_bool_and
      (computable_decide_rat_le (hu.comp Computable.fst) Computable.snd)
      (computable_decide_rat_le Computable.snd (hv.comp Computable.fst))
  have hall1 : Computable fun a ↦
      (pts a).all fun r ↦ !decide (fu a ≤ r && r ≤ fv a) ||
        (fL a).any fun p ↦ decide (p.1 < r) && decide (r < p.2) :=
    computable_list_all hpts <| Computable₂.mk <| computable_bool_or
      (Primrec.not.to_comp.comp <| (hinIcc.comp Computable.fst Computable.snd).of_eq fun _ ↦ by
        simp)
      (hinOpen.comp Computable.fst Computable.snd)
  have hmid : Computable fun q : (α × ℚ) × ℚ ↦ (q.1.2 + q.2) / 2 :=
    computable_rat_div.comp
      (computable_rat_add.comp (Computable.snd.comp Computable.fst) Computable.snd)
      (Computable.const 2)
  have hall2_inner : Computable₂ fun (ar₁ : α × ℚ) (r₂ : ℚ) ↦
      !decide (fu ar₁.1 ≤ (ar₁.2 + r₂) / 2 && (ar₁.2 + r₂) / 2 ≤ fv ar₁.1) ||
        (fL ar₁.1).any fun p ↦
          decide (p.1 < (ar₁.2 + r₂) / 2) && decide ((ar₁.2 + r₂) / 2 < p.2) :=
    Computable₂.mk <| computable_bool_or
      (Primrec.not.to_comp.comp <|
        (hinIcc.comp (Computable.fst.comp Computable.fst) hmid).of_eq fun _ ↦ by simp)
      (hinOpen.comp (Computable.fst.comp Computable.fst) hmid)
  have hall2 : Computable fun a ↦
      (pts a).all fun r₁ ↦ (pts a).all fun r₂ ↦
        !decide (fu a ≤ (r₁ + r₂) / 2 && (r₁ + r₂) / 2 ≤ fv a) ||
          (fL a).any fun p ↦ decide (p.1 < (r₁ + r₂) / 2) && decide ((r₁ + r₂) / 2 < p.2) :=
    computable_list_all hpts <| Computable₂.mk <|
      computable_list_all (hpts.comp Computable.fst) hall2_inner
  exact (computable_bool_and hall1 hall2).of_eq fun _ ↦ rfl

private lemma coveredMidpoints_eq_true_iff (L : List (ℚ × ℚ)) (u v : ℚ) :
    coveredMidpoints L u v = true ↔
      Set.Icc (u : ℝ) (v : ℝ) ⊆ ⋃ p ∈ L, Set.Ioo (p.1 : ℝ) (p.2 : ℝ) := by
  let pts := u :: v :: (L.map Prod.fst ++ L.map Prod.snd)
  let inOpen (r : ℚ) : Bool := L.any fun p ↦ decide (p.1 < r) && decide (r < p.2)
  have hinOpen_iff : ∀ r : ℚ,
      inOpen r = true ↔ (r : ℝ) ∈ ⋃ p ∈ L, Set.Ioo (p.1 : ℝ) (p.2 : ℝ) := fun r ↦ by
    simp only [inOpen, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq,
      Set.mem_iUnion, exists_prop, Set.mem_Ioo, Rat.cast_lt]
  have hcov_iff : coveredMidpoints L u v = true ↔
      (∀ r ∈ pts, u ≤ r → r ≤ v → inOpen r = true) ∧
      (∀ r₁ ∈ pts, ∀ r₂ ∈ pts, u ≤ (r₁ + r₂) / 2 → (r₁ + r₂) / 2 ≤ v →
        inOpen ((r₁ + r₂) / 2) = true) := by
    dsimp only [coveredMidpoints, pts, inOpen]
    simp only [Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true',
      decide_eq_false_iff_not, not_and, not_le, decide_eq_true_eq]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨fun r hr hur hrv ↦ (h1 r hr).resolve_left (fun h ↦ not_lt.mpr hrv (h hur)),
        fun r₁ hr₁ r₂ hr₂ hum hmv ↦
          (h2 r₁ hr₁ r₂ hr₂).resolve_left (fun h ↦ not_lt.mpr hmv (h hum))⟩
    · rintro ⟨h1, h2⟩
      refine ⟨fun r hr ↦ ?_, fun r₁ hr₁ r₂ hr₂ ↦ ?_⟩
      · by_cases hur : u ≤ r
        · by_cases hrv : r ≤ v
          · exact Or.inr (h1 r hr hur hrv)
          · exact Or.inl fun _ ↦ not_le.mp hrv
        · exact Or.inl fun h ↦ absurd h hur
      · by_cases hum : u ≤ (r₁ + r₂) / 2
        · by_cases hmv : (r₁ + r₂) / 2 ≤ v
          · exact Or.inr (h2 r₁ hr₁ r₂ hr₂ hum hmv)
          · exact Or.inl fun _ ↦ not_le.mp hmv
        · exact Or.inl fun h ↦ absurd h hum
  rw [hcov_iff]
  constructor
  · rintro ⟨h1, h2⟩ x ⟨hux, hxv⟩
    classical
    let S : Finset ℚ := pts.toFinset
    let S_le : Finset ℚ := S.filter fun r ↦ (r : ℝ) ≤ x
    let S_ge : Finset ℚ := S.filter fun r ↦ x ≤ (r : ℝ)
    have hu_le : u ∈ S_le := Finset.mem_filter.mpr
      ⟨List.mem_toFinset.mpr List.mem_cons_self, hux⟩
    have hv_ge : v ∈ S_ge := Finset.mem_filter.mpr
      ⟨List.mem_toFinset.mpr (List.mem_cons_of_mem _ List.mem_cons_self), hxv⟩
    let r₁ := S_le.max' ⟨u, hu_le⟩
    let r₂ := S_ge.min' ⟨v, hv_ge⟩
    have hr₁_mem : r₁ ∈ S_le := Finset.max'_mem S_le ⟨u, hu_le⟩
    have hr₂_mem : r₂ ∈ S_ge := Finset.min'_mem S_ge ⟨v, hv_ge⟩
    have hr₁_pts : r₁ ∈ pts := List.mem_toFinset.mp (Finset.mem_filter.mp hr₁_mem).1
    have hr₂_pts : r₂ ∈ pts := List.mem_toFinset.mp (Finset.mem_filter.mp hr₂_mem).1
    have hr₁_x : (r₁ : ℝ) ≤ x := (Finset.mem_filter.mp hr₁_mem).2
    have hx_r₂ : x ≤ (r₂ : ℝ) := (Finset.mem_filter.mp hr₂_mem).2
    have hr₁_r₂ : r₁ ≤ r₂ := Rat.cast_le.mp (hr₁_x.trans hx_r₂)
    rcases eq_or_lt_of_le hr₁_r₂ with heq | hlt
    · have hx_eq : x = (r₁ : ℝ) := le_antisymm (heq ▸ hx_r₂) hr₁_x
      rw [hx_eq, ← hinOpen_iff]
      exact h1 r₁ hr₁_pts (S_le.le_max' u hu_le) (heq ▸ S_ge.min'_le v hv_ge)
    · have hum : u ≤ (r₁ + r₂) / 2 := by
        have := S_le.le_max' u hu_le
        linarith
      have hmv : (r₁ + r₂) / 2 ≤ v := by
        have := S_ge.min'_le v hv_ge
        linarith
      have hm_open := h2 r₁ hr₁_pts r₂ hr₂_pts hum hmv
      rw [hinOpen_iff] at hm_open
      rcases Set.mem_iUnion₂.mp hm_open with ⟨p, hpL, hp1, hp2⟩
      have hp1_pts : p.1 ∈ pts := List.mem_cons_of_mem _ <| List.mem_cons_of_mem _ <|
        List.mem_append_left _ (List.mem_map.mpr ⟨p, hpL, rfl⟩)
      have hp2_pts : p.2 ∈ pts := List.mem_cons_of_mem _ <| List.mem_cons_of_mem _ <|
        List.mem_append_right _ (List.mem_map.mpr ⟨p, hpL, rfl⟩)
      have hm_lt_r₂ : (((r₁ + r₂) / 2 : ℚ) : ℝ) < (r₂ : ℝ) := by
        push_cast; linarith [Rat.cast_lt (K := ℝ).mpr hlt]
      have hr₁_lt_m : (r₁ : ℝ) < (((r₁ + r₂) / 2 : ℚ) : ℝ) := by
        push_cast; linarith [Rat.cast_lt (K := ℝ).mpr hlt]
      have hp1_lt_x : (p.1 : ℝ) < x := by
        by_contra hle; push Not at hle
        have hle' : (r₂ : ℝ) ≤ (p.1 : ℝ) := Rat.cast_le.mpr
          (S_ge.min'_le p.1 (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hp1_pts, hle⟩))
        linarith
      have hx_lt_p2 : x < (p.2 : ℝ) := by
        by_contra hle; push Not at hle
        have hle' : (p.2 : ℝ) ≤ (r₁ : ℝ) := Rat.cast_le.mpr
          (S_le.le_max' p.2 (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hp2_pts, hle⟩))
        linarith
      exact Set.mem_iUnion₂.mpr ⟨p, hpL, hp1_lt_x, hx_lt_p2⟩
  · intro hsub
    refine ⟨fun r _ hur hrv ↦ (hinOpen_iff r).mpr (hsub ⟨Rat.cast_le.mpr hur, Rat.cast_le.mpr hrv⟩),
      fun r₁ _ r₂ _ hum hmv ↦ (hinOpen_iff _).mpr (hsub ⟨Rat.cast_le.mpr hum, Rat.cast_le.mpr hmv⟩)⟩

private lemma volume_omegaCover_le :
    volume (⋃ k : ℕ, Set.Ioo ((omegaCoverSeq k).1 : ℝ) ((omegaCoverSeq k).2 : ℝ)) ≤
      (4 : ℝ≥0∞)⁻¹ := by
  let W : Set ℝ := ⋃ k : ℕ, Set.Ioo ((omegaCoverSeq k).1 : ℝ) ((omegaCoverSeq k).2 : ℝ)
  let W_rat : Set ℝ := ⋃ k : ℕ, Set.Ioo ((omegaCoverRat k).1 : ℝ) ((omegaCoverRat k).2 : ℝ)
  let W_ml : Set ℝ := ⋃ k : ℕ, Set.Ioo ((omegaCoverML k).1 : ℝ) ((omegaCoverML k).2 : ℝ)
  have hW_sub : W ⊆ W_rat ∪ W_ml := fun x hx ↦ by
    rcases Set.mem_iUnion.mp hx with ⟨n, hxn⟩
    by_cases h : n % 2 = 0
    · exact Or.inl (Set.mem_iUnion.mpr ⟨n / 2, by simpa [omegaCoverSeq, h] using hxn⟩)
    · exact Or.inr (Set.mem_iUnion.mpr ⟨n / 2, by simpa [omegaCoverSeq, h] using hxn⟩)
  have h8 : (2 : ℝ≥0∞)⁻¹ ^ 3 = (8 : ℝ≥0∞)⁻¹ := by
    rw [← ENNReal.inv_pow]; norm_num
  have hWrat_le : volume W_rat ≤ (8 : ℝ≥0∞)⁻¹ := by
    have hterm : ∀ k : ℕ,
        volume (Set.Ioo ((omegaCoverRat k).1 : ℝ) ((omegaCoverRat k).2 : ℝ)) =
          (2 : ℝ≥0∞)⁻¹ ^ (k + 4) := fun k ↦ by
      rw [Real.volume_Ioo]
      have hsub : ((omegaCoverRat k).2 : ℝ) - ((omegaCoverRat k).1 : ℝ) =
          (2 : ℝ)⁻¹ ^ (k + 4) := by
        simp only [omegaCoverRat]; push_cast; rw [pow_succ']; ring
      rw [hsub, ofReal_two_inv_pow]
    calc volume W_rat
        ≤ ∑' k : ℕ, volume (Set.Ioo ((omegaCoverRat k).1 : ℝ) ((omegaCoverRat k).2 : ℝ)) :=
          measure_iUnion_le _
      _ = (2 : ℝ≥0∞)⁻¹ ^ 4 * ∑' k : ℕ, (2 : ℝ≥0∞)⁻¹ ^ k := by
          simp_rw [hterm, ← ENNReal.tsum_mul_left]; congr 1; ext k; rw [← pow_add]; ring
      _ = (2 : ℝ≥0∞)⁻¹ ^ 4 * 2 := by rw [ENNReal.tsum_geometric_two]
      _ = (2 : ℝ≥0∞)⁻¹ ^ 3 := ennreal_two_inv_pow_mul_two 3
      _ = (8 : ℝ≥0∞)⁻¹ := h8
  have hWml_le : volume W_ml ≤ (8 : ℝ≥0∞)⁻¹ := by
    let S : Set (List Bool) :=
      {σ : List Bool | ∃ e s : ℕ, σ ∈ trimmedStageList e (3 + e + 1) s}
    let M : Set (List Bool) := minimalPrefixes S
    have hsub_M : W_ml ⊆ ⋃ σ : M, Set.Ioo (dyadicLeft σ.1 : ℝ) (dyadicRight σ.1 : ℝ) := by
      intro x hx
      rcases Set.mem_iUnion.mp hx with ⟨k, hxk⟩
      dsimp only [W_ml, omegaCoverML] at hxk
      cases hopt : (trimmedStageList k.unpair.1 (3 + k.unpair.1 + 1)
          k.unpair.2.unpair.1)[k.unpair.2.unpair.2]? with
      | none => simp only [hopt, Rat.cast_one, Rat.cast_zero, Set.mem_Ioo] at hxk; linarith
      | some σ =>
        simp only [hopt] at hxk
        have hσS : σ ∈ S := ⟨_, _, List.mem_of_getElem? hopt⟩
        obtain ⟨τ, hτM, hτσ⟩ := exists_mem_minimalPrefixes_isPrefix (S := S) hσS
        exact Set.mem_iUnion.mpr ⟨⟨τ, hτM⟩,
          lt_of_le_of_lt (Rat.cast_le.mpr (dyadicLeft_le_of_prefix hτσ)) hxk.1,
          lt_of_lt_of_le hxk.2 (Rat.cast_le.mpr (dyadicRight_le_of_prefix hτσ))⟩
    have hU3_eq : (⋃ σ ∈ S, PiNat.wordCylinder σ) = universalMLTest 3 := by
      ext X
      simp only [S, universalMLTest_def, trimmedOpenSet_def, Set.mem_iUnion, exists_prop,
        Set.mem_ofPred_eq]
      exact ⟨fun ⟨σ, ⟨e, s, hσ⟩, hX⟩ ↦ ⟨e, s, σ, hσ, hX⟩,
        fun ⟨e, s, σ, hσ, hX⟩ ↦ ⟨σ, ⟨e, s, hσ⟩, hX⟩⟩
    have : Countable M := M.to_countable
    calc volume W_ml
        ≤ volume (⋃ σ : M, Set.Ioo (dyadicLeft σ.1 : ℝ) (dyadicRight σ.1 : ℝ)) :=
          measure_mono hsub_M
      _ ≤ ∑' σ : M, volume (Set.Ioo (dyadicLeft σ.1 : ℝ) (dyadicRight σ.1 : ℝ)) :=
          measure_iUnion_le _
      _ = ∑' σ : M, (2 : ℝ≥0∞)⁻¹ ^ σ.1.length := by
          congr 1; ext σ
          rw [Real.volume_Ioo, ← Rat.cast_sub, dyadicRight_sub_dyadicLeft]
          push_cast; exact ofReal_two_inv_pow _
      _ = fairCoinMeasure (⋃ σ ∈ M, PiNat.wordCylinder σ) :=
          (fairCoinMeasure_biUnion_of_isPrefixFree (isPrefixFree_minimalPrefixes S)).symm
      _ = fairCoinMeasure (universalMLTest 3) := by
          rw [biUnion_minimalPrefixes_wordCylinder, hU3_eq]
      _ ≤ (2 : ℝ≥0∞)⁻¹ ^ 3 := isMartinLofTest_universalMLTest.measure_le 3
      _ = (8 : ℝ≥0∞)⁻¹ := h8
  calc volume W
      ≤ volume (W_rat ∪ W_ml) := measure_mono hW_sub
    _ ≤ volume W_rat + volume W_ml := measure_union_le _ _
    _ ≤ (8 : ℝ≥0∞)⁻¹ + (8 : ℝ≥0∞)⁻¹ := add_le_add hWrat_le hWml_le
    _ = (4 : ℝ≥0∞)⁻¹ := by
        rw [← h8, ← two_mul, mul_comm, ennreal_two_inv_pow_mul_two 2, ← ENNReal.inv_pow]; norm_num

private lemma mem_omegaCover_of_not_isRealMartinLofRandom {x : ℝ}
    (hx : x ∈ Set.Icc (1 / 4 : ℝ) (3 / 4)) (hx_not : ¬ IsRealMartinLofRandom x) :
    x ∈ ⋃ k : ℕ, Set.Ioo ((omegaCoverSeq k).1 : ℝ) ((omegaCoverSeq k).2 : ℝ) := by
  by_cases hrat : ∃ q : ℚ, (q : ℝ) = x
  · obtain ⟨q, rfl⟩ := hrat
    let k : ℕ := encodeRatPrim q
    refine Set.mem_iUnion.mpr ⟨2 * k, ?_⟩
    have hmod : (2 * k) % 2 = 0 := by omega
    have hdiv : (2 * k) / 2 = k := by omega
    simp only [omegaCoverSeq, hmod, ↓reduceIte, hdiv, omegaCoverRat, Set.mem_Ioo]
    rw [show Denumerable.ofNat ℚ k = q from ofNat_encodeRatPrim q]
    push_cast
    have hpos : (0 : ℝ) < (2 : ℝ)⁻¹ ^ (k + 5) := by positivity
    exact ⟨by linarith, by linarith⟩
  · have hx_Icc : x ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hx.1], by linarith [hx.2]⟩
    obtain ⟨X, hXeq⟩ := exists_binarySeqToReal_eq hx_Icc
    have hXnot : ¬ IsMartinLofRandom X := fun hX ↦
      hx_not (hXeq ▸ isRealMartinLofRandom_binarySeqToReal_iff.mpr hX)
    have hmem3 : X ∈ universalMLTest 3 := by
      have hmem : X ∈ ⋂ m : ℕ, universalMLTest m := by
        by_contra hnm; exact hXnot (isMartinLofRandom_iff_not_mem_universalMLTest.mpr hnm)
      exact Set.mem_iInter.mp hmem 3
    rw [universalMLTest_def] at hmem3
    rcases Set.mem_iUnion.mp hmem3 with ⟨e, hmem_e⟩
    rw [trimmedOpenSet_def] at hmem_e
    rcases Set.mem_iUnion.mp hmem_e with ⟨s, hmem_s⟩
    rcases Set.mem_iUnion₂.mp hmem_s with ⟨σ, hσ, hXσ⟩
    obtain ⟨idx, hidx_lt, hidx_eq⟩ := List.getElem_of_mem hσ
    let k := Nat.pair e (Nat.pair s idx)
    refine Set.mem_iUnion.mpr ⟨2 * k + 1, ?_⟩
    have hmod : ¬ ((2 * k + 1) % 2 = 0) := by omega
    have hdiv : (2 * k + 1) / 2 = k := by omega
    have hopt : (trimmedStageList k.unpair.1 (3 + k.unpair.1 + 1)
        k.unpair.2.unpair.1)[k.unpair.2.unpair.2]? = some σ := by
      simp only [k, Nat.unpair_pair]
      exact List.getElem?_eq_some_iff.mpr ⟨hidx_lt, hidx_eq⟩
    simp only [omegaCoverSeq, hmod, ↓reduceIte, hdiv, omegaCoverML, hopt, Set.mem_Ioo]
    have hL : (dyadicLeft σ : ℝ) ≤ x := hXeq ▸ dyadicLeft_le_binarySeqToReal hXσ
    have hR : x ≤ (dyadicRight σ : ℝ) := hXeq ▸ binarySeqToReal_le_dyadicRight hXσ
    exact ⟨lt_of_le_of_ne hL fun hEq ↦ hrat ⟨dyadicLeft σ, hEq⟩,
      lt_of_le_of_ne hR fun hEq ↦ hrat ⟨dyadicRight σ, hEq.symm⟩⟩

/-- Existence of an $\Omega$-like real: there exists a Martin-Löf random left-computable real number
$\beta \in (0, 1)$. -/
theorem exists_isLeftComputableReal_and_isRealMartinLofRandom_Ioo :
    ∃ β ∈ Set.Ioo (0 : ℝ) 1, IsLeftComputableReal β ∧ IsRealMartinLofRandom β := by
  let W : Set ℝ := ⋃ k : ℕ, Set.Ioo ((omegaCoverSeq k).1 : ℝ) ((omegaCoverSeq k).2 : ℝ)
  have hW_open : IsOpen W := isOpen_iUnion fun _ ↦ isOpen_Ioo
  have hW_meas : volume W ≤ (4 : ℝ≥0∞)⁻¹ := volume_omegaCover_le
  let K : Set ℝ := Set.Icc (1 / 4 : ℝ) (3 / 4) \ W
  have hK_compact : IsCompact K := isCompact_Icc.diff hW_open
  have hK_nonempty : K.Nonempty := by
    by_contra hK_empty
    rw [Set.not_nonempty_iff_eq_empty] at hK_empty
    have hsub : Set.Icc (1 / 4 : ℝ) (3 / 4) ⊆ W := Set.sdiff_eq_empty.mp hK_empty
    have hle : volume (Set.Icc (1 / 4 : ℝ) (3 / 4)) ≤ volume W := measure_mono hsub
    rw [Real.volume_Icc] at hle
    have h12 : ENNReal.ofReal ((3 / 4 : ℝ) - 1 / 4) = (2 : ℝ≥0∞)⁻¹ := by
      rw [show (3 / 4 : ℝ) - 1 / 4 = 2⁻¹ by norm_num,
        ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat]
    have hlt : (2 : ℝ≥0∞)⁻¹ ≤ (4 : ℝ≥0∞)⁻¹ := (h12 ▸ hle).trans hW_meas
    have h42 : (4 : ℝ≥0∞) ≤ 2 := ENNReal.inv_le_inv.mp hlt
    norm_num at h42
  let β : ℝ := sInf K
  have hβ_mem : β ∈ K := hK_compact.sInf_mem hK_nonempty
  have hβ_Ioo : β ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hβ_mem.1.1], by linarith [hβ_mem.1.2]⟩
  have hβ_rand : IsRealMartinLofRandom β := by
    by_contra hnot
    exact hβ_mem.2 (mem_omegaCover_of_not_isRealMartinLofRandom hβ_mem.1 hnot)
  have hlt_iff : ∀ q : ℚ, (q : ℝ) < β ↔
      q < 1 / 4 ∨ ∃ N : ℕ, Set.Icc ((1 / 4 : ℚ) : ℝ) ((min q (3 / 4) : ℚ) : ℝ) ⊆
        ⋃ k ∈ List.range N, Set.Ioo ((omegaCoverSeq k).1 : ℝ) ((omegaCoverSeq k).2 : ℝ) := by
    intro q
    constructor
    · intro hqβ
      by_cases hq : q < 1 / 4
      · exact Or.inl hq
      · push Not at hq
        have hsubW : Set.Icc ((1 / 4 : ℚ) : ℝ) ((min q (3 / 4) : ℚ) : ℝ) ⊆ W := by
          intro y hy
          have hy_Icc : y ∈ Set.Icc (1 / 4 : ℝ) (3 / 4) := by
            push_cast at hy
            exact ⟨hy.1, hy.2.trans (min_le_right _ _)⟩
          have hy_lt_β : y < β := by
            push_cast at hy
            exact hy.2.trans_lt ((min_le_left _ _).trans_lt hqβ)
          by_contra hyW
          exact not_lt.mpr (csInf_le (isCompact_Icc.bddBelow.mono Set.sdiff_subset)
            ⟨hy_Icc, hyW⟩) hy_lt_β
        obtain ⟨F, hF⟩ := isCompact_Icc.elim_finite_subcover
          (fun k : ℕ ↦ Set.Ioo ((omegaCoverSeq k).1 : ℝ) ((omegaCoverSeq k).2 : ℝ))
          (fun _ ↦ isOpen_Ioo) hsubW
        refine Or.inr ⟨F.sup id + 1, hF.trans (Set.iUnion₂_mono' fun k hk ↦ ?_)⟩
        exact ⟨k, List.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hk)), subset_rfl⟩
    · rintro (hq | ⟨N, hsub⟩)
      · have h1 : (q : ℝ) < 1 / 4 := by
          simpa using (Rat.cast_lt (K := ℝ)).mpr hq
        exact h1.trans_le hβ_mem.1.1
      · have hβ_not_mem : β ∉ Set.Icc ((1 / 4 : ℚ) : ℝ) ((min q (3 / 4) : ℚ) : ℝ) := by
          intro hmem
          rcases Set.mem_iUnion₂.mp (hsub hmem) with ⟨k, _, hk⟩
          exact hβ_mem.2 (Set.mem_iUnion.mpr ⟨k, hk⟩)
        have hmin_lt : ((min q (3 / 4) : ℚ) : ℝ) < β := by
          by_contra hle; push Not at hle
          exact hβ_not_mem ⟨by push_cast; exact hβ_mem.1.1, hle⟩
        push_cast at hmin_lt
        rcases min_cases (q : ℝ) (3 / 4 : ℝ) with ⟨heq, _⟩ | ⟨heq, _⟩
        · exact heq ▸ hmin_lt
        · exfalso; linarith [hβ_mem.1.2]
  have hβ_re : REPred fun q : ℚ ↦ (q : ℝ) < β := by
    let P : ℚ → ℕ → Bool := fun q N ↦
      decide (q < 1 / 4) ||
        coveredMidpoints ((List.range N).map omegaCoverSeq) (1 / 4) (min q (3 / 4))
    have hP_comp : Computable₂ P := by
      have hlist : Computable fun qN : ℚ × ℕ ↦ (List.range qN.2).map omegaCoverSeq :=
        Computable.list_map (Primrec.list_range.to_comp.comp Computable.snd)
          (computable_omegaCoverSeq.comp Computable.snd).to₂
      have hv : Computable fun qN : ℚ × ℕ ↦ min qN.1 (3 / 4) :=
        computable_rat_min.comp Computable.fst (Computable.const (3 / 4))
      exact Computable₂.mk <| computable_bool_or
        (computable_decide_rat_lt Computable.fst (Computable.const (1 / 4)))
        (computable_coveredMidpoints hlist (Computable.const (1 / 4)) hv)
    have hP_pred : ComputablePred fun qN : ℚ × ℕ ↦ P qN.1 qN.2 = true :=
      Computable.computablePred hP_comp
    refine (ComputablePred.rePred_exists (p := fun q N ↦ P q N = true) hP_pred).of_eq fun q ↦ ?_
    rw [hlt_iff q]
    simp only [P, Bool.or_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨N, hq | hcov⟩
      · exact Or.inl hq
      · refine Or.inr ⟨N, ?_⟩
        simpa [List.mem_map] using (coveredMidpoints_eq_true_iff _ _ _).mp hcov
    · rintro (hq | ⟨N, hN⟩)
      · exact ⟨0, Or.inl hq⟩
      · refine ⟨N, Or.inr ((coveredMidpoints_eq_true_iff _ _ _).mpr ?_)⟩
        simpa [List.mem_map] using hN
  exact ⟨β, hβ_Ioo, isLeftComputableReal_iff_rePred_lt.mpr hβ_re, hβ_rand⟩

end OmegaWitness

/-! ### Section 1 boundary counterexamples -/

section BoundaryCounterexamples

private lemma isLeftCEApprox_const_sub_two_inv_pow (q : ℚ) (shift : ℕ) :
    IsLeftCEApprox (fun n : ℕ ↦ q - (2 : ℚ)⁻¹ ^ (n + shift)) (q : ℝ) := by
  have hpow : Computable fun n : ℕ ↦ (2 : ℚ)⁻¹ ^ (n + shift) :=
    computable_rat_pow.comp (Computable.const (2 : ℚ)⁻¹)
      (Primrec.nat_add.to_comp.comp Computable.id (Computable.const shift))
  refine isLeftCEApprox_iff.mpr
    ⟨computable_rat_sub.comp (Computable.const q) hpow, fun m n hmn ↦ ?_, ?_⟩
  · have hpow_le : (2 : ℚ)⁻¹ ^ (n + shift) ≤ (2 : ℚ)⁻¹ ^ (m + shift) :=
      pow_le_pow_of_le_one (by positivity) (by norm_num) (Nat.add_le_add_right hmn shift)
    linarith
  · have htend0 : Filter.Tendsto (fun n : ℕ ↦ (2 : ℝ)⁻¹ ^ (n + shift)) Filter.atTop (nhds 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2 : ℝ)⁻¹) (by positivity) (by norm_num)).comp
        (Filter.tendsto_add_atTop_nat shift)
    simpa only [Rat.cast_sub, Rat.cast_pow, Rat.cast_inv, Rat.cast_ofNat, sub_zero] using
      tendsto_const_nhds.sub htend0

/-- Section 1 non-strict index-comparison boundary counterexample: `1/4 ≤_S 1/2` with Solovay
constant `1`, yet for the left-c.e. approximation `a_n = 1/4 - 2^{-(n+3)}` and constant
approximation `b_n = 1/2`, no index function `f : ℕ → ℕ` can satisfy the strict inequality
`1/4 - a_{f(n)} < 1 * (1/2 - b_n)`. -/
theorem solovayRed_index_nonStrict_counterexample :
    SolovayRedWithConst (1 / 4 : ℝ) (1 / 2 : ℝ) 1 ∧
      IsLeftCEApprox (fun n : ℕ ↦ 1 / 4 - (2 : ℚ)⁻¹ ^ (n + 3)) (1 / 4 : ℝ) ∧
      IsLeftCEApprox (fun _ : ℕ ↦ (1 / 2 : ℚ)) (1 / 2 : ℝ) ∧
      ¬ ∃ f : ℕ → ℕ, ∀ n : ℕ,
        (1 / 4 : ℝ) - ((1 / 4 - (2 : ℚ)⁻¹ ^ (f n + 3) : ℚ) : ℝ) <
          1 * ((1 / 2 : ℝ) - ((1 / 2 : ℚ) : ℝ)) := by
  let g : ℚ →. ℚ := fun q ↦
    bif decide (0 ≤ q) && decide (q < 1 / 2) then Part.some ((1 / 2 : ℚ) * q) else Part.none
  have hg_part : Partrec g := by
    have hcond : Computable fun q : ℚ ↦ decide (0 ≤ q) && decide (q < 1 / 2) :=
      computable_bool_and (computable_decide_rat_le (Computable.const 0) Computable.id)
        (computable_decide_rat_lt Computable.id (Computable.const (1 / 2 : ℚ)))
    exact (Partrec.cond hcond
      (computable_rat_mul.comp (Computable.const (1 / 2 : ℚ)) Computable.id).partrec
      Partrec.none).of_eq fun q ↦ by
      dsimp only [g]; cases decide (0 ≤ q) && decide (q < 1 / 2) <;> rfl
  have hcond_eq : ∀ {q : ℚ}, 0 ≤ q → q < 1 / 2 →
      (decide (0 ≤ q) && decide (q < 1 / 2)) = true := fun h1 h2 ↦
    Bool.and_eq_true_iff.mpr ⟨decide_eq_true h1, decide_eq_true h2⟩
  have hdom_iff : ∀ q : ℚ, (g q).Dom ↔ 0 ≤ q ∧ q < 1 / 2 := fun q ↦ by
    dsimp only [g]
    by_cases h : 0 ≤ q ∧ q < 1 / 2
    · simp only [hcond_eq h.1 h.2, Bool.cond_true, Part.some_dom, true_iff]; exact h
    · have hfalse : (decide (0 ≤ q) && decide (q < 1 / 2)) = false := by
        rw [Bool.and_eq_false_iff, decide_eq_false_iff_not, decide_eq_false_iff_not]
        exact not_and_or.mp h
      simp only [hfalse, Bool.cond_false, Part.not_none_dom, false_iff]; exact h
  have hget_eq : ∀ {q : ℚ} (hq0 : 0 ≤ q) (hqhalf : q < 1 / 2) (h : (g q).Dom),
      (g q).get h = (1 / 2 : ℚ) * q := fun hq0 hqhalf h ↦
    Part.mem_unique (Part.get_mem h)
      (by simp only [g, hcond_eq hq0 hqhalf, Bool.cond_true]; exact Part.mem_some _)
  have hunit : ∀ q : ℚ, ∀ h : (g q).Dom,
      0 ≤ q ∧ q < 1 ∧ 0 ≤ (g q).get h ∧ (g q).get h < 1 := fun q h ↦ by
    obtain ⟨hq0, hqhalf⟩ := (hdom_iff q).mp h
    rw [hget_eq hq0 hqhalf h]
    exact ⟨hq0, by linarith, by linarith, by linarith⟩
  have hsol : ∀ q : ℚ, 0 ≤ q → (q : ℝ) < (1 / 2 : ℝ) →
      ∃ h : (g q).Dom, 0 < (1 / 4 : ℝ) - ((g q).get h : ℝ) ∧
        (1 / 4 : ℝ) - ((g q).get h : ℝ) < 1 * ((1 / 2 : ℝ) - (q : ℝ)) := fun q hq0 hqhalf ↦ by
    have hqhalf' : q < 1 / 2 := Rat.cast_lt (K := ℝ).mp (by simpa using hqhalf)
    have hdom : (g q).Dom := (hdom_iff q).mpr ⟨hq0, hqhalf'⟩
    refine ⟨hdom, ?_, ?_⟩ <;> rw [hget_eq hq0 hqhalf' hdom] <;> push_cast <;> linarith
  have hvia : SolovayRedVia (1 / 4 : ℝ) (1 / 2 : ℝ) 1 g :=
    solovayRedVia_of_solovay_cond (by norm_num) hg_part hunit hsol
  refine ⟨solovayRedWithConst_iff.mpr ⟨g, hvia⟩,
    by simpa using isLeftCEApprox_const_sub_two_inv_pow (1 / 4 : ℚ) 3,
    isLeftCEApprox_iff.mpr ⟨Computable.const _, monotone_const, by simp⟩, ?_⟩
  rintro ⟨f, hf⟩
  have h0 := hf 0
  push_cast at h0
  have hpos : (0 : ℝ) < (2 : ℝ)⁻¹ ^ (f 0 + 3) := by positivity
  linarith

/-- Section 1 left-endpoint `q = 0` boundary counterexample: the constant approximation `0 ↗ 0`
and `b_n = 1/2 - 2^{-(n+2)} ↗ 1/2` satisfy `0 - a_n < 1 * (1/2 - b_n)` for all `n`, yet
`SolovayRedWithConst 0 (1/2) 1` fails because `0 < 0 - g(0)` cannot hold with `0 ≤ g(0)`. -/
theorem solovayRed_zero_leftEndpoint_counterexample :
    IsLeftCEApprox (fun _ : ℕ ↦ (0 : ℚ)) (0 : ℝ) ∧
      IsLeftCEApprox (fun n : ℕ ↦ 1 / 2 - (2 : ℚ)⁻¹ ^ (n + 2)) (1 / 2 : ℝ) ∧
      (∀ n : ℕ, (0 : ℝ) - ((0 : ℚ) : ℝ) <
        1 * ((1 / 2 : ℝ) - ((1 / 2 - (2 : ℚ)⁻¹ ^ (n + 2) : ℚ) : ℝ))) ∧
      ¬ SolovayRedWithConst (0 : ℝ) (1 / 2 : ℝ) 1 := by
  refine ⟨isLeftCEApprox_iff.mpr ⟨Computable.const 0, monotone_const, by simp⟩,
    by simpa using isLeftCEApprox_const_sub_two_inv_pow (1 / 2 : ℚ) 2, fun n ↦ ?_, ?_⟩
  · push_cast
    have hpos : (0 : ℝ) < (2 : ℝ)⁻¹ ^ (n + 2) := by positivity
    linarith
  · intro hsol
    obtain ⟨g, hg_via⟩ := solovayRedWithConst_iff.mp hsol
    obtain ⟨hg_tr, hg_cond⟩ := solovayRedVia_iff.mp hg_via
    obtain ⟨_, _, hg_unit, _, _⟩ := isTranslationFn_iff.mp hg_tr
    obtain ⟨hdom, hpos, _⟩ := hg_cond 0 le_rfl (by norm_num)
    have hnonneg : (0 : ℝ) ≤ ((g 0).get hdom : ℝ) := Rat.cast_nonneg.mpr (hg_unit 0 hdom).2.2.1
    linarith

end BoundaryCounterexamples

end Papers.arxiv_2407_14445
