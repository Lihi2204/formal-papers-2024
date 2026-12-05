module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Krumnow, Zoltán Zimborás, Jens
   Eisert, "Extendibility of fermionic states and rigorous ground state approximations of
   interacting fermionic systems", arXiv:2410.08322 (v1), https://arxiv.org/abs/2410.08322.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Convex.Majorization
public import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Weighted Sampling Without Replacement and Kochar–Korwar Majorization

This module formalizes weighted sampling without replacement (`sworProb`) and the inclusion
probability majorization inequalities used in Krumnow–Zimborás–Eisert (`arXiv:2410.08322v1`),
under standard Lean axioms:

1. **Weighted sampling without replacement** (Section 2, Eq. `defSWOR` & `eqMarginalProp`;
   Appendix A, Eq. `defCorrSWOR`): `sworProb`, recursive `Fin.snoc` factorization
   (`sworProb_snoc`), marginalization (`sworProb_marginal`, `sworProb_marginal_filter`,
   `sum_sworProb_comp_castLE`), total probability (`sum_sworProb_eq_one`), and the step-down
   bound (`sworProb_snoc_ge_mul`).
2. **Failure of marginalization for renormalized product tuples** (Appendix A,
   Eq. `defWrongSWOR`): `bhWrongSworProb` and the explicit `Fin 3` counterexample
   `exists_bhWrongSworProb_marginal_ne`.
3. **Inclusion probabilities and Kochar–Korwar majorization** (Appendix B.2): `sworInclProb`,
   expectation identity (`sum_sworProb_sum_eval`), total inclusion sum (`sum_sworInclProb_eq`),
   one-step recursion (`sworInclProb_succ`), weight monotonicity (`sworInclProb_mono`),
   antitone inclusion-to-weight ratios (`sworInclProb_div_antitone`), majorization
   `TauCeti.MajorizedBy (sworInclProb μ k) ((k : ℝ) • μ)` (`majorizedBy_sworInclProb`),
   quadratic bound (`sum_sworInclProb_mul_le`), and averaged bounds (`avg_sworInclProb_mul_le`,
   `avg_sworInclProb_mul_le_two_mul`).
-/

public section

namespace Papers.arxiv_2410_08322

open Finset

/-! ### Support Cardinality and Private Combinatorial Helpers -/

/-- The cardinality of the support `{i | μ i ≠ 0}` of a weight function `μ` on a finite type. -/
noncomputable def suppCard {V : Type*} [Fintype V] (μ : V → ℝ) : ℕ :=
  (@Finset.filter V (fun i ↦ μ i ≠ 0) (Classical.decPred _) Finset.univ).card

/-- Characterization of `suppCard` as the cardinality of the nonzero filter. -/
theorem suppCard_eq_card_filter {V : Type*} [Fintype V] (μ : V → ℝ)
    [DecidablePred fun i : V ↦ μ i ≠ 0] :
    suppCard μ = (Finset.univ.filter (fun i ↦ μ i ≠ 0)).card := by
  rw [suppCard]; congr 1; ext i; simp

/-- The support cardinality of `μ` is bounded above by the cardinality of `V`. -/
theorem suppCard_le_card {V : Type*} [Fintype V] (μ : V → ℝ) :
    suppCard μ ≤ Fintype.card V := by
  classical
  rw [suppCard_eq_card_filter]; exact Finset.card_le_univ _

private lemma one_sub_sum_image_pos {V ι : Type*} [Fintype V]
    {μ : V → ℝ} (hμ_nn : ∀ i, 0 ≤ μ i) (hμ_sum : ∑ i, μ i = 1)
    {s : Finset ι} {f : ι → V} (hf : Function.Injective f) (hs : s.card < suppCard μ) :
    0 < 1 - ∑ i ∈ s, μ (f i) := by
  classical
  rw [← Finset.sum_image (fun a _ b _ h ↦ hf h)]
  set S : Finset V := s.image f
  set supp : Finset V := Finset.univ.filter (fun i ↦ μ i ≠ 0)
  have hS : S.card < suppCard μ := lt_of_le_of_lt Finset.card_image_le hs
  have hnot : ¬ supp ⊆ S := fun hsub ↦
    Nat.not_le_of_gt hS (by simpa [suppCard_eq_card_filter, supp] using Finset.card_le_card hsub)
  obtain ⟨z, hz_supp, hz_notS⟩ := Finset.not_subset.mp hnot
  have hz_pos : 0 < μ z := lt_of_le_of_ne (hμ_nn z) (Ne.symm (Finset.mem_filter.mp hz_supp).2)
  have hsub : S ⊆ Finset.univ.erase z := fun i hi ↦
    Finset.mem_erase.mpr ⟨fun hiz ↦ hz_notS (hiz ▸ hi), Finset.mem_univ i⟩
  have hle : ∑ i ∈ S, μ i ≤ ∑ i ∈ Finset.univ.erase z, μ i :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ ↦ hμ_nn i)
  have herase : ∑ i ∈ Finset.univ.erase z, μ i = 1 - μ z := by
    rw [Finset.sum_erase_eq_sub (Finset.mem_univ z), hμ_sum]
  linarith

private lemma prod_le_prod_of_nonneg {ι : Type*} (s : Finset ι) {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha]
      have ha0 := hf a (Finset.mem_insert_self a s)
      have ha1 := hfg a (Finset.mem_insert_self a s)
      exact mul_le_mul ha1
        (ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
          (fun i hi ↦ hfg i (Finset.mem_insert_of_mem hi)))
        (Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)) (le_trans ha0 ha1)

private def snocEquiv {V : Type*} (k : ℕ) : (Fin k → V) × V ≃ (Fin (k + 1) → V) where
  toFun p := Fin.snoc p.1 p.2
  invFun t := (Fin.init t, t (Fin.last k))
  left_inv p := by
    ext i
    · change Fin.init (Fin.snoc (α := fun _ ↦ V) p.1 p.2) i = p.1 i; rw [Fin.init_snoc]
    · change Fin.snoc (α := fun _ ↦ V) p.1 p.2 (Fin.last k) = p.2; rw [Fin.snoc_last]
  right_inv t := Fin.snoc_init_self t

private lemma sum_fin_succ_eq_sum_snoc {V : Type*} [Fintype V] {k : ℕ}
    (F : (Fin (k + 1) → V) → ℝ) :
    ∑ t : Fin (k + 1) → V, F t = ∑ t : Fin k → V, ∑ x : V, F (Fin.snoc t x) := by
  calc ∑ t : Fin (k + 1) → V, F t
      = ∑ p : (Fin k → V) × V, F (Fin.snoc p.1 p.2) := by
          refine Fintype.sum_equiv (snocEquiv k).symm _ _ fun t ↦ ?_
          change F t = F (Fin.snoc (Fin.init t) (t (Fin.last k)))
          rw [Fin.snoc_init_self]
    _ = ∑ t : Fin k → V, ∑ x : V, F (Fin.snoc t x) := Fintype.sum_prod_type _

private lemma injective_snoc_iff {V : Type*} {k : ℕ} {t : Fin k → V} {x : V} :
    Function.Injective (Fin.snoc t x : Fin (k + 1) → V) ↔
      Function.Injective t ∧ x ∉ Set.range t := by
  constructor
  · intro h
    refine ⟨fun i j hij ↦
      Fin.castSucc_injective k (h (by simpa [Fin.snoc_castSucc] using hij)), ?_⟩
    rintro ⟨i, hi⟩
    exact Fin.castSucc_ne_last i (h (by rw [Fin.snoc_castSucc, Fin.snoc_last, hi]))
  · rintro ⟨ht, hx⟩ i j
    refine Fin.lastCases ?_ (fun i' ↦ ?_) i <;>
      refine Fin.lastCases ?_ (fun j' ↦ ?_) j <;> intro hij
    · rfl
    · rw [Fin.snoc_last, Fin.snoc_castSucc] at hij; exact absurd ⟨j', hij.symm⟩ hx
    · rw [Fin.snoc_castSucc, Fin.snoc_last] at hij; exact absurd ⟨i', hij⟩ hx
    · rw [Fin.snoc_castSucc, Fin.snoc_castSucc] at hij; exact congrArg Fin.castSucc (ht hij)

private lemma mem_range_snoc_iff {V : Type*} {k : ℕ} {t : Fin k → V} {x c : V} :
    c ∈ Set.range (Fin.snoc t x : Fin (k + 1) → V) ↔ c ∈ Set.range t ∨ c = x := by
  constructor
  · rintro ⟨i, hi⟩; revert hi
    refine Fin.lastCases ?_ (fun i' ↦ ?_) i <;> intro hi
    · right; rw [Fin.snoc_last] at hi; exact hi.symm
    · left; rw [Fin.snoc_castSucc] at hi; exact ⟨i', hi⟩
  · rintro (⟨i, hi⟩ | rfl)
    · exact ⟨i.castSucc, by rw [Fin.snoc_castSucc]; exact hi⟩
    · exact ⟨Fin.last k, by rw [Fin.snoc_last]⟩

private lemma le_swap_apply {V : Type*} [DecidableEq V] {μ : V → ℝ} {k : ℕ} {a b : V}
    (hab : μ b ≤ μ a) {t : Fin k → V} (ha : a ∉ Set.range t) (r : Fin k) :
    μ (t r) ≤ μ ((Equiv.swap a b ∘ t) r) := by
  simp only [Function.comp_apply]
  by_cases htb : t r = b
  · rw [htb, Equiv.swap_apply_right]; exact hab
  · rw [Equiv.swap_apply_of_ne_of_ne (fun h ↦ ha ⟨r, h⟩) htb]

private lemma swap_range_iff {V : Type*} [DecidableEq V] {k : ℕ} {a b : V} (t : Fin k → V) :
    (a ∈ Set.range (Equiv.swap a b ∘ t) ∧ b ∉ Set.range (Equiv.swap a b ∘ t)) ↔
      (b ∈ Set.range t ∧ a ∉ Set.range t) := by
  constructor
  · rintro ⟨⟨r, hr⟩, hb⟩
    exact ⟨⟨r, (Equiv.swap a b).injective (by simpa using hr)⟩,
      fun ⟨s, hs⟩ ↦ hb ⟨s, by simp [hs]⟩⟩
  · rintro ⟨⟨r, hr⟩, ha⟩
    exact ⟨⟨r, by simp [hr]⟩,
      fun ⟨s, hs⟩ ↦ ha ⟨s, (Equiv.swap a b).injective (by simpa using hs)⟩⟩

private lemma sum_ite_mem_le_of_swap_le {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ}
    {a b : V} {F : (Fin k → V) → ℝ}
    (hF : ∀ t : Fin k → V, b ∈ Set.range t → a ∉ Set.range t → F t ≤ F (Equiv.swap a b ∘ t)) :
    ∑ t : Fin k → V, (if b ∈ Set.range t then F t else 0) ≤
      ∑ t : Fin k → V, (if a ∈ Set.range t then F t else 0) := by
  have hinv : ∀ t : Fin k → V, Equiv.swap a b ∘ (Equiv.swap a b ∘ t) = t := fun t ↦ by ext r; simp
  rw [← sub_nonneg, ← Finset.sum_sub_distrib]
  have hsplit :
      (∑ t : Fin k → V,
        ((if a ∈ Set.range t then F t else 0) - (if b ∈ Set.range t then F t else 0))) =
      (∑ t ∈ Finset.univ.filter (fun t : Fin k → V ↦ a ∈ Set.range t ∧ b ∉ Set.range t), F t) -
      (∑ t ∈ Finset.univ.filter (fun t : Fin k → V ↦ b ∈ Set.range t ∧ a ∉ Set.range t),
        F t) := by
    rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    by_cases ha : a ∈ Set.range t <;> by_cases hb : b ∈ Set.range t <;> simp [ha, hb]
  rw [hsplit, sub_nonneg]
  have hbij :
      ∑ t ∈ Finset.univ.filter (fun t : Fin k → V ↦ a ∈ Set.range t ∧ b ∉ Set.range t), F t =
      ∑ t ∈ Finset.univ.filter (fun t : Fin k → V ↦ b ∈ Set.range t ∧ a ∉ Set.range t),
        F (Equiv.swap a b ∘ t) := by
    refine Finset.sum_bij (fun t _ ↦ Equiv.swap a b ∘ t) (fun t ht ↦ ?_)
      (fun t₁ _ t₂ _ h ↦ by
        have := congrArg (fun f ↦ Equiv.swap a b ∘ f) h; simpa [hinv] using this)
      (fun t ht ↦ ⟨Equiv.swap a b ∘ t, ?_, hinv t⟩) (fun t _ ↦ by rw [hinv])
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
      exact (swap_range_iff (Equiv.swap a b ∘ t)).mp (by simpa [hinv] using ht)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
      exact (swap_range_iff t).mpr ht
  rw [hbij]
  exact Finset.sum_le_sum fun t ht ↦
    hF t (Finset.mem_filter.mp ht).2.1 (Finset.mem_filter.mp ht).2.2

private lemma sum_ite_notMem_le_of_swap_le {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ}
    {a b : V} {F : (Fin k → V) → ℝ}
    (hF : ∀ t : Fin k → V, b ∈ Set.range t → a ∉ Set.range t → F t ≤ F (Equiv.swap a b ∘ t)) :
    ∑ t : Fin k → V, (if a ∉ Set.range t then F t else 0) ≤
      ∑ t : Fin k → V, (if b ∉ Set.range t then F t else 0) := by
  have h := sum_ite_mem_le_of_swap_le hF
  have htot : ∀ c : V,
      (∑ t : Fin k → V, if c ∈ Set.range t then F t else 0) +
        (∑ t : Fin k → V, if c ∉ Set.range t then F t else 0) = ∑ t : Fin k → V, F t := fun c ↦ by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun t _ ↦ by by_cases hc : c ∈ Set.range t <;> simp [hc]
  linarith [htot a, htot b]

/-! ### 1. Weighted Sampling Without Replacement -/

/-- Probability of drawing an ordered `k`-tuple `t : Fin k → V` without replacement according
to a distribution `μ : V → ℝ`. For `k = 0` this equals `1`; for `k + 1` it vanishes on
non-injective tuples and otherwise equals
`(∏ r, μ (t r)) / ∏ r, (1 - ∑ s with s.val < r.val, μ (t s))`. -/
noncomputable def sworProb {V : Type*} [DecidableEq V] (μ : V → ℝ) :
    ∀ k : ℕ, (Fin k → V) → ℝ
  | 0, _ => 1
  | k + 1, t =>
      if Function.Injective t then
        (∏ r : Fin (k + 1), μ (t r)) /
          (∏ r : Fin (k + 1), (1 - ∑ s : Fin (k + 1) with s.val < r.val, μ (t s)))
      else 0

/-- Drawing an empty tuple without replacement has probability `1`. -/
@[simp]
theorem sworProb_zero {V : Type*} [DecidableEq V] (μ : V → ℝ) (t : Fin 0 → V) :
    sworProb μ 0 t = 1 := by
  rw [sworProb]

/-- Explicit formula for `sworProb` on nonempty tuples `Fin (k + 1) → V`. -/
theorem sworProb_succ {V : Type*} [DecidableEq V] (μ : V → ℝ) (k : ℕ) (t : Fin (k + 1) → V) :
    sworProb μ (k + 1) t =
      if Function.Injective t then
        (∏ r : Fin (k + 1), μ (t r)) /
          (∏ r : Fin (k + 1), (1 - ∑ s : Fin (k + 1) with s.val < r.val, μ (t s)))
      else 0 := by
  rw [sworProb]

/-- Drawing a single element without replacement recovers `μ`. -/
@[simp]
theorem sworProb_one {V : Type*} [DecidableEq V] (μ : V → ℝ) (t : Fin 1 → V) :
    sworProb μ 1 t = μ (t 0) := by
  rw [sworProb_succ]; simp [Function.injective_of_subsingleton t]

/-- Non-injective tuples receive probability `0` under sampling without replacement. -/
theorem sworProb_of_not_injective {V : Type*} [DecidableEq V] {μ : V → ℝ} {k : ℕ}
    {t : Fin k → V} (ht : ¬ Function.Injective t) :
    sworProb μ k t = 0 := by
  cases k with
  | zero => exact absurd (Function.injective_of_subsingleton t) ht
  | succ k => simp [sworProb_succ, ht]

/-- A tuple containing an entry of zero weight has probability `0`. -/
theorem sworProb_eq_zero_of_apply_eq_zero {V : Type*} [DecidableEq V] {μ : V → ℝ} {k : ℕ}
    {t : Fin k → V} {r : Fin k} (hr : μ (t r) = 0) :
    sworProb μ k t = 0 := by
  cases k with
  | zero => exact r.elim0
  | succ k =>
      rw [sworProb_succ]; split_ifs
      · rw [Finset.prod_eq_zero (Finset.mem_univ r) hr, zero_div]
      · rfl

/-- Sampling without replacement probabilities are nonnegative for any probability vector `μ`. -/
theorem sworProb_nonneg {V : Type*} [Fintype V] [DecidableEq V] {μ : V → ℝ}
    (hμ_nn : ∀ i, 0 ≤ μ i) (hμ_sum : ∑ i, μ i = 1) (k : ℕ) (t : Fin k → V) :
    0 ≤ sworProb μ k t := by
  cases k with
  | zero => simp
  | succ k =>
      rw [sworProb_succ]; split_ifs with ht
      · refine div_nonneg (Finset.prod_nonneg fun r _ ↦ hμ_nn (t r))
          (Finset.prod_nonneg fun r _ ↦ ?_)
        rw [← Finset.sum_image (fun a _ b _ hab ↦ ht hab)]
        linarith [Finset.sum_le_univ_sum_of_nonneg (s :=
          (Finset.univ.filter fun s : Fin (k + 1) ↦ s.val < r.val).image t) hμ_nn]
      · exact le_rfl

private lemma sum_lt_castSucc_snoc {V : Type*} (μ : V → ℝ) {k : ℕ} (t : Fin k → V) (x : V)
    (r : Fin k) :
    ∑ s : Fin (k + 1) with s.val < r.castSucc.val, μ ((Fin.snoc t x : Fin (k + 1) → V) s) =
      ∑ s : Fin k with s.val < r.val, μ (t s) := by
  refine Finset.sum_bij (fun s hs ↦ ⟨s.val, by have := (Finset.mem_filter.mp hs).2; omega⟩)
    (fun s hs ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hs).2⟩)
    (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
    (fun s hs ↦ ⟨s.castSucc,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hs).2⟩, by ext; rfl⟩)
    (fun s hs ↦ ?_)
  have hcast : s = (⟨s.val, by have := (Finset.mem_filter.mp hs).2; omega⟩ : Fin k).castSucc := by
    ext; rfl
  conv_lhs => rw [hcast, Fin.snoc_castSucc]

private lemma sum_lt_last_snoc {V : Type*} (μ : V → ℝ) {k : ℕ} (t : Fin k → V) (x : V) :
    ∑ s : Fin (k + 1) with s.val < (Fin.last k).val, μ ((Fin.snoc t x : Fin (k + 1) → V) s) =
      ∑ s : Fin k, μ (t s) := by
  refine Finset.sum_bij (fun s hs ↦ ⟨s.val, (Finset.mem_filter.mp hs).2⟩)
    (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
    (fun s _ ↦ ⟨s.castSucc, Finset.mem_filter.mpr ⟨Finset.mem_univ _, s.isLt⟩, by ext; rfl⟩)
    (fun s hs ↦ ?_)
  have hcast : s = (⟨s.val, (Finset.mem_filter.mp hs).2⟩ : Fin k).castSucc := by ext; rfl
  conv_lhs => rw [hcast, Fin.snoc_castSucc]

/-- One-step recursion for `sworProb` when appending an entry `x` to a `k`-tuple `t`. -/
theorem sworProb_snoc {V : Type*} [DecidableEq V] (μ : V → ℝ) {k : ℕ} (t : Fin k → V) (x : V) :
    sworProb μ (k + 1) (Fin.snoc t x) =
      if x ∉ Set.range t then sworProb μ k t * (μ x / (1 - ∑ r : Fin k, μ (t r))) else 0 := by
  by_cases ht : Function.Injective t
  · by_cases hx : x ∉ Set.range t
    · have hsnoc : Function.Injective (Fin.snoc t x : Fin (k + 1) → V) :=
        injective_snoc_iff.mpr ⟨ht, hx⟩
      rw [ite_eq_left_iff.mpr fun nh ↦ absurd hx nh]
      cases k with
      | zero =>
          rw [sworProb_one, sworProb_zero]
          have h0 : (0 : Fin 1) = Fin.last 0 := rfl
          rw [h0, Fin.snoc_last]; simp
      | succ m =>
          rw [sworProb_succ, sworProb_succ]
          simp only [hsnoc, ht, ↓reduceIte]
          rw [Fin.prod_univ_castSucc (f := fun r : Fin (m + 2) ↦
                μ ((Fin.snoc t x : Fin (m + 2) → V) r)),
            Fin.prod_univ_castSucc (f := fun r : Fin (m + 2) ↦
                1 - ∑ s : Fin (m + 2) with s.val < r.val,
                  μ ((Fin.snoc t x : Fin (m + 2) → V) s))]
          simp only [Fin.snoc_castSucc, Fin.snoc_last, sum_lt_castSucc_snoc, sum_lt_last_snoc]
          rw [mul_div_mul_comm]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hx,
        sworProb_of_not_injective fun h ↦ hx (injective_snoc_iff.mp h).2]
  · rw [sworProb_of_not_injective fun h ↦ ht (injective_snoc_iff.mp h).1,
      sworProb_of_not_injective ht]; simp

/-- Marginalization property of weighted sampling without replacement: summing over the last
coordinate recovers the `k`-tuple distribution. -/
theorem sworProb_marginal {V : Type*} [Fintype V] [DecidableEq V] {μ : V → ℝ}
    (hμ_nn : ∀ i, 0 ≤ μ i) (hμ_sum : ∑ i, μ i = 1) {k : ℕ} (hk : k < suppCard μ)
    (t : Fin k → V) :
    ∑ x : V, sworProb μ (k + 1) (Fin.snoc t x) = sworProb μ k t := by
  simp_rw [sworProb_snoc]
  by_cases ht : Function.Injective t
  · have hsum_filt : ∑ x ∈ Finset.univ.filter (fun x ↦ x ∉ Set.range t), μ x =
        1 - ∑ r : Fin k, μ (t r) := by
      have hset : Finset.univ.filter (fun x ↦ x ∉ Set.range t) =
          Finset.univ \ Finset.univ.image t := by ext x; simp [Set.mem_range]
      rw [hset, Finset.sum_sdiff_eq_sub (Finset.subset_univ _), hμ_sum,
        Finset.sum_image (fun a _ b _ hab ↦ ht hab)]
    have hden_pos : 0 < 1 - ∑ r : Fin k, μ (t r) :=
      one_sub_sum_image_pos hμ_nn hμ_sum ht (by simpa using hk)
    rw [← Finset.sum_filter, ← Finset.mul_sum, ← Finset.sum_div, hsum_filt,
      div_self (ne_of_gt hden_pos), mul_one]
  · simp [sworProb_of_not_injective ht]

/-- Filtered form of the marginalization property, summing over `x ∉ Set.range t`. -/
theorem sworProb_marginal_filter {V : Type*} [Fintype V] [DecidableEq V] {μ : V → ℝ}
    (hμ_nn : ∀ i, 0 ≤ μ i) (hμ_sum : ∑ i, μ i = 1) {k : ℕ} (hk : k < suppCard μ)
    (t : Fin k → V) :
    ∑ x ∈ Finset.univ.filter (fun x ↦ x ∉ Set.range t), sworProb μ (k + 1) (Fin.snoc t x) =
      sworProb μ k t := by
  rw [← sworProb_marginal hμ_nn hμ_sum hk t, Finset.sum_filter]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases hx : x ∉ Set.range t
  · rw [ite_eq_left_iff.mpr fun nh ↦ absurd hx nh]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hx, sworProb_snoc,
      ite_eq_right_iff.mpr fun h ↦ absurd h hx]

/-- Marginalizing the trailing coordinates of a `k`-tuple drawn without replacement recovers
the prefix `m`-tuple distribution `sworProb μ m`. -/
theorem sum_sworProb_comp_castLE {V : Type*} [Fintype V] [DecidableEq V]
    {μ : V → ℝ} (hμ_nn : ∀ i, 0 ≤ μ i) (hμ_sum : ∑ i, μ i = 1)
    {m k : ℕ} (hmk : m ≤ k) (hk : k ≤ suppCard μ) (g : (Fin m → V) → ℝ) :
    ∑ t : Fin k → V, sworProb μ k t * g (fun r ↦ t (Fin.castLE hmk r)) =
      ∑ s : Fin m → V, sworProb μ m s * g s := by
  induction k with
  | zero => obtain rfl : m = 0 := Nat.le_zero.mp hmk; rfl
  | succ k ih =>
      rcases Nat.eq_or_lt_of_le hmk with rfl | hlt
      · rfl
      · have hmk' : m ≤ k := Nat.lt_succ_iff.mp hlt
        have hk' : k < suppCard μ := Nat.lt_of_succ_le hk
        rw [sum_fin_succ_eq_sum_snoc]
        have hstep : ∀ t : Fin k → V,
            (∑ x : V, sworProb μ (k + 1) (Fin.snoc t x) *
                g (fun r ↦ (Fin.snoc t x : Fin (k + 1) → V) (Fin.castLE hmk r))) =
              sworProb μ k t * g (fun r ↦ t (Fin.castLE hmk' r)) := fun t ↦ by
          have harg : ∀ x : V, (fun r ↦ (Fin.snoc t x : Fin (k + 1) → V) (Fin.castLE hmk r)) =
              fun r ↦ t (Fin.castLE hmk' r) := fun x ↦ by
            ext r; have hcast : Fin.castLE hmk r = (Fin.castLE hmk' r).castSucc := by ext; rfl
            rw [hcast, Fin.snoc_castSucc]
          simp_rw [harg, ← Finset.sum_mul, sworProb_marginal hμ_nn hμ_sum hk' t]
        simp_rw [hstep]
        exact ih hmk' (Nat.le_of_lt hk')

/-- Weighted sampling without replacement defines a normalized probability distribution over
`Fin k → V` whenever `k ≤ suppCard μ`. -/
theorem sum_sworProb_eq_one {V : Type*} [Fintype V] [DecidableEq V] {μ : V → ℝ}
    (hμ_nn : ∀ i, 0 ≤ μ i) (hμ_sum : ∑ i, μ i = 1) {k : ℕ} (hk : k ≤ suppCard μ) :
    ∑ t : Fin k → V, sworProb μ k t = 1 := by
  simpa using sum_sworProb_comp_castLE hμ_nn hμ_sum (Nat.zero_le k) hk (fun _ ↦ (1 : ℝ))

/-- Lower bound comparing one step of sampling without replacement to independent sampling. -/
theorem sworProb_snoc_ge_mul {V : Type*} [Fintype V] [DecidableEq V] {μ : V → ℝ}
    (hμ_nn : ∀ i, 0 ≤ μ i) (hμ_sum : ∑ i, μ i = 1) {k : ℕ} (hk : k < suppCard μ)
    {t : Fin k → V} {x : V} (hx : x ∉ Set.range t) :
    sworProb μ k t * μ x ≤ sworProb μ (k + 1) (Fin.snoc t x) := by
  rw [sworProb_snoc, ite_eq_left_iff.mpr fun nh ↦ absurd hx nh]
  by_cases ht : Function.Injective t
  · have hden_pos : 0 < 1 - ∑ r : Fin k, μ (t r) :=
      one_sub_sum_image_pos hμ_nn hμ_sum ht (by simpa using hk)
    have hden_le : 1 - ∑ r : Fin k, μ (t r) ≤ 1 := by
      have hnn : 0 ≤ ∑ r : Fin k, μ (t r) := Finset.sum_nonneg fun r _ ↦ hμ_nn (t r)
      linarith
    have hdiv : μ x ≤ μ x / (1 - ∑ r : Fin k, μ (t r)) :=
      (le_div_iff₀ hden_pos).mpr (mul_le_of_le_one_right (hμ_nn x) hden_le)
    exact mul_le_mul_of_nonneg_left hdiv (sworProb_nonneg hμ_nn hμ_sum k t)
  · simp [sworProb_of_not_injective ht]

/-! ### 2. Failure of Marginalization for Renormalized Product Tuples -/

/-- Renormalized product distribution over injective `m`-tuples, obtained by restricting `μ^⊗ m`
to injective tuples and renormalizing globally. -/
noncomputable def bhWrongSworProb {V : Type*} [Fintype V] [DecidableEq V]
    (μ : V → ℝ) (m : ℕ) (t : Fin m → V) : ℝ :=
  if Function.Injective t then
    (∏ r : Fin m, μ (t r)) /
      (∑ s : Fin m → V, if Function.Injective s then ∏ r : Fin m, μ (s r) else 0)
  else 0

/-- Definitional unfolding of `bhWrongSworProb`. -/
theorem bhWrongSworProb_apply {V : Type*} [Fintype V] [DecidableEq V]
    (μ : V → ℝ) (m : ℕ) (t : Fin m → V) :
    bhWrongSworProb μ m t =
      if Function.Injective t then
        (∏ r : Fin m, μ (t r)) /
          (∑ s : Fin m → V, if Function.Injective s then ∏ r : Fin m, μ (s r) else 0)
      else 0 := by
  rw [bhWrongSworProb]

/-- Concrete `Fin 3` witness showing that `bhWrongSworProb` fails the one-step marginalization
property: for `μ = ![1/2, 1/4, 1/4]`, the marginal at `![0]` is `2/5 ≠ 1/2`. -/
theorem exists_bhWrongSworProb_marginal_ne :
    ∃ μ : Fin 3 → ℝ, (∀ i, 0 ≤ μ i) ∧ (∑ i, μ i = 1) ∧ 1 < suppCard μ ∧
      ∑ x : Fin 3, bhWrongSworProb μ 2 (Fin.snoc ![0] x) ≠ bhWrongSworProb μ 1 ![0] := by
  classical
  let μ : Fin 3 → ℝ := ![(1 : ℝ) / 2, 1 / 4, 1 / 4]
  have hμ_nn : ∀ i, 0 ≤ μ i := fun i ↦ by fin_cases i <;> norm_num [μ]
  have hμ_sum : ∑ i, μ i = 1 := by simp [Fin.sum_univ_three, μ]; norm_num
  have hsupp : 1 < suppCard μ := by
    have hall : Finset.univ.filter (fun i : Fin 3 ↦ μ i ≠ 0) = Finset.univ := by
      ext i; fin_cases i <;> norm_num [μ]
    rw [suppCard_eq_card_filter, hall]; decide
  have hden1 : (∑ s : Fin 1 → Fin 3,
      if Function.Injective s then ∏ r : Fin 1, μ (s r) else 0) = 1 := by
    simp only [Function.injective_of_subsingleton, ↓reduceIte, Fin.prod_univ_one]
    exact (Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin 3)) _ _ fun _ ↦ rfl).trans hμ_sum
  have h1_val : bhWrongSworProb μ 1 ![0] = 1 / 2 := by
    rw [bhWrongSworProb_apply,
      ite_eq_left_iff.mpr fun h ↦ absurd (Function.injective_of_subsingleton _) h, hden1, div_one]
    simp [μ]
  have hden2 : (∑ s : Fin 2 → Fin 3,
      if Function.Injective s then ∏ r : Fin 2, μ (s r) else 0) = 5 / 8 := by
    rw [sum_fin_succ_eq_sum_snoc]
    have hfun : ∀ t : Fin 1 → Fin 3,
        (∑ x : Fin 3, if Function.Injective (Fin.snoc t x : Fin 2 → Fin 3)
            then ∏ r : Fin 2, μ ((Fin.snoc t x : Fin 2 → Fin 3) r) else 0) =
          ∑ x : Fin 3, if x ≠ t 0 then μ (t 0) * μ x else 0 := fun t ↦ by
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      have hiff : Function.Injective (Fin.snoc t x : Fin 2 → Fin 3) ↔ x ≠ t 0 := by
        rw [injective_snoc_iff]
        exact ⟨fun ⟨_, hx⟩ heq ↦ hx ⟨0, heq.symm⟩,
          fun hne ↦ ⟨Function.injective_of_subsingleton t, fun ⟨i, hi⟩ ↦ by
            fin_cases i; exact hne hi.symm⟩⟩
      simp only [hiff, Fin.prod_univ_two, show (0 : Fin 2) = (0 : Fin 1).castSucc from rfl,
        show (1 : Fin 2) = Fin.last 1 from rfl, Fin.snoc_castSucc, Fin.snoc_last]
    simp_rw [hfun]
    have heq : (∑ t : Fin 1 → Fin 3, ∑ x : Fin 3, if x ≠ t 0 then μ (t 0) * μ x else 0) =
        ∑ a : Fin 3, ∑ x : Fin 3, if x ≠ a then μ a * μ x else 0 :=
      Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin 3)) _ _ fun _ ↦ rfl
    rw [heq]
    simp [Fin.sum_univ_three, μ]; norm_num
  have h2_val : ∑ x : Fin 3, bhWrongSworProb μ 2 (Fin.snoc ![0] x) = 2 / 5 := by
    rw [Fin.sum_univ_three]
    have h0 : ¬ Function.Injective (Fin.snoc (![(0 : Fin 3)]) (0 : Fin 3) : Fin 2 → Fin 3) :=
      injective_snoc_iff.not.mpr (by simp)
    have h1 : Function.Injective (Fin.snoc (![(0 : Fin 3)]) (1 : Fin 3) : Fin 2 → Fin 3) :=
      injective_snoc_iff.mpr ⟨Function.injective_of_subsingleton _, by simp⟩
    have h2 : Function.Injective (Fin.snoc (![(0 : Fin 3)]) (2 : Fin 3) : Fin 2 → Fin 3) :=
      injective_snoc_iff.mpr ⟨Function.injective_of_subsingleton _, by simp⟩
    rw [bhWrongSworProb_apply, bhWrongSworProb_apply, bhWrongSworProb_apply]
    simp only [h0, h1, h2, ↓reduceIte, hden2]; simp [Fin.prod_univ_two, μ]; norm_num
  exact ⟨μ, hμ_nn, hμ_sum, hsupp, by rw [h1_val, h2_val]; norm_num⟩

/-! ### 3. Inclusion Probabilities, Antitone Ratio, and Kochar–Korwar Majorization -/

/-- Inclusion probability that element `c : V` appears in a `k`-tuple drawn without replacement
according to `μ : V → ℝ`. -/
noncomputable def sworInclProb {V : Type*} [Fintype V] [DecidableEq V]
    (μ : V → ℝ) (k : ℕ) (c : V) : ℝ :=
  ∑ t : Fin k → V, if c ∈ Set.range t then sworProb μ k t else 0

/-- Definitional unfolding of `sworInclProb`. -/
theorem sworInclProb_apply {V : Type*} [Fintype V] [DecidableEq V]
    (μ : V → ℝ) (k : ℕ) (c : V) :
    sworInclProb μ k c = ∑ t : Fin k → V, if c ∈ Set.range t then sworProb μ k t else 0 := by
  rw [sworInclProb]

/-- No element is included in a `0`-tuple. -/
@[simp]
theorem sworInclProb_zero {V : Type*} [Fintype V] [DecidableEq V] (μ : V → ℝ) (c : V) :
    sworInclProb μ 0 c = 0 := by
  simp [sworInclProb_apply]

/-- For a single draw, the inclusion probability equals `μ`. -/
@[simp]
theorem sworInclProb_one {V : Type*} [Fintype V] [DecidableEq V] (μ : V → ℝ) (c : V) :
    sworInclProb μ 1 c = μ c := by
  rw [sworInclProb_apply]
  have heq : (∑ t : Fin 1 → V, if c ∈ Set.range t then sworProb μ 1 t else 0) =
      ∑ x : V, if c = x then μ x else 0 := by
    refine Fintype.sum_equiv (Equiv.funUnique (Fin 1) V) _ _ fun t ↦ ?_
    have hmem : c ∈ Set.range t ↔ c = t 0 :=
      ⟨fun ⟨i, hi⟩ ↦ by fin_cases i; exact hi.symm, fun h ↦ ⟨0, h.symm⟩⟩
    simp [hmem, sworProb_one]
  rw [heq]; simp

/-- Inclusion probabilities are nonnegative. -/
theorem sworInclProb_nonneg {V : Type*} [Fintype V] [DecidableEq V] {μ : V → ℝ}
    (hμ_nn : ∀ i, 0 ≤ μ i) (hμ_sum : ∑ i, μ i = 1) (k : ℕ) (c : V) :
    0 ≤ sworInclProb μ k c := by
  rw [sworInclProb_apply]
  exact Finset.sum_nonneg fun t _ ↦ by split_ifs <;> [exact sworProb_nonneg hμ_nn hμ_sum k t; rfl]

/-- An element of zero weight has zero inclusion probability. -/
theorem sworInclProb_eq_zero_of_eq_zero {V : Type*} [Fintype V] [DecidableEq V] {μ : V → ℝ}
    {k : ℕ} {c : V} (hc : μ c = 0) :
    sworInclProb μ k c = 0 := by
  rw [sworInclProb_apply]
  refine Finset.sum_eq_zero fun t _ ↦ ?_
  split_ifs with hmem
  · obtain ⟨r, hr⟩ := hmem; exact sworProb_eq_zero_of_apply_eq_zero (hr ▸ hc)
  · rfl

/-- Linearity of expectation over tuple coordinates in terms of inclusion probabilities. -/
theorem sum_sworProb_sum_eval {V : Type*} [Fintype V] [DecidableEq V] (μ : V → ℝ) (k : ℕ)
    (f : V → ℝ) :
    ∑ t : Fin k → V, sworProb μ k t * ∑ r : Fin k, f (t r) =
      ∑ c : V, sworInclProb μ k c * f c := by
  have h1 : ∀ t : Fin k → V,
      sworProb μ k t * ∑ r : Fin k, f (t r) =
        ∑ c : V, (if c ∈ Set.range t then sworProb μ k t else 0) * f c := fun t ↦ by
    by_cases ht : Function.Injective t
    · have himg : ∑ r : Fin k, f (t r) = ∑ c : V, if c ∈ Set.range t then f c else 0 := by
        rw [← Finset.sum_image (f := f) (g := t) (fun a _ b _ hab ↦ ht hab), ← Finset.sum_filter]
        exact Finset.sum_congr (by ext c; simp [Set.mem_range]) fun _ _ ↦ rfl
      rw [himg, Finset.mul_sum]
      exact Finset.sum_congr rfl fun c _ ↦ by split_ifs <;> ring
    · simp [sworProb_of_not_injective ht]
  simp_rw [h1]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun c _ ↦ by rw [sworInclProb_apply, Finset.sum_mul]

/-- The inclusion probabilities of a `k`-draw sum to `k` whenever `k ≤ suppCard μ`. -/
theorem sum_sworInclProb_eq {V : Type*} [Fintype V] [DecidableEq V] {μ : V → ℝ}
    (hμ_nn : ∀ i, 0 ≤ μ i) (hμ_sum : ∑ i, μ i = 1) {k : ℕ} (hk : k ≤ suppCard μ) :
    ∑ c : V, sworInclProb μ k c = (k : ℝ) := by
  have h := sum_sworProb_sum_eval μ k (fun _ ↦ (1 : ℝ))
  simp only [mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← Finset.sum_mul] at h
  rw [sum_sworProb_eq_one hμ_nn hμ_sum hk, one_mul] at h
  exact h.symm

/-- One-step recursion expressing `sworInclProb μ (k + 1) c` in terms of `sworInclProb μ k c`
and tuples avoiding `c`. -/
theorem sworInclProb_succ {V : Type*} [Fintype V] [DecidableEq V] {μ : V → ℝ}
    (hμ_nn : ∀ i, 0 ≤ μ i) (hμ_sum : ∑ i, μ i = 1) {k : ℕ} (hk : k < suppCard μ) (c : V) :
    sworInclProb μ (k + 1) c =
      sworInclProb μ k c +
        μ c * ∑ t : Fin k → V,
          if c ∉ Set.range t then sworProb μ k t / (1 - ∑ r : Fin k, μ (t r)) else 0 := by
  rw [sworInclProb_apply, sworInclProb_apply, sum_fin_succ_eq_sum_snoc, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  by_cases hc : c ∈ Set.range t
  · have hmem : ∀ x : V, c ∈ Set.range (Fin.snoc t x : Fin (k + 1) → V) := fun x ↦
      mem_range_snoc_iff.mpr (Or.inl hc)
    simp only [hmem, ↓reduceIte, hc, not_true_eq_false, mul_zero, add_zero]
    exact sworProb_marginal hμ_nn hμ_sum hk t
  · have hmem : ∀ x : V, c ∈ Set.range (Fin.snoc t x : Fin (k + 1) → V) ↔ x = c := fun x ↦ by
      rw [mem_range_snoc_iff]
      exact ⟨fun h ↦ (h.resolve_left hc).symm, fun h ↦ Or.inr h.symm⟩
    simp only [hmem, hc, ↓reduceIte, not_false_eq_true, zero_add]
    rw [Finset.sum_ite_eq' Finset.univ c]
    simp only [Finset.mem_univ, ↓reduceIte, sworProb_snoc, hc, not_false_eq_true]
    ring

private lemma sworProb_le_swap {V : Type*} [Fintype V] [DecidableEq V] {μ : V → ℝ}
    (hμ_nn : ∀ i, 0 ≤ μ i) (hμ_sum : ∑ i, μ i = 1) {k : ℕ} (hk : k ≤ suppCard μ)
    {a b : V} (hab : μ b ≤ μ a) {t : Fin k → V} (ha : a ∉ Set.range t) :
    sworProb μ k t ≤ sworProb μ k (Equiv.swap a b ∘ t) := by
  have hle_coord := le_swap_apply hab ha
  cases k with
  | zero => simp
  | succ m =>
      by_cases ht : Function.Injective t
      · have ht' : Function.Injective (Equiv.swap a b ∘ t) := (Equiv.swap a b).injective.comp ht
        rw [sworProb_succ, sworProb_succ]; simp only [ht, ht', ↓reduceIte]
        have hnum := prod_le_prod_of_nonneg Finset.univ (fun r _ ↦ hμ_nn (t r))
          (fun r _ ↦ hle_coord r)
        have hden_pos : ∀ r : Fin (m + 1),
            0 < 1 - ∑ s : Fin (m + 1) with s.val < r.val, μ ((Equiv.swap a b ∘ t) s) := fun r ↦ by
          have hlt_univ : (Finset.univ.filter fun s : Fin (m + 1) ↦ s.val < r.val) ⊂
              Finset.univ :=
            (Finset.ssubset_iff_of_subset (Finset.subset_univ _)).mpr
              ⟨r, Finset.mem_univ r, by simp⟩
          exact one_sub_sum_image_pos hμ_nn hμ_sum ht'
            (lt_of_lt_of_le (by simpa using Finset.card_lt_card hlt_univ) hk)
        exact div_le_div₀ (Finset.prod_nonneg fun r _ ↦ hμ_nn _) hnum
          (Finset.prod_pos fun r _ ↦ hden_pos r)
          (prod_le_prod_of_nonneg Finset.univ (fun r _ ↦ le_of_lt (hden_pos r))
            (fun r _ ↦ sub_le_sub_left (Finset.sum_le_sum fun s _ ↦ hle_coord s) 1))
      · have ht' : ¬ Function.Injective (Equiv.swap a b ∘ t) := fun h ↦
          ht fun i j hij ↦ h (by simp [hij])
        rw [sworProb_of_not_injective ht, sworProb_of_not_injective ht']

/-- Inclusion probabilities are monotone in the underlying weights `μ`. -/
theorem sworInclProb_mono {V : Type*} [Fintype V] [DecidableEq V] {μ : V → ℝ}
    (hμ_nn : ∀ i, 0 ≤ μ i) (hμ_sum : ∑ i, μ i = 1) {k : ℕ} (hk : k ≤ suppCard μ)
    {a b : V} (hab : μ b ≤ μ a) :
    sworInclProb μ k b ≤ sworInclProb μ k a := by
  rw [sworInclProb_apply, sworInclProb_apply]
  exact sum_ite_mem_le_of_swap_le fun t _ ha ↦ sworProb_le_swap hμ_nn hμ_sum hk hab ha

/-- Antitone ratio property of weighted sampling without replacement (Kochar–Korwar):
heavier elements have smaller inclusion-probability-to-weight ratios `p_k(a) / μ(a)`. -/
theorem sworInclProb_div_antitone {V : Type*} [Fintype V] [DecidableEq V] {μ : V → ℝ}
    (hμ_nn : ∀ i, 0 ≤ μ i) (hμ_sum : ∑ i, μ i = 1) {k : ℕ} (hk : k ≤ suppCard μ)
    {a b : V} (hb_pos : 0 < μ b) (hab : μ b ≤ μ a) :
    sworInclProb μ k a / μ a ≤ sworInclProb μ k b / μ b := by
  have ha_pos : 0 < μ a := lt_of_lt_of_le hb_pos hab
  induction k with
  | zero => simp
  | succ m ih =>
      have hm_lt : m < suppCard μ := Nat.lt_of_succ_le hk
      have hm_le : m ≤ suppCard μ := Nat.le_of_lt hm_lt
      rw [sworInclProb_succ hμ_nn hμ_sum hm_lt a, sworInclProb_succ hμ_nn hμ_sum hm_lt b,
        add_div, add_div, mul_div_cancel_left₀ _ (ne_of_gt ha_pos),
        mul_div_cancel_left₀ _ (ne_of_gt hb_pos)]
      refine add_le_add (ih hm_le) (sum_ite_notMem_le_of_swap_le fun t _ ha ↦ ?_)
      by_cases hinj : Function.Injective t
      · have hinj' : Function.Injective (Equiv.swap a b ∘ t) :=
          (Equiv.swap a b).injective.comp hinj
        exact div_le_div₀ (sworProb_nonneg hμ_nn hμ_sum m _)
          (sworProb_le_swap hμ_nn hμ_sum hm_le hab ha)
          (one_sub_sum_image_pos hμ_nn hμ_sum hinj' (by simpa using hm_lt))
          (sub_le_sub_left (Finset.sum_le_sum fun r _ ↦ le_swap_apply hab ha r) 1)
      · have hinj' : ¬ Function.Injective (Equiv.swap a b ∘ t) := fun h ↦
          hinj fun i j hij ↦ h (by simp [hij])
        simp [sworProb_of_not_injective hinj, sworProb_of_not_injective hinj']

private lemma sworInclProb_mul_le_mul_sworInclProb {V : Type*} [Fintype V] [DecidableEq V]
    {μ : V → ℝ} (hμ_nn : ∀ i, 0 ≤ μ i) (hμ_sum : ∑ i, μ i = 1) {k : ℕ} (hk : k ≤ suppCard μ)
    {a b : V} (hab : μ b ≤ μ a) :
    sworInclProb μ k a * μ b ≤ sworInclProb μ k b * μ a := by
  rcases eq_or_lt_of_le (hμ_nn b) with hb0 | hb_pos
  · rw [← hb0, mul_zero, sworInclProb_eq_zero_of_eq_zero hb0.symm, zero_mul]
  · exact (div_le_div_iff₀ (lt_of_lt_of_le hb_pos hab) hb_pos).mp
      (sworInclProb_div_antitone hμ_nn hμ_sum hk hb_pos hab)

/-- Quadratic correlation bound: `∑ c, p_k(c) μ(c) ≤ k ∑ c, μ(c)^2`. -/
theorem sum_sworInclProb_mul_le {V : Type*} [Fintype V] [DecidableEq V] {μ : V → ℝ}
    (hμ_nn : ∀ i, 0 ≤ μ i) (hμ_sum : ∑ i, μ i = 1) {k : ℕ} (hk : k ≤ suppCard μ) :
    ∑ c : V, sworInclProb μ k c * μ c ≤ (k : ℝ) * ∑ c : V, μ c ^ 2 := by
  have hsum_nn :
      0 ≤ ∑ a : V, ∑ b : V,
        (μ a - μ b) * (sworInclProb μ k b * μ a - sworInclProb μ k a * μ b) := by
    refine Finset.sum_nonneg fun a _ ↦ Finset.sum_nonneg fun b _ ↦ ?_
    rcases le_total (μ b) (μ a) with hab | hba
    · exact mul_nonneg (sub_nonneg.mpr hab)
        (sub_nonneg.mpr (sworInclProb_mul_le_mul_sworInclProb hμ_nn hμ_sum hk hab))
    · linarith [mul_nonneg (sub_nonneg.mpr hba)
        (sub_nonneg.mpr (sworInclProb_mul_le_mul_sworInclProb hμ_nn hμ_sum hk hba))]
  have hexpand :
      (∑ a : V, ∑ b : V,
        (μ a - μ b) * (sworInclProb μ k b * μ a - sworInclProb μ k a * μ b)) =
      2 * ((k : ℝ) * ∑ c : V, μ c ^ 2 - ∑ c : V, sworInclProb μ k c * μ c) := by
    have hterm : ∀ a b : V,
        (μ a - μ b) * (sworInclProb μ k b * μ a - sworInclProb μ k a * μ b) =
        (μ a ^ 2 * sworInclProb μ k b + sworInclProb μ k a * μ b ^ 2) -
          ((sworInclProb μ k a * μ a) * μ b + μ a * (sworInclProb μ k b * μ b)) := fun a b ↦ by
      ring
    simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.sum_mul, hμ_sum, sum_sworInclProb_eq hμ_nn hμ_sum hk]
    ring
  linarith

/-- Kochar–Korwar majorization: the vector of inclusion probabilities `(p_k(c))_c` is majorized
by `k • μ` whenever `k ≤ suppCard μ`. -/
theorem majorizedBy_sworInclProb {n : ℕ} {μ : Fin n → ℝ}
    (hμ_nn : ∀ i, 0 ≤ μ i) (hμ_sum : ∑ i, μ i = 1) {k : ℕ} (hk : k ≤ suppCard μ) :
    TauCeti.MajorizedBy (sworInclProb μ k) ((k : ℝ) • μ) := by
  rw [TauCeti.majorizedBy_iff_weaklySubmajorizedBy_and_sum_eq]
  refine ⟨?_, ?_⟩
  · obtain ⟨σ, hσ⟩ := TauCeti.exists_perm_decSort μ
    let μ' : Fin n → ℝ := μ ∘ σ
    let p' : Fin n → ℝ := sworInclProb μ k ∘ σ
    have hμ'_anti : Antitone μ' := by
      rw [show μ' = TauCeti.decSort μ from hσ.symm]; exact TauCeti.decSort_antitone μ
    have hdec_p : TauCeti.decSort (sworInclProb μ k) = p' := by
      rw [← TauCeti.decSort_comp_perm (sworInclProb μ k) σ]
      exact TauCeti.decSort_eq_self_of_antitone fun i j hij ↦
        sworInclProb_mono hμ_nn hμ_sum hk (hμ'_anti hij)
    have hdec_kμ : TauCeti.decSort ((k : ℝ) • μ) = (k : ℝ) • μ' := by
      rw [← TauCeti.decSort_comp_perm ((k : ℝ) • μ) σ]
      exact TauCeti.decSort_eq_self_of_antitone fun i j hij ↦
        mul_le_mul_of_nonneg_left (hμ'_anti hij) (Nat.cast_nonneg k)
    have hsum_μ' : ∑ i : Fin n, μ' i = 1 :=
      by simpa [μ'] using (Equiv.sum_comp σ μ).trans hμ_sum
    have hsum_p' : ∑ i : Fin n, p' i = (k : ℝ) := by
      simpa [p'] using (Equiv.sum_comp σ (sworInclProb μ k)).trans
        (sum_sworInclProb_eq hμ_nn hμ_sum hk)
    rw [TauCeti.weaklySubmajorizedBy_iff]
    intro m
    rw [hdec_p, hdec_kμ, TauCeti.prefixSum_def, TauCeti.prefixSum_def]
    set L : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ i.val < m
    set R : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ ¬ i.val < m
    have hpart_μ : ∑ i ∈ L, μ' i + ∑ j ∈ R, μ' j = 1 := by
      rw [Finset.sum_filter_add_sum_filter_not, hsum_μ']
    have hpart_p : ∑ i ∈ L, p' i + ∑ j ∈ R, p' j = (k : ℝ) := by
      rw [Finset.sum_filter_add_sum_filter_not, hsum_p']
    have hcross :
        (∑ i ∈ L, p' i) * (∑ j ∈ R, μ' j) ≤ (∑ j ∈ R, p' j) * (∑ i ∈ L, μ' i) := by
      rw [Finset.sum_mul, Finset.sum_mul]
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm (s := R) (t := L)]
      refine Finset.sum_le_sum fun i hi ↦ Finset.sum_le_sum fun j hj ↦ ?_
      have hij : i ≤ j := Fin.le_def.mpr (by
        have hi' := (Finset.mem_filter.mp hi).2; have hj' := (Finset.mem_filter.mp hj).2; omega)
      exact sworInclProb_mul_le_mul_sworInclProb hμ_nn hμ_sum hk (hμ'_anti hij)
    rw [show ∑ j ∈ R, μ' j = 1 - ∑ i ∈ L, μ' i by linarith,
      show ∑ j ∈ R, p' j = (k : ℝ) - ∑ i ∈ L, p' i by linarith] at hcross
    have hgoal : ∑ i ∈ L, p' i ≤ (k : ℝ) * ∑ i ∈ L, μ' i := by linarith
    simpa [Pi.smul_apply, smul_eq_mul, Finset.mul_sum] using hgoal
  · rw [sum_sworInclProb_eq hμ_nn hμ_sum hk]
    simp [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, hμ_sum]

private lemma sum_range_cast_eq (k : ℕ) :
    ∑ k' ∈ Finset.range k, (k' : ℝ) = (k : ℝ) * ((k : ℝ) - 1) / 2 := by
  induction k with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

/-- Sharp averaged quadratic inclusion bound over sample sizes `0 ≤ k' < k`. -/
theorem avg_sworInclProb_mul_le {V : Type*} [Fintype V] [DecidableEq V] {μ : V → ℝ}
    (hμ_nn : ∀ i, 0 ≤ μ i) (hμ_sum : ∑ i, μ i = 1) {k : ℕ} (hk1 : 1 ≤ k)
    (hk : k ≤ suppCard μ) :
    (4 / (k : ℝ)) * ∑ k' ∈ Finset.range k, ∑ c : V, sworInclProb μ k' c * μ c ≤
      2 * ((k : ℝ) - 1) * ∑ c : V, μ c ^ 2 := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
  have hsum :
      ∑ k' ∈ Finset.range k, ∑ c : V, sworInclProb μ k' c * μ c ≤
        (∑ k' ∈ Finset.range k, (k' : ℝ)) * ∑ c : V, μ c ^ 2 := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun k' hk' ↦ sum_sworInclProb_mul_le hμ_nn hμ_sum
      (Nat.le_of_lt (lt_of_lt_of_le (Finset.mem_range.mp hk') hk))
  calc (4 / (k : ℝ)) * ∑ k' ∈ Finset.range k, ∑ c : V, sworInclProb μ k' c * μ c
      ≤ (4 / (k : ℝ)) * ((∑ k' ∈ Finset.range k, (k' : ℝ)) * ∑ c : V, μ c ^ 2) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = 2 * ((k : ℝ) - 1) * ∑ c : V, μ c ^ 2 := by
        rw [sum_range_cast_eq]; field_simp [ne_of_gt hk_pos]; ring

/-- Relaxed averaged quadratic inclusion bound with prefactor `2 * k`. -/
theorem avg_sworInclProb_mul_le_two_mul {V : Type*} [Fintype V] [DecidableEq V] {μ : V → ℝ}
    (hμ_nn : ∀ i, 0 ≤ μ i) (hμ_sum : ∑ i, μ i = 1) {k : ℕ} (hk1 : 1 ≤ k)
    (hk : k ≤ suppCard μ) :
    (4 / (k : ℝ)) * ∑ k' ∈ Finset.range k, ∑ c : V, sworInclProb μ k' c * μ c ≤
      2 * (k : ℝ) * ∑ c : V, μ c ^ 2 := by
  have hsq : 0 ≤ ∑ c : V, μ c ^ 2 := Finset.sum_nonneg fun c _ ↦ sq_nonneg (μ c)
  linarith [avg_sworInclProb_mul_le hμ_nn hμ_sum hk1 hk]

end Papers.arxiv_2410_08322
