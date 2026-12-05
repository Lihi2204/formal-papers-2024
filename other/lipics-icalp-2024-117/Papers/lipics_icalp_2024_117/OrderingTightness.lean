module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aaron Potechin and Aaron Zhang, "Bounds on
   the Total Coefficient Size of Nullstellensatz Proofs of the Pigeonhole Principle",
   lipics-icalp-2024-117, DOI: https://doi.org/10.4230/LIPIcs.ICALP.2024.117. Original paper
   copyright (c) the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.lipics_icalp_2024_117.OrderingUpperBound

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto

/-!
# Tightness of the Ordering Principle Bound for `n ≤ 5` and Theorem 4

This module formalizes **Theorem 4** of *Bounds on the Total Coefficient Size of Nullstellensatz
Proofs of the Pigeonhole Principle* (`lipics-icalp-2024-117`,
`doi:10.4230/LIPIcs.ICALP.2024.117`):

- For every `n ≥ 3`, combining Theorem 32 (`OrderingUpperBound.lean`) yields a Nullstellensatz
  proof of `ORD_n` of size and total coefficient size at most `2^n - n`
  (`theorem4_ord_upper_bound`).
- For every `1 ≤ n ≤ 5`, we construct explicit `S_n`-invariant rational dual certificates via
  Proposition 12 (`proposition12_weak_duality`) proving that every Nullstellensatz proof of
  `ORD_n` has total coefficient size at least `2^n - n` (`theorem4_ord_tight_le_five`),
  establishing exact tightness `min T(P) = 2^n - n` for `1 ≤ n ≤ 5`
  (`theorem4_ordering_principle`).
-/

public section

namespace Papers.lipics_icalp_2024_117

open MvPolynomial Cslib.Logic.PL

/-! ### `S_n`-Symmetry on `ORD_n` Assignments and Duals -/

/-- Action of a vertex permutation `σ : Equiv.Perm (Fin n)` on a Boolean assignment to `OrdVar n`
by pulling back the tournament relation `(σ · x)(u, v) = x(σ u, σ v)`. -/
private def permAssign {n : ℕ} (σ : Equiv.Perm (Fin n)) (x : OrdVar n → Bool) :
    OrdVar n → Bool :=
  fun e ↦ ordEdgeBool x (σ e.fst) (σ e.snd)

private theorem ordEdgeBool_permAssign {n : ℕ} (σ : Equiv.Perm (Fin n)) (x : OrdVar n → Bool)
    (u v : Fin n) : ordEdgeBool (permAssign σ x) u v = ordEdgeBool x (σ u) (σ v) := by
  by_cases hlt : u < v
  · rw [ordEdgeBool_lt _ hlt]; rfl
  · by_cases hgt : v < u
    · rw [ordEdgeBool_gt _ hgt, permAssign]
      have hne : σ v ≠ σ u := fun h ↦ ne_of_lt hgt (σ.injective h)
      rw [ordEdgeBool_antisymm x hne]
    · have heq : u = v := le_antisymm (le_of_not_gt hgt) (le_of_not_gt hlt)
      subst heq
      rw [ordEdgeBool_self, ordEdgeBool_self]

private def permAssignEquiv {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (OrdVar n → Bool) ≃ (OrdVar n → Bool) where
  toFun := permAssign σ
  invFun := permAssign σ.symm
  left_inv x := by
    funext e
    simp only [permAssign, ordEdgeBool_permAssign, Equiv.apply_symm_apply]
    exact ordEdgeBool_lt x e.lt
  right_inv x := by
    funext e
    simp only [permAssign, ordEdgeBool_permAssign, Equiv.symm_apply_apply]
    exact ordEdgeBool_lt x e.lt

private theorem exists_perm_monomial {n : ℕ} (σ : Equiv.Perm (Fin n))
    (m : BoolMonomial (OrdVar n)) :
    ∃ m' : BoolMonomial (OrdVar n), ∀ x : OrdVar n → Bool,
      m'.satisfies x ↔ m.satisfies (permAssign σ x) := by
  classical
  let mapVar (e : OrdVar n) : OrdVar n :=
    if h : σ e.fst < σ e.snd then ⟨σ e.fst, σ e.snd, h⟩
    else ⟨σ e.snd, σ e.fst,
      lt_of_le_of_ne (le_of_not_gt h) (fun heq ↦ ne_of_lt e.lt (σ.injective heq.symm))⟩
  have hmap_inj : Function.Injective mapVar := by
    intro a b h
    have hpair : ({σ a.fst, σ a.snd} : Finset (Fin n)) = {σ b.fst, σ b.snd} := by
      have hf := congrArg OrdVar.fst h
      have hs := congrArg OrdVar.snd h
      dsimp only [mapVar] at hf hs
      split_ifs at hf hs <;> dsimp only at hf hs
      · rw [hf, hs]
      · rw [hf, hs, Finset.pair_comm]
      · rw [hf, hs, Finset.pair_comm]
      · rw [hf, hs]
    have ha1 : σ a.fst ∈ ({σ b.fst, σ b.snd} : Finset (Fin n)) := by rw [← hpair]; simp
    have ha2 : σ a.snd ∈ ({σ b.fst, σ b.snd} : Finset (Fin n)) := by rw [← hpair]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha1 ha2
    rcases ha1 with h1 | h1 <;> rcases ha2 with h2 | h2
    · exact absurd ((σ.injective h1).trans (σ.injective h2).symm) (ne_of_lt a.lt)
    · exact OrdVar.ext (σ.injective h1) (σ.injective h2)
    · have ha : a.fst < a.snd := a.lt
      have hb : b.fst < b.snd := b.lt
      rw [σ.injective h1, σ.injective h2] at ha
      exact absurd (lt_trans ha hb) (lt_irrefl _)
    · exact absurd ((σ.injective h1).trans (σ.injective h2).symm) (ne_of_lt a.lt)
  let pKeep := (m.pos.filter fun e ↦ σ e.fst < σ e.snd).image mapVar
  let nFlip := (m.neg.filter fun e ↦ σ e.snd < σ e.fst).image mapVar
  let nKeep := (m.neg.filter fun e ↦ σ e.fst < σ e.snd).image mapVar
  let pFlip := (m.pos.filter fun e ↦ σ e.snd < σ e.fst).image mapVar
  have hdisj : Disjoint (pKeep ∪ nFlip) (nKeep ∪ pFlip) := by
    rw [Finset.disjoint_left]
    intro y hy1 hy2
    have unpack : ∀ {s : Finset (OrdVar n)} {P : OrdVar n → Prop} [DecidablePred P],
        y ∈ (s.filter P).image mapVar → ∃ e ∈ s, P e ∧ mapVar e = y := by
      intro s P _ hy
      rcases Finset.mem_image.1 hy with ⟨e, he, rfl⟩
      rcases Finset.mem_filter.1 he with ⟨hes, hP⟩
      exact ⟨e, hes, hP, rfl⟩
    rcases Finset.mem_union.1 hy1 with h1 | h1 <;> rcases Finset.mem_union.1 hy2 with h2 | h2
    · obtain ⟨e₁, he₁, _, h₁⟩ := unpack h1
      obtain ⟨e₂, he₂, _, h₂⟩ := unpack h2
      have := hmap_inj (h₁.trans h₂.symm); subst this
      exact Finset.disjoint_left.1 m.disjoint he₁ he₂
    · obtain ⟨e₁, _, hp₁, h₁⟩ := unpack h1
      obtain ⟨e₂, _, hp₂, h₂⟩ := unpack h2
      have := hmap_inj (h₁.trans h₂.symm); subst this
      exact lt_asymm hp₁ hp₂
    · obtain ⟨e₁, _, hp₁, h₁⟩ := unpack h1
      obtain ⟨e₂, _, hp₂, h₂⟩ := unpack h2
      have := hmap_inj (h₁.trans h₂.symm); subst this
      exact lt_asymm hp₁ hp₂
    · obtain ⟨e₁, he₁, _, h₁⟩ := unpack h1
      obtain ⟨e₂, he₂, _, h₂⟩ := unpack h2
      have := hmap_inj (h₁.trans h₂.symm); subst this
      exact Finset.disjoint_left.1 m.disjoint he₂ he₁
  refine ⟨⟨pKeep ∪ nFlip, nKeep ∪ pFlip, hdisj⟩, fun x ↦ ?_⟩
  have hval (e : OrdVar n) :
      permAssign σ x e = if σ e.fst < σ e.snd then x (mapVar e) else !x (mapVar e) := by
    dsimp only [permAssign, mapVar]
    by_cases h : σ e.fst < σ e.snd
    · simp only [h, ↓reduceDIte, ↓reduceIte]
      exact ordEdgeBool_lt x h
    · have hgt : σ e.snd < σ e.fst :=
        lt_of_le_of_ne (le_of_not_gt h) (fun heq ↦ ne_of_lt e.lt (σ.injective heq.symm))
      simp only [h, ↓reduceDIte, ↓reduceIte]
      exact ordEdgeBool_gt x hgt
  simp only [BoolMonomial.satisfies_iff, Finset.mem_union, pKeep, nFlip, nKeep, pFlip,
    Finset.mem_image, Finset.mem_filter]
  constructor
  · rintro ⟨hpos, hneg⟩
    refine ⟨fun e he ↦ ?_, fun e he ↦ ?_⟩
    · rw [hval e]
      by_cases h : σ e.fst < σ e.snd
      · simp only [h, ↓reduceIte]
        exact hpos (mapVar e) (Or.inl ⟨e, ⟨he, h⟩, rfl⟩)
      · have hgt : σ e.snd < σ e.fst :=
          lt_of_le_of_ne (le_of_not_gt h) (fun heq ↦ ne_of_lt e.lt (σ.injective heq.symm))
        simp only [h, ↓reduceIte]
        have hf := hneg (mapVar e) (Or.inr ⟨e, ⟨he, hgt⟩, rfl⟩)
        simp [hf]
    · rw [hval e]
      by_cases h : σ e.fst < σ e.snd
      · simp only [h, ↓reduceIte]
        exact hneg (mapVar e) (Or.inl ⟨e, ⟨he, h⟩, rfl⟩)
      · have hgt : σ e.snd < σ e.fst :=
          lt_of_le_of_ne (le_of_not_gt h) (fun heq ↦ ne_of_lt e.lt (σ.injective heq.symm))
        simp only [h, ↓reduceIte]
        have ht := hpos (mapVar e) (Or.inr ⟨e, ⟨he, hgt⟩, rfl⟩)
        simp [ht]
  · rintro ⟨hpos, hneg⟩
    refine ⟨fun y hy ↦ ?_, fun y hy ↦ ?_⟩
    · rcases hy with ⟨e, ⟨he, hlt⟩, rfl⟩ | ⟨e, ⟨he, hgt⟩, rfl⟩
      · have := hpos e he; simp only [hval e, hlt, ↓reduceIte] at this; exact this
      · have := hneg e he; simp only [hval e, not_lt_of_gt hgt, ↓reduceIte] at this
        simpa using this
    · rcases hy with ⟨e, ⟨he, hlt⟩, rfl⟩ | ⟨e, ⟨he, hgt⟩, rfl⟩
      · have := hneg e he; simp only [hval e, hlt, ↓reduceIte] at this; exact this
      · have := hpos e he; simp only [hval e, not_lt_of_gt hgt, ↓reduceIte] at this
        simpa using this

/-- Given 3 pairwise distinct vertices `a, b, c : Fin n` (`3 ≤ n`), there exists a permutation
`σ : Equiv.Perm (Fin n)` mapping `0 ↦ a`, `1 ↦ b`, `2 ↦ c`. -/
private theorem exists_perm_three {n : ℕ} (hn : 3 ≤ n) {a b c : Fin n}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ∃ σ : Equiv.Perm (Fin n),
      σ ⟨0, by omega⟩ = a ∧ σ ⟨1, by omega⟩ = b ∧ σ ⟨2, by omega⟩ = c := by
  let f0 : Fin n := ⟨0, by omega⟩
  let f1 : Fin n := ⟨1, by omega⟩
  let f2 : Fin n := ⟨2, by omega⟩
  have h01 : f0 ≠ f1 := by simp [f0, f1, Fin.ext_iff]
  have h02 : f0 ≠ f2 := by simp [f0, f2, Fin.ext_iff]
  have h12 : f1 ≠ f2 := by simp [f1, f2, Fin.ext_iff]
  let σ₁ : Equiv.Perm (Fin n) := Equiv.swap f0 a
  have hσ₁0 : σ₁ f0 = a := Equiv.swap_apply_left f0 a
  let b₁ : Fin n := σ₁.symm b
  have hb₁0 : b₁ ≠ f0 := fun h ↦ hab (by rw [← hσ₁0, ← h]; simp [b₁])
  let σ₂ : Equiv.Perm (Fin n) := σ₁ * Equiv.swap f1 b₁
  have hσ₂0 : σ₂ f0 = a := by
    rw [show σ₂ f0 = σ₁ (Equiv.swap f1 b₁ f0) from rfl,
      Equiv.swap_apply_of_ne_of_ne h01 hb₁0.symm, hσ₁0]
  have hσ₂1 : σ₂ f1 = b := by
    rw [show σ₂ f1 = σ₁ (Equiv.swap f1 b₁ f1) from rfl, Equiv.swap_apply_left]
    exact Equiv.apply_symm_apply σ₁ b
  let c₂ : Fin n := σ₂.symm c
  have hc₂0 : c₂ ≠ f0 := fun h ↦ hac (by rw [← hσ₂0, ← h]; simp [c₂])
  have hc₂1 : c₂ ≠ f1 := fun h ↦ hbc (by rw [← hσ₂1, ← h]; simp [c₂])
  let σ₃ : Equiv.Perm (Fin n) := σ₂ * Equiv.swap f2 c₂
  refine ⟨σ₃, ?_, ?_, ?_⟩
  · rw [show σ₃ f0 = σ₂ (Equiv.swap f2 c₂ f0) from rfl,
      Equiv.swap_apply_of_ne_of_ne h02 hc₂0.symm, hσ₂0]
  · rw [show σ₃ f1 = σ₂ (Equiv.swap f2 c₂ f1) from rfl,
      Equiv.swap_apply_of_ne_of_ne h12 hc₂1.symm, hσ₂1]
  · rw [show σ₃ f2 = σ₂ (Equiv.swap f2 c₂ f2) from rfl, Equiv.swap_apply_left]
    exact Equiv.apply_symm_apply σ₂ c

/-- For an `S_n`-invariant dual `D` (`n ≥ 3`), every weakening of `ORD_n` has the same `dualEval`
as some weakening of either `ordNonMinAxiom n 0` or `ordTransAxiom n ⟨0, 1, 2, _, _, true⟩`. -/
private theorem dualEval_ordWeakening_reduce {n : ℕ} (hn : 3 ≤ n)
    (D : (OrdVar n → Bool) → ℝ)
    (hinv : ∀ (σ : Equiv.Perm (Fin n)) (x : OrdVar n → Bool), D (permAssign σ x) = D x)
    {W : MvPolynomial (Literal (OrdVar n)) ℝ} (hW : IsWeakening (ordAxioms n) W) :
    (∃ r : BoolMonomial (OrdVar n),
      dualEval D W = dualEval D (r.toPoly ℝ * ordNonMinAxiom n ⟨0, by omega⟩)) ∨
    (∃ r : BoolMonomial (OrdVar n),
      dualEval D W =
        dualEval D (r.toPoly ℝ *
          ordTransAxiom n ⟨⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩,
            by simp [Fin.lt_def], by simp [Fin.lt_def], true⟩)) := by
  rcases hW with ⟨k, r, rfl⟩
  rcases ordAxiomIdx_dichotomy k with ⟨i, rfl⟩ | ⟨t, rfl⟩
  · left
    let σ : Equiv.Perm (Fin n) := Equiv.swap ⟨0, by omega⟩ i
    have hσ0 : σ ⟨0, by omega⟩ = i := Equiv.swap_apply_left _ _
    obtain ⟨r', hr'⟩ := exists_perm_monomial σ.symm r
    refine ⟨r', ?_⟩
    rw [ordAxioms_ordNonMinIdx, dualEval_equiv (permAssignEquiv σ).symm, dualEval_eq_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    simp only [permAssignEquiv, Equiv.coe_fn_symm_mk, hinv σ.symm x, map_mul,
      ordNonMinAxiom_eq_toPoly, BoolMonomial.eval_toPoly]
    have hmin : (ordNonMinMonomial n i).satisfies (permAssign σ.symm x) ↔
        (ordNonMinMonomial n ⟨0, by omega⟩).satisfies x := by
      rw [satisfies_ordNonMinMonomial_iff, satisfies_ordNonMinMonomial_iff]
      have hsymm : σ.symm i = ⟨0, by omega⟩ := by rw [← hσ0, Equiv.symm_apply_apply]
      constructor
      · intro h j hj0
        have := h (σ j) (fun heq ↦ hj0 (σ.injective (heq.trans hσ0.symm)))
        rwa [ordEdgeBool_permAssign, hsymm, Equiv.symm_apply_apply] at this
      · intro h j hji
        rw [ordEdgeBool_permAssign, hsymm]
        exact h (σ.symm j) (fun h0 ↦ hji (by rw [← hσ0, ← h0]; simp))
    simp only [hr' x, hmin]
  · right
    let t₀ : OrdTransIndex n :=
      ⟨⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩,
        by simp [Fin.lt_def], by simp [Fin.lt_def], true⟩
    have hex : ∃ σ : Equiv.Perm (Fin n), ∀ x : OrdVar n → Bool,
        (ordTransMonomial n t₀).satisfies (permAssign σ x) ↔
          (ordTransMonomial n t).satisfies x := by
      cases hb : t.isPos
      · obtain ⟨σ, h0, h1, h2⟩ := exists_perm_three hn (ne_of_gt t.hjk)
          (ne_of_gt (t.hij.trans t.hjk)) (ne_of_gt t.hij)
        refine ⟨σ, fun x ↦ ?_⟩
        rw [satisfies_ordTransMonomial_iff, satisfies_ordTransMonomial_iff]
        simp only [t₀, hb, Bool.false_eq_true, ↓reduceIte, ordEdgeBool_permAssign, h0, h1, h2]
      · obtain ⟨σ, h0, h1, h2⟩ := exists_perm_three hn (ne_of_lt t.hij)
          (ne_of_lt (t.hij.trans t.hjk)) (ne_of_lt t.hjk)
        refine ⟨σ, fun x ↦ ?_⟩
        rw [satisfies_ordTransMonomial_iff, satisfies_ordTransMonomial_iff]
        simp only [t₀, hb, ↓reduceIte, ordEdgeBool_permAssign, h0, h1, h2]
    rcases hex with ⟨σ, hσ⟩
    obtain ⟨r', hr'⟩ := exists_perm_monomial σ.symm r
    refine ⟨r', ?_⟩
    rw [ordAxioms_ordTransIdx, dualEval_equiv (permAssignEquiv σ).symm, dualEval_eq_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    simp only [permAssignEquiv, Equiv.coe_fn_symm_mk, hinv σ.symm x, map_mul,
      ordTransAxiom_eq_toPoly, BoolMonomial.eval_toPoly]
    have hx : permAssign σ (permAssign σ.symm x) = x := (permAssignEquiv σ).apply_symm_apply x
    have ht : (ordTransMonomial n t).satisfies (permAssign σ.symm x) ↔
        (ordTransMonomial n t₀).satisfies x := by
      rw [← hσ (permAssign σ.symm x), hx]
    simp only [hr' x, ht]
    rfl

/-- If `D ≥ 0` everywhere, then for any weakening `r * m.toPoly` we have
`|dualEval D (r * m.toPoly)| ≤ dualEval D m.toPoly`. -/
private theorem abs_dualEval_mul_le_of_nonneg {V : Type*} [Fintype V] [DecidableEq V]
    {D : (V → Bool) → ℝ} (hD : ∀ x, 0 ≤ D x) (r m : BoolMonomial V) :
    |dualEval D (r.toPoly ℝ * m.toPoly ℝ)| ≤ dualEval D (m.toPoly ℝ) := by
  have hnonneg : 0 ≤ dualEval D (r.toPoly ℝ * m.toPoly ℝ) := by
    rw [dualEval_eq_sum]
    refine Finset.sum_nonneg fun x _ ↦ mul_nonneg (hD x) ?_
    rw [map_mul, BoolMonomial.eval_toPoly, BoolMonomial.eval_toPoly]
    split_ifs <;> positivity
  rw [abs_of_nonneg hnonneg, dualEval_eq_sum, dualEval_eq_sum]
  refine Finset.sum_le_sum fun x _ ↦ ?_
  rw [map_mul, BoolMonomial.eval_toPoly, BoolMonomial.eval_toPoly]
  have hle : (if r.satisfies x then (1 : ℝ) else 0) * (if m.satisfies x then 1 else 0) ≤
      if m.satisfies x then 1 else 0 := by
    split_ifs <;> linarith
  exact mul_le_mul_of_nonneg_left hle (hD x)

/-- Out-degree of vertex `u` in the tournament `x : OrdVar n → Bool`. -/
private def ordOutdeg {n : ℕ} (x : OrdVar n → Bool) (u : Fin n) : ℕ :=
  (Finset.univ.filter fun v : Fin n ↦ ordEdgeBool x u v = true).card

private theorem ordOutdeg_permAssign {n : ℕ} (σ : Equiv.Perm (Fin n)) (x : OrdVar n → Bool)
    (u : Fin n) : ordOutdeg (permAssign σ x) u = ordOutdeg x (σ u) := by
  rw [ordOutdeg, ordOutdeg]
  refine Finset.card_bij (fun v _ ↦ σ v) (fun v hv ↦ ?_) (fun a _ b _ h ↦ σ.injective h)
    (fun w hw ↦ ?_)
  · have h := (Finset.mem_filter.1 hv).2
    rw [ordEdgeBool_permAssign] at h
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩
  · refine ⟨σ.symm w, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, Equiv.apply_symm_apply σ w⟩
    rw [ordEdgeBool_permAssign, Equiv.apply_symm_apply]
    exact (Finset.mem_filter.1 hw).2

/-! ### Exact Lower Bounds for `n = 1, 2, 3` -/

/-- Exact lower bound for `ORD_1`: every Nullstellensatz proof has total coefficient size `≥ 1`. -/
theorem ord_lower_bound_one (P : NSProof (OrdVar 1) (ordAxioms 1)) :
    (1 : ℝ) ≤ P.totalCoeffSize := by
  let D : (OrdVar 1 → Bool) → ℝ := fun _ ↦ 1
  have huniq : Unique (OrdVar 1 → Bool) :=
    ⟨⟨fun e ↦ False.elim (by have := e.lt; omega)⟩,
     fun f ↦ funext fun e ↦ False.elim (by have := e.lt; omega)⟩
  have h1 : dualEval D 1 = 1 := by
    rw [dualEval_eq_sum, Fintype.sum_unique]; simp [D]
  have hW : ∀ W, IsWeakening (ordAxioms 1) W → |dualEval D W| ≤ 1 := by
    rintro W ⟨k, r, rfl⟩
    have hD : ∀ x, 0 ≤ D x := fun _ ↦ by norm_num [D]
    rcases ordAxiomIdx_dichotomy k with ⟨i, rfl⟩ | ⟨t, rfl⟩
    · rw [ordAxioms_ordNonMinIdx, ordNonMinAxiom_eq_toPoly]
      refine (abs_dualEval_mul_le_of_nonneg hD r _).trans ?_
      rw [dualEval_eq_sum, Fintype.sum_unique]
      simp only [D, one_mul, BoolMonomial.eval_toPoly]
      split_ifs <;> norm_num
    · exact False.elim (by have := t.hij; have := t.hjk; omega)
  have hd := proposition12_weak_duality D hW P
  linarith

/-- Exact lower bound for `ORD_2`: every Nullstellensatz proof has total coefficient size `≥ 2`. -/
theorem ord_lower_bound_two (P : NSProof (OrdVar 2) (ordAxioms 2)) :
    (2 : ℝ) ≤ P.totalCoeffSize := by
  let e01 : OrdVar 2 := ⟨0, 1, by decide⟩
  let eqv : (OrdVar 2 → Bool) ≃ Bool :=
    { toFun := fun x ↦ x e01
      invFun := fun b _ ↦ b
      left_inv := fun x ↦ funext fun e ↦ by
        have he : e = e01 := by
          rcases e with ⟨a, b, hab⟩
          fin_cases a <;> fin_cases b <;> first | exact absurd hab (by decide) | rfl
        rw [he]
      right_inv := fun _ ↦ rfl }
  let D : (OrdVar 2 → Bool) → ℝ := fun _ ↦ 1
  have h1 : dualEval D 1 = 2 := by
    rw [dualEval_equiv eqv.symm]
    simp [D]
  have hW : ∀ W, IsWeakening (ordAxioms 2) W → |dualEval D W| ≤ 1 := by
    rintro W ⟨k, r, rfl⟩
    have hD : ∀ x, 0 ≤ D x := fun _ ↦ by norm_num [D]
    rcases ordAxiomIdx_dichotomy k with ⟨i, rfl⟩ | ⟨t, rfl⟩
    · rw [ordAxioms_ordNonMinIdx, ordNonMinAxiom_eq_toPoly]
      refine (abs_dualEval_mul_le_of_nonneg hD r _).trans ?_
      rw [dualEval_equiv eqv.symm]
      simp only [D, one_mul, BoolMonomial.eval_toPoly, Fintype.sum_bool]
      fin_cases i
      · have ht : (ordNonMinMonomial 2 0).satisfies (eqv.symm true) := by
          rw [satisfies_ordNonMinMonomial_iff]
          intro j hj
          fin_cases j
          · exact (hj rfl).elim
          · change ordEdgeBool (eqv.symm true) 0 1 = true
            rw [ordEdgeBool_lt _ (show (0 : Fin 2) < 1 by decide)]; rfl
        have hf : ¬ (ordNonMinMonomial 2 0).satisfies (eqv.symm false) := by
          rw [satisfies_ordNonMinMonomial_iff]
          intro h
          have := h 1 (by decide)
          rw [ordEdgeBool_lt _ (show (0 : Fin 2) < 1 by decide)] at this
          simp [eqv] at this
        simp [ht, hf]
      · have hf : ¬ (ordNonMinMonomial 2 1).satisfies (eqv.symm true) := by
          rw [satisfies_ordNonMinMonomial_iff]
          intro h
          have := h 0 (by decide)
          rw [ordEdgeBool_gt _ (show (0 : Fin 2) < 1 by decide)] at this
          simp [eqv] at this
        have ht : (ordNonMinMonomial 2 1).satisfies (eqv.symm false) := by
          rw [satisfies_ordNonMinMonomial_iff]
          intro j hj
          fin_cases j
          · change ordEdgeBool (eqv.symm false) 1 0 = true
            rw [ordEdgeBool_gt _ (show (0 : Fin 2) < 1 by decide)]; rfl
          · exact (hj rfl).elim
        simp [ht, hf]
    · exact False.elim (by have := t.hij; have := t.hjk; omega)
  have hd := proposition12_weak_duality D hW P
  linarith

/-- Exact lower bound for `ORD_3`: every Nullstellensatz proof has total coefficient size `≥ 5`. -/
theorem ord_lower_bound_three (P : NSProof (OrdVar 3) (ordAxioms 3)) :
    (5 : ℝ) ≤ P.totalCoeffSize := by
  classical
  let D : (OrdVar 3 → Bool) → ℝ := fun x ↦ if ∃ i : Fin 3, IsOrdMin x i then 1 / 2 else 1
  have hD_nn : ∀ x, 0 ≤ D x := fun x ↦ by dsimp only [D]; split_ifs <;> norm_num
  have hD_inv : ∀ (σ : Equiv.Perm (Fin 3)) (x : OrdVar 3 → Bool), D (permAssign σ x) = D x := by
    intro σ x
    have hiff : (∃ i : Fin 3, IsOrdMin (permAssign σ x) i) ↔ (∃ i : Fin 3, IsOrdMin x i) := by
      constructor
      · rintro ⟨i, hi⟩
        refine ⟨σ i, fun j hj ↦ ?_⟩
        have := hi (σ.symm j) (fun h ↦ hj (by rw [← h]; simp))
        rwa [ordEdgeBool_permAssign, Equiv.apply_symm_apply] at this
      · rintro ⟨i, hi⟩
        refine ⟨σ.symm i, fun j hj ↦ ?_⟩
        rw [ordEdgeBool_permAssign, Equiv.apply_symm_apply]
        exact hi (σ j) (fun h ↦ hj (σ.injective (by simp [h])))
    simp only [D, hiff]
  let eqv3 : (Bool × Bool × Bool) ≃ (OrdVar 3 → Bool) :=
    { toFun := fun ⟨b01, b02, b12⟩ e ↦
        if e.fst = 0 then (if e.snd = 1 then b01 else b02) else b12
      invFun := fun x ↦
        (x ⟨0, 1, by decide⟩, x ⟨0, 2, by decide⟩, x ⟨1, 2, by decide⟩)
      left_inv := fun ⟨_, _, _⟩ ↦ rfl
      right_inv := fun x ↦ funext fun e ↦ by
        rcases e with ⟨a, b, hab⟩
        fin_cases a <;> fin_cases b <;> first | exact absurd hab (by decide) | rfl }
  have hmin0 (b01 b02 b12 : Bool) :
      IsOrdMin (eqv3 (b01, b02, b12)) 0 ↔ b01 = true ∧ b02 = true := by
    constructor
    · intro h
      refine ⟨?_, ?_⟩
      · simpa [eqv3, ordEdgeBool_lt _ (show (0 : Fin 3) < 1 by decide)] using h 1 (by decide)
      · simpa [eqv3, ordEdgeBool_lt _ (show (0 : Fin 3) < 2 by decide)] using h 2 (by decide)
    · rintro ⟨h1, h2⟩ j hj; fin_cases j
      · exact (hj rfl).elim
      · simpa [eqv3, ordEdgeBool_lt _ (show (0 : Fin 3) < 1 by decide)] using h1
      · simpa [eqv3, ordEdgeBool_lt _ (show (0 : Fin 3) < 2 by decide)] using h2
  have hmin3 (b01 b02 b12 : Bool) :
      (∃ i : Fin 3, IsOrdMin (eqv3 (b01, b02, b12)) i) ↔
        (b01 = true ∧ b02 = true) ∨ (b01 = false ∧ b12 = true) ∨ (b02 = false ∧ b12 = false) := by
    have hm1 : IsOrdMin (eqv3 (b01, b02, b12)) 1 ↔ b01 = false ∧ b12 = true := by
      constructor
      · intro h
        refine ⟨?_, ?_⟩
        · simpa [eqv3, ordEdgeBool_gt _ (show (0 : Fin 3) < 1 by decide)] using h 0 (by decide)
        · simpa [eqv3, ordEdgeBool_lt _ (show (1 : Fin 3) < 2 by decide)] using h 2 (by decide)
      · rintro ⟨h1, h2⟩ j hj; fin_cases j
        · simp [eqv3, ordEdgeBool_gt _ (show (0 : Fin 3) < 1 by decide), h1]
        · exact (hj rfl).elim
        · simpa [eqv3, ordEdgeBool_lt _ (show (1 : Fin 3) < 2 by decide)] using h2
    have hm2 : IsOrdMin (eqv3 (b01, b02, b12)) 2 ↔ b02 = false ∧ b12 = false := by
      constructor
      · intro h
        refine ⟨?_, ?_⟩
        · simpa [eqv3, ordEdgeBool_gt _ (show (0 : Fin 3) < 2 by decide)] using h 0 (by decide)
        · simpa [eqv3, ordEdgeBool_gt _ (show (1 : Fin 3) < 2 by decide)] using h 1 (by decide)
      · rintro ⟨h1, h2⟩ j hj; fin_cases j
        · simp [eqv3, ordEdgeBool_gt _ (show (0 : Fin 3) < 2 by decide), h1]
        · simp [eqv3, ordEdgeBool_gt _ (show (1 : Fin 3) < 2 by decide), h2]
        · exact (hj rfl).elim
    constructor
    · rintro ⟨i, hi⟩; fin_cases i
      · exact Or.inl ((hmin0 _ _ _).1 hi)
      · exact Or.inr (Or.inl (hm1.1 hi))
      · exact Or.inr (Or.inr (hm2.1 hi))
    · rintro (h | h | h)
      · exact ⟨0, (hmin0 _ _ _).2 h⟩
      · exact ⟨1, hm1.2 h⟩
      · exact ⟨2, hm2.2 h⟩
  have hD1 : dualEval D 1 = 5 := by
    rw [dualEval_equiv eqv3]
    simp only [map_one, mul_one, Fintype.sum_prod_type, Fintype.sum_bool, D, hmin3]
    norm_num
  have hDA0 : dualEval D (ordNonMinAxiom 3 0) = 1 := by
    rw [dualEval_equiv eqv3]
    simp only [eval_ordNonMinAxiom, Fintype.sum_prod_type, Fintype.sum_bool, D, hmin3, hmin0]
    norm_num
  let t₀ : OrdTransIndex 3 := ⟨0, 1, 2, by decide, by decide, true⟩
  have hDT0 : dualEval D (ordTransAxiom 3 t₀) = 1 := by
    rw [dualEval_equiv eqv3]
    simp only [eval_ordTransAxiom, satisfies_ordTransMonomial_iff, t₀,
      ↓reduceIte, Fintype.sum_prod_type, Fintype.sum_bool, D, hmin3]
    have htr (b01 b02 b12 : Bool) :
        (ordEdgeBool (eqv3 (b01, b02, b12)) 0 1 = true ∧
          ordEdgeBool (eqv3 (b01, b02, b12)) 1 2 = true ∧
          ordEdgeBool (eqv3 (b01, b02, b12)) 2 0 = true) ↔
        (b01 = true ∧ b12 = true ∧ b02 = false) := by
      rw [ordEdgeBool_lt _ (show (0 : Fin 3) < 1 by decide),
        ordEdgeBool_lt _ (show (1 : Fin 3) < 2 by decide),
        ordEdgeBool_gt _ (show (0 : Fin 3) < 2 by decide)]
      simp [eqv3]
    simp only [htr]
    norm_num
  have hW : ∀ W, IsWeakening (ordAxioms 3) W → |dualEval D W| ≤ 1 := by
    intro W hW
    rcases dualEval_ordWeakening_reduce (by omega) D hD_inv hW with ⟨r, hr⟩ | ⟨r, hr⟩
    · rw [hr]
      exact (abs_dualEval_mul_le_of_nonneg hD_nn r (ordNonMinMonomial 3 0)).trans hDA0.le
    · rw [hr]
      have heq : (⟨⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩,
          by simp, by simp, true⟩ : OrdTransIndex 3) = t₀ := rfl
      exact (abs_dualEval_mul_le_of_nonneg hD_nn r (ordTransMonomial 3 t₀)).trans hDT0.le
  have hd := proposition12_weak_duality D hW P
  linarith

/-! ### Bitmask Encoding, Binary-Tree Sums, and Exact Lower Bound for `n = 4` (`12 = 2^4 - 4`) -/

/-- Binary encoding `Fin k → Bool ≃ Fin (2 ^ k)` with bit `i` equal to `b i`. -/
private def bitsToMask : (k : ℕ) → (Fin k → Bool) → Fin (2 ^ k)
  | 0, _ => ⟨0, by decide⟩
  | k + 1, b =>
    let lo := bitsToMask k (fun i ↦ b i.castSucc)
    ⟨lo.val + if b (Fin.last k) then 2 ^ k else 0, by
      have hlo := lo.isLt
      rw [pow_succ, mul_two]
      split_ifs <;> omega⟩

private def maskToBits (k : ℕ) (m : Fin (2 ^ k)) : Fin k → Bool :=
  fun i ↦ Nat.testBit m.val i.val

private theorem testBit_bitsToMask (k : ℕ) (b : Fin k → Bool) (i : Fin k) :
    Nat.testBit (bitsToMask k b).val i.val = b i := by
  induction k with
  | zero => exact Fin.elim0 i
  | succ k ih =>
    refine Fin.lastCases ?_ (fun i' ↦ ?_) i
    · simp only [bitsToMask, Fin.val_last]
      have hlo := (bitsToMask k (fun j ↦ b j.castSucc)).isLt
      cases hb : b (Fin.last k)
      · simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
        exact Nat.testBit_lt_two_pow hlo
      · simp only [↓reduceIte]
        rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.add_div_right _ (by positivity),
          Nat.div_eq_of_lt hlo]
        simp
    · simp only [bitsToMask, Fin.val_castSucc]
      have hlt : i'.val < k := i'.isLt
      cases hb : b (Fin.last k)
      · simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
        exact ih (fun j ↦ b j.castSucc) i'
      · simp only [↓reduceIte]
        have hdvd : 2 ^ i'.val ∣ 2 ^ k := Nat.pow_dvd_pow 2 (le_of_lt hlt)
        have h2k : 2 ^ k = 2 * 2 ^ (k - i'.val - 1) * 2 ^ i'.val := by
          rw [← pow_succ', ← pow_add]
          congr 1; omega
        have hquot : 2 ^ k / 2 ^ i'.val = 2 * 2 ^ (k - i'.val - 1) := by
          rw [h2k, Nat.mul_div_cancel _ (by positivity)]
        have hdiv : ((bitsToMask k fun j ↦ b j.castSucc).val + 2 ^ k) / 2 ^ i'.val =
            (bitsToMask k fun j ↦ b j.castSucc).val / 2 ^ i'.val + 2 * 2 ^ (k - i'.val - 1) := by
          rw [Nat.add_div_of_dvd_left hdvd, hquot]
        rw [Nat.testBit, Nat.shiftRight_eq_div_pow, hdiv, Nat.and_comm 1 _, Nat.and_one_is_mod,
          Nat.add_mul_mod_self_left, ← Nat.and_one_is_mod, Nat.and_comm _ 1,
          ← Nat.shiftRight_eq_div_pow, ← Nat.testBit]
        exact ih (fun j ↦ b j.castSucc) i'

private theorem bitsToMask_maskToBits (k : ℕ) (m : Fin (2 ^ k)) :
    bitsToMask k (maskToBits k m) = m := by
  apply Fin.ext
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases hj : j < k
  · exact testBit_bitsToMask k (maskToBits k m) ⟨j, hj⟩
  · have hge : k ≤ j := le_of_not_gt hj
    have h1 : (bitsToMask k (maskToBits k m)).val < 2 ^ j :=
      lt_of_lt_of_le (bitsToMask k _).isLt (Nat.pow_le_pow_right (by decide) hge)
    have h2 : m.val < 2 ^ j :=
      lt_of_lt_of_le m.isLt (Nat.pow_le_pow_right (by decide) hge)
    rw [Nat.testBit_lt_two_pow h1, Nat.testBit_lt_two_pow h2]

private def bitsEquivMask (k : ℕ) : (Fin k → Bool) ≃ Fin (2 ^ k) where
  toFun := bitsToMask k
  invFun := maskToBits k
  left_inv b := funext fun i ↦ testBit_bitsToMask k b i
  right_inv := bitsToMask_maskToBits k

/-- Binary-tree sum of `f` over `[s, s + 2^k)` (recursion depth `k` for fast kernel `decide`). -/
private def sumPow2 {M : Type*} [Add M] (f : ℕ → M) : ℕ → ℕ → M
  | s, 0 => f s
  | s, k + 1 => sumPow2 f s k + sumPow2 f (s + 2 ^ k) k

private theorem sumPow2_eq_sum {M : Type*} [AddCommMonoid M] (f : ℕ → M) (k : ℕ) :
    ∀ s : ℕ, sumPow2 f s k = ∑ m : Fin (2 ^ k), f (s + m.val) := by
  induction k with
  | zero => intro s; simp [sumPow2]
  | succ k ih =>
    intro s
    rw [sumPow2, ih s, ih (s + 2 ^ k)]
    have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [pow_succ, mul_two]
    let eqv : Fin (2 ^ k) ⊕ Fin (2 ^ k) ≃ Fin (2 ^ (k + 1)) :=
      { toFun := Sum.elim (fun a ↦ ⟨a.val, by have := a.isLt; omega⟩)
          (fun b ↦ ⟨2 ^ k + b.val, by have := b.isLt; omega⟩)
        invFun := fun m ↦ if h : m.val < 2 ^ k then Sum.inl ⟨m.val, h⟩
          else Sum.inr ⟨m.val - 2 ^ k, by have := m.isLt; omega⟩
        left_inv := fun x ↦ by
          rcases x with a | b
          · simp [a.isLt]
          · have hnot : ¬ 2 ^ k + b.val < 2 ^ k := by omega
            simp [hnot]
        right_inv := fun m ↦ by
          by_cases h : m.val < 2 ^ k
          · simp [h]
          · simp only [h, ↓reduceDIte, Sum.elim_inr]
            ext; dsimp; omega }
    rw [← Fintype.sum_equiv eqv _ _ (fun _ ↦ rfl), Fintype.sum_sum_type]
    congr 1
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    dsimp only [eqv, Equiv.coe_fn_mk, Sum.elim_inr]
    congr 1; omega

private def ord4VarIdx (e : OrdVar 4) : Fin 6 :=
  match e.fst.val, e.snd.val with
  | 0, 1 => 0 | 0, 2 => 1 | 0, 3 => 2 | 1, 2 => 3 | 1, 3 => 4 | _, _ => 5

private def ord4IdxVar (i : Fin 6) : OrdVar 4 :=
  match i.val with
  | 0 => ⟨0, 1, by decide⟩ | 1 => ⟨0, 2, by decide⟩ | 2 => ⟨0, 3, by decide⟩
  | 3 => ⟨1, 2, by decide⟩ | 4 => ⟨1, 3, by decide⟩ | _ => ⟨2, 3, by decide⟩

private def ord4VarEquiv : OrdVar 4 ≃ Fin 6 where
  toFun := ord4VarIdx
  invFun := ord4IdxVar
  left_inv e := by
    rcases e with ⟨a, b, hab⟩
    fin_cases a <;> fin_cases b <;> first | exact absurd hab (by decide) | rfl
  right_inv i := by fin_cases i <;> decide

private def ord4AssignEquiv : (OrdVar 4 → Bool) ≃ Fin 64 :=
  (Equiv.arrowCongr ord4VarEquiv (Equiv.refl Bool)).trans (bitsEquivMask 6)

private def ord4LtFast (m : ℕ) (u v : Fin 4) : Bool :=
  if h : u < v then Nat.testBit m (ord4VarIdx ⟨u, v, h⟩).val
  else if h' : v < u then !(Nat.testBit m (ord4VarIdx ⟨v, u, h'⟩).val)
  else false

private def ord4DegFast (m : ℕ) (u : Fin 4) : ℕ :=
  (if ord4LtFast m u 0 then 1 else 0) + (if ord4LtFast m u 1 then 1 else 0) +
  (if ord4LtFast m u 2 then 1 else 0) + (if ord4LtFast m u 3 then 1 else 0)

private def ord4D6Fast (m : ℕ) : ℕ :=
  let d0 := ord4DegFast m 0
  let d1 := ord4DegFast m 1
  let d2 := ord4DegFast m 2
  let d3 := ord4DegFast m 3
  let has3 := d0 == 3 || d1 == 3 || d2 == 3 || d3 == 3
  let has0 := d0 == 0 || d1 == 0 || d2 == 0 || d3 == 0
  if has3 && has0 then 1 else if (!has3) && has0 then 6 else 0

private theorem exists_fin_four {P : Fin 4 → Prop} :
    (∃ i : Fin 4, P i) ↔ P 0 ∨ P 1 ∨ P 2 ∨ P 3 := by
  constructor
  · rintro ⟨i, hi⟩; fin_cases i <;> tauto
  · rintro (h | h | h | h)
    · exact ⟨0, h⟩
    · exact ⟨1, h⟩
    · exact ⟨2, h⟩
    · exact ⟨3, h⟩

/-- Exact lower bound for `ORD_4`: every Nullstellensatz proof has total coefficient size `≥ 12`.
-/
theorem ord_lower_bound_four (P : NSProof (OrdVar 4) (ordAxioms 4)) :
    (12 : ℝ) ≤ P.totalCoeffSize := by
  classical
  let D : (OrdVar 4 → Bool) → ℝ := fun x ↦
    if (∃ u : Fin 4, ordOutdeg x u = 3) ∧ (∃ v : Fin 4, ordOutdeg x v = 0) then 1 / 6
    else if (¬ ∃ u : Fin 4, ordOutdeg x u = 3) ∧ (∃ v : Fin 4, ordOutdeg x v = 0) then 1
    else 0
  have hD_nn : ∀ x, 0 ≤ D x := fun x ↦ by dsimp only [D]; split_ifs <;> norm_num
  have hD_inv : ∀ (σ : Equiv.Perm (Fin 4)) (x : OrdVar 4 → Bool), D (permAssign σ x) = D x := by
    intro σ x
    have hex (k : ℕ) : (∃ u : Fin 4, ordOutdeg (permAssign σ x) u = k) ↔
        (∃ u : Fin 4, ordOutdeg x u = k) := by
      simp only [ordOutdeg_permAssign]
      exact ⟨fun ⟨u, hu⟩ ↦ ⟨σ u, hu⟩, fun ⟨u, hu⟩ ↦ ⟨σ.symm u, by simpa using hu⟩⟩
    simp only [D, hex 3, hex 0]
  have hlt_eq (m : Fin 64) (u v : Fin 4) :
      ordEdgeBool (ord4AssignEquiv.symm m) u v = ord4LtFast m.val u v := by
    rw [ordEdgeBool_eq_ite]
    dsimp only [ord4LtFast]
    split_ifs <;> rfl
  have hdeg_eq (m : Fin 64) (u : Fin 4) :
      ordOutdeg (ord4AssignEquiv.symm m) u = ord4DegFast m.val u := by
    rw [ordOutdeg, Finset.card_filter, Fin.sum_univ_four]
    simp only [hlt_eq, ord4DegFast]
  have hD_eq (m : Fin 64) : D (ord4AssignEquiv.symm m) = (ord4D6Fast m.val : ℝ) / 6 := by
    have h3 : (∃ u : Fin 4, ordOutdeg (ord4AssignEquiv.symm m) u = 3) ↔
        (ord4DegFast m.val 0 == 3 || ord4DegFast m.val 1 == 3 ||
          ord4DegFast m.val 2 == 3 || ord4DegFast m.val 3 == 3) = true := by
      simp only [exists_fin_four, hdeg_eq, Bool.or_eq_true, beq_iff_eq]; tauto
    have h0 : (∃ v : Fin 4, ordOutdeg (ord4AssignEquiv.symm m) v = 0) ↔
        (ord4DegFast m.val 0 == 0 || ord4DegFast m.val 1 == 0 ||
          ord4DegFast m.val 2 == 0 || ord4DegFast m.val 3 == 0) = true := by
      simp only [exists_fin_four, hdeg_eq, Bool.or_eq_true, beq_iff_eq]; tauto
    dsimp only [D, ord4D6Fast]
    simp only [h3, h0]
    cases (ord4DegFast m.val 0 == 3 || ord4DegFast m.val 1 == 3 ||
        ord4DegFast m.val 2 == 3 || ord4DegFast m.val 3 == 3) <;>
      cases (ord4DegFast m.val 0 == 0 || ord4DegFast m.val 1 == 0 ||
        ord4DegFast m.val 2 == 0 || ord4DegFast m.val 3 == 0) <;> norm_num
  have htot_nat : sumPow2 ord4D6Fast 0 6 = 72 := by decide
  have ha0_nat :
      sumPow2 (fun m ↦ if ord4LtFast m 0 1 && ord4LtFast m 0 2 && ord4LtFast m 0 3 then
        ord4D6Fast m else 0) 0 6 = 6 := by decide
  have htr_nat :
      sumPow2 (fun m ↦ if ord4LtFast m 0 1 && ord4LtFast m 1 2 && ord4LtFast m 2 0 then
        ord4D6Fast m else 0) 0 6 = 6 := by decide
  have hD1 : dualEval D 1 = 12 := by
    rw [dualEval_equiv ord4AssignEquiv.symm]
    simp only [map_one, mul_one, hD_eq, ← Finset.sum_div, ← Nat.cast_sum]
    have hsum : (∑ m : Fin 64, ord4D6Fast m.val) = 72 := by
      simpa using (sumPow2_eq_sum ord4D6Fast 6 0).symm.trans htot_nat
    rw [hsum]; norm_num
  have hDA0 : dualEval D (ordNonMinAxiom 4 0) = 1 := by
    rw [dualEval_equiv ord4AssignEquiv.symm]
    have hterm (m : Fin 64) :
        D (ord4AssignEquiv.symm m) *
            eval (Literal.toPolyAssignment ℝ (ord4AssignEquiv.symm m)) (ordNonMinAxiom 4 0) =
          ((if ord4LtFast m.val 0 1 && ord4LtFast m.val 0 2 && ord4LtFast m.val 0 3 then
              ord4D6Fast m.val else 0 : ℕ) : ℝ) / 6 := by
      rw [hD_eq, eval_ordNonMinAxiom]
      have hmin : IsOrdMin (ord4AssignEquiv.symm m) 0 ↔
          (ord4LtFast m.val 0 1 && ord4LtFast m.val 0 2 && ord4LtFast m.val 0 3) = true := by
        simp only [isOrdMin_iff, hlt_eq, Bool.and_eq_true]
        constructor
        · intro h
          exact ⟨⟨h 1 (by decide), h 2 (by decide)⟩, h 3 (by decide)⟩
        · rintro ⟨⟨h1, h2⟩, h3⟩ j hj
          fin_cases j
          · exact (hj rfl).elim
          · exact h1
          · exact h2
          · exact h3
      simp only [hmin]
      cases (ord4LtFast m.val 0 1 && ord4LtFast m.val 0 2 && ord4LtFast m.val 0 3) <;> simp
    simp_rw [hterm, ← Finset.sum_div, ← Nat.cast_sum]
    have hsum :
        (∑ m : Fin 64, if ord4LtFast m.val 0 1 && ord4LtFast m.val 0 2 && ord4LtFast m.val 0 3 then
          ord4D6Fast m.val else 0) = 6 := by
      simpa using (sumPow2_eq_sum _ 6 0).symm.trans ha0_nat
    rw [hsum]; norm_num
  let t₀ : OrdTransIndex 4 := ⟨0, 1, 2, by decide, by decide, true⟩
  have hDT0 : dualEval D (ordTransAxiom 4 t₀) = 1 := by
    rw [dualEval_equiv ord4AssignEquiv.symm]
    have hterm (m : Fin 64) :
        D (ord4AssignEquiv.symm m) *
            eval (Literal.toPolyAssignment ℝ (ord4AssignEquiv.symm m)) (ordTransAxiom 4 t₀) =
          ((if ord4LtFast m.val 0 1 && ord4LtFast m.val 1 2 && ord4LtFast m.val 2 0 then
              ord4D6Fast m.val else 0 : ℕ) : ℝ) / 6 := by
      rw [hD_eq, eval_ordTransAxiom]
      have htr : (ordTransMonomial 4 t₀).satisfies (ord4AssignEquiv.symm m) ↔
          (ord4LtFast m.val 0 1 && ord4LtFast m.val 1 2 && ord4LtFast m.val 2 0) = true := by
        rw [satisfies_ordTransMonomial_iff]
        simp only [t₀, ↓reduceIte, hlt_eq, Bool.and_eq_true, and_assoc]
      simp only [htr]
      cases (ord4LtFast m.val 0 1 && ord4LtFast m.val 1 2 && ord4LtFast m.val 2 0) <;> simp
    simp_rw [hterm, ← Finset.sum_div, ← Nat.cast_sum]
    have hsum :
        (∑ m : Fin 64, if ord4LtFast m.val 0 1 && ord4LtFast m.val 1 2 && ord4LtFast m.val 2 0 then
          ord4D6Fast m.val else 0) = 6 := by
      simpa using (sumPow2_eq_sum _ 6 0).symm.trans htr_nat
    rw [hsum]; norm_num
  have hW : ∀ W, IsWeakening (ordAxioms 4) W → |dualEval D W| ≤ 1 := by
    intro W hW
    rcases dualEval_ordWeakening_reduce (by omega) D hD_inv hW with ⟨r, hr⟩ | ⟨r, hr⟩
    · rw [hr]
      exact (abs_dualEval_mul_le_of_nonneg hD_nn r (ordNonMinMonomial 4 0)).trans hDA0.le
    · rw [hr]
      exact (abs_dualEval_mul_le_of_nonneg hD_nn r (ordTransMonomial 4 t₀)).trans hDT0.le
  have hd := proposition12_weak_duality D hW P
  linarith

/-! ### Recursive Subcube Checker and Exact Lower Bound for `n = 5` (`27 = 2^5 - 5`) -/

/-- Recursive checker verifying that every subcube sum of a `2^k`-element integer table has
absolute value at most `24`. -/
private def checkSubcubes24 : ℕ → List ℤ → Bool
  | 0, [v] => decide (|v| ≤ 24)
  | 0, _ => false
  | k + 1, w =>
    let h := 2 ^ k
    let w0 := w.take h
    let w1 := w.drop h
    let ws := List.zipWith (· + ·) w0 w1
    checkSubcubes24 k w0 && checkSubcubes24 k w1 && checkSubcubes24 k ws

private theorem abs_subcube_sum_le_of_checkSubcubes24 :
    ∀ (k : ℕ) (w : List ℤ) (f : (Fin k → Bool) → ℤ),
      w.length = 2 ^ k →
      (∀ b : Fin k → Bool, w[(bitsToMask k b).val]? = some (f b)) →
      checkSubcubes24 k w = true →
      ∀ (P N : Finset (Fin k)),
        |∑ b : Fin k → Bool,
          if (∀ i ∈ P, b i = true) ∧ (∀ i ∈ N, b i = false) then f b else 0| ≤ 24 := by
  intro k
  induction k with
  | zero =>
    intro w f hlen hget hchk P N
    match w with
    | [v] =>
      have hv : |v| ≤ 24 := of_decide_eq_true hchk
      have hf : ∀ b : Fin 0 → Bool, f b = v := fun b ↦ by
        have := hget b
        simp only [bitsToMask, List.getElem?_cons_zero] at this
        exact (Option.some.inj this).symm
      rw [Fintype.sum_unique, hf]
      split_ifs
      · exact hv
      · norm_num
    | [] => simp at hlen
    | _ :: _ :: _ => simp at hlen
  | succ k ih =>
    intro w f hlen hget hchk P N
    simp only [checkSubcubes24, Bool.and_eq_true] at hchk
    rcases hchk with ⟨⟨hchk0, hchk1⟩, hchks⟩
    let h := 2 ^ k
    let w0 := w.take h
    let w1 := w.drop h
    let ws := List.zipWith (· + ·) w0 w1
    have hlen_split : 2 ^ (k + 1) = h + h := by rw [pow_succ, mul_two]
    have hlen0 : w0.length = h := by simp [w0, hlen, hlen_split]
    have hlen1 : w1.length = h := by simp [w1, hlen, hlen_split]
    have hlens : ws.length = h := by simp [ws, hlen0, hlen1]
    let snoc (b : Fin k → Bool) (c : Bool) : Fin (k + 1) → Bool := Fin.lastCases c b
    have hget0 (b : Fin k → Bool) : w0[(bitsToMask k b).val]? = some (f (snoc b false)) := by
      have hlt : (bitsToMask k b).val < h := (bitsToMask k b).isLt
      have hmask : (bitsToMask (k + 1) (snoc b false)).val = (bitsToMask k b).val := by
        simp [bitsToMask, snoc]
      rw [← hmask, List.getElem?_take_of_lt (hmask ▸ hlt)]
      exact hget (snoc b false)
    have hget1 (b : Fin k → Bool) : w1[(bitsToMask k b).val]? = some (f (snoc b true)) := by
      have hmask : (bitsToMask (k + 1) (snoc b true)).val = (bitsToMask k b).val + h := by
        simp [bitsToMask, snoc, h]
      rw [List.getElem?_drop, Nat.add_comm h _, ← hmask]
      exact hget (snoc b true)
    have hgets (b : Fin k → Bool) :
        ws[(bitsToMask k b).val]? = some (f (snoc b false) + f (snoc b true)) := by
      have hlt : (bitsToMask k b).val < h := (bitsToMask k b).isLt
      have h0 : w0[(bitsToMask k b).val]'(hlen0 ▸ hlt) = f (snoc b false) := by
        have := hget0 b; rw [List.getElem?_eq_getElem (hlen0 ▸ hlt)] at this
        exact Option.some.inj this
      have h1 : w1[(bitsToMask k b).val]'(hlen1 ▸ hlt) = f (snoc b true) := by
        have := hget1 b; rw [List.getElem?_eq_getElem (hlen1 ▸ hlt)] at this
        exact Option.some.inj this
      rw [List.getElem?_eq_getElem (hlens ▸ hlt)]
      simp [ws, h0, h1]
    let splitEquiv : (Fin k → Bool) × Bool ≃ (Fin (k + 1) → Bool) :=
      { toFun := fun p ↦ snoc p.1 p.2
        invFun := fun b ↦ (fun i ↦ b i.castSucc, b (Fin.last k))
        left_inv := fun ⟨b, c⟩ ↦ Prod.ext (funext fun i ↦ by simp [snoc]) (by simp [snoc])
        right_inv := fun b ↦ funext fun i ↦
          Fin.lastCases (by simp [snoc]) (fun j ↦ by simp [snoc]) i }
    let P' : Finset (Fin k) := Finset.univ.filter fun i ↦ i.castSucc ∈ P
    let N' : Finset (Fin k) := Finset.univ.filter fun i ↦ i.castSucc ∈ N
    have hcond (b : Fin k → Bool) (c : Bool) :
        ((∀ i ∈ P, snoc b c i = true) ∧ (∀ i ∈ N, snoc b c i = false)) ↔
          ((∀ i ∈ P', b i = true) ∧ (∀ i ∈ N', b i = false)) ∧
          (Fin.last k ∈ P → c = true) ∧ (Fin.last k ∈ N → c = false) := by
      simp only [P', N', Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hP, hN⟩
        exact ⟨⟨fun i hi ↦ by simpa [snoc] using hP i.castSucc hi,
          fun i hi ↦ by simpa [snoc] using hN i.castSucc hi⟩,
          fun h ↦ by simpa [snoc] using hP (Fin.last k) h,
          fun h ↦ by simpa [snoc] using hN (Fin.last k) h⟩
      · rintro ⟨⟨hP', hN'⟩, hPl, hNl⟩
        refine ⟨fun i hi ↦ Fin.lastCases (fun h ↦ by simpa [snoc] using hPl h)
            (fun j h ↦ by simpa [snoc] using hP' j h) i hi,
          fun i hi ↦ Fin.lastCases (fun h ↦ by simpa [snoc] using hNl h)
            (fun j h ↦ by simpa [snoc] using hN' j h) i hi⟩
    have hrew :
        (∑ b : Fin (k + 1) → Bool,
          if (∀ i ∈ P, b i = true) ∧ (∀ i ∈ N, b i = false) then f b else 0) =
        ∑ b : Fin k → Bool,
          ((if ((∀ i ∈ P', b i = true) ∧ (∀ i ∈ N', b i = false)) ∧
              (Fin.last k ∈ P → true = true) ∧ (Fin.last k ∈ N → true = false) then
              f (snoc b true) else 0) +
           (if ((∀ i ∈ P', b i = true) ∧ (∀ i ∈ N', b i = false)) ∧
              (Fin.last k ∈ P → false = true) ∧ (Fin.last k ∈ N → false = false) then
              f (snoc b false) else 0)) := by
      rw [← Fintype.sum_equiv splitEquiv _ _ (fun _ ↦ rfl), Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [Fintype.sum_bool]
      simp only [splitEquiv, Equiv.coe_fn_mk, hcond]
    rw [hrew]
    by_cases hP : Fin.last k ∈ P <;> by_cases hN : Fin.last k ∈ N
    · simp [hP, hN]
    · exact (congrArg abs (Finset.sum_congr rfl fun b _ ↦ by simp [hP, hN])).trans_le
        (ih w1 (fun b ↦ f (snoc b true)) hlen1 hget1 hchk1 P' N')
    · exact (congrArg abs (Finset.sum_congr rfl fun b _ ↦ by simp [hP, hN])).trans_le
        (ih w0 (fun b ↦ f (snoc b false)) hlen0 hget0 hchk0 P' N')
    · exact (congrArg abs (Finset.sum_congr rfl fun b _ ↦ by
          simp only [hP, hN, false_implies, and_true]; split_ifs <;> ring)).trans_le
        (ih ws (fun b ↦ f (snoc b false) + f (snoc b true)) hlens hgets hchks P' N')

private def ord5VarIdx (e : OrdVar 5) : Fin 10 :=
  match e.fst.val, e.snd.val with
  | 0, 1 => 0 | 0, 2 => 1 | 0, 3 => 2 | 0, 4 => 3
  | 1, 2 => 4 | 1, 3 => 5 | 1, 4 => 6
  | 2, 3 => 7 | 2, 4 => 8 | _, _ => 9

private def ord5IdxVar (i : Fin 10) : OrdVar 5 :=
  match i.val with
  | 0 => ⟨0, 1, by decide⟩ | 1 => ⟨0, 2, by decide⟩ | 2 => ⟨0, 3, by decide⟩
  | 3 => ⟨0, 4, by decide⟩ | 4 => ⟨1, 2, by decide⟩ | 5 => ⟨1, 3, by decide⟩
  | 6 => ⟨1, 4, by decide⟩ | 7 => ⟨2, 3, by decide⟩ | 8 => ⟨2, 4, by decide⟩
  | _ => ⟨3, 4, by decide⟩

private def ord5VarEquiv : OrdVar 5 ≃ Fin 10 where
  toFun := ord5VarIdx
  invFun := ord5IdxVar
  left_inv e := by
    rcases e with ⟨a, b, hab⟩
    fin_cases a <;> fin_cases b <;> first | exact absurd hab (by decide) | rfl
  right_inv i := by fin_cases i <;> decide

private theorem ord5VarIdx_idxVar (i : Fin 10) : ord5VarIdx (ord5IdxVar i) = i :=
  ord5VarEquiv.apply_symm_apply i

private theorem ord5IdxVar_varIdx (e : OrdVar 5) : ord5IdxVar (ord5VarIdx e) = e :=
  ord5VarEquiv.symm_apply_apply e

private def ord5AssignEquiv : (OrdVar 5 → Bool) ≃ Fin 1024 :=
  (Equiv.arrowCongr ord5VarEquiv (Equiv.refl Bool)).trans (bitsEquivMask 10)

/-- `S_5`-invariant quadratic out-degree invariant on 5-vertex tournaments. -/
private def ord5E2 (x : OrdVar 5 → Bool) : ℕ :=
  ∑ u : Fin 5, ∑ v : Fin 5,
    if ordEdgeBool x u v = true then ordOutdeg x u ^ 2 * ordOutdeg x v else 0

private theorem ord5E2_permAssign (σ : Equiv.Perm (Fin 5)) (x : OrdVar 5 → Bool) :
    ord5E2 (permAssign σ x) = ord5E2 x := by
  rw [ord5E2, ord5E2]
  simp only [ordEdgeBool_permAssign, ordOutdeg_permAssign]
  rw [Equiv.sum_comp σ (fun u ↦ ∑ v : Fin 5,
    if ordEdgeBool x u (σ v) = true then ordOutdeg x u ^ 2 * ordOutdeg x (σ v) else 0)]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  exact Equiv.sum_comp σ (fun v ↦
    if ordEdgeBool x u v = true then ordOutdeg x u ^ 2 * ordOutdeg x v else 0)

/-- Exact rational dual weight `24 · D_5(x)` as a function of `ord5E2 x`. -/
private def ord5D24Lookup (e : ℕ) : ℤ :=
  match e with
  | 127 => 4 | 119 => -3 | 101 => -1 | 100 => 6 | 108 => 6
  | 91 => -3 | 93 => 3 | 80 => 12 | _ => 0

private def ord5LtFast (m : ℕ) (u v : Fin 5) : Bool :=
  if h : u < v then Nat.testBit m (ord5VarIdx ⟨u, v, h⟩).val
  else if h' : v < u then !(Nat.testBit m (ord5VarIdx ⟨v, u, h'⟩).val)
  else false

private def ord5DegFast (m : ℕ) (u : Fin 5) : ℕ :=
  (if ord5LtFast m u 0 then 1 else 0) + (if ord5LtFast m u 1 then 1 else 0) +
  (if ord5LtFast m u 2 then 1 else 0) + (if ord5LtFast m u 3 then 1 else 0) +
  (if ord5LtFast m u 4 then 1 else 0)

private def ord5E2Row (m : ℕ) (u : Fin 5) : ℕ :=
  let du2 := ord5DegFast m u * ord5DegFast m u
  (if ord5LtFast m u 0 then du2 * ord5DegFast m 0 else 0) +
  (if ord5LtFast m u 1 then du2 * ord5DegFast m 1 else 0) +
  (if ord5LtFast m u 2 then du2 * ord5DegFast m 2 else 0) +
  (if ord5LtFast m u 3 then du2 * ord5DegFast m 3 else 0) +
  (if ord5LtFast m u 4 then du2 * ord5DegFast m 4 else 0)

private def ord5D24Fast (m : ℕ) : ℤ :=
  ord5D24Lookup (ord5E2Row m 0 + ord5E2Row m 1 + ord5E2Row m 2 + ord5E2Row m 3 + ord5E2Row m 4)

/-- Precomputed 64-entry table of `24 · D_5` restricted to assignments satisfying `A_0`. -/
private def ord5WA0 : List ℤ :=
  [4, 4, 0, 4, -3, 0, -3, 4, 4, 0, 4, 4, -3, -3, 0, 4,
   0, -3, -3, -3, -3, -3, -3, 0, 4, -3, 4, 0, 0, -3, 4, 4,
   4, 4, -3, 0, 0, 4, -3, 4, 0, -3, -3, -3, -3, -3, -3, 0,
   4, 0, -3, -3, 4, 4, 0, 4, 4, -3, 0, -3, 4, 0, 4, 4]

/-- First half (64 entries) of `24 · D_5` restricted to assignments satisfying `T^+_{0,1,2}`. -/
private def ord5WTr0 : List ℤ :=
  [0, -3, 6, 0, -3, -3, -3, 0, 6, -3, -3, 3, 0, 6, -3, 0,
   -3, -3, -3, 6, -3, 0, -3, -1, -3, -3, 12, -3, 0, -1, -3, -1,
   6, -3, -3, -3, -3, -3, 12, -3, -3, 12, 3, -3, 3, -3, -3, 6,
   0, 0, 3, 0, 6, -1, -3, -1, -3, -3, -3, 6, 0, -1, 6, 6]

/-- Second half (64 entries) of `24 · D_5` restricted to assignments satisfying `T^+_{0,1,2}`. -/
private def ord5WTr1 : List ℤ :=
  [0, 6, -3, 0, 6, -3, -3, 3, -3, -3, -3, 0, 0, -3, 6, 0,
   6, -3, -3, -3, -3, 3, 12, -3, -3, 12, -3, -3, 3, -3, -3, 6,
   -3, -3, -3, 6, -3, 12, -3, -3, -3, -3, 0, -1, 0, -3, -1, -1,
   0, 3, 0, 0, -3, -3, -3, 6, 6, -3, -1, -1, 0, 6, -1, 6]

/-- Precomputed 128-entry table of `24 · D_5` restricted to assignments satisfying `T^+_{0,1,2}`. -/
private def ord5WTr : List ℤ := ord5WTr0 ++ ord5WTr1

/-- Bitmask embedding for the 7 free edges of `T^+_{0,1,2}`:
`[2, 3, 5, 6, 7, 8, 9]` with fixed bits `0 ↦ 1`, `1 ↦ 0`, `4 ↦ 1`. -/
private def ord5TrMask (b : ℕ) : ℕ :=
  1 + 16 +
    (if Nat.testBit b 0 then 4 else 0) + (if Nat.testBit b 1 then 8 else 0) +
    (if Nat.testBit b 2 then 32 else 0) + (if Nat.testBit b 3 then 64 else 0) +
    (if Nat.testBit b 4 then 128 else 0) + (if Nat.testBit b 5 then 256 else 0) +
    (if Nat.testBit b 6 then 512 else 0)

private def ord5A0FreeIdx (i : Fin 6) : Fin 10 := ⟨i.val + 4, by omega⟩

private def ord5TrFreeIdx (i : Fin 7) : Fin 10 :=
  match i.val with
  | 0 => 2 | 1 => 3 | 2 => 5 | 3 => 6 | 4 => 7 | 5 => 8 | _ => 9

private theorem ord5WA0_len : ord5WA0.length = 2 ^ 6 := rfl
private theorem ord5WTr0_len : ord5WTr0.length = 64 := rfl
private theorem ord5WTr1_len : ord5WTr1.length = 64 := rfl
private theorem ord5WTr_len : ord5WTr.length = 2 ^ 7 := by
  rw [ord5WTr, List.length_append, ord5WTr0_len, ord5WTr1_len]; rfl

private theorem ord5WA0_check : checkSubcubes24 6 ord5WA0 = true := by decide
private theorem ord5WTr_check : checkSubcubes24 7 ord5WTr = true := by decide

private theorem ord5WA0_match :
    ∀ b : Fin 64, ord5WA0[b.val]? = some (ord5D24Fast (15 + 16 * b.val)) := by decide

private theorem ord5WTr_match :
    ∀ b : Fin 128, ord5WTr[b.val]? = some (ord5D24Fast (ord5TrMask b.val)) := by decide

private theorem ord5_chunk0 : sumPow2 ord5D24Fast 0 7 = 100 := by decide
private theorem ord5_chunk1 : sumPow2 ord5D24Fast 128 7 = 100 := by decide
private theorem ord5_chunk2 : sumPow2 ord5D24Fast 256 7 = 24 := by decide
private theorem ord5_chunk3 : sumPow2 ord5D24Fast 384 7 = 100 := by decide
private theorem ord5_chunk4 : sumPow2 ord5D24Fast 512 7 = 100 := by decide
private theorem ord5_chunk5 : sumPow2 ord5D24Fast 640 7 = 24 := by decide
private theorem ord5_chunk6 : sumPow2 ord5D24Fast 768 7 = 100 := by decide
private theorem ord5_chunk7 : sumPow2 ord5D24Fast 896 7 = 100 := by decide

private theorem ord5_total_sum : sumPow2 ord5D24Fast 0 10 = 648 := by
  change (((sumPow2 ord5D24Fast 0 7 + sumPow2 ord5D24Fast 128 7) +
      (sumPow2 ord5D24Fast 256 7 + sumPow2 ord5D24Fast 384 7)) +
    ((sumPow2 ord5D24Fast 512 7 + sumPow2 ord5D24Fast 640 7) +
      (sumPow2 ord5D24Fast 768 7 + sumPow2 ord5D24Fast 896 7))) = 648
  rw [ord5_chunk0, ord5_chunk1, ord5_chunk2, ord5_chunk3,
    ord5_chunk4, ord5_chunk5, ord5_chunk6, ord5_chunk7]
  norm_num

private theorem ord5_mask_a0_fin :
    ∀ m : Fin 64,
      (bitsToMask 10 fun i : Fin 10 ↦
        if i.val < 4 then true else Nat.testBit m.val (i.val - 4)).val =
      15 + 16 * m.val := by decide

private theorem ord5_mask_a0 (b : Fin 6 → Bool) :
    (bitsToMask 10 fun i : Fin 10 ↦
      if h : i.val < 4 then true else b ⟨i.val - 4, by omega⟩).val =
      15 + 16 * (bitsToMask 6 b).val := by
  have hfun : (fun i : Fin 10 ↦ if h : i.val < 4 then true else b ⟨i.val - 4, by omega⟩) =
      (fun i : Fin 10 ↦
        if i.val < 4 then true else Nat.testBit (bitsToMask 6 b).val (i.val - 4)) := by
    funext i
    by_cases h : i.val < 4
    · simp [h]
    · simp only [h, ↓reduceDIte, ↓reduceIte]
      exact (testBit_bitsToMask 6 b ⟨i.val - 4, by omega⟩).symm
  rw [hfun]
  exact ord5_mask_a0_fin (bitsToMask 6 b)

private theorem ord5_mask_tr_fin :
    ∀ m : Fin 128,
      (bitsToMask 10 fun i : Fin 10 ↦
        match i.val with
        | 0 => true | 1 => false | 2 => Nat.testBit m.val 0 | 3 => Nat.testBit m.val 1
        | 4 => true | 5 => Nat.testBit m.val 2 | 6 => Nat.testBit m.val 3
        | 7 => Nat.testBit m.val 4 | 8 => Nat.testBit m.val 5 | _ => Nat.testBit m.val 6).val =
      ord5TrMask m.val := by decide

private theorem ord5_mask_tr (b : Fin 7 → Bool) :
    (bitsToMask 10 fun i : Fin 10 ↦
      match i.val with
      | 0 => true | 1 => false | 2 => b 0 | 3 => b 1 | 4 => true
      | 5 => b 2 | 6 => b 3 | 7 => b 4 | 8 => b 5 | _ => b 6).val =
      ord5TrMask (bitsToMask 7 b).val := by
  have hfun : (fun i : Fin 10 ↦
      match i.val with
      | 0 => true | 1 => false | 2 => b 0 | 3 => b 1 | 4 => true
      | 5 => b 2 | 6 => b 3 | 7 => b 4 | 8 => b 5 | _ => b 6) =
      (fun i : Fin 10 ↦
        match i.val with
        | 0 => true | 1 => false
        | 2 => Nat.testBit (bitsToMask 7 b).val 0 | 3 => Nat.testBit (bitsToMask 7 b).val 1
        | 4 => true | 5 => Nat.testBit (bitsToMask 7 b).val 2
        | 6 => Nat.testBit (bitsToMask 7 b).val 3 | 7 => Nat.testBit (bitsToMask 7 b).val 4
        | 8 => Nat.testBit (bitsToMask 7 b).val 5 | _ => Nat.testBit (bitsToMask 7 b).val 6) := by
    funext i
    fin_cases i
    · rfl
    · rfl
    · exact (testBit_bitsToMask 7 b 0).symm
    · exact (testBit_bitsToMask 7 b 1).symm
    · rfl
    · exact (testBit_bitsToMask 7 b 2).symm
    · exact (testBit_bitsToMask 7 b 3).symm
    · exact (testBit_bitsToMask 7 b 4).symm
    · exact (testBit_bitsToMask 7 b 5).symm
    · exact (testBit_bitsToMask 7 b 6).symm
  rw [hfun]
  exact ord5_mask_tr_fin (bitsToMask 7 b)

/-- Exact lower bound for `ORD_5`: every Nullstellensatz proof has total coefficient size `≥ 27`.
-/
theorem ord_lower_bound_five (P : NSProof (OrdVar 5) (ordAxioms 5)) :
    (27 : ℝ) ≤ P.totalCoeffSize := by
  classical
  let D : (OrdVar 5 → Bool) → ℝ := fun x ↦ (ord5D24Lookup (ord5E2 x) : ℝ) / 24
  have hD_inv : ∀ (σ : Equiv.Perm (Fin 5)) (x : OrdVar 5 → Bool), D (permAssign σ x) = D x :=
    fun σ x ↦ by simp only [D, ord5E2_permAssign]
  have hlt_eq (m : Fin 1024) (u v : Fin 5) :
      ordEdgeBool (ord5AssignEquiv.symm m) u v = ord5LtFast m.val u v := by
    rw [ordEdgeBool_eq_ite]
    dsimp only [ord5LtFast]
    split_ifs <;> rfl
  have hdeg_eq (m : Fin 1024) (u : Fin 5) :
      ordOutdeg (ord5AssignEquiv.symm m) u = ord5DegFast m.val u := by
    rw [ordOutdeg, Finset.card_filter, Fin.sum_univ_five]
    simp only [hlt_eq, ord5DegFast]
  have hD_eq (m : Fin 1024) : D (ord5AssignEquiv.symm m) = (ord5D24Fast m.val : ℝ) / 24 := by
    dsimp only [D, ord5D24Fast]
    congr 2
    rw [ord5E2, Fin.sum_univ_five]
    have hrow (u : Fin 5) :
        (∑ v : Fin 5,
          if ordEdgeBool (ord5AssignEquiv.symm m) u v = true then
            ordOutdeg (ord5AssignEquiv.symm m) u ^ 2 * ordOutdeg (ord5AssignEquiv.symm m) v
          else 0) = ord5E2Row m.val u := by
      rw [Fin.sum_univ_five]
      simp only [hlt_eq, hdeg_eq, ord5E2Row, sq]
    simp only [hrow]
  have hD1 : dualEval D 1 = 27 := by
    rw [dualEval_equiv ord5AssignEquiv.symm]
    simp only [map_one, mul_one, hD_eq, ← Finset.sum_div, ← Int.cast_sum]
    have hsum : (∑ m : Fin 1024, ord5D24Fast m.val) = 648 := by
      simpa using (sumPow2_eq_sum ord5D24Fast 10 0).symm.trans ord5_total_sum
    rw [hsum]; norm_num
  have hA0_bound (r : BoolMonomial (OrdVar 5)) :
      |dualEval D (r.toPoly ℝ * ordNonMinAxiom 5 0)| ≤ 1 := by
    let emb : (Fin 6 → Bool) → Fin 1024 := fun b ↦
      bitsToMask 10 fun i : Fin 10 ↦ if h : i.val < 4 then true else b ⟨i.val - 4, by omega⟩
    let fixedA0 : Finset (OrdVar 5) :=
      {⟨0, 1, by decide⟩, ⟨0, 2, by decide⟩, ⟨0, 3, by decide⟩, ⟨0, 4, by decide⟩}
    by_cases hcontra : ∃ e ∈ r.neg, e ∈ fixedA0
    · have hzero : ∀ x : OrdVar 5 → Bool,
          eval (Literal.toPolyAssignment ℝ x) (r.toPoly ℝ * ordNonMinAxiom 5 0) = 0 := by
        intro x
        rw [map_mul, ordNonMinAxiom_eq_toPoly, BoolMonomial.eval_toPoly, BoolMonomial.eval_toPoly]
        suffices ¬ (r.satisfies x ∧ (ordNonMinMonomial 5 0).satisfies x) by
          by_cases h1 : r.satisfies x <;> by_cases h2 : (ordNonMinMonomial 5 0).satisfies x <;>
            simp_all
        rintro ⟨hr, h0⟩
        rcases hcontra with ⟨e, heneg, hefix⟩
        have hf : x e = false := hr.2 e heneg
        have ht : x e = true := h0.1 e (by
          rw [pos_ordNonMinMonomial]
          simp only [fixedA0, Finset.mem_insert, Finset.mem_singleton] at hefix
          rcases hefix with rfl | rfl | rfl | rfl <;> simp)
        simp [hf] at ht
      rw [dualEval_eq_zero_of_eval_eq_zero D hzero]; norm_num
    · push Not at hcontra
      let P' : Finset (Fin 6) := Finset.univ.filter fun i ↦ ord5IdxVar (ord5A0FreeIdx i) ∈ r.pos
      let N' : Finset (Fin 6) := Finset.univ.filter fun i ↦ ord5IdxVar (ord5A0FreeIdx i) ∈ r.neg
      have hsum_int :
          dualEval D (r.toPoly ℝ * ordNonMinAxiom 5 0) =
            ((∑ b : Fin 6 → Bool,
              if (∀ i ∈ P', b i = true) ∧ (∀ i ∈ N', b i = false) then
                ord5D24Fast (15 + 16 * (bitsToMask 6 b).val)
              else 0 : ℤ) : ℝ) / 24 := by
        rw [dualEval_equiv ord5AssignEquiv.symm]
        let S0 : Finset (Fin 1024) := Finset.univ.image emb
        rw [← Finset.sum_subset (Finset.subset_univ S0)]
        · have hemb_inj : Function.Injective emb := fun b₁ b₂ h ↦ funext fun i ↦ by
            have heq := congrArg (fun m : Fin 1024 ↦ Nat.testBit m.val (ord5A0FreeIdx i).val) h
            dsimp only [emb] at heq
            rw [testBit_bitsToMask 10, testBit_bitsToMask 10] at heq
            simpa [ord5A0FreeIdx] using heq
          rw [Finset.sum_image (fun a _ b _ h ↦ hemb_inj h), Int.cast_sum, Finset.sum_div]
          refine Finset.sum_congr rfl fun b _ ↦ ?_
          rw [hD_eq, ord5_mask_a0 b, map_mul, ordNonMinAxiom_eq_toPoly, BoolMonomial.eval_toPoly,
            BoolMonomial.eval_toPoly]
          have h0sat : (ordNonMinMonomial 5 0).satisfies (ord5AssignEquiv.symm (emb b)) := by
            refine ⟨fun e he ↦ ?_, fun e he ↦ ?_⟩
            · have hf : e.fst = 0 := (Finset.mem_filter.1 he).2
              have hidx : (ord5VarIdx e).val < 4 := by
                rcases e with ⟨a, c, hac⟩
                dsimp only at hf; subst hf
                fin_cases c <;> first | exact absurd hac (by decide) | (dsimp [ord5VarIdx]; decide)
              change Nat.testBit (emb b).val (ord5VarIdx e).val = true
              dsimp only [emb]
              rw [testBit_bitsToMask]
              simp [hidx]
            · exfalso
              have hs : e.snd = 0 := (Finset.mem_filter.1 he).2
              have := e.lt; rw [hs] at this; exact absurd this (Fin.not_lt_zero _)
          have hrsat : r.satisfies (ord5AssignEquiv.symm (emb b)) ↔
              (∀ i ∈ P', b i = true) ∧ (∀ i ∈ N', b i = false) := by
            simp only [BoolMonomial.satisfies_iff, P', N', Finset.mem_filter, Finset.mem_univ,
              true_and]
            have hfree (i : Fin 6) :
                ord5AssignEquiv.symm (emb b) (ord5IdxVar (ord5A0FreeIdx i)) = b i := by
              change Nat.testBit (emb b).val (ord5VarIdx (ord5IdxVar (ord5A0FreeIdx i))).val = b i
              rw [ord5VarIdx_idxVar]; dsimp only [emb]; rw [testBit_bitsToMask]
              simp [ord5A0FreeIdx]
            constructor
            · rintro ⟨hp, hn⟩
              exact ⟨fun i hi ↦ (hfree i).symm.trans (hp _ hi),
                fun i hi ↦ (hfree i).symm.trans (hn _ hi)⟩
            · rintro ⟨hp, hn⟩
              refine ⟨fun e he ↦ ?_, fun e he ↦ ?_⟩
              · change Nat.testBit (emb b).val (ord5VarIdx e).val = true
                dsimp only [emb]; rw [testBit_bitsToMask]
                by_cases hlt : (ord5VarIdx e).val < 4
                · simp [hlt]
                · simp only [hlt, ↓reduceDIte]
                  refine hp ⟨(ord5VarIdx e).val - 4, by omega⟩ ?_
                  have heq : ord5A0FreeIdx ⟨(ord5VarIdx e).val - 4, by omega⟩ = ord5VarIdx e := by
                    ext; simp [ord5A0FreeIdx]; omega
                  rw [heq, ord5IdxVar_varIdx]
                  exact he
              · change Nat.testBit (emb b).val (ord5VarIdx e).val = false
                dsimp only [emb]; rw [testBit_bitsToMask]
                have hge : ¬ (ord5VarIdx e).val < 4 := by
                  intro hlt
                  apply hcontra e he
                  rcases e with ⟨a, c, hac⟩
                  fin_cases a <;> fin_cases c <;>
                    first | exact absurd hac (by decide) | simp_all [ord5VarIdx, fixedA0]
                simp only [hge, ↓reduceDIte]
                refine hn ⟨(ord5VarIdx e).val - 4, by omega⟩ ?_
                have heq : ord5A0FreeIdx ⟨(ord5VarIdx e).val - 4, by omega⟩ = ord5VarIdx e := by
                  ext; simp [ord5A0FreeIdx]; omega
                rw [heq, ord5IdxVar_varIdx]
                exact he
          simp only [h0sat, hrsat, ↓reduceIte, mul_one]
          split_ifs <;> simp
        · intro m _ hm
          have hnsat : ¬ (ordNonMinMonomial 5 0).satisfies (ord5AssignEquiv.symm m) := by
            intro hsat
            apply hm
            let b₀ : Fin 6 → Bool := fun i ↦ Nat.testBit m.val (i.val + 4)
            refine Finset.mem_image.2 ⟨b₀, Finset.mem_univ _, ?_⟩
            apply Fin.ext
            apply Nat.eq_of_testBit_eq
            intro j
            by_cases hj : j < 10
            · dsimp only [emb]
              rw [testBit_bitsToMask 10 _ ⟨j, hj⟩]
              dsimp only [b₀]
              by_cases hj4 : j < 4
              · simp only [hj4, ↓reduceDIte]
                have he : ord5IdxVar ⟨j, hj⟩ ∈ (ordNonMinMonomial 5 0).pos := by
                  rw [pos_ordNonMinMonomial]
                  interval_cases j <;> simp [ord5IdxVar]
                have ht := hsat.1 _ he
                change Nat.testBit m.val (ord5VarIdx (ord5IdxVar ⟨j, hj⟩)).val = true at ht
                rw [ord5VarIdx_idxVar] at ht
                exact ht.symm
              · simp only [hj4, ↓reduceDIte]
                congr 1; omega
            · have h1 : (emb b₀).val < 2 ^ j :=
                lt_of_lt_of_le (emb b₀).isLt (Nat.pow_le_pow_right (by decide : 0 < 2)
                  (le_of_not_gt hj))
              have h2 : m.val < 2 ^ j :=
                lt_of_lt_of_le m.isLt (Nat.pow_le_pow_right (by decide : 0 < 2) (le_of_not_gt hj))
              rw [Nat.testBit_lt_two_pow h1, Nat.testBit_lt_two_pow h2]
          simp [map_mul, ordNonMinAxiom_eq_toPoly, BoolMonomial.eval_toPoly, hnsat]
      have hchk := abs_subcube_sum_le_of_checkSubcubes24 6 ord5WA0
        (fun b ↦ ord5D24Fast (15 + 16 * (bitsToMask 6 b).val))
        ord5WA0_len (fun b ↦ ord5WA0_match (bitsToMask 6 b)) ord5WA0_check P' N'
      rw [hsum_int, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 24)]
      have hreal : |((∑ b : Fin 6 → Bool,
          if (∀ i ∈ P', b i = true) ∧ (∀ i ∈ N', b i = false) then
            ord5D24Fast (15 + 16 * (bitsToMask 6 b).val)
          else 0 : ℤ) : ℝ)| ≤ 24 := by
        exact_mod_cast hchk
      linarith
  let t₀ : OrdTransIndex 5 := ⟨0, 1, 2, by decide, by decide, true⟩
  have hTr_bound (r : BoolMonomial (OrdVar 5)) :
      |dualEval D (r.toPoly ℝ * ordTransAxiom 5 t₀)| ≤ 1 := by
    let emb : (Fin 7 → Bool) → Fin 1024 := fun b ↦
      bitsToMask 10 fun i : Fin 10 ↦
        match i.val with
        | 0 => true | 1 => false | 2 => b 0 | 3 => b 1 | 4 => true
        | 5 => b 2 | 6 => b 3 | 7 => b 4 | 8 => b 5 | _ => b 6
    let e01 : OrdVar 5 := ⟨0, 1, by decide⟩
    let e02 : OrdVar 5 := ⟨0, 2, by decide⟩
    let e12 : OrdVar 5 := ⟨1, 2, by decide⟩
    have ht0_pos : (ordTransMonomial 5 t₀).pos = {e01, e12} :=
      pos_ordTransMonomial_of_isPos (t := t₀) rfl
    have ht0_neg : (ordTransMonomial 5 t₀).neg = {e02} :=
      neg_ordTransMonomial_of_isPos (t := t₀) rfl
    by_cases hcontra : e01 ∈ r.neg ∨ e12 ∈ r.neg ∨ e02 ∈ r.pos
    · have hzero : ∀ x : OrdVar 5 → Bool,
          eval (Literal.toPolyAssignment ℝ x) (r.toPoly ℝ * ordTransAxiom 5 t₀) = 0 := by
        intro x
        rw [map_mul, eval_ordTransAxiom, BoolMonomial.eval_toPoly]
        suffices ¬ (r.satisfies x ∧ (ordTransMonomial 5 t₀).satisfies x) by
          by_cases h1 : r.satisfies x <;> by_cases h2 : (ordTransMonomial 5 t₀).satisfies x <;>
            simp_all
        rintro ⟨hr, ht0⟩
        rcases hcontra with h | h | h
        · have hf := hr.2 e01 h
          have ht := ht0.1 e01 (by rw [ht0_pos]; simp)
          simp [hf] at ht
        · have hf := hr.2 e12 h
          have ht := ht0.1 e12 (by rw [ht0_pos]; simp)
          simp [hf] at ht
        · have ht := hr.1 e02 h
          have hf := ht0.2 e02 (by rw [ht0_neg]; simp)
          simp [ht] at hf
      rw [dualEval_eq_zero_of_eval_eq_zero D hzero]; norm_num
    · push Not at hcontra
      rcases hcontra with ⟨he01n, he12n, he02p⟩
      let P' : Finset (Fin 7) := Finset.univ.filter fun i ↦ ord5IdxVar (ord5TrFreeIdx i) ∈ r.pos
      let N' : Finset (Fin 7) := Finset.univ.filter fun i ↦ ord5IdxVar (ord5TrFreeIdx i) ∈ r.neg
      have hsum_int :
          dualEval D (r.toPoly ℝ * ordTransAxiom 5 t₀) =
            ((∑ b : Fin 7 → Bool,
              if (∀ i ∈ P', b i = true) ∧ (∀ i ∈ N', b i = false) then
                ord5D24Fast (ord5TrMask (bitsToMask 7 b).val)
              else 0 : ℤ) : ℝ) / 24 := by
        rw [dualEval_equiv ord5AssignEquiv.symm]
        let S0 : Finset (Fin 1024) := Finset.univ.image emb
        rw [← Finset.sum_subset (Finset.subset_univ S0)]
        · have hemb_inj : Function.Injective emb := fun b₁ b₂ h ↦ funext fun i ↦ by
            have heq := congrArg (fun m : Fin 1024 ↦ Nat.testBit m.val (ord5TrFreeIdx i).val) h
            dsimp only [emb] at heq
            rw [testBit_bitsToMask 10, testBit_bitsToMask 10] at heq
            fin_cases i <;> simpa [ord5TrFreeIdx] using heq
          rw [Finset.sum_image (fun a _ b _ h ↦ hemb_inj h), Int.cast_sum, Finset.sum_div]
          refine Finset.sum_congr rfl fun b _ ↦ ?_
          rw [hD_eq, ord5_mask_tr b, map_mul, eval_ordTransAxiom, BoolMonomial.eval_toPoly]
          have htsat : (ordTransMonomial 5 t₀).satisfies (ord5AssignEquiv.symm (emb b)) := by
            rw [BoolMonomial.satisfies_iff, ht0_pos, ht0_neg]
            simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
            refine ⟨⟨?_, ?_⟩, ?_⟩
            · change Nat.testBit (emb b).val (ord5VarIdx e01).val = true
              dsimp only [emb]; rw [testBit_bitsToMask]; rfl
            · change Nat.testBit (emb b).val (ord5VarIdx e12).val = true
              dsimp only [emb]; rw [testBit_bitsToMask]; rfl
            · change Nat.testBit (emb b).val (ord5VarIdx e02).val = false
              dsimp only [emb]; rw [testBit_bitsToMask]; rfl
          have hrsat : r.satisfies (ord5AssignEquiv.symm (emb b)) ↔
              (∀ i ∈ P', b i = true) ∧ (∀ i ∈ N', b i = false) := by
            simp only [BoolMonomial.satisfies_iff, P', N', Finset.mem_filter, Finset.mem_univ,
              true_and]
            have hfree (i : Fin 7) :
                ord5AssignEquiv.symm (emb b) (ord5IdxVar (ord5TrFreeIdx i)) = b i := by
              change Nat.testBit (emb b).val (ord5VarIdx (ord5IdxVar (ord5TrFreeIdx i))).val = b i
              rw [ord5VarIdx_idxVar]; dsimp only [emb]; rw [testBit_bitsToMask]
              fin_cases i <;> rfl
            constructor
            · rintro ⟨hp, hn⟩
              exact ⟨fun i hi ↦ (hfree i).symm.trans (hp _ hi),
                fun i hi ↦ (hfree i).symm.trans (hn _ hi)⟩
            · rintro ⟨hp, hn⟩
              refine ⟨fun e he ↦ ?_, fun e he ↦ ?_⟩
              · change Nat.testBit (emb b).val (ord5VarIdx e).val = true
                dsimp only [emb]; rw [testBit_bitsToMask]
                rcases e with ⟨a, c, hac⟩
                fin_cases a <;> fin_cases c <;> first
                  | exact absurd hac (by decide)
                  | (dsimp [ord5VarIdx]; try rfl)
                · exact absurd he he02p
                · exact hp 0 (by simpa [ord5IdxVar, ord5TrFreeIdx] using he)
                · exact hp 1 (by simpa [ord5IdxVar, ord5TrFreeIdx] using he)
                · exact hp 2 (by simpa [ord5IdxVar, ord5TrFreeIdx] using he)
                · exact hp 3 (by simpa [ord5IdxVar, ord5TrFreeIdx] using he)
                · exact hp 4 (by simpa [ord5IdxVar, ord5TrFreeIdx] using he)
                · exact hp 5 (by simpa [ord5IdxVar, ord5TrFreeIdx] using he)
                · exact hp 6 (by simpa [ord5IdxVar, ord5TrFreeIdx] using he)
              · change Nat.testBit (emb b).val (ord5VarIdx e).val = false
                dsimp only [emb]; rw [testBit_bitsToMask]
                rcases e with ⟨a, c, hac⟩
                fin_cases a <;> fin_cases c <;> first
                  | exact absurd hac (by decide)
                  | (dsimp [ord5VarIdx]; try rfl)
                · exact absurd he he01n
                · exact hn 0 (by simpa [ord5IdxVar, ord5TrFreeIdx] using he)
                · exact hn 1 (by simpa [ord5IdxVar, ord5TrFreeIdx] using he)
                · exact absurd he he12n
                · exact hn 2 (by simpa [ord5IdxVar, ord5TrFreeIdx] using he)
                · exact hn 3 (by simpa [ord5IdxVar, ord5TrFreeIdx] using he)
                · exact hn 4 (by simpa [ord5IdxVar, ord5TrFreeIdx] using he)
                · exact hn 5 (by simpa [ord5IdxVar, ord5TrFreeIdx] using he)
                · exact hn 6 (by simpa [ord5IdxVar, ord5TrFreeIdx] using he)
          simp only [htsat, hrsat, ↓reduceIte, mul_one]
          split_ifs <;> simp
        · intro m _ hm
          have hnsat : ¬ (ordTransMonomial 5 t₀).satisfies (ord5AssignEquiv.symm m) := by
            intro hsat
            apply hm
            let b₀ : Fin 7 → Bool := fun i ↦ Nat.testBit m.val (ord5TrFreeIdx i).val
            refine Finset.mem_image.2 ⟨b₀, Finset.mem_univ _, ?_⟩
            apply Fin.ext
            apply Nat.eq_of_testBit_eq
            intro j
            by_cases hj : j < 10
            · dsimp only [emb]
              rw [testBit_bitsToMask 10 _ ⟨j, hj⟩]
              dsimp only [b₀]
              have h01 : Nat.testBit m.val 0 = true :=
                hsat.1 e01 (by rw [ht0_pos]; simp)
              have h12 : Nat.testBit m.val 4 = true :=
                hsat.1 e12 (by rw [ht0_pos]; simp)
              have h02 : Nat.testBit m.val 1 = false :=
                hsat.2 e02 (by rw [ht0_neg]; simp)
              interval_cases j <;> simp [ord5TrFreeIdx, h01, h02, h12]
            · have h1 : (emb b₀).val < 2 ^ j :=
                lt_of_lt_of_le (emb b₀).isLt (Nat.pow_le_pow_right (by decide : 0 < 2)
                  (le_of_not_gt hj))
              have h2 : m.val < 2 ^ j :=
                lt_of_lt_of_le m.isLt (Nat.pow_le_pow_right (by decide : 0 < 2) (le_of_not_gt hj))
              rw [Nat.testBit_lt_two_pow h1, Nat.testBit_lt_two_pow h2]
          simp [map_mul, eval_ordTransAxiom, hnsat]
      have hchk := abs_subcube_sum_le_of_checkSubcubes24 7 ord5WTr
        (fun b ↦ ord5D24Fast (ord5TrMask (bitsToMask 7 b).val))
        ord5WTr_len (fun b ↦ ord5WTr_match (bitsToMask 7 b)) ord5WTr_check P' N'
      rw [hsum_int, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 24)]
      have hreal : |((∑ b : Fin 7 → Bool,
          if (∀ i ∈ P', b i = true) ∧ (∀ i ∈ N', b i = false) then
            ord5D24Fast (ord5TrMask (bitsToMask 7 b).val)
          else 0 : ℤ) : ℝ)| ≤ 24 := by
        exact_mod_cast hchk
      linarith
  have hW : ∀ W, IsWeakening (ordAxioms 5) W → |dualEval D W| ≤ 1 := by
    intro W hW
    rcases dualEval_ordWeakening_reduce (by omega) D hD_inv hW with ⟨r, hr⟩ | ⟨r, hr⟩
    · rw [hr]; exact hA0_bound r
    · rw [hr]
      have heq : (⟨⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩,
          by simp, by simp, true⟩ : OrdTransIndex 5) = t₀ := rfl
      rw [heq]; exact hTr_bound r
  have hd := proposition12_weak_duality D hW P
  linarith

/-! ### Headline Theorem 4 -/

/-- **Theorem 4 (upper bound)**: for all `n ≥ 3`, there exists a Nullstellensatz proof of `ORD_n`
with size and total coefficient size at most `2^n - n` (witnessed by a `{0, 1}`-coefficient unary
proof of exact size and unary size `2^n - n`). -/
theorem theorem4_ord_upper_bound {n : ℕ} (hn : 3 ≤ n) :
    ∃ P : NSProof (OrdVar n) (ordAxioms n),
      P.monomialSize ≤ 2 ^ n - n ∧ P.totalCoeffSize ≤ ((2 ^ n - n : ℕ) : ℝ) := by
  obtain ⟨U, hUsize, _, _, _, _⟩ := theorem32_ord_upper_bound hn
  refine ⟨U.toNSProof, U.monomialSize_toNSProof_le.trans_eq hUsize,
    U.totalCoeffSize_toNSProof_le.trans_eq (by exact_mod_cast hUsize)⟩

/-- **Theorem 4 (tightness for `n ≤ 5`)**: for all `1 ≤ n ≤ 5`, every Nullstellensatz proof of
`ORD_n` has total coefficient size at least `2^n - n`, matching the upper bound. -/
theorem theorem4_ord_tight_le_five {n : ℕ} (hn1 : 1 ≤ n) (hn5 : n ≤ 5)
    (P : NSProof (OrdVar n) (ordAxioms n)) :
    ((2 ^ n - n : ℕ) : ℝ) ≤ P.totalCoeffSize := by
  interval_cases n
  · simpa using ord_lower_bound_one P
  · simpa using ord_lower_bound_two P
  · simpa using ord_lower_bound_three P
  · simpa using ord_lower_bound_four P
  · simpa using ord_lower_bound_five P

/-- **Theorem 4 (combined statement)**: for all `n ≥ 3`, `ORD_n` admits a Nullstellensatz proof of
size and total coefficient size at most `2^n - n`, and for every `1 ≤ n ≤ 5` the minimum total
coefficient size is attained and equals `2^n - n` exactly. -/
theorem theorem4_ordering_principle :
    (∀ n : ℕ, 3 ≤ n →
      ∃ P : NSProof (OrdVar n) (ordAxioms n),
        P.monomialSize ≤ 2 ^ n - n ∧ P.totalCoeffSize ≤ ((2 ^ n - n : ℕ) : ℝ)) ∧
    (∀ n : ℕ, 1 ≤ n → n ≤ 5 →
      (∃ P : NSProof (OrdVar n) (ordAxioms n),
        P.monomialSize ≤ 2 ^ n - n ∧ P.totalCoeffSize = ((2 ^ n - n : ℕ) : ℝ)) ∧
      (∀ P : NSProof (OrdVar n) (ordAxioms n), ((2 ^ n - n : ℕ) : ℝ) ≤ P.totalCoeffSize)) := by
  refine ⟨fun _ hn ↦ theorem4_ord_upper_bound hn, fun n hn1 hn5 ↦ ?_⟩
  refine ⟨?_, fun P ↦ theorem4_ord_tight_le_five hn1 hn5 P⟩
  by_cases hn3 : 3 ≤ n
  · obtain ⟨P, hmon, htot⟩ := theorem4_ord_upper_bound hn3
    exact ⟨P, hmon, le_antisymm htot (theorem4_ord_tight_le_five hn1 hn5 P)⟩
  · interval_cases n
    · obtain ⟨U, _, hmon, htot⟩ := ord_upper_bound_one
      exact ⟨U.toNSProof, hmon,
        le_antisymm (by simpa using htot) (by simpa using ord_lower_bound_one U.toNSProof)⟩
    · obtain ⟨U, _, hmon, htot⟩ := ord_upper_bound_two
      exact ⟨U.toNSProof, hmon,
        le_antisymm (by simpa using htot) (by simpa using ord_lower_bound_two U.toNSProof)⟩

end Papers.lipics_icalp_2024_117
