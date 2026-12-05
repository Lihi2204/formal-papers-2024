module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. L. Semenov, S. F. Soprunov, "On a
   lattice of relational spaces (reducts) for the order of integers", arXiv:2411.18181,
   https://arxiv.org/abs/2411.18181. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_18181.SystemicDefs
public import Papers.arxiv_2411_18181.StrictOrderDefs

import all Papers.arxiv_2411_18181.SystemicDefs

/-!
# Systemic Automorphism Groups, Initiation, and Coset Decompositions

Develops vertical integer bijections, lifting and vertical-shift permutations on `ℚ ×ₗ ℤ`, the
characterizations of the discrete and order automorphism groups (Lemma `sys`), the Tychonoff
closedness and join-preservation properties of initiation, the two source discrepancies in
`sys(1)` and
`sys(2)`, unique vertical-shift cosets (Lemma `triv`), and the negative-element generation
criterion (Proposition `gr-sen`).

## Main declarations

- `strictMono_surjective_int_eq_add`, `strictAnti_surjective_int_eq_sub`: rigid classification
  of surjective order-preserving and order-reversing maps `ℤ → ℤ`.
- `liftPerm`, `vertShiftPerm`: lifting permutations from `ℚ` to `ℚ ×ₗ ℤ` and vertical shifts.
- `lemma1_sys_2_literal_counterexample`: counterexample refuting literal `main.tex:237, 250`.
- `lemma1_sys_2`, `lemma1_sys_3`, `lemma1_sys_4`, `lemma1_sys_5`: characterizations of
  `autNeighQZ`, `autCodir1QZ`, `autSuccQZ`, and `autOrder (ℚ ×ₗ ℤ)`.
- `isPointwiseClosed_initSubgroup`, `lemma1_sys_1_meet_counterexample`, `initSubgroup_sup`,
  `autOrder_rat_le_initSubgroup`, `lemma1_sys_1_repaired`: Tychonoff closedness, meet
  counterexample, and repaired properties of initiation.
- `lift_pos_and_neg_unique_coset`, `lemma2_triv`, `proposition3_gr_sen`: coset decomposition,
  determination by positive and negative initiated sets, and generation by one negative element.

## Source correspondence

- `main.tex:243-266`: Lemma `sys` (`lemma1_sys_2`..`lemma1_sys_5`, `lemma1_sys_1_repaired`).
- `main.tex:295-316`: Lemma `triv` (`lemma2_triv`) and Proposition `gr-sen`
  (`proposition3_gr_sen`).

## Formalization Notes

- `main.tex:237, 250`: `IsVerticalMap` alone does not force vertical monotonicity/antitonicity
  (`lemma1_sys_2_literal_counterexample`); repaired via `IsSystemic` (`lemma1_sys_2`).
- `main.tex:248`: initiation preserves order and joins on `[shiftSubgroup, systemicSubgroup]`,
  but does not preserve binary meets (`lemma1_sys_1_meet_counterexample`); repaired in
  `lemma1_sys_1_repaired`.
-/

public section

namespace Papers.arxiv_2411_18181

open FirstOrder FirstOrder.Language Set Filter Topology

/-! ### 1. Vertical Bijections `ℤ → ℤ`, Lifting, and Vertical Shifts -/

section VerticalBijections

/-- Any surjective strictly monotone map `ℤ → ℤ` is a translation `z ↦ z + f 0`. -/
theorem strictMono_surjective_int_eq_add {f : ℤ → ℤ} (hm : StrictMono f)
    (hs : Function.Surjective f) (z : ℤ) : f z = z + f 0 := by
  have hstep : ∀ k : ℤ, f (k + 1) = f k + 1 := fun k ↦ by
    have hlt : f k < f (k + 1) := hm (by omega)
    by_contra hne
    obtain ⟨w, hw⟩ := hs (f k + 1)
    have h1 : k < w := hm.lt_iff_lt.mp (by omega)
    have h2 : w < k + 1 := hm.lt_iff_lt.mp (by omega)
    omega
  induction z using Int.induction_on with
  | zero => simp
  | succ i ih => have := hstep (i : ℤ); omega
  | pred i ih =>
    have h := hstep (-↑i - 1); have h1 : -↑i - 1 + 1 = -(i : ℤ) := by omega
    rw [h1] at h; omega

/-- Any surjective strictly antitone map `ℤ → ℤ` is a reflection `z ↦ f 0 - z`. -/
theorem strictAnti_surjective_int_eq_sub {f : ℤ → ℤ} (ha : StrictAnti f)
    (hs : Function.Surjective f) (z : ℤ) : f z = f 0 - z := by
  let g : ℤ → ℤ := fun k ↦ -f k
  have hm : StrictMono g := fun a b hab ↦ Int.neg_lt_neg (ha hab)
  have hs' : Function.Surjective g := fun y ↦
    let ⟨w, hw⟩ := hs (-y); ⟨w, by dsimp only [g]; omega⟩
  have heq : g z = z + g 0 := strictMono_surjective_int_eq_add hm hs' z
  dsimp only [g] at heq; omega

/-- Lift a permutation `π : Equiv.Perm ℚ` and vertical sign choice `s : ℚ → Bool` to
`Equiv.Perm (ℚ ×ₗ ℤ)`. -/
def liftPerm (π : Equiv.Perm ℚ) (s : ℚ → Bool) : Equiv.Perm (ℚ ×ₗ ℤ) where
  toFun x := qzMk (π (qzFst x)) (if s (qzFst x) then qzSnd x else -qzSnd x)
  invFun y := qzMk (π⁻¹ (qzFst y)) (if s (π⁻¹ (qzFst y)) then qzSnd y else -qzSnd y)
  left_inv x := by
    dsimp only; rw [qzFst_qzMk, qzSnd_qzMk, Equiv.Perm.inv_def, π.symm_apply_apply]
    cases s (qzFst x) <;> simp
  right_inv y := by
    dsimp only; rw [qzFst_qzMk, qzSnd_qzMk, Equiv.Perm.inv_def, π.apply_symm_apply]
    cases s (π.symm (qzFst y)) <;> simp

/-- Evaluation formula for `liftPerm`. -/
@[simp] theorem liftPerm_apply (π : Equiv.Perm ℚ) (s : ℚ → Bool) (x : ℚ ×ₗ ℤ) :
    liftPerm π s x = qzMk (π (qzFst x)) (if s (qzFst x) then qzSnd x else -qzSnd x) := by
  rw [liftPerm]; rfl

/-- Evaluation of `liftPerm` on `qzMk a z`. -/
theorem liftPerm_qzMk (π : Equiv.Perm ℚ) (s : ℚ → Bool) (a : ℚ) (z : ℤ) :
    liftPerm π s (qzMk a z) = qzMk (π a) (if s a then z else -z) := by simp

/-- Inverse of `liftPerm π s`. -/
@[simp] theorem liftPerm_inv_apply (π : Equiv.Perm ℚ) (s : ℚ → Bool) (y : ℚ ×ₗ ℤ) :
    (liftPerm π s)⁻¹ y =
      qzMk (π⁻¹ (qzFst y)) (if s (π⁻¹ (qzFst y)) then qzSnd y else -qzSnd y) := by
  rw [Equiv.Perm.inv_def, liftPerm]; rfl

/-- Lifting the identity permutation with all-positive signs yields the identity. -/
@[simp] theorem liftPerm_one_true : liftPerm (1 : Equiv.Perm ℚ) (fun _ ↦ true) = 1 := by
  apply Equiv.Perm.ext; intro x; simp

/-- `liftPerm π s` is always systemic. -/
theorem liftPerm_isSystemic (π : Equiv.Perm ℚ) (s : ℚ → Bool) :
    IsSystemic (liftPerm π s) := fun a ↦ by
  refine ⟨π a, ?_, ?_⟩
  · ext y; constructor
    · rintro ⟨x, hx, rfl⟩; rw [mem_vertical_iff] at hx ⊢; simp [hx]
    · intro hy; rw [mem_vertical_iff] at hy
      refine ⟨qzMk a (if s a then qzSnd y else -qzSnd y), by simp, ?_⟩
      cases hs : s a <;> simp [hs, ← hy]
  · cases hs : s a
    · exact Or.inr fun _ _ hz ↦ by simp [hs, hz]
    · exact Or.inl fun _ _ hz ↦ by simp [hs, hz]

/-- `liftPerm π s` belongs to `systemicSubgroup`. -/
theorem liftPerm_mem_systemicSubgroup (π : Equiv.Perm ℚ) (s : ℚ → Bool) :
    liftPerm π s ∈ systemicSubgroup :=
  mem_systemicSubgroup_iff.mpr (liftPerm_isSystemic π s)

/-- The permutation initiated by `liftPerm π s` is `π`. -/
theorem initFun_liftPerm (π : Equiv.Perm ℚ) (s : ℚ → Bool) (a : ℚ) :
    initFun (liftPerm π s) a = π a := by simp [initFun_apply]

/-- `initHom` sends `liftPerm π s` back to `π`. -/
@[simp] theorem initHom_liftPerm (π : Equiv.Perm ℚ) (s : ℚ → Bool) :
    initHom ⟨liftPerm π s, liftPerm_mem_systemicSubgroup π s⟩ = π := by ext a; simp

/-- The positive lift `liftPerm π (fun _ ↦ true)` is positive. -/
theorem liftPerm_true_isPositive (π : Equiv.Perm ℚ) :
    IsPositive (liftPerm π (fun _ ↦ true)) :=
  ⟨liftPerm_isSystemic π (fun _ ↦ true), fun _ _ _ hz ↦ by simp [hz]⟩

/-- The positive lift `liftPerm π (fun _ ↦ true)` belongs to `positiveSubgroup`. -/
theorem liftPerm_true_mem_positiveSubgroup (π : Equiv.Perm ℚ) :
    liftPerm π (fun _ ↦ true) ∈ positiveSubgroup :=
  mem_positiveSubgroup_iff.mpr (liftPerm_true_isPositive π)

/-- The negative lift `liftPerm π (fun _ ↦ false)` is negative. -/
theorem liftPerm_false_isNegative (π : Equiv.Perm ℚ) :
    IsNegative (liftPerm π (fun _ ↦ false)) :=
  ⟨liftPerm_isSystemic π (fun _ ↦ false), fun _ _ _ hz ↦ by simp [hz]⟩

/-- The negative lift `liftPerm π (fun _ ↦ false)` belongs to `posOrNegSubgroup`. -/
theorem liftPerm_false_mem_posOrNegSubgroup (π : Equiv.Perm ℚ) :
    liftPerm π (fun _ ↦ false) ∈ posOrNegSubgroup :=
  mem_posOrNegSubgroup_iff.mpr (Or.inr (liftPerm_false_isNegative π))

/-- Positive lifts of order-preserving permutations of `ℚ` are shifts. -/
theorem liftPerm_true_mem_shiftSubgroup {π : Equiv.Perm ℚ} (hπ : π ∈ autOrder ℚ) :
    liftPerm π (fun _ ↦ true) ∈ shiftSubgroup :=
  mem_shiftSubgroup_iff.mpr ⟨liftPerm_true_isPositive π,
    fun a b hab ↦ by simp only [initFun_liftPerm]; exact mem_autOrder_iff.mp hπ a b hab⟩

/-- Vertical shift permutation adding `c (qzFst x)` on each vertical. -/
def vertShiftPerm (c : ℚ → ℤ) : Equiv.Perm (ℚ ×ₗ ℤ) where
  toFun x := qzMk (qzFst x) (qzSnd x + c (qzFst x))
  invFun y := qzMk (qzFst y) (qzSnd y - c (qzFst y))
  left_inv x := by simp
  right_inv y := by simp

/-- Evaluation formula for `vertShiftPerm`. -/
@[simp] theorem vertShiftPerm_apply (c : ℚ → ℤ) (x : ℚ ×ₗ ℤ) :
    vertShiftPerm c x = qzMk (qzFst x) (qzSnd x + c (qzFst x)) := by rw [vertShiftPerm]; rfl

/-- Evaluation of `vertShiftPerm` on `qzMk a z`. -/
theorem vertShiftPerm_qzMk (c : ℚ → ℤ) (a : ℚ) (z : ℤ) :
    vertShiftPerm c (qzMk a z) = qzMk a (z + c a) := by simp

/-- Vertical shift by `0` is the identity permutation. -/
@[simp] theorem vertShiftPerm_zero : vertShiftPerm 0 = 1 := by
  apply Equiv.Perm.ext; intro x; simp

/-- Composition of vertical shifts adds the vertical shift functions. -/
@[simp] theorem vertShiftPerm_add (c₁ c₂ : ℚ → ℤ) :
    vertShiftPerm (c₁ + c₂) = vertShiftPerm c₁ * vertShiftPerm c₂ := by
  apply Equiv.Perm.ext; intro x
  simp only [vertShiftPerm_apply, Equiv.Perm.mul_apply, qzFst_qzMk, qzSnd_qzMk,
    Pi.add_apply, qzMk_inj, true_and]
  omega

/-- Inverse of `vertShiftPerm c` is `vertShiftPerm (-c)`. -/
@[simp] theorem vertShiftPerm_inv (c : ℚ → ℤ) : (vertShiftPerm c)⁻¹ = vertShiftPerm (-c) := by
  apply Equiv.Perm.ext; intro x
  rw [Equiv.Perm.inv_def]; change (vertShiftPerm c).symm x = _; rw [vertShiftPerm]
  simp [sub_eq_add_neg]

/-- Injectivity of `vertShiftPerm`. -/
theorem vertShiftPerm_injective : Function.Injective vertShiftPerm := fun _ _ h ↦ by
  ext a; simpa using congrArg (fun g ↦ qzSnd (g (qzMk a 0))) h

/-- Every `vertShiftPerm c` is systemic. -/
theorem vertShiftPerm_isSystemic (c : ℚ → ℤ) : IsSystemic (vertShiftPerm c) := fun a ↦ by
  refine ⟨a, ?_, Or.inl fun _ _ hz ↦ by simp [hz]⟩
  ext y; constructor
  · rintro ⟨x, hx, rfl⟩; rw [mem_vertical_iff] at hx ⊢; simp [hx]
  · intro hy; rw [mem_vertical_iff] at hy
    exact ⟨qzMk a (qzSnd y - c a), by simp, by simp [← hy]⟩

/-- Every `vertShiftPerm c` belongs to `verticalShiftSubgroup`. -/
theorem vertShiftPerm_mem_verticalShiftSubgroup (c : ℚ → ℤ) :
    vertShiftPerm c ∈ verticalShiftSubgroup :=
  mem_verticalShiftSubgroup_iff.mpr
    ⟨⟨vertShiftPerm_isSystemic c, fun _ _ _ hz ↦ by simp [hz]⟩, fun _ ↦ by simp [initFun_apply]⟩

/-- Every `vertShiftPerm c` belongs to `shiftSubgroup`. -/
theorem vertShiftPerm_mem_shiftSubgroup (c : ℚ → ℤ) :
    vertShiftPerm c ∈ shiftSubgroup :=
  verticalShiftSubgroup_le_shiftSubgroup (vertShiftPerm_mem_verticalShiftSubgroup c)

end VerticalBijections

/-! ### 2. Structural Characterization of Systemic Permutations -/

section SystemicStructure

/-- A systemic permutation either translates or reflects integer coordinates on each vertical. -/
theorem isSystemic_vertical_eq_add_or_sub {g : Equiv.Perm (ℚ ×ₗ ℤ)} (hg : IsSystemic g)
    (a : ℚ) :
    (∀ z : ℤ, qzSnd (g (qzMk a z)) = z + qzSnd (g (qzMk a 0))) ∨
      (∀ z : ℤ, qzSnd (g (qzMk a z)) = qzSnd (g (qzMk a 0)) - z) := by
  obtain ⟨b, hb, hord⟩ := hg a
  have hfst : ∀ z : ℤ, qzFst (g (qzMk a z)) = b := fun z ↦
    mem_vertical_iff.mp (hb ▸ ⟨qzMk a z, by simp, rfl⟩)
  let f : ℤ → ℤ := fun z ↦ qzSnd (g (qzMk a z))
  have hsurj : Function.Surjective f := fun w ↦ by
    obtain ⟨x, hx, hgx⟩ := (hb.symm ▸ by simp : qzMk b w ∈ g '' vertical a)
    rw [mem_vertical_iff] at hx
    exact ⟨qzSnd x, by dsimp only [f]; rw [← hx, qzMk_eta, hgx, qzSnd_qzMk]⟩
  rcases hord with hp | hn
  · refine Or.inl (strictMono_surjective_int_eq_add (fun z₁ z₂ hz ↦ ?_) hsurj)
    have hlt := hp z₁ z₂ hz; rw [qz_lt_iff, hfst z₁, hfst z₂] at hlt
    exact hlt.elim (fun h ↦ absurd h (lt_irrefl _)) (fun ⟨_, h⟩ ↦ h)
  · refine Or.inr (strictAnti_surjective_int_eq_sub (fun z₁ z₂ hz ↦ ?_) hsurj)
    have hlt := hn z₁ z₂ hz; rw [qz_lt_iff, hfst z₂, hfst z₁] at hlt
    exact hlt.elim (fun h ↦ absurd h (lt_irrefl _)) (fun ⟨_, h⟩ ↦ h)

/-- Every positive permutation translates integer coordinates on each vertical. -/
theorem isPositive_vertical_eq_add {g : Equiv.Perm (ℚ ×ₗ ℤ)} (hg : IsPositive g) (a : ℚ)
    (z : ℤ) : qzSnd (g (qzMk a z)) = z + qzSnd (g (qzMk a 0)) := by
  rcases isSystemic_vertical_eq_add_or_sub hg.1 a with hadd | hsub
  · exact hadd z
  · have hlt := hg.2 a 0 1 (by omega)
    rw [qz_lt_iff, hg.1.isVerticalMap.qzFst_apply a 0, hg.1.isVerticalMap.qzFst_apply a 1,
      hsub 0, hsub 1] at hlt
    exact hlt.elim (fun h ↦ absurd h (lt_irrefl _)) (fun ⟨_, h⟩ ↦ by omega)

/-- Every negative permutation reflects integer coordinates on each vertical. -/
theorem isNegative_vertical_eq_sub {g : Equiv.Perm (ℚ ×ₗ ℤ)} (hg : IsNegative g) (a : ℚ)
    (z : ℤ) : qzSnd (g (qzMk a z)) = qzSnd (g (qzMk a 0)) - z := by
  rcases isSystemic_vertical_eq_add_or_sub hg.1 a with hadd | hsub
  · have hlt := hg.2 a 0 1 (by omega)
    rw [qz_lt_iff, hg.1.isVerticalMap.qzFst_apply a 1, hg.1.isVerticalMap.qzFst_apply a 0,
      hadd 0, hadd 1] at hlt
    exact hlt.elim (fun h ↦ absurd h (lt_irrefl _)) (fun ⟨_, h⟩ ↦ by omega)
  · exact hsub z

/-- No permutation is both positive and negative. -/
theorem isPositive_not_isNegative {g : Equiv.Perm (ℚ ×ₗ ℤ)} :
    ¬ (IsPositive g ∧ IsNegative g) := by
  rintro ⟨hp, hn⟩
  exact absurd ((hp.2 0 0 1 (by omega)).trans (hn.2 0 0 1 (by omega))) (lt_irrefl _)

end SystemicStructure

/-! ### 3. Neighborhood, 1-Codirection, Successor, Order, and Initiation -/

section LemmaSys

/-- Counterexample showing that `IsVerticalMap` alone does not force preservation of `neighQZSet`:
`Equiv.swap (qzMk 0 0) (qzMk 0 1)` maps every vertical to itself yet lies outside `autNeighQZ`. -/
theorem lemma1_sys_2_literal_counterexample :
    let g : Equiv.Perm (ℚ ×ₗ ℤ) := Equiv.swap (qzMk 0 0) (qzMk 0 1)
    IsVerticalMap g ∧ g ∉ autNeighQZ := by
  intro g
  refine ⟨fun a ↦ ⟨a, ?_⟩, fun hg ↦ ?_⟩
  · ext y
    have hmem : ∀ x : ℚ ×ₗ ℤ, qzFst (g x) = qzFst x := fun x ↦ by
      dsimp only [g]
      by_cases hx0 : x = qzMk 0 0; · subst hx0; simp
      · by_cases hx1 : x = qzMk 0 1; · subst hx1; simp
        · rw [Equiv.swap_apply_of_ne_of_ne hx0 hx1]
    constructor
    · rintro ⟨x, hx, rfl⟩; rw [mem_vertical_iff] at hx ⊢; rw [hmem x, hx]
    · intro hy; rw [mem_vertical_iff] at hy
      refine ⟨g y, ?_, Equiv.swap_apply_self (qzMk 0 0) (qzMk 0 1) y⟩
      rw [mem_vertical_iff, hmem y, hy]
  · have hlhs := ((mem_autNeighQZ_iff.mp hg) (qzMk 0 1) (qzMk 0 2)).mpr (by simp)
    have hg1 : g (qzMk 0 1) = qzMk 0 0 := Equiv.swap_apply_right _ _
    have hg2 : g (qzMk 0 2) = qzMk 0 2 := by apply Equiv.swap_apply_of_ne_of_ne <;> simp
    rw [hg1, hg2, qzSnd_qzMk, qzSnd_qzMk] at hlhs; omega

private lemma int_eq_add_of_step_abs_one {f : ℤ → ℤ} (hinj : Function.Injective f)
    (hstep : ∀ z : ℤ, f (z + 1) = f z + 1 ∨ f (z + 1) = f z - 1)
    (h01 : f 1 = f 0 + 1) (z : ℤ) : f z = z + f 0 := by
  have hall : ∀ k : ℤ, f (k + 1) = f k + 1 := by
    have hup : ∀ k : ℤ, f (k + 1) = f k + 1 → f ((k + 1) + 1) = f (k + 1) + 1 := fun k hk ↦
      (hstep (k + 1)).elim id fun h ↦ absurd (hinj (by omega : f ((k + 1) + 1) = f k)) (by omega)
    have hdn : ∀ k : ℤ, f (k + 1) = f k + 1 → f ((k - 1) + 1) = f (k - 1) + 1 := fun k hk ↦
      (hstep (k - 1)).elim id fun h ↦ by
        have h1 : k - 1 + 1 = k := by omega
        rw [h1] at h; exact absurd (hinj (by omega : f (k - 1) = f (k + 1))) (by omega)
    intro k
    induction k using Int.induction_on with
    | zero => simpa using h01
    | succ i ih => exact hup i ih
    | pred i ih => exact hdn (-i) ih
  induction z using Int.induction_on with
  | zero => simp
  | succ i ih => have := hall i; omega
  | pred i ih =>
    have h := hall (-↑i - 1); have h1 : (-↑i - 1 : ℤ) + 1 = -↑i := by omega
    rw [h1] at h; omega

private lemma autNeighQZ_vertical_step {h : Equiv.Perm (ℚ ×ₗ ℤ)} (hh : h ∈ autNeighQZ) (a : ℚ) :
    (∀ z : ℤ, qzFst (h (qzMk a z)) = initFun h a) ∧
      ((qzSnd (h (qzMk a 1)) = qzSnd (h (qzMk a 0)) + 1 →
        ∀ z : ℤ, qzSnd (h (qzMk a z)) = z + qzSnd (h (qzMk a 0))) ∧
      (qzSnd (h (qzMk a 1)) = qzSnd (h (qzMk a 0)) - 1 →
        ∀ z : ℤ, qzSnd (h (qzMk a z)) = qzSnd (h (qzMk a 0)) - z)) ∧
      (qzSnd (h (qzMk a 1)) = qzSnd (h (qzMk a 0)) + 1 ∨
        qzSnd (h (qzMk a 1)) = qzSnd (h (qzMk a 0)) - 1) := by
  have hadj : ∀ z : ℤ, qzFst (h (qzMk a z)) = qzFst (h (qzMk a (z + 1))) ∧
      Int.natAbs (qzSnd (h (qzMk a z)) - qzSnd (h (qzMk a (z + 1)))) = 1 := fun z ↦
    (mem_autNeighQZ_iff.mp hh (qzMk a z) (qzMk a (z + 1))).mpr (by simp)
  have hfst : ∀ z : ℤ, qzFst (h (qzMk a z)) = initFun h a := fun z ↦ by
    rw [initFun_apply]
    induction z using Int.induction_on with
    | zero => rfl
    | succ i ih => rw [← (hadj i).1, ih]
    | pred i ih =>
      have h1 := (hadj (-↑i - 1)).1; have h2 : (-↑i - 1 : ℤ) + 1 = -↑i := by omega
      rw [h2] at h1; rw [h1, ih]
  let f : ℤ → ℤ := fun z ↦ qzSnd (h (qzMk a z))
  have hinj : Function.Injective f := fun z₁ z₂ hz ↦ by
    have hEq : h (qzMk a z₁) = h (qzMk a z₂) := by
      rw [← qzMk_eta (h (qzMk a z₁)), ← qzMk_eta (h (qzMk a z₂)), hfst z₁, hfst z₂]
      exact congrArg (qzMk (initFun h a)) hz
    exact (qzMk_inj.mp (h.injective hEq)).2
  have hfstep : ∀ z : ℤ, f (z + 1) = f z + 1 ∨ f (z + 1) = f z - 1 := fun z ↦ by
    have := (hadj z).2; dsimp only [f]; omega
  have hneg : f 1 = f 0 - 1 → ∀ z : ℤ, f z = f 0 - z := fun h01 z ↦ by
    let f' : ℤ → ℤ := fun k ↦ -f k
    have hinj' : Function.Injective f' := fun x y hxy ↦ hinj (by dsimp only [f'] at hxy; omega)
    have hfstep' : ∀ k : ℤ, f' (k + 1) = f' k + 1 ∨ f' (k + 1) = f' k - 1 := fun k ↦ by
      rcases hfstep k with hk | hk <;> [right; left] <;> dsimp only [f'] <;> omega
    have heq := int_eq_add_of_step_abs_one hinj' hfstep' (by dsimp only [f']; omega) z
    dsimp only [f'] at heq; omega
  exact ⟨hfst, ⟨int_eq_add_of_step_abs_one hinj hfstep, hneg⟩, hfstep 0⟩

private lemma isSystemic_preserves_neigh {g : Equiv.Perm (ℚ ×ₗ ℤ)} (hg : IsSystemic g)
    {x y : ℚ ×ₗ ℤ} (h : qzFst x = qzFst y ∧ Int.natAbs (qzSnd x - qzSnd y) = 1) :
    qzFst (g x) = qzFst (g y) ∧ Int.natAbs (qzSnd (g x) - qzSnd (g y)) = 1 := by
  obtain ⟨hfst, habs⟩ := h; set a := qzFst x
  have hx : x = qzMk a (qzSnd x) := (qzMk_eta x).symm
  have hy : y = qzMk a (qzSnd y) := by rw [hfst, qzMk_eta]
  refine ⟨by rw [hx, hy, hg.isVerticalMap.qzFst_apply a, hg.isVerticalMap.qzFst_apply a], ?_⟩
  rw [hx, hy]
  rcases isSystemic_vertical_eq_add_or_sub hg a with hadd | hsub
  · rw [hadd (qzSnd x), hadd (qzSnd y)]
    have heq : qzSnd x + qzSnd (g (qzMk a 0)) - (qzSnd y + qzSnd (g (qzMk a 0))) =
        qzSnd x - qzSnd y := by omega
    rwa [heq]
  · rw [hsub (qzSnd x), hsub (qzSnd y)]
    have heq : qzSnd (g (qzMk a 0)) - qzSnd x - (qzSnd (g (qzMk a 0)) - qzSnd y) =
        -(qzSnd x - qzSnd y) := by omega
    rw [heq, Int.natAbs_neg]; exact habs

/-- The neighborhood automorphism group `autNeighQZ` equals `systemicSubgroup`. -/
theorem lemma1_sys_2 : autNeighQZ = systemicSubgroup := by
  refine le_antisymm ?_ ?_
  · intro g hg; rw [mem_systemicSubgroup_iff]; intro a
    have hstep := autNeighQZ_vertical_step hg a
    have hinv := autNeighQZ_vertical_step (autNeighQZ.inv_mem hg) (initFun g a)
    have hinv0 : initFun g⁻¹ (initFun g a) = a := by
      have h0 : g⁻¹ (qzMk (initFun g a) (qzSnd (g (qzMk a 0)))) = qzMk a 0 := by
        rw [← hstep.1 0, qzMk_eta, Equiv.Perm.inv_def, g.symm_apply_apply]
      have h1 := congrArg qzFst h0; rwa [hinv.1, qzFst_qzMk] at h1
    refine ⟨initFun g a, ?_, ?_⟩
    · ext y; constructor
      · rintro ⟨x, hx, rfl⟩; rw [mem_vertical_iff] at hx ⊢; rw [← qzMk_eta x, hx, hstep.1]
      · intro hy; rw [mem_vertical_iff] at hy
        exact ⟨g⁻¹ y, by rw [mem_vertical_iff, ← qzMk_eta y, hy, hinv.1, hinv0],
          g.apply_symm_apply y⟩
    · rcases hstep.2.2 with hp | hn
      · refine Or.inl fun z₁ z₂ hz ↦ ?_; rw [qz_lt_iff, hstep.1 z₁, hstep.1 z₂]
        exact Or.inr ⟨rfl, by rw [hstep.2.1.1 hp z₁, hstep.2.1.1 hp z₂]; omega⟩
      · refine Or.inr fun z₁ z₂ hz ↦ ?_; rw [qz_lt_iff, hstep.1 z₂, hstep.1 z₁]
        exact Or.inr ⟨rfl, by rw [hstep.2.1.2 hn z₁, hstep.2.1.2 hn z₂]; omega⟩
  · intro g hg; rw [mem_systemicSubgroup_iff] at hg; rw [mem_autNeighQZ_iff]; intro x y
    refine ⟨fun h ↦ ?_, isSystemic_preserves_neigh hg⟩
    have h' := isSystemic_preserves_neigh
      (mem_systemicSubgroup_iff.mp (systemicSubgroup.inv_mem hg)) h
    simpa using h'

/-- The `1`-codirection automorphism group `autCodir1QZ` equals `posOrNegSubgroup`. -/
theorem lemma1_sys_3 : autCodir1QZ = posOrNegSubgroup := by
  refine le_antisymm ?_ ?_
  · intro g hg
    have hsys : IsSystemic g := mem_systemicSubgroup_iff.mp (lemma1_sys_2 ▸ by
      rw [mem_autNeighQZ_iff]; intro x y
      simpa [mem_codirQZSet_iff] using (mem_autCodir1QZ_iff.mp hg) x y x y)
    have hdiff_eq : ∀ a : ℚ, qzSnd (g (qzMk a 0)) - qzSnd (g (qzMk a 1)) =
        qzSnd (g (qzMk 0 0)) - qzSnd (g (qzMk 0 1)) := fun a ↦ by
      have hlhs := ((mem_autCodir1QZ_iff.mp hg)
        (qzMk 0 0) (qzMk 0 1) (qzMk a 0) (qzMk a 1)).mpr (by simp [mem_codirQZSet_iff])
      simp only [mem_codirQZSet_iff, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val] at hlhs
      exact hlhs.2.2.1.symm
    rw [mem_posOrNegSubgroup_iff]
    rcases isSystemic_vertical_eq_add_or_sub hsys 0 with h0p | h0n
    · refine Or.inl ⟨hsys, fun a z₁ z₂ hz ↦ ?_⟩
      have hd := hdiff_eq a; rw [h0p 0, h0p 1] at hd
      rcases isSystemic_vertical_eq_add_or_sub hsys a with hap | han
      · rw [qz_lt_iff, hsys.isVerticalMap.qzFst_apply a, hsys.isVerticalMap.qzFst_apply a]
        exact Or.inr ⟨rfl, by rw [hap z₁, hap z₂]; omega⟩
      · rw [han 0, han 1] at hd; omega
    · refine Or.inr ⟨hsys, fun a z₁ z₂ hz ↦ ?_⟩
      have hd := hdiff_eq a; rw [h0n 0, h0n 1] at hd
      rcases isSystemic_vertical_eq_add_or_sub hsys a with hap | han
      · rw [hap 0, hap 1] at hd; omega
      · rw [qz_lt_iff, hsys.isVerticalMap.qzFst_apply a, hsys.isVerticalMap.qzFst_apply a]
        exact Or.inr ⟨rfl, by rw [han z₁, han z₂]; omega⟩
  · intro g hg; rw [mem_autCodir1QZ_iff]
    have hfwd : ∀ {h : Equiv.Perm (ℚ ×ₗ ℤ)}, h ∈ posOrNegSubgroup →
        ∀ x y z t : ℚ ×ₗ ℤ, ![x, y, z, t] ∈ codirQZSet 1 →
          ![h x, h y, h z, h t] ∈ codirQZSet 1 := by
      intro h hh x y z t hxyzt
      simp only [mem_codirQZSet_iff, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val] at hxyzt ⊢
      rcases hxyzt with ⟨hxyf, hztf, hdiff, habs⟩
      have hx : x = qzMk (qzFst x) (qzSnd x) := (qzMk_eta x).symm
      have hy : y = qzMk (qzFst x) (qzSnd y) := by rw [hxyf, qzMk_eta]
      have hz : z = qzMk (qzFst z) (qzSnd z) := (qzMk_eta z).symm
      have ht : t = qzMk (qzFst z) (qzSnd t) := by rw [hztf, qzMk_eta]
      have hlin : ∃ (hsys : IsSystemic h) (s : ℤ), (s = 1 ∨ s = -1) ∧
          ∀ a w, qzSnd (h (qzMk a w)) = s * w + qzSnd (h (qzMk a 0)) := by
        rcases mem_posOrNegSubgroup_iff.mp hh with hp | hn
        · exact ⟨hp.1, 1, Or.inl rfl, fun a w ↦ by rw [isPositive_vertical_eq_add hp]; omega⟩
        · exact ⟨hn.1, -1, Or.inr rfl, fun a w ↦ by rw [isNegative_vertical_eq_sub hn]; omega⟩
      obtain ⟨hsys, s, hs, hform⟩ := hlin
      refine ⟨by rw [hx, hy, hsys.isVerticalMap.qzFst_apply, hsys.isVerticalMap.qzFst_apply],
        by rw [hz, ht, hsys.isVerticalMap.qzFst_apply, hsys.isVerticalMap.qzFst_apply], ?_, ?_⟩
      · rw [hx, hy, hz, ht, hform (qzFst x) (qzSnd x), hform (qzFst x) (qzSnd y),
          hform (qzFst z) (qzSnd z), hform (qzFst z) (qzSnd t)]
        rcases hs with rfl | rfl <;> omega
      · rw [hx, hy, hform (qzFst x) (qzSnd x), hform (qzFst x) (qzSnd y)]
        rcases hs with rfl | rfl
        · have heq : 1 * qzSnd x + qzSnd (h (qzMk (qzFst x) 0)) -
              (1 * qzSnd y + qzSnd (h (qzMk (qzFst x) 0))) = qzSnd x - qzSnd y := by omega
          rwa [heq]
        · have heq : -1 * qzSnd x + qzSnd (h (qzMk (qzFst x) 0)) -
              (-1 * qzSnd y + qzSnd (h (qzMk (qzFst x) 0))) = -(qzSnd x - qzSnd y) := by omega
          rw [heq, Int.natAbs_neg]; exact habs
    intro x y z t
    refine ⟨fun h ↦ ?_, hfwd hg x y z t⟩
    have h' := hfwd (posOrNegSubgroup.inv_mem hg) (g x) (g y) (g z) (g t) h
    simpa using h'

/-- The successor automorphism group `autSuccQZ` equals `positiveSubgroup`. -/
theorem lemma1_sys_4 : autSuccQZ = positiveSubgroup := by
  refine le_antisymm ?_ ?_
  · intro g hg
    have hsys : IsSystemic g := mem_systemicSubgroup_iff.mp (lemma1_sys_2 ▸ by
      have hna : ∀ u v : ℤ, Int.natAbs (u - v) = 1 ↔ v = u + 1 ∨ u = v + 1 := fun u v ↦ by omega
      rw [mem_autNeighQZ_iff]; intro x y
      rw [hna, hna, and_or_left, and_or_left, mem_autSuccQZ_iff.mp hg x y,
        eq_comm (a := qzFst (g x)), eq_comm (a := qzFst x), mem_autSuccQZ_iff.mp hg y x])
    refine mem_positiveSubgroup_iff.mpr ⟨hsys, fun a z₁ z₂ hz ↦ ?_⟩
    have hsucc := (mem_autSuccQZ_iff.mp hg (qzMk a 0) (qzMk a 1)).mpr (by simp)
    rcases isSystemic_vertical_eq_add_or_sub hsys a with hap | han
    · rw [qz_lt_iff, hsys.isVerticalMap.qzFst_apply a, hsys.isVerticalMap.qzFst_apply a]
      exact Or.inr ⟨rfl, by rw [hap z₁, hap z₂]; omega⟩
    · rw [han 0, han 1] at hsucc; omega
  · intro g hg; have hp := mem_positiveSubgroup_iff.mp hg; rw [mem_autSuccQZ_iff]
    have hfwd : ∀ {h : Equiv.Perm (ℚ ×ₗ ℤ)}, IsPositive h → ∀ x y : ℚ ×ₗ ℤ,
        (qzFst x = qzFst y ∧ qzSnd y = qzSnd x + 1) →
          (qzFst (h x) = qzFst (h y) ∧ qzSnd (h y) = qzSnd (h x) + 1) := by
      intro h hh x y ⟨hfst, hsnd⟩
      have hx : x = qzMk (qzFst x) (qzSnd x) := (qzMk_eta x).symm
      have hy : y = qzMk (qzFst x) (qzSnd y) := by rw [hfst, qzMk_eta]
      refine ⟨by rw [hx, hy, hh.1.isVerticalMap.qzFst_apply, hh.1.isVerticalMap.qzFst_apply], ?_⟩
      rw [hx, hy, isPositive_vertical_eq_add hh (qzFst x) (qzSnd x),
        isPositive_vertical_eq_add hh (qzFst x) (qzSnd y)]
      omega
    intro x y; refine ⟨fun h ↦ ?_, hfwd hp x y⟩
    have h' := hfwd (mem_positiveSubgroup_iff.mp (positiveSubgroup.inv_mem hg)) (g x) (g y) h
    simpa using h'

/-- The order automorphism group `autOrder (ℚ ×ₗ ℤ)` equals `shiftSubgroup`. -/
theorem lemma1_sys_5 : autOrder (ℚ ×ₗ ℤ) = shiftSubgroup := by
  refine le_antisymm ?_ ?_
  · intro g hg
    have hm : StrictMono g := mem_autOrder_iff.mp hg
    have hminv : StrictMono ⇑g⁻¹ := mem_autOrder_iff.mp ((autOrder (ℚ ×ₗ ℤ)).inv_mem hg)
    have hsucc : g ∈ autSuccQZ := by
      rw [mem_autSuccQZ_iff]; intro x y
      have hiff_x : ∀ u v : ℚ ×ₗ ℤ, (qzFst u = qzFst v ∧ qzSnd v = qzSnd u + 1) ↔
          (u < v ∧ ¬ ∃ w : ℚ ×ₗ ℤ, u < w ∧ w < v) := fun u v ↦ by
        simpa [mem_succQZSet_iff, realize_succFormula] using succQZSet_iff_succFormula ![u, v]
      rw [hiff_x (g x) (g y), hiff_x x y]
      refine ⟨fun ⟨hlt, hno⟩ ↦ ?_, fun ⟨hlt, hno⟩ ↦ ?_⟩
      · exact ⟨hm.lt_iff_lt.mp hlt, fun ⟨w, hw1, hw2⟩ ↦ hno ⟨g w, hm hw1, hm hw2⟩⟩
      · exact ⟨hm hlt, fun ⟨w, hw1, hw2⟩ ↦
          hno ⟨g⁻¹ w, by simpa using hminv hw1, by simpa using hminv hw2⟩⟩
    have hp : IsPositive g := mem_positiveSubgroup_iff.mp (lemma1_sys_4 ▸ hsucc)
    refine mem_shiftSubgroup_iff.mpr ⟨hp, fun a b hab ↦ ?_⟩
    have hlt : g (qzMk a 0) < g (qzMk b 0) := hm (qzMk_lt_iff.mpr (Or.inl hab))
    rw [qz_lt_iff, ← initFun_apply g a, ← initFun_apply g b] at hlt
    rcases hlt with hltq | ⟨heq, _⟩
    · exact hltq
    · have hp_inv : IsPositive g⁻¹ :=
        mem_positiveSubgroup_iff.mp (positiveSubgroup.inv_mem (lemma1_sys_4 ▸ hsucc))
      have ha : qzFst (g⁻¹ (g (qzMk a 0))) = initFun g⁻¹ (initFun g a) := by
        rw [← qzMk_eta (g (qzMk a 0)), ← initFun_apply g a, hp_inv.1.isVerticalMap.qzFst_apply]
      have hb : qzFst (g⁻¹ (g (qzMk b 0))) = initFun g⁻¹ (initFun g b) := by
        rw [← qzMk_eta (g (qzMk b 0)), ← initFun_apply g b, hp_inv.1.isVerticalMap.qzFst_apply]
      rw [Equiv.Perm.inv_def, g.symm_apply_apply, qzFst_qzMk] at ha hb
      rw [ha, hb, heq] at hab; exact absurd hab (lt_irrefl _)
  · intro g hg; obtain ⟨hp, hsm⟩ := mem_shiftSubgroup_iff.mp hg; rw [mem_autOrder_iff]
    intro x y hxy; rw [qz_lt_iff] at hxy
    rcases hxy with hltq | ⟨heq, hltz⟩
    · rw [qz_lt_iff, ← qzMk_eta x, ← qzMk_eta y, hp.1.isVerticalMap.qzFst_apply,
        hp.1.isVerticalMap.qzFst_apply, qzMk_eta, qzMk_eta]
      exact Or.inl (hsm hltq)
    · rw [← qzMk_eta x, ← qzMk_eta y, heq]; exact hp.2 (qzFst y) (qzSnd x) (qzSnd y) hltz

/-- Initiation maps pointwise-closed subgroups in `[shiftSubgroup, systemicSubgroup]` to
pointwise-closed subgroups of `Equiv.Perm ℚ`. -/
theorem isPointwiseClosed_initSubgroup {H : Subgroup (Equiv.Perm (ℚ ×ₗ ℤ))}
    (hshift : shiftSubgroup ≤ H) (hsys : H ≤ systemicSubgroup)
    (hclosed : IsPointwiseClosed H) : IsPointwiseClosed (initSubgroup H) := by
  classical
  rw [isPointwiseClosed_iff_forall_finset]; intro π hπ
  let C : Finset ℚ → Set (ℚ → Bool) := fun F ↦
    { s | ∃ g ∈ H, ∀ a ∈ F, ∀ z : ℤ, g (qzMk a z) = qzMk (π a) (if s a then z else -z) }
  have hnonempty : ∀ F : Finset ℚ, (C F).Nonempty := fun F ↦ by
    obtain ⟨τ, hτ, hEq⟩ := hπ F
    obtain ⟨g₀, hg₀H, rfl⟩ := mem_initSubgroup_iff.mp hτ
    have hg₀_sys : IsSystemic g₀.1 := mem_systemicSubgroup_iff.mp g₀.2
    let s : ℚ → Bool := fun a ↦ decide (qzSnd (g₀.1 (qzMk a 0)) < qzSnd (g₀.1 (qzMk a 1)))
    let v : ℚ → ℤ := fun b ↦ -qzSnd (g₀.1 (qzMk (π⁻¹ b) 0))
    refine ⟨s, vertShiftPerm v * g₀.1,
      H.mul_mem (hshift (vertShiftPerm_mem_shiftSubgroup v)) hg₀H, fun a ha z ↦ ?_⟩
    have ha_init : initFun g₀.1 a = π a := by simpa [initHom_apply] using hEq ha
    have hfst : qzFst (g₀.1 (qzMk a z)) = π a := by
      rw [hg₀_sys.isVerticalMap.qzFst_apply, ha_init]
    have hv : v (π a) = -qzSnd (g₀.1 (qzMk a 0)) := by simp [v]
    change vertShiftPerm v (g₀.1 (qzMk a z)) = _; rw [vertShiftPerm_apply, hfst]
    rcases isSystemic_vertical_eq_add_or_sub hg₀_sys a with hadd | hsub
    · have hs : s a = true := by simp only [s, decide_eq_true_eq]; rw [hadd 1]; omega
      simp [hs, hadd z, hv]
    · have hs : s a = false := by simp only [s, decide_eq_false_iff_not]; rw [hsub 1]; omega
      simp [hs, hsub z, hv, sub_eq_add_neg, add_comm]
  have hclosed_C : ∀ F : Finset ℚ, IsClosed (C F) := fun F ↦ by
    let res : (ℚ → Bool) → (F → Bool) := fun s a ↦ s a.1
    let S : Set (F → Bool) :=
      { t | ∃ g ∈ H, ∀ a : F, ∀ z : ℤ, g (qzMk a.1 z) = qzMk (π a.1) (if t a then z else -z) }
    have hpre : C F = res ⁻¹' S := by ext s; simp [C, S, res, Subtype.forall]
    rw [hpre]
    exact (isClosed_discrete S).preimage (continuous_pi fun a ↦ continuous_apply a.1)
  have hdir : Directed (· ⊇ ·) C := fun F₁ F₂ ↦ ⟨F₁ ∪ F₂,
    fun s ⟨g, hgH, hg⟩ ↦ ⟨g, hgH, fun a ha ↦ hg a (Finset.mem_union_left F₂ ha)⟩,
    fun s ⟨g, hgH, hg⟩ ↦ ⟨g, hgH, fun a ha ↦ hg a (Finset.mem_union_right F₁ ha)⟩⟩
  obtain ⟨s, hs⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
    C hdir hnonempty (fun F ↦ (hclosed_C F).isCompact) hclosed_C
  have hmemH : liftPerm π s ∈ H := by
    apply (isPointwiseClosed_iff_forall_finset.mp hclosed); intro K
    obtain ⟨g, hgH, hgEq⟩ := Set.mem_iInter.mp hs (K.image qzFst)
    refine ⟨g, hgH, fun x hx ↦ ?_⟩
    have hEq := hgEq (qzFst x) (Finset.mem_image_of_mem qzFst hx) (qzSnd x)
    rwa [qzMk_eta, ← liftPerm_apply π s x] at hEq
  exact mem_initSubgroup_iff.mpr ⟨⟨liftPerm π s, hsys hmemH⟩, hmemH, initHom_liftPerm π s⟩

/-- `shiftSubgroup` is contained in `autS (ℚ ×ₗ ℤ)`. -/
theorem shiftSubgroup_le_autS_qz : shiftSubgroup ≤ autS (ℚ ×ₗ ℤ) := fun _ hg ↦ by
  have hm : StrictMono _ := mem_autOrder_iff.mp (lemma1_sys_5 ▸ hg)
  rw [mem_autS_iff]; intro a b c d; simp only [sepRel_iff, betweenRel_iff, hm.lt_iff_lt]

/-- `autS (ℚ ×ₗ ℤ)` is contained in `systemicSubgroup`. -/
theorem autS_qz_le_systemicSubgroup : autS (ℚ ×ₗ ℤ) ≤ systemicSubgroup := by
  have hchar : ∀ x y : ℚ ×ₗ ℤ, (qzFst x = qzFst y ∧ Int.natAbs (qzSnd x - qzSnd y) = 1) ↔
      (x ≠ y ∧ ∀ z w : ℚ ×ₗ ℤ, ¬ sepRel x z y w) := fun x y ↦ by
    constructor
    · rintro ⟨hfst, habs⟩
      refine ⟨fun hxy ↦ by subst hxy; simp at habs, fun z w hs ↦ ?_⟩
      simp only [sepRel_iff, betweenRel_iff] at hs
      rcases hs.1 with (⟨hx, hy⟩ | ⟨hy, hx⟩) | (⟨hx, hy⟩ | ⟨hy, hx⟩) <;>
        rw [qz_lt_iff] at hx hy <;>
        rcases hx with hx1 | ⟨hx1, hx2⟩ <;> rcases hy with hy1 | ⟨hy1, hy2⟩
      all_goals
        try (exact absurd (hx1.trans hy1) (hfst ▸ lt_irrefl _))
        try (exact absurd hx1 (hfst ▸ hy1 ▸ lt_irrefl _))
        try (exact absurd hy1 (hfst ▸ hx1 ▸ lt_irrefl _))
        try (exact absurd (hy1.trans hx1) (hfst ▸ lt_irrefl _))
      all_goals omega
    · rintro ⟨hne, hno⟩
      have hgap : ∀ u v : ℚ ×ₗ ℤ, u < v →
          ¬ (qzFst u = qzFst v ∧ Int.natAbs (qzSnd u - qzSnd v) = 1) →
          ∃ z w : ℚ ×ₗ ℤ, sepRel u z v w := fun u v huv hbad ↦ by
        let z := qzMk (qzFst u) (qzSnd u + 1); let w := qzMk (qzFst v + 1) 0
        have h1 : u < z := qz_lt_iff.mpr (Or.inr ⟨by simp [z], by simp [z]⟩)
        have h3 : v < w := qz_lt_iff.mpr (Or.inl (by simp [w]))
        have h2 : z < v := by
          rw [qz_lt_iff] at huv
          rcases huv with hfq | ⟨hfq, _⟩
          · exact qz_lt_iff.mpr (Or.inl (by simp [z, hfq]))
          · have hgt : qzSnd u + 1 < qzSnd v := by by_contra hle; exact hbad ⟨hfq, by omega⟩
            exact qz_lt_iff.mpr (Or.inr ⟨by simp [z, hfq], by simp [z, hgt]⟩)
        exact ⟨z, w, sepRel_iff.mpr ⟨Or.inl (betweenRel_iff.mpr (Or.inl ⟨h1, h2⟩)),
          Or.inr (betweenRel_iff.mpr (Or.inl ⟨h2, h3⟩))⟩⟩
      by_contra hbad
      rcases lt_trichotomy x y with hxy | rfl | hyx
      · obtain ⟨z, w, hzw⟩ := hgap x y hxy hbad; exact hno z w hzw
      · exact hne rfl
      · have hbad' : ¬ (qzFst y = qzFst x ∧ Int.natAbs (qzSnd y - qzSnd x) = 1) := by
          rintro ⟨hf, ha⟩; exact hbad ⟨hf.symm, by omega⟩
        obtain ⟨z, w, hzw⟩ := hgap y x hyx hbad'
        rw [sepRel_iff, betweenRel_comm (a := y) (c := x), betweenRel_comm (a := y) (c := x),
          or_comm (a := betweenRel z y w)] at hzw
        exact hno z w (sepRel_iff.mpr hzw)
  intro g hg; rw [← lemma1_sys_2, mem_autNeighQZ_iff]; intro x y
  rw [hchar (g x) (g y), hchar x y]
  have hs : ∀ z w : ℚ ×ₗ ℤ, sepRel (g x) z (g y) w ↔ sepRel x (g⁻¹ z) y (g⁻¹ w) := fun z w ↦ by
    simpa using (mem_autS_iff.mp hg) x (g⁻¹ z) y (g⁻¹ w)
  exact ⟨fun ⟨hne, hno⟩ ↦ ⟨fun h ↦ hne (congrArg g h),
      fun z w ↦ by rw [← (mem_autS_iff.mp hg) x z y w]; exact hno (g z) (g w)⟩,
    fun ⟨hne, hno⟩ ↦ ⟨fun h ↦ hne (g.injective h),
      fun z w ↦ by rw [hs z w]; exact hno (g⁻¹ z) (g⁻¹ w)⟩⟩

/-- Initiation fails to preserve binary meets of pointwise-closed subgroups in
`[shiftSubgroup, systemicSubgroup]` (`autSuccQZ` and `autS (ℚ ×ₗ ℤ)`). -/
theorem lemma1_sys_1_meet_counterexample :
    initSubgroup (autSuccQZ ⊓ autS (ℚ ×ₗ ℤ)) ≠
      initSubgroup autSuccQZ ⊓ initSubgroup (autS (ℚ ×ₗ ℤ)) := by
  intro heq; let r : Equiv.Perm ℚ := Equiv.neg ℚ
  have hr_succ : r ∈ initSubgroup autSuccQZ := mem_initSubgroup_iff.mpr
    ⟨⟨liftPerm r (fun _ ↦ true), liftPerm_mem_systemicSubgroup r _⟩,
      lemma1_sys_4 ▸ liftPerm_true_mem_positiveSubgroup r, initHom_liftPerm r _⟩
  have hr_S : r ∈ initSubgroup (autS (ℚ ×ₗ ℤ)) := by
    let g₂ := liftPerm r (fun _ ↦ false)
    have hanti : StrictAnti g₂ := fun x y hxy ↦ by
      rw [qz_lt_iff] at hxy ⊢
      rcases hxy with hfq | ⟨hfq, hsz⟩
      · exact Or.inl (by simp [g₂, r, hfq])
      · exact Or.inr ⟨by simp [g₂, r, hfq], by simp [g₂, hfq, hsz]⟩
    have hbet : ∀ u v w : ℚ ×ₗ ℤ, betweenRel (g₂ u) (g₂ v) (g₂ w) ↔ betweenRel u v w :=
      fun u v w ↦ by
        simp only [betweenRel_iff, hanti.lt_iff_gt]; exact or_comm.trans (by simp [and_comm])
    exact mem_initSubgroup_iff.mpr ⟨⟨g₂, liftPerm_mem_systemicSubgroup r _⟩,
      mem_autS_iff.mpr fun a b c d ↦ by simp only [sepRel_iff, hbet], initHom_liftPerm r _⟩
  have hr_meet : r ∈ initSubgroup autSuccQZ ⊓ initSubgroup (autS (ℚ ×ₗ ℤ)) := ⟨hr_succ, hr_S⟩
  rw [← heq, mem_initSubgroup_iff] at hr_meet
  obtain ⟨g, ⟨hg_succ, hg_S⟩, hinit⟩ := hr_meet
  have hg_sys : IsSystemic g.1 := mem_systemicSubgroup_iff.mp g.2
  have hsucc01 := (mem_autSuccQZ_iff.mp hg_succ (qzMk 0 0) (qzMk 0 1)).mpr (by simp)
  have hlt0 : g.1 (qzMk 0 0) < g.1 (qzMk 0 1) := qz_lt_iff.mpr (Or.inr ⟨hsucc01.1, by omega⟩)
  have hf : ∀ a : ℚ, qzFst (g.1 (qzMk a 0)) = -a := fun a ↦ by
    rw [hg_sys.isVerticalMap.qzFst_apply, ← initHom_apply, hinit]; rfl
  have h1 : g.1 (qzMk 1 0) < g.1 (qzMk 0 0) :=
    qz_lt_iff.mpr (Or.inl (by rw [hf 1, hf 0]; norm_num))
  have h2 : g.1 (qzMk 2 0) < g.1 (qzMk 1 0) :=
    qz_lt_iff.mpr (Or.inl (by rw [hf 2, hf 1]; norm_num))
  have hsep_in : sepRel (qzMk 0 0) (qzMk 0 1) (qzMk 1 0) (qzMk 2 0) :=
    sepRel_iff.mpr ⟨Or.inl (betweenRel_iff.mpr (Or.inl
        ⟨qzMk_lt_iff.mpr (Or.inr ⟨rfl, by omega⟩), qzMk_lt_iff.mpr (Or.inl (by norm_num))⟩)),
      Or.inr (betweenRel_iff.mpr (Or.inl
        ⟨qzMk_lt_iff.mpr (Or.inl (by norm_num)), qzMk_lt_iff.mpr (Or.inl (by norm_num))⟩))⟩
  have hsep_out :=
    ((mem_autS_iff.mp hg_S) (qzMk 0 0) (qzMk 0 1) (qzMk 1 0) (qzMk 2 0)).mpr hsep_in
  simp only [sepRel_iff, betweenRel_iff] at hsep_out
  rcases hsep_out.1 with (⟨_, hbad⟩ | ⟨_, hbad⟩) | (⟨hbad, _⟩ | ⟨hbad, _⟩)
  · exact absurd (h1.trans (hlt0.trans hbad)) (lt_irrefl _)
  · exact absurd (hlt0.trans hbad) (lt_irrefl _)
  · exact absurd ((h2.trans h1).trans hbad) (lt_irrefl _)
  · exact absurd (h2.trans hbad) (lt_irrefl _)

/-- Initiation preserves binary joins of subgroups of `systemicSubgroup`. -/
theorem initSubgroup_sup {H₁ H₂ : Subgroup (Equiv.Perm (ℚ ×ₗ ℤ))}
    (h₁ : H₁ ≤ systemicSubgroup) (h₂ : H₂ ≤ systemicSubgroup) :
    initSubgroup (H₁ ⊔ H₂) = initSubgroup H₁ ⊔ initSubgroup H₂ := by
  refine le_antisymm ?_ (sup_le (initSubgroup_mono le_sup_left) (initSubgroup_mono le_sup_right))
  let S : Subgroup (Equiv.Perm (ℚ ×ₗ ℤ)) :=
    ((initSubgroup H₁ ⊔ initSubgroup H₂).comap initHom).map systemicSubgroup.subtype
  have hS : H₁ ⊔ H₂ ≤ S := sup_le
    (fun x hx ↦ Subgroup.mem_map.mpr ⟨⟨x, h₁ hx⟩, Subgroup.mem_comap.mpr
      (le_sup_left (a := initSubgroup H₁)
        (mem_initSubgroup_iff.mpr ⟨⟨x, h₁ hx⟩, hx, rfl⟩)), rfl⟩)
    (fun x hx ↦ Subgroup.mem_map.mpr ⟨⟨x, h₂ hx⟩, Subgroup.mem_comap.mpr
      (le_sup_right (b := initSubgroup H₂)
        (mem_initSubgroup_iff.mpr ⟨⟨x, h₂ hx⟩, hx, rfl⟩)), rfl⟩)
  intro π hπ
  obtain ⟨g, hg, rfl⟩ := mem_initSubgroup_iff.mp hπ
  obtain ⟨g', hg', hEq⟩ := Subgroup.mem_map.mp (hS hg)
  rw [← Subtype.ext hEq]; exact Subgroup.mem_comap.mp hg'

/-- Initiation commutes with `pointwiseClosure` on subgroups in
`[shiftSubgroup, systemicSubgroup]`. -/
theorem initSubgroup_pointwiseClosure {H : Subgroup (Equiv.Perm (ℚ ×ₗ ℤ))}
    (hshift : shiftSubgroup ≤ H) (hsys : H ≤ systemicSubgroup) :
    initSubgroup (pointwiseClosure H) = pointwiseClosure (initSubgroup H) := by
  have hcl_sys : pointwiseClosure H ≤ systemicSubgroup :=
    pointwiseClosure_le hsys (lemma1_sys_2 ▸ isPointwiseClosed_autNeighQZ)
  refine le_antisymm ?_ ?_
  · intro π hπ; obtain ⟨g, hgcl, rfl⟩ := mem_initSubgroup_iff.mp hπ
    rw [mem_pointwiseClosure_iff]; intro F
    obtain ⟨h, hhH, hEq⟩ := mem_pointwiseClosure_iff.mp hgcl (F.image (fun a ↦ qzMk a 0))
    refine ⟨initHom ⟨h, hsys hhH⟩,
      mem_initSubgroup_iff.mpr ⟨⟨h, hsys hhH⟩, hhH, rfl⟩, fun a ha ↦ ?_⟩
    simp only [initHom_apply, initFun_apply]; rw [hEq (Finset.mem_image_of_mem _ ha)]
  · exact pointwiseClosure_le (initSubgroup_mono (le_pointwiseClosure H))
      (isPointwiseClosed_initSubgroup (hshift.trans (le_pointwiseClosure H)) hcl_sys
        (isPointwiseClosed_pointwiseClosure H))

/-- Initiation preserves closed joins on `[shiftSubgroup, systemicSubgroup]`. -/
theorem initSubgroup_pointwiseClosure_sup {H₁ H₂ : Subgroup (Equiv.Perm (ℚ ×ₗ ℤ))}
    (hs₁ : shiftSubgroup ≤ H₁) (h₁ : H₁ ≤ systemicSubgroup) (h₂ : H₂ ≤ systemicSubgroup) :
    initSubgroup (pointwiseClosure (H₁ ⊔ H₂)) =
      pointwiseClosure (initSubgroup H₁ ⊔ initSubgroup H₂) := by
  rw [initSubgroup_pointwiseClosure (hs₁.trans le_sup_left) (sup_le h₁ h₂),
    initSubgroup_sup h₁ h₂]

/-- Any subgroup containing `shiftSubgroup` initiates a supergroup of `autOrder ℚ`. -/
theorem autOrder_rat_le_initSubgroup {H : Subgroup (Equiv.Perm (ℚ ×ₗ ℤ))}
    (hshift : shiftSubgroup ≤ H) : autOrder ℚ ≤ initSubgroup H := fun π hπ ↦
  mem_initSubgroup_iff.mpr ⟨⟨liftPerm π (fun _ ↦ true), liftPerm_mem_systemicSubgroup π _⟩,
    hshift (liftPerm_true_mem_shiftSubgroup hπ), initHom_liftPerm π _⟩

/-- Initiation maps pointwise-closed subgroups in `[shiftSubgroup, systemicSubgroup]` to
pointwise-closed supergroups of `autOrder ℚ`, preserving inclusions, joins, and closed joins. -/
theorem lemma1_sys_1_repaired :
    (∀ H : Subgroup (Equiv.Perm (ℚ ×ₗ ℤ)),
      shiftSubgroup ≤ H → H ≤ systemicSubgroup → IsPointwiseClosed H →
        IsPointwiseClosed (initSubgroup H) ∧ autOrder ℚ ≤ initSubgroup H) ∧
    (∀ H₁ H₂ : Subgroup (Equiv.Perm (ℚ ×ₗ ℤ)),
      H₁ ≤ H₂ → initSubgroup H₁ ≤ initSubgroup H₂) ∧
    (∀ H₁ H₂ : Subgroup (Equiv.Perm (ℚ ×ₗ ℤ)),
      H₁ ≤ systemicSubgroup → H₂ ≤ systemicSubgroup →
        initSubgroup (H₁ ⊔ H₂) = initSubgroup H₁ ⊔ initSubgroup H₂) ∧
    (∀ H₁ H₂ : Subgroup (Equiv.Perm (ℚ ×ₗ ℤ)),
      shiftSubgroup ≤ H₁ → H₁ ≤ systemicSubgroup →
      shiftSubgroup ≤ H₂ → H₂ ≤ systemicSubgroup →
        initSubgroup (pointwiseClosure (H₁ ⊔ H₂)) =
          pointwiseClosure (initSubgroup H₁ ⊔ initSubgroup H₂)) :=
  ⟨fun _ hs hsys hc ↦
      ⟨isPointwiseClosed_initSubgroup hs hsys hc, autOrder_rat_le_initSubgroup hs⟩,
    fun _ _ h ↦ initSubgroup_mono h, fun _ _ h₁ h₂ ↦ initSubgroup_sup h₁ h₂,
    fun _ _ hs₁ h₁ _ h₂ ↦ initSubgroup_pointwiseClosure_sup hs₁ h₁ h₂⟩

/-- Automorphism group of `qzSpaceNeigh` equals `systemicSubgroup`. -/
theorem autGroupSpace_qzSpaceNeigh_eq :
    @DefinabilitySpace.autGroupSpace Language.strictOrder (ℚ ×ₗ ℤ) (strictOrderStructure _)
      qzSpaceNeigh = systemicSubgroup := by rw [autGroupSpace_qzSpaceNeigh, lemma1_sys_2]

/-- Automorphism group of `qzSpaceCodir1` equals `posOrNegSubgroup`. -/
theorem autGroupSpace_qzSpaceCodir1_eq :
    @DefinabilitySpace.autGroupSpace Language.strictOrder (ℚ ×ₗ ℤ) (strictOrderStructure _)
      qzSpaceCodir1 = posOrNegSubgroup := by rw [autGroupSpace_qzSpaceCodir1, lemma1_sys_3]

/-- Automorphism group of `qzSpaceSucc` equals `positiveSubgroup`. -/
theorem autGroupSpace_qzSpaceSucc_eq :
    @DefinabilitySpace.autGroupSpace Language.strictOrder (ℚ ×ₗ ℤ) (strictOrderStructure _)
      qzSpaceSucc = positiveSubgroup := by rw [autGroupSpace_qzSpaceSucc, lemma1_sys_4]

/-- Automorphism group of `qzSpaceOrder` equals `shiftSubgroup`. -/
theorem autGroupSpace_qzSpaceOrder_eq :
    @DefinabilitySpace.autGroupSpace Language.strictOrder (ℚ ×ₗ ℤ) (strictOrderStructure _)
      qzSpaceOrder = shiftSubgroup := by rw [autGroupSpace_qzSpaceOrder, lemma1_sys_5]

end LemmaSys

/-! ### 4. Unique Vertical-Shift Cosets, Subgroup Determination, and Negative Generation -/

section CosetsAndTriv

/-- Every `g ∈ autCodir1QZ` decomposes uniquely as a vertical shift times the positive or
negative lift of its initiated permutation. -/
theorem lift_pos_and_neg_unique_coset {g : Equiv.Perm (ℚ ×ₗ ℤ)} (hg : g ∈ autCodir1QZ) :
    (IsPositive g →
      ∃! c : ℚ → ℤ,
        g = vertShiftPerm c *
          liftPerm (initHom ⟨g, posOrNegSubgroup_le_systemicSubgroup (lemma1_sys_3 ▸ hg)⟩)
            (fun _ ↦ true)) ∧
    (IsNegative g →
      ∃! c : ℚ → ℤ,
        g = vertShiftPerm c *
          liftPerm (initHom ⟨g, posOrNegSubgroup_le_systemicSubgroup (lemma1_sys_3 ▸ hg)⟩)
            (fun _ ↦ false)) := by
  let hsys : g ∈ systemicSubgroup := posOrNegSubgroup_le_systemicSubgroup (lemma1_sys_3 ▸ hg)
  let π := initHom ⟨g, hsys⟩; let c : ℚ → ℤ := fun b ↦ qzSnd (g (qzMk (π⁻¹ b) 0))
  have hπeq : initHom ⟨g, posOrNegSubgroup_le_systemicSubgroup (lemma1_sys_3 ▸ hg)⟩ = π := rfl
  have huniq : ∀ (s : Bool) (c' : ℚ → ℤ),
      g = vertShiftPerm c' *
        liftPerm (initHom ⟨g, posOrNegSubgroup_le_systemicSubgroup (lemma1_sys_3 ▸ hg)⟩)
          (fun _ ↦ s) → c' = c := fun s c' hc' ↦ by
    ext b
    have h0 : qzSnd (g (qzMk (π⁻¹ b) 0)) =
        qzSnd ((vertShiftPerm c' * liftPerm π (fun _ ↦ s)) (qzMk (π⁻¹ b) 0)) := by
      rw [← hπeq]; exact congrArg (fun k ↦ qzSnd (k (qzMk (π⁻¹ b) 0))) hc'
    cases s <;>
      simp only [Equiv.Perm.mul_apply, liftPerm_apply, qzFst_qzMk, qzSnd_qzMk,
        Bool.false_eq_true, ite_false, ite_true, neg_zero, vertShiftPerm_apply,
        Equiv.Perm.inv_def, π.apply_symm_apply, zero_add] at h0 <;>
      exact h0.symm
  constructor
  · intro hp; refine ⟨c, ?_, huniq true⟩
    apply Equiv.Perm.ext; intro x; rw [← qzMk_eta x]
    simp only [Equiv.Perm.mul_apply, liftPerm_apply, qzFst_qzMk, qzSnd_qzMk, ite_true,
      vertShiftPerm_apply]
    rw [← qzMk_eta (g (qzMk (qzFst x) (qzSnd x))), qzMk_inj]
    refine ⟨by rw [hp.1.isVerticalMap.qzFst_apply]; rfl, ?_⟩
    rw [isPositive_vertical_eq_add hp, hπeq]; dsimp only [c]
    rw [Equiv.Perm.inv_def, π.symm_apply_apply]
  · intro hn; refine ⟨c, ?_, huniq false⟩
    apply Equiv.Perm.ext; intro x; rw [← qzMk_eta x]
    simp only [Equiv.Perm.mul_apply, liftPerm_apply, qzFst_qzMk, qzSnd_qzMk,
      Bool.false_eq_true, ite_false, vertShiftPerm_apply]
    rw [← qzMk_eta (g (qzMk (qzFst x) (qzSnd x))), qzMk_inj]
    refine ⟨by rw [hn.1.isVerticalMap.qzFst_apply]; rfl, ?_⟩
    rw [isNegative_vertical_eq_sub hn, hπeq]; dsimp only [c]
    rw [Equiv.Perm.inv_def, π.symm_apply_apply]; omega

/-- For `H ≤ autCodir1QZ`, `initSubgroup H` equals the union of the positive-initiated and
negative-initiated permutations. -/
theorem coe_initSubgroup_eq_pos_union_neg {H : Subgroup (Equiv.Perm (ℚ ×ₗ ℤ))}
    (hH : H ≤ autCodir1QZ) :
    (initSubgroup H : Set (Equiv.Perm ℚ)) =
      { π : Equiv.Perm ℚ | ∃ g ∈ H, IsPositive g ∧ initFun g = ⇑π } ∪
        { π : Equiv.Perm ℚ | ∃ g ∈ H, IsNegative g ∧ initFun g = ⇑π } := by
  ext π; simp only [SetLike.mem_coe, mem_initSubgroup_iff, Set.mem_union, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨g, hgH, rfl⟩
    rcases mem_posOrNegSubgroup_iff.mp (lemma1_sys_3 ▸ hH hgH) with hp | hn
    · exact Or.inl ⟨g.1, hgH, hp, by ext a; simp [initHom_apply]⟩
    · exact Or.inr ⟨g.1, hgH, hn, by ext a; simp [initHom_apply]⟩
  · rintro (⟨g, hgH, hp, hinit⟩ | ⟨g, hgH, hn, hinit⟩)
    · exact ⟨⟨g, hp.1⟩, hgH, by ext a; exact congrFun hinit a⟩
    · exact ⟨⟨g, hn.1⟩, hgH, by ext a; exact congrFun hinit a⟩

/-- Any subgroup `H ≤ autCodir1QZ` containing `verticalShiftSubgroup` is uniquely determined by
the sets of permutations initiated by its positive elements and by its negative elements. -/
theorem lemma2_triv {H₁ H₂ : Subgroup (Equiv.Perm (ℚ ×ₗ ℤ))}
    (h₁ : H₁ ≤ autCodir1QZ) (h₂ : H₂ ≤ autCodir1QZ)
    (hv₁ : verticalShiftSubgroup ≤ H₁) (hv₂ : verticalShiftSubgroup ≤ H₂)
    (hpos : { π : Equiv.Perm ℚ | ∃ g ∈ H₁, IsPositive g ∧ initFun g = ⇑π } =
      { π : Equiv.Perm ℚ | ∃ g ∈ H₂, IsPositive g ∧ initFun g = ⇑π })
    (hneg : { π : Equiv.Perm ℚ | ∃ g ∈ H₁, IsNegative g ∧ initFun g = ⇑π } =
      { π : Equiv.Perm ℚ | ∃ g ∈ H₂, IsNegative g ∧ initFun g = ⇑π }) :
    H₁ = H₂ := by
  have hsub : ∀ {A B : Subgroup (Equiv.Perm (ℚ ×ₗ ℤ))},
      A ≤ autCodir1QZ → B ≤ autCodir1QZ → verticalShiftSubgroup ≤ B →
      { π : Equiv.Perm ℚ | ∃ g ∈ A, IsPositive g ∧ initFun g = ⇑π } ⊆
        { π : Equiv.Perm ℚ | ∃ g ∈ B, IsPositive g ∧ initFun g = ⇑π } →
      { π : Equiv.Perm ℚ | ∃ g ∈ A, IsNegative g ∧ initFun g = ⇑π } ⊆
        { π : Equiv.Perm ℚ | ∃ g ∈ B, IsNegative g ∧ initFun g = ⇑π } →
      A ≤ B := by
    intro A B hA hB hvB hp_sub hn_sub g₁ hg₁A
    have hg₁c : g₁ ∈ autCodir1QZ := hA hg₁A
    let π := initHom ⟨g₁, posOrNegSubgroup_le_systemicSubgroup (lemma1_sys_3 ▸ hg₁c)⟩
    have hπ₁ : initHom ⟨g₁, posOrNegSubgroup_le_systemicSubgroup (lemma1_sys_3 ▸ hg₁c)⟩ = π := rfl
    have hglue : ∀ {b : Bool} {g₂ : Equiv.Perm (ℚ ×ₗ ℤ)} (hg₂B : g₂ ∈ B),
        initFun g₂ = ⇑π → (∃ c₁, g₁ = vertShiftPerm c₁ * liftPerm π (fun _ ↦ b)) →
        (∃ c₂, g₂ = vertShiftPerm c₂ *
          liftPerm (initHom ⟨g₂, posOrNegSubgroup_le_systemicSubgroup (lemma1_sys_3 ▸ hB hg₂B)⟩)
            (fun _ ↦ b)) → g₁ ∈ B := by
      rintro b g₂ hg₂B hinit₂ ⟨c₁, hc₁⟩ ⟨c₂, hc₂⟩
      have hπ₂ : initHom ⟨g₂, posOrNegSubgroup_le_systemicSubgroup (lemma1_sys_3 ▸ hB hg₂B)⟩ =
          π := by ext a; exact congrFun hinit₂ a
      rw [hπ₂] at hc₂
      have heq : g₁ = vertShiftPerm (c₁ - c₂) * g₂ := by
        rw [hc₁, hc₂, ← mul_assoc, ← vertShiftPerm_add]; simp [sub_add_cancel]
      rw [heq]; exact B.mul_mem (hvB (vertShiftPerm_mem_verticalShiftSubgroup _)) hg₂B
    rcases mem_posOrNegSubgroup_iff.mp (lemma1_sys_3 ▸ hg₁c) with hp₁ | hn₁
    · obtain ⟨g₂, hg₂B, hp₂, hinit₂⟩ :=
        @hp_sub π ⟨g₁, hg₁A, hp₁, funext fun a ↦ (initHom_apply ⟨g₁, _⟩ a).symm⟩
      obtain ⟨c₁, hc₁, _⟩ := (lift_pos_and_neg_unique_coset hg₁c).1 hp₁; rw [hπ₁] at hc₁
      obtain ⟨c₂, hc₂, _⟩ := (lift_pos_and_neg_unique_coset (hB hg₂B)).1 hp₂
      exact hglue hg₂B hinit₂ ⟨c₁, hc₁⟩ ⟨c₂, hc₂⟩
    · obtain ⟨g₂, hg₂B, hn₂, hinit₂⟩ :=
        @hn_sub π ⟨g₁, hg₁A, hn₁, funext fun a ↦ (initHom_apply ⟨g₁, _⟩ a).symm⟩
      obtain ⟨c₁, hc₁, _⟩ := (lift_pos_and_neg_unique_coset hg₁c).2 hn₁; rw [hπ₁] at hc₁
      obtain ⟨c₂, hc₂, _⟩ := (lift_pos_and_neg_unique_coset (hB hg₂B)).2 hn₂
      exact hglue hg₂B hinit₂ ⟨c₁, hc₁⟩ ⟨c₂, hc₂⟩
  exact le_antisymm
    (hsub h₁ h₂ hv₂ (hpos ▸ Subset.rfl) (hneg ▸ Subset.rfl))
    (hsub h₂ h₁ hv₁ (hpos ▸ Subset.rfl) (hneg ▸ Subset.rfl))

/-- Any subgroup `H ≤ autCodir1QZ` containing `autSuccQZ` and at least one negative permutation
coincides with `autCodir1QZ`. -/
theorem proposition3_gr_sen {H : Subgroup (Equiv.Perm (ℚ ×ₗ ℤ))}
    (hH : H ≤ autCodir1QZ) (hsucc : autSuccQZ ≤ H) (hneg : ∃ g ∈ H, IsNegative g) :
    H = autCodir1QZ := by
  refine le_antisymm hH ?_
  obtain ⟨g, hgH, hg_neg⟩ := hneg; intro h hh
  rcases mem_posOrNegSubgroup_iff.mp (lemma1_sys_3 ▸ hh) with hh_pos | hh_neg
  · exact hsucc (lemma1_sys_4 ▸ mem_positiveSubgroup_iff.mpr hh_pos)
  · have hprod : g⁻¹ * h ∈ posOrNegSubgroup := posOrNegSubgroup.mul_mem
      (posOrNegSubgroup.inv_mem (mem_posOrNegSubgroup_iff.mpr (Or.inr hg_neg)))
      (lemma1_sys_3 ▸ hh)
    have hprod_pos : g⁻¹ * h ∈ positiveSubgroup := by
      rcases mem_posOrNegSubgroup_iff.mp hprod with hp | hn
      · exact mem_positiveSubgroup_iff.mpr hp
      · exfalso
        have h1 : (g⁻¹ * h) (qzMk 0 1) < (g⁻¹ * h) (qzMk 0 0) := hn.2 0 0 1 (by omega)
        have hf0 := hn.1.isVerticalMap.qzFst_apply 0 0
        have hf1 := hn.1.isVerticalMap.qzFst_apply 0 1
        rw [qz_lt_iff, hf1, hf0] at h1
        rcases h1 with hbad | ⟨_, hzs⟩
        · exact absurd hbad (lt_irrefl _)
        · have hlt := hg_neg.2 (initFun (g⁻¹ * h) 0) _ _ hzs
          have h0 : qzMk (initFun (g⁻¹ * h) 0) (qzSnd ((g⁻¹ * h) (qzMk 0 0))) =
              (g⁻¹ * h) (qzMk 0 0) := by rw [← hf0, qzMk_eta]
          have h1' : qzMk (initFun (g⁻¹ * h) 0) (qzSnd ((g⁻¹ * h) (qzMk 0 1))) =
              (g⁻¹ * h) (qzMk 0 1) := by rw [← hf1, qzMk_eta]
          rw [h0, h1'] at hlt
          change (g * (g⁻¹ * h)) (qzMk 0 0) < (g * (g⁻¹ * h)) (qzMk 0 1) at hlt
          simp only [mul_inv_cancel_left] at hlt
          exact absurd (hlt.trans (hh_neg.2 0 0 1 (by omega))) (lt_irrefl _)
    have hprodH : g⁻¹ * h ∈ H := hsucc (lemma1_sys_4 ▸ hprod_pos)
    have hEq : g * (g⁻¹ * h) = h := by simp
    rw [← hEq]; exact H.mul_mem hgH hprodH

end CosetsAndTriv

end Papers.arxiv_2411_18181
