/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

public import PaperLib.LinearAlgebra.Determinant.PfaffianPath
public import TauCeti.Combinatorics.ChordDiagram

/-!
# 1-Factors, Crossing Numbers, and Graphic Pfaffian Expansion

Combinatorial 1-factor theory of Pfaffians from Section 3 of Zong-Jun Yao and Shi-Hao Li,
*Non-intersecting path explanation for block Pfaffians and applications into skew-orthogonal
polynomials* (`arXiv:2404.00281v1`). All declarations live in `namespace Papers.arxiv_2404_00281`.

## Main declarations

* `Equiv.Perm.IsOneFactorPerm`, `Matrix.OneFactor`, `Matrix.oneFactorEquivPerfectMatching`,
  `Matrix.OneFactor.arcSet`: 1-factors on `Fin (2 * n)`, cardinality `(2n - 1)‼`, and arc sets.
* `Matrix.stdOneFactor`, `Matrix.oneFactorOfPerm`, `Matrix.permOfOneFactor`,
  `Matrix.oneFactorEquivIsPfaffianPerm`: bijection with `Matrix.IsPfaffianPerm` permutations.
* `Matrix.OneFactor.crossingArcPairs`, `Matrix.crossingNumber`, `Matrix.oneFactorSign`,
  `Matrix.sign_eq_oneFactorSign_oneFactorOfPerm`, `Matrix.sign_eq_oneFactorSign_of_pair_lt`:
  crossing number `cs(π)`, combinatorial sign `(-1) ^ cs(π) : ℤˣ`, and `Equiv.Perm.sign` identity.
* `Matrix.oneFactorPfaffian`, `Matrix.IsAlternating.oneFactorPfaffian_eq_pfaffian`,
  `Matrix.oneFactorPfaffian_eq_pfaffian`, `Matrix.oneFactorPfaffian_{zero_dim,fin_two,fin_four}`:
  1-factor Pfaffian expansion and equality with `Matrix.IsAlternating.pfaffian` / `Matrix.pfaffian`.

## Source correspondence & errata

* `stembridge_Mar29.tex`, Section 3,
  Defs 3.3–3.5. Source discrepancies: None.
-/

@[expose] public section

namespace Papers.arxiv_2404_00281

namespace Equiv.Perm

/-- A permutation `π : Equiv.Perm (Fin (2 * n))` is a *1-factor permutation* if it is a
fixed-point-free involution (`π * π = 1` and `∀ i, π i ≠ i`). -/
def IsOneFactorPerm {n : ℕ} (π : _root_.Equiv.Perm (Fin (2 * n))) : Prop :=
  π * π = 1 ∧ ∀ i : Fin (2 * n), π i ≠ i

/-- Definitional unfolding of `Equiv.Perm.IsOneFactorPerm`. -/
theorem isOneFactorPerm_def {n : ℕ} (π : _root_.Equiv.Perm (Fin (2 * n))) :
    IsOneFactorPerm π = (π * π = 1 ∧ ∀ i : Fin (2 * n), π i ≠ i) := rfl

@[simp, grind =]
theorem isOneFactorPerm_iff {n : ℕ} {π : _root_.Equiv.Perm (Fin (2 * n))} :
    IsOneFactorPerm π ↔ π * π = 1 ∧ ∀ i : Fin (2 * n), π i ≠ i := Iff.rfl

/-- Equivalence between `Equiv.Perm.IsOneFactorPerm` and `TauCeti.IsPerfectMatching`. -/
theorem isOneFactorPerm_iff_isPerfectMatching {n : ℕ} {π : _root_.Equiv.Perm (Fin (2 * n))} :
    IsOneFactorPerm π ↔ TauCeti.IsPerfectMatching π := by
  rw [isOneFactorPerm_iff, TauCeti.isPerfectMatching_iff]
  exact and_congr_left' ⟨fun h i ↦ congrFun (congrArg DFunLike.coe h) i,
    fun h ↦ Equiv.ext h⟩

/-- Decidability of `Equiv.Perm.IsOneFactorPerm`. -/
instance instDecidablePredIsOneFactorPerm {n : ℕ} :
    DecidablePred (IsOneFactorPerm (n := n)) := fun π ↦ by
  rw [isOneFactorPerm_def]; infer_instance

end Equiv.Perm

namespace Matrix

open _root_.Matrix PaperLib.Matrix

/-! ### 1. 1-Factors on `Fin (2 * n)` and Equivalence with Pfaffian Permutations -/

section OneFactor

/-- A **1-factor** (perfect matching) on `Fin (2 * n)`, represented as a fixed-point-free
involution `π : Equiv.Perm (Fin (2 * n))` satisfying `π * π = 1` and `∀ i, π i ≠ i`. -/
structure OneFactor (n : ℕ) where
  /-- Underlying fixed-point-free involution of `Fin (2 * n)`. -/
  toPerm : _root_.Equiv.Perm (Fin (2 * n))
  /-- Involutivity `toPerm * toPerm = 1`. -/
  mul_self : toPerm * toPerm = 1
  /-- Absence of fixed points `∀ i, toPerm i ≠ i`. -/
  apply_ne' : ∀ i : Fin (2 * n), toPerm i ≠ i

namespace OneFactor

variable {n : ℕ}

/-- Function-like coercion evaluating a 1-factor `π : OneFactor n` on vertices `Fin (2 * n)`. -/
instance instFunLike : FunLike (OneFactor n) (Fin (2 * n)) (Fin (2 * n)) where
  coe π := π.toPerm
  coe_injective π₁ π₂ h := by cases π₁; cases π₂; congr; exact Equiv.ext (congrFun h)

@[simp, grind =] theorem coe_toPerm (π : OneFactor n) :
    (π.toPerm : Fin (2 * n) → Fin (2 * n)) = π := rfl
@[simp, grind =] theorem toPerm_apply (π : OneFactor n) (i : Fin (2 * n)) : π.toPerm i = π i := rfl
@[simp, grind =] theorem mk_apply (σ : _root_.Equiv.Perm (Fin (2 * n))) (hmul : σ * σ = 1)
    (hne : ∀ i, σ i ≠ i) (i : Fin (2 * n)) : (OneFactor.mk σ hmul hne) i = σ i := rfl

/-- Two 1-factors on `Fin (2 * n)` are equal iff they agree on every vertex. -/
@[ext] theorem ext {π₁ π₂ : OneFactor n} (h : ∀ i : Fin (2 * n), π₁ i = π₂ i) : π₁ = π₂ :=
  DFunLike.ext π₁ π₂ h

/-- `OneFactor.toPerm` is injective. -/
theorem toPerm_injective : Function.Injective (OneFactor.toPerm (n := n)) :=
  fun _ _ h ↦ ext fun i ↦ congrFun (congrArg DFunLike.coe h) i

/-- Underlying permutation of a 1-factor satisfies `Equiv.Perm.IsOneFactorPerm`. -/
theorem isOneFactorPerm_toPerm (π : OneFactor n) : Equiv.Perm.IsOneFactorPerm π.toPerm :=
  ⟨π.mul_self, π.apply_ne'⟩

/-- Underlying permutation of a 1-factor satisfies `TauCeti.IsPerfectMatching`. -/
theorem isPerfectMatching_toPerm (π : OneFactor n) : TauCeti.IsPerfectMatching π.toPerm :=
  Equiv.Perm.isOneFactorPerm_iff_isPerfectMatching.mp π.isOneFactorPerm_toPerm

@[simp, grind =] theorem apply_apply (π : OneFactor n) (i : Fin (2 * n)) : π (π i) = i :=
  congrFun (congrArg DFunLike.coe π.mul_self) i
/-- Every 1-factor is an involution as a self-map of `Fin (2 * n)`. -/
theorem involutive (π : OneFactor n) : Function.Involutive π := π.apply_apply
/-- Every 1-factor is injective. -/
theorem injective (π : OneFactor n) : Function.Injective π := π.involutive.injective
/-- Every 1-factor is bijective. -/
theorem bijective (π : OneFactor n) : Function.Bijective π := π.involutive.bijective
@[simp] theorem apply_ne (π : OneFactor n) (i : Fin (2 * n)) : π i ≠ i := π.apply_ne' i
/-- Symmetry of the pairing relation `π i = j ↔ π j = i`. -/
theorem apply_eq_iff (π : OneFactor n) {i j : Fin (2 * n)} : π i = j ↔ π j = i :=
  ⟨fun h ↦ by rw [← h, π.apply_apply], fun h ↦ by rw [← h, π.apply_apply]⟩
@[simp] theorem inv_toPerm (π : OneFactor n) : π.toPerm⁻¹ = π.toPerm :=
  inv_eq_iff_mul_eq_one.mpr π.mul_self
@[simp] theorem symm_toPerm (π : OneFactor n) : π.toPerm.symm = π.toPerm := π.inv_toPerm

/-- Set of ordered arcs `(i, j) : Fin (2 * n) × Fin (2 * n)` with `i < j` and `π i = j`. -/
def arcSet (π : OneFactor n) : Finset (Fin (2 * n) × Fin (2 * n)) :=
  Finset.univ.filter fun p ↦ p.1 < p.2 ∧ π p.1 = p.2
/-- Definitional unfolding of `Matrix.OneFactor.arcSet`. -/
theorem arcSet_def (π : OneFactor n) :
    π.arcSet = Finset.univ.filter fun p ↦ p.1 < p.2 ∧ π p.1 = p.2 := rfl
@[simp, grind =] theorem mem_arcSet {π : OneFactor n} {p : Fin (2 * n) × Fin (2 * n)} :
    p ∈ π.arcSet ↔ p.1 < p.2 ∧ π p.1 = p.2 := by simp [arcSet_def]

/-- Set of left endpoints `{i : Fin (2 * n) | i < π i}` of the `n` arcs of `π`. -/
def leftEndpoints (π : OneFactor n) : Finset (Fin (2 * n)) := Finset.univ.filter fun i ↦ i < π i
/-- Definitional unfolding of `Matrix.OneFactor.leftEndpoints`. -/
theorem leftEndpoints_def (π : OneFactor n) :
    π.leftEndpoints = Finset.univ.filter fun i ↦ i < π i := rfl
@[simp, grind =] theorem mem_leftEndpoints {π : OneFactor n} {i : Fin (2 * n)} :
    i ∈ π.leftEndpoints ↔ i < π i := by simp [leftEndpoints_def]

/-- Every 1-factor on `Fin (2 * n)` has exactly `n` left endpoints. -/
@[simp] theorem card_leftEndpoints (π : OneFactor n) : π.leftEndpoints.card = n := by
  let Rset : Finset (Fin (2 * n)) := Finset.univ.filter fun i ↦ ¬ i < π i
  have hsum : π.leftEndpoints.card + Rset.card = 2 * n := by
    simpa [leftEndpoints_def, Rset] using
      Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin (2 * n))))
        (fun i : Fin (2 * n) ↦ i < π i)
  have hbij : π.leftEndpoints.card = Rset.card :=
    Finset.card_bij (fun i _ ↦ π i)
      (fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (by rw [π.apply_apply]; exact (Finset.mem_filter.mp hi).2.not_gt)⟩)
      (fun _ _ _ _ h ↦ π.injective h)
      (fun j hj ↦ ⟨π j, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (π.apply_apply j).symm ▸ lt_of_le_of_ne (not_lt.mp (Finset.mem_filter.mp hj).2)
          (π.apply_ne j)⟩, π.apply_apply j⟩)
  omega

/-- Every 1-factor on `Fin (2 * n)` has `n` ordered arcs. -/
@[simp] theorem card_arcSet (π : OneFactor n) : π.arcSet.card = n :=
  (Finset.card_bij (fun p _ ↦ p.1)
    (fun _ hp ↦ mem_leftEndpoints.mpr ((mem_arcSet.mp hp).2 ▸ (mem_arcSet.mp hp).1))
    (fun _ hp₁ _ hp₂ h ↦ Prod.ext h
      ((mem_arcSet.mp hp₁).2.symm.trans (h ▸ (mem_arcSet.mp hp₂).2)))
    (fun i hi ↦ ⟨(i, π i), mem_arcSet.mpr ⟨mem_leftEndpoints.mp hi, rfl⟩, rfl⟩)).trans
    π.card_leftEndpoints

end OneFactor

/-- Canonical equivalence between `Matrix.OneFactor n` and
`TauCeti.PerfectMatching (Fin (2 * n))`. -/
def oneFactorEquivPerfectMatching {n : ℕ} :
    OneFactor n ≃ TauCeti.PerfectMatching (Fin (2 * n)) where
  toFun π := ⟨π.toPerm, π.isPerfectMatching_toPerm⟩
  invFun D := ⟨D.val, Equiv.ext D.apply_apply, D.apply_ne⟩
  left_inv _ := OneFactor.ext fun _ ↦ rfl
  right_inv _ := Subtype.ext rfl

@[simp, grind =] theorem coe_oneFactorEquivPerfectMatching_apply {n : ℕ} (π : OneFactor n) :
    (oneFactorEquivPerfectMatching π).val = π.toPerm := rfl
@[simp, grind =] theorem oneFactorEquivPerfectMatching_symm_toPerm {n : ℕ}
    (D : TauCeti.PerfectMatching (Fin (2 * n))) :
    (oneFactorEquivPerfectMatching.symm D).toPerm = D.val := rfl

/-- Decidable equality on `Matrix.OneFactor n`. -/
instance OneFactor.instDecidableEq {n : ℕ} : DecidableEq (OneFactor n) :=
  oneFactorEquivPerfectMatching.decidableEq
/-- Finite enumeration of `Matrix.OneFactor n` via `TauCeti.PerfectMatching`. -/
instance OneFactor.instFintype {n : ℕ} : Fintype (OneFactor n) :=
  Fintype.ofEquiv (TauCeti.PerfectMatching (Fin (2 * n))) oneFactorEquivPerfectMatching.symm
/-- The number of 1-factors on `Fin (2 * n)` equals `(2 * n - 1)‼`. -/
theorem card_oneFactor (n : ℕ) :
    Fintype.card (OneFactor n) = Nat.doubleFactorial (2 * n - 1) := by
  rw [Fintype.card_congr oneFactorEquivPerfectMatching]
  exact TauCeti.card_perfectMatching (Fin (2 * n)) (Fintype.card_fin (2 * n))

/-- Standard adjacent 1-factor on `Fin (2 * n)` pairing `2s` with `2s + 1` for every `s < n`. -/
def stdOneFactor (n : ℕ) : OneFactor n :=
  let f : Fin (2 * n) → Fin (2 * n) := fun i ↦
    if h : i.1 % 2 = 0 then ⟨i.1 + 1, by have := i.isLt; omega⟩
    else ⟨i.1 - 1, by have := i.isLt; omega⟩
  have hf : ∀ i, f (f i) = i := fun i ↦ by
    have hi := i.isLt
    by_cases h : i.1 % 2 = 0
    · rw [show f i = ⟨i.1 + 1, by omega⟩ from dite_eq_left h,
        show f ⟨i.1 + 1, by omega⟩ = ⟨(i.1 + 1) - 1, by omega⟩ from dite_eq_right (by dsimp; omega)]
      exact Fin.ext rfl
    · rw [show f i = ⟨i.1 - 1, by omega⟩ from dite_eq_right h,
        show f ⟨i.1 - 1, by omega⟩ = ⟨(i.1 - 1) + 1, by omega⟩ from dite_eq_left (by dsimp; omega)]
      exact Fin.ext (by dsimp; omega)
  { toPerm := ⟨f, f, hf, hf⟩
    mul_self := Equiv.ext hf
    apply_ne' := fun i heq ↦ by
      have hv : (f i).1 = i.1 := congrArg Fin.val heq; have hi := i.isLt
      by_cases h : i.1 % 2 = 0
      · rw [show f i = ⟨i.1 + 1, by omega⟩ from dite_eq_left h] at hv; dsimp at hv; omega
      · rw [show f i = ⟨i.1 - 1, by omega⟩ from dite_eq_right h] at hv; dsimp at hv; omega }

@[simp, grind =] theorem val_stdOneFactor_apply {n : ℕ} (i : Fin (2 * n)) :
    (stdOneFactor n i : ℕ) = if i.1 % 2 = 0 then i.1 + 1 else i.1 - 1 := by
  change (if h : i.1 % 2 = 0 then (⟨i.1 + 1, _⟩ : Fin (2 * n)) else ⟨i.1 - 1, _⟩).1 = _
  split_ifs <;> rfl
@[simp] theorem stdOneFactor_even {n : ℕ} (s : Fin n) :
    stdOneFactor n ⟨2 * s.1, by omega⟩ = ⟨2 * s.1 + 1, by omega⟩ := Fin.ext (by simp)
@[simp] theorem stdOneFactor_odd {n : ℕ} (s : Fin n) :
    stdOneFactor n ⟨2 * s.1 + 1, by omega⟩ = ⟨2 * s.1, by omega⟩ :=
  Fin.ext (by simp [show (2 * s.1 + 1) % 2 = 1 by omega])

/-- Associates to any permutation `σ : Equiv.Perm (Fin (2 * n))` the 1-factor pairing `σ (2s)`
with `σ (2s + 1)` for every `s : Fin n`, given by `σ * (stdOneFactor n).toPerm * σ⁻¹`. -/
def oneFactorOfPerm {n : ℕ} (σ : _root_.Equiv.Perm (Fin (2 * n))) : OneFactor n where
  toPerm := σ * (stdOneFactor n).toPerm * σ⁻¹
  mul_self := by
    calc (σ * (stdOneFactor n).toPerm * σ⁻¹) * (σ * (stdOneFactor n).toPerm * σ⁻¹)
        = σ * ((stdOneFactor n).toPerm * (stdOneFactor n).toPerm) * σ⁻¹ := by group
      _ = 1 := by rw [(stdOneFactor n).mul_self, mul_one, mul_inv_cancel]
  apply_ne' i h := (stdOneFactor n).apply_ne (σ⁻¹ i)
    (σ.injective (by simpa [_root_.Equiv.Perm.mul_apply] using h))

/-- Definitional unfolding of `Matrix.oneFactorOfPerm` on the underlying permutation. -/
theorem oneFactorOfPerm_toPerm {n : ℕ} (σ : _root_.Equiv.Perm (Fin (2 * n))) :
    (oneFactorOfPerm σ).toPerm = σ * (stdOneFactor n).toPerm * σ⁻¹ := rfl
@[simp, grind =] theorem oneFactorOfPerm_apply {n : ℕ} (σ : _root_.Equiv.Perm (Fin (2 * n)))
    (i : Fin (2 * n)) : oneFactorOfPerm σ i = σ (stdOneFactor n (σ⁻¹ i)) := rfl
@[simp] theorem oneFactorOfPerm_one (n : ℕ) :
    oneFactorOfPerm (1 : _root_.Equiv.Perm (Fin (2 * n))) = stdOneFactor n := by ext i; simp
theorem oneFactorOfPerm_apply_even {n : ℕ} (σ : _root_.Equiv.Perm (Fin (2 * n))) (s : Fin n) :
    oneFactorOfPerm σ (σ ⟨2 * s.1, by omega⟩) = σ ⟨2 * s.1 + 1, by omega⟩ := by simp
theorem oneFactorOfPerm_apply_odd {n : ℕ} (σ : _root_.Equiv.Perm (Fin (2 * n))) (s : Fin n) :
    oneFactorOfPerm σ (σ ⟨2 * s.1 + 1, by omega⟩) = σ ⟨2 * s.1, by omega⟩ := by simp

/-- Canonical Pfaffian matching permutation associated to a 1-factor `π : OneFactor n`, listing
the `n` arcs `(a_s, π a_s)` in increasing order `a_0 < ⋯ < a_{n - 1}` of left endpoints. -/
noncomputable def permOfOneFactor {n : ℕ} (π : OneFactor n) : _root_.Equiv.Perm (Fin (2 * n)) :=
  let emb : Fin n ↪o Fin (2 * n) := π.leftEndpoints.orderEmbOfFin π.card_leftEndpoints
  let f : Fin (2 * n) → Fin (2 * n) := fun i ↦
    if i.1 % 2 = 0 then emb ⟨i.1 / 2, by omega⟩ else π (emb ⟨i.1 / 2, by omega⟩)
  have hf : Function.Injective f := fun i j hij ↦ by
    have hmem (s : Fin n) : emb s < π (emb s) :=
      OneFactor.mem_leftEndpoints.mp (Finset.orderEmbOfFin_mem _ _ s)
    rcases Nat.mod_two_eq_zero_or_one i.1 with hi | hi <;>
      rcases Nat.mod_two_eq_zero_or_one j.1 with hj | hj <;>
      simp only [f, hi, hj, ↓reduceIte, one_ne_zero] at hij
    · have hs := congrArg Fin.val (emb.injective hij); exact Fin.ext (by dsimp at hs; omega)
    · have h1 := hmem ⟨i.1 / 2, by omega⟩; rw [hij, π.apply_apply] at h1
      exact (lt_asymm h1 (hmem ⟨j.1 / 2, by omega⟩)).elim
    · have h1 := hmem ⟨j.1 / 2, by omega⟩; rw [← hij, π.apply_apply] at h1
      exact (lt_asymm h1 (hmem ⟨i.1 / 2, by omega⟩)).elim
    · have hs := congrArg Fin.val (emb.injective (π.injective hij))
      exact Fin.ext (by dsimp at hs; omega)
  Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf)

@[simp] theorem permOfOneFactor_even {n : ℕ} (π : OneFactor n) (s : Fin n) :
    permOfOneFactor π ⟨2 * s.1, by omega⟩ =
      π.leftEndpoints.orderEmbOfFin π.card_leftEndpoints s := by
  simp only [permOfOneFactor, Equiv.ofBijective_apply, Nat.mul_mod_right, ↓reduceIte]
  exact congrArg _ (Fin.ext (Nat.mul_div_right s.1 (by decide)))

@[simp] theorem permOfOneFactor_odd {n : ℕ} (π : OneFactor n) (s : Fin n) :
    permOfOneFactor π ⟨2 * s.1 + 1, by omega⟩ =
      π (π.leftEndpoints.orderEmbOfFin π.card_leftEndpoints s) := by
  simp only [permOfOneFactor, Equiv.ofBijective_apply,
    show (2 * s.1 + 1) % 2 = 1 by omega, one_ne_zero, ↓reduceIte]
  exact congrArg π (congrArg _ (Fin.ext (by dsimp; omega)))

/-- For every 1-factor `π`, `Matrix.permOfOneFactor π` is a Pfaffian matching permutation. -/
theorem isPfaffianPerm_permOfOneFactor {n : ℕ} (π : OneFactor n) :
    IsPfaffianPerm (permOfOneFactor π) :=
  ⟨fun s ↦ by
    rw [permOfOneFactor_even, permOfOneFactor_odd]
    exact OneFactor.mem_leftEndpoints.mp (Finset.orderEmbOfFin_mem _ _ s),
   fun s₁ s₂ hlt ↦ by
    rw [permOfOneFactor_even, permOfOneFactor_even]
    exact (π.leftEndpoints.orderEmbOfFin π.card_leftEndpoints).strictMono hlt⟩

@[simp] theorem oneFactorOfPerm_permOfOneFactor {n : ℕ} (π : OneFactor n) :
    oneFactorOfPerm (permOfOneFactor π) = π := by
  ext x; obtain ⟨k, rfl⟩ := (permOfOneFactor π).surjective x; let s : Fin n := ⟨k.1 / 2, by omega⟩
  rcases Nat.mod_two_eq_zero_or_one k.1 with hk | hk
  · rw [show k = ⟨2 * s.1, by omega⟩ from Fin.ext (by dsimp [s]; omega),
      oneFactorOfPerm_apply_even, permOfOneFactor_even, permOfOneFactor_odd]
  · rw [show k = ⟨2 * s.1 + 1, by omega⟩ from Fin.ext (by dsimp [s]; omega),
      oneFactorOfPerm_apply_odd, permOfOneFactor_odd, permOfOneFactor_even, π.apply_apply]

/-- Recovering a Pfaffian matching permutation `σ` from `Matrix.oneFactorOfPerm σ`. -/
theorem permOfOneFactor_oneFactorOfPerm {n : ℕ} {σ : _root_.Equiv.Perm (Fin (2 * n))}
    (hσ : IsPfaffianPerm σ) : permOfOneFactor (oneFactorOfPerm σ) = σ := by
  let π := oneFactorOfPerm σ
  have hemb (s : Fin n) :
      π.leftEndpoints.orderEmbOfFin π.card_leftEndpoints s = σ ⟨2 * s.1, by omega⟩ :=
    congrFun (Finset.orderEmbOfFin_unique π.card_leftEndpoints
      (f := fun s : Fin n ↦ σ ⟨2 * s.1, by omega⟩)
      (fun s ↦ OneFactor.mem_leftEndpoints.mpr (by rw [oneFactorOfPerm_apply_even]; exact hσ.1 s))
      hσ.2).symm s
  ext k; let s : Fin n := ⟨k.1 / 2, by omega⟩
  rcases Nat.mod_two_eq_zero_or_one k.1 with hk | hk
  · rw [show k = ⟨2 * s.1, by omega⟩ from Fin.ext (by dsimp [s]; omega),
      permOfOneFactor_even, hemb]
  · rw [show k = ⟨2 * s.1 + 1, by omega⟩ from Fin.ext (by dsimp [s]; omega),
      permOfOneFactor_odd, hemb, oneFactorOfPerm_apply_even]

/-- **Canonical equivalence between 1-factors and Pfaffian matching permutations** on
`Fin (2 * n)`. -/
noncomputable def oneFactorEquivIsPfaffianPerm {n : ℕ} :
    OneFactor n ≃ {σ : _root_.Equiv.Perm (Fin (2 * n)) // IsPfaffianPerm σ} where
  toFun π := ⟨permOfOneFactor π, isPfaffianPerm_permOfOneFactor π⟩
  invFun σ := oneFactorOfPerm σ.1
  left_inv := oneFactorOfPerm_permOfOneFactor
  right_inv σ := Subtype.ext (permOfOneFactor_oneFactorOfPerm σ.2)

@[simp, grind =] theorem coe_oneFactorEquivIsPfaffianPerm_apply {n : ℕ} (π : OneFactor n) :
    (oneFactorEquivIsPfaffianPerm π : _root_.Equiv.Perm (Fin (2 * n))) = permOfOneFactor π := rfl
@[simp, grind =] theorem oneFactorEquivIsPfaffianPerm_symm_apply {n : ℕ}
    (σ : {σ : _root_.Equiv.Perm (Fin (2 * n)) // IsPfaffianPerm σ}) :
    oneFactorEquivIsPfaffianPerm.symm σ = oneFactorOfPerm σ.1 := rfl

end OneFactor

/-! ### 2. Crossing Number, Combinatorial Sign, and Fundamental Sign Theorem -/

section CrossingAndSign

/-- Ordered pairs of crossing arcs `((a, b), (c, d)) ∈ π.arcSet ×ˢ π.arcSet` with
`a < c < b < d`. -/
def OneFactor.crossingArcPairs {n : ℕ} (π : OneFactor n) :
    Finset ((Fin (2 * n) × Fin (2 * n)) × (Fin (2 * n) × Fin (2 * n))) :=
  (π.arcSet ×ˢ π.arcSet).filter fun q ↦ q.1.1 < q.2.1 ∧ q.2.1 < q.1.2 ∧ q.1.2 < q.2.2

/-- Definitional unfolding of `Matrix.OneFactor.crossingArcPairs`. -/
theorem OneFactor.crossingArcPairs_def {n : ℕ} (π : OneFactor n) :
    π.crossingArcPairs =
      (π.arcSet ×ˢ π.arcSet).filter fun q ↦ q.1.1 < q.2.1 ∧ q.2.1 < q.1.2 ∧ q.1.2 < q.2.2 := rfl

@[simp, grind =] theorem OneFactor.mem_crossingArcPairs {n : ℕ} {π : OneFactor n}
    {q : (Fin (2 * n) × Fin (2 * n)) × (Fin (2 * n) × Fin (2 * n))} :
    q ∈ π.crossingArcPairs ↔
      q.1 ∈ π.arcSet ∧ q.2 ∈ π.arcSet ∧ q.1.1 < q.2.1 ∧ q.2.1 < q.1.2 ∧ q.1.2 < q.2.2 := by
  simp [OneFactor.crossingArcPairs_def, and_assoc]

/-- **Crossing number** `cs(π)` of a 1-factor `π : OneFactor n`: number of pairs of chords
`{a, b}` (`a < b`) and `{c, d}` (`c < d`) of `π` that cross (`a < c < b < d`). -/
def crossingNumber {n : ℕ} (π : OneFactor n) : ℕ := π.crossingArcPairs.card

/-- Definitional unfolding of `Matrix.crossingNumber`. -/
theorem crossingNumber_def {n : ℕ} (π : OneFactor n) :
    crossingNumber π = π.crossingArcPairs.card := rfl

/-- Left-endpoint characterization: `crossingNumber π` counts `(a, c)` with `a < c < π a < π c`. -/
theorem crossingNumber_eq_card_lt_filter {n : ℕ} (π : OneFactor n) :
    crossingNumber π =
      (Finset.univ.filter fun p : Fin (2 * n) × Fin (2 * n) ↦
        p.1 < p.2 ∧ p.2 < π p.1 ∧ π p.1 < π p.2).card := by
  rw [crossingNumber_def]
  refine Finset.card_bij (fun q _ ↦ (q.1.1, q.2.1))
    (fun q hq ↦ by
      obtain ⟨hq1, hq2, h1, h2, h3⟩ := OneFactor.mem_crossingArcPairs.mp hq
      have e1 := (OneFactor.mem_arcSet.mp hq1).2; have e2 := (OneFactor.mem_arcSet.mp hq2).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, e1.symm ▸ h2, e1.symm ▸ e2.symm ▸ h3⟩)
    (fun q₁ hq₁ q₂ hq₂ heq ↦ by
      obtain ⟨ha1, hb1, -⟩ := OneFactor.mem_crossingArcPairs.mp hq₁
      obtain ⟨ha2, hb2, -⟩ := OneFactor.mem_crossingArcPairs.mp hq₂
      have h11 := (Prod.mk.inj heq).1; have h21 := (Prod.mk.inj heq).2
      exact Prod.ext
        (Prod.ext h11 ((OneFactor.mem_arcSet.mp ha1).2.symm.trans
          (h11 ▸ (OneFactor.mem_arcSet.mp ha2).2)))
        (Prod.ext h21 ((OneFactor.mem_arcSet.mp hb1).2.symm.trans
          (h21 ▸ (OneFactor.mem_arcSet.mp hb2).2))))
    (fun p hp ↦ by
      obtain ⟨_, h1, h2, h3⟩ := Finset.mem_filter.mp hp
      exact ⟨((p.1, π p.1), (p.2, π p.2)), OneFactor.mem_crossingArcPairs.mpr
        ⟨OneFactor.mem_arcSet.mpr ⟨h1.trans h2, rfl⟩,
         OneFactor.mem_arcSet.mpr ⟨h2.trans h3, rfl⟩, h1, h2, h3⟩, rfl⟩)

/-- A 1-factor has crossing number `0` iff its permutation is noncrossing. -/
theorem crossingNumber_eq_zero_iff_isNoncrossingMatching {n : ℕ} (π : OneFactor n) :
    crossingNumber π = 0 ↔ π.toPerm.IsNoncrossingMatching := by
  rw [crossingNumber_eq_card_lt_filter, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem,
    _root_.Equiv.Perm.isNoncrossingMatching_iff]
  refine ⟨fun h a b hab hb hlt ↦ h (a, b) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab, hb, hlt⟩),
    fun h p hp ↦ by obtain ⟨_, h1, h2, h3⟩ := Finset.mem_filter.mp hp; exact h h1 h2 h3⟩

@[simp] theorem crossingNumber_zero (π : OneFactor 0) : crossingNumber π = 0 := by
  rw [crossingNumber_eq_card_lt_filter]
  exact Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr fun p _ ↦ Fin.elim0 p.1)

@[simp] theorem crossingNumber_one (π : OneFactor 1) : crossingNumber π = 0 := by
  rw [crossingNumber_eq_card_lt_filter]
  refine Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr fun p hp ↦ ?_)
  obtain ⟨_, h1, h2, h3⟩ := Finset.mem_filter.mp hp; have := (π p.2).isLt; omega

@[simp] theorem crossingNumber_stdOneFactor (n : ℕ) : crossingNumber (stdOneFactor n) = 0 := by
  rw [crossingNumber_eq_card_lt_filter]
  refine Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr fun p hp ↦ ?_)
  obtain ⟨_, h1, h2, _⟩ := Finset.mem_filter.mp hp
  rw [Fin.lt_def] at h1 h2; rw [val_stdOneFactor_apply] at h2
  rcases Nat.mod_two_eq_zero_or_one p.1.1 with ha | ha <;> simp [ha] at h2 <;> omega

/-- **Combinatorial sign** `sgn(π) = (-1) ^ crossingNumber π : ℤˣ` of a 1-factor `π`. -/
def oneFactorSign {n : ℕ} (π : OneFactor n) : ℤˣ := (-1 : ℤˣ) ^ crossingNumber π

/-- Definitional unfolding of `Matrix.oneFactorSign`. -/
theorem oneFactorSign_def {n : ℕ} (π : OneFactor n) :
    oneFactorSign π = (-1 : ℤˣ) ^ crossingNumber π := rfl

@[simp] theorem oneFactorSign_zero (π : OneFactor 0) : oneFactorSign π = 1 := by
  simp [oneFactorSign_def]
@[simp] theorem oneFactorSign_one (π : OneFactor 1) : oneFactorSign π = 1 := by
  simp [oneFactorSign_def]
@[simp] theorem oneFactorSign_stdOneFactor (n : ℕ) : oneFactorSign (stdOneFactor n) = 1 := by
  simp [oneFactorSign_def]
theorem oneFactorSign_mul_self {n : ℕ} (π : OneFactor n) :
    oneFactorSign π * oneFactorSign π = 1 := Int.units_mul_self (oneFactorSign π)

private lemma sign_eq_signAux {m : ℕ} (σ : _root_.Equiv.Perm (Fin m)) :
    _root_.Equiv.Perm.sign σ = _root_.Equiv.Perm.signAux σ := by
  induction σ using _root_.Equiv.Perm.swap_induction_on with
  | one => simp
  | swap_mul f x y hxy ih =>
    rw [map_mul, _root_.Equiv.Perm.signAux_mul, _root_.Equiv.Perm.sign_swap hxy,
      _root_.Equiv.Perm.signAux_swap hxy, ih]

private def invPairs {m : ℕ} (σ : _root_.Equiv.Perm (Fin m)) : Finset (Fin m × Fin m) :=
  Finset.univ.filter fun p ↦ p.1 < p.2 ∧ σ p.2 < σ p.1

private lemma sign_eq_pow_card_invPairs {m : ℕ} (σ : _root_.Equiv.Perm (Fin m)) :
    _root_.Equiv.Perm.sign σ = (-1 : ℤˣ) ^ (invPairs σ).card := by
  rw [sign_eq_signAux, _root_.Equiv.Perm.signAux]
  have hbij :
      (∏ x ∈ _root_.Equiv.Perm.finPairsLT m, if σ x.1 ≤ σ x.2 then (-1 : ℤˣ) else 1) =
        ∏ p ∈ Finset.univ.filter (fun p : Fin m × Fin m ↦ p.1 < p.2),
          if σ p.2 < σ p.1 then (-1 : ℤˣ) else 1 :=
    Finset.prod_bij (fun x _ ↦ (x.2, x.1))
      (fun x hx ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, _root_.Equiv.Perm.mem_finPairsLT.mp hx⟩)
      (fun ⟨_, _⟩ _ ⟨_, _⟩ _ h ↦ by cases h; rfl)
      (fun p hp ↦ ⟨⟨p.2, p.1⟩,
        _root_.Equiv.Perm.mem_finPairsLT.mpr (Finset.mem_filter.mp hp).2, rfl⟩)
      (fun x hx ↦ by
        simp [le_iff_lt_or_eq, σ.injective.ne (_root_.Equiv.Perm.mem_finPairsLT.mp hx).ne'])
  rw [hbij, Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const,
    Finset.filter_filter]; rfl

private lemma invPairs_structure_of_isPfaffianPerm {n : ℕ}
    {σ : _root_.Equiv.Perm (Fin (2 * n))} (hσ : IsPfaffianPerm σ)
    {p : Fin (2 * n) × Fin (2 * n)} (hp : p ∈ invPairs σ) :
    p.1.1 % 2 = 1 ∧ p.1.1 / 2 < p.2.1 / 2 := by
  obtain ⟨_, hij, hσji⟩ := Finset.mem_filter.mp hp
  let s₁ : Fin n := ⟨p.1.1 / 2, by omega⟩; let s₂ : Fin n := ⟨p.2.1 / 2, by omega⟩
  have hs_ne : s₁ ≠ s₂ := fun hs ↦ by
    have : p.1.1 / 2 = p.2.1 / 2 := congrArg Fin.val hs
    rw [show p.1 = ⟨2 * s₁.1, by omega⟩ from Fin.ext (by dsimp [s₁]; omega),
      show p.2 = ⟨2 * s₁.1 + 1, by omega⟩ from Fin.ext (by dsimp [s₁]; omega)] at hσji
    exact lt_asymm (hσ.1 s₁) hσji
  have hs_lt : s₁ < s₂ := lt_of_le_of_ne (Fin.le_def.mpr (Nat.div_le_div_right hij.le)) hs_ne
  refine ⟨?_, hs_lt⟩
  rcases Nat.mod_two_eq_zero_or_one p.1.1 with hm1 | hm1
  · exfalso
    have hi : p.1 = ⟨2 * s₁.1, by omega⟩ := Fin.ext (by dsimp [s₁]; omega)
    have h0 := hσ.2 s₁ s₂ hs_lt
    rcases Nat.mod_two_eq_zero_or_one p.2.1 with hm2 | hm2
    · rw [hi, show p.2 = ⟨2 * s₂.1, by omega⟩ from Fin.ext (by dsimp [s₂]; omega)] at hσji
      exact lt_asymm h0 hσji
    · rw [hi, show p.2 = ⟨2 * s₂.1 + 1, by omega⟩ from Fin.ext (by dsimp [s₂]; omega)] at hσji
      exact lt_asymm (h0.trans (hσ.1 s₂)) hσji
  · exact hm1

/-- **Fundamental Sign Theorem for 1-Factors.** For every Pfaffian matching permutation
`σ : Equiv.Perm (Fin (2 * n))` (`Matrix.IsPfaffianPerm σ`), `Equiv.Perm.sign σ` equals
`oneFactorSign (oneFactorOfPerm σ)`. -/
theorem sign_eq_oneFactorSign_oneFactorOfPerm {n : ℕ} {σ : _root_.Equiv.Perm (Fin (2 * n))}
    (hσ : IsPfaffianPerm σ) :
    _root_.Equiv.Perm.sign σ = oneFactorSign (oneFactorOfPerm σ) := by
  rw [sign_eq_pow_card_invPairs, oneFactorSign_def]
  let crossInv := (invPairs σ).filter fun p ↦ ¬ (p.1, stdOneFactor n p.2) ∈ invPairs σ
  let nestInv := (invPairs σ).filter fun p ↦ (p.1, stdOneFactor n p.2) ∈ invPairs σ
  have hpart : (invPairs σ).card = crossInv.card + nestInv.card :=
    (Finset.card_filter_add_card_filter_not _).symm.trans (add_comm _ _)
  have hnest_one : (-1 : ℤˣ) ^ nestInv.card = 1 := by
    rw [← Finset.prod_const]
    refine Finset.prod_involution (fun p _ ↦ (p.1, stdOneFactor n p.2))
      (fun _ _ ↦ Int.units_mul_self (-1))
      (fun p _ _ hfix ↦ (stdOneFactor n).apply_ne p.2 (congrArg Prod.snd hfix))
      (fun p hp ↦ by
        obtain ⟨hp1, hp2⟩ := Finset.mem_filter.mp hp
        exact Finset.mem_filter.mpr ⟨hp2, by rwa [(stdOneFactor n).apply_apply]⟩)
      (fun p _ ↦ Prod.ext rfl ((stdOneFactor n).apply_apply p.2))
  have heven (p : Fin (2 * n) × Fin (2 * n)) (hinv : p ∈ invPairs σ)
      (hnot : ¬ (p.1, stdOneFactor n p.2) ∈ invPairs σ) : p.2.1 % 2 = 0 := by
    obtain ⟨hm1, hs_lt⟩ := invPairs_structure_of_isPfaffianPerm hσ hinv
    obtain ⟨_, _, hσji⟩ := Finset.mem_filter.mp hinv
    rcases Nat.mod_two_eq_zero_or_one p.2.1 with hm2 | hm2
    · exact hm2
    · exfalso; let s₂ : Fin n := ⟨p.2.1 / 2, by omega⟩
      have hj : p.2 = ⟨2 * s₂.1 + 1, by omega⟩ := Fin.ext (by dsimp [s₂]; omega)
      have hstd : stdOneFactor n p.2 = ⟨2 * s₂.1, by omega⟩ := by rw [hj, stdOneFactor_odd]
      exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        by rw [hstd, Fin.lt_def]; dsimp [s₂]; omega,
        by rw [hstd]; exact (hσ.1 s₂).trans (hj ▸ hσji)⟩)
  have hcross_card : crossInv.card = crossingNumber (oneFactorOfPerm σ) := by
    rw [crossingNumber_eq_card_lt_filter]
    refine Finset.card_bij
      (fun p _ ↦ (σ ⟨2 * (p.1.1 / 2), by omega⟩, σ ⟨2 * (p.2.1 / 2), by omega⟩))
      (fun p hp ↦ ?_) (fun p₁ hp₁ p₂ hp₂ heq ↦ ?_) (fun q hq ↦ ?_)
    · obtain ⟨hp_inv, hp_not⟩ := Finset.mem_filter.mp hp
      obtain ⟨hm1, hs_lt⟩ := invPairs_structure_of_isPfaffianPerm hσ hp_inv
      obtain ⟨_, _, hσji⟩ := Finset.mem_filter.mp hp_inv
      have hm2 := heven p hp_inv hp_not
      let s₁ : Fin n := ⟨p.1.1 / 2, by omega⟩; let s₂ : Fin n := ⟨p.2.1 / 2, by omega⟩
      have hi : p.1 = ⟨2 * s₁.1 + 1, by omega⟩ := Fin.ext (by dsimp [s₁]; omega)
      have hj : p.2 = ⟨2 * s₂.1, by omega⟩ := Fin.ext (by dsimp [s₂]; omega)
      have hstd : stdOneFactor n p.2 = ⟨2 * s₂.1 + 1, by omega⟩ := by rw [hj, stdOneFactor_even]
      have hnot_lt : ¬ σ ⟨2 * s₂.1 + 1, by omega⟩ < σ p.1 := fun hlt ↦
        hp_not (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          by rw [hi, hstd, Fin.lt_def]; dsimp [s₁, s₂]; omega, by rwa [hstd]⟩)
      have hlt3 : σ ⟨2 * s₁.1 + 1, by omega⟩ < σ ⟨2 * s₂.1 + 1, by omega⟩ :=
        lt_of_le_of_ne (not_lt.mp (hi ▸ hnot_lt))
          (σ.injective.ne (Fin.ne_of_val_ne (by dsimp [s₁, s₂]; omega)))
      have he1 : (⟨2 * (p.1.1 / 2), by omega⟩ : Fin (2 * n)) = ⟨2 * s₁.1, by omega⟩ := rfl
      have he2 : (⟨2 * (p.2.1 / 2), by omega⟩ : Fin (2 * n)) = ⟨2 * s₂.1, by omega⟩ := rfl
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hσ.2 s₁ s₂ hs_lt,
        by rw [he1, oneFactorOfPerm_apply_even]; simpa [hi, hj] using hσji,
        by rw [he1, he2, oneFactorOfPerm_apply_even, oneFactorOfPerm_apply_even]; exact hlt3⟩
    · obtain ⟨hp₁_inv, hp₁_not⟩ := Finset.mem_filter.mp hp₁
      obtain ⟨hp₂_inv, hp₂_not⟩ := Finset.mem_filter.mp hp₂
      have hm1₁ := (invPairs_structure_of_isPfaffianPerm hσ hp₁_inv).1
      have hm1₂ := (invPairs_structure_of_isPfaffianPerm hσ hp₂_inv).1
      have hm2₁ := heven p₁ hp₁_inv hp₁_not; have hm2₂ := heven p₂ hp₂_inv hp₂_not
      have hdiv1 := congrArg Fin.val (σ.injective (congrArg Prod.fst heq))
      have hdiv2 := congrArg Fin.val (σ.injective (congrArg Prod.snd heq))
      dsimp at hdiv1 hdiv2; exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
    · obtain ⟨_, hq1, hq2, hq3⟩ := Finset.mem_filter.mp hq
      let π := oneFactorOfPerm σ; have hperm := permOfOneFactor_oneFactorOfPerm hσ
      have hget (x : Fin (2 * n)) (hx : x < π x) : ∃ s : Fin n, σ ⟨2 * s.1, by omega⟩ = x := by
        obtain ⟨s, hs⟩ : x ∈ Set.range (π.leftEndpoints.orderEmbOfFin π.card_leftEndpoints) := by
          rw [Finset.range_orderEmbOfFin]; exact OneFactor.mem_leftEndpoints.mpr hx
        exact ⟨s, by rw [← hperm, permOfOneFactor_even, hs]⟩
      obtain ⟨s₁, hs₁⟩ := hget q.1 (hq1.trans hq2); obtain ⟨s₂, hs₂⟩ := hget q.2 (hq2.trans hq3)
      have hs_lt : s₁ < s₂ := by
        rcases lt_trichotomy s₁ s₂ with h | rfl | h
        · exact h
        · rw [← hs₁, ← hs₂] at hq1; exact (lt_irrefl _ hq1).elim
        · exact (lt_asymm (hs₁ ▸ hs₂ ▸ hq1) (hσ.2 s₂ s₁ h)).elim
      let p : Fin (2 * n) × Fin (2 * n) := (⟨2 * s₁.1 + 1, by omega⟩, ⟨2 * s₂.1, by omega⟩)
      have hπ1 : π q.1 = σ ⟨2 * s₁.1 + 1, by omega⟩ := hs₁ ▸ oneFactorOfPerm_apply_even σ s₁
      have hπ2 : π q.2 = σ ⟨2 * s₂.1 + 1, by omega⟩ := hs₂ ▸ oneFactorOfPerm_apply_even σ s₂
      refine ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, ?_⟩, ?_⟩
      · rw [Fin.lt_def]; dsimp [p]; have : s₁.1 < s₂.1 := hs_lt; omega
      · dsimp [p]; rw [hs₂, ← hπ1]; exact hq2
      · intro hbad; obtain ⟨_, _, hbad_lt⟩ := Finset.mem_filter.mp hbad; dsimp [p] at hbad_lt
        rw [stdOneFactor_even, ← hπ2, ← hπ1] at hbad_lt; exact lt_asymm hq3 hbad_lt
      · exact Prod.ext ((congrArg σ (Fin.ext (by dsimp [p]; omega))).trans hs₁)
          ((congrArg σ (Fin.ext (by dsimp [p]; omega))).trans hs₂)
  rw [hpart, pow_add, hnest_one, mul_one, hcross_card]

@[simp] theorem sign_permOfOneFactor {n : ℕ} (π : OneFactor n) :
    _root_.Equiv.Perm.sign (permOfOneFactor π) = oneFactorSign π := by
  simpa using sign_eq_oneFactorSign_oneFactorOfPerm (isPfaffianPerm_permOfOneFactor π)

/-- **Block-unordered sign theorem.** If `τ : Equiv.Perm (Fin (2 * n))` orders every consecutive
pair `τ(2s) < τ(2s + 1)`, then `Equiv.Perm.sign τ = oneFactorSign (oneFactorOfPerm τ)`. -/
theorem sign_eq_oneFactorSign_of_pair_lt {n : ℕ} {τ : _root_.Equiv.Perm (Fin (2 * n))}
    (hτ : ∀ s : Fin n, τ ⟨2 * s.1, by omega⟩ < τ ⟨2 * s.1 + 1, by omega⟩) :
    _root_.Equiv.Perm.sign τ = oneFactorSign (oneFactorOfPerm τ) := by
  let π := oneFactorOfPerm τ; let σ := permOfOneFactor π
  have hσ : IsPfaffianPerm σ := isPfaffianPerm_permOfOneFactor π
  have hσ_π : oneFactorOfPerm σ = π := oneFactorOfPerm_permOfOneFactor π
  have hexists_idx :
      ∀ s : Fin n, ∃ t : Fin n, σ ⟨2 * t.1, by omega⟩ = τ ⟨2 * s.1, by omega⟩ := fun s ↦ by
    obtain ⟨t, ht⟩ : τ ⟨2 * s.1, by omega⟩ ∈
        Set.range (π.leftEndpoints.orderEmbOfFin π.card_leftEndpoints) := by
      rw [Finset.range_orderEmbOfFin]
      exact OneFactor.mem_leftEndpoints.mpr (by rw [oneFactorOfPerm_apply_even]; exact hτ s)
    exact ⟨t, by rw [show σ ⟨2 * t.1, by omega⟩ = _ from permOfOneFactor_even π t, ht]⟩
  choose f hf using hexists_idx
  have hf_inj : Function.Injective f := fun s₁ s₂ hs ↦ by
    have h := (hf s₁).symm.trans ((congrArg (fun t : Fin n ↦ σ ⟨2 * t.1, by omega⟩) hs).trans
      (hf s₂))
    have hv := congrArg Fin.val (τ.injective h); exact Fin.ext (by dsimp at hv; omega)
  let β : _root_.Equiv.Perm (Fin n) :=
    Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)
  let e : Fin n × Fin 2 ≃ Fin (2 * n) :=
    { toFun := fun p ↦ ⟨2 * p.1.1 + p.2.1, by omega⟩
      invFun := fun i ↦ (⟨i.1 / 2, by omega⟩, ⟨i.1 % 2, by omega⟩)
      left_inv := fun ⟨s, r⟩ ↦ Prod.ext (Fin.ext (by fin_cases r <;> (dsimp; omega)))
        (Fin.ext (by fin_cases r <;> (dsimp; omega)))
      right_inv := fun i ↦ Fin.ext (by dsimp; omega) }
  let γ : _root_.Equiv.Perm (Fin (2 * n)) := e.permCongr (Equiv.prodCongrLeft fun _ : Fin 2 ↦ β)
  have hτ_eq : τ = σ * γ := by
    ext i; obtain ⟨⟨s, r⟩, rfl⟩ := e.surjective i
    rw [_root_.Equiv.Perm.mul_apply, show γ (e (s, r)) = e (β s, r) by
      simp [γ, Equiv.permCongr_apply, Equiv.prodCongrLeft_apply]]
    fin_cases r
    · exact congrArg Fin.val ((hf s).symm.trans (congrArg σ (Fin.ext (by dsimp [e, β]))))
    · have heven : σ ⟨2 * (β s).1, by omega⟩ = τ ⟨2 * s.1, by omega⟩ := hf s
      have hodd : τ ⟨2 * s.1 + 1, by omega⟩ = σ ⟨2 * (β s).1 + 1, by omega⟩ := by
        calc τ ⟨2 * s.1 + 1, by omega⟩
            = π (τ ⟨2 * s.1, by omega⟩) := (oneFactorOfPerm_apply_even τ s).symm
          _ = oneFactorOfPerm σ (σ ⟨2 * (β s).1, by omega⟩) := by rw [hσ_π, heven]
          _ = σ ⟨2 * (β s).1 + 1, by omega⟩ := oneFactorOfPerm_apply_even σ (β s)
      exact congrArg Fin.val ((congrArg τ (Fin.ext (by dsimp [e]))).trans
        (hodd.trans (congrArg σ (Fin.ext (by dsimp [e])))))
  have hsign_γ : _root_.Equiv.Perm.sign γ = 1 := by
    rw [_root_.Equiv.Perm.sign_permCongr, _root_.Equiv.Perm.sign_prodCongrLeft, Fin.prod_univ_two]
    exact Int.units_mul_self (_root_.Equiv.Perm.sign β)
  rw [show _root_.Equiv.Perm.sign τ = _root_.Equiv.Perm.sign σ by
      rw [hτ_eq, map_mul, hsign_γ, mul_one],
    sign_eq_oneFactorSign_oneFactorOfPerm hσ, hσ_π]

end CrossingAndSign

/-! ### 3. Graphic 1-Factor Pfaffian and Equivalence with Divided-Power Pfaffian -/

section OneFactorPfaffian

/-- **Graphic 1-factor Pfaffian** of a `2n × 2n` matrix `M` over a commutative ring `R`, defined
as `∑ π : OneFactor n, (oneFactorSign π : R) * ∏ p ∈ π.arcSet, M p.1 p.2`. -/
def oneFactorPfaffian {R : Type*} [CommRing R] {n : ℕ}
    (M : _root_.Matrix (Fin (2 * n)) (Fin (2 * n)) R) : R :=
  ∑ π : OneFactor n, (oneFactorSign π : R) * ∏ p ∈ π.arcSet, M p.1 p.2

/-- Definitional unfolding of `Matrix.oneFactorPfaffian`. -/
theorem oneFactorPfaffian_def {R : Type*} [CommRing R] {n : ℕ}
    (M : _root_.Matrix (Fin (2 * n)) (Fin (2 * n)) R) :
    oneFactorPfaffian M =
      ∑ π : OneFactor n, (oneFactorSign π : R) * ∏ p ∈ π.arcSet, M p.1 p.2 := rfl

/-- Reindexing the product over `(oneFactorOfPerm σ).arcSet` for a Pfaffian matching permutation
`σ` as the product over `s : Fin n` of `(σ (2s), σ (2s + 1))`. -/
theorem prod_arcSet_oneFactorOfPerm {α : Type*} [CommMonoid α] {n : ℕ}
    {σ : _root_.Equiv.Perm (Fin (2 * n))} (hσ : IsPfaffianPerm σ)
    (g : Fin (2 * n) → Fin (2 * n) → α) :
    ∏ p ∈ (oneFactorOfPerm σ).arcSet, g p.1 p.2 =
      ∏ s : Fin n, g (σ ⟨2 * s.1, by omega⟩) (σ ⟨2 * s.1 + 1, by omega⟩) := by
  symm
  refine Finset.prod_bij (fun s _ ↦ (σ ⟨2 * s.1, by omega⟩, σ ⟨2 * s.1 + 1, by omega⟩))
    (fun s _ ↦ OneFactor.mem_arcSet.mpr ⟨hσ.1 s, oneFactorOfPerm_apply_even σ s⟩)
    (fun s₁ _ s₂ _ heq ↦ Fin.ext (by
      have hv := congrArg Fin.val (σ.injective (congrArg Prod.fst heq)); dsimp at hv; omega))
    (fun p hp ↦ ?_) (fun _ _ ↦ rfl)
  obtain ⟨hlt, heq⟩ := OneFactor.mem_arcSet.mp hp; obtain ⟨k, hk⟩ := σ.surjective p.1
  let s : Fin n := ⟨k.1 / 2, by omega⟩
  rcases Nat.mod_two_eq_zero_or_one k.1 with hm | hm
  · rw [show k = ⟨2 * s.1, by omega⟩ from Fin.ext (by dsimp [s]; omega)] at hk
    exact ⟨s, Finset.mem_univ s,
      Prod.ext hk (by rw [← heq, ← hk, oneFactorOfPerm_apply_even])⟩
  · exfalso; rw [show k = ⟨2 * s.1 + 1, by omega⟩ from Fin.ext (by dsimp [s]; omega)] at hk
    rw [← heq, ← hk, oneFactorOfPerm_apply_odd] at hlt; exact lt_asymm hlt (hσ.1 s)

/-- **Equivalence of the 1-Factor Pfaffian and the Alternating Divided-Power Pfaffian.** For every
`2n × 2n` alternating matrix `M` over `R`, `oneFactorPfaffian M = hM.pfaffian`. -/
theorem IsAlternating.oneFactorPfaffian_eq_pfaffian {R : Type*} [CommRing R] {n : ℕ}
    {M : _root_.Matrix (Fin (2 * n)) (Fin (2 * n)) R} (hM : M.IsAlternating) :
    oneFactorPfaffian M = hM.pfaffian := by
  rw [PaperLib.Matrix.IsAlternating.pfaffian_eq_sum_isPfaffianPerm hM, oneFactorPfaffian_def]
  have hsub :
      (∑ σ : _root_.Equiv.Perm (Fin (2 * n)) with IsPfaffianPerm σ,
          (_root_.Equiv.Perm.sign σ : R) *
            ∏ s : Fin n, M (σ ⟨2 * s.1, by omega⟩) (σ ⟨2 * s.1 + 1, by omega⟩)) =
        ∑ σ : {σ : _root_.Equiv.Perm (Fin (2 * n)) // IsPfaffianPerm σ},
          (_root_.Equiv.Perm.sign σ.1 : R) *
            ∏ s : Fin n, M (σ.1 ⟨2 * s.1, by omega⟩) (σ.1 ⟨2 * s.1 + 1, by omega⟩) :=
    Finset.sum_subtype (Finset.univ.filter IsPfaffianPerm) (fun _ ↦ by simp) _
  rw [hsub, ← Equiv.sum_comp oneFactorEquivIsPfaffianPerm]
  refine Finset.sum_congr rfl fun π _ ↦ ?_
  have hprod := prod_arcSet_oneFactorOfPerm (isPfaffianPerm_permOfOneFactor π) (fun i j ↦ M i j)
  rw [oneFactorOfPerm_permOfOneFactor] at hprod
  simp only [coe_oneFactorEquivIsPfaffianPerm_apply, sign_permOfOneFactor, hprod]

/-- Because both `Matrix.oneFactorPfaffian` and `Matrix.pfaffian` depend only on strictly
upper-triangular entries, `oneFactorPfaffian M = M.pfaffian` holds for every `2n × 2n` matrix `M`
over a commutative ring `R`. -/
theorem oneFactorPfaffian_eq_pfaffian {R : Type*} [CommRing R] {n : ℕ}
    (M : _root_.Matrix (Fin (2 * n)) (Fin (2 * n)) R) :
    oneFactorPfaffian M = M.pfaffian := by
  let U := ofStrictUpper (strictUpperOfMatrix M)
  have hU : U.IsAlternating := isAlternating_ofStrictUpper _
  have h1 : oneFactorPfaffian M = oneFactorPfaffian U := by
    rw [oneFactorPfaffian_def, oneFactorPfaffian_def]
    refine Finset.sum_congr rfl fun π _ ↦ congrArg _ (Finset.prod_congr rfl fun p hp ↦ ?_)
    exact (ofStrictUpper_apply_of_lt (strictUpperOfMatrix M)
      ⟨p, (OneFactor.mem_arcSet.mp hp).1⟩).symm
  let S_full : EvenFinset (2 * n) := ⟨Finset.univ, ⟨n, by simp; ring⟩⟩
  have hid (M' : _root_.Matrix (Fin (2 * n)) (Fin (2 * n)) R) :
      principalSubPfaffian M' S_full = M'.pfaffian := by
    rw [principalSubPfaffian_eq_of_strictMono M' S_full strictMono_id (fun _ ↦ Finset.mem_univ _)
      (by simp [S_full]), submatrix_id_id]
  rw [h1, IsAlternating.oneFactorPfaffian_eq_pfaffian hU,
    PaperLib.Matrix.IsAlternating.pfaffian_eq_pfaffian hU, ← hid U, ← hid M,
    principalSubPfaffian_ofStrictUpper_strictUpperOfMatrix]

@[simp] theorem oneFactorPfaffian_zero_dim {R : Type*} [CommRing R]
    (M : _root_.Matrix (Fin (2 * 0)) (Fin (2 * 0)) R) : oneFactorPfaffian M = 1 := by
  rw [oneFactorPfaffian_eq_pfaffian, pfaffian_zero_dim]

/-- The 1-factor Pfaffian of any `2 × 2` matrix `M` equals `M 0 1`. -/
theorem oneFactorPfaffian_fin_two {R : Type*} [CommRing R]
    (M : _root_.Matrix (Fin (2 * 1)) (Fin (2 * 1)) R) : oneFactorPfaffian M = M 0 1 := by
  rw [oneFactorPfaffian_eq_pfaffian, pfaffian_fin_two]

/-- Explicit `4 × 4` formula for `Matrix.oneFactorPfaffian`. -/
theorem oneFactorPfaffian_fin_four {R : Type*} [CommRing R]
    (M : _root_.Matrix (Fin (2 * 2)) (Fin (2 * 2)) R) :
    oneFactorPfaffian M = M 0 1 * M 2 3 - M 0 2 * M 1 3 + M 0 3 * M 1 2 := by
  rw [oneFactorPfaffian_eq_pfaffian, pfaffian_fin_four]

end OneFactorPfaffian

end Matrix

end Papers.arxiv_2404_00281
