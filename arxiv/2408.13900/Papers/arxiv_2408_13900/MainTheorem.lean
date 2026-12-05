module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leo Gitin, "Undecidability of expansions of
   Laurent series fields by cyclic discrete subgroups", arXiv:2408.13900 (v1),
   https://arxiv.org/abs/2408.13900v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.ModelTheory.Algebra.LaurentValuationRing
public import PaperLib.ModelTheory.Decidability.PDivisibilityCoding
public import Mathlib.Algebra.Field.ZMod
public import Papers.arxiv_2408_13900.PDivCoding
import Mathlib.Algebra.CharP.Algebra
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Main Undecidability Theorems, Pheidas' Theorem, and Subring Generalization

This module proves the main undecidability theorems for Leo Gitin, *Undecidability of expansions
of Laurent series fields by cyclic discrete subgroups* (`arXiv:2408.13900v1`), under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source correspondence

- Pheidas' Theorem (`intro:pheidas_result`, `main.tex`, lines 85–88):
  `pheidas_isExistentiallyUndecidable_posPowers` and `pheidas_isExistentiallyUndecidable_zpowers`
  (with complete-theory undecidability corollaries).
- Valuation-ring intersection and existential definability (`main.tex`, lines 88, 274):
  `zpowersSet_inter_range_ofPowerSeries_eq`, `zpowersSet_inter_range_ofPowerSeries_eq_insert`,
  `zpowersSet_inter_range_ofPowerSeries_sdiff_one`, `nonnegPowersFormulaFromZPowers`, and
  `posPowersFormulaFromZPowers`.
- Main Theorem (`main.tex`, lines 89–91, 270–276):
  `isExistentiallyUndecidable_laurentSeries_zpowers`,
  `isUndecidable_completeTheory_laurentSeries_zpowers`,
  `isExistentiallyUndecidable_laurentSeries_posPowers`, and
  `isUndecidable_completeTheory_laurentSeries_posPowers`.
- Remark 10 (`rem:generalise`, `main.tex`, lines 278–280):
  `isExistentiallyUndecidable_subring_posPowers`, `isUndecidable_completeTheory_subring_posPowers`,
  `polyToLaurentSeries`, `polyToLaurentSeries_injective`,
  `isExistentiallyUndecidable_intermediateRing_posPowers`, and
  `pheidas_isExistentiallyUndecidable_intermediateRing_posPowers`.
-/

public section

namespace Papers.arxiv_2408_13900

open FirstOrder FirstOrder.Language
open scoped Polynomial Papers.arxiv_2408_13900

/-! ### 1. Private Syntax, Prenex, and Expansion-Language Term Helpers -/

private lemma realize_bdVar {L : Language} {M : Type*} [L.Structure M] {α : Type*} {n : ℕ}
    (v : α → M) (xs : Fin n → M) (k : Fin n) :
    Term.realize (Sum.elim v xs) (&k : L.Term (α ⊕ Fin n)) = xs k :=
  rfl

private lemma isQF_onBoundedFormula {L L' : Language} (g : L →ᴸ L') {α : Type*} {k : ℕ}
    {φ : L.BoundedFormula α k} (h : φ.IsQF) :
    (g.onBoundedFormula φ).IsQF := by
  induction h with
  | falsum => exact BoundedFormula.isQF_bot
  | of_isAtomic ha =>
    cases ha with
    | equal _ _ => exact (BoundedFormula.IsAtomic.equal _ _).isQF
    | rel _ _ => exact (BoundedFormula.IsAtomic.rel _ _).isQF
  | imp _ _ ih₁ ih₂ => exact ih₁.imp ih₂

private lemma isExistential_onBoundedFormula {L L' : Language} (g : L →ᴸ L') {α : Type*}
    {k : ℕ} {φ : L.BoundedFormula α k} (h : φ.IsExistential) :
    (g.onBoundedFormula φ).IsExistential := by
  induction h with
  | of_isQF hqf => exact (isQF_onBoundedFormula g hqf).isExistential
  | ex _ ih => exact ih.ex

private lemma isExistential_relabel {L : Language} {α β : Type*} {m n : ℕ}
    {φ : L.BoundedFormula α m} (h : φ.IsExistential) (f : α → β ⊕ Fin n) :
    (φ.relabel f).IsExistential := by
  induction h with
  | of_isQF hqf => exact (hqf.relabel f).isExistential
  | ex _ ih => simpa using ih.ex

private lemma isExistential_castLE {L : Language} {α : Type*} {l : ℕ}
    {φ : L.BoundedFormula α l} (hφ : φ.IsExistential) :
    ∀ {n : ℕ} {h : l ≤ n}, (φ.castLE h).IsExistential := by
  induction hφ with
  | of_isQF hqf => intro _ _; exact hqf.castLE.isExistential
  | ex _ ih => intro _ _; exact (ih (h := by omega)).ex

private lemma isUniversal_castLE {L : Language} {α : Type*} {l : ℕ}
    {φ : L.BoundedFormula α l} (hφ : φ.IsUniversal) :
    ∀ {n : ℕ} {h : l ≤ n}, (φ.castLE h).IsUniversal := by
  induction hφ with
  | of_isQF hqf => intro _ _; exact hqf.castLE.isUniversal
  | all _ ih => intro _ _; exact (ih (h := by omega)).all

private lemma isExistential_liftAt {L : Language} {α : Type*} {k m l : ℕ}
    {φ : L.BoundedFormula α l} (hφ : φ.IsExistential) :
    (φ.liftAt k m).IsExistential := by
  induction hφ with
  | of_isQF hqf => exact hqf.liftAt.isExistential
  | ex _ ih => exact (isExistential_castLE ih).ex

private lemma isUniversal_liftAt {L : Language} {α : Type*} {k m l : ℕ}
    {φ : L.BoundedFormula α l} (hφ : φ.IsUniversal) :
    (φ.liftAt k m).IsUniversal := by
  induction hφ with
  | of_isQF hqf => exact hqf.liftAt.isUniversal
  | all _ ih => exact (isUniversal_castLE ih).all

private lemma isExistential_toPrenexImpRight {L : Language} {α : Type*} {n : ℕ}
    {φ ψ : L.BoundedFormula α n} (hφ : φ.IsQF) (hψ : ψ.IsExistential) :
    (φ.toPrenexImpRight ψ).IsExistential := by
  induction hψ with
  | of_isQF hqf =>
    rw [hqf.toPrenexImpRight]
    exact (hφ.imp hqf).isExistential
  | ex _ ih => exact (ih hφ.liftAt).ex

private lemma isUniversal_toPrenexImpRight {L : Language} {α : Type*} {n : ℕ}
    {φ ψ : L.BoundedFormula α n} (hφ : φ.IsQF) (hψ : ψ.IsUniversal) :
    (φ.toPrenexImpRight ψ).IsUniversal := by
  induction hψ with
  | of_isQF hqf =>
    rw [hqf.toPrenexImpRight]
    exact (hφ.imp hqf).isUniversal
  | all _ ih => exact (ih hφ.liftAt).all

private lemma isUniversal_toPrenexImp {L : Language} {α : Type*} {n : ℕ}
    {φ ψ : L.BoundedFormula α n} (hφ : φ.IsExistential) (hψ : ψ.IsUniversal) :
    (φ.toPrenexImp ψ).IsUniversal := by
  revert ψ
  induction hφ with
  | of_isQF hqf =>
    intro ψ hψ
    rw [hqf.toPrenexImp]
    exact isUniversal_toPrenexImpRight hqf hψ
  | ex _ ih =>
    intro ψ hψ
    exact (ih (isUniversal_liftAt hψ)).all

private lemma isExistential_toPrenexImp {L : Language} {α : Type*} {n : ℕ}
    {φ ψ : L.BoundedFormula α n} (hφ : φ.IsUniversal) (hψ : ψ.IsExistential) :
    (φ.toPrenexImp ψ).IsExistential := by
  revert ψ
  induction hφ with
  | of_isQF hqf =>
    intro ψ hψ
    rw [hqf.toPrenexImp]
    exact isExistential_toPrenexImpRight hqf hψ
  | all _ ih =>
    intro ψ hψ
    exact (ih (isExistential_liftAt hψ)).ex

private lemma isQF_toPrenex_of_isQF {L : Language} {α : Type*} {n : ℕ}
    {φ : L.BoundedFormula α n} (hφ : φ.IsQF) :
    φ.toPrenex.IsQF := by
  induction hφ with
  | falsum => exact BoundedFormula.isQF_bot
  | of_isAtomic ha =>
    cases ha with
    | equal _ _ => exact (BoundedFormula.IsAtomic.equal _ _).isQF
    | rel _ _ => exact (BoundedFormula.IsAtomic.rel _ _).isQF
  | imp _ _ ih₁ ih₂ =>
    change (BoundedFormula.toPrenexImp _ _).IsQF
    rw [ih₁.toPrenexImp, ih₂.toPrenexImpRight]
    exact ih₁.imp ih₂

private lemma isExistential_toPrenex {L : Language} {α : Type*} {n : ℕ}
    {φ : L.BoundedFormula α n} (hφ : φ.IsExistential) :
    φ.toPrenex.IsExistential := by
  induction hφ with
  | of_isQF hqf => exact (isQF_toPrenex_of_isQF hqf).isExistential
  | @ex m ψ _ ih =>
    change ((ψ.toPrenex.toPrenexImp ⊥).all.toPrenexImp ⊥).IsExistential
    exact isExistential_toPrenexImp
      (isUniversal_toPrenexImp ih BoundedFormula.isQF_bot.isUniversal).all
      BoundedFormula.isQF_bot.isExistential

private lemma isExistential_toPrenex_inf {L : Language} {α : Type*} {n : ℕ}
    {φ ψ : L.BoundedFormula α n} (hφ : φ.IsExistential) (hψ : ψ.IsExistential) :
    (φ ⊓ ψ).toPrenex.IsExistential := by
  change ((φ.toPrenex.toPrenexImp (ψ.toPrenex.toPrenexImp ⊥)).toPrenexImp ⊥).IsExistential
  have h1 : (ψ.toPrenex.toPrenexImp ⊥).IsUniversal :=
    isUniversal_toPrenexImp (isExistential_toPrenex hψ) BoundedFormula.isQF_bot.isUniversal
  have h2 : (φ.toPrenex.toPrenexImp (ψ.toPrenex.toPrenexImp ⊥)).IsUniversal :=
    isUniversal_toPrenexImp (isExistential_toPrenex hφ) h1
  exact isExistential_toPrenexImp h2 BoundedFormula.isQF_bot.isExistential

private lemma isQF_toFormula {L : Language} {α : Type*} {n : ℕ}
    {φ : L.BoundedFormula α n} (h : φ.IsQF) :
    φ.toFormula.IsQF := by
  induction h with
  | falsum => exact BoundedFormula.isQF_bot
  | of_isAtomic ha =>
    cases ha with
    | equal _ _ => exact (BoundedFormula.IsAtomic.equal _ _).isQF
    | rel _ _ => exact (BoundedFormula.IsAtomic.rel _ _).isQF
  | imp _ _ ih₁ ih₂ => exact ih₁.imp ih₂

private lemma isExistential_toFormula {L : Language} {α : Type*} {n : ℕ}
    {φ : L.BoundedFormula α n} (h : φ.IsExistential) :
    φ.toFormula.IsExistential := by
  induction h with
  | of_isQF hqf => exact (isQF_toFormula hqf).isExistential
  | @ex m ψ _ ih =>
    have hre := isExistential_relabel ih
      (Sum.elim (Sum.inl ∘ Sum.inl) (Sum.map Sum.inr id ∘ finSumFinEquiv.symm))
    exact hre.ex

private def evalAtVar {L : Language} {n : ℕ} (i : Fin n)
    (φ : L.BoundedFormula Empty 1) : L.BoundedFormula Empty n :=
  BoundedFormula.relabel (n := n) (Sum.elim Empty.elim (fun _ ↦ Sum.inr i)) φ.toFormula

private lemma isExistential_evalAtVar {L : Language} {n : ℕ} (i : Fin n)
    {φ : L.BoundedFormula Empty 1} (h : φ.IsExistential) :
    (evalAtVar i φ).IsExistential :=
  isExistential_relabel (isExistential_toFormula h) _

private lemma realize_evalAtVar {L : Language} {M : Type*} [L.Structure M] {n : ℕ}
    (i : Fin n) (φ : L.BoundedFormula Empty 1) (xs : Fin n → M) :
    (evalAtVar i φ).Realize Empty.elim xs ↔ φ.Realize Empty.elim ![xs i] := by
  have h0 : xs ∘ Fin.natAdd n = (default : Fin 0 → M) := Subsingleton.elim _ _
  rw [evalAtVar, BoundedFormula.realize_relabel, h0]
  change Formula.Realize φ.toFormula _ ↔ _
  rw [BoundedFormula.realize_toFormula]
  have h1 : (Sum.elim Empty.elim (xs ∘ Fin.castAdd 0) ∘
      Sum.elim Empty.elim (fun _ : Fin 1 ↦ Sum.inr i)) ∘ Sum.inl = Empty.elim := by
    ext e; exact e.elim
  have h2 : (Sum.elim Empty.elim (xs ∘ Fin.castAdd 0) ∘
      Sum.elim Empty.elim (fun _ : Fin 1 ↦ Sum.inr i)) ∘ Sum.inr = ![xs i] := by
    ext j; fin_cases j; rfl
  rw [h1, h2]

private def cpConst {γ : Type*} : ringConstPredLang.Term γ :=
  Term.func (Sum.inr ConstPredFunc.const) Fin.elim0

private def cpZero {γ : Type*} : ringConstPredLang.Term γ :=
  Term.func (Sum.inl FirstOrder.Ring.zeroFunc) Fin.elim0

private def cpOne {γ : Type*} : ringConstPredLang.Term γ :=
  Term.func (Sum.inl FirstOrder.Ring.oneFunc) Fin.elim0

private def cpAdd {γ : Type*} (t₁ t₂ : ringConstPredLang.Term γ) :
    ringConstPredLang.Term γ :=
  Term.func (Sum.inl FirstOrder.Ring.addFunc) ![t₁, t₂]

private def cpMul {γ : Type*} (t₁ t₂ : ringConstPredLang.Term γ) :
    ringConstPredLang.Term γ :=
  Term.func (Sum.inl FirstOrder.Ring.mulFunc) ![t₁, t₂]

private def cpNeg {γ : Type*} (t : ringConstPredLang.Term γ) :
    ringConstPredLang.Term γ :=
  Term.func (Sum.inl FirstOrder.Ring.negFunc) ![t]

private def cpSub {γ : Type*} (t₁ t₂ : ringConstPredLang.Term γ) :
    ringConstPredLang.Term γ :=
  cpAdd t₁ (cpNeg t₂)

private def cpPow {γ : Type*} (t : ringConstPredLang.Term γ) : ℕ → ringConstPredLang.Term γ
  | 0 => cpOne
  | n + 1 => cpMul (cpPow t n) t

private def cpPred {n : ℕ} (t : ringConstPredLang.Term (Empty ⊕ Fin n)) :
    ringConstPredLang.BoundedFormula Empty n :=
  BoundedFormula.rel (Sum.inr ConstPredRel.pred) ![t]

private lemma realize_cpConst {R : Type*} [Ring R] (α : R) (S : Set R) {γ : Type*}
    (v : γ → R) :
    @Term.realize ringConstPredLang R (ringConstPredStructure R α S) γ v cpConst = α := by
  change @Structure.funMap ringConstPredLang R (ringConstPredStructure R α S) 0
    (Sum.inr ConstPredFunc.const) _ = α
  exact ringConstPredStructure_funMap_const R α S _

private lemma realize_cpZero {R : Type*} [Ring R] (α : R) (S : Set R) {γ : Type*}
    (v : γ → R) :
    @Term.realize ringConstPredLang R (ringConstPredStructure R α S) γ v cpZero = 0 := by
  change @Structure.funMap ringConstPredLang R (ringConstPredStructure R α S) 0
    (Sum.inl FirstOrder.Ring.zeroFunc) _ = 0
  rw [ringConstPredStructure_funMap_inl]
  exact (FirstOrder.Ring.compatibleRingOfRing R).funMap_zero _

private lemma realize_cpOne {R : Type*} [Ring R] (α : R) (S : Set R) {γ : Type*}
    (v : γ → R) :
    @Term.realize ringConstPredLang R (ringConstPredStructure R α S) γ v cpOne = 1 := by
  change @Structure.funMap ringConstPredLang R (ringConstPredStructure R α S) 0
    (Sum.inl FirstOrder.Ring.oneFunc) _ = 1
  rw [ringConstPredStructure_funMap_inl]
  exact (FirstOrder.Ring.compatibleRingOfRing R).funMap_one _

private lemma realize_cpAdd {R : Type*} [Ring R] (α : R) (S : Set R) {γ : Type*}
    (t₁ t₂ : ringConstPredLang.Term γ) (v : γ → R) :
    @Term.realize ringConstPredLang R (ringConstPredStructure R α S) γ v (cpAdd t₁ t₂) =
      @Term.realize ringConstPredLang R (ringConstPredStructure R α S) γ v t₁ +
        @Term.realize ringConstPredLang R (ringConstPredStructure R α S) γ v t₂ := by
  change @Structure.funMap ringConstPredLang R (ringConstPredStructure R α S) 2
    (Sum.inl FirstOrder.Ring.addFunc) _ = _
  rw [ringConstPredStructure_funMap_inl]
  exact (FirstOrder.Ring.compatibleRingOfRing R).funMap_add _

private lemma realize_cpMul {R : Type*} [Ring R] (α : R) (S : Set R) {γ : Type*}
    (t₁ t₂ : ringConstPredLang.Term γ) (v : γ → R) :
    @Term.realize ringConstPredLang R (ringConstPredStructure R α S) γ v (cpMul t₁ t₂) =
      @Term.realize ringConstPredLang R (ringConstPredStructure R α S) γ v t₁ *
        @Term.realize ringConstPredLang R (ringConstPredStructure R α S) γ v t₂ := by
  change @Structure.funMap ringConstPredLang R (ringConstPredStructure R α S) 2
    (Sum.inl FirstOrder.Ring.mulFunc) _ = _
  rw [ringConstPredStructure_funMap_inl]
  exact (FirstOrder.Ring.compatibleRingOfRing R).funMap_mul _

private lemma realize_cpNeg {R : Type*} [Ring R] (α : R) (S : Set R) {γ : Type*}
    (t : ringConstPredLang.Term γ) (v : γ → R) :
    @Term.realize ringConstPredLang R (ringConstPredStructure R α S) γ v (cpNeg t) =
      -@Term.realize ringConstPredLang R (ringConstPredStructure R α S) γ v t := by
  change @Structure.funMap ringConstPredLang R (ringConstPredStructure R α S) 1
    (Sum.inl FirstOrder.Ring.negFunc) _ = _
  rw [ringConstPredStructure_funMap_inl]
  exact (FirstOrder.Ring.compatibleRingOfRing R).funMap_neg _

private lemma realize_cpSub {R : Type*} [Ring R] (α : R) (S : Set R) {γ : Type*}
    (t₁ t₂ : ringConstPredLang.Term γ) (v : γ → R) :
    @Term.realize ringConstPredLang R (ringConstPredStructure R α S) γ v (cpSub t₁ t₂) =
      @Term.realize ringConstPredLang R (ringConstPredStructure R α S) γ v t₁ -
        @Term.realize ringConstPredLang R (ringConstPredStructure R α S) γ v t₂ := by
  rw [cpSub, realize_cpAdd, realize_cpNeg, sub_eq_add_neg]

private lemma realize_cpPow {R : Type*} [Ring R] (α : R) (S : Set R) {γ : Type*}
    (t : ringConstPredLang.Term γ) (v : γ → R) (n : ℕ) :
    @Term.realize ringConstPredLang R (ringConstPredStructure R α S) γ v (cpPow t n) =
      (@Term.realize ringConstPredLang R (ringConstPredStructure R α S) γ v t) ^ n := by
  induction n with
  | zero => exact (realize_cpOne α S v).trans (pow_zero _).symm
  | succ k ih =>
    rw [cpPow, realize_cpMul, ih, pow_succ]

private lemma realize_cpPred {R : Type*} [Ring R] (α : R) (S : Set R) {n : ℕ}
    (t : ringConstPredLang.Term (Empty ⊕ Fin n)) (xs : Fin n → R) :
    @BoundedFormula.Realize ringConstPredLang R (ringConstPredStructure R α S) Empty n
      (cpPred t) Empty.elim xs ↔
      @Term.realize ringConstPredLang R (ringConstPredStructure R α S) (Empty ⊕ Fin n)
        (Sum.elim Empty.elim xs) t ∈ S := by
  change @Structure.RelMap ringConstPredLang R (ringConstPredStructure R α S) 1
    (Sum.inr ConstPredRel.pred) _ ↔ _
  exact ringConstPredStructure_relMap_pred R α S _

private lemma ne_zero_of_pos_order' {R : Type*} [Zero R] {x : LaurentSeries R}
    (hx : 0 < x.order) : x ≠ 0 := by
  rintro rfl
  simp at hx

private lemma order_inv_of_ne_zero' {F : Type*} [Field F] {x : LaurentSeries F} (hx : x ≠ 0) :
    x⁻¹.order = -x.order := by
  have hmul : (x * x⁻¹).order = x.order + x⁻¹.order := HahnSeries.order_mul hx (inv_ne_zero hx)
  rw [mul_inv_cancel₀ hx, HahnSeries.order_one] at hmul
  linarith

private lemma order_zpow_of_ne_zero' {F : Type*} [Field F] {x : LaurentSeries F} (hx : x ≠ 0)
    (z : ℤ) :
    (x ^ z).order = z * x.order := by
  cases z with
  | ofNat n => simp [HahnSeries.order_pow]
  | negSucc n =>
    rw [zpow_negSucc, order_inv_of_ne_zero' (pow_ne_zero (n + 1) hx), HahnSeries.order_pow,
      nsmul_eq_mul, Int.negSucc_eq]
    push_cast
    ring

private lemma pow_injective_of_pos_order {F : Type*} [Field F] {α : LaurentSeries F}
    (hα : 0 < α.order) :
    Function.Injective (fun n : ℕ ↦ α ^ n) := by
  intro m n hmn
  have hord := congrArg HahnSeries.order hmn
  simp only [HahnSeries.order_pow, nsmul_eq_mul] at hord
  have hmn_z : (m : ℤ) = (n : ℤ) := mul_right_cancel₀ hα.ne' hord
  exact Int.ofNat.inj hmn_z

private lemma pow_injective_subring {K : Type*} [Field K] (R : Subring (LaurentSeries K))
    {α : R} (hα : 0 < (α : LaurentSeries K).order) :
    Function.Injective (fun n : ℕ ↦ α ^ n) := by
  intro m n hmn
  exact pow_injective_of_pos_order hα (by simpa using congrArg Subtype.val hmn)

private def ringConstPredEquivOfRingEquiv {R₁ R₂ : Type*} [Ring R₁] [Ring R₂]
    (e : R₁ ≃+* R₂) (α₁ : R₁) (S₁ : Set R₁) (α₂ : R₂) (S₂ : Set R₂)
    (hα : e α₁ = α₂) (hS : ∀ x : R₁, x ∈ S₁ ↔ e x ∈ S₂) :
    @FirstOrder.Language.Equiv ringConstPredLang R₁ R₂
      (ringConstPredStructure R₁ α₁ S₁) (ringConstPredStructure R₂ α₂ S₂) :=
  let _ : ringConstPredLang.Structure R₁ := ringConstPredStructure R₁ α₁ S₁
  let _ : ringConstPredLang.Structure R₂ := ringConstPredStructure R₂ α₂ S₂
  { toEquiv := e.toEquiv
    map_fun' := fun {n} f v ↦ by
      cases f with
      | inl rf =>
        rw [ringConstPredStructure_funMap_inl, ringConstPredStructure_funMap_inl]
        cases rf with
        | add =>
          rw [(FirstOrder.Ring.compatibleRingOfRing R₁).funMap_add,
            (FirstOrder.Ring.compatibleRingOfRing R₂).funMap_add]
          exact e.map_add (v 0) (v 1)
        | mul =>
          rw [(FirstOrder.Ring.compatibleRingOfRing R₁).funMap_mul,
            (FirstOrder.Ring.compatibleRingOfRing R₂).funMap_mul]
          exact e.map_mul (v 0) (v 1)
        | neg =>
          rw [(FirstOrder.Ring.compatibleRingOfRing R₁).funMap_neg,
            (FirstOrder.Ring.compatibleRingOfRing R₂).funMap_neg]
          exact e.map_neg (v 0)
        | zero =>
          rw [(FirstOrder.Ring.compatibleRingOfRing R₁).funMap_zero,
            (FirstOrder.Ring.compatibleRingOfRing R₂).funMap_zero]
          exact e.map_zero
        | one =>
          rw [(FirstOrder.Ring.compatibleRingOfRing R₁).funMap_one,
            (FirstOrder.Ring.compatibleRingOfRing R₂).funMap_one]
          exact e.map_one
      | inr cf =>
        cases cf
        rw [ringConstPredStructure_funMap_const, ringConstPredStructure_funMap_const]
        exact hα
    map_rel' := fun {n} r v ↦ by
      cases r with
      | inl rr => exact rr.elim
      | inr cr =>
        cases cr
        rw [ringConstPredStructure_relMap_pred, ringConstPredStructure_relMap_pred]
        exact (hS (v 0)).symm }

/-! ### 2. Valuation-Ring Intersection and Existential Definability in `(𝔽_q((t)), α, α^ℤ)` -/

/-- For `0 < α.order` in `LaurentSeries F`, intersecting the cyclic subgroup `zpowersSet α` with
the valuation ring `F⟦X⟧` yields `nonnegPowersSet α`. -/
theorem zpowersSet_inter_range_ofPowerSeries_eq {F : Type*} [Field F] {α : LaurentSeries F}
    (hα : 0 < α.order) :
    zpowersSet α ∩ Set.range (HahnSeries.ofPowerSeries ℤ F) = nonnegPowersSet α := by
  have hα_ne : α ≠ 0 := ne_zero_of_pos_order' hα
  ext x
  simp only [Set.mem_inter_iff, mem_zpowersSet_iff,
    LaurentSeries.mem_range_ofPowerSeries_iff_nonneg_order, mem_nonnegPowersSet_iff]
  constructor
  · rintro ⟨⟨z, rfl⟩, hord⟩
    rw [order_zpow_of_ne_zero' hα_ne] at hord
    have hz : 0 ≤ z := by nlinarith
    refine ⟨z.toNat, ?_⟩
    rw [← zpow_natCast, Int.toNat_of_nonneg hz]
  · rintro ⟨n, rfl⟩
    refine ⟨⟨n, by rw [zpow_natCast]⟩, ?_⟩
    rw [HahnSeries.order_pow, nsmul_eq_mul]
    nlinarith [Int.natCast_nonneg n]

/-- For `0 < α.order` in `LaurentSeries F`, `zpowersSet α ∩ F⟦X⟧ = insert 1 (posPowersSet α)`. -/
theorem zpowersSet_inter_range_ofPowerSeries_eq_insert {F : Type*} [Field F]
    {α : LaurentSeries F} (hα : 0 < α.order) :
    zpowersSet α ∩ Set.range (HahnSeries.ofPowerSeries ℤ F) = insert 1 (posPowersSet α) := by
  rw [zpowersSet_inter_range_ofPowerSeries_eq hα, nonnegPowersSet_eq_insert_posPowersSet]

/-- For `0 < α.order` in `LaurentSeries F`, `1 ∉ posPowersSet α`. -/
theorem one_notMem_posPowersSet {F : Type*} [Field F] {α : LaurentSeries F}
    (hα : 0 < α.order) :
    (1 : LaurentSeries F) ∉ posPowersSet α := by
  intro h
  obtain ⟨n, hn, h1⟩ := mem_posPowersSet_iff.mp h
  have hord := congrArg HahnSeries.order h1
  rw [HahnSeries.order_one, HahnSeries.order_pow, nsmul_eq_mul] at hord
  have hn0 : (n : ℤ) ≠ 0 := by exact_mod_cast hn.ne'
  exact absurd (mul_eq_zero.mp hord.symm) (not_or.mpr ⟨hn0, hα.ne'⟩)

/-- For `0 < α.order` in `LaurentSeries F`, removing `1` from `zpowersSet α ∩ F⟦X⟧` isolates
`posPowersSet α` (`{α ^ n | n > 0}`). -/
theorem zpowersSet_inter_range_ofPowerSeries_sdiff_one {F : Type*} [Field F]
    {α : LaurentSeries F} (hα : 0 < α.order) :
    (zpowersSet α ∩ Set.range (HahnSeries.ofPowerSeries ℤ F)) \ {1} = posPowersSet α := by
  rw [zpowersSet_inter_range_ofPowerSeries_eq_insert hα,
    Set.insert_sdiff_self_of_notMem (one_notMem_posPowersSet hα)]

/-- Existential `ringConstPredLang`-formula defining `nonnegPowersSet α` inside
`(LaurentSeries F, α, zpowersSet α)` for `q = Nat.card F`. -/
def nonnegPowersFormulaFromZPowers (q : ℕ) : ringConstPredLang.BoundedFormula Empty 1 :=
  (ringToConstPredLHom.onBoundedFormula (FirstOrder.Ring.laurentValuationRingFormula q) ⊓
    BoundedFormula.rel (Sum.inr ConstPredRel.pred) ![&0]).toPrenex

/-- Definitional unfolding of `nonnegPowersFormulaFromZPowers`. -/
theorem nonnegPowersFormulaFromZPowers_def (q : ℕ) :
    nonnegPowersFormulaFromZPowers q =
      (ringToConstPredLHom.onBoundedFormula (FirstOrder.Ring.laurentValuationRingFormula q) ⊓
        BoundedFormula.rel (Sum.inr ConstPredRel.pred) ![&0]).toPrenex := by
  rfl

/-- `nonnegPowersFormulaFromZPowers q` is existential (`Σ₁`). -/
@[simp]
theorem isExistential_nonnegPowersFormulaFromZPowers (q : ℕ) :
    (nonnegPowersFormulaFromZPowers q).IsExistential :=
  isExistential_toPrenex_inf
    (isExistential_onBoundedFormula ringToConstPredLHom
      (FirstOrder.Ring.isExistential_laurentValuationRingFormula q))
    (BoundedFormula.IsAtomic.rel _ _).isExistential

/-- Semantic realization of `nonnegPowersFormulaFromZPowers (Nat.card F)` inside
`(LaurentSeries F, α, zpowersSet α)` when `0 < α.order`. -/
theorem realize_nonnegPowersFormulaFromZPowers_iff {F : Type*} [Field F] [Finite F]
    {α : LaurentSeries F} (hα : 0 < α.order) (x : LaurentSeries F) :
    @BoundedFormula.Realize ringConstPredLang (LaurentSeries F)
      (ringConstPredStructure (LaurentSeries F) α (zpowersSet α)) Empty 1
      (nonnegPowersFormulaFromZPowers (Nat.card F)) Empty.elim ![x] ↔
      x ∈ nonnegPowersSet α := by
  let _ : ringConstPredLang.Structure (LaurentSeries F) :=
    ringConstPredStructure (LaurentSeries F) α (zpowersSet α)
  let _ : FirstOrder.Language.ring.Structure (LaurentSeries F) :=
    (FirstOrder.Ring.compatibleRingOfRing (LaurentSeries F)).toStructure
  let _ := ringToConstPredLHom_isExpansionOn (LaurentSeries F) α (zpowersSet α)
  rw [nonnegPowersFormulaFromZPowers_def, BoundedFormula.realize_toPrenex,
    BoundedFormula.realize_inf, LHom.realize_onBoundedFormula,
    FirstOrder.Ring.realize_laurentValuationRingFormula_compatibleRingOfRing]
  change _ ∧ (cpPred (&0)).Realize Empty.elim ![x] ↔ _
  rw [realize_cpPred, realize_bdVar, Matrix.cons_val_zero,
    ← zpowersSet_inter_range_ofPowerSeries_eq hα]
  exact ⟨fun ⟨hxR, hxZ⟩ ↦ ⟨hxZ, hxR⟩, fun ⟨hxZ, hxR⟩ ↦ ⟨hxR, hxZ⟩⟩

/-- Existential `ringConstPredLang`-formula defining `posPowersSet α` inside
`(LaurentSeries F, α, zpowersSet α)` for `q = Nat.card F`. -/
def posPowersFormulaFromZPowers (q : ℕ) : ringConstPredLang.BoundedFormula Empty 1 :=
  (ringToConstPredLHom.onBoundedFormula (FirstOrder.Ring.laurentValuationRingFormula q) ⊓
    (BoundedFormula.rel (Sum.inr ConstPredRel.pred) ![&0] ⊓
      (&0 =' Term.func (Sum.inl FirstOrder.Ring.oneFunc) Fin.elim0).not)).toPrenex

/-- Definitional unfolding of `posPowersFormulaFromZPowers`. -/
theorem posPowersFormulaFromZPowers_def (q : ℕ) :
    posPowersFormulaFromZPowers q =
      (ringToConstPredLHom.onBoundedFormula (FirstOrder.Ring.laurentValuationRingFormula q) ⊓
        (BoundedFormula.rel (Sum.inr ConstPredRel.pred) ![&0] ⊓
          (&0 =' Term.func (Sum.inl FirstOrder.Ring.oneFunc) Fin.elim0).not)).toPrenex := by
  rfl

/-- `posPowersFormulaFromZPowers q` is existential (`Σ₁`). -/
@[simp]
theorem isExistential_posPowersFormulaFromZPowers (q : ℕ) :
    (posPowersFormulaFromZPowers q).IsExistential :=
  isExistential_toPrenex_inf
    (isExistential_onBoundedFormula ringToConstPredLHom
      (FirstOrder.Ring.isExistential_laurentValuationRingFormula q))
    ((BoundedFormula.IsAtomic.rel _ _).isQF.inf
      (BoundedFormula.IsAtomic.equal _ _).isQF.not).isExistential

/-- Semantic realization of `posPowersFormulaFromZPowers (Nat.card F)` inside
`(LaurentSeries F, α, zpowersSet α)` when `0 < α.order`. -/
theorem realize_posPowersFormulaFromZPowers_iff {F : Type*} [Field F] [Finite F]
    {α : LaurentSeries F} (hα : 0 < α.order) (x : LaurentSeries F) :
    @BoundedFormula.Realize ringConstPredLang (LaurentSeries F)
      (ringConstPredStructure (LaurentSeries F) α (zpowersSet α)) Empty 1
      (posPowersFormulaFromZPowers (Nat.card F)) Empty.elim ![x] ↔
      x ∈ posPowersSet α := by
  let _ : ringConstPredLang.Structure (LaurentSeries F) :=
    ringConstPredStructure (LaurentSeries F) α (zpowersSet α)
  let _ : FirstOrder.Language.ring.Structure (LaurentSeries F) :=
    (FirstOrder.Ring.compatibleRingOfRing (LaurentSeries F)).toStructure
  let _ := ringToConstPredLHom_isExpansionOn (LaurentSeries F) α (zpowersSet α)
  rw [posPowersFormulaFromZPowers_def, BoundedFormula.realize_toPrenex,
    BoundedFormula.realize_inf, BoundedFormula.realize_inf, LHom.realize_onBoundedFormula,
    FirstOrder.Ring.realize_laurentValuationRingFormula_compatibleRingOfRing]
  change _ ∧ ((cpPred (&0)).Realize Empty.elim ![x] ∧
    (&0 =' cpOne).not.Realize Empty.elim ![x]) ↔ _
  rw [realize_cpPred, BoundedFormula.realize_not, BoundedFormula.realize_bdEqual,
    realize_bdVar, Matrix.cons_val_zero, realize_cpOne,
    ← zpowersSet_inter_range_ofPowerSeries_sdiff_one hα]
  constructor
  · rintro ⟨hxR, hxZ, hx1⟩
    exact ⟨⟨hxZ, hxR⟩, hx1⟩
  · rintro ⟨⟨hxZ, hxR⟩, hx1⟩
    exact ⟨hxR, hxZ, hx1⟩

/-! ### 3. Subring Coding with `posPowersSet α` (Remark 10 Core) -/

/-- **Remark 10 (Subring Coding Core)**: for any subring `R ≤ LaurentSeries K` over a field `K` of
prime characteristic `p` and any `α ∈ R` with `0 < (α : LaurentSeries K).order`, the existential
theory of `(R, α, posPowersSet α)` in `ringConstPredLang` is undecidable. -/
theorem isExistentiallyUndecidable_subring_posPowers {p : ℕ} {K : Type*} [Field K] [CharP K p]
    [Fact p.Prime] (R : Subring (LaurentSeries K)) (α : R)
    (hα : 0 < (α : LaurentSeries K).order) :
    @IsExistentiallyUndecidable ringConstPredLang _ R
      (ringConstPredStructure R α (posPowersSet α)) := by
  let _ : ringConstPredLang.Structure R := ringConstPredStructure R α (posPowersSet α)
  have hp : p.Prime := Fact.out
  let ι : ℕ → R := fun n ↦ α ^ n
  have hι : Function.Injective ι := pow_injective_subring R hα
  obtain ⟨N, _, hN_cod⟩ := exists_pDvd_coding_param_subring_cleared (p := p) R α hα
  let φ_dom : ringConstPredLang.BoundedFormula Empty 1 :=
    (&0 =' cpOne) ⊔ cpPred (&0)
  have hdom_ex : φ_dom.IsExistential :=
    ((BoundedFormula.IsAtomic.equal _ _).isQF.sup
      (BoundedFormula.IsAtomic.rel _ _).isQF).isExistential
  have hdom : ∀ m : R, φ_dom.Realize Empty.elim ![m] ↔ m ∈ Set.range ι := by
    intro m
    rw [BoundedFormula.realize_sup, BoundedFormula.realize_bdEqual, realize_bdVar,
      realize_cpOne, realize_cpPred, realize_bdVar, Matrix.cons_val_zero]
    change m = 1 ∨ m ∈ posPowersSet α ↔ ∃ n : ℕ, α ^ n = m
    rw [← Set.mem_insert_iff, ← nonnegPowersSet_eq_insert_posPowersSet,
      mem_nonnegPowersSet_iff]
    exact exists_congr fun _ ↦ eq_comm
  let φ_zero : ringConstPredLang.BoundedFormula Empty 1 := (&0 =' cpOne)
  have hzero_ex : φ_zero.IsExistential := (BoundedFormula.IsAtomic.equal _ _).isExistential
  have hzero : ∀ m : R, φ_zero.Realize Empty.elim ![m] ↔ m = ι 0 := by
    intro m
    rw [BoundedFormula.realize_bdEqual, realize_bdVar, realize_cpOne,
      Matrix.cons_val_zero]
    simp only [ι, pow_zero]
  let φ_one : ringConstPredLang.BoundedFormula Empty 1 := (&0 =' cpConst)
  have hone_ex : φ_one.IsExistential := (BoundedFormula.IsAtomic.equal _ _).isExistential
  have hone : ∀ m : R, φ_one.Realize Empty.elim ![m] ↔ m = ι 1 := by
    intro m
    rw [BoundedFormula.realize_bdEqual, realize_bdVar, realize_cpConst,
      Matrix.cons_val_zero]
    simp only [ι, pow_one]
  let φ_add : ringConstPredLang.BoundedFormula Empty 3 := (cpMul (&0) (&1) =' &2)
  have hadd_ex : φ_add.IsExistential := (BoundedFormula.IsAtomic.equal _ _).isExistential
  have hadd : ∀ a b c : ℕ, φ_add.Realize Empty.elim ![ι a, ι b, ι c] ↔ a + b = c := by
    intro a b c
    rw [BoundedFormula.realize_bdEqual, realize_cpMul, realize_bdVar, realize_bdVar,
      realize_bdVar]
    change ι a * ι b = ι c ↔ a + b = c
    rw [← pow_add, hι.eq_iff]
  let lhsPDvd : ringConstPredLang.Term (Empty ⊕ Fin 5) :=
    cpMul (cpPow (&3) p) (cpSub (cpPow (&0) N) (cpPow (&1) N))
  let rhsPDvd : ringConstPredLang.Term (Empty ⊕ Fin 5) :=
    cpMul (cpMul (cpPow (&1) N) (cpPow (&0) N))
      (cpSub (cpPow (&4) p) (cpMul (&4) (cpPow (&3) (p - 1))))
  let φ_pdvd_mat : ringConstPredLang.BoundedFormula Empty 5 :=
    ((&2 =' cpOne) ⊔ cpPred (&2)) ⊓
    (&1 =' cpMul (&0) (&2)) ⊓
    ((&3 =' cpOne) ⊔ cpPred (&3)) ⊓
    (lhsPDvd =' rhsPDvd)
  have hpdvd_mat_qf : φ_pdvd_mat.IsQF :=
    (((BoundedFormula.IsAtomic.equal _ _).isQF.sup (BoundedFormula.IsAtomic.rel _ _).isQF).inf
      (BoundedFormula.IsAtomic.equal _ _).isQF).inf
      ((BoundedFormula.IsAtomic.equal _ _).isQF.sup (BoundedFormula.IsAtomic.rel _ _).isQF)
      |>.inf (BoundedFormula.IsAtomic.equal _ _).isQF
  let φ_pdvd : ringConstPredLang.BoundedFormula Empty 2 := φ_pdvd_mat.ex.ex.ex
  have hpdvd_ex : φ_pdvd.IsExistential := hpdvd_mat_qf.isExistential.ex.ex.ex
  have hpdvd : ∀ a b : ℕ, 0 < a → 0 < b →
      (φ_pdvd.Realize Empty.elim ![ι a, ι b] ↔ Nat.PDvd p a b) := by
    intro a b ha hb
    rw [hN_cod b a hb ha]
    simp only [φ_pdvd, BoundedFormula.realize_ex, φ_pdvd_mat, lhsPDvd, rhsPDvd,
      BoundedFormula.realize_inf, BoundedFormula.realize_sup, BoundedFormula.realize_bdEqual,
      realize_cpMul, realize_cpSub, realize_cpPow, realize_cpOne, realize_cpPred, realize_bdVar]
    constructor
    · rintro ⟨y, z, w, ⟨⟨⟨hy_mem, hy_eq⟩, hz_mem⟩, heq⟩⟩
      have hy_nonneg : y ∈ nonnegPowersSet α := by
        rw [nonnegPowersSet_eq_insert_posPowersSet]
        exact hy_mem
      obtain ⟨d, rfl⟩ := mem_nonnegPowersSet_iff.mp hy_nonneg
      have hab : a ≤ b := by
        have hid : ι b = ι (a + d) := by simpa [ι, pow_add] using hy_eq
        have hba : b = a + d := hι hid
        omega
      refine ⟨hab, z, ?_, w, ?_⟩
      · rw [nonnegPowersSet_eq_insert_posPowersSet]
        exact hz_mem
      · simpa [ι, ← pow_mul] using heq
    · rintro ⟨hab, z, hz_mem, w, heq⟩
      refine ⟨α ^ (b - a), z, w, ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩⟩
      · rw [← Set.mem_insert_iff, ← nonnegPowersSet_eq_insert_posPowersSet,
          mem_nonnegPowersSet_iff]
        exact ⟨b - a, rfl⟩
      · change ι b = ι a * α ^ (b - a)
        simp only [ι, ← pow_add, Nat.add_sub_cancel' hab]
      · rw [← Set.mem_insert_iff, ← nonnegPowersSet_eq_insert_posPowersSet]
        exact hz_mem
      · simpa [ι, ← pow_mul] using heq
  exact IsExistentiallyUndecidable.of_pDivisibility_coding hp hι
    φ_dom hdom_ex hdom φ_zero hzero_ex hzero φ_one hone_ex hone φ_add hadd_ex hadd
    φ_pdvd hpdvd_ex hpdvd

/-- Complete-theory undecidability corollary of `isExistentiallyUndecidable_subring_posPowers`. -/
theorem isUndecidable_completeTheory_subring_posPowers {p : ℕ} {K : Type*} [Field K] [CharP K p]
    [Fact p.Prime] (R : Subring (LaurentSeries K)) (α : R)
    (hα : 0 < (α : LaurentSeries K).order) :
    (@Language.completeTheory ringConstPredLang R
      (ringConstPredStructure R α (posPowersSet α))).IsUndecidable := by
  let _ : ringConstPredLang.Structure R := ringConstPredStructure R α (posPowersSet α)
  exact (isExistentiallyUndecidable_subring_posPowers R α hα).isUndecidable_completeTheory

/-! ### 4. Main Theorem and Pheidas' Theorem -/

/-- **Main Theorem** (`main.tex`, lines 89–91, 270–276): for any finite field `F` and any
element `α : LaurentSeries F` with positive `t`-adic valuation `0 < α.order`, the existential
theory of `(LaurentSeries F, α, zpowersSet α)` in `ringConstPredLang` is undecidable. -/
theorem isExistentiallyUndecidable_laurentSeries_zpowers (F : Type*) [Field F] [Finite F]
    {α : LaurentSeries F} (hα : 0 < α.order) :
    @IsExistentiallyUndecidable ringConstPredLang _ (LaurentSeries F)
      (ringConstPredStructure (LaurentSeries F) α (zpowersSet α)) := by
  let _ : ringConstPredLang.Structure (LaurentSeries F) :=
    ringConstPredStructure (LaurentSeries F) α (zpowersSet α)
  let p : ℕ := ringChar F
  have hp : p.Prime := CharP.prime_ringChar F
  let _ : Fact p.Prime := ⟨hp⟩
  let _ : CharP F p := ringChar.charP F
  have hα_ne : α ≠ 0 := ne_zero_of_pos_order' hα
  let ι : ℕ → LaurentSeries F := fun n ↦ α ^ n
  have hι : Function.Injective ι := pow_injective_of_pos_order hα
  obtain ⟨N, _, hN_cod⟩ := exists_pDvd_coding_param (p := p) hα
  let φ_dom : ringConstPredLang.BoundedFormula Empty 1 :=
    nonnegPowersFormulaFromZPowers (Nat.card F)
  have hdom_ex : φ_dom.IsExistential :=
    isExistential_nonnegPowersFormulaFromZPowers (Nat.card F)
  have hdom : ∀ m : LaurentSeries F, φ_dom.Realize Empty.elim ![m] ↔ m ∈ Set.range ι := by
    intro m
    rw [realize_nonnegPowersFormulaFromZPowers_iff hα m, mem_nonnegPowersSet_iff]
    exact exists_congr fun _ ↦ eq_comm
  let φ_zero : ringConstPredLang.BoundedFormula Empty 1 := (&0 =' cpOne)
  have hzero_ex : φ_zero.IsExistential := (BoundedFormula.IsAtomic.equal _ _).isExistential
  have hzero : ∀ m : LaurentSeries F, φ_zero.Realize Empty.elim ![m] ↔ m = ι 0 := by
    intro m
    rw [BoundedFormula.realize_bdEqual, realize_bdVar, realize_cpOne,
      Matrix.cons_val_zero]
    simp only [ι, pow_zero]
  let φ_one : ringConstPredLang.BoundedFormula Empty 1 := (&0 =' cpConst)
  have hone_ex : φ_one.IsExistential := (BoundedFormula.IsAtomic.equal _ _).isExistential
  have hone : ∀ m : LaurentSeries F, φ_one.Realize Empty.elim ![m] ↔ m = ι 1 := by
    intro m
    rw [BoundedFormula.realize_bdEqual, realize_bdVar, realize_cpConst,
      Matrix.cons_val_zero]
    simp only [ι, pow_one]
  let φ_add : ringConstPredLang.BoundedFormula Empty 3 := (cpMul (&0) (&1) =' &2)
  have hadd_ex : φ_add.IsExistential := (BoundedFormula.IsAtomic.equal _ _).isExistential
  have hadd : ∀ a b c : ℕ, φ_add.Realize Empty.elim ![ι a, ι b, ι c] ↔ a + b = c := by
    intro a b c
    rw [BoundedFormula.realize_bdEqual, realize_cpMul, realize_bdVar, realize_bdVar,
      realize_bdVar]
    change ι a * ι b = ι c ↔ a + b = c
    rw [← pow_add, hι.eq_iff]
  let φ_pdvd_mat : ringConstPredLang.BoundedFormula Empty 6 :=
    (&1 =' cpMul (&0) (&2)) ⊓
    (cpMul (&3) (cpPow (&1) N) =' cpOne) ⊓
    (cpMul (&4) (cpPow (&0) N) =' cpOne) ⊓
    (cpSub (&3) (&4) =' cpSub (cpPow (&5) p) (&5))
  have hpdvd_mat_qf : φ_pdvd_mat.IsQF :=
    (((BoundedFormula.IsAtomic.equal _ _).isQF.inf
      (BoundedFormula.IsAtomic.equal _ _).isQF).inf
      (BoundedFormula.IsAtomic.equal _ _).isQF).inf
      (BoundedFormula.IsAtomic.equal _ _).isQF
  let φ_dom2 : ringConstPredLang.BoundedFormula Empty 6 := evalAtVar (2 : Fin 6) φ_dom
  let φ_pdvd_body : ringConstPredLang.BoundedFormula Empty 6 := (φ_dom2 ⊓ φ_pdvd_mat).toPrenex
  let φ_pdvd : ringConstPredLang.BoundedFormula Empty 2 := φ_pdvd_body.ex.ex.ex.ex
  have hpdvd_ex : φ_pdvd.IsExistential :=
    (isExistential_toPrenex_inf (isExistential_evalAtVar _ hdom_ex)
      hpdvd_mat_qf.isExistential).ex.ex.ex.ex
  have hpdvd : ∀ a b : ℕ, 0 < a → 0 < b →
      (φ_pdvd.Realize Empty.elim ![ι a, ι b] ↔ Nat.PDvd p a b) := by
    intro a b ha hb
    rw [hN_cod b a hb ha]
    simp only [φ_pdvd, φ_pdvd_body, BoundedFormula.realize_ex, BoundedFormula.realize_toPrenex,
      BoundedFormula.realize_inf, φ_dom2, realize_evalAtVar, φ_dom,
      realize_nonnegPowersFormulaFromZPowers_iff hα]
    simp only [φ_pdvd_mat, BoundedFormula.realize_inf, BoundedFormula.realize_bdEqual,
      realize_cpMul, realize_cpSub, realize_cpPow, realize_cpOne, realize_bdVar]
    have haN_ne : (ι a) ^ N ≠ 0 := pow_ne_zero N (pow_ne_zero a hα_ne)
    have hbN_ne : (ι b) ^ N ≠ 0 := pow_ne_zero N (pow_ne_zero b hα_ne)
    have hu_eq : α ^ (-(b * N : ℤ)) = ((ι b) ^ N)⁻¹ := by
      rw [← Nat.cast_mul, zpow_neg, zpow_natCast, pow_mul]
    have hv_eq : α ^ (-(a * N : ℤ)) = ((ι a) ^ N)⁻¹ := by
      rw [← Nat.cast_mul, zpow_neg, zpow_natCast, pow_mul]
    constructor
    · rintro ⟨y, u, v, c, hy_mem, ⟨⟨⟨hy_eq, hu⟩, hv⟩, hc⟩⟩
      obtain ⟨d, rfl⟩ := mem_nonnegPowersSet_iff.mp hy_mem
      have hab : a ≤ b := by
        have hid : ι b = ι (a + d) := by simpa [ι, pow_add] using hy_eq
        have hba : b = a + d := hι hid
        omega
      have hu' : u = α ^ (-(b * N : ℤ)) := by
        rw [hu_eq]
        exact eq_inv_of_mul_eq_one_left (by simpa using hu)
      have hv' : v = α ^ (-(a * N : ℤ)) := by
        rw [hv_eq]
        exact eq_inv_of_mul_eq_one_left (by simpa using hv)
      refine ⟨hab, c, ?_⟩
      simpa [← hu', ← hv'] using hc
    · rintro ⟨hab, c, hc⟩
      refine ⟨α ^ (b - a), α ^ (-(b * N : ℤ)), α ^ (-(a * N : ℤ)), c, ?_, ?_⟩
      · exact mem_nonnegPowersSet_iff.mpr ⟨b - a, rfl⟩
      · refine ⟨⟨⟨?_, ?_⟩, ?_⟩, by simpa using hc⟩
        · change ι b = ι a * α ^ (b - a)
          simp only [ι, ← pow_add, Nat.add_sub_cancel' hab]
        · change α ^ (-(b * N : ℤ)) * (ι b) ^ N = 1
          rw [hu_eq, inv_mul_cancel₀ hbN_ne]
        · change α ^ (-(a * N : ℤ)) * (ι a) ^ N = 1
          rw [hv_eq, inv_mul_cancel₀ haN_ne]
  exact IsExistentiallyUndecidable.of_pDivisibility_coding hp hι
    φ_dom hdom_ex hdom φ_zero hzero_ex hzero φ_one hone_ex hone φ_add hadd_ex hadd
    φ_pdvd hpdvd_ex hpdvd

/-- Complete-theory undecidability corollary of `isExistentiallyUndecidable_laurentSeries_zpowers`.
-/
theorem isUndecidable_completeTheory_laurentSeries_zpowers (F : Type*) [Field F] [Finite F]
    {α : LaurentSeries F} (hα : 0 < α.order) :
    (@Language.completeTheory ringConstPredLang (LaurentSeries F)
      (ringConstPredStructure (LaurentSeries F) α (zpowersSet α))).IsUndecidable := by
  let _ : ringConstPredLang.Structure (LaurentSeries F) :=
    ringConstPredStructure (LaurentSeries F) α (zpowersSet α)
  exact (isExistentiallyUndecidable_laurentSeries_zpowers F hα).isUndecidable_completeTheory

/-- For any finite field `F` and `α : LaurentSeries F` with `0 < α.order`, the existential
theory of `(LaurentSeries F, α, posPowersSet α)` in `ringConstPredLang` is undecidable. -/
theorem isExistentiallyUndecidable_laurentSeries_posPowers (F : Type*) [Field F] [Finite F]
    {α : LaurentSeries F} (hα : 0 < α.order) :
    @IsExistentiallyUndecidable ringConstPredLang _ (LaurentSeries F)
      (ringConstPredStructure (LaurentSeries F) α (posPowersSet α)) := by
  let p : ℕ := ringChar F
  have hp : p.Prime := CharP.prime_ringChar F
  let _ : Fact p.Prime := ⟨hp⟩
  let _ : CharP F p := ringChar.charP F
  let R : Subring (LaurentSeries F) := ⊤
  let αR : R := ⟨α, trivial⟩
  have hsub := isExistentiallyUndecidable_subring_posPowers (p := p) R αR hα
  let e := Subring.topEquiv (R := LaurentSeries F)
  have he : @FirstOrder.Language.Equiv ringConstPredLang R (LaurentSeries F)
      (ringConstPredStructure R αR (posPowersSet αR))
      (ringConstPredStructure (LaurentSeries F) α (posPowersSet α)) := by
    refine ringConstPredEquivOfRingEquiv e αR (posPowersSet αR) α (posPowersSet α) rfl ?_
    intro x
    simp only [mem_posPowersSet_iff, e, Subring.topEquiv_apply]
    constructor
    · rintro ⟨n, hn, rfl⟩
      exact ⟨n, hn, by simp [αR]⟩
    · rintro ⟨n, hn, hx⟩
      refine ⟨n, hn, Subtype.ext ?_⟩
      simpa [αR] using hx
  let _ : ringConstPredLang.Structure R := ringConstPredStructure R αR (posPowersSet αR)
  let _ : ringConstPredLang.Structure (LaurentSeries F) :=
    ringConstPredStructure (LaurentSeries F) α (posPowersSet α)
  exact he.isExistentiallyUndecidable_iff.mp hsub

/-- Complete-theory undecidability corollary of
`isExistentiallyUndecidable_laurentSeries_posPowers`. -/
theorem isUndecidable_completeTheory_laurentSeries_posPowers (F : Type*) [Field F] [Finite F]
    {α : LaurentSeries F} (hα : 0 < α.order) :
    (@Language.completeTheory ringConstPredLang (LaurentSeries F)
      (ringConstPredStructure (LaurentSeries F) α (posPowersSet α))).IsUndecidable := by
  let _ : ringConstPredLang.Structure (LaurentSeries F) :=
    ringConstPredStructure (LaurentSeries F) α (posPowersSet α)
  exact (isExistentiallyUndecidable_laurentSeries_posPowers F hα).isUndecidable_completeTheory

/-- **Pheidas' Theorem (`posPowersSet` form)** (`intro:pheidas_result`, `main.tex`, lines 85–88):
for every finite field `F`, `Th_∃(F((t)), t, {t ^ n | n > 0})` is undecidable. -/
theorem pheidas_isExistentiallyUndecidable_posPowers (F : Type*) [Field F] [Finite F] :
    @IsExistentiallyUndecidable ringConstPredLang _ (LaurentSeries F)
      (ringConstPredStructure (LaurentSeries F) (laurentT F) (posPowersSet (laurentT F))) :=
  isExistentiallyUndecidable_laurentSeries_posPowers F (by simp)

/-- Complete-theory undecidability corollary of `pheidas_isExistentiallyUndecidable_posPowers`. -/
theorem pheidas_isUndecidable_completeTheory_posPowers (F : Type*) [Field F] [Finite F] :
    (@Language.completeTheory ringConstPredLang (LaurentSeries F)
      (ringConstPredStructure (LaurentSeries F) (laurentT F)
        (posPowersSet (laurentT F)))).IsUndecidable :=
  isUndecidable_completeTheory_laurentSeries_posPowers F (by simp)

/-- **Pheidas' Theorem (`zpowersSet` form)** (`main.tex`, line 88):
for every finite field `F`, `Th_∃(F((t)), t, t ^ ℤ)` is undecidable. -/
theorem pheidas_isExistentiallyUndecidable_zpowers (F : Type*) [Field F] [Finite F] :
    @IsExistentiallyUndecidable ringConstPredLang _ (LaurentSeries F)
      (ringConstPredStructure (LaurentSeries F) (laurentT F) (zpowersSet (laurentT F))) :=
  isExistentiallyUndecidable_laurentSeries_zpowers F (by simp)

/-- Complete-theory undecidability corollary of `pheidas_isExistentiallyUndecidable_zpowers`. -/
theorem pheidas_isUndecidable_completeTheory_zpowers (F : Type*) [Field F] [Finite F] :
    (@Language.completeTheory ringConstPredLang (LaurentSeries F)
      (ringConstPredStructure (LaurentSeries F) (laurentT F)
        (zpowersSet (laurentT F)))).IsUndecidable :=
  isUndecidable_completeTheory_laurentSeries_zpowers F (by simp)

/-! ### 5. Remark 10 Intermediate-Ring Generalization (`rem:generalise`) -/

/-- Canonical ring homomorphism embedding the polynomial ring `F[X]` into `LaurentSeries K`
by sending constants `c : F` to `HahnSeries.C (algebraMap F K c)` and `X` to `laurentT K`. -/
noncomputable def polyToLaurentSeries (F K : Type*) [CommRing F] [Field K] [Algebra F K] :
    F[X] →+* LaurentSeries K :=
  Polynomial.eval₂RingHom (HahnSeries.C.comp (algebraMap F K)) (laurentT K)

/-- Definitional unfolding of `polyToLaurentSeries`. -/
theorem polyToLaurentSeries_def (F K : Type*) [CommRing F] [Field K] [Algebra F K] :
    polyToLaurentSeries F K =
      Polynomial.eval₂RingHom (HahnSeries.C.comp (algebraMap F K)) (laurentT K) := by
  rfl

/-- `polyToLaurentSeries F K` maps `Polynomial.C a` to `HahnSeries.C (algebraMap F K a)`. -/
@[simp, grind =]
theorem polyToLaurentSeries_C (F K : Type*) [CommRing F] [Field K] [Algebra F K] (a : F) :
    polyToLaurentSeries F K (Polynomial.C a) = HahnSeries.C (algebraMap F K a) := by
  simp [polyToLaurentSeries]

/-- `polyToLaurentSeries F K` maps `Polynomial.X` to `laurentT K`. -/
@[simp, grind =]
theorem polyToLaurentSeries_X (F K : Type*) [CommRing F] [Field K] [Algebra F K] :
    polyToLaurentSeries F K Polynomial.X = laurentT K := by
  simp [polyToLaurentSeries]

/-- When `K` is a fraction field of a commutative ring `F` (in particular an integral domain),
`polyToLaurentSeries F K` is injective. -/
theorem polyToLaurentSeries_injective (F K : Type*) [CommRing F] [Field K]
    [Algebra F K] [IsFractionRing F K] :
    Function.Injective (polyToLaurentSeries F K) := by
  have heq : polyToLaurentSeries F K =
      (HahnSeries.ofPowerSeries ℤ K).comp
        (Polynomial.coeToPowerSeries.ringHom.comp (Polynomial.mapRingHom (algebraMap F K))) := by
    apply Polynomial.ringHom_ext
    · intro a
      simp [HahnSeries.ofPowerSeries_C]
    · simp [HahnSeries.ofPowerSeries_X, laurentT_def]
  rw [heq]
  have h1 : Function.Injective (HahnSeries.ofPowerSeries ℤ K) := HahnSeries.ofPowerSeries_injective
  have h2 : Function.Injective (Polynomial.coeToPowerSeries.ringHom : K[X] →+* PowerSeries K) :=
    fun f g hfg ↦ Polynomial.coe_injective K (by simpa [Polynomial.coeToPowerSeries.ringHom_apply]
      using hfg)
  have h3 : Function.Injective (Polynomial.mapRingHom (algebraMap F K)) :=
    Polynomial.map_injective (algebraMap F K) (IsFractionRing.injective F K)
  exact h1.comp (h2.comp h3)

/-- Any subring `R ≤ LaurentSeries K` containing the image of `polyToLaurentSeries F K`
contains the indeterminate `laurentT K`. -/
theorem laurentT_mem_of_polyRange_le {F K : Type*} [CommRing F] [Field K] [Algebra F K]
    {R : Subring (LaurentSeries K)} (hR : (polyToLaurentSeries F K).range ≤ R) :
    laurentT K ∈ R :=
  hR ⟨Polynomial.X, polyToLaurentSeries_X F K⟩

/-- **Remark 10** (`rem:generalise`, `main.tex`, lines 278–280): for any commutative ring `F` of
prime characteristic `p` with fraction field `K` (in particular any integral domain `F`), subring
`R ≤ LaurentSeries K` (generalizing `(polyToLaurentSeries F K).range ≤ R`, needed only when
`α = laurentT K`), and `α ∈ R` with `0 < α.order`, the existential theory of
`(R, α, posPowersSet α)` is undecidable. -/
theorem isExistentiallyUndecidable_intermediateRing_posPowers {p : ℕ} (F : Type*) {K : Type*}
    [CommRing F] [CharP F p] [Fact p.Prime] [Field K] [Algebra F K]
    [IsFractionRing F K] (R : Subring (LaurentSeries K)) (α : R)
    (hα : 0 < (α : LaurentSeries K).order) :
    @IsExistentiallyUndecidable ringConstPredLang _ R
      (ringConstPredStructure R α (posPowersSet α)) := by
  have : CharP K p := IsFractionRing.charP_of_isFractionRing F p
  exact isExistentiallyUndecidable_subring_posPowers R α hα

/-- Remark 10 specialization to `α = laurentT K` for any intermediate ring
`(polyToLaurentSeries F K).range ≤ R ≤ LaurentSeries K`. -/
theorem pheidas_isExistentiallyUndecidable_intermediateRing_posPowers {p : ℕ} {F K : Type*}
    [CommRing F] [CharP F p] [Fact p.Prime] [Field K] [Algebra F K]
    [IsFractionRing F K] (R : Subring (LaurentSeries K))
    (hR : (polyToLaurentSeries F K).range ≤ R) :
    @IsExistentiallyUndecidable ringConstPredLang _ R
      (ringConstPredStructure R ⟨laurentT K, laurentT_mem_of_polyRange_le hR⟩
        (posPowersSet ⟨laurentT K, laurentT_mem_of_polyRange_le hR⟩)) :=
  isExistentiallyUndecidable_intermediateRing_posPowers F R
    ⟨laurentT K, laurentT_mem_of_polyRange_le hR⟩ (by simp)

/-! ### 6. Joint Non-Vacuity Witnesses -/

/-- Non-vacuity witness over `𝔽₂ = ZMod 2` with `α = laurentT (ZMod 2)`: both
`(LaurentSeries (ZMod 2), t, zpowersSet t)` and `(LaurentSeries (ZMod 2), t, posPowersSet t)`
have undecidable existential theories. -/
theorem nonvacuity_zmod_two_laurentT :
    0 < (laurentT (ZMod 2)).order ∧
      @IsExistentiallyUndecidable ringConstPredLang _ (LaurentSeries (ZMod 2))
        (ringConstPredStructure (LaurentSeries (ZMod 2)) (laurentT (ZMod 2))
          (zpowersSet (laurentT (ZMod 2)))) ∧
      @IsExistentiallyUndecidable ringConstPredLang _ (LaurentSeries (ZMod 2))
        (ringConstPredStructure (LaurentSeries (ZMod 2)) (laurentT (ZMod 2))
          (posPowersSet (laurentT (ZMod 2)))) := by
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact ⟨by simp, pheidas_isExistentiallyUndecidable_zpowers (ZMod 2),
    pheidas_isExistentiallyUndecidable_posPowers (ZMod 2)⟩

/-- Positive-order check for Gitin's Example 4 element
`α = (t ^ (-3) + 1 + t + t ^ 2)⁻¹` in `LaurentSeries (ZMod 3)` (`v_t(α) = 3`). -/
theorem order_example4_alpha_zmod_three :
    0 < ((laurentT (ZMod 3) ^ (-3 : ℤ) + 1 + laurentT (ZMod 3) +
      laurentT (ZMod 3) ^ 2)⁻¹).order := by
  let _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let t : LaurentSeries (ZMod 3) := laurentT (ZMod 3)
  let s : LaurentSeries (ZMod 3) := t ^ (-3 : ℤ) + 1 + t + t ^ 2
  have h1 : (t ^ (-3 : ℤ)).orderTop = ((-3 : ℤ) : WithTop ℤ) := by
    rw [laurentT_zpow, HahnSeries.orderTop_single one_ne_zero]
  have h0 : (1 : LaurentSeries (ZMod 3)).orderTop = (0 : WithTop ℤ) := by
    rw [← HahnSeries.C_one, HahnSeries.C_apply, HahnSeries.orderTop_single one_ne_zero]
    rfl
  have ht1 : t.orderTop = (1 : WithTop ℤ) := orderTop_laurentT (ZMod 3)
  have ht2 : (t ^ 2).orderTop = (2 : WithTop ℤ) := by
    rw [laurentT_pow, HahnSeries.orderTop_single one_ne_zero]
    rfl
  have hs1 : (t ^ (-3 : ℤ) + 1).orderTop = ((-3 : ℤ) : WithTop ℤ) :=
    (HahnSeries.orderTop_add_eq_left
      (by rw [h1, h0]; exact WithTop.coe_lt_coe.mpr (by omega))).trans h1
  have hs2 : (t ^ (-3 : ℤ) + 1 + t).orderTop = ((-3 : ℤ) : WithTop ℤ) :=
    (HahnSeries.orderTop_add_eq_left
      (by rw [hs1, ht1]; exact WithTop.coe_lt_coe.mpr (by omega))).trans hs1
  have hs3 : s.orderTop = ((-3 : ℤ) : WithTop ℤ) :=
    (HahnSeries.orderTop_add_eq_left
      (by rw [hs2, ht2]; exact WithTop.coe_lt_coe.mpr (by omega))).trans hs2
  have hs_ne : s ≠ 0 := by
    rw [← HahnSeries.orderTop_ne_top, hs3]
    exact WithTop.coe_ne_top
  have hs_ord : s.order = -3 := by
    apply WithTop.coe_injective
    rw [HahnSeries.order_eq_orderTop_of_ne_zero hs_ne, hs3]
  change 0 < s⁻¹.order
  rw [order_inv_of_ne_zero' hs_ne, hs_ord]
  omega

/-- Non-vacuity witness over `𝔽₃ = ZMod 3` with the divisible-valuation Example 4 element
`α = (t ^ (-3) + 1 + t + t ^ 2)⁻¹` (`v_t(α) = 3`): `(LaurentSeries (ZMod 3), α, zpowersSet α)`
is existentially undecidable. -/
theorem nonvacuity_zmod_three_example4 :
    @IsExistentiallyUndecidable ringConstPredLang _ (LaurentSeries (ZMod 3))
      (ringConstPredStructure (LaurentSeries (ZMod 3))
        ((laurentT (ZMod 3) ^ (-3 : ℤ) + 1 + laurentT (ZMod 3) + laurentT (ZMod 3) ^ 2)⁻¹)
        (zpowersSet ((laurentT (ZMod 3) ^ (-3 : ℤ) + 1 + laurentT (ZMod 3) +
          laurentT (ZMod 3) ^ 2)⁻¹))) := by
  let _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  exact isExistentiallyUndecidable_laurentSeries_zpowers (ZMod 3) order_example4_alpha_zmod_three

/-- Non-vacuity witness for Remark 10 (`rem:generalise`): the embedded polynomial subring
`(polyToLaurentSeries (ZMod 2) (FractionRing (ZMod 2))).range` inside
`LaurentSeries (FractionRing (ZMod 2))` with distinguished element `t` is existentially
undecidable. -/
theorem nonvacuity_zmod_two_intermediateRing :
    let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    let R : Subring (LaurentSeries (FractionRing (ZMod 2))) :=
      (polyToLaurentSeries (ZMod 2) (FractionRing (ZMod 2))).range
    @IsExistentiallyUndecidable ringConstPredLang _ R
      (ringConstPredStructure R
        ⟨laurentT (FractionRing (ZMod 2)), laurentT_mem_of_polyRange_le (le_refl R)⟩
        (posPowersSet ⟨laurentT (FractionRing (ZMod 2)),
          laurentT_mem_of_polyRange_le (le_refl R)⟩)) := by
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact pheidas_isExistentiallyUndecidable_intermediateRing_posPowers
    (polyToLaurentSeries (ZMod 2) (FractionRing (ZMod 2))).range le_rfl

end Papers.arxiv_2408_13900

end
