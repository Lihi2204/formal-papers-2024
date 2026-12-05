module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marco Carmosino, Ronald Fagin, Neil Immerman,
   Phokion G. Kolaitis, Jonathan Lenchner, and Rik Sengupta, "On the Number of Quantifiers Needed
   to Define Boolean Functions", lipics-mfcs-2024-34, DOI:
   https://doi.org/10.4230/LIPIcs.MFCS.2024.34. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import CslibFrontier.Logics.FirstOrder.QuantifierRank
public import Mathlib.ModelTheory.Complexity
import Mathlib.Tactic.Linarith

/-!
# Quantifier Number and Prenex Prefixes

This module defines the quantifier number (`quantifierNumber`) of a first-order bounded formula,
quantifier patterns (`Quantifier`, `HasPrefix`, `altPat`, `flipPat`), and establishes the basic
properties relating `quantifierNumber`, `Cslib.Logic.FO.quantifierRank`, and Mathlib's prenex
normal form `FirstOrder.Language.BoundedFormula.toPrenex`.
-/

public section

open FirstOrder Language

namespace Papers.lipics_mfcs_2024_34

/-! ### Quantifiers and quantifier patterns -/

/-- A first-order quantifier symbol: existential (`∃`) or universal (`∀`). -/
inductive Quantifier : Type
  | ex
  | all
  deriving DecidableEq, Repr

/-- Flip existential and universal quantifiers. -/
@[expose] def Quantifier.flip : Quantifier → Quantifier
  | .ex => .all
  | .all => .ex

@[simp] theorem Quantifier.flip_ex : Quantifier.ex.flip = .all := rfl
@[simp] theorem Quantifier.flip_all : Quantifier.all.flip = .ex := rfl

@[simp] theorem Quantifier.flip_flip (q : Quantifier) : q.flip.flip = q := by
  cases q <;> rfl

/-- Flip every quantifier in a pattern. -/
@[expose] def flipPat (P : List Quantifier) : List Quantifier :=
  P.map Quantifier.flip

@[simp] theorem flipPat_nil : flipPat [] = [] := rfl

@[simp] theorem flipPat_cons (q : Quantifier) (P : List Quantifier) :
    flipPat (q :: P) = q.flip :: flipPat P := rfl

@[simp] theorem flipPat_length (P : List Quantifier) : (flipPat P).length = P.length := by
  rw [flipPat, List.length_map]

@[simp] theorem flipPat_flipPat (P : List Quantifier) : flipPat (flipPat P) = P := by
  induction P with
  | nil => simp
  | cons q P ih => simp [ih]

theorem flipPat_sublist {P₁ P₂ : List Quantifier} (h : P₁.Sublist P₂) :
    (flipPat P₁).Sublist (flipPat P₂) :=
  h.map Quantifier.flip

/-- The unique strictly alternating quantifier pattern of length `n` ending with `∀` (for `n ≥ 1`),
and `[]` for `n = 0`. -/
def altPat : ℕ → List Quantifier
  | 0 => []
  | 1 => [.all]
  | n + 2 => (if Even n then .ex else .all) :: altPat (n + 1)

@[simp] theorem altPat_zero : altPat 0 = [] := by rw [altPat]
@[simp] theorem altPat_one : altPat 1 = [.all] := by rw [altPat]
@[simp] theorem altPat_two : altPat 2 = [.ex, .all] := by rw [altPat, altPat]; simp
@[simp] theorem altPat_three : altPat 3 = [.all, .ex, .all] := by
  rw [altPat, altPat_two]; simp

@[simp] theorem altPat_length : ∀ n, (altPat n).length = n
  | 0 => by simp
  | 1 => by simp
  | n + 2 => by rw [altPat, List.length_cons, altPat_length (n + 1)]

theorem altPat_succ_eq_cons (n : ℕ) (hn : 1 ≤ n) :
    altPat (n + 1) = (if Odd n then .ex else .all) :: altPat n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [altPat]
  simp [Nat.odd_add_one, Nat.not_odd_iff_even]

theorem altPat_even_cons {n : ℕ} (hn : 1 ≤ n) (he : Even (n + 1)) :
    altPat (n + 1) = .ex :: altPat n := by
  rw [altPat_succ_eq_cons n hn]
  have ho : Odd n := by
    rcases he with ⟨k, hk⟩
    exact ⟨k - 1, by omega⟩
  simp [ho]

theorem altPat_odd_cons {n : ℕ} (hn : 1 ≤ n) (ho : Odd (n + 1)) :
    altPat (n + 1) = .all :: altPat n := by
  rw [altPat_succ_eq_cons n hn]
  have hno : ¬ Odd n := by
    rcases ho with ⟨k, hk⟩
    intro ⟨j, hj⟩
    omega
  simp [hno]

/-- A quantifier pattern is strictly alternating: no two adjacent entries are equal. -/
def IsStrictlyAlternating : List Quantifier → Prop
  | [] => True
  | [_] => True
  | q₁ :: q₂ :: rest => q₁ ≠ q₂ ∧ IsStrictlyAlternating (q₂ :: rest)

/-- A quantifier pattern is strictly alternating and ends with `∀`. -/
def IsAlternatingEndingAll (P : List Quantifier) : Prop :=
  IsStrictlyAlternating P ∧ P.getLast? = some .all

theorem altPat_head_eq (n : ℕ) (hn : 1 ≤ n) :
    (altPat n).head? = some (if Even n then .ex else .all) := by
  match n with
  | 0 => omega
  | 1 => simp [altPat]
  | m + 2 =>
    rw [altPat, List.head?_cons]
    have : Even (m + 2) ↔ Even m := by simp [Nat.even_add]
    simp [this]

theorem isAlternatingEndingAll_altPat : ∀ {n : ℕ}, 1 ≤ n → IsAlternatingEndingAll (altPat n)
  | 0, hn => by omega
  | 1, _ => by rw [IsAlternatingEndingAll, altPat_one, IsStrictlyAlternating]; exact ⟨trivial, rfl⟩
  | 2, _ => by
      rw [IsAlternatingEndingAll, altPat_two, IsStrictlyAlternating, IsStrictlyAlternating]
      exact ⟨⟨by decide, trivial⟩, rfl⟩
  | n + 3, _ => by
      have ih := isAlternatingEndingAll_altPat (n := n + 2) (by omega)
      rw [IsAlternatingEndingAll] at ih ⊢
      have h1 : altPat (n + 3) = (if Even (n + 1) then .ex else .all) :: altPat (n + 2) := by
        rw [altPat]
      have h2 : altPat (n + 2) = (if Even n then .ex else .all) :: altPat (n + 1) := by
        rw [altPat]
      rw [h1]
      rw [h2] at ih ⊢
      constructor
      · rw [IsStrictlyAlternating]
        refine ⟨?_, ih.1⟩
        by_cases h : Even n <;> simp [h, Nat.even_add_one]
      · rw [List.getLast?_cons_cons]
        exact ih.2

theorem altPat_sublist_of_le : ∀ {m n : ℕ}, m ≤ n → (altPat m).Sublist (altPat n)
  | 0, _, _ => by rw [altPat_zero]; exact List.nil_sublist _
  | m + 1, n, hmn => by
    induction n with
    | zero => omega
    | succ k ih =>
      rcases eq_or_lt_of_le hmn with heq | hlt
      · rw [heq]
      · rw [altPat_succ_eq_cons k (by omega)]
        exact (ih (by omega)).trans (List.sublist_cons_self _ _)

theorem flipPat_altPat_sublist_succ : ∀ n, (flipPat (altPat n)).Sublist (altPat (n + 1))
  | 0 => by simp
  | 1 => by
    simp only [altPat_one, flipPat_cons, flipPat_nil, Quantifier.flip_all]
    rw [altPat_two]
    exact List.Sublist.cons_cons Quantifier.ex (List.nil_sublist _)
  | n + 2 => by
    have ih := flipPat_altPat_sublist_succ (n + 1)
    have h1 : altPat (n + 2) = (if Even n then .ex else .all) :: altPat (n + 1) := by rw [altPat]
    have h2 : altPat (n + 3) = (if Even (n + 1) then .ex else .all) :: altPat (n + 2) := by
      rw [altPat]
    rw [h1, h2, flipPat_cons]
    have hq : (if Even n then Quantifier.ex else .all).flip =
        if Even (n + 1) then Quantifier.ex else .all := by
      by_cases h : Even n <;> simp [h, Nat.even_add_one]
    rw [hq]
    exact List.Sublist.cons_cons _ ih

theorem replicate_ex_sublist_altPat_two_mul : ∀ n, (List.replicate n .ex).Sublist (altPat (2 * n))
  | 0 => by simp
  | n + 1 => by
    have ih := replicate_ex_sublist_altPat_two_mul n
    rw [show 2 * (n + 1) = 2 * n + 2 by omega]
    rcases n with _ | m
    · simp only [Nat.mul_zero, Nat.zero_add, List.replicate_one, altPat_two]
      exact List.Sublist.cons_cons Quantifier.ex (List.nil_sublist _)
    · rw [altPat_even_cons (by omega) ⟨m + 2, by omega⟩,
          altPat_odd_cons (by omega) ⟨m + 1, by omega⟩, List.replicate_succ]
      exact List.Sublist.cons_cons Quantifier.ex (ih.trans (List.sublist_cons_self _ _))

/-! ### Quantifier number of first-order bounded formulas -/

variable {L : Language} {α : Type*}

/-- The quantifier number of a bounded first-order formula: the total number of quantifier
occurrences (`∀`, with `∃` encoded as `¬∀¬` contributing 1). -/
def quantifierNumber : ∀ {n : ℕ}, L.BoundedFormula α n → ℕ
  | _, .falsum => 0
  | _, .equal _ _ => 0
  | _, .rel _ _ => 0
  | _, .imp φ ψ => quantifierNumber φ + quantifierNumber ψ
  | _, .all φ => quantifierNumber φ + 1

@[simp] theorem quantifierNumber_falsum {n : ℕ} :
    quantifierNumber (.falsum : L.BoundedFormula α n) = 0 := by rw [quantifierNumber]

@[simp] theorem quantifierNumber_bot {n : ℕ} :
    quantifierNumber (⊥ : L.BoundedFormula α n) = 0 := quantifierNumber_falsum

@[simp] theorem quantifierNumber_equal {n : ℕ} (t₁ t₂ : L.Term (α ⊕ Fin n)) :
    quantifierNumber (.equal t₁ t₂ : L.BoundedFormula α n) = 0 := by rw [quantifierNumber]

@[simp] theorem quantifierNumber_bdEqual {n : ℕ} (t₁ t₂ : L.Term (α ⊕ Fin n)) :
    quantifierNumber (t₁.bdEqual t₂) = 0 := quantifierNumber_equal t₁ t₂

@[simp] theorem quantifierNumber_rel {n l : ℕ} (R : L.Relations l)
    (ts : Fin l → L.Term (α ⊕ Fin n)) :
    quantifierNumber (.rel R ts : L.BoundedFormula α n) = 0 := by rw [quantifierNumber]

@[simp] theorem quantifierNumber_relations_boundedFormula {n l : ℕ} (R : L.Relations l)
    (ts : Fin l → L.Term (α ⊕ Fin n)) :
    quantifierNumber (R.boundedFormula ts) = 0 := quantifierNumber_rel R ts

@[simp] theorem quantifierNumber_imp {n : ℕ} (φ ψ : L.BoundedFormula α n) :
    quantifierNumber (φ.imp ψ) = quantifierNumber φ + quantifierNumber ψ := by
  rw [quantifierNumber]

@[simp] theorem quantifierNumber_all {n : ℕ} (φ : L.BoundedFormula α (n + 1)) :
    quantifierNumber φ.all = quantifierNumber φ + 1 := by rw [quantifierNumber]

@[simp] theorem quantifierNumber_not {n : ℕ} (φ : L.BoundedFormula α n) :
    quantifierNumber φ.not = quantifierNumber φ := by
  simp [BoundedFormula.not]

@[simp] theorem quantifierNumber_ex {n : ℕ} (φ : L.BoundedFormula α (n + 1)) :
    quantifierNumber φ.ex = quantifierNumber φ + 1 := by
  simp [BoundedFormula.ex]

@[simp] theorem quantifierNumber_top {n : ℕ} :
    quantifierNumber (⊤ : L.BoundedFormula α n) = 0 := by
  simp [Top.top]

@[simp] theorem quantifierNumber_inf {n : ℕ} (φ ψ : L.BoundedFormula α n) :
    quantifierNumber (φ ⊓ ψ) = quantifierNumber φ + quantifierNumber ψ := by
  simp [Min.min]

@[simp] theorem quantifierNumber_sup {n : ℕ} (φ ψ : L.BoundedFormula α n) :
    quantifierNumber (φ ⊔ ψ) = quantifierNumber φ + quantifierNumber ψ := by
  simp [Max.max]

theorem quantifierNumber_eq_zero_of_isQF {n : ℕ} {φ : L.BoundedFormula α n} (h : φ.IsQF) :
    quantifierNumber φ = 0 := by
  induction h with
  | falsum => simp
  | of_isAtomic ha =>
    cases ha with
    | equal => simp
    | rel => simp
  | imp _ _ ih₁ ih₂ => simp [ih₁, ih₂]

theorem isQF_of_quantifierNumber_eq_zero {n : ℕ} {φ : L.BoundedFormula α n}
    (h : quantifierNumber φ = 0) : φ.IsQF := by
  induction φ with
  | falsum => exact .falsum
  | equal t₁ t₂ => exact (BoundedFormula.IsAtomic.equal t₁ t₂).isQF
  | rel R ts => exact (BoundedFormula.IsAtomic.rel R ts).isQF
  | imp φ ψ ih₁ ih₂ =>
    simp only [quantifierNumber_imp, Nat.add_eq_zero_iff] at h
    exact (ih₁ h.1).imp (ih₂ h.2)
  | all =>
    simp only [quantifierNumber_all] at h
    omega

theorem quantifierNumber_eq_zero_iff_isQF {n : ℕ} {φ : L.BoundedFormula α n} :
    quantifierNumber φ = 0 ↔ φ.IsQF :=
  ⟨isQF_of_quantifierNumber_eq_zero, quantifierNumber_eq_zero_of_isQF⟩

@[simp] theorem quantifierNumber_castLE {m n : ℕ} (h : m ≤ n) (φ : L.BoundedFormula α m) :
    quantifierNumber (φ.castLE h) = quantifierNumber φ := by
  induction φ generalizing n with
  | falsum => simp [BoundedFormula.castLE]
  | equal => simp [BoundedFormula.castLE]
  | rel => simp [BoundedFormula.castLE]
  | imp _ _ ih₁ ih₂ => simp [BoundedFormula.castLE, ih₁, ih₂]
  | all _ ih => simp [BoundedFormula.castLE, ih]

theorem quantifierNumber_mapTermRel {L' : Language} {β : Type*} {g : ℕ → ℕ}
    (ft : ∀ n, L.Term (α ⊕ Fin n) → L'.Term (β ⊕ Fin (g n)))
    (fr : ∀ n, L.Relations n → L'.Relations n)
    (h : ∀ n, L'.BoundedFormula β (g (n + 1)) → L'.BoundedFormula β (g n + 1))
    (h_qn : ∀ n (ψ : L'.BoundedFormula β (g (n + 1))),
      quantifierNumber (h n ψ) = quantifierNumber ψ)
    {n : ℕ} (φ : L.BoundedFormula α n) :
    quantifierNumber (φ.mapTermRel ft fr h) = quantifierNumber φ := by
  induction φ with
  | falsum => simp [BoundedFormula.mapTermRel]
  | equal => simp [BoundedFormula.mapTermRel]
  | rel => simp [BoundedFormula.mapTermRel]
  | imp _ _ ih₁ ih₂ => simp [BoundedFormula.mapTermRel, ih₁, ih₂]
  | all _ ih => simp [BoundedFormula.mapTermRel, h_qn, ih]

@[simp] theorem quantifierNumber_liftAt {n : ℕ} (k m : ℕ) (φ : L.BoundedFormula α n) :
    quantifierNumber (φ.liftAt k m) = quantifierNumber φ := by
  unfold BoundedFormula.liftAt
  exact quantifierNumber_mapTermRel _ _ _ (fun _ ψ => quantifierNumber_castLE _ ψ) φ

@[simp] theorem quantifierNumber_relabel {β : Type*} {n k : ℕ} (g : α → β ⊕ Fin n)
    (φ : L.BoundedFormula α k) : quantifierNumber (φ.relabel g) = quantifierNumber φ := by
  unfold BoundedFormula.relabel
  exact quantifierNumber_mapTermRel _ _ _ (fun _ ψ => quantifierNumber_castLE _ ψ) φ

/-- Quantifier rank is always at most quantifier number. -/
theorem quantifierRank_le_quantifierNumber {n : ℕ} (φ : L.BoundedFormula α n) :
    Cslib.Logic.FO.quantifierRank φ ≤ quantifierNumber φ := by
  induction φ with
  | falsum => simp
  | equal => simp
  | rel => simp
  | imp _ _ ih₁ ih₂ =>
    simp only [Cslib.Logic.FO.quantifierRank_imp, quantifierNumber_imp]
    exact max_le (ih₁.trans (Nat.le_add_right _ _)) (ih₂.trans (Nat.le_add_left _ _))
  | all _ ih =>
    simp only [Cslib.Logic.FO.quantifierRank_all, quantifierNumber_all]
    exact Nat.succ_le_succ ih

/-! ### Prenex prefix and quantifier number preservation under `toPrenex` -/

/-- `HasPrefix P φ` asserts that `φ` is a prenex formula whose quantifier prefix is `P`
(outermost quantifier first) followed by a quantifier-free matrix. -/
inductive HasPrefix : List Quantifier → ∀ {n : ℕ}, L.BoundedFormula α n → Prop
  | nil {n : ℕ} {φ : L.BoundedFormula α n} (h : φ.IsQF) : HasPrefix [] φ
  | all {P : List Quantifier} {n : ℕ} {φ : L.BoundedFormula α (n + 1)}
      (h : HasPrefix P φ) : HasPrefix (.all :: P) φ.all
  | ex {P : List Quantifier} {n : ℕ} {φ : L.BoundedFormula α (n + 1)}
      (h : HasPrefix P φ) : HasPrefix (.ex :: P) φ.ex

theorem HasPrefix.quantifierNumber {P : List Quantifier} {n : ℕ} {φ : L.BoundedFormula α n}
    (h : HasPrefix P φ) : quantifierNumber φ = P.length := by
  induction h with
  | nil hqf => simp [quantifierNumber_eq_zero_of_isQF hqf]
  | all _ ih => simp [ih]
  | ex _ ih => simp [ih]

theorem HasPrefix.isPrenex {P : List Quantifier} {n : ℕ} {φ : L.BoundedFormula α n}
    (h : HasPrefix P φ) : φ.IsPrenex := by
  induction h with
  | nil hqf => exact hqf.isPrenex
  | all _ ih => exact ih.all
  | ex _ ih => exact ih.ex

theorem exists_hasPrefix_of_isPrenex {n : ℕ} {φ : L.BoundedFormula α n} (h : φ.IsPrenex) :
    ∃ P : List Quantifier, HasPrefix P φ := by
  induction h with
  | of_isQF hqf => exact ⟨[], .nil hqf⟩
  | all _ ih =>
    obtain ⟨P, hP⟩ := ih
    exact ⟨.all :: P, .all hP⟩
  | ex _ ih =>
    obtain ⟨P, hP⟩ := ih
    exact ⟨.ex :: P, .ex hP⟩

private theorem quantifierNumber_toPrenexImpRight {n : ℕ} {φ ψ : L.BoundedFormula α n}
    (hφ : φ.IsQF) (hψ : ψ.IsPrenex) :
    quantifierNumber (φ.toPrenexImpRight ψ) = quantifierNumber φ + quantifierNumber ψ := by
  induction hψ with
  | of_isQF hψ =>
    rw [hψ.toPrenexImpRight, quantifierNumber_imp]
  | all hψ ih =>
    unfold BoundedFormula.toPrenexImpRight
    rw [quantifierNumber_all, ih hφ.liftAt, quantifierNumber_liftAt, quantifierNumber_all]
    omega
  | ex hψ ih =>
    unfold BoundedFormula.toPrenexImpRight
    rw [quantifierNumber_ex, ih hφ.liftAt, quantifierNumber_liftAt, quantifierNumber_ex]
    omega

private theorem quantifierNumber_toPrenexImp {n : ℕ} {φ ψ : L.BoundedFormula α n}
    (hφ : φ.IsPrenex) (hψ : ψ.IsPrenex) :
    quantifierNumber (φ.toPrenexImp ψ) = quantifierNumber φ + quantifierNumber ψ := by
  induction hφ with
  | of_isQF hφ =>
    rw [hφ.toPrenexImp]
    exact quantifierNumber_toPrenexImpRight hφ hψ
  | all hφ ih =>
    unfold BoundedFormula.toPrenexImp
    rw [quantifierNumber_ex, ih hψ.liftAt, quantifierNumber_liftAt, quantifierNumber_all]
    omega
  | ex hφ ih =>
    unfold BoundedFormula.toPrenexImp
    rw [quantifierNumber_all, ih hψ.liftAt, quantifierNumber_liftAt, quantifierNumber_ex]
    omega

/-- Conversion to prenex normal form preserves quantifier number exactly. -/
@[simp] theorem quantifierNumber_toPrenex {n : ℕ} (φ : L.BoundedFormula α n) :
    quantifierNumber φ.toPrenex = quantifierNumber φ := by
  induction φ with
  | falsum => simp [BoundedFormula.toPrenex]
  | equal => simp [BoundedFormula.toPrenex]
  | rel => simp [BoundedFormula.toPrenex]
  | imp φ ψ ih₁ ih₂ =>
    rw [BoundedFormula.toPrenex,
      quantifierNumber_toPrenexImp φ.toPrenex_isPrenex ψ.toPrenex_isPrenex,
      ih₁, ih₂, quantifierNumber_imp]
  | all φ ih =>
    rw [BoundedFormula.toPrenex, quantifierNumber_all, ih, quantifierNumber_all]

/-- Every bounded formula has a prenex equivalent with a quantifier prefix of length equal to its
quantifier number. -/
theorem exists_prenex_hasPrefix_equiv {n : ℕ} (φ : L.BoundedFormula α n) :
    ∃ (P : List Quantifier) (ψ : L.BoundedFormula α n),
      P.length = quantifierNumber φ ∧ HasPrefix P ψ ∧
        ∀ (M : Type*) [L.Structure M] [Nonempty M] (v : α → M) (xs : Fin n → M),
          ψ.Realize v xs ↔ φ.Realize v xs := by
  obtain ⟨P, hP⟩ := exists_hasPrefix_of_isPrenex φ.toPrenex_isPrenex
  refine ⟨P, φ.toPrenex, ?_, hP, fun M _ _ v xs => φ.realize_toPrenex⟩
  rw [← hP.quantifierNumber, quantifierNumber_toPrenex]

end Papers.lipics_mfcs_2024_34
