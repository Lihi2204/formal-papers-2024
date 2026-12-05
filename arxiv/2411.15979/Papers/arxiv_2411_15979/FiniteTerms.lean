module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arthur Azevedo de Amorim, Cheng Zhang,
   Marco Gaboardi, "Kleene algebra with commutativity conditions is undecidable",
   arXiv:2411.15979 (v1), https://arxiv.org/abs/2411.15979v1. Original paper copyright (c) 2024
   Arthur Azevedo de Amorim, Cheng Zhang, and Marco Gaboardi, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by or affiliation with the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2411_15979.RegularLanguages

/-!
# Membership, Nullability, Finite-Language Terms, and Counterexamples

Membership characterization (`ofS_le_iff_mem_langHom`), the nullability homomorphism `nullHom`,
proper-star finiteness theorems (plus the `1∗` counterexamples in `FreePreKA`), unconditional
`FreeKA` finiteness, emptiness characterization (`exists_ofS_le_of_ne_zero`), finite-alphabet
universal terms `allTrace`, and mismatch terms `neqTerm`, formalized under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2411_15979.ofS_le_iff_mem_langHom`,
  `Papers.arxiv_2411_15979.freeKA_ofS_le_iff_mem`,
  `Papers.arxiv_2411_15979.relates_iff_mem_langHom`: trace membership characterization.
* `Papers.arxiv_2411_15979.nullHom`, `Papers.arxiv_2411_15979.nullHom_eq_true_iff_one_le`:
  nullability homomorphism `[-]_0` and equivalence `nullHom e = true ↔ 1 ≤ e`.
* `Papers.arxiv_2411_15979.IsProperStar`,
  `Papers.arxiv_2411_15979.eq_finset_sum_of_finite_lang_of_properStar`,
  `Papers.arxiv_2411_15979.eq_of_eq_langHom_of_properStar`,
  `Papers.arxiv_2411_15979.freeKA_eq_finset_sum_of_finite_lang`,
  `Papers.arxiv_2411_15979.freeKA_eq_of_eq_langHom`: finite-language sum representation and
  injectivity (plus `1∗` counterexamples `kstar_one_freePreKA_ne_one`, `kstar_one_mul_not_le`).
* `Papers.arxiv_2411_15979.exists_ofS_le_of_ne_zero`, `Papers.arxiv_2411_15979.allCharTerm`,
  `Papers.arxiv_2411_15979.allTrace`, `Papers.arxiv_2411_15979.neqTerm`,
  `Papers.arxiv_2411_15979.mul_allTrace_le_allTrace_of_properStar`: emptiness characterization
  and finite-alphabet universal / mismatch terms.

## Source correspondence

* `arXiv:2411.15979v1`, Section 2.2 (`\label{thm:membership-characterization}`, `main.tex` lines
  536–623):
  `ofS_le_iff_mem_langHom`, `freeKA_ofS_le_iff_mem`, `IsProperStar`,
  `eq_finset_sum_of_finite_lang_of_properStar`, `eq_of_eq_langHom_of_properStar`,
  `freeKA_eq_finset_sum_of_finite_lang`, `freeKA_eq_of_eq_langHom`,
  `exists_ofS_le_of_ne_zero`, `mul_allTrace_le_allTrace_of_properStar`,
  `freeKA_mul_allTrace_le_allTrace`, `nullHom`, `nullHom_eq_true_iff_one_le`, and counterexamples
  `kstar_one_freePreKA_ne_one`, `kstar_one_mul_not_le`.
* `arXiv:2411.15979v1`, Section 3 (`\label{thm:soundness}`, `main.tex` lines 778–781):
  `allTrace`, `neqTerm`, `of_neq_le_neqTerm`.

## Formalization Notes

* `arXiv:2411.15979v1`, Section 2.2 (`\label{thm:finite-term}`, `main.tex:550-554`;
  `\label{thm:finiteness-injective}`, `main.tex:564-568`; unlabelled theorem `main.tex:598-600`)
  assert that every `e : FreePreKA X` with finite language `l e` satisfies `e = ∑ l e`, that `l`
  is injective on terms with finite language, and that `e * X∗ ≤ X∗`. In `FreePreKA X`, `e = 1∗`
  has finite language `{1}`, yet `1∗ ≠ 1` (`kstar_one_freePreKA_ne_one`) and `1∗ * s∗ ≰ s∗`
  (`kstar_one_mul_not_le`), proved via the universal morphism into `KozenPreKA`. The repaired
  statements hold unconditionally in `FreeKA X` (`freeKA_eq_finset_sum_of_finite_lang`,
  `freeKA_eq_of_eq_langHom`, `freeKA_mul_allTrace_le_allTrace`) and hold in `FreePreKA X` for all
  proper-star terms (`IsProperStar`, where starred subterms `d∗` satisfy `nullHom d = false`).
  Corollary `\label{thm:emptiness-characterization}` (`main.tex:579-583`) holds unconditionally as
  stated (`exists_ofS_le_of_ne_zero`).
-/

public section

namespace Papers.arxiv_2411_15979

open scoped Computability

universe u v

/-! ### Membership Characterization (`s ≤ e ↔ s ∈ l e`) -/

private theorem ofS_le_of_mem_langHom_reg {X : CommSet.{u}} (s : TraceMonoid X)
    (r : RegularExpression X) (hs : s ∈ langHom (FreePreKA.mk r)) :
    FreePreKA.ofS s ≤ FreePreKA.mk r := by
  induction r generalizing s with
  | zero => simp at hs
  | epsilon =>
      change s ∈ langHom (FreePreKA.mk 1) at hs
      rw [FreePreKA.mk_one, map_one, RegMonoidLang.mem_one] at hs
      change FreePreKA.ofS s ≤ FreePreKA.mk 1
      rw [hs, FreePreKA.mk_one, map_one]
  | char x =>
      rw [FreePreKA.mk_char, langHom_of, RegLang.mem_of] at hs
      rw [hs, FreePreKA.ofS_of, FreePreKA.mk_char]
  | plus r₁ r₂ ih₁ ih₂ =>
      change s ∈ langHom (FreePreKA.mk r₁ + FreePreKA.mk r₂) at hs
      rw [map_add, RegMonoidLang.mem_add] at hs
      change FreePreKA.ofS s ≤ FreePreKA.mk r₁ + FreePreKA.mk r₂
      rcases hs with hs₁ | hs₂
      · exact (ih₁ s hs₁).trans le_sup_left
      · exact (ih₂ s hs₂).trans le_sup_right
  | comp r₁ r₂ ih₁ ih₂ =>
      change s ∈ langHom (FreePreKA.mk r₁ * FreePreKA.mk r₂) at hs
      rw [map_mul, RegMonoidLang.mem_mul] at hs
      obtain ⟨s₁, hs₁, s₂, hs₂, rfl⟩ := hs
      change FreePreKA.ofS (s₁ * s₂) ≤ FreePreKA.mk r₁ * FreePreKA.mk r₂
      rw [map_mul]
      exact mul_le_mul' (ih₁ s₁ hs₁) (ih₂ s₂ hs₂)
  | star r ih =>
      rw [FreePreKA.mk_star, langHom.map_kstar, RegMonoidLang.mem_kstar] at hs
      obtain ⟨n, hsn⟩ := hs
      rw [FreePreKA.mk_star]
      have hpow : FreePreKA.ofS s ≤ (FreePreKA.mk r) ^ n := by
        induction n generalizing s with
        | zero =>
            rw [pow_zero] at hsn ⊢
            exact (RegMonoidLang.mem_one.mp hsn) ▸ (map_one FreePreKA.ofS).le
        | succ n ihn =>
            rw [pow_succ, RegMonoidLang.mem_mul] at hsn
            obtain ⟨s₁, hs₁, s₂, hs₂, rfl⟩ := hsn
            rw [map_mul, pow_succ]
            exact mul_le_mul' (ihn s₁ hs₁) (ih s₂ hs₂)
      exact hpow.trans (pow_le_preKstar (FreePreKA.mk r) n)

/-- **Membership characterization (`thm:membership-characterization`)**: for `s : TraceMonoid X`
and `e : FreePreKA X`, `FreePreKA.ofS s ≤ e ↔ s ∈ langHom e`. -/
theorem ofS_le_iff_mem_langHom {X : CommSet.{u}} {s : TraceMonoid X} {e : FreePreKA X} :
    FreePreKA.ofS s ≤ e ↔ s ∈ langHom e := by
  refine ⟨fun hle ↦ ?_, fun hmem ↦ ?_⟩
  · have hsub := RegMonoidLang.le_iff_subset.mp (langHom.mono hle)
    rw [langHom_ofS] at hsub
    exact hsub (RegLang.mem_ofS.mpr rfl)
  · obtain ⟨r, rfl⟩ := FreePreKA.mk_surjective e
    exact ofS_le_of_mem_langHom_reg s r hmem

/-- **Membership characterization in `FreeKA X`**: `FreeKA.ofS s ≤ e ↔ s ∈ freeKAToRegLang e`.
-/
theorem freeKA_ofS_le_iff_mem {X : CommSet.{u}} {s : TraceMonoid X} {e : FreeKA X} :
    FreeKA.ofS s ≤ e ↔ s ∈ freeKAToRegLang e := by
  refine ⟨fun hle ↦ ?_, fun hmem ↦ ?_⟩
  · have hsub := RegMonoidLang.le_iff_subset.mp (freeKAToRegLang.mono hle)
    rw [freeKAToRegLang_ofS] at hsub
    exact hsub (RegLang.mem_ofS.mpr rfl)
  · obtain ⟨e', rfl⟩ := FreePreKA.toFreeKA_surjective e
    have hcomp := congrFun (congrArg DFunLike.coe (freeKAToRegLang_comp_toFreeKA (X := X))) e'
    rw [PreKleeneHom.comp_apply] at hcomp
    rw [hcomp] at hmem
    have hpre : FreePreKA.ofS s ≤ e' := ofS_le_iff_mem_langHom.mpr hmem
    simpa [FreePreKA.toFreeKA_ofS] using FreePreKA.toFreeKA.mono hpre

/-- Relates characterization in language form: `Relates e s s' ↔ inlS s * inrS s' ∈ langHom e`. -/
theorem relates_iff_mem_langHom {X : CommSet.{u}} {Y : CommSet.{v}}
    {e : FreePreKA (X.oplus Y)} {s : TraceMonoid X} {s' : TraceMonoid Y} :
    Relates e s s' ↔ inlS s * inrS s' ∈ langHom e := by
  rw [relates_iff, ofS_le_iff_mem_langHom]

/-! ### Nullability Homomorphism `[-]_0` -/

/-- Nullability homomorphism `[-]_0 : FreePreKA X →ₚₖ Bool` sending every symbol `x : X` to `0`.
-/
def nullHom {X : CommSet.{u}} : FreePreKA X →ₚₖ Bool :=
  FreePreKA.lift ⟨fun _ ↦ false, fun _ ↦ (monoidToCommSet Bool).comm_refl _⟩

@[simp] theorem nullHom_of {X : CommSet.{u}} (x : X) : nullHom (FreePreKA.of x) = false := by
  change FreePreKA.lift (X := X)
    ⟨fun _ ↦ false, fun _ ↦ (monoidToCommSet Bool).comm_refl _⟩ (FreePreKA.of x) = false
  rw [FreePreKA.lift_of]
  rfl

@[simp] theorem nullHom_ofS {X : CommSet.{u}} [DecidableEq (TraceMonoid X)] (s : TraceMonoid X) :
    nullHom (FreePreKA.ofS s) = decide (s = 1) := by
  induction s using TraceMonoid.induction_on with | h w =>
  induction w using FreeMonoid.inductionOn' with
  | one =>
      rw [map_one (TraceMonoid.mk X), map_one, map_one]
      simp [bool_one_eq_true]
  | of_mul x w _ =>
      have hne : TraceMonoid.of x * TraceMonoid.mk X w ≠ 1 := fun h1 ↦ by
        have hlen := congrArg TraceMonoid.wordLength h1
        simp only [TraceMonoid.wordLength_mul, TraceMonoid.wordLength_of,
          TraceMonoid.wordLength_one] at hlen
        omega
      rw [map_mul (TraceMonoid.mk X), TraceMonoid.mk_of, map_mul FreePreKA.ofS,
        FreePreKA.ofS_of, map_mul nullHom, nullHom_of, bool_mul_def, Bool.false_and]
      exact (decide_eq_false hne).symm

private theorem regLang_one_le_iff_mem_langHom {X : CommSet.{u}} {e : FreePreKA X} :
    nullHom e = true ↔ (1 : TraceMonoid X) ∈ langHom e := by
  obtain ⟨r, rfl⟩ := FreePreKA.mk_surjective e
  induction r with
  | zero => simp
  | epsilon => simp
  | char x =>
      have hne : (1 : TraceMonoid X) ≠ TraceMonoid.of x := fun h1 ↦ by
        have := congrArg TraceMonoid.wordLength h1; simp at this
      simp [hne]
  | plus p q ihp ihq =>
      change nullHom (FreePreKA.mk p + FreePreKA.mk q) = true ↔
        (1 : TraceMonoid X) ∈ langHom (FreePreKA.mk p + FreePreKA.mk q)
      rw [map_add, map_add, RegMonoidLang.mem_add, bool_add_def, Bool.or_eq_true, ihp, ihq]
  | comp p q ihp ihq =>
      change nullHom (FreePreKA.mk p * FreePreKA.mk q) = true ↔
        (1 : TraceMonoid X) ∈ langHom (FreePreKA.mk p * FreePreKA.mk q)
      rw [map_mul, map_mul, RegMonoidLang.mem_mul, bool_mul_def, Bool.and_eq_true, ihp, ihq]
      constructor
      · rintro ⟨hp, hq⟩; exact ⟨1, hp, 1, hq, mul_one 1⟩
      · rintro ⟨s₁, hs₁, s₂, hs₂, hm⟩
        have hlen : TraceMonoid.wordLength s₁ + TraceMonoid.wordLength s₂ = 0 := by
          rw [← TraceMonoid.wordLength_mul, hm, TraceMonoid.wordLength_one]
        have hs₁1 : s₁ = 1 := TraceMonoid.wordLength_eq_zero_iff.mp (by omega)
        have hs₂1 : s₂ = 1 := TraceMonoid.wordLength_eq_zero_iff.mp (by omega)
        exact ⟨hs₁1 ▸ hs₁, hs₂1 ▸ hs₂⟩
  | star p _ =>
      rw [FreePreKA.mk_star, nullHom.map_kstar, bool_kstar_apply, langHom.map_kstar,
        RegMonoidLang.mem_kstar]
      exact iff_of_true rfl ⟨0, RegMonoidLang.mem_one.mpr rfl⟩

/-- **Nullability equivalence (`main.tex` lines 617–622)**:
`nullHom e = true ↔ (1 : FreePreKA X) ≤ e`. -/
theorem nullHom_eq_true_iff_one_le {X : CommSet.{u}} {e : FreePreKA X} :
    nullHom e = true ↔ (1 : FreePreKA X) ≤ e := by
  rw [regLang_one_le_iff_mem_langHom, ← ofS_le_iff_mem_langHom, map_one]

/-- When `nullHom e = false`, `¬ ((1 : TraceMonoid X) ∈ langHom e)` and `¬ ((1 : FreePreKA X) ≤ e)`.
-/
theorem not_mem_one_langHom_of_nullHom_false {X : CommSet.{u}} {e : FreePreKA X}
    (h : nullHom e = false) : (1 : TraceMonoid X) ∉ langHom e := by
  intro hmem
  have ht := regLang_one_le_iff_mem_langHom.mpr hmem
  rw [h] at ht
  cases ht

/-- Embed a `Bool` nullability value into any `PreKleeneAlgebra` as `0` or `1`. -/
def boolZeroOne {α : Type*} [PreKleeneAlgebra α] (b : Bool) : α := if b then 1 else 0

theorem boolZeroOne_def {α : Type*} [PreKleeneAlgebra α] (b : Bool) :
    (boolZeroOne b : α) = if b then 1 else 0 := by
  rfl

@[simp] theorem boolZeroOne_false {α : Type*} [PreKleeneAlgebra α] :
    (boolZeroOne false : α) = 0 := by rfl

@[simp] theorem boolZeroOne_true {α : Type*} [PreKleeneAlgebra α] :
    (boolZeroOne true : α) = 1 := by rfl

/-- `boolZeroOne` preserves `+` and `*`. -/
@[simp] theorem boolZeroOne_add {α : Type*} [PreKleeneAlgebra α] (a b : Bool) :
    (boolZeroOne (a + b) : α) = boolZeroOne a + boolZeroOne b := by
  cases a <;> cases b <;> simp [boolZeroOne]

@[simp] theorem boolZeroOne_mul {α : Type*} [PreKleeneAlgebra α] (a b : Bool) :
    (boolZeroOne (a * b) : α) = boolZeroOne a * boolZeroOne b := by
  cases a <;> cases b <;> simp [boolZeroOne]

/-- `boolZeroOne b` commutes with every element of a `PreKleeneAlgebra`. -/
theorem boolZeroOne_mul_comm {α : Type*} [PreKleeneAlgebra α] (b : Bool) (x : α) :
    boolZeroOne b * x = x * boolZeroOne b := by
  cases b <;> simp [boolZeroOne]

@[simp] theorem nullHom_add_eq_or {X : CommSet.{u}} (e₁ e₂ : FreePreKA X) :
    nullHom (e₁ + e₂) = (nullHom e₁ || nullHom e₂) := by
  rw [map_add, bool_add_def]

@[simp] theorem nullHom_mul_eq_and {X : CommSet.{u}} (e₁ e₂ : FreePreKA X) :
    nullHom (e₁ * e₂) = (nullHom e₁ && nullHom e₂) := by
  rw [map_mul, bool_mul_def]

theorem nullHom_kstar {X : CommSet.{u}} (e : FreePreKA X) :
    nullHom (e∗) = true := by
  rw [nullHom.map_kstar, bool_kstar_apply]

/-! ### Proper-Star Terms, Finiteness Theorems, and Counterexamples (`1∗` in `FreePreKA`) -/

/-- A `RegularExpression X` is **proper-star** if every starred subterm `d.star` satisfies
`nullHom (FreePreKA.mk d) = false` (no starred subterm accepts `1`). -/
def RegExpr.IsProperStar {X : CommSet.{u}} : RegularExpression X → Prop
  | 0 => True
  | 1 => True
  | .char _ => True
  | p + q => RegExpr.IsProperStar p ∧ RegExpr.IsProperStar q
  | p * q => RegExpr.IsProperStar p ∧ RegExpr.IsProperStar q
  | .star p => RegExpr.IsProperStar p ∧ nullHom (FreePreKA.mk p) = false

/-- A term `e : FreePreKA X` is **proper-star** if it is represented by a `RegularExpression X`
whose starred subterms have `nullHom = false`. -/
def IsProperStar {X : CommSet.{u}} (e : FreePreKA X) : Prop :=
  ∃ r : RegularExpression X, FreePreKA.mk r = e ∧ RegExpr.IsProperStar r

theorem isProperStar_def {X : CommSet.{u}} (e : FreePreKA X) :
    IsProperStar e = ∃ r : RegularExpression X, FreePreKA.mk r = e ∧ RegExpr.IsProperStar r := by
  rfl

theorem isProperStar_iff {X : CommSet.{u}} {e : FreePreKA X} :
    IsProperStar e ↔ ∃ r : RegularExpression X, FreePreKA.mk r = e ∧ RegExpr.IsProperStar r :=
  Iff.rfl

@[simp] theorem isProperStar_zero {X : CommSet.{u}} : IsProperStar (0 : FreePreKA X) :=
  ⟨0, rfl, trivial⟩

@[simp] theorem isProperStar_one {X : CommSet.{u}} : IsProperStar (1 : FreePreKA X) :=
  ⟨1, rfl, trivial⟩

@[simp] theorem isProperStar_of {X : CommSet.{u}} (x : X) : IsProperStar (FreePreKA.of x) :=
  ⟨.char x, rfl, trivial⟩

theorem IsProperStar.add {X : CommSet.{u}} {e₁ e₂ : FreePreKA X}
    (h₁ : IsProperStar e₁) (h₂ : IsProperStar e₂) : IsProperStar (e₁ + e₂) := by
  obtain ⟨r₁, rfl, hp₁⟩ := h₁
  obtain ⟨r₂, rfl, hp₂⟩ := h₂
  exact ⟨r₁ + r₂, rfl, hp₁, hp₂⟩

theorem IsProperStar.mul {X : CommSet.{u}} {e₁ e₂ : FreePreKA X}
    (h₁ : IsProperStar e₁) (h₂ : IsProperStar e₂) : IsProperStar (e₁ * e₂) := by
  obtain ⟨r₁, rfl, hp₁⟩ := h₁
  obtain ⟨r₂, rfl, hp₂⟩ := h₂
  exact ⟨r₁ * r₂, rfl, hp₁, hp₂⟩

theorem isProperStar_ofS {X : CommSet.{u}} (s : TraceMonoid X) :
    IsProperStar (FreePreKA.ofS s) := by
  induction s using TraceMonoid.induction_on with | h w =>
  induction w using FreeMonoid.inductionOn' with
  | one => simp
  | of_mul x w ih =>
      rw [map_mul, TraceMonoid.mk_of, map_mul, FreePreKA.ofS_of]
      exact (isProperStar_of x).mul ih

theorem IsProperStar.kstar {X : CommSet.{u}} {e : FreePreKA X}
    (h : IsProperStar e) (hnull : nullHom e = false) : IsProperStar (e∗) := by
  obtain ⟨r, rfl, hp⟩ := h
  exact ⟨r.star, rfl, hp, hnull⟩

theorem isProperStar_finset_sum {X : CommSet.{u}} {ι : Type*} (s : Finset ι)
    (f : ι → FreePreKA X) (hf : ∀ i ∈ s, IsProperStar (f i)) :
    IsProperStar (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, isProperStar_zero]
  | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private theorem infinite_langHom_star_of_nonempty_of_null_false {X : CommSet.{u}}
    {r : RegularExpression X} (hnull : nullHom (FreePreKA.mk r) = false)
    (hne : ((langHom (FreePreKA.mk r) : RegLang X) : Set (TraceMonoid X)).Nonempty) :
    ((langHom (FreePreKA.mk r.star) : RegLang X) : Set (TraceMonoid X)).Infinite := by
  obtain ⟨s, hs⟩ := hne
  have hs1 : s ≠ 1 := fun h1 ↦ not_mem_one_langHom_of_nullHom_false hnull (h1 ▸ hs)
  have hsub : Set.range (fun n : ℕ ↦ s ^ n) ⊆
      ((langHom (FreePreKA.mk r.star) : RegLang X) : Set (TraceMonoid X)) := by
    rintro _ ⟨n, rfl⟩
    change s ^ n ∈ langHom (FreePreKA.mk r.star)
    rw [FreePreKA.mk_star, langHom.map_kstar, RegMonoidLang.mem_kstar]
    refine ⟨n, ?_⟩
    clear hs1 hnull
    induction n with
    | zero => exact RegMonoidLang.mem_one.mpr (pow_zero s)
    | succ n ih =>
        rw [pow_succ (langHom (FreePreKA.mk r)) n, RegMonoidLang.mem_mul]
        exact ⟨s ^ n, ih, s, hs, (pow_succ s n).symm⟩
  exact (TraceMonoid.infinite_range_pow_of_ne_one hs1).mono hsub

private def regChars {X : CommSet.{u}} : RegularExpression X → Set X
  | 0 => ∅
  | 1 => ∅
  | .char x => {x}
  | p + q => regChars p ∪ regChars q
  | p * q => regChars p ∪ regChars q
  | .star p => regChars p

private theorem finite_regChars {X : CommSet.{u}} (r : RegularExpression X) :
    (regChars r).Finite := by
  induction r with
  | zero => exact Set.finite_empty
  | epsilon => exact Set.finite_empty
  | char x => exact Set.finite_singleton x
  | plus _ _ ihp ihq => exact ihp.union ihq
  | comp _ _ ihp ihq => exact ihp.union ihq
  | star _ ih => exact ih

private theorem mem_langHom_factors_through_regChars {X : CommSet.{u}}
    (r : RegularExpression X) :
    ∀ s ∈ langHom (FreePreKA.mk r),
      ∃ s' : TraceMonoid (CommSubset X (regChars r)),
        TraceMonoid.map (CommSubset.incl X (regChars r)) s' = s := by
  let S := regChars r
  let emb : TraceMonoid (CommSubset X S) →* TraceMonoid X :=
    TraceMonoid.map (CommSubset.incl X S)
  have hsub : ∀ r₀ : RegularExpression X, regChars r₀ ⊆ S →
      ∀ s ∈ langHom (FreePreKA.mk r₀), ∃ s' : TraceMonoid (CommSubset X S), emb s' = s := by
    intro r₀ hr₀
    induction r₀ with
    | zero => intro s hs; simp at hs
    | epsilon =>
        intro s hs
        change s ∈ langHom (FreePreKA.mk 1) at hs
        rw [FreePreKA.mk_one, map_one, RegMonoidLang.mem_one] at hs
        exact ⟨1, hs ▸ map_one emb⟩
    | char x =>
        intro s hs
        rw [FreePreKA.mk_char, langHom_of, RegLang.mem_of] at hs
        have hxS : x ∈ S := hr₀ (Set.mem_singleton x)
        let a : CommSubset X S := ⟨x, hxS⟩
        refine ⟨TraceMonoid.of a, ?_⟩
        change TraceMonoid.map (CommSubset.incl X S) (TraceMonoid.of a) = s
        rw [TraceMonoid.map_of, CommSubset.incl_apply]
        exact hs.symm
    | plus p q ihp ihq =>
        intro s hs
        change s ∈ langHom (FreePreKA.mk p + FreePreKA.mk q) at hs
        rw [map_add, RegMonoidLang.mem_add] at hs
        rcases hs with hsp | hsq
        · exact ihp (Set.subset_union_left.trans hr₀) s hsp
        · exact ihq (Set.subset_union_right.trans hr₀) s hsq
    | comp p q ihp ihq =>
        intro s hs
        change s ∈ langHom (FreePreKA.mk p * FreePreKA.mk q) at hs
        rw [map_mul, RegMonoidLang.mem_mul] at hs
        obtain ⟨s₁, hs₁, s₂, hs₂, rfl⟩ := hs
        obtain ⟨s₁', rfl⟩ := ihp (Set.subset_union_left.trans hr₀) s₁ hs₁
        obtain ⟨s₂', rfl⟩ := ihq (Set.subset_union_right.trans hr₀) s₂ hs₂
        exact ⟨s₁' * s₂', map_mul emb s₁' s₂'⟩
    | star p ihp =>
        intro s hs
        rw [FreePreKA.mk_star, langHom.map_kstar, RegMonoidLang.mem_kstar] at hs
        obtain ⟨n, hsn⟩ := hs
        have hpr : regChars p ⊆ S := hr₀
        clear hr₀
        induction n generalizing s with
        | zero =>
            rw [pow_zero, RegMonoidLang.mem_one] at hsn
            exact ⟨1, hsn ▸ map_one emb⟩
        | succ n ihn =>
            rw [pow_succ, RegMonoidLang.mem_mul] at hsn
            obtain ⟨s₁, hs₁, s₂, hs₂, rfl⟩ := hsn
            obtain ⟨s₁', rfl⟩ := ihn s₁ hs₁
            obtain ⟨s₂', rfl⟩ := ihp hpr s₂ hs₂
            exact ⟨s₁' * s₂', map_mul emb s₁' s₂'⟩
  exact hsub r Set.Subset.rfl

private theorem finite_langHom_of_wordLength_le {X : CommSet.{u}}
    (r : RegularExpression X) (M : ℕ) :
    {s : TraceMonoid X | s ∈ langHom (FreePreKA.mk r) ∧ TraceMonoid.wordLength s ≤ M}.Finite := by
  have : Finite (CommSubset X (regChars r)) := (finite_regChars r).to_subtype
  let emb : TraceMonoid (CommSubset X (regChars r)) →* TraceMonoid X :=
    TraceMonoid.map (CommSubset.incl X (regChars r))
  refine ((TraceMonoid.finite_setOf_wordLength_lt
    (X := CommSubset X (regChars r)) (M + 1)).image emb).subset ?_
  intro s ⟨hs, hlen⟩
  obtain ⟨s', rfl⟩ := mem_langHom_factors_through_regChars r s hs
  refine ⟨s', ?_, rfl⟩
  rw [TraceMonoid.wordLength_map] at hlen
  exact Nat.lt_succ_of_le hlen

private theorem finset_sum_mul' {ι α : Type*} [NonUnitalNonAssocSemiring α]
    (s : Finset ι) (f : ι → α) (b : α) :
    (∑ i ∈ s, f i) * b = ∑ i ∈ s, f i * b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, add_mul, ih, Finset.sum_insert ha]

private theorem finset_mul_sum' {ι α : Type*} [NonUnitalNonAssocSemiring α]
    (s : Finset ι) (f : ι → α) (a : α) :
    a * ∑ i ∈ s, f i = ∑ i ∈ s, a * f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert b s hb ih => rw [Finset.sum_insert hb, mul_add, ih, Finset.sum_insert hb]

private theorem regExpr_eq_finset_sum_of_finite_lang_of_properStar {X : CommSet.{u}}
    (r : RegularExpression X) (hp : RegExpr.IsProperStar r)
    (hfin : ((langHom (FreePreKA.mk r) : RegLang X) : Set (TraceMonoid X)).Finite) :
    FreePreKA.mk r = ∑ s ∈ hfin.toFinset, FreePreKA.ofS s := by
  induction r with
  | zero =>
      change (0 : FreePreKA X) = ∑ s ∈ hfin.toFinset, FreePreKA.ofS s
      have hempty : hfin.toFinset = ∅ := by ext s; simp
      rw [hempty, Finset.sum_empty]
  | epsilon =>
      change (1 : FreePreKA X) = ∑ s ∈ hfin.toFinset, FreePreKA.ofS s
      have hsing : hfin.toFinset = {1} := by ext s; simp
      rw [hsing, Finset.sum_singleton, map_one]
  | char x =>
      have hsing : hfin.toFinset = {TraceMonoid.of x} := by ext s; simp
      rw [hsing, Finset.sum_singleton, FreePreKA.ofS_of, FreePreKA.mk_char]
  | plus p q ihp ihq =>
      rcases hp with ⟨hpp, hpq⟩
      have hsubp : ((langHom (FreePreKA.mk p) : RegLang X) : Set (TraceMonoid X)).Finite :=
        hfin.subset fun s hs ↦ by
          change s ∈ langHom (FreePreKA.mk p + FreePreKA.mk q)
          rw [map_add, RegMonoidLang.mem_add]
          exact Or.inl hs
      have hsubq : ((langHom (FreePreKA.mk q) : RegLang X) : Set (TraceMonoid X)).Finite :=
        hfin.subset fun s hs ↦ by
          change s ∈ langHom (FreePreKA.mk p + FreePreKA.mk q)
          rw [map_add, RegMonoidLang.mem_add]
          exact Or.inr hs
      have hle_lhs : FreePreKA.mk (p.plus q) ≤ ∑ s ∈ hfin.toFinset, FreePreKA.ofS s := by
        change FreePreKA.mk p + FreePreKA.mk q ≤ _
        rw [ihp hpp hsubp, ihq hpq hsubq]
        refine sup_le (finset_sum_le_iff.mpr fun s hs ↦ le_finset_sum_of_mem ?_)
          (finset_sum_le_iff.mpr fun s hs ↦ le_finset_sum_of_mem ?_)
        · rw [Set.Finite.mem_toFinset] at hs ⊢
          change s ∈ langHom (FreePreKA.mk p + FreePreKA.mk q)
          rw [map_add, RegMonoidLang.mem_add]
          exact Or.inl hs
        · rw [Set.Finite.mem_toFinset] at hs ⊢
          change s ∈ langHom (FreePreKA.mk p + FreePreKA.mk q)
          rw [map_add, RegMonoidLang.mem_add]
          exact Or.inr hs
      have hle_rhs : (∑ s ∈ hfin.toFinset, FreePreKA.ofS s) ≤ FreePreKA.mk (p.plus q) :=
        finset_sum_le_iff.mpr fun s hs ↦
          ofS_le_iff_mem_langHom.mpr ((Set.Finite.mem_toFinset hfin).mp hs)
      exact le_antisymm hle_lhs hle_rhs
  | comp p q ihp ihq =>
      rcases hp with ⟨hpp, hpq⟩
      classical
      by_cases hpe : ((langHom (FreePreKA.mk p) : RegLang X) : Set (TraceMonoid X)) = ∅
      · have hfinp : ((langHom (FreePreKA.mk p) : RegLang X) : Set (TraceMonoid X)).Finite := by
          rw [hpe]; exact Set.finite_empty
        have hp0 : FreePreKA.mk p = 0 := by
          rw [ihp hpp hfinp]
          have he : hfinp.toFinset = ∅ := by ext s; simp [hpe]
          rw [he, Finset.sum_empty]
        have htot :
            ((langHom (FreePreKA.mk (p.comp q)) : RegLang X) : Set (TraceMonoid X)) = ∅ := by
          ext s
          change s ∈ langHom (FreePreKA.mk p * FreePreKA.mk q) ↔ s ∈ (∅ : Set (TraceMonoid X))
          rw [map_mul]
          simp only [RegMonoidLang.mem_mul, Set.mem_empty_iff_false,
            iff_false, not_exists, not_and]
          intro a ha _ _ _
          have hae : a ∈ (∅ : Set (TraceMonoid X)) := by rwa [← hpe]
          exact hae
        have het : hfin.toFinset = ∅ := by
          ext s; simp only [Set.Finite.mem_toFinset, Finset.notMem_empty, iff_false]
          intro hs; change s ∈ ((langHom (FreePreKA.mk (p.comp q)) : RegLang X) : Set _) at hs
          rw [htot] at hs; exact hs
        change FreePreKA.mk p * FreePreKA.mk q = _
        rw [hp0, zero_mul, het, Finset.sum_empty]
      · by_cases hqe : ((langHom (FreePreKA.mk q) : RegLang X) : Set (TraceMonoid X)) = ∅
        · have hfinq : ((langHom (FreePreKA.mk q) : RegLang X) : Set (TraceMonoid X)).Finite := by
            rw [hqe]; exact Set.finite_empty
          have hq0 : FreePreKA.mk q = 0 := by
            rw [ihq hpq hfinq]
            have he : hfinq.toFinset = ∅ := by ext s; simp [hqe]
            rw [he, Finset.sum_empty]
          have htot :
              ((langHom (FreePreKA.mk (p.comp q)) : RegLang X) : Set (TraceMonoid X)) = ∅ := by
            ext s
            change s ∈ langHom (FreePreKA.mk p * FreePreKA.mk q) ↔ s ∈ (∅ : Set (TraceMonoid X))
            rw [map_mul]
            simp only [RegMonoidLang.mem_mul, Set.mem_empty_iff_false,
              iff_false, not_exists, not_and]
            intro _ _ b hb _
            have hbe : b ∈ (∅ : Set (TraceMonoid X)) := by rwa [← hqe]
            exact hbe
          have het : hfin.toFinset = ∅ := by
            ext s; simp only [Set.Finite.mem_toFinset, Finset.notMem_empty, iff_false]
            intro hs; change s ∈ ((langHom (FreePreKA.mk (p.comp q)) : RegLang X) : Set _) at hs
            rw [htot] at hs; exact hs
          change FreePreKA.mk p * FreePreKA.mk q = _
          rw [hq0, mul_zero, het, Finset.sum_empty]
        · obtain ⟨sp, hsp⟩ := Set.nonempty_iff_ne_empty.mpr hpe
          obtain ⟨sq, hsq⟩ := Set.nonempty_iff_ne_empty.mpr hqe
          let M : ℕ := hfin.toFinset.sup TraceMonoid.wordLength
          have hbound : ∀ t ∈ langHom (FreePreKA.mk (p.comp q)), TraceMonoid.wordLength t ≤ M :=
            fun t ht ↦ Finset.le_sup (f := TraceMonoid.wordLength)
              ((Set.Finite.mem_toFinset hfin).mpr ht)
          have hfinp : ((langHom (FreePreKA.mk p) : RegLang X) : Set (TraceMonoid X)).Finite := by
            refine (finite_langHom_of_wordLength_le p M).subset fun a ha ↦ ⟨ha, ?_⟩
            have hmem : a * sq ∈ langHom (FreePreKA.mk (p.comp q)) := by
              change _ ∈ langHom (FreePreKA.mk p * FreePreKA.mk q)
              rw [map_mul]
              exact RegMonoidLang.mem_mul.mpr ⟨a, ha, sq, hsq, rfl⟩
            have hleM := hbound (a * sq) hmem
            rw [TraceMonoid.wordLength_mul] at hleM
            omega
          have hfinq : ((langHom (FreePreKA.mk q) : RegLang X) : Set (TraceMonoid X)).Finite := by
            refine (finite_langHom_of_wordLength_le q M).subset fun b hb ↦ ⟨hb, ?_⟩
            have hmem : sp * b ∈ langHom (FreePreKA.mk (p.comp q)) := by
              change _ ∈ langHom (FreePreKA.mk p * FreePreKA.mk q)
              rw [map_mul]
              exact RegMonoidLang.mem_mul.mpr ⟨sp, hsp, b, hb, rfl⟩
            have hleM := hbound (sp * b) hmem
            rw [TraceMonoid.wordLength_mul] at hleM
            omega
          have hle_lhs : FreePreKA.mk (p.comp q) ≤ ∑ s ∈ hfin.toFinset, FreePreKA.ofS s := by
            change FreePreKA.mk p * FreePreKA.mk q ≤ _
            rw [ihp hpp hfinp, ihq hpq hfinq, finset_sum_mul']
            refine finset_sum_le_iff.mpr fun a ha ↦ ?_
            rw [finset_mul_sum']
            refine finset_sum_le_iff.mpr fun b hb ↦ ?_
            rw [← map_mul]
            refine le_finset_sum_of_mem ?_
            rw [Set.Finite.mem_toFinset] at ha hb ⊢
            change _ ∈ langHom (FreePreKA.mk p * FreePreKA.mk q)
            rw [map_mul]
            exact RegMonoidLang.mem_mul.mpr ⟨a, ha, b, hb, rfl⟩
          have hle_rhs : (∑ s ∈ hfin.toFinset, FreePreKA.ofS s) ≤ FreePreKA.mk (p.comp q) :=
            finset_sum_le_iff.mpr fun s hs ↦
              ofS_le_iff_mem_langHom.mpr ((Set.Finite.mem_toFinset hfin).mp hs)
          exact le_antisymm hle_lhs hle_rhs
  | star p ih =>
      rcases hp with ⟨hpp, hnull⟩
      by_cases hne : ((langHom (FreePreKA.mk p) : RegLang X) : Set (TraceMonoid X)).Nonempty
      · exact False.elim (infinite_langHom_star_of_nonempty_of_null_false hnull hne hfin)
      · rw [Set.not_nonempty_iff_eq_empty] at hne
        have hfinp : ((langHom (FreePreKA.mk p) : RegLang X) : Set (TraceMonoid X)).Finite := by
          rw [hne]; exact Set.finite_empty
        have hp0 : FreePreKA.mk p = 0 := by
          rw [ih hpp hfinp]
          have he : hfinp.toFinset = ∅ := by ext s; simp [hne]
          rw [he, Finset.sum_empty]
        have hstar : FreePreKA.mk p.star = 1 := by rw [FreePreKA.mk_star, hp0, preKstar_zero]
        have hsing : hfin.toFinset = {1} := by
          ext s
          rw [Set.Finite.mem_toFinset, Finset.mem_singleton]
          refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
          · have hle : FreePreKA.ofS s ≤ 1 := hstar ▸ ofS_le_iff_mem_langHom.mpr h
            have hs' : s ∈ langHom (1 : FreePreKA X) := ofS_le_iff_mem_langHom.mp hle
            simpa using hs'
          · rw [h]
            exact ofS_le_iff_mem_langHom.mp (by rw [map_one, hstar])
        rw [hsing, Finset.sum_singleton, map_one, hstar]

/-- **Repaired Theorem 6 (`thm:finite-term`) in `FreePreKA X`**: if `e : FreePreKA X` is
proper-star (in particular star-free) and `langHom e` is finite, then `e` equals the finite sum
of its traces. -/
theorem eq_finset_sum_of_finite_lang_of_properStar {X : CommSet.{u}} {e : FreePreKA X}
    (hp : IsProperStar e)
    (hfin : ((langHom e : RegLang X) : Set (TraceMonoid X)).Finite) :
    e = ∑ s ∈ hfin.toFinset, FreePreKA.ofS s := by
  obtain ⟨r, rfl, hpr⟩ := hp
  exact regExpr_eq_finset_sum_of_finite_lang_of_properStar r hpr hfin

/-- **Repaired Corollary 7 (`thm:finiteness-injective`) in `FreePreKA X`**: `langHom` is
injective on proper-star terms with finite languages. -/
theorem eq_of_eq_langHom_of_properStar {X : CommSet.{u}} {e₁ e₂ : FreePreKA X}
    (hp₁ : IsProperStar e₁) (hp₂ : IsProperStar e₂)
    (hfin₁ : ((langHom e₁ : RegLang X) : Set (TraceMonoid X)).Finite)
    (heq : langHom e₁ = langHom e₂) : e₁ = e₂ := by
  have hfin₂ : ((langHom e₂ : RegLang X) : Set (TraceMonoid X)).Finite := by
    rw [← heq]; exact hfin₁
  rw [eq_finset_sum_of_finite_lang_of_properStar hp₁ hfin₁,
    eq_finset_sum_of_finite_lang_of_properStar hp₂ hfin₂]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext s
  simp [heq]

private theorem freeKA_regExpr_eq_finset_sum_of_finite_lang {X : CommSet.{u}}
    (r : RegularExpression X)
    (hfin : ((freeKAToRegLang (FreeKA.mk r) : RegLang X) : Set (TraceMonoid X)).Finite) :
    FreeKA.mk r = ∑ s ∈ hfin.toFinset, FreeKA.ofS s := by
  induction r with
  | zero =>
      change (0 : FreeKA X) = ∑ s ∈ hfin.toFinset, FreeKA.ofS s
      have hempty : hfin.toFinset = ∅ := by ext s; simp
      rw [hempty, Finset.sum_empty]
  | epsilon =>
      change (1 : FreeKA X) = ∑ s ∈ hfin.toFinset, FreeKA.ofS s
      have hsing : hfin.toFinset = {1} := by ext s; simp
      rw [hsing, Finset.sum_singleton, map_one]
  | char x =>
      have hsing : hfin.toFinset = {TraceMonoid.of x} := by
        ext s
        rw [Set.Finite.mem_toFinset, Finset.mem_singleton]
        refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
        · have hle : FreeKA.ofS s ≤ FreeKA.of x := by
            rw [← FreeKA.mk_char]
            exact freeKA_ofS_le_iff_mem.mpr h
          have hs' : s ∈ freeKAToRegLang (FreeKA.ofS (TraceMonoid.of x)) := by
            rw [FreeKA.ofS_of]
            exact freeKA_ofS_le_iff_mem.mp hle
          rw [freeKAToRegLang_ofS, RegLang.mem_ofS] at hs'
          exact hs'
        · rw [h, FreeKA.mk_char, ← FreeKA.ofS_of]
          exact freeKA_ofS_le_iff_mem.mp le_rfl
      rw [hsing, Finset.sum_singleton, FreeKA.ofS_of, FreeKA.mk_char]
  | plus p q ihp ihq =>
      have hsubp :
          ((freeKAToRegLang (FreeKA.mk p) : RegLang X) : Set (TraceMonoid X)).Finite :=
        hfin.subset fun s hs ↦ by
          change s ∈ freeKAToRegLang (FreeKA.mk p + FreeKA.mk q)
          rw [map_add, RegMonoidLang.mem_add]
          exact Or.inl hs
      have hsubq :
          ((freeKAToRegLang (FreeKA.mk q) : RegLang X) : Set (TraceMonoid X)).Finite :=
        hfin.subset fun s hs ↦ by
          change s ∈ freeKAToRegLang (FreeKA.mk p + FreeKA.mk q)
          rw [map_add, RegMonoidLang.mem_add]
          exact Or.inr hs
      have hle_lhs : FreeKA.mk (p.plus q) ≤ ∑ s ∈ hfin.toFinset, FreeKA.ofS s := by
        change FreeKA.mk p + FreeKA.mk q ≤ _
        rw [ihp hsubp, ihq hsubq]
        refine sup_le (finset_sum_le_iff.mpr fun s hs ↦ le_finset_sum_of_mem ?_)
          (finset_sum_le_iff.mpr fun s hs ↦ le_finset_sum_of_mem ?_)
        · rw [Set.Finite.mem_toFinset] at hs ⊢
          change s ∈ freeKAToRegLang (FreeKA.mk p + FreeKA.mk q)
          rw [map_add, RegMonoidLang.mem_add]
          exact Or.inl hs
        · rw [Set.Finite.mem_toFinset] at hs ⊢
          change s ∈ freeKAToRegLang (FreeKA.mk p + FreeKA.mk q)
          rw [map_add, RegMonoidLang.mem_add]
          exact Or.inr hs
      have hle_rhs : (∑ s ∈ hfin.toFinset, FreeKA.ofS s) ≤ FreeKA.mk (p.plus q) :=
        finset_sum_le_iff.mpr fun s hs ↦
          freeKA_ofS_le_iff_mem.mpr ((Set.Finite.mem_toFinset hfin).mp hs)
      exact le_antisymm hle_lhs hle_rhs
  | comp p q ihp ihq =>
      classical
      by_cases hpe :
          ((freeKAToRegLang (FreeKA.mk p) : RegLang X) : Set (TraceMonoid X)) = ∅
      · have hfinp :
            ((freeKAToRegLang (FreeKA.mk p) : RegLang X) : Set (TraceMonoid X)).Finite := by
          rw [hpe]; exact Set.finite_empty
        have hp0 : FreeKA.mk p = 0 := by
          rw [ihp hfinp]
          have he : hfinp.toFinset = ∅ := by ext s; simp [hpe]
          rw [he, Finset.sum_empty]
        have htot :
            ((freeKAToRegLang (FreeKA.mk (p.comp q)) : RegLang X) : Set (TraceMonoid X)) = ∅ := by
          ext s
          change s ∈ freeKAToRegLang (FreeKA.mk p * FreeKA.mk q) ↔ s ∈ (∅ : Set (TraceMonoid X))
          rw [map_mul]
          simp only [RegMonoidLang.mem_mul, Set.mem_empty_iff_false,
            iff_false, not_exists, not_and]
          intro a ha _ _ _
          have hae : a ∈ (∅ : Set (TraceMonoid X)) := by rwa [← hpe]
          exact hae
        have het : hfin.toFinset = ∅ := by
          ext s; simp only [Set.Finite.mem_toFinset, Finset.notMem_empty, iff_false]
          intro hs; change s ∈ ((freeKAToRegLang (FreeKA.mk (p.comp q)) : RegLang X) : Set _) at hs
          rw [htot] at hs; exact hs
        change FreeKA.mk p * FreeKA.mk q = _
        rw [hp0, zero_mul, het, Finset.sum_empty]
      · by_cases hqe :
            ((freeKAToRegLang (FreeKA.mk q) : RegLang X) : Set (TraceMonoid X)) = ∅
        · have hfinq :
              ((freeKAToRegLang (FreeKA.mk q) : RegLang X) : Set (TraceMonoid X)).Finite := by
            rw [hqe]; exact Set.finite_empty
          have hq0 : FreeKA.mk q = 0 := by
            rw [ihq hfinq]
            have he : hfinq.toFinset = ∅ := by ext s; simp [hqe]
            rw [he, Finset.sum_empty]
          have htot :
              ((freeKAToRegLang (FreeKA.mk (p.comp q)) : RegLang X) : Set (TraceMonoid X)) = ∅ := by
            ext s
            change s ∈ freeKAToRegLang (FreeKA.mk p * FreeKA.mk q) ↔ s ∈ (∅ : Set (TraceMonoid X))
            rw [map_mul]
            simp only [RegMonoidLang.mem_mul, Set.mem_empty_iff_false,
              iff_false, not_exists, not_and]
            intro _ _ b hb _
            have hbe : b ∈ (∅ : Set (TraceMonoid X)) := by rwa [← hqe]
            exact hbe
          have het : hfin.toFinset = ∅ := by
            ext s; simp only [Set.Finite.mem_toFinset, Finset.notMem_empty, iff_false]
            intro hs
            change s ∈ ((freeKAToRegLang (FreeKA.mk (p.comp q)) : RegLang X) : Set _) at hs
            rw [htot] at hs; exact hs
          change FreeKA.mk p * FreeKA.mk q = _
          rw [hq0, mul_zero, het, Finset.sum_empty]
        · obtain ⟨sp, hsp⟩ := Set.nonempty_iff_ne_empty.mpr hpe
          obtain ⟨sq, hsq⟩ := Set.nonempty_iff_ne_empty.mpr hqe
          let M : ℕ := hfin.toFinset.sup TraceMonoid.wordLength
          have hbound :
              ∀ t ∈ freeKAToRegLang (FreeKA.mk (p.comp q)), TraceMonoid.wordLength t ≤ M :=
            fun t ht ↦ Finset.le_sup (f := TraceMonoid.wordLength)
              ((Set.Finite.mem_toFinset hfin).mpr ht)
          have hlang (re : RegularExpression X) :
              freeKAToRegLang (FreeKA.mk re) = langHom (FreePreKA.mk re) := by
            have hto : FreePreKA.toFreeKA (FreePreKA.mk re) = FreeKA.mk re := by
              induction re with
              | zero => exact map_zero FreePreKA.toFreeKA
              | epsilon => exact map_one FreePreKA.toFreeKA
              | char x => exact FreePreKA.toFreeKA_of x
              | plus r₁ r₂ ihr₁ ihr₂ =>
                  change FreePreKA.toFreeKA (FreePreKA.mk r₁ + FreePreKA.mk r₂) =
                    FreeKA.mk r₁ + FreeKA.mk r₂
                  rw [map_add, ihr₁, ihr₂]
              | comp r₁ r₂ ihr₁ ihr₂ =>
                  change FreePreKA.toFreeKA (FreePreKA.mk r₁ * FreePreKA.mk r₂) =
                    FreeKA.mk r₁ * FreeKA.mk r₂
                  rw [map_mul, ihr₁, ihr₂]
              | star r₁ ihr₁ =>
                  rw [FreePreKA.mk_star, FreePreKA.toFreeKA.map_kstar, ihr₁, FreeKA.mk_star]
            rw [← hto]
            have hc := congrFun (congrArg DFunLike.coe (freeKAToRegLang_comp_toFreeKA (X := X)))
              (FreePreKA.mk re)
            rw [PreKleeneHom.comp_apply] at hc
            exact hc
          have hfinp :
              ((freeKAToRegLang (FreeKA.mk p) : RegLang X) : Set (TraceMonoid X)).Finite := by
            rw [hlang p]
            refine (finite_langHom_of_wordLength_le p M).subset fun a ha ↦ ⟨ha, ?_⟩
            have ha' : a ∈ freeKAToRegLang (FreeKA.mk p) := by rw [hlang p]; exact ha
            have hmem : a * sq ∈ freeKAToRegLang (FreeKA.mk (p.comp q)) := by
              change _ ∈ freeKAToRegLang (FreeKA.mk p * FreeKA.mk q)
              rw [map_mul]
              exact RegMonoidLang.mem_mul.mpr ⟨a, ha', sq, hsq, rfl⟩
            have hleM := hbound (a * sq) hmem
            rw [TraceMonoid.wordLength_mul] at hleM
            omega
          have hfinq :
              ((freeKAToRegLang (FreeKA.mk q) : RegLang X) : Set (TraceMonoid X)).Finite := by
            rw [hlang q]
            refine (finite_langHom_of_wordLength_le q M).subset fun b hb ↦ ⟨hb, ?_⟩
            have hb' : b ∈ freeKAToRegLang (FreeKA.mk q) := by rw [hlang q]; exact hb
            have hmem : sp * b ∈ freeKAToRegLang (FreeKA.mk (p.comp q)) := by
              change _ ∈ freeKAToRegLang (FreeKA.mk p * FreeKA.mk q)
              rw [map_mul]
              exact RegMonoidLang.mem_mul.mpr ⟨sp, hsp, b, hb', rfl⟩
            have hleM := hbound (sp * b) hmem
            rw [TraceMonoid.wordLength_mul] at hleM
            omega
          have hle_lhs : FreeKA.mk (p.comp q) ≤ ∑ s ∈ hfin.toFinset, FreeKA.ofS s := by
            change FreeKA.mk p * FreeKA.mk q ≤ _
            rw [ihp hfinp, ihq hfinq, finset_sum_mul']
            refine finset_sum_le_iff.mpr fun a ha ↦ ?_
            rw [finset_mul_sum']
            refine finset_sum_le_iff.mpr fun b hb ↦ ?_
            rw [← map_mul]
            refine le_finset_sum_of_mem ?_
            rw [Set.Finite.mem_toFinset] at ha hb ⊢
            change _ ∈ freeKAToRegLang (FreeKA.mk p * FreeKA.mk q)
            rw [map_mul]
            exact RegMonoidLang.mem_mul.mpr ⟨a, ha, b, hb, rfl⟩
          have hle_rhs : (∑ s ∈ hfin.toFinset, FreeKA.ofS s) ≤ FreeKA.mk (p.comp q) :=
            finset_sum_le_iff.mpr fun s hs ↦
              freeKA_ofS_le_iff_mem.mpr ((Set.Finite.mem_toFinset hfin).mp hs)
          exact le_antisymm hle_lhs hle_rhs
  | star p ih =>
      by_cases hne1 :
          ∃ s ∈ (freeKAToRegLang (FreeKA.mk p) : RegLang X), s ≠ 1
      · obtain ⟨s, hs, hs1⟩ := hne1
        have hsub : Set.range (fun n : ℕ ↦ s ^ n) ⊆
            ((freeKAToRegLang (FreeKA.mk p.star) : RegLang X) : Set (TraceMonoid X)) := by
          rintro _ ⟨n, rfl⟩
          change s ^ n ∈ freeKAToRegLang (FreeKA.mk p.star)
          rw [FreeKA.mk_star, freeKAToRegLang.map_kstar, RegMonoidLang.mem_kstar]
          refine ⟨n, ?_⟩
          clear hs1
          induction n with
          | zero => exact RegMonoidLang.mem_one.mpr (pow_zero s)
          | succ n ihn =>
              rw [pow_succ (freeKAToRegLang (FreeKA.mk p)) n, RegMonoidLang.mem_mul]
              exact ⟨s ^ n, ihn, s, hs, (pow_succ s n).symm⟩
        exact False.elim ((TraceMonoid.infinite_range_pow_of_ne_one hs1).mono hsub hfin)
      · have hsub1 : (freeKAToRegLang (FreeKA.mk p) : RegLang X) ≤ 1 := by
          rw [RegMonoidLang.le_iff_subset]
          intro s hs
          by_contra hs1
          exact hne1 ⟨s, hs, hs1⟩
        have hfinp :
            ((freeKAToRegLang (FreeKA.mk p) : RegLang X) : Set (TraceMonoid X)).Finite :=
          (Set.finite_singleton 1).subset (RegMonoidLang.le_iff_subset.mp hsub1)
        have hp_le1 : FreeKA.mk p ≤ 1 := by
          rw [ih hfinp]
          refine finset_sum_le_iff.mpr fun s hs ↦ ?_
          rw [Set.Finite.mem_toFinset] at hs
          have hs1 : s = 1 :=
            RegMonoidLang.mem_one.mp (RegMonoidLang.le_iff_subset.mp hsub1 hs)
          rw [hs1, map_one]
        have hstar : FreeKA.mk p.star = 1 := by
          rw [FreeKA.mk_star]
          refine le_antisymm ?_ one_le_kstar
          have hm : FreeKA.mk p * (1 : FreeKA X) ≤ 1 := by simpa [mul_one] using hp_le1
          exact (mul_one ((FreeKA.mk p)∗)).symm.trans_le (kstar_mul_le_self hm)
        have hsing : hfin.toFinset = {1} := by
          ext s
          rw [Set.Finite.mem_toFinset, Finset.mem_singleton]
          refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
          · have hle : FreeKA.ofS s ≤ 1 := hstar ▸ freeKA_ofS_le_iff_mem.mpr h
            have hs' : s ∈ freeKAToRegLang (1 : FreeKA X) := freeKA_ofS_le_iff_mem.mp hle
            simpa using hs'
          · rw [h]
            exact freeKA_ofS_le_iff_mem.mp (by rw [map_one, hstar])
        rw [hsing, Finset.sum_singleton, map_one, hstar]

/-- **Unconditional finite-term representation (`thm:finite-term`) in `FreeKA X`**: if
`freeKAToRegLang e` is finite, then `e = ∑ s ∈ hfin.toFinset, FreeKA.ofS s`. -/
theorem freeKA_eq_finset_sum_of_finite_lang {X : CommSet.{u}} {e : FreeKA X}
    (hfin : ((freeKAToRegLang e : RegLang X) : Set (TraceMonoid X)).Finite) :
    e = ∑ s ∈ hfin.toFinset, FreeKA.ofS s := by
  obtain ⟨r, rfl⟩ := FreeKA.mk_surjective e
  exact freeKA_regExpr_eq_finset_sum_of_finite_lang r hfin

/-- **Unconditional finiteness injectivity (`thm:finiteness-injective`) in `FreeKA X`**: if
`freeKAToRegLang e₁ = freeKAToRegLang e₂` and `freeKAToRegLang e₁` is finite,
then `e₁ = e₂`. -/
theorem freeKA_eq_of_eq_langHom {X : CommSet.{u}} {e₁ e₂ : FreeKA X}
    (hfin₁ : ((freeKAToRegLang e₁ : RegLang X) : Set (TraceMonoid X)).Finite)
    (heq : freeKAToRegLang e₁ = freeKAToRegLang e₂) : e₁ = e₂ := by
  have hfin₂ : ((freeKAToRegLang e₂ : RegLang X) : Set (TraceMonoid X)).Finite := by
    rw [← heq]; exact hfin₁
  rw [freeKA_eq_finset_sum_of_finite_lang hfin₁, freeKA_eq_finset_sum_of_finite_lang hfin₂]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext s
  simp [heq]

/-- Every non-zero term `e ≠ 0` in `FreePreKA X` dominates some trace `ofS s ≤ e`
(`thm:emptiness-characterization`). -/
theorem exists_ofS_le_of_ne_zero {X : CommSet.{u}} {e : FreePreKA X} (he : e ≠ 0) :
    ∃ s : TraceMonoid X, FreePreKA.ofS s ≤ e := by
  have hl : langHom e ≠ 0 := by
    intro h0
    obtain ⟨r, rfl⟩ := FreePreKA.mk_surjective e
    have hzero :
        ∀ r' : RegularExpression X, langHom (FreePreKA.mk r') = 0 → FreePreKA.mk r' = 0 := by
      intro r' hr'
      induction r' with
      | zero => rfl
      | epsilon =>
          exfalso
          have h1 : (1 : TraceMonoid X) ∈ (0 : RegLang X) := by
            rw [← hr']
            change (1 : TraceMonoid X) ∈ langHom (1 : FreePreKA X)
            rw [map_one]; exact RegMonoidLang.mem_one.mpr rfl
          exact RegMonoidLang.notMem_zero 1 h1
      | char x =>
          exfalso
          have hx : TraceMonoid.of x ∈ (0 : RegLang X) := by
            rw [← hr', FreePreKA.mk_char, langHom_of]; exact RegLang.mem_of.mpr rfl
          exact RegMonoidLang.notMem_zero _ hx
      | plus p q ihp ihq =>
          change langHom (FreePreKA.mk p + FreePreKA.mk q) = 0 at hr'
          rw [map_add] at hr'
          have hp0 : langHom (FreePreKA.mk p) = 0 := by
            ext s; refine ⟨fun hs ↦ ?_, fun hs ↦ (RegMonoidLang.notMem_zero s hs).elim⟩
            have : s ∈ langHom (FreePreKA.mk p) + langHom (FreePreKA.mk q) := Or.inl hs
            rwa [hr'] at this
          have hq0 : langHom (FreePreKA.mk q) = 0 := by
            ext s; refine ⟨fun hs ↦ ?_, fun hs ↦ (RegMonoidLang.notMem_zero s hs).elim⟩
            have : s ∈ langHom (FreePreKA.mk p) + langHom (FreePreKA.mk q) := Or.inr hs
            rwa [hr'] at this
          change FreePreKA.mk p + FreePreKA.mk q = 0
          rw [ihp hp0, ihq hq0, add_zero]
      | comp p q ihp ihq =>
          change langHom (FreePreKA.mk p * FreePreKA.mk q) = 0 at hr'
          rw [map_mul] at hr'
          by_cases hpe : ((langHom (FreePreKA.mk p) : RegLang X) : Set (TraceMonoid X)) = ∅
          · have hp0 : langHom (FreePreKA.mk p) = 0 := SetLike.ext' hpe
            change FreePreKA.mk p * FreePreKA.mk q = 0
            rw [ihp hp0, zero_mul]
          · obtain ⟨sp, hsp⟩ := Set.nonempty_iff_ne_empty.mpr hpe
            have hqe : ((langHom (FreePreKA.mk q) : RegLang X) : Set (TraceMonoid X)) = ∅ := by
              ext sq; refine ⟨fun hsq ↦ ?_, fun h ↦ h.elim⟩
              have hmem : sp * sq ∈ langHom (FreePreKA.mk p) * langHom (FreePreKA.mk q) :=
                RegMonoidLang.mem_mul.mpr ⟨sp, hsp, sq, hsq, rfl⟩
              rw [hr'] at hmem
              exact RegMonoidLang.notMem_zero _ hmem
            have hq0 : langHom (FreePreKA.mk q) = 0 := SetLike.ext' hqe
            change FreePreKA.mk p * FreePreKA.mk q = 0
            rw [ihq hq0, mul_zero]
      | star p _ =>
          exfalso
          have h1 : (1 : TraceMonoid X) ∈ (0 : RegLang X) := by
            rw [← hr', FreePreKA.mk_star, langHom.map_kstar, RegMonoidLang.mem_kstar]
            exact ⟨0, RegMonoidLang.mem_one.mpr rfl⟩
          exact RegMonoidLang.notMem_zero 1 h1
    exact he (hzero r h0)
  have hne : ((langHom e : RegLang X) : Set (TraceMonoid X)).Nonempty := by
    rw [Set.nonempty_iff_ne_empty]
    intro hemp
    exact hl (SetLike.ext' hemp)
  obtain ⟨s, hs⟩ := hne
  exact ⟨s, ofS_le_iff_mem_langHom.mpr hs⟩

/-- A term `e : FreePreKA X` equals `0` iff its regular language is `0`
(`thm:emptiness-characterization`). -/
theorem langHom_eq_zero_iff {X : CommSet.{u}} {e : FreePreKA X} : langHom e = 0 ↔ e = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ map_zero langHom⟩
  by_contra hne
  obtain ⟨s, hs⟩ := exists_ofS_le_of_ne_zero hne
  have hmem := ofS_le_iff_mem_langHom.mp hs
  rw [h] at hmem
  exact RegMonoidLang.notMem_zero s hmem

/-! ### Finite-Alphabet Universal Terms `X∗`, Absorption, and Mismatch Terms `X^{≠}` -/

/-- Sum of all generators `∑ x : X, FreePreKA.of x` over a finite commutable set `X`. -/
def allCharTerm (X : CommSet.{u}) [Fintype X] : FreePreKA X :=
  ∑ x : X, FreePreKA.of x

theorem allCharTerm_def (X : CommSet.{u}) [Fintype X] :
    allCharTerm X = ∑ x : X, FreePreKA.of x := by
  rfl

/-- Kleene star `(∑ x : X, FreePreKA.of x)∗` (`X∗` in `FreePreKA X`) over a finite commutable
set `X`. -/
def allTrace (X : CommSet.{u}) [Fintype X] : FreePreKA X :=
  (allCharTerm X)∗

theorem allTrace_def (X : CommSet.{u}) [Fintype X] :
    allTrace X = (allCharTerm X)∗ := by
  rfl

/-- Sum of all generators `∑ x : X, FreeKA.of x` in `FreeKA X`. -/
def allCharTermKA (X : CommSet.{u}) [Fintype X] : FreeKA X :=
  ∑ x : X, FreeKA.of x

theorem allCharTermKA_def (X : CommSet.{u}) [Fintype X] :
    allCharTermKA X = ∑ x : X, FreeKA.of x := by
  rfl

/-- Kleene star `X∗` in `FreeKA X`. -/
def allTraceKA (X : CommSet.{u}) [Fintype X] : FreeKA X :=
  (allCharTermKA X)∗

theorem allTraceKA_def (X : CommSet.{u}) [Fintype X] :
    allTraceKA X = (allCharTermKA X)∗ := by
  rfl

/-- Mismatch alphabet term `X^{≠} := ∑_{x ≠ y} x_l y_r` in `FreePreKA X.double` (`main.tex:780`).
-/
def neqTerm (X : CommSet.{u}) [Fintype X] [DecidableEq X] : FreePreKA X.double :=
  ∑ x : X, ∑ y ∈ Finset.univ.erase x, FreePreKA.of (Sum.inl x) * FreePreKA.of (Sum.inr y)

theorem neqTerm_def (X : CommSet.{u}) [Fintype X] [DecidableEq X] :
    neqTerm X =
      ∑ x : X, ∑ y ∈ Finset.univ.erase x, FreePreKA.of (Sum.inl x) * FreePreKA.of (Sum.inr y) := by
  rfl

theorem of_le_allCharTerm {X : CommSet.{u}} [Fintype X] (x : X) :
    FreePreKA.of x ≤ allCharTerm X :=
  le_finset_sum_of_mem (Finset.mem_univ x)

theorem of_le_allTrace {X : CommSet.{u}} [Fintype X] (x : X) :
    FreePreKA.of x ≤ allTrace X :=
  (of_le_allCharTerm x).trans (self_le_preKstar _)

theorem ofS_le_allTrace {X : CommSet.{u}} [Fintype X] (s : TraceMonoid X) :
    FreePreKA.ofS s ≤ allTrace X := by
  induction s using TraceMonoid.induction_on with | h w =>
  induction w using FreeMonoid.inductionOn' with
  | one => rw [map_one, map_one]; exact one_le_preKstar _
  | of_mul x w ih =>
      rw [map_mul, TraceMonoid.mk_of, map_mul, FreePreKA.ofS_of]
      calc
        FreePreKA.of x * FreePreKA.ofS (TraceMonoid.mk X w)
          ≤ allCharTerm X * allTrace X := mul_le_mul' (of_le_allCharTerm x) ih
        _ ≤ allTrace X := mul_preKstar_le (allCharTerm X)

theorem mul_allTrace_le_allTrace_of_ofS {X : CommSet.{u}} [Fintype X] (s : TraceMonoid X) :
    FreePreKA.ofS s * allTrace X ≤ allTrace X := by
  induction s using TraceMonoid.induction_on with | h w =>
  induction w using FreeMonoid.inductionOn' with
  | one => simp
  | of_mul x w ih =>
      rw [map_mul, TraceMonoid.mk_of, map_mul, FreePreKA.ofS_of, mul_assoc]
      exact (mul_right_mono ih).trans
        ((mul_left_mono (of_le_allCharTerm x)).trans (mul_preKstar_le (allCharTerm X)))

/-- **Repaired absorption theorem (`main.tex` lines 598–600) in `FreePreKA X`**: if `X` is finite
and `e : FreePreKA X` is proper-star with finite language, then `e * allTrace X ≤ allTrace X`. -/
theorem mul_allTrace_le_allTrace_of_properStar {X : CommSet.{u}} [Fintype X] {e : FreePreKA X}
    (hp : IsProperStar e)
    (hfin : ((langHom e : RegLang X) : Set (TraceMonoid X)).Finite) :
    e * allTrace X ≤ allTrace X := by
  rw [eq_finset_sum_of_finite_lang_of_properStar hp hfin, finset_sum_mul']
  exact finset_sum_le_iff.mpr fun s _ ↦ mul_allTrace_le_allTrace_of_ofS s

/-- **Unconditional absorption theorem (`main.tex` lines 598–600) in `FreeKA X`**: if `X` is finite
and `e : FreeKA X` has finite language, then `e * allTraceKA X ≤ allTraceKA X`. -/
theorem freeKA_mul_allTrace_le_allTrace {X : CommSet.{u}} [Fintype X] {e : FreeKA X}
    (hfin : ((freeKAToRegLang e : RegLang X) : Set (TraceMonoid X)).Finite) :
    e * allTraceKA X ≤ allTraceKA X := by
  have hofS (s : TraceMonoid X) : FreeKA.ofS s * allTraceKA X ≤ allTraceKA X := by
    have hpre : FreePreKA.ofS s * allTrace X ≤ allTrace X := mul_allTrace_le_allTrace_of_ofS s
    have hto : FreePreKA.toFreeKA (allTrace X) = allTraceKA X := by
      simp [allTrace, allTraceKA, allCharTerm, allCharTermKA, FreePreKA.toFreeKA.map_kstar]
    simpa [map_mul, hto] using FreePreKA.toFreeKA.mono hpre
  rw [freeKA_eq_finset_sum_of_finite_lang hfin, finset_sum_mul']
  exact finset_sum_le_iff.mpr fun s _ ↦ hofS s

@[simp]
theorem langHom_allTrace {X : CommSet.{u}} [Fintype X] :
    (langHom (allTrace X) : Set (TraceMonoid X)) = Set.univ := by
  ext s
  simp only [SetLike.mem_coe, Set.mem_univ, iff_true]
  exact ofS_le_iff_mem_langHom.mp (ofS_le_allTrace s)

theorem of_neq_le_neqTerm {X : CommSet.{u}} [Fintype X] [DecidableEq X] {x y : X} (hxy : x ≠ y) :
    FreePreKA.of (Sum.inl x : X.double) * FreePreKA.of (Sum.inr y : X.double) ≤ neqTerm X := by
  refine (le_finset_sum_of_mem (s := Finset.univ.erase x)
    (f := fun y' : X ↦ FreePreKA.of (X := X.double) (Sum.inl x) *
      FreePreKA.of (X := X.double) (Sum.inr y'))
    (Finset.mem_erase.mpr ⟨hxy.symm, Finset.mem_univ y⟩)).trans ?_
  exact le_finset_sum_of_mem (α := FreePreKA X.double)
    (s := (Finset.univ : Finset X.carrier)) (Finset.mem_univ x)

/-- **Counterexample to `thm:finite-term` and `thm:finiteness-injective` for `1∗` in `FreePreKA`**:
the language of `(1 : FreePreKA X)∗` is the finite singleton `{1}`. -/
theorem langHom_kstar_one {X : CommSet.{u}} : langHom ((1 : FreePreKA X)∗) = 1 := by
  rw [langHom.map_kstar, map_one, kstar_one]

/-- Counterexample showing `1∗ ≠ 1` in `FreePreKA X` via the universal morphism into `KozenPreKA`.
-/
theorem kstar_one_freePreKA_ne_one (X : CommSet.{u}) : ((1 : FreePreKA X)∗) ≠ 1 := by
  let f : CommHom X (monoidToCommSet KozenPreKA) :=
    ⟨fun _ ↦ (1 : KozenPreKA), fun _ ↦ (monoidToCommSet KozenPreKA).comm_refl _⟩
  let φ : FreePreKA X →ₚₖ KozenPreKA := FreePreKA.lift f
  intro h
  have h1 := congrArg φ h
  rw [φ.map_kstar, map_one] at h1
  exact KozenPreKA.kstar_one_ne_one h1

/-- **Counterexample to `main.tex:598-600` (`e * X∗ ≤ X∗`) for `e = 1∗` in `FreePreKA`**:
mapping `x ↦ 0` in `KozenPreKA` gives `(of x)∗ = 0∗ = 1` and `(1∗) * (of x)∗ = ⊤ * 1 = ⊤ ≰ 1`. -/
theorem kstar_one_mul_not_le (X : CommSet.{u}) (x : X) :
    ¬ ((1 : FreePreKA X)∗ * (FreePreKA.of x)∗ ≤ (FreePreKA.of x)∗) := by
  let f : CommHom X (monoidToCommSet KozenPreKA) :=
    ⟨fun _ ↦ (0 : KozenPreKA), fun _ ↦ (monoidToCommSet KozenPreKA).comm_refl _⟩
  let φ : FreePreKA X →ₚₖ KozenPreKA := FreePreKA.lift f
  intro hle
  have h1 := φ.mono hle
  rw [map_mul, φ.map_kstar, φ.map_kstar, map_one, FreePreKA.lift_of] at h1
  change (1 : KozenPreKA)∗ * ((0 : KozenPreKA))∗ ≤ (0 : KozenPreKA)∗ at h1
  rw [preKstar_zero (α := KozenPreKA), mul_one] at h1
  exact KozenPreKA.kstar_one_ne_one (le_antisymm h1 (one_le_preKstar 1))

end Papers.arxiv_2411_15979
