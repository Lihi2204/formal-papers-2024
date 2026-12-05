module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arnaud Mayeux, "Conjecture: the set of
   prime numbers is supernatural", arXiv:2412.12041 (v1), https://arxiv.org/abs/2412.12041v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.Polynomial.Inductions
public import Papers.arxiv_2412_12041.Elevation

/-!
# Natural Functions on Positive Integers

This module formalizes the symbol set `symbolSet` ($\mathscr{F}_s$), the closure operators
`addOp`, `mulOp`, `elevOp` ($A_+, A_\times, A_\wedge$), words $\Sigma$ over these operators,
the set of natural functions `naturalFunctions` ($\mathscr{F}_{\mathrm{Natural}}$), its induced
elevation structure, and the examples of natural functions (polynomial functions, Fermat's
function, and explicit towers) from Section 1 of Arnaud Mayeux,
*Conjecture: the set of prime numbers is supernatural* (`arXiv:2412.12041v1`).

## Main declarations

- `Papers.arxiv_2412_12041.symbolSet`: the set of symbol functions `{id} ∪ {const a | a : ℕ+}`.
- `Papers.arxiv_2412_12041.addOp`, `Papers.arxiv_2412_12041.mulOp`,
  `Papers.arxiv_2412_12041.elevOp`: one-step closure operators on `Set (ℕ+ → ℕ+)`.
- `Papers.arxiv_2412_12041.OpLetter`, `Papers.arxiv_2412_12041.applyWord`: words in
  `{A_+, A_×, A_∧}` acting on `Set (ℕ+ → ℕ+)`.
- `Papers.arxiv_2412_12041.naturalFunctions`: the union `⋃ σ, applyWord σ symbolSet`, closed
  under `+`, `*`, and `pnatElev`.
- `Papers.arxiv_2412_12041.naturalFunctionsElevation`: the elevation structure induced on
  `naturalFunctions`.
- `Papers.arxiv_2412_12041.PolynomialFunctions`: functions `ℕ+ → ℕ+` induced by non-zero
  polynomials in `ℕ[X]`, shown to lie in `⋃ j k, (addOp^[j]) ((mulOp^[k]) symbolSet)`.
- `Papers.arxiv_2412_12041.fermatNatFun`: Fermat's function `n ↦ 2 ^ (2 ^ n) + 1`, shown to lie
  in `addOp (elevOp (elevOp symbolSet))` and `naturalFunctions`.

## Source correspondence

- `Mayeux_Hard_Conjecture.tex`: Section 1, Definition 1.3
  (lines 226–234), Definition 1.4 (`\label{natfct}`, lines 238–240), and Example 1.5
  (lines 242–252).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2412_12041

/-- The set of symbol functions `ℱ_s ⊆ (ℕ+ → ℕ+)`, consisting of the identity map `n ↦ n`
and all constant maps `n ↦ a` for `a : ℕ+`. -/
def symbolSet : Set (ℕ+ → ℕ+) :=
  {id} ∪ Set.range (Function.const ℕ+)

@[simp]
theorem id_mem_symbolSet : (id : ℕ+ → ℕ+) ∈ symbolSet :=
  Or.inl rfl

@[simp]
theorem const_mem_symbolSet (a : ℕ+) : Function.const ℕ+ a ∈ symbolSet :=
  Or.inr ⟨a, rfl⟩

theorem mem_symbolSet_iff {f : ℕ+ → ℕ+} :
    f ∈ symbolSet ↔ f = id ∨ ∃ a : ℕ+, f = Function.const ℕ+ a := by
  simp [symbolSet, eq_comm]

/-- The additive one-step operator `A_+` on subsets of `ℕ+ → ℕ+`. -/
def addOp (P : Set (ℕ+ → ℕ+)) : Set (ℕ+ → ℕ+) :=
  P ∪ {f | ∃ g ∈ P, ∃ h ∈ P, f = g + h}

/-- The multiplicative one-step operator `A_×` on subsets of `ℕ+ → ℕ+`. -/
def mulOp (P : Set (ℕ+ → ℕ+)) : Set (ℕ+ → ℕ+) :=
  P ∪ {f | ∃ g ∈ P, ∃ h ∈ P, f = g * h}

/-- The exponential one-step operator `A_∧` on subsets of `ℕ+ → ℕ+`. -/
def elevOp (P : Set (ℕ+ → ℕ+)) : Set (ℕ+ → ℕ+) :=
  P ∪ {f | ∃ g ∈ P, ∃ h ∈ P, f = fun n ↦ pnatElev (g n) (h n)}

@[simp]
theorem mem_addOp_iff {P : Set (ℕ+ → ℕ+)} {f : ℕ+ → ℕ+} :
    f ∈ addOp P ↔ f ∈ P ∨ ∃ g ∈ P, ∃ h ∈ P, f = g + h := by
  unfold addOp
  rfl

@[simp]
theorem mem_mulOp_iff {P : Set (ℕ+ → ℕ+)} {f : ℕ+ → ℕ+} :
    f ∈ mulOp P ↔ f ∈ P ∨ ∃ g ∈ P, ∃ h ∈ P, f = g * h := by
  unfold mulOp
  rfl

@[simp]
theorem mem_elevOp_iff {P : Set (ℕ+ → ℕ+)} {f : ℕ+ → ℕ+} :
    f ∈ elevOp P ↔ f ∈ P ∨ ∃ g ∈ P, ∃ h ∈ P, f = fun n ↦ pnatElev (g n) (h n) := by
  unfold elevOp
  rfl

theorem subset_addOp (P : Set (ℕ+ → ℕ+)) : P ⊆ addOp P :=
  Set.subset_union_left

theorem subset_mulOp (P : Set (ℕ+ → ℕ+)) : P ⊆ mulOp P :=
  Set.subset_union_left

theorem subset_elevOp (P : Set (ℕ+ → ℕ+)) : P ⊆ elevOp P :=
  Set.subset_union_left

theorem add_mem_addOp {P : Set (ℕ+ → ℕ+)} {g h : ℕ+ → ℕ+} (hg : g ∈ P) (hh : h ∈ P) :
    g + h ∈ addOp P :=
  Or.inr ⟨g, hg, h, hh, rfl⟩

theorem mul_mem_mulOp {P : Set (ℕ+ → ℕ+)} {g h : ℕ+ → ℕ+} (hg : g ∈ P) (hh : h ∈ P) :
    g * h ∈ mulOp P :=
  Or.inr ⟨g, hg, h, hh, rfl⟩

theorem elev_mem_elevOp {P : Set (ℕ+ → ℕ+)} {g h : ℕ+ → ℕ+} (hg : g ∈ P) (hh : h ∈ P) :
    (fun n ↦ pnatElev (g n) (h n)) ∈ elevOp P :=
  Or.inr ⟨g, hg, h, hh, rfl⟩

theorem addOp_mono {P Q : Set (ℕ+ → ℕ+)} (hPQ : P ⊆ Q) : addOp P ⊆ addOp Q := by
  rintro f (hf | ⟨g, hg, h, hh, rfl⟩)
  · exact Or.inl (hPQ hf)
  · exact Or.inr ⟨g, hPQ hg, h, hPQ hh, rfl⟩

theorem mulOp_mono {P Q : Set (ℕ+ → ℕ+)} (hPQ : P ⊆ Q) : mulOp P ⊆ mulOp Q := by
  rintro f (hf | ⟨g, hg, h, hh, rfl⟩)
  · exact Or.inl (hPQ hf)
  · exact Or.inr ⟨g, hPQ hg, h, hPQ hh, rfl⟩

theorem elevOp_mono {P Q : Set (ℕ+ → ℕ+)} (hPQ : P ⊆ Q) : elevOp P ⊆ elevOp Q := by
  rintro f (hf | ⟨g, hg, h, hh, rfl⟩)
  · exact Or.inl (hPQ hf)
  · exact Or.inr ⟨g, hPQ hg, h, hPQ hh, rfl⟩

theorem subset_iterate_addOp (P : Set (ℕ+ → ℕ+)) : ∀ k : ℕ, P ⊆ (addOp^[k]) P
  | 0 => Set.Subset.rfl
  | k + 1 => (subset_iterate_addOp P k).trans (by
      rw [Function.iterate_succ_apply']
      exact subset_addOp _)

theorem subset_iterate_mulOp (P : Set (ℕ+ → ℕ+)) : ∀ k : ℕ, P ⊆ (mulOp^[k]) P
  | 0 => Set.Subset.rfl
  | k + 1 => (subset_iterate_mulOp P k).trans (by
      rw [Function.iterate_succ_apply']
      exact subset_mulOp _)

theorem iterate_addOp_mono {P Q : Set (ℕ+ → ℕ+)} (hPQ : P ⊆ Q) :
    ∀ k : ℕ, (addOp^[k]) P ⊆ (addOp^[k]) Q
  | 0 => hPQ
  | k + 1 => by
      simpa only [Function.iterate_succ_apply'] using addOp_mono (iterate_addOp_mono hPQ k)

theorem iterate_mulOp_mono {P Q : Set (ℕ+ → ℕ+)} (hPQ : P ⊆ Q) :
    ∀ k : ℕ, (mulOp^[k]) P ⊆ (mulOp^[k]) Q
  | 0 => hPQ
  | k + 1 => by
      simpa only [Function.iterate_succ_apply'] using mulOp_mono (iterate_mulOp_mono hPQ k)

theorem iterate_addOp_le {P : Set (ℕ+ → ℕ+)} {j₁ j₂ : ℕ} (h : j₁ ≤ j₂) :
    (addOp^[j₁]) P ⊆ (addOp^[j₂]) P := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.add_comm, Function.iterate_add_apply]
  exact subset_iterate_addOp _ d

theorem iterate_mulOp_le {P : Set (ℕ+ → ℕ+)} {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) :
    (mulOp^[k₁]) P ⊆ (mulOp^[k₂]) P := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.add_comm, Function.iterate_add_apply]
  exact subset_iterate_mulOp _ d

/-- The alphabet `{A_+, A_×, A_∧}` of one-step operators. -/
inductive OpLetter : Type
  | add
  | mul
  | elev
  deriving DecidableEq

/-- Action of a single letter on `Set (ℕ+ → ℕ+)`. -/
def OpLetter.apply : OpLetter → Set (ℕ+ → ℕ+) → Set (ℕ+ → ℕ+)
  | .add => addOp
  | .mul => mulOp
  | .elev => elevOp

@[simp]
theorem OpLetter.apply_add (P : Set (ℕ+ → ℕ+)) : OpLetter.add.apply P = addOp P := by
  unfold OpLetter.apply
  rfl

@[simp]
theorem OpLetter.apply_mul (P : Set (ℕ+ → ℕ+)) : OpLetter.mul.apply P = mulOp P := by
  unfold OpLetter.apply
  rfl

@[simp]
theorem OpLetter.apply_elev (P : Set (ℕ+ → ℕ+)) : OpLetter.elev.apply P = elevOp P := by
  unfold OpLetter.apply
  rfl

theorem OpLetter.subset_apply (L : OpLetter) (P : Set (ℕ+ → ℕ+)) : P ⊆ L.apply P := by
  cases L
  · exact subset_addOp P
  · exact subset_mulOp P
  · exact subset_elevOp P

theorem OpLetter.apply_mono (L : OpLetter) {P Q : Set (ℕ+ → ℕ+)} (hPQ : P ⊆ Q) :
    L.apply P ⊆ L.apply Q := by
  cases L
  · exact addOp_mono hPQ
  · exact mulOp_mono hPQ
  · exact elevOp_mono hPQ

/-- Action of a finite word `σ : List OpLetter` on `Set (ℕ+ → ℕ+)`. -/
def applyWord : List OpLetter → Set (ℕ+ → ℕ+) → Set (ℕ+ → ℕ+)
  | [], P => P
  | L :: σ, P => L.apply (applyWord σ P)

@[simp]
theorem applyWord_nil (P : Set (ℕ+ → ℕ+)) : applyWord [] P = P := by
  unfold applyWord
  rfl

@[simp]
theorem applyWord_cons (L : OpLetter) (σ : List OpLetter) (P : Set (ℕ+ → ℕ+)) :
    applyWord (L :: σ) P = L.apply (applyWord σ P) := by
  cases σ <;> unfold applyWord <;> rfl

theorem applyWord_append (σ₁ σ₂ : List OpLetter) (P : Set (ℕ+ → ℕ+)) :
    applyWord (σ₁ ++ σ₂) P = applyWord σ₁ (applyWord σ₂ P) := by
  induction σ₁ with
  | nil => rfl
  | cons L σ₁ ih => simp [ih]

theorem applyWord_mono (σ : List OpLetter) {P Q : Set (ℕ+ → ℕ+)} (hPQ : P ⊆ Q) :
    applyWord σ P ⊆ applyWord σ Q := by
  induction σ with
  | nil => exact hPQ
  | cons L σ ih => exact L.apply_mono ih

theorem subset_applyWord (σ : List OpLetter) (P : Set (ℕ+ → ℕ+)) :
    P ⊆ applyWord σ P := by
  induction σ with
  | nil => exact Set.Subset.rfl
  | cons L σ ih => exact ih.trans (L.subset_apply _)

/-- The set of natural functions `ℱ_Natural = ⋃_{σ ∈ Σ} σ(ℱ_s)`. -/
def naturalFunctions : Set (ℕ+ → ℕ+) :=
  ⋃ σ : List OpLetter, applyWord σ symbolSet

theorem mem_naturalFunctions_iff {f : ℕ+ → ℕ+} :
    f ∈ naturalFunctions ↔ ∃ σ : List OpLetter, f ∈ applyWord σ symbolSet :=
  Set.mem_iUnion

theorem applyWord_subset_naturalFunctions (σ : List OpLetter) :
    applyWord σ symbolSet ⊆ naturalFunctions :=
  Set.subset_iUnion (fun τ ↦ applyWord τ symbolSet) σ

theorem symbolSet_subset_naturalFunctions : symbolSet ⊆ naturalFunctions :=
  applyWord_subset_naturalFunctions []

@[simp]
theorem id_mem_naturalFunctions : (id : ℕ+ → ℕ+) ∈ naturalFunctions :=
  symbolSet_subset_naturalFunctions id_mem_symbolSet

@[simp]
theorem const_mem_naturalFunctions (a : ℕ+) : Function.const ℕ+ a ∈ naturalFunctions :=
  symbolSet_subset_naturalFunctions (const_mem_symbolSet a)

theorem add_mem_naturalFunctions {g h : ℕ+ → ℕ+}
    (hg : g ∈ naturalFunctions) (hh : h ∈ naturalFunctions) :
    g + h ∈ naturalFunctions := by
  rw [mem_naturalFunctions_iff] at hg hh ⊢
  obtain ⟨σ₁, hσ₁⟩ := hg
  obtain ⟨σ₂, hσ₂⟩ := hh
  refine ⟨.add :: (σ₁ ++ σ₂), add_mem_addOp ?_ ?_⟩
  · rw [applyWord_append]
    exact applyWord_mono σ₁ (subset_applyWord σ₂ symbolSet) hσ₁
  · rw [applyWord_append]
    exact subset_applyWord σ₁ (applyWord σ₂ symbolSet) hσ₂

theorem mul_mem_naturalFunctions {g h : ℕ+ → ℕ+}
    (hg : g ∈ naturalFunctions) (hh : h ∈ naturalFunctions) :
    g * h ∈ naturalFunctions := by
  rw [mem_naturalFunctions_iff] at hg hh ⊢
  obtain ⟨σ₁, hσ₁⟩ := hg
  obtain ⟨σ₂, hσ₂⟩ := hh
  refine ⟨.mul :: (σ₁ ++ σ₂), mul_mem_mulOp ?_ ?_⟩
  · rw [applyWord_append]
    exact applyWord_mono σ₁ (subset_applyWord σ₂ symbolSet) hσ₁
  · rw [applyWord_append]
    exact subset_applyWord σ₁ (applyWord σ₂ symbolSet) hσ₂

theorem elev_mem_naturalFunctions {g h : ℕ+ → ℕ+}
    (hg : g ∈ naturalFunctions) (hh : h ∈ naturalFunctions) :
    (fun n ↦ pnatElev (g n) (h n)) ∈ naturalFunctions := by
  rw [mem_naturalFunctions_iff] at hg hh ⊢
  obtain ⟨σ₁, hσ₁⟩ := hg
  obtain ⟨σ₂, hσ₂⟩ := hh
  refine ⟨.elev :: (σ₁ ++ σ₂), elev_mem_elevOp ?_ ?_⟩
  · rw [applyWord_append]
    exact applyWord_mono σ₁ (subset_applyWord σ₂ symbolSet) hσ₁
  · rw [applyWord_append]
    exact subset_applyWord σ₁ (applyWord σ₂ symbolSet) hσ₂

/-- The elevation structure `(ℱ_Natural, +, ×, ∧)` induced on the subtype of natural functions. -/
def naturalFunctionsElevation : ElevationStructure naturalFunctions where
  add f g := ⟨f.1 + g.1, add_mem_naturalFunctions f.2 g.2⟩
  mul f g := ⟨f.1 * g.1, mul_mem_naturalFunctions f.2 g.2⟩
  elev f g := ⟨fun n ↦ pnatElev (f.1 n) (g.1 n), elev_mem_naturalFunctions f.2 g.2⟩
  add_comm f g := Subtype.ext (funext fun n ↦ _root_.add_comm (f.1 n) (g.1 n))
  add_assoc f g h := Subtype.ext (funext fun n ↦ (_root_.add_assoc (f.1 n) (g.1 n) (h.1 n)).symm)
  mul_comm f g := Subtype.ext (funext fun n ↦ _root_.mul_comm (g.1 n) (f.1 n))
  mul_assoc f g h := Subtype.ext (funext fun n ↦ (_root_.mul_assoc (f.1 n) (g.1 n) (h.1 n)).symm)
  mul_add f g h := Subtype.ext (funext fun n ↦ _root_.mul_add (f.1 n) (g.1 n) (h.1 n))
  elev_add f g h := Subtype.ext (funext fun n ↦ pnatElev_add (f.1 n) (g.1 n) (h.1 n))
  elev_mul f g h := Subtype.ext (funext fun n ↦ pnatElev_mul (f.1 n) (g.1 n) (h.1 n))

@[simp]
theorem naturalFunctionsElevation_add_coe (f g : naturalFunctions) :
    ((naturalFunctionsElevation.add f g : naturalFunctions) : ℕ+ → ℕ+) = f.1 + g.1 := by
  unfold naturalFunctionsElevation
  rfl

@[simp]
theorem naturalFunctionsElevation_mul_coe (f g : naturalFunctions) :
    ((naturalFunctionsElevation.mul f g : naturalFunctions) : ℕ+ → ℕ+) = f.1 * g.1 := by
  unfold naturalFunctionsElevation
  rfl

@[simp]
theorem naturalFunctionsElevation_elev_coe (f g : naturalFunctions) :
    ((naturalFunctionsElevation.elev f g : naturalFunctions) : ℕ+ → ℕ+) =
      fun n ↦ pnatElev (f.1 n) (g.1 n) := by
  unfold naturalFunctionsElevation
  rfl

/-- Canonical inclusion of `naturalFunctions` into `ℕ+ → ℕ+` as a morphism of elevation
structures. -/
def naturalFunctionsSubtypeHom :
    ElevationHom naturalFunctionsElevation funElevation where
  toFun f := f.1
  map_add' f g := funext fun n ↦ (funElevation_add_apply f.1 g.1 n).symm
  map_mul' f g := funext fun n ↦ (funElevation_mul_apply f.1 g.1 n).symm
  map_elev' f g := funext fun n ↦ (funElevation_elev_apply f.1 g.1 n).symm

section Examples

open Polynomial

/-- Every non-zero polynomial `P : ℕ[X]` takes strictly positive values on positive natural
numbers `n : ℕ+`. -/
theorem poly_eval_pos_of_ne_zero {P : Polynomial ℕ} (hP : P ≠ 0) (n : ℕ+) :
    0 < P.eval (n : ℕ) := by
  have hlead : 0 < P.leadingCoeff := Nat.pos_of_ne_zero (leadingCoeff_ne_zero.mpr hP)
  have hpow : 0 < (n : ℕ) ^ P.natDegree := pow_pos n.pos _
  have hterm : 0 < P.coeff P.natDegree * (n : ℕ) ^ P.natDegree := Nat.mul_pos hlead hpow
  have hle : P.coeff P.natDegree * (n : ℕ) ^ P.natDegree ≤ P.eval (n : ℕ) := by
    rw [eval_eq_sum_range]
    exact Finset.single_le_sum (f := fun i ↦ P.coeff i * (n : ℕ) ^ i) (fun _ _ ↦ Nat.zero_le _)
      (Finset.mem_range.mpr (Nat.lt_succ_self P.natDegree))
  exact lt_of_lt_of_le hterm hle

/-- Evaluation of a non-zero polynomial `P : ℕ[X]` as a function `ℕ+ → ℕ+`. -/
def evalPNatPoly (P : Polynomial ℕ) (hP : P ≠ 0) : ℕ+ → ℕ+ :=
  fun n ↦ ⟨P.eval (n : ℕ), poly_eval_pos_of_ne_zero hP n⟩

@[simp, norm_cast]
theorem coe_evalPNatPoly (P : Polynomial ℕ) (hP : P ≠ 0) (n : ℕ+) :
    ((evalPNatPoly P hP n : ℕ+) : ℕ) = P.eval (n : ℕ) := by
  unfold evalPNatPoly
  rfl

/-- The set `ℱ_Polynomial` of polynomial functions `ℕ+ → ℕ+` induced by non-zero polynomials
in `ℕ[X]`. -/
def PolynomialFunctions : Set (ℕ+ → ℕ+) :=
  {f | ∃ (P : Polynomial ℕ) (hP : P ≠ 0), f = evalPNatPoly P hP}

theorem mem_polynomialFunctions_iff {f : ℕ+ → ℕ+} :
    f ∈ PolynomialFunctions ↔ ∃ (P : Polynomial ℕ) (hP : P ≠ 0), f = evalPNatPoly P hP := by
  unfold PolynomialFunctions
  rfl

theorem monomial_mem_iterate_mulOp (c : ℕ+) (d : ℕ) :
    (fun n : ℕ+ ↦ c * n ^ d) ∈ (mulOp^[d]) symbolSet := by
  induction d with
  | zero =>
      have h : (fun n : ℕ+ ↦ c * n ^ 0) = Function.const ℕ+ c := by
        ext n
        simp
      rw [h]
      exact const_mem_symbolSet c
  | succ d ih =>
      rw [Function.iterate_succ_apply']
      have hid : (id : ℕ+ → ℕ+) ∈ (mulOp^[d]) symbolSet :=
        subset_iterate_mulOp symbolSet d id_mem_symbolSet
      have heq : (fun n : ℕ+ ↦ c * n ^ (d + 1)) = (fun n : ℕ+ ↦ c * n ^ d) * id := by
        ext n
        simp [pow_succ, mul_assoc]
      rw [heq]
      exact mul_mem_mulOp ih hid

theorem iterate_addOp_iterate_mulOp_subset_naturalFunctions (j k : ℕ) :
    (addOp^[j]) ((mulOp^[k]) symbolSet) ⊆ naturalFunctions := by
  have h1 : (mulOp^[k]) symbolSet = applyWord (List.replicate k .mul) symbolSet := by
    induction k with
    | zero => rfl
    | succ k ih =>
        rw [Function.iterate_succ_apply', List.replicate_succ, applyWord_cons, ih]
        rfl
  have h2 : (addOp^[j]) ((mulOp^[k]) symbolSet) =
      applyWord (List.replicate j .add ++ List.replicate k .mul) symbolSet := by
    rw [applyWord_append, ← h1]
    induction j with
    | zero => rfl
    | succ j ih =>
        rw [Function.iterate_succ_apply', List.replicate_succ, applyWord_cons, ih]
        rfl
  rw [h2]
  exact applyWord_subset_naturalFunctions _

theorem polynomialFunctions_subset_add_mul_symbolSet :
    PolynomialFunctions ⊆ ⋃ (j : ℕ) (k : ℕ), (addOp^[j]) ((mulOp^[k]) symbolSet) := by
  rintro _ ⟨P, hP, rfl⟩
  induction P using Polynomial.induction_on' with
  | add P Q ihP ihQ =>
      by_cases hP0 : P = 0
      · subst hP0
        have hP' : Q ≠ 0 := by simpa using hP
        have heq : evalPNatPoly (0 + Q) hP = evalPNatPoly Q hP' := by
          ext n
          apply Subtype.ext
          simp
        rw [heq]
        exact ihQ hP'
      · by_cases hQ0 : Q = 0
        · subst hQ0
          have hP' : P ≠ 0 := by simpa using hP
          have heq : evalPNatPoly (P + 0) hP = evalPNatPoly P hP' := by
            ext n
            apply Subtype.ext
            simp
          rw [heq]
          exact ihP hP'
        · obtain ⟨j₁, k₁, h1⟩ := by simpa using ihP hP0
          obtain ⟨j₂, k₂, h2⟩ := by simpa using ihQ hQ0
          let k := max k₁ k₂
          have h1' : evalPNatPoly P hP0 ∈ (addOp^[j₁ + j₂]) ((mulOp^[k]) symbolSet) :=
            iterate_addOp_le (Nat.le_add_right j₁ j₂)
              (iterate_addOp_mono (iterate_mulOp_le (Nat.le_max_left k₁ k₂)) j₁ h1)
          have h2' : evalPNatPoly Q hQ0 ∈ (addOp^[j₁ + j₂]) ((mulOp^[k]) symbolSet) :=
            iterate_addOp_le (Nat.le_add_left j₂ j₁)
              (iterate_addOp_mono (iterate_mulOp_le (Nat.le_max_right k₁ k₂)) j₂ h2)
          have heq : evalPNatPoly (P + Q) hP = evalPNatPoly P hP0 + evalPNatPoly Q hQ0 := by
            ext n
            apply Subtype.ext
            simp [evalPNatPoly]
            rfl
          refine Set.mem_iUnion.mpr ⟨j₁ + j₂ + 1, Set.mem_iUnion.mpr ⟨k, ?_⟩⟩
          rw [Function.iterate_succ_apply', heq]
          exact add_mem_addOp h1' h2'
  | monomial d a =>
      have ha : a ≠ 0 := by
        rintro rfl
        exact hP (monomial_zero_right d)
      let c : ℕ+ := ⟨a, Nat.pos_of_ne_zero ha⟩
      have heq : evalPNatPoly (monomial d a) hP = fun n : ℕ+ ↦ c * n ^ d := by
        ext n
        apply Subtype.ext
        simp [evalPNatPoly, c]
        rfl
      refine Set.mem_iUnion.mpr ⟨0, Set.mem_iUnion.mpr ⟨d, ?_⟩⟩
      rw [Function.iterate_zero_apply, heq]
      exact monomial_mem_iterate_mulOp c d

theorem polynomialFunctions_subset_naturalFunctions :
    PolynomialFunctions ⊆ naturalFunctions := by
  intro f hf
  obtain ⟨j, hj⟩ := Set.mem_iUnion.mp (polynomialFunctions_subset_add_mul_symbolSet hf)
  obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hj
  exact iterate_addOp_iterate_mulOp_subset_naturalFunctions j k hk

/-- Fermat's function `n ↦ 2 ^ (2 ^ n) + 1` on `ℕ+`. -/
def fermatNatFun : ℕ+ → ℕ+ :=
  fun n ↦ pnatElev 2 (pnatElev 2 n) + 1

@[simp]
theorem fermatNatFun_apply (n : ℕ+) :
    fermatNatFun n = pnatElev 2 (pnatElev 2 n) + 1 := by
  unfold fermatNatFun
  rfl

theorem fermatNatFun_mem_iter :
    fermatNatFun ∈ addOp (elevOp (elevOp symbolSet)) := by
  have h2 : Function.const ℕ+ (2 : ℕ+) ∈ symbolSet := const_mem_symbolSet 2
  have h1 : Function.const ℕ+ (1 : ℕ+) ∈ elevOp (elevOp symbolSet) :=
    subset_elevOp _ (subset_elevOp _ (const_mem_symbolSet 1))
  have h2n : (fun n ↦ pnatElev 2 n) ∈ elevOp symbolSet :=
    elev_mem_elevOp h2 id_mem_symbolSet
  have h22n : (fun n ↦ pnatElev 2 (pnatElev 2 n)) ∈ elevOp (elevOp symbolSet) :=
    elev_mem_elevOp (subset_elevOp _ h2) h2n
  exact add_mem_addOp h22n h1

theorem fermatNatFun_mem_naturalFunctions :
    fermatNatFun ∈ naturalFunctions :=
  applyWord_subset_naturalFunctions [.add, .elev, .elev] fermatNatFun_mem_iter

theorem example_tower_one_mem_naturalFunctions :
    (fun n : ℕ+ ↦ pnatElev n n + n + 1) ∈ naturalFunctions := by
  have hnn : (fun n : ℕ+ ↦ pnatElev n n) ∈ naturalFunctions :=
    elev_mem_naturalFunctions id_mem_naturalFunctions id_mem_naturalFunctions
  exact add_mem_naturalFunctions
    (add_mem_naturalFunctions hnn id_mem_naturalFunctions) (const_mem_naturalFunctions 1)

theorem example_seven_pow_mem_naturalFunctions :
    (fun n : ℕ+ ↦ pnatElev 7 n + 6) ∈ naturalFunctions :=
  add_mem_naturalFunctions
    (elev_mem_naturalFunctions (const_mem_naturalFunctions 7) id_mem_naturalFunctions)
    (const_mem_naturalFunctions 6)

theorem example_nested_tower_mem_naturalFunctions :
    (fun n : ℕ+ ↦
      pnatElev n (4 * pnatElev n n + n ^ 23 + pnatElev 2 n + 8) + n + 3) ∈
    naturalFunctions := by
  have hnn : (fun n : ℕ+ ↦ pnatElev n n) ∈ naturalFunctions :=
    elev_mem_naturalFunctions id_mem_naturalFunctions id_mem_naturalFunctions
  have hn23 : (fun n : ℕ+ ↦ n ^ 23) ∈ naturalFunctions := by
    have heq : (fun n : ℕ+ ↦ n ^ 23) = fun n ↦ pnatElev n 23 := by
      ext n
      apply Subtype.ext
      simp [pnatElev_def]
    rw [heq]
    exact elev_mem_naturalFunctions id_mem_naturalFunctions (const_mem_naturalFunctions 23)
  have h2n : (fun n : ℕ+ ↦ pnatElev 2 n) ∈ naturalFunctions :=
    elev_mem_naturalFunctions (const_mem_naturalFunctions 2) id_mem_naturalFunctions
  have hexp :
      (fun n : ℕ+ ↦ 4 * pnatElev n n + n ^ 23 + pnatElev 2 n + 8) ∈ naturalFunctions :=
    add_mem_naturalFunctions
      (add_mem_naturalFunctions
        (add_mem_naturalFunctions
          (mul_mem_naturalFunctions (const_mem_naturalFunctions 4) hnn) hn23) h2n)
      (const_mem_naturalFunctions 8)
  exact add_mem_naturalFunctions
    (add_mem_naturalFunctions
      (elev_mem_naturalFunctions id_mem_naturalFunctions hexp) id_mem_naturalFunctions)
    (const_mem_naturalFunctions 3)

theorem example_six_tower_mem_naturalFunctions :
    (fun n : ℕ+ ↦
      pnatElev 2 (pnatElev 2 (pnatElev 2 (pnatElev 2 (pnatElev 2 (pnatElev 2 n))))) + 1) ∈
    naturalFunctions := by
  have h1 : (fun n : ℕ+ ↦ pnatElev 2 n) ∈ naturalFunctions :=
    elev_mem_naturalFunctions (const_mem_naturalFunctions 2) id_mem_naturalFunctions
  have h2 : (fun n : ℕ+ ↦ pnatElev 2 (pnatElev 2 n)) ∈ naturalFunctions :=
    elev_mem_naturalFunctions (const_mem_naturalFunctions 2) h1
  have h3 : (fun n : ℕ+ ↦ pnatElev 2 (pnatElev 2 (pnatElev 2 n))) ∈ naturalFunctions :=
    elev_mem_naturalFunctions (const_mem_naturalFunctions 2) h2
  have h4 :
      (fun n : ℕ+ ↦ pnatElev 2 (pnatElev 2 (pnatElev 2 (pnatElev 2 n)))) ∈ naturalFunctions :=
    elev_mem_naturalFunctions (const_mem_naturalFunctions 2) h3
  have h5 :
      (fun n : ℕ+ ↦
        pnatElev 2 (pnatElev 2 (pnatElev 2 (pnatElev 2 (pnatElev 2 n))))) ∈ naturalFunctions :=
    elev_mem_naturalFunctions (const_mem_naturalFunctions 2) h4
  have h6 :
      (fun n : ℕ+ ↦
        pnatElev 2 (pnatElev 2 (pnatElev 2 (pnatElev 2 (pnatElev 2 (pnatElev 2 n)))))) ∈
      naturalFunctions :=
    elev_mem_naturalFunctions (const_mem_naturalFunctions 2) h5
  exact add_mem_naturalFunctions h6 (const_mem_naturalFunctions 1)

end Examples

end Papers.arxiv_2412_12041
