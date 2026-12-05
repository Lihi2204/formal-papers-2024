module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manuel Bodirsky, Marcin Kozik, Florent
   Madelaine, Barnaby Martin, Michal Wrona, "Model-checking positive equality free logic on a
   fixed structure (direttissima)", arXiv:2408.13840, https://arxiv.org/abs/2408.13840. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_13840.Defs
public import Papers.arxiv_2408_13840.SymmetryTools
public import CslibFrontier.Computability.Complexity.Classes.LogSpace
public import CslibFrontier.Computability.Complexity.Classes.NP
public import CslibFrontier.Computability.Complexity.Classes.Space
import Papers.arxiv_2408_13840.Duality
import Papers.arxiv_2408_13840.Hardness
import Papers.arxiv_2408_13840.Prenex
import Papers.arxiv_2408_13840.PSpace
import Papers.arxiv_2408_13840.LogSpace
import Mathlib.ModelTheory.Fraisse
import Mathlib.ModelTheory.Order
import Mathlib.Data.Rat.Denumerable
import Mathlib.Tactic.Linarith
import CslibFrontier.Computability.Complexity.Classes.NP.Witness
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength

/-!
# Equality Languages (`sec:equality`, `main.tex:336-424`, `716-747`)

Formalizes the full tetrachotomy for equality languages (first-order reducts of `(ℚ; =)`):

* `IsEqualityLanguage`: first-order reducts of `(ℚ; =)`, equivalence with `Equiv.Perm ℚ`-invariance,
  ultrahomogeneity, finite boundedness, and `PSPACE` membership.
* `RealizeAllDiff`, `ModelsAllDiff`, `AllDiffOptimal`: the all-different strategy `∀^≠`.
* **Lemma `lem:neq-1`** (`breaksOr_of_all_ne_allDiff_single`) and
  **Lemma `lem:equ-appendix`** (`breaksOr_of_prefix_ne_allDiff`).
* **Equality Corollary** (`allDiffOptimal_iff_not_breaksOr`).
* **Equality NP Lemma** (`mem_NP_MC_of_isEqualityLanguage_allDiffOptimal`).
* **Corollary `cor:equality-NP`** (`equality_not_breaksOr_NP_or_coNPHard`).
* **Equality Tetrachotomy Theorem** (`equality_tetrachotomy`, `equality_tetrachotomy_or`).
-/

public section

namespace Papers.arxiv_2408_13840

open FirstOrder FirstOrder.Language Cslib.Logic Cslib.Complexity Turing.MultiTapeTM

/-! ### Equality languages (`sec:equality`, `main.tex:336-424`) -/

section EqualityLanguages

/-- Canonical empty-language structure on `ℚ` (for `(ℚ; =)`). -/
@[instance_reducible, expose] def emptyRatStructure : Language.empty.Structure ℚ where
  funMap f := Empty.elim f
  RelMap r := Empty.elim r

/-- An **equality language** (`main.tex:339`) is a relational structure on `ℚ` that is a
first-order reduct of `(ℚ; =)` (`Language.empty` on `ℚ`). -/
abbrev IsEqualityLanguage (L : Language.{0, 0}) [L.Structure ℚ] : Prop :=
  @IsFOReduct Language.empty L ℚ emptyRatStructure _

/-- Finite vocabulary for the empty relational language `(ℚ; =)`. -/
@[expose] def emptyVocab : Vocabulary Language.empty where
  count := 0
  symbol :=
    { toFun := Fin.elim0
      invFun := fun ⟨_, r⟩ => Empty.elim r
      left_inv := fun i => i.elim0
      right_inv := fun ⟨_, r⟩ => Empty.elim r }

/-- `(ℚ; =)` is ultrahomogeneous. -/
theorem isUltrahomogeneous_empty_rat :
    @Language.IsUltrahomogeneous Language.empty ℚ emptyRatStructure := by
  let _ : Language.empty.Structure ℚ := emptyRatStructure
  exact (Language.empty.isFraisseLimit_of_countable_infinite ℚ).ultrahomogeneous

/-- `(ℚ; =)` is finitely bounded (with no forbidden finite substructures). -/
theorem isFinitelyBounded_empty_rat :
    @IsFinitelyBounded Language.empty ℚ emptyRatStructure := by
  let _ : Language.empty.Structure ℚ := emptyRatStructure
  refine ⟨0, Fin.elim0, fun i => i.elim0, fun k T => ?_⟩
  simp only [IsEmpty.forall_iff, iff_true]
  let _ : Language.empty.Structure (Fin k) := T
  exact ⟨{
    toFun := fun i => (i.1 : ℚ)
    inj' := fun i j h => Fin.ext (Nat.cast_injective h)
    map_fun' := fun f _ => Empty.elim f
    map_rel' := fun r _ => Empty.elim r
  }⟩

/-- A relational structure on `ℚ` is an equality language iff every relation is invariant under all
permutations `Equiv.Perm ℚ`. -/
theorem isEqualityLanguage_iff_perm_invariant {L : Language.{0, 0}} [L.Structure ℚ] :
    IsEqualityLanguage L ↔
      ∀ {n} (r : L.Relations n) (σ : Equiv.Perm ℚ) (a : Fin n → ℚ),
        Structure.RelMap r (σ ∘ a) ↔ Structure.RelMap r a := by
  let _ : Language.empty.Structure ℚ := emptyRatStructure
  constructor
  · intro hred n r σ a
    obtain ⟨φ, hφ⟩ := hred r
    let e : ℚ ≃[Language.empty] ℚ :=
      { toEquiv := σ
        map_fun' := fun f _ => Empty.elim f
        map_rel' := fun r' _ => Empty.elim r' }
    rw [hφ, hφ]
    exact StrongHomClass.realize_formula e φ
  · intro hinv n r
    classical
    -- Represent every equality pattern `p : Fin n → Fin n → Bool` as a quantifier-free formula
    let patOf (a : Fin n → ℚ) : Fin n → Fin n → Bool := fun i j => decide (a i = a j)
    let pairForm (p : Fin n → Fin n → Bool) (ij : Fin n × Fin n) : Language.empty.Formula (Fin n) :=
      if p ij.1 ij.2 then
        (Term.var (Sum.inl ij.1)).bdEqual (Term.var (Sum.inl ij.2))
      else
        ((Term.var (Sum.inl ij.1)).bdEqual (Term.var (Sum.inl ij.2))).not
    let patForm (p : Fin n → Fin n → Bool) : Language.empty.Formula (Fin n) :=
      (Finset.univ : Finset (Fin n × Fin n)).toList.foldr
        (fun ij acc => (pairForm p ij) ⊓ acc) ⊤
    have hpat_real : ∀ (p : Fin n → Fin n → Bool) (x : Fin n → ℚ),
        (patForm p).Realize x ↔ ∀ i j : Fin n, (x i = x j ↔ p i j = true) := by
      intro p x
      have hfold : ∀ l : List (Fin n × Fin n),
          (l.foldr (fun ij acc => (pairForm p ij) ⊓ acc)
            (⊤ : Language.empty.Formula (Fin n))).Realize x ↔
          ∀ ij ∈ l, (x ij.1 = x ij.2 ↔ p ij.1 ij.2 = true) := by
        intro l
        induction l with
        | nil => simp
        | cons ij l ih =>
          simp only [List.foldr_cons, Formula.realize_inf, ih, List.mem_cons,
            forall_eq_or_imp]
          refine and_congr ?_ Iff.rfl
          dsimp only [pairForm]
          cases hp : p ij.1 ij.2 <;> simp [Formula.Realize, Term.realize]
      rw [hfold]
      simp only [Finset.mem_toList, Finset.mem_univ, forall_const, Prod.forall]
    let goodPats : List (Fin n → Fin n → Bool) :=
      ((Finset.univ : Finset (Fin n → Fin n → Bool)).filter fun p =>
        ∃ a : Fin n → ℚ, patOf a = p ∧ Structure.RelMap r a).toList
    refine ⟨goodPats.foldr (fun p acc => (patForm p) ⊔ acc) ⊥, fun x => ?_⟩
    have hdisj : ∀ l : List (Fin n → Fin n → Bool),
        (l.foldr (fun p acc => (patForm p) ⊔ acc)
          (⊥ : Language.empty.Formula (Fin n))).Realize x ↔
        ∃ p ∈ l, (patForm p).Realize x := by
      intro l
      induction l with
      | nil => simp
      | cons p l ih =>
        simp only [List.foldr_cons, Formula.realize_sup, ih, List.mem_cons,
          exists_eq_or_imp]
    rw [hdisj]
    simp only [goodPats, Finset.mem_toList, Finset.mem_filter, Finset.mem_univ, true_and, hpat_real]
    constructor
    · intro hrel
      refine ⟨patOf x, ⟨x, rfl, hrel⟩, fun i j => ?_⟩
      simp [patOf]
    · rintro ⟨p, ⟨a, rfl, hrel⟩, hx⟩
      have heq : ∀ i j : Fin n, a i = a j ↔ x i = x j := fun i j => by
        rw [hx i j]; simp [patOf]
      obtain ⟨σ, hσ⟩ := exists_perm_rat_map_tuple a x heq
      have hx_eq : x = σ ∘ a := funext fun i => (hσ i).symm
      rw [hx_eq, hinv r σ a]
      exact hrel

/-- The dual of an equality language is again an equality language. -/
theorem isEqualityLanguage_dual {L : Language.{0, 0}} [L.IsRelational] [S : L.Structure ℚ]
    (hEq : IsEqualityLanguage L) :
    @IsEqualityLanguage L (@dualStructure L _ ℚ S) := by
  let _ : Language.empty.Structure ℚ := emptyRatStructure
  intro k r
  obtain ⟨φ, hφ⟩ := hEq r
  exact ⟨φ.not, fun x => by change ¬ Structure.RelMap r x ↔ _; rw [hφ]; simp⟩

/-- Every equality language belongs to `PSPACE` (via `prop:in-Pspace`). -/
theorem mem_PSPACE_MC_of_isEqualityLanguage {L : Language.{0, 0}}
    (v : Vocabulary L) [L.Structure ℚ] (hEq : IsEqualityLanguage L) :
    MC L ℚ ∈ PSPACE (encPEFSentence v) := by
  let _ : Language.empty.Structure ℚ := emptyRatStructure
  exact mem_PSPACE_MC_of_isFOReduct_finitelyBounded_homogeneous emptyVocab v hEq
    isFinitelyBounded_empty_rat isUltrahomogeneous_empty_rat

/-! ### All-different semantics (`∀^≠`) and `lem:neq-1` / `lem:equ-appendix` -/

/-- Semantics of the all-different strategy (`main.tex:340-341`): every universal variable `x` is
restricted to elements distinct from `ρ v` for all previously played/free variables `v ∈ played`. -/
@[expose] def RealizeAllDiff {L : Language.{0, 0}} (B : Type*) [L.Structure B] :
    List (QKind × ℕ) → Finset ℕ → PEFFormula L → (ℕ → B) → Prop
  | [], _, φ, ρ => φ.Realize B ρ
  | (.all, x) :: qs, played, φ, ρ =>
      ∀ a : B, (∀ v ∈ played, a ≠ ρ v) →
        RealizeAllDiff B qs (insert x played) φ (Function.update ρ x a)
  | (.ex, x) :: qs, played, φ, ρ =>
      ∃ a : B, RealizeAllDiff B qs (insert x played) φ (Function.update ρ x a)

/-- Sentence-level all-different validity (`played = ∅`). -/
@[expose] def ModelsAllDiff {L : Language.{0, 0}} (B : Type*) [L.Structure B]
    (qs : List (QKind × ℕ)) (φ : PEFFormula L) : Prop :=
  ∀ ρ : ℕ → B, RealizeAllDiff B qs ∅ φ ρ

/-- The all-different strategy is optimal for Universal on `B` (`main.tex:402`) if every closed
prefixed positive equality-free formula has the same truth value under `∀^≠` as under `∀`. -/
@[expose] def AllDiffOptimal (L : Language.{0, 0}) (B : Type*) [L.Structure B] : Prop :=
  ∀ (qs : List (QKind × ℕ)) (φ : PEFFormula L),
    (applyPrefix qs φ).Closed → (ModelsAllDiff B qs φ ↔ (applyPrefix qs φ).Models B)

theorem realizeAllDiff_of_realize {L : Language.{0, 0}} {B : Type*} [L.Structure B] :
    ∀ (qs : List (QKind × ℕ)) (played : Finset ℕ) (φ : PEFFormula L) (ρ : ℕ → B),
      (applyPrefix qs φ).Realize B ρ → RealizeAllDiff B qs played φ ρ
  | [], _, _, _, h => h
  | (.all, x) :: qs, played, φ, ρ, h =>
      fun a _ => realizeAllDiff_of_realize qs (insert x played) φ (Function.update ρ x a) (h a)
  | (.ex, x) :: qs, played, φ, ρ, ⟨a, ha⟩ =>
      ⟨a, realizeAllDiff_of_realize qs (insert x played) φ (Function.update ρ x a) ha⟩

theorem realizeAllDiff_comp_perm {L : Language.{0, 0}} [L.Structure ℚ]
    (hEq : IsEqualityLanguage L) (σ : Equiv.Perm ℚ) :
    ∀ (qs : List (QKind × ℕ)) (played : Finset ℕ) (φ : PEFFormula L) (ρ : ℕ → ℚ),
      RealizeAllDiff ℚ qs played φ (σ ∘ ρ) ↔ RealizeAllDiff ℚ qs played φ ρ
  | [], _, φ, ρ =>
      realize_comp_of_rel_inv σ (fun r a => isEqualityLanguage_iff_perm_invariant.mp hEq r σ a) φ ρ
  | (.all, x) :: qs, played, φ, ρ => by
    simp only [RealizeAllDiff]
    constructor
    · intro h a ha
      have hupd : σ ∘ Function.update ρ x a = Function.update (σ ∘ ρ) x (σ a) := by
        funext z; by_cases hzx : z = x <;> simp [hzx]
      refine (realizeAllDiff_comp_perm hEq σ qs (insert x played) φ _).mp ?_
      rw [hupd]
      exact h (σ a) fun v hv heq => ha v hv (σ.injective heq)
    · intro h b hb
      have hupd : σ ∘ Function.update ρ x (σ.symm b) = Function.update (σ ∘ ρ) x b := by
        funext z; by_cases hzx : z = x <;> simp [hzx]
      rw [← hupd]
      exact (realizeAllDiff_comp_perm hEq σ qs (insert x played) φ _).mpr
        (h (σ.symm b) fun v hv heq => hb v hv (by rw [Function.comp_apply, ← heq,
          σ.apply_symm_apply]))
  | (.ex, x) :: qs, played, φ, ρ => by
    simp only [RealizeAllDiff]
    constructor
    · rintro ⟨b, hb⟩
      have hupd : σ ∘ Function.update ρ x (σ.symm b) = Function.update (σ ∘ ρ) x b := by
        funext z; by_cases hzx : z = x <;> simp [hzx]
      rw [← hupd] at hb
      exact ⟨σ.symm b, (realizeAllDiff_comp_perm hEq σ qs (insert x played) φ _).mp hb⟩
    · rintro ⟨a, ha⟩
      have hupd : σ ∘ Function.update ρ x a = Function.update (σ ∘ ρ) x (σ a) := by
        funext z; by_cases hzx : z = x <;> simp [hzx]
      exact ⟨σ a, by
        rw [← hupd]; exact (realizeAllDiff_comp_perm hEq σ qs (insert x played) φ _).mpr ha⟩

theorem realizeAllDiff_congr {L : Language.{0, 0}} {B : Type*} [L.Structure B] :
    ∀ (qs : List (QKind × ℕ)) (played : Finset ℕ) (φ : PEFFormula L) {ρ₁ ρ₂ : ℕ → B},
      (∀ z ∈ played ∪ (applyPrefix qs φ).freeVars, ρ₁ z = ρ₂ z) →
      (RealizeAllDiff B qs played φ ρ₁ ↔ RealizeAllDiff B qs played φ ρ₂)
  | [], _, φ, _, _, hagree =>
      φ.realize_congr fun z hz => hagree z (Finset.mem_union_right _ hz)
  | (.all, x) :: qs, played, φ, ρ₁, ρ₂, hagree => by
    simp only [RealizeAllDiff]
    refine forall_congr' fun a => imp_congr ?_ ?_
    · refine forall₂_congr fun v hv => ?_
      rw [hagree v (Finset.mem_union_left _ hv)]
    · refine realizeAllDiff_congr qs (insert x played) φ fun z hz => ?_
      by_cases hzx : z = x
      · subst hzx; simp
      · rw [Function.update_of_ne hzx, Function.update_of_ne hzx]
        apply hagree z
        simp only [Finset.mem_union, Finset.mem_insert, applyPrefix, PEFFormula.freeVars,
          Finset.mem_erase] at hz ⊢
        rcases hz with (rfl | hp) | hf
        · exact absurd rfl hzx
        · exact Or.inl hp
        · exact Or.inr ⟨hzx, hf⟩
  | (.ex, x) :: qs, played, φ, ρ₁, ρ₂, hagree => by
    simp only [RealizeAllDiff]
    refine exists_congr fun a => realizeAllDiff_congr qs (insert x played) φ fun z hz => ?_
    by_cases hzx : z = x
    · subst hzx; simp
    · rw [Function.update_of_ne hzx, Function.update_of_ne hzx]
      apply hagree z
      simp only [Finset.mem_union, Finset.mem_insert, applyPrefix, PEFFormula.freeVars,
        Finset.mem_erase] at hz ⊢
      rcases hz with (rfl | hp) | hf
      · exact absurd rfl hzx
      · exact Or.inl hp
      · exact Or.inr ⟨hzx, hf⟩

/-- On an equality language, `∀^≠` commutes with disjunction whenever all free variables of the
prefixed disjunction lie in `played`. -/
theorem realizeAllDiff_or_iff {L : Language.{0, 0}} [L.Structure ℚ] (hEq : IsEqualityLanguage L) :
    ∀ (qs : List (QKind × ℕ)) (played : Finset ℕ) (φ₁ φ₂ : PEFFormula L) (ρ : ℕ → ℚ),
      (applyPrefix qs (φ₁.or φ₂)).freeVars ⊆ played →
      (RealizeAllDiff ℚ qs played (φ₁.or φ₂) ρ ↔
        RealizeAllDiff ℚ qs played φ₁ ρ ∨ RealizeAllDiff ℚ qs played φ₂ ρ)
  | [], _, _, _, _, _ => Iff.rfl
  | (.ex, x) :: qs, played, φ₁, φ₂, ρ, hsub => by
    have hsub' : (applyPrefix qs (φ₁.or φ₂)).freeVars ⊆ insert x played := by
      intro z hz
      by_cases hzx : z = x
      · subst hzx; exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (hsub (by simp [hzx, hz]))
    simp only [RealizeAllDiff, realizeAllDiff_or_iff hEq qs (insert x played) φ₁ φ₂ _ hsub',
      exists_or]
  | (.all, x) :: qs, played, φ₁, φ₂, ρ, hsub => by
    have hsub' : (applyPrefix qs (φ₁.or φ₂)).freeVars ⊆ insert x played := by
      intro z hz
      by_cases hzx : z = x
      · subst hzx; exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (hsub (by simp [hzx, hz]))
    have hsub1 : (applyPrefix qs φ₁).freeVars ⊆ insert x played := fun z hz =>
      hsub' (by
        rw [freeVars_applyPrefix_iff] at hz ⊢
        exact ⟨by simp [hz.1], hz.2⟩)
    have hsub2 : (applyPrefix qs φ₂).freeVars ⊆ insert x played := fun z hz =>
      hsub' (by
        rw [freeVars_applyPrefix_iff] at hz ⊢
        exact ⟨by simp [hz.1], hz.2⟩)
    simp only [RealizeAllDiff]
    constructor
    · intro h
      obtain ⟨a₀, ha₀⟩ := Infinite.exists_notMem_finset (played.image ρ)
      have ha₀' : ∀ v ∈ played, a₀ ≠ ρ v := fun v hv heq =>
        ha₀ (Finset.mem_image.mpr ⟨v, hv, heq.symm⟩)
      rcases (realizeAllDiff_or_iff hEq qs (insert x played) φ₁ φ₂ _ hsub').mp (h a₀ ha₀') with
        h1 | h2
      · left
        intro a ha
        let σ : Equiv.Perm ℚ := Equiv.swap a₀ a
        have hperm := (realizeAllDiff_comp_perm hEq σ qs (insert x played) φ₁
          (Function.update ρ x a₀)).mpr h1
        refine (realizeAllDiff_congr qs (insert x played) φ₁ fun z hz => ?_).mp hperm
        have hzin : z ∈ insert x played := by
          rcases Finset.mem_union.mp hz with h | h
          · exact h
          · exact hsub1 h
        by_cases hzx : z = x
        · subst hzx; simp [σ]
        · have hzp : z ∈ played := (Finset.mem_insert.mp hzin).resolve_left hzx
          rw [Function.comp_apply, Function.update_of_ne hzx, Function.update_of_ne hzx]
          exact Equiv.swap_apply_of_ne_of_ne (ha₀' z hzp).symm (ha z hzp).symm
      · right
        intro a ha
        let σ : Equiv.Perm ℚ := Equiv.swap a₀ a
        have hperm := (realizeAllDiff_comp_perm hEq σ qs (insert x played) φ₂
          (Function.update ρ x a₀)).mpr h2
        refine (realizeAllDiff_congr qs (insert x played) φ₂ fun z hz => ?_).mp hperm
        have hzin : z ∈ insert x played := by
          rcases Finset.mem_union.mp hz with h | h
          · exact h
          · exact hsub2 h
        by_cases hzx : z = x
        · subst hzx; simp [σ]
        · have hzp : z ∈ played := (Finset.mem_insert.mp hzin).resolve_left hzx
          rw [Function.comp_apply, Function.update_of_ne hzx, Function.update_of_ne hzx]
          exact Equiv.swap_apply_of_ne_of_ne (ha₀' z hzp).symm (ha z hzp).symm
    · rintro (h1 | h2) a ha
      · exact (realizeAllDiff_or_iff hEq qs (insert x played) φ₁ φ₂ _ hsub').mpr (Or.inl (h1 a ha))
      · exact (realizeAllDiff_or_iff hEq qs (insert x played) φ₁ φ₂ _ hsub').mpr (Or.inr (h2 a ha))

/-- **Lemma `lem:neq-1`** (`main.tex:344-388`): if `B` is an equality language and
`∀ x φ'(x, z₁, ..., z_q)` is logically distinct from `∀^≠ x φ'(x, z₁, ..., z_q)` (i.e. some
assignment satisfies `∀^≠ x` while falsifying `∀ x`), then `∨` breaks on `B`. -/
theorem breaksOr_of_all_ne_allDiff_single {L : Language.{0, 0}} [L.Structure ℚ]
    (hEq : IsEqualityLanguage L) (x : ℕ) (φ : PEFFormula L) (ρ : ℕ → ℚ)
    (hallDiff : RealizeAllDiff ℚ [(.all, x)] (φ.freeVars.erase x) φ ρ)
    (hnotAll : ¬ (PEFFormula.all x φ).Realize ℚ ρ) :
    BreaksOr L ℚ := by
  classical
  have hperm : ∀ {n} (r : L.Relations n) (σ : Equiv.Perm ℚ) (a : Fin n → ℚ),
      Structure.RelMap r (σ ∘ a) ↔ Structure.RelMap r a :=
    isEqualityLanguage_iff_perm_invariant.mp hEq
  -- Collapse duplicate free-variable values under `ρ` onto `0, 1, ..., d` (`0` = `x`)
  let S : Finset ℕ := φ.freeVars.erase x
  let vals : Finset ℚ := S.image ρ
  let d := vals.card
  let eVals : Fin d ≃ vals := (Fintype.equivFinOfCardEq (Fintype.card_coe vals)).symm
  let g : ℕ → ℕ := fun z =>
    if z = x then 0
    else if hz : z ∈ S then (eVals.symm ⟨ρ z, Finset.mem_image.mpr ⟨z, hz, rfl⟩⟩).1 + 1
    else 0
  let ψ : PEFFormula L := φ.substFree g
  have hψ_free : ψ.freeVars ⊆ Finset.range (d + 1) := by
    intro z hz
    have h1 := PEFFormula.freeVars_substFree_subset g φ hz
    rw [Finset.mem_image] at h1
    obtain ⟨w, hw, rfl⟩ := h1
    by_cases hwx : w = x
    · simp [g, hwx]
    · have hwS : w ∈ S := Finset.mem_erase.mpr ⟨hwx, hw⟩
      simp only [g, hwx, ↓reduceIte, hwS, ↓reduceDIte, Finset.mem_range]
      omega
  -- Witness `ρ₀` assigning `eVals j` to variable `j + 1` and failing value `x₀` to `0`
  simp only [PEFFormula.realize_all, not_forall] at hnotAll
  obtain ⟨x₀, hx₀⟩ := hnotAll
  let ρ₀ : ℕ → ℚ := fun k =>
    if k = 0 then x₀
    else if h : k - 1 < d then (eVals ⟨k - 1, h⟩).1
    else 0
  have hρ₀_fail : ¬ ψ.Realize ℚ ρ₀ := by
    rw [PEFFormula.realize_substFree]
    intro h
    refine hx₀ ((φ.realize_congr fun z hz => ?_).mp h)
    by_cases hzx : z = x
    · subst hzx; simp [g, ρ₀]
    · have hzS : z ∈ S := Finset.mem_erase.mpr ⟨hzx, hz⟩
      simp [g, hzx, hzS, ρ₀]
  have hd_pos : 0 < d := by
    by_contra hd0
    have hSempty : S = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro v hv
      have : 0 < vals.card := Finset.card_pos.mpr ⟨ρ v, Finset.mem_image.mpr ⟨v, hv, rfl⟩⟩
      omega
    have hx₀_ok : ∀ v ∈ S, x₀ ≠ ρ v := fun v hv => by simp [hSempty] at hv
    exact hx₀ (hallDiff x₀ hx₀_ok)
  -- `ψ` holds on every injective `(d + 1)`-tuple!
  let toEnv (a : Fin (d + 1) → ℚ) : ℕ → ℚ := fun k => if h : k < d + 1 then a ⟨k, h⟩ else 0
  have hψ_inj : ∀ a : Fin (d + 1) → ℚ, Function.Injective a → ψ.Realize ℚ (toEnv a) := by
    intro a ha
    obtain ⟨y₀, hy₀⟩ := Infinite.exists_notMem_finset vals
    have hy₀_fresh : ∀ v ∈ S, y₀ ≠ ρ v := fun v hv heq =>
      hy₀ (Finset.mem_image.mpr ⟨v, hv, heq.symm⟩)
    have hy₀_real : φ.Realize ℚ (Function.update ρ x y₀) := hallDiff y₀ hy₀_fresh
    let b : Fin (d + 1) → ℚ := fun i =>
      if h : i.1 = 0 then y₀ else (eVals ⟨i.1 - 1, by omega⟩).1
    have hb_inj : Function.Injective b := by
      intro i j hij
      by_cases hi0 : i.1 = 0 <;> by_cases hj0 : j.1 = 0
      · exact Fin.ext (by omega)
      · simp only [b, hi0, hj0, ↓reduceDIte] at hij
        exact absurd (hij ▸ (eVals ⟨j.1 - 1, by omega⟩).2) hy₀
      · simp only [b, hi0, hj0, ↓reduceDIte] at hij
        exact absurd (hij.symm ▸ (eVals ⟨i.1 - 1, by omega⟩).2) hy₀
      · simp only [b, hi0, hj0, ↓reduceDIte] at hij
        have heq := eVals.injective (Subtype.ext hij)
        have : i.1 - 1 = j.1 - 1 := congrArg Fin.val heq
        exact Fin.ext (by omega)
    have hψ_b : ψ.Realize ℚ (toEnv b) := by
      rw [PEFFormula.realize_substFree]
      refine (φ.realize_congr fun z hz => ?_).mpr hy₀_real
      by_cases hzx : z = x
      · subst hzx; simp [g, toEnv, b]
      · have hzS : z ∈ S := Finset.mem_erase.mpr ⟨hzx, hz⟩
        simp [g, hzx, hzS, toEnv, b]
    obtain ⟨σ, hσ⟩ := exists_perm_rat_map_tuple b a fun i j =>
      ⟨fun h => by rw [hb_inj h], fun h => by rw [ha h]⟩
    have hcomp := (realize_comp_of_rel_inv σ (fun r t => hperm r σ t) ψ (toEnv b)).mpr hψ_b
    refine (ψ.realize_congr fun z hz => ?_).mp hcomp
    have hzn : z < d + 1 := Finset.mem_range.mp (hψ_free hz)
    simp only [Function.comp_apply, toEnv, hzn, ↓reduceDIte, hσ ⟨z, hzn⟩]
  -- Symmetrize `ψ` over `S_{d + 1}` and apply `lem:little-temp-1` + `lem:little-temp-2`
  let perms : List (Equiv.Perm (Fin (d + 1))) :=
    (Finset.univ : Finset (Equiv.Perm (Fin (d + 1)))).toList
  let permForm (π : Equiv.Perm (Fin (d + 1))) : PEFFormula L :=
    ψ.substFree (fun k => if h : k < d + 1 then (π ⟨k, h⟩).1 else k)
  let Φ : PEFFormula L := pefBigOr ψ (perms.map permForm)
  let vs : List ℕ := List.range (d + 1)
  have hΦ_free : Φ.freeVars ⊆ Finset.range (d + 1) := by
    intro z hz
    rw [mem_freeVars_pefBigOr] at hz
    rcases hz with h0 | ⟨θ, hθ, hzθ⟩
    · exact hψ_free h0
    · rw [List.mem_map] at hθ
      obtain ⟨π, _, rfl⟩ := hθ
      have h1 := PEFFormula.freeVars_substFree_subset _ ψ hzθ
      rw [Finset.mem_image] at h1
      obtain ⟨w, hw, rfl⟩ := h1
      have hwd : w < d + 1 := Finset.mem_range.mp (hψ_free hw)
      simp only [hwd, ↓reduceDIte]
      exact Finset.mem_range.mpr (π ⟨w, hwd⟩).2
  have hclΦ : (applyPrefix (vs.map (.all, ·)) Φ).Closed := by
    rw [closed_applyPrefix_iff']
    intro z hz
    have hzd : z < d + 1 := Finset.mem_range.mp (hΦ_free hz)
    exact ⟨(.all, z), List.mem_map.mpr ⟨z, List.mem_range.mpr hzd, rfl⟩, rfl⟩
  have hfalse_each : ∀ θ ∈ ψ :: perms.map permForm, ¬ (applyPrefix (vs.map (.all,
    ·)) θ).Models ℚ := by
    intro θ hθ hmod
    have hforAll : ∀ (l : List ℕ) (χ : PEFFormula L) (f : ℕ → ℚ),
        l.Nodup → (applyPrefix (l.map (.all, ·)) χ).Realize ℚ f →
        ∀ g : ℕ → ℚ, (∀ z, z ∉ l → g z = f z) → χ.Realize ℚ g := by
      intro l
      induction l with
      | nil =>
        intro χ f _ h g hg
        have : g = f := funext fun z => hg z (by simp)
        rwa [this]
      | cons v l ih =>
        intro χ f hnd h g hg
        rw [List.nodup_cons] at hnd
        exact ih χ (Function.update f v (g v)) hnd.2 (h (g v)) g fun z hz => by
          by_cases hzv : z = v
          · subst hzv; simp
          · rw [Function.update_of_ne hzv, hg z (by simp [hzv, hz])]
    rcases List.mem_cons.mp hθ with rfl | hθ'
    · exact hρ₀_fail (hforAll vs ψ ρ₀ List.nodup_range (hmod ρ₀) ρ₀ fun _ _ => rfl)
    · rw [List.mem_map] at hθ'
      obtain ⟨π, _, rfl⟩ := hθ'
      let ρ₁ : ℕ → ℚ := fun k => if h : k < d + 1 then ρ₀ (π.symm ⟨k, h⟩).1 else ρ₀ k
      have hreal1 := hforAll vs (permForm π) ρ₁ List.nodup_range (hmod ρ₁) ρ₁ fun _ _ => rfl
      rw [PEFFormula.realize_substFree] at hreal1
      refine hρ₀_fail ((ψ.realize_congr fun z hz => ?_).mp hreal1)
      have hzd : z < d + 1 := Finset.mem_range.mp (hψ_free hz)
      simp only [Function.comp_apply, hzd, ↓reduceDIte, ρ₁, Fin.is_lt, Fin.eta,
        Equiv.symm_apply_apply]
  by_cases hΦtrue : (applyPrefix (vs.map (.all, ·)) Φ).Models ℚ
  · exact breaksOr_of_forall_disj_false_each vs ψ (perms.map permForm) hclΦ hΦtrue hfalse_each
  · -- `∀ v̄ Φ` is false, while `Φ` holds at every injective `(d + 1)`-tuple: apply
    -- `lem:little-temp-2`.
    have hΦ_fail : ∃ a : Fin (d + 1) → ℚ, ¬ Φ.Realize ℚ (toEnv a) := by
      by_contra hall
      push Not at hall
      apply hΦtrue
      intro ρ
      have hall_list : ∀ (l : List ℕ) (ρ' : ℕ → ℚ),
          l.Nodup → (∀ f : ℕ → ℚ, (∀ z, z ∉ l → f z = ρ' z) → Φ.Realize ℚ f) →
          (applyPrefix (l.map (.all, ·)) Φ).Realize ℚ ρ' := by
        intro l
        induction l with
        | nil => intro ρ' _ h; exact h ρ' fun _ _ => rfl
        | cons v l ih =>
          intro ρ' hnd h a
          rw [List.nodup_cons] at hnd
          exact ih (Function.update ρ' v a) hnd.2 fun f hf => h f fun z hz => by
            rw [List.mem_cons, not_or] at hz
            rw [hf z hz.2, Function.update_of_ne hz.1]
      refine hall_list vs ρ List.nodup_range fun f _ => ?_
      refine (Φ.realize_congr fun z hz => ?_).mp (hall (fun i => f i.1))
      have hzd : z < d + 1 := Finset.mem_range.mp (hΦ_free hz)
      simp only [toEnv, hzd, ↓reduceDIte]
    have hΦ_inj : ∀ a : Fin (d + 1) → ℚ, Function.Injective a → Φ.Realize ℚ (toEnv a) :=
      fun a ha => (realize_pefBigOr (toEnv a) ψ (perms.map permForm)).mpr (Or.inl (hψ_inj a ha))
    have hord_inv : ∀ {k} (r : L.Relations k) (σ : ℚ ≃o ℚ) (a : Fin k → ℚ),
        Structure.RelMap r (σ ∘ a) ↔ Structure.RelMap r a :=
      fun r σ a => hperm r σ.toEquiv a
    rcases pef_eq_or_ne_definable_of_orderIso_invariant hord_inv Φ hΦ_free hΦ_inj hΦ_fail with
      ⟨eqF, heqFree, heqDef⟩ | ⟨neF, hneFree, hneDef⟩
    · -- `=` is PEF-definable: `∀ v̄ (Φ ∨ ⋁_{i < j} v_i = v_j)` satisfies `lem:little-temp-1`!
      let pairs : List (Fin (d + 1) × Fin (d + 1)) :=
        ((Finset.univ : Finset (Fin (d + 1) × Fin (d + 1))).filter fun p => p.1 ≠ p.2).toList
      let eqPairForm (p : Fin (d + 1) × Fin (d + 1)) : PEFFormula L :=
        eqF.substFree (fun k => if k = 0 then p.1.1 else p.2.1)
      let disjRest : List (PEFFormula L) := pairs.map eqPairForm
      have hcl_big : (applyPrefix (vs.map (.all, ·)) (pefBigOr Φ disjRest)).Closed := by
        rw [closed_applyPrefix_iff']
        intro z hz
        rw [mem_freeVars_pefBigOr] at hz
        rcases hz with h0 | ⟨θ, hθ, hzθ⟩
        · exact ⟨(.all, z), List.mem_map.mpr ⟨z, List.mem_range.mpr
            (Finset.mem_range.mp (hΦ_free h0)), rfl⟩, rfl⟩
        · rw [List.mem_map] at hθ
          obtain ⟨p, _, rfl⟩ := hθ
          have h1 := PEFFormula.freeVars_substFree_subset _ eqF hzθ
          rw [Finset.mem_image] at h1
          obtain ⟨w, _, rfl⟩ := h1
          split_ifs
          · exact ⟨(.all, p.1.1), List.mem_map.mpr ⟨p.1.1, List.mem_range.mpr p.1.2, rfl⟩, rfl⟩
          · exact ⟨(.all, p.2.1), List.mem_map.mpr ⟨p.2.1, List.mem_range.mpr p.2.2, rfl⟩, rfl⟩
      have hbig_true : (applyPrefix (vs.map (.all, ·)) (pefBigOr Φ disjRest)).Models ℚ := by
        intro ρ
        have hall_list : ∀ (l : List ℕ) (χ : PEFFormula L) (ρ' : ℕ → ℚ),
            l.Nodup → (∀ f : ℕ → ℚ, χ.Realize ℚ f) →
            (applyPrefix (l.map (.all, ·)) χ).Realize ℚ ρ' := by
          intro l
          induction l with
          | nil => intro χ ρ' _ h; exact h ρ'
          | cons v l ih =>
            intro χ ρ' hnd h a
            rw [List.nodup_cons] at hnd
            exact ih χ (Function.update ρ' v a) hnd.2 h
        refine hall_list vs _ ρ List.nodup_range fun f => ?_
        rw [realize_pefBigOr]
        by_cases hinj : Function.Injective (fun i : Fin (d + 1) => f i.1)
        · left
          refine (Φ.realize_congr fun z hz => ?_).mp (hΦ_inj (fun i => f i.1) hinj)
          have hzd : z < d + 1 := Finset.mem_range.mp (hΦ_free hz)
          simp only [toEnv, hzd, ↓reduceDIte]
        · right
          unfold Function.Injective at hinj
          push Not at hinj
          obtain ⟨i, j, hfij, hij⟩ := hinj
          refine ⟨eqPairForm (i, j), List.mem_map.mpr ⟨(i, j), ?_, rfl⟩, ?_⟩
          · simp [pairs, hij]
          · rw [PEFFormula.realize_substFree, heqDef]
            simpa using hfij
      have hbig_false : ∀ θ ∈ Φ :: disjRest, ¬ (applyPrefix (vs.map (.all, ·)) θ).Models ℚ := by
        intro θ hθ
        rcases List.mem_cons.mp hθ with rfl | hθ'
        · exact hΦtrue
        · rw [List.mem_map] at hθ'
          obtain ⟨p, hp, rfl⟩ := hθ'
          have hne : p.1 ≠ p.2 := (Finset.mem_filter.mp (Finset.mem_toList.mp hp)).2
          intro hmod
          let f : ℕ → ℚ := fun k => (k : ℚ)
          have hforAll : ∀ (l : List ℕ) (χ : PEFFormula L) (ρ' : ℕ → ℚ),
              l.Nodup → (applyPrefix (l.map (.all, ·)) χ).Realize ℚ ρ' →
              ∀ g : ℕ → ℚ, (∀ z, z ∉ l → g z = ρ' z) → χ.Realize ℚ g := by
            intro l
            induction l with
            | nil =>
              intro χ ρ' _ h g hg
              have : g = ρ' := funext fun z => hg z (by simp)
              rwa [this]
            | cons v l ih =>
              intro χ ρ' hnd h g hg
              rw [List.nodup_cons] at hnd
              exact ih χ (Function.update ρ' v (g v)) hnd.2 (h (g v)) g fun z hz => by
                by_cases hzv : z = v
                · subst hzv; simp
                · rw [Function.update_of_ne hzv, hg z (by simp [hzv, hz])]
          have hreal := hforAll vs (eqPairForm p) f List.nodup_range (hmod f) f fun _ _ => rfl
          rw [PEFFormula.realize_substFree, heqDef] at hreal
          simp only [Function.comp_apply, ↓reduceIte, one_ne_zero] at hreal
          exact hne (Fin.ext (Nat.cast_injective hreal))
      exact breaksOr_of_forall_disj_false_each vs Φ disjRest hcl_big hbig_true hbig_false
    · exact breaksOr_of_pef_ne_definable hneDef

/-- **Lemma `lem:equ-appendix`** (`main.tex:391-394`, `716-747`): if `B` is an equality language
and `applyPrefix qs φ` is logically distinct from its all-different variant `RealizeAllDiff`,
then `∨` breaks on `B`. -/
theorem breaksOr_of_prefix_ne_allDiff {L : Language.{0, 0}} [L.Structure ℚ]
    (hEq : IsEqualityLanguage L) :
    ∀ (qs : List (QKind × ℕ)) (played : Finset ℕ) (φ : PEFFormula L) (ρ : ℕ → ℚ),
      RealizeAllDiff ℚ qs played φ ρ →
      ¬ (applyPrefix qs φ).Realize ℚ ρ →
      BreaksOr L ℚ
  | [], _, _, _, h1, h2 => absurd h1 h2
  | (.ex, y) :: qs, played, φ, ρ, ⟨a, ha⟩, hnot =>
      breaksOr_of_prefix_ne_allDiff hEq qs (insert y played) φ (Function.update ρ y a) ha
        fun h => hnot ⟨a, h⟩
  | (.all, x) :: qs, played, φ, ρ, hallDiff, hnotAll => by
    by_cases hfresh : ∃ a : ℚ, (∀ v ∈ played, a ≠ ρ v) ∧
        ¬ (applyPrefix qs φ).Realize ℚ (Function.update ρ x a)
    · obtain ⟨a, ha, hfail⟩ := hfresh
      exact breaksOr_of_prefix_ne_allDiff hEq qs (insert x played) φ (Function.update ρ x a)
        (hallDiff a ha) hfail
    · push Not at hfresh
      -- Every element outside `played` satisfies `applyPrefix qs φ`; hence by `Perm ℚ`-invariance,
      -- every element outside `(applyPrefix qs φ).freeVars.erase x` satisfies `applyPrefix qs φ`!
      have hperm : ∀ {n} (r : L.Relations n) (σ : Equiv.Perm ℚ) (a : Fin n → ℚ),
      Structure.RelMap r (σ ∘ a) ↔ Structure.RelMap r a :=
    isEqualityLanguage_iff_perm_invariant.mp hEq
      have hsingle : RealizeAllDiff ℚ [(.all, x)] ((applyPrefix qs φ).freeVars.erase x)
          (applyPrefix qs φ) ρ := by
        intro a ha
        obtain ⟨a₀, ha₀⟩ := Infinite.exists_notMem_finset
          ((played ∪ (applyPrefix qs φ).freeVars.erase x).image ρ)
        have ha₀_p : ∀ v ∈ played, a₀ ≠ ρ v := fun v hv heq =>
          ha₀ (Finset.mem_image.mpr ⟨v, Finset.mem_union_left _ hv, heq.symm⟩)
        have ha₀_f : ∀ v ∈ (applyPrefix qs φ).freeVars.erase x, a₀ ≠ ρ v := fun v hv heq =>
          ha₀ (Finset.mem_image.mpr ⟨v, Finset.mem_union_right _ hv, heq.symm⟩)
        have ha₀_real := hfresh a₀ ha₀_p
        let σ : Equiv.Perm ℚ := Equiv.swap a₀ a
        have hcomp := (realize_comp_of_rel_inv σ (fun r t => hperm r σ t) (applyPrefix qs φ)
          (Function.update ρ x a₀)).mpr ha₀_real
        refine ((applyPrefix qs φ).realize_congr fun z hz => ?_).mp hcomp
        by_cases hzx : z = x
        · subst hzx; simp [σ]
        · have hzE : z ∈ (applyPrefix qs φ).freeVars.erase x := Finset.mem_erase.mpr ⟨hzx, hz⟩
          rw [Function.comp_apply, Function.update_of_ne hzx, Function.update_of_ne hzx]
          exact Equiv.swap_apply_of_ne_of_ne (ha₀_f z hzE).symm (ha z hzE).symm
      exact breaksOr_of_all_ne_allDiff_single hEq x (applyPrefix qs φ) ρ hsingle hnotAll

/-- **Equality Corollary** (`main.tex:401-403`): on an equality language `B`, the all-different
strategy is optimal for Universal iff `∨` does not break on `B`. -/
theorem allDiffOptimal_iff_not_breaksOr {L : Language.{0, 0}} [L.Structure ℚ]
    (hEq : IsEqualityLanguage L) :
    AllDiffOptimal L ℚ ↔ ¬ BreaksOr L ℚ := by
  constructor
  · intro hOpt ⟨qs, φ₁, φ₂, hcl, htrue, hf1, hf2⟩
    have hcl1 : (applyPrefix qs φ₁).Closed := by
      rw [closed_applyPrefix_iff'] at hcl ⊢
      intro z hz; exact hcl z (by simp [hz])
    have hcl2 : (applyPrefix qs φ₂).Closed := by
      rw [closed_applyPrefix_iff'] at hcl ⊢
      intro z hz; exact hcl z (by simp [hz])
    have hmod_ad : ModelsAllDiff ℚ qs (φ₁.or φ₂) := (hOpt qs (φ₁.or φ₂) hcl).mpr htrue
    have hsub : (applyPrefix qs (φ₁.or φ₂)).freeVars ⊆ ∅ := by
      rw [PEFFormula.closed_iff] at hcl; rw [hcl]
    have h0 := (realizeAllDiff_or_iff hEq qs ∅ φ₁ φ₂ (fun _ => 0) hsub).mp (hmod_ad (fun _ => 0))
    rcases h0 with h1 | h2
    · apply hf1
      refine (hOpt qs φ₁ hcl1).mp fun ρ => ?_
      refine (realizeAllDiff_congr qs ∅ φ₁ fun z hz => ?_).mp h1
      rw [PEFFormula.closed_iff] at hcl1; simp [hcl1] at hz
    · apply hf2
      refine (hOpt qs φ₂ hcl2).mp fun ρ => ?_
      refine (realizeAllDiff_congr qs ∅ φ₂ fun z hz => ?_).mp h2
      rw [PEFFormula.closed_iff] at hcl2; simp [hcl2] at hz
  · intro hnotOr qs φ hcl
    constructor
    · intro hmod_ad ρ
      by_contra hnot
      exact hnotOr (breaksOr_of_prefix_ne_allDiff hEq qs ∅ φ ρ (hmod_ad ρ) hnot)
    · intro hmod ρ
      exact realizeAllDiff_of_realize qs ∅ φ ρ (hmod ρ)

/-! ### Equality NP Lemma (`main.tex:405-410`), `cor:equality-NP`, and Tetrachotomy Theorem -/

/-- Canonical equality-language witness assignment for variable `i`: universal variables get the
fresh value `i`; existential variables get `min (w.getD i 0) i`. -/
private def canonEqVal (kinds : List Bool) (w : List ℕ) (i : ℕ) : ℕ :=
  if kinds.getD i false then min (w.getD i 0) i else i

/-- Atom evaluator for an equality language `L` on `ℚ` under canonical witness `(kinds, w)`. -/
private noncomputable def evalAtomEqAtIdx {L : Language.{0, 0}} (v : Vocabulary L) [L.Structure ℚ]
    (idx : Fin v.count) (kinds : List Bool) (w : List ℕ) (args : List ℕ) : Bool :=
  let a := (v.symbol idx).1
  (Finset.univ : Finset (Fin a → Fin a)).toList.any fun t =>
    @decide (Structure.RelMap (v.symbol idx).2 (fun i => ((t i).1 : ℚ)))
      (Classical.propDecidable _) &&
    (List.finRange a).all fun i =>
      (List.finRange a).all fun j =>
        let ci := canonEqVal kinds w (args.getD i.1 0)
        let cj := canonEqVal kinds w (args.getD j.1 0)
        decide (ci = cj) == decide (t i = t j)

private noncomputable def evalAtomEq {L : Language.{0, 0}} (v : Vocabulary L) [L.Structure ℚ]
    (par : List Bool × List ℕ) (relIdx : ℕ) (args : List ℕ) : Bool :=
  (List.finRange v.count).foldr
    (fun idx acc => if decide (relIdx = idx.1) then evalAtomEqAtIdx v idx par.1 par.2 args else acc)
    false

private theorem evalAtomEq_eq_true_iff {L : Language.{0, 0}} (v : Vocabulary L) [L.Structure ℚ]
    (hEq : IsEqualityLanguage L) (kinds : List Bool) (w : List ℕ)
    {n : ℕ} (r : L.Relations n) (args : Fin n → ℕ) :
    evalAtomEq v (kinds, w) (v.index ⟨n, r⟩) (List.ofFn args) = true ↔
      Structure.RelMap r (fun i => (canonEqVal kinds w (args i) : ℚ)) := by
  have hperm : ∀ {n} (r : L.Relations n) (σ : Equiv.Perm ℚ) (a : Fin n → ℚ),
      Structure.RelMap r (σ ∘ a) ↔ Structure.RelMap r a :=
    isEqualityLanguage_iff_perm_invariant.mp hEq
  let idx0 : Fin v.count := ⟨v.index ⟨n, r⟩, v.index_lt ⟨n, r⟩⟩
  have hsym : v.symbol idx0 = ⟨n, r⟩ := by simp [idx0, Vocabulary.index]
  have hfold : ∀ (l : List (Fin v.count)) (relIdx : ℕ),
      (l.foldr (fun idx acc =>
        if decide (relIdx = idx.1) then evalAtomEqAtIdx v idx kinds w (List.ofFn args) else acc)
        false) =
      if h : ∃ idx ∈ l, relIdx = idx.1 then
        evalAtomEqAtIdx v (Classical.choose h) kinds w (List.ofFn args)
      else false := by
    intro l relIdx
    induction l with
    | nil => simp
    | cons idx l ih =>
      simp only [List.foldr_cons]
      by_cases heq : relIdx = idx.1
      · simp only [heq, decide_true, ↓reduceIte]
        have hex : ∃ j ∈ idx :: l, idx.1 = j.1 := ⟨idx, List.mem_cons_self, rfl⟩
        simp only [hex, ↓reduceDIte]
        have hch : Classical.choose hex = idx := Fin.ext (Classical.choose_spec hex).2.symm
        rw [hch]
      · simp only [heq, decide_false, Bool.false_eq_true, ↓reduceIte, ih]
        by_cases hex' : ∃ j ∈ l, relIdx = j.1
        · have hex : ∃ j ∈ idx :: l, relIdx = j.1 :=
            let ⟨j, hj, hje⟩ := hex'; ⟨j, List.mem_cons_of_mem _ hj, hje⟩
          simp only [hex', hex, ↓reduceDIte]
          have hch : Classical.choose hex' = Classical.choose hex :=
            Fin.ext ((Classical.choose_spec hex').2.symm.trans (Classical.choose_spec hex).2)
          rw [hch]
        · have hnot : ¬ ∃ j ∈ idx :: l, relIdx = j.1 := by
            rintro ⟨j, hj, hje⟩
            rw [List.mem_cons] at hj
            rcases hj with rfl | hj
            · exact heq hje
            · exact hex' ⟨j, hj, hje⟩
          simp only [hex', hnot, ↓reduceDIte]
  have hev : evalAtomEq v (kinds, w) (v.index ⟨n, r⟩) (List.ofFn args) =
      evalAtomEqAtIdx v idx0 kinds w (List.ofFn args) := by
    unfold evalAtomEq; rw [hfold]
    have hex : ∃ j ∈ List.finRange v.count, v.index ⟨n, r⟩ = j.1 :=
      ⟨idx0, List.mem_finRange idx0, rfl⟩
    simp only [hex, ↓reduceDIte]
    have hch : Classical.choose hex = idx0 := Fin.ext (Classical.choose_spec hex).2.symm
    rw [hch]
  rw [hev]
  have hEqAux : ∀ (s : Σ k, L.Relations k) (h : s = ⟨n, r⟩),
      ((Finset.univ : Finset (Fin s.1 → Fin s.1)).toList.any fun t =>
        @decide (Structure.RelMap s.2 (fun i => ((t i).1 : ℚ))) (Classical.propDecidable _) &&
        (List.finRange s.1).all fun i =>
          (List.finRange s.1).all fun j =>
            let ci := canonEqVal kinds w ((List.ofFn args).getD i.1 0)
            let cj := canonEqVal kinds w ((List.ofFn args).getD j.1 0)
            decide (ci = cj) == decide (t i = t j)) = true ↔
      Structure.RelMap r (fun i => (canonEqVal kinds w (args i) : ℚ)) := by
    rintro _ rfl
    have hget : ∀ i : Fin n, (List.ofFn args).getD i.1 0 = args i := fun i => by
      rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn]
      simp [i.2]
    simp only [List.any_eq_true, Finset.mem_toList, Finset.mem_univ, true_and, Bool.and_eq_true,
      List.all_eq_true, List.mem_finRange, forall_const, hget, beq_iff_eq]
    constructor
    · rintro ⟨t, hrel, hpat⟩
      have hrel' : Structure.RelMap r (fun i => ((t i).1 : ℚ)) :=
        (@decide_eq_true_eq _ (Classical.propDecidable _)).mp hrel
      have heq_pat : ∀ i j : Fin n, ((t i).1 : ℚ) = ((t j).1 : ℚ) ↔
          (canonEqVal kinds w (args i) : ℚ) = (canonEqVal kinds w (args j) : ℚ) := fun i j => by
        rw [Nat.cast_inj, Nat.cast_inj]
        have hp := hpat i j
        constructor
        · intro h; exact of_decide_eq_true (hp.trans (decide_eq_true (Fin.ext h)))
        · intro h; exact congrArg Fin.val (of_decide_eq_true (hp.symm.trans (decide_eq_true h)))
      obtain ⟨σ, hσ⟩ := exists_perm_rat_map_tuple (fun i => ((t i).1 : ℚ))
        (fun i => (canonEqVal kinds w (args i) : ℚ)) heq_pat
      have hfun : (fun i => (canonEqVal kinds w (args i) : ℚ)) = σ ∘ (fun i => ((t i).1 : ℚ)) :=
        funext fun i => (hσ i).symm
      rw [hfun, hperm r σ]
      exact hrel'
    · intro hrel
      -- Compress `i ↦ canonEqVal kinds w (args i)` into `Fin n` by first occurrence index
      classical
      let f : Fin n → ℕ := fun i => canonEqVal kinds w (args i)
      let t : Fin n → Fin n := fun i =>
        ⟨Nat.find (⟨i.1, i.2, rfl⟩ : ∃ k, ∃ hk : k < n, f ⟨k, hk⟩ = f i),
          (Nat.find_spec (⟨i.1, i.2, rfl⟩ : ∃ k, ∃ hk : k < n, f ⟨k, hk⟩ = f i)).1⟩
      have ht_iff : ∀ i j : Fin n, f i = f j ↔ t i = t j := fun i j => by
        constructor
        · intro hij
          apply Fin.ext
          dsimp only [t]
          have h1 := Nat.find_spec (⟨i.1, i.2, rfl⟩ : ∃ k, ∃ hk : k < n, f ⟨k, hk⟩ = f i)
          have h2 := Nat.find_spec (⟨j.1, j.2, rfl⟩ : ∃ k, ∃ hk : k < n, f ⟨k, hk⟩ = f j)
          have hle1 : Nat.find (⟨i.1, i.2, rfl⟩ : ∃ k, ∃ hk : k < n, f ⟨k, hk⟩ = f i) ≤
              Nat.find (⟨j.1, j.2, rfl⟩ : ∃ k, ∃ hk : k < n, f ⟨k, hk⟩ = f j) :=
            Nat.find_min' _ ⟨h2.1, h2.2.trans hij.symm⟩
          have hle2 : Nat.find (⟨j.1, j.2, rfl⟩ : ∃ k, ∃ hk : k < n, f ⟨k, hk⟩ = f j) ≤
              Nat.find (⟨i.1, i.2, rfl⟩ : ∃ k, ∃ hk : k < n, f ⟨k, hk⟩ = f i) :=
            Nat.find_min' _ ⟨h1.1, h1.2.trans hij⟩
          omega
        · intro hteq
          have h1 := (Nat.find_spec (⟨i.1, i.2, rfl⟩ : ∃ k, ∃ hk : k < n, f ⟨k, hk⟩ = f i)).2
          have h2 := (Nat.find_spec (⟨j.1, j.2, rfl⟩ : ∃ k, ∃ hk : k < n, f ⟨k, hk⟩ = f j)).2
          have hv : (t i).1 = (t j).1 := congrArg Fin.val hteq
          dsimp only [t] at hv
          rw [← h1, ← h2]
          exact congrArg f (Fin.ext hv)
      refine ⟨t, ?_, fun i j => by simp [f, ht_iff i j]⟩
      rw [@decide_eq_true_eq _ (Classical.propDecidable _)]
      obtain ⟨σ, hσ⟩ := exists_perm_rat_map_tuple (fun i => (f i : ℚ)) (fun i => ((t i).1 : ℚ))
        fun i j => by rw [Nat.cast_inj, Nat.cast_inj, ht_iff i j, Fin.ext_iff]
      have hfun : (fun i => ((t i).1 : ℚ)) = σ ∘ (fun i => (f i : ℚ)) :=
        funext fun i => (hσ i).symm
      rw [hfun, hperm r σ]
      exact hrel
  exact hEqAux (v.symbol idx0) hsym

private theorem polyTime_congr {α β : Type} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {f g : α → β} (hf : ComputableInPolyTime f encA encB) (h : ∀ x, f x = g x) :
    ComputableInPolyTime g encA encB := by
  rwa [show g = f from funext fun x => (h x).symm]

private theorem computableInPolyTime_listGetDBin' {α γ : Type} {encA : α ↪ List Bool}
    {encIn : γ ↪ List Bool} {l : γ → List α} {idx : γ → ℕ}
    (hl : ComputableInPolyTime l encIn (encList encA))
    (hi : ComputableInPolyTime idx encIn encNat) (fallback : α) :
    ComputableInPolyTime (fun x => (l x).getD (idx x) fallback) encIn encA := by
  have hlen : ComputableInPolyTime (fun x => (l x).length) encIn encUnary :=
    (ComputableInPolyTime.length_list encA).comp hl
  have hmin : ComputableInPolyTime (fun x => min (l x).length (idx x)) encIn encUnary :=
    ComputableInPolyTime.binary_min_unary' hlen hi
  have hget := ComputableInPolyTime.listGetDWithInput hl hmin fallback
  refine polyTime_congr hget fun x => ?_
  by_cases hlt : idx x < (l x).length
  · rw [Nat.min_eq_right (le_of_lt hlt)]
  · rw [Nat.min_eq_left (Nat.le_of_not_lt hlt), List.getD_eq_default _ _ (Nat.le_of_not_lt hlt),
      List.getD_eq_default _ _ le_rfl]

private theorem computableInPolyTime_allConst' {α γ : Type} {encIn : γ ↪ List Bool}
    (xs : List α) (f : α → γ → Bool)
    (hf : ∀ a ∈ xs, ComputableInPolyTime (f a) encIn encBool) :
    ComputableInPolyTime (fun x => xs.all fun a => f a x) encIn encBool := by
  induction xs with
  | nil => exact polyTime_congr (ComputableInPolyTime.const true) fun _ => rfl
  | cons a xs ih =>
    have h1 := hf a List.mem_cons_self
    have h2 := ih fun b hb => hf b (List.mem_cons_of_mem _ hb)
    exact polyTime_congr (ComputableInPolyTime.bool_and' h1 h2) fun x => by simp [List.all_cons]

private theorem computableInPolyTime_anyConst' {α γ : Type} {encIn : γ ↪ List Bool}
    (xs : List α) (f : α → γ → Bool)
    (hf : ∀ a ∈ xs, ComputableInPolyTime (f a) encIn encBool) :
    ComputableInPolyTime (fun x => xs.any fun a => f a x) encIn encBool := by
  induction xs with
  | nil => exact polyTime_congr (ComputableInPolyTime.const false) fun _ => rfl
  | cons a xs ih =>
    have h1 := hf a List.mem_cons_self
    have h2 := ih fun b hb => hf b (List.mem_cons_of_mem _ hb)
    exact polyTime_congr (ComputableInPolyTime.bool_or' h1 h2) fun x => by simp [List.any_cons]

private theorem computableInPolyTime_evalAtomEq {L : Language.{0, 0}} (v : Vocabulary L)
    [L.Structure ℚ] :
    ComputableInPolyTime
      (fun q : (List Bool × List ℕ) × (ℕ × List ℕ) => evalAtomEq v q.1 q.2.1 q.2.2)
      (encPair (encPair (encList encBool) (encList encNat)) (encPair encNat (encList encNat)))
      encBool := by
  set encP := encPair (encList encBool) (encList encNat)
  set encA := encPair encNat (encList encNat)
  set encQ := encPair encP encA
  have hKinds : ComputableInPolyTime (fun q : (List Bool × List ℕ) × (ℕ × List ℕ) => q.1.1)
      encQ (encList encBool) :=
    (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)
  have hW : ComputableInPolyTime (fun q : (List Bool × List ℕ) × (ℕ × List ℕ) => q.1.2)
      encQ (encList encNat) :=
    (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
  have hRel : ComputableInPolyTime (fun q : (List Bool × List ℕ) × (ℕ × List ℕ) => q.2.1)
      encQ encNat :=
    (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _)
  have hArgs : ComputableInPolyTime (fun q : (List Bool × List ℕ) × (ℕ × List ℕ) => q.2.2)
      encQ (encList encNat) :=
    (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _)
  have hAtIdx : ∀ idx : Fin v.count,
      ComputableInPolyTime
        (fun q : (List Bool × List ℕ) × (ℕ × List ℕ) => evalAtomEqAtIdx v idx q.1.1 q.1.2 q.2.2)
        encQ encBool := by
    intro idx
    unfold evalAtomEqAtIdx
    refine computableInPolyTime_anyConst' _ _ fun t _ => ?_
    have harg (i : Fin (v.symbol idx).1) :
        ComputableInPolyTime (fun q : (List Bool × List ℕ) × (ℕ × List ℕ) => q.2.2.getD i.1 0)
          encQ encNat :=
      ComputableInPolyTime.listGetDWithInput hArgs
        (ComputableInPolyTime.const (encOut := encUnary) i.1) 0
    have hcanon (i : Fin (v.symbol idx).1) :
        ComputableInPolyTime
          (fun q : (List Bool × List ℕ) × (ℕ × List ℕ) =>
            canonEqVal q.1.1 q.1.2 (q.2.2.getD i.1 0))
          encQ encNat := by
      have hisEx := computableInPolyTime_listGetDBin' hKinds (harg i) false
      have hwv := computableInPolyTime_listGetDBin' hW (harg i) 0
      have hmin := (ComputableInPolyTime.binary_lt' hwv (harg i)).ite hwv (harg i)
      exact polyTime_congr (hisEx.ite hmin (harg i)) fun q => by
        unfold canonEqVal
        by_cases h1 : q.1.1.getD (q.2.2.getD i.1 0) false = true
        · simp only [h1, ↓reduceIte]
          by_cases hlt : q.1.2.getD (q.2.2.getD i.1 0) 0 < q.2.2.getD i.1 0
          · simp only [hlt, decide_true, ↓reduceIte, Nat.min_eq_left (le_of_lt hlt)]
          · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte,
              Nat.min_eq_right (Nat.le_of_not_lt hlt)]
        · have h1f : q.1.1.getD (q.2.2.getD i.1 0) false = false := Bool.eq_false_iff.mpr h1
          simp only [h1f, Bool.false_eq_true, ↓reduceIte]
    have hpat : ComputableInPolyTime
        (fun q : (List Bool × List ℕ) × (ℕ × List ℕ) =>
          (List.finRange (v.symbol idx).1).all fun i =>
            (List.finRange (v.symbol idx).1).all fun j =>
              decide (canonEqVal q.1.1 q.1.2 (q.2.2.getD i.1 0) =
                canonEqVal q.1.1 q.1.2 (q.2.2.getD j.1 0)) == decide (t i = t j))
        encQ encBool := by
      refine computableInPolyTime_allConst' _ _ fun i _ =>
        computableInPolyTime_allConst' _ _ fun j _ => ?_
      have heq := ComputableInPolyTime.decide_eq' (hcanon i) (hcanon j)
      exact polyTime_congr (ComputableInPolyTime.decide_eq' heq
        (ComputableInPolyTime.const (decide (t i = t j)))) fun q => by simp
    exact ComputableInPolyTime.bool_and'
      (ComputableInPolyTime.const (@decide
        (Structure.RelMap (v.symbol idx).2 (fun i => ((t i).1 : ℚ))) (Classical.propDecidable _)))
      hpat
  have hfold : ∀ (l : List (Fin v.count)),
      ComputableInPolyTime
        (fun q : (List Bool × List ℕ) × (ℕ × List ℕ) =>
          l.foldr
            (fun idx acc =>
              if decide (q.2.1 = idx.1) then evalAtomEqAtIdx v idx q.1.1 q.1.2 q.2.2 else acc)
            false)
        encQ encBool := by
    intro l
    induction l with
    | nil => exact ComputableInPolyTime.const false
    | cons idx l ih =>
      have hcond := ComputableInPolyTime.decide_eq' hRel (ComputableInPolyTime.const idx.1)
      exact polyTime_congr (hcond.ite (hAtIdx idx) ih) fun q => by simp [List.foldr_cons]
  exact hfold (List.finRange v.count)

/-- **Equality NP Lemma** (`main.tex:405-410`): if `B` is an equality language and the all-different
strategy is optimal for Universal on `B`, then `MC(B) ∈ NP`. -/
theorem mem_NP_MC_of_isEqualityLanguage_allDiffOptimal {L : Language.{0, 0}} (v : Vocabulary L)
    [L.Structure ℚ] (hEq : IsEqualityLanguage L) (hOpt : AllDiffOptimal L ℚ) :
    MC L ℚ ∈ NP (encPEFSentence v) := by
  have hperm : ∀ {n} (r : L.Relations n) (σ : Equiv.Perm ℚ) (a : Fin n → ℚ),
      Structure.RelMap r (σ ∘ a) ↔ Structure.RelMap r a :=
    isEqualityLanguage_iff_perm_invariant.mp hEq
  let check : PEFSentence L × List ℕ → Bool := fun p =>
    evalQFTokens (evalAtomEq v ((prenexKinds p.1).map qkindToBool, p.2))
      ((prenexMatrix p.1).tokens v)
  have hcheck : ComputableInPolyTime check
      (encPair (encPEFSentence v) (encList encNat)) encBool := by
    have hs := ComputableInPolyTime.fst (encPEFSentence v) (encList encNat)
    have hw := ComputableInPolyTime.snd (encPEFSentence v) (encList encNat)
    have hpren := (computableInPolyTime_prenex (v := v)).comp hs
    have hkinds := (ComputableInPolyTime.fst _ _).comp hpren
    have hmat := (ComputableInPolyTime.snd _ _).comp hpren
    exact computableInPolyTime_evalQFTokens (hkinds.prod hw) hmat
      (computableInPolyTime_evalAtomEq v)
  let p : Polynomial ℕ := Polynomial.C 3 * (Polynomial.X + 1) ^ 2
  refine mem_NP_of_check (p :=
    p) (Decoder.list Decoder.nat) hcheck (fun s w hw => ?_) (fun s hs => ?_)
  · -- Soundness: canonical equality witness induces a winning `RealizeAllDiff` strategy
    let kinds := (prenexKinds s).map qkindToBool
    let q := (prenexKinds s).length
    have hmat_true : (prenexMatrix s).Realize ℚ (fun i => (canonEqVal kinds w i : ℚ)) := by
      have h1 : (prenexMatrix s).evalQF v (evalAtomEq v (kinds, w)) = true := by
        simpa [check, kinds, evalQFTokens_tokens v _ (prenexMatrix_isQF s)] using hw
      exact (PEFFormula.evalQF_eq_true_iff v (evalAtomEq v (kinds, w))
        (fun r args => evalAtomEq_eq_true_iff v hEq kinds w r args) (prenexMatrix_isQF s)).mp h1
    have hwalk : ∀ (rem t : ℕ), t + rem = q →
        ∀ ρ : ℕ → ℚ,
          (∀ i < t, ∀ j < t, ρ i = ρ j ↔ canonEqVal kinds w i = canonEqVal kinds w j) →
          RealizeAllDiff ℚ ((prenexPrefix s).drop t) (Finset.range t) (prenexMatrix s) ρ := by
      intro rem
      induction rem with
      | zero =>
        intro t ht ρ hpat
        have htq : t = q := by omega
        have hdrop : (prenexPrefix s).drop t = [] := by
          rw [List.drop_eq_nil_iff]; simp [q, htq]
        rw [hdrop, RealizeAllDiff]
        obtain ⟨σ, hσ⟩ := exists_perm_rat_map_tuple
          (fun i : Fin q => (canonEqVal kinds w i.1 : ℚ)) (fun i : Fin q => ρ i.1) fun i j => by
          rw [Nat.cast_inj, ← hpat i.1 (by omega) j.1 (by omega)]
        have hcomp := (realize_comp_of_rel_inv σ (fun r t => hperm r σ t) (prenexMatrix s)
          (fun i => (canonEqVal kinds w i : ℚ))).mpr hmat_true
        refine ((prenexMatrix s).realize_congr fun z hz => ?_).mp hcomp
        have hzq : z < q := prenexMatrix_freeVars_lt s z hz
        simpa using hσ ⟨z, hzq⟩
      | succ rem ih =>
        intro t ht ρ hpat
        have htq' : t < (prenexKinds s).length := by omega
        have htlt : t < (prenexPrefix s).length := by simpa using htq'
        have hdrop : (prenexPrefix s).drop t =
            (prenexPrefix s)[t]'htlt :: (prenexPrefix s).drop (t + 1) :=
          List.drop_eq_getElem_cons htlt
        have hget : (prenexPrefix s)[t]'htlt = ((prenexKinds s)[t]'htq', t) := by
          simp
        have hins : insert t (Finset.range t) = Finset.range (t + 1) := by
          ext z; simp only [Finset.mem_insert, Finset.mem_range]; omega
        rw [hdrop, hget]
        cases hqk : (prenexKinds s)[t]'htq'
        · -- Universal step: `canonEqVal kinds w t = t`, strictly greater than all `j < t`!
          simp only [RealizeAllDiff, hins]
          intro a ha
          have hct : canonEqVal kinds w t = t := by
            have hk : kinds.getD t false = false := by
              rw [List.getD_eq_getElem?_getD, List.getElem?_map,
                List.getElem?_eq_getElem htq', Option.map_some, Option.getD_some, hqk]; rfl
            simp only [canonEqVal, hk, Bool.false_eq_true, ↓reduceIte]
          have hle_prev : ∀ j < t, canonEqVal kinds w j < t := fun j hj => by
            unfold canonEqVal; split_ifs
            · exact lt_of_le_of_lt (Nat.min_le_right _ _) hj
            · exact hj
          refine ih (t + 1) (by omega) (Function.update ρ t a) fun i hi j hj => ?_
          rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi' | hiEq <;>
            rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj' | hjEq
          · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
            exact hpat i hi' j hj'
          · rw [hjEq, Function.update_of_ne (by omega), Function.update_self, hct]
            have h1 : ρ i ≠ a := (ha i (Finset.mem_range.mpr hi')).symm
            have h2 : canonEqVal kinds w i ≠ t := ne_of_lt (hle_prev i hi')
            exact iff_of_false h1 h2
          · rw [hiEq, Function.update_self, Function.update_of_ne (by omega), hct]
            have h1 : a ≠ ρ j := ha j (Finset.mem_range.mpr hj')
            have h2 : t ≠ canonEqVal kinds w j := ne_of_gt (hle_prev j hj')
            exact iff_of_false h1 h2
          · rw [hiEq, hjEq]; simp
        · -- Existential step: match `canonEqVal kinds w t` against `{0, ..., t - 1}`
          simp only [RealizeAllDiff, hins]
          by_cases hex : ∃ j < t, canonEqVal kinds w j = canonEqVal kinds w t
          · obtain ⟨j₀, hj₀, hcj₀⟩ := hex
            refine ⟨ρ j₀, ih (t + 1) (by omega) (Function.update ρ t (ρ j₀)) fun i hi j hj => ?_⟩
            rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi' | hiEq <;>
              rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj' | hjEq
            · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
              exact hpat i hi' j hj'
            · subst hjEq
              rw [Function.update_of_ne (by omega), Function.update_self, ← hcj₀]
              exact hpat i hi' j₀ hj₀
            · subst hiEq
              rw [Function.update_self, Function.update_of_ne (by omega), ← hcj₀]
              exact hpat j₀ hj₀ j hj'
            · subst hiEq hjEq; simp
          · push Not at hex
            obtain ⟨a, ha⟩ := Infinite.exists_notMem_finset ((Finset.range t).image ρ)
            have haf : ∀ j < t, a ≠ ρ j := fun j hj heq =>
              ha (Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr hj, heq.symm⟩)
            refine ⟨a, ih (t + 1) (by omega) (Function.update ρ t a) fun i hi j hj => ?_⟩
            rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi' | hiEq <;>
              rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj' | hjEq
            · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
              exact hpat i hi' j hj'
            · subst hjEq
              rw [Function.update_of_ne (by omega), Function.update_self]
              exact iff_of_false (haf i hi').symm (hex i hi')
            · subst hiEq
              rw [Function.update_self, Function.update_of_ne (by omega)]
              exact iff_of_false (haf j hj') (hex j hj').symm
            · subst hiEq hjEq; simp
    change s.Models ℚ
    rw [models_prenex_iff (B := ℚ) s, ← hOpt (prenexPrefix s) (prenexMatrix s) (closed_prenex s)]
    intro ρ
    simpa only [List.drop_zero, Finset.range_zero] using
      hwalk q 0 (Nat.zero_add q) ρ fun _ hi => absurd hi (Nat.not_lt_zero _)
  · -- Completeness + quadratic witness length bound
    let kinds := (prenexKinds s).map qkindToBool
    let q := (prenexKinds s).length
    have hmod_ad : ModelsAllDiff ℚ (prenexPrefix s) (prenexMatrix s) :=
      (hOpt (prenexPrefix s) (prenexMatrix s) (closed_prenex s)).mpr
        ((models_prenex_iff (B := ℚ) s).mp hs)
    -- Extract a concrete winning play `ρ : ℕ → ℚ` and witness list `w : List ℕ` of length `q`
    have hextract : ∀ (t : ℕ), t ≤ q →
        ∃ (ρ : ℕ → ℚ) (w : List ℕ),
          w.length = t ∧ (∀ x ∈ w, x ≤ t) ∧
          (∀ i < t, ∀ j < t, ρ i = ρ j ↔ canonEqVal kinds w i = canonEqVal kinds w j) ∧
          RealizeAllDiff ℚ ((prenexPrefix s).drop t) (Finset.range t) (prenexMatrix s) ρ := by
      intro t
      induction t with
      | zero =>
        intro _
        exact ⟨fun _ => 0, [], rfl, fun _ h => by simp at h,
          fun _ hi => absurd hi (Nat.not_lt_zero _),
          by simpa only [List.drop_zero, Finset.range_zero] using hmod_ad (fun _ => 0)⟩
      | succ t ih =>
        intro ht
        obtain ⟨ρ, w, hwlen, hwb, hpat, hreal⟩ := ih (Nat.le_of_succ_le ht)
        have htq' : t < (prenexKinds s).length := by omega
        have htlt : t < (prenexPrefix s).length := by simpa using htq'
        have hdrop : (prenexPrefix s).drop t =
            (prenexPrefix s)[t]'htlt :: (prenexPrefix s).drop (t + 1) :=
          List.drop_eq_getElem_cons htlt
        have hget : (prenexPrefix s)[t]'htlt = ((prenexKinds s)[t]'htq', t) := by
          simp
        have hins : insert t (Finset.range t) = Finset.range (t + 1) := by
          ext z; simp only [Finset.mem_insert, Finset.mem_range]; omega
        rw [hdrop, hget] at hreal
        have hcanon_prev : ∀ (c : ℕ) (j : ℕ), j < t →
            canonEqVal kinds (w ++ [c]) j = canonEqVal kinds w j := fun c j hj => by
          unfold canonEqVal
          have hgw : (w ++ [c]).getD j 0 = w.getD j 0 := by
            rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
              List.getElem?_append_left (by omega)]
          rw [hgw]
        cases hqk : (prenexKinds s)[t]'htq'
        · -- Universal: pick any fresh rational `a`, append `0` to `w` (`canonEqVal` gives `t`)
          rw [hqk] at hreal
          simp only [RealizeAllDiff, hins] at hreal
          obtain ⟨a, ha⟩ := Infinite.exists_notMem_finset ((Finset.range t).image ρ)
          have haf : ∀ v ∈ Finset.range t, a ≠ ρ v := fun v hv heq =>
            ha (Finset.mem_image.mpr ⟨v, hv, heq.symm⟩)
          refine ⟨Function.update ρ t a, w ++ [0], by simp [hwlen], ?_, ?_, hreal a haf⟩
          · intro x hx
            rw [List.mem_append, List.mem_singleton] at hx
            rcases hx with hx | rfl
            · exact (hwb x hx).trans (Nat.le_succ t)
            · exact Nat.zero_le _
          · have hct : canonEqVal kinds (w ++ [0]) t = t := by
              have hk : kinds.getD t false = false := by
                rw [List.getD_eq_getElem?_getD, List.getElem?_map,
                  List.getElem?_eq_getElem htq', Option.map_some, Option.getD_some, hqk]; rfl
              simp only [canonEqVal, hk, Bool.false_eq_true, ↓reduceIte]
            have hle_prev : ∀ j < t, canonEqVal kinds (w ++ [0]) j < t := fun j hj => by
              rw [hcanon_prev 0 j hj]; unfold canonEqVal; split_ifs
              · exact lt_of_le_of_lt (Nat.min_le_right _ _) hj
              · exact hj
            intro i hi j hj
            rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi' | hiEq <;>
              rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj' | hjEq
            · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
                hcanon_prev 0 i hi', hcanon_prev 0 j hj']
              exact hpat i hi' j hj'
            · subst hjEq
              rw [Function.update_of_ne (by omega), Function.update_self, hct]
              exact iff_of_false (haf i (Finset.mem_range.mpr hi')).symm (ne_of_lt (hle_prev i hi'))
            · subst hiEq
              rw [Function.update_self, Function.update_of_ne (by omega), hct]
              exact iff_of_false (haf j (Finset.mem_range.mpr hj')) (ne_of_gt (hle_prev j hj'))
            · subst hiEq hjEq; simp
        · -- Existential: pick winning `a`, record either matching earlier `canonEqVal` or `t`
          rw [hqk] at hreal
          simp only [RealizeAllDiff, hins] at hreal
          obtain ⟨a, ha⟩ := hreal
          have hkt : kinds.getD t false = true := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_map,
              List.getElem?_eq_getElem htq', Option.map_some, Option.getD_some, hqk]; rfl
          by_cases hex : ∃ j < t, ρ j = a
          · obtain ⟨j₀, hj₀, hρj₀⟩ := hex
            let c := canonEqVal kinds w j₀
            have hc_lt : c < t := by
              dsimp only [c]; unfold canonEqVal; split_ifs
              · exact lt_of_le_of_lt (Nat.min_le_right _ _) hj₀
              · exact hj₀
            have hct : canonEqVal kinds (w ++ [c]) t = c := by
              have hgw : (w ++ [c]).getD t 0 = c := by
                rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega),
                  hwlen, Nat.sub_self]; rfl
              simp only [canonEqVal, hkt, hgw, ↓reduceIte, Nat.min_eq_left (le_of_lt hc_lt)]
            refine ⟨Function.update ρ t a, w ++ [c], by simp [hwlen], ?_, ?_, ha⟩
            · intro x hx
              rw [List.mem_append, List.mem_singleton] at hx
              rcases hx with hx | rfl
              · exact (hwb x hx).trans (Nat.le_succ t)
              · omega
            · intro i hi j hj
              rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi' | hiEq <;>
                rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj' | hjEq
              · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
                  hcanon_prev c i hi', hcanon_prev c j hj']
                exact hpat i hi' j hj'
              · subst hjEq
                rw [Function.update_of_ne (by omega), Function.update_self, hct,
                  hcanon_prev c i hi', ← hρj₀]
                exact hpat i hi' j₀ hj₀
              · subst hiEq
                rw [Function.update_self, Function.update_of_ne (by omega), hct,
                  hcanon_prev c j hj', ← hρj₀]
                exact hpat j₀ hj₀ j hj'
              · subst hiEq hjEq; simp
          · push Not at hex
            have hct : canonEqVal kinds (w ++ [t]) t = t := by
              have hgw : (w ++ [t]).getD t 0 = t := by
                rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega),
                  hwlen, Nat.sub_self]; rfl
              simp only [canonEqVal, hkt, hgw, ↓reduceIte, min_self]
            have hle_prev : ∀ j < t, canonEqVal kinds (w ++ [t]) j < t := fun j hj => by
              rw [hcanon_prev t j hj]; unfold canonEqVal; split_ifs
              · exact lt_of_le_of_lt (Nat.min_le_right _ _) hj
              · exact hj
            refine ⟨Function.update ρ t a, w ++ [t], by simp [hwlen], ?_, ?_, ha⟩
            · intro x hx
              rw [List.mem_append, List.mem_singleton] at hx
              rcases hx with hx | rfl
              · exact (hwb x hx).trans (Nat.le_succ t)
              · omega
            · intro i hi j hj
              rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi' | hiEq <;>
                rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj' | hjEq
              · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
                  hcanon_prev t i hi', hcanon_prev t j hj']
                exact hpat i hi' j hj'
              · subst hjEq
                rw [Function.update_of_ne (by omega), Function.update_self, hct]
                exact iff_of_false (hex i hi') (ne_of_lt (hle_prev i hi'))
              · subst hiEq
                rw [Function.update_self, Function.update_of_ne (by omega), hct]
                exact iff_of_false (hex j hj').symm (ne_of_gt (hle_prev j hj'))
              · subst hiEq hjEq; simp
    obtain ⟨ρ, w, hwlen, hwb, hpat, hreal⟩ := hextract q le_rfl
    have hdrop : (prenexPrefix s).drop q = [] := by
      rw [List.drop_eq_nil_iff]; simp [q]
    rw [hdrop, RealizeAllDiff] at hreal
    obtain ⟨σ, hσ⟩ := exists_perm_rat_map_tuple
      (fun i : Fin q => ρ i.1) (fun i : Fin q => (canonEqVal kinds w i.1 : ℚ)) fun i j => by
      rw [Nat.cast_inj, hpat i.1 i.2 j.1 j.2]
    have hmat_canon : (prenexMatrix s).Realize ℚ (fun i => (canonEqVal kinds w i : ℚ)) := by
      have hcomp := (realize_comp_of_rel_inv σ (fun r t => hperm r σ t) (prenexMatrix s) ρ).mpr
        hreal
      refine ((prenexMatrix s).realize_congr fun z hz => ?_).mp hcomp
      have hzq : z < q := prenexMatrix_freeVars_lt s z hz
      simpa using hσ ⟨z, hzq⟩
    refine ⟨w, ?_, ?_⟩
    · rw [show check (s, w) = (prenexMatrix s).evalQF v (evalAtomEq v (kinds, w)) from
        evalQFTokens_tokens v _ (prenexMatrix_isQF s)]
      exact (PEFFormula.evalQF_eq_true_iff v (evalAtomEq v (kinds, w))
        (fun r args => evalAtomEq_eq_true_iff v hEq kinds w r args) (prenexMatrix_isQF s)).mpr
        hmat_canon
    · -- Quadratic length bound `(encList encNat w).length ≤ 3 * (N + 1) ^ 2`
      set N := (encPEFSentence v s).length
      have hqN : q ≤ N := (prenexKinds_length_le s).trans (size_le_encPEFSentence v s)
      have hlen_elem : ∀ x ∈ w, (encNat x).length ≤ N + 1 := fun x hx => by
        have hxq : x ≤ N := (hwb x hx).trans hqN
        exact (length_encNat_le_log2 hxq).trans (Nat.add_le_add_right (Nat.log2_le_self N) 1)
      have hlist : ∀ (l : List ℕ), (∀ x ∈ l, (encNat x).length ≤ N + 1) →
          (encList encNat l).length ≤ (2 * (N + 1) + 1) * l.length := by
        intro l
        induction l with
        | nil => intro _; simp [encList_nil]
        | cons a l ih =>
          intro hall
          have ha := hall a List.mem_cons_self
          have hl := ih fun x hx => hall x (List.mem_cons_of_mem _ hx)
          rw [encList_cons, List.length_append, length_frame, List.length_cons]
          nlinarith
      have h1 := hlist w hlen_elem
      rw [hwlen] at h1
      simp only [p, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
        Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
      nlinarith

/-- **Corollary `cor:equality-NP`** (`main.tex:412-415`): for any equality language `B`, either
`∨` does not break on `B` and `MC(B) ∈ NP`, or `MC(B)` is `coNP`-hard. -/
theorem equality_not_breaksOr_NP_or_coNPHard {L : Language.{0, 0}} [L.IsRelational]
    (v : Vocabulary L) [L.Structure ℚ] (hEq : IsEqualityLanguage L) :
    (¬ BreaksOr L ℚ ∧ MC L ℚ ∈ NP (encPEFSentence v)) ∨
    coNPHard (encPEFSentence v) (MC L ℚ) := by
  by_cases hOr : BreaksOr L ℚ
  · exact Or.inr (coNPHard_MC_of_breaksOr v hOr)
  · exact Or.inl ⟨hOr, mem_NP_MC_of_isEqualityLanguage_allDiffOptimal v hEq
      ((allDiffOptimal_iff_not_breaksOr hEq).mpr hOr)⟩

/-- **Equality Tetrachotomy Theorem** (`main.tex:417-424`, 4-way classification by `∧`/`∨`):
for every equality language `B` over a finite relational vocabulary `v`:
* neither breaks: `MC(B) ∈ L`;
* only `∧` breaks: `MC(B)` is `NP`-complete;
* only `∨` breaks: `MC(B)` is `coNP`-complete;
* both break: `MC(B)` is `PSPACE`-complete. -/
theorem equality_tetrachotomy {L : Language.{0, 0}} [L.IsRelational] (v : Vocabulary L)
    [S : L.Structure ℚ] (hEq : IsEqualityLanguage L) :
    (¬ BreaksAnd L ℚ ∧ ¬ BreaksOr L ℚ → MC L ℚ ∈ Cslib.Complexity.L (encPEFSentence v)) ∧
    (BreaksAnd L ℚ ∧ ¬ BreaksOr L ℚ → NPComplete (encPEFSentence v) (MC L ℚ)) ∧
    (¬ BreaksAnd L ℚ ∧ BreaksOr L ℚ → coNPComplete (encPEFSentence v) (MC L ℚ)) ∧
    (BreaksAnd L ℚ ∧ BreaksOr L ℚ → PSPACEComplete (encPEFSentence v) (MC L ℚ)) := by
  refine ⟨fun ⟨hAnd, hOr⟩ => mem_L_MC_of_not_breaksAnd_not_breaksOr v hAnd hOr,
    fun ⟨hAnd, hOr⟩ =>
      ⟨mem_NP_MC_of_isEqualityLanguage_allDiffOptimal v hEq
        ((allDiffOptimal_iff_not_breaksOr hEq).mpr hOr), npHard_MC_of_breaksAnd v hAnd⟩,
    fun ⟨hAnd, hOr⟩ => ?_,
    fun ⟨hAnd, hOr⟩ =>
      ⟨mem_PSPACE_MC_of_isEqualityLanguage v hEq, pspaceHard_MC_of_breaksAnd_breaksOr v hAnd hOr⟩⟩
  · have hDualEq : @IsEqualityLanguage L (@dualStructure L _ ℚ S) := isEqualityLanguage_dual hEq
    have hDualOr : ¬ @BreaksOr L ℚ (@dualStructure L _ ℚ S) := by rwa [breaksOr_dual_iff]
    have hDualNP : @MC L ℚ (@dualStructure L _ ℚ S) ∈ NP (encPEFSentence v) :=
      @mem_NP_MC_of_isEqualityLanguage_allDiffOptimal L v (@dualStructure L _ ℚ S) hDualEq
        ((@allDiffOptimal_iff_not_breaksOr L (@dualStructure L _ ℚ S) hDualEq).mpr hDualOr)
    have hco : MC L ℚ ∈ coNP (encPEFSentence v) := by
      have h := (@mem_NP_MC_iff_mem_coNP_dual L _ v ℚ _ (@dualStructure L _ ℚ S)).mp hDualNP
      rwa [dualStructure_dualStructure] at h
    exact ⟨hco, coNPHard_MC_of_breaksOr v hOr⟩

/-- **Equality Tetrachotomy Theorem** (`main.tex:417-419`, disjunctive form): for every equality
language `B`, `MC(B)` is in `L`, `NP`-complete, `coNP`-complete, or `PSPACE`-complete. -/
theorem equality_tetrachotomy_or {L : Language.{0, 0}} [L.IsRelational] (v : Vocabulary L)
    [L.Structure ℚ] (hEq : IsEqualityLanguage L) :
    MC L ℚ ∈ Cslib.Complexity.L (encPEFSentence v) ∨
    NPComplete (encPEFSentence v) (MC L ℚ) ∨
    coNPComplete (encPEFSentence v) (MC L ℚ) ∨
    PSPACEComplete (encPEFSentence v) (MC L ℚ) := by
  obtain ⟨h1, h2, h3, h4⟩ := equality_tetrachotomy v hEq
  by_cases hAnd : BreaksAnd L ℚ <;> by_cases hOr : BreaksOr L ℚ
  · exact Or.inr (Or.inr (Or.inr (h4 ⟨hAnd, hOr⟩)))
  · exact Or.inr (Or.inl (h2 ⟨hAnd, hOr⟩))
  · exact Or.inr (Or.inr (Or.inl (h3 ⟨hAnd, hOr⟩)))
  · exact Or.inl (h1 ⟨hAnd, hOr⟩)

end EqualityLanguages

end Papers.arxiv_2408_13840
