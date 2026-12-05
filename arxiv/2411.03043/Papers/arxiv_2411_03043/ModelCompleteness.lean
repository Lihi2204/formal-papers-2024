module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Konstantin Kovalyov, "Axiomatization of Büchi arithmetic", arXiv:2411.03043,
https://arxiv.org/abs/2411.03043. Original paper copyright (c) 2024 the author, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied. See
Papers/arxiv-2411.03043/README.md. -/

public import PaperLib.ModelTheory.Buchi.Language
public import Papers.arxiv_2411_03043.Defs

import TauCeti.ModelTheory.ModelExistence.OmittingTypes

/-!
# Model-Theoretic Completeness of Kovalyov's Axiomatization $\mathsf{T_{BA}}_p$

This module formalizes the model-theoretic proof of completeness for Kovalyov's axiomatization
`buchiAxioms p` ($\mathsf{T_{BA}}_p$) of base-$p$ Büchi arithmetic (`2 ≤ p`): every sentence
realized in the standard structure `(ℕ, buchiStructureNat p)` is entailed by `buchiAxioms p`.
Soundness `(ℕ, buchiStructureNat p) ⊨ buchiAxioms p` is proved separately from the entailment
and completeness-dichotomy results developed here.

## Main declarations

- `Papers.arxiv_2411_03043.nonstandardType`, `nonstandardType_def`,
  `mem_nonstandardType_iff`, `realize_nonstandardType_iff`, `omits_nonstandardType_at_iff`:
  the partial `1`-type `{ x ≠ \underline{n} | n : ℕ }` omitting all standard numerals.
- `buchiNumeral_succ_eq`, `buchiAdd_buchiNumeral`, `buchiNsmul_buchiNumeral`,
  `buchiNumeral_injective`, `buchiVp_buchiNumeral`, `exists_buchiAdd_eq_buchiNumeral_iff`:
  numeral arithmetic, valuation evaluation, and bounded-order characterization in any model of
  `buchiAxioms p`.
- `not_isIsolatedType_nonstandardType_buchiAxioms`, `exists_countable_model_omitting_insert`:
  non-isolation of `nonstandardType` over `buchiAxioms p` via `(Bound_φ)`, and countable model
  existence preserving non-isolation upon inserting a consistent sentence.
- `equivNatOfOmitsNonstandardType`: any model of `buchiAxioms p` (`2 ≤ p`) omitting
  `nonstandardType` is isomorphic as a `Language.buchi`-structure to `(ℕ, buchiStructureNat p)`.
- `buchiAxioms_entails_of_realize_nat`, `buchiAxioms_entails_buchiTheory`,
  `buchiAxioms_isComplete_modelTheoretic`: model-theoretic entailment of `buchiTheory p` and
  completeness dichotomy for `buchiAxioms p` (`2 ≤ p`).
- Sanity checks: `buchiStructureNat_omits_nonstandardType`,
  `buchiAxioms_entails_four_vp_four_witness`.

## Source correspondence

- `main.tex` (`arXiv:2411.03043`):
  - Section 3 (`\label{lemma_about_types}`, lines 222–232):
    `FirstOrder.Language.Theory.not_isIsolatedType_insert` in
    `PaperLib/ModelTheory/Buchi/Language.lean` (strictly generalizes the source lemma by
    omitting the unused consistency and language-countability hypotheses), combined with
    omitting types in `exists_countable_model_omitting_insert`.
  - Section 2 (`\label{theorem_completeness}`, lines 211–213) and Section 3 (lines 234–242):
    `nonstandardType`, `not_isIsolatedType_nonstandardType_buchiAxioms`,
    `equivNatOfOmitsNonstandardType`, `buchiAxioms_entails_of_realize_nat`,
    `buchiAxioms_entails_buchiTheory`, and `buchiAxioms_isComplete_modelTheoretic`.
-/

@[expose] public section

namespace Papers.arxiv_2411_03043

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure
open FirstOrder.Language.BoundedFormula FirstOrder.Buchi

/-! ### 1. The Nonstandard Partial 1-Type `nonstandardType` -/

/-- The partial `1`-type `{ x ≠ \underline{n} | n : ℕ }` over `Language.buchi`, satisfied
precisely by elements distinct from every standard numeral. -/
def nonstandardType : Set (Language.buchi.BoundedFormula Empty 1) :=
  Set.range fun n : ℕ ↦
    ∼((&0 : Language.buchi.Term (Empty ⊕ Fin 1)) =' (n : Language.buchi.Term _))

/-- Definitional equation unfolding `nonstandardType`. -/
theorem nonstandardType_def :
    nonstandardType =
      Set.range fun n : ℕ ↦
        ∼((&0 : Language.buchi.Term (Empty ⊕ Fin 1)) =' (n : Language.buchi.Term _)) := rfl

@[simp, grind =]
theorem mem_nonstandardType_iff {φ : Language.buchi.BoundedFormula Empty 1} :
    φ ∈ nonstandardType ↔
      ∃ n : ℕ,
        ∼((&0 : Language.buchi.Term (Empty ⊕ Fin 1)) =' (n : Language.buchi.Term _)) = φ :=
  Iff.rfl

private lemma realize_nonstandardAtom {M : Type*} [Language.buchi.Structure M]
    (n : ℕ) (x : M) :
    (∼((&0 : Language.buchi.Term (Empty ⊕ Fin 1)) =' (n : Language.buchi.Term _))).Realize
      Empty.elim ![x] ↔ x ≠ buchiNumeral M n := by
  simp [realize_natCast]

/-- Realization of every formula in `nonstandardType` at `x : M` means `x` differs from every
standard numeral `buchiNumeral M n`. -/
theorem realize_nonstandardType_iff {M : Type*} [Language.buchi.Structure M] (x : M) :
    (∀ ψ ∈ nonstandardType, ψ.Realize Empty.elim ![x]) ↔ ∀ n : ℕ, x ≠ buchiNumeral M n := by
  simp only [mem_nonstandardType_iff, forall_exists_index, forall_apply_eq_imp_iff,
    realize_nonstandardAtom]

/-- Omitting `nonstandardType` at `x : M` means `x` equals `buchiNumeral M n` for some `n : ℕ`. -/
theorem omits_nonstandardType_at_iff {M : Type*} [Language.buchi.Structure M] (x : M) :
    (∃ ψ ∈ nonstandardType, ¬ ψ.Realize Empty.elim ![x]) ↔ ∃ n : ℕ, x = buchiNumeral M n := by
  simp only [mem_nonstandardType_iff, exists_exists_eq_and, realize_nonstandardAtom, not_not]

/-! ### 2. Standard Numeral Arithmetic in Arbitrary Models of `buchiAxioms p` -/

section NumeralArithmetic

variable {p : ℕ} {M : Type*} [Language.buchi.Structure M]

/-- In any model of `buchiAxioms p`, `buchiNumeral M (n + 1) = buchiSucc M (buchiNumeral M n)`. -/
theorem buchiNumeral_succ_eq (hM : M ⊨ buchiAxioms p) (n : ℕ) :
    buchiNumeral M (n + 1) = buchiSucc M (buchiNumeral M n) := by
  obtain ⟨_, _, _, hA0, hA1, _⟩ := (models_buchiAxioms_iff M p).mp hM
  rw [realize_axiomA0] at hA0
  rw [realize_axiomA1] at hA1
  rw [buchiNumeral_succ, hA1, hA0]

/-- In any model of `buchiAxioms p`, numeral addition agrees with natural-number addition:
`buchiAdd M (buchiNumeral M m) (buchiNumeral M n) = buchiNumeral M (m + n)`. -/
theorem buchiAdd_buchiNumeral (hM : M ⊨ buchiAxioms p) (m n : ℕ) :
    buchiAdd M (buchiNumeral M m) (buchiNumeral M n) = buchiNumeral M (m + n) := by
  obtain ⟨_, _, _, hA0, hA1, _⟩ := (models_buchiAxioms_iff M p).mp hM
  rw [realize_axiomA0] at hA0
  rw [realize_axiomA1] at hA1
  induction n with
  | zero =>
    rw [buchiNumeral_zero, hA0, Nat.add_zero]
  | succ n ih =>
    rw [buchiNumeral_succ_eq hM n, hA1, ih, ← Nat.add_assoc, ← buchiNumeral_succ_eq hM]

/-- In any model of `buchiAxioms p`, scalar multiplication of a numeral satisfies
`buchiNsmul M k (buchiNumeral M m) = buchiNumeral M (k * m)`. -/
theorem buchiNsmul_buchiNumeral (hM : M ⊨ buchiAxioms p) (k m : ℕ) :
    buchiNsmul M k (buchiNumeral M m) = buchiNumeral M (k * m) := by
  induction k with
  | zero =>
    rw [buchiNsmul_zero, Nat.zero_mul, buchiNumeral_zero]
  | succ k ih =>
    rw [buchiNsmul_succ, ih, buchiAdd_buchiNumeral hM, Nat.add_one_mul]

/-- In any model of `buchiAxioms p`, `buchiNumeral M : ℕ → M` is injective. -/
theorem buchiNumeral_injective (hM : M ⊨ buchiAxioms p) :
    Function.Injective (buchiNumeral M) := by
  obtain ⟨hS0, hS1, _⟩ := (models_buchiAxioms_iff M p).mp hM
  rw [realize_axiomS0] at hS0
  rw [realize_axiomS1] at hS1
  intro m n hmn
  induction m generalizing n with
  | zero =>
    cases n with
    | zero => rfl
    | succ k =>
      rw [buchiNumeral_zero, buchiNumeral_succ_eq hM k] at hmn
      exact False.elim (hS1 (buchiNumeral M k) hmn)
  | succ m ih =>
    cases n with
    | zero =>
      rw [buchiNumeral_zero, buchiNumeral_succ_eq hM m] at hmn
      exact False.elim (hS1 (buchiNumeral M m) hmn.symm)
    | succ k =>
      rw [buchiNumeral_succ_eq hM m, buchiNumeral_succ_eq hM k] at hmn
      exact congrArg Nat.succ (ih (hS0 _ _ hmn))

/-- In any model of `buchiAxioms p` with `2 ≤ p`, valuation `buchiVp M` agrees with `Nat.powVal p`
on all standard numerals: `buchiVp M (buchiNumeral M n) = buchiNumeral M (Nat.powVal p n)`. -/
theorem buchiVp_buchiNumeral (hp : 2 ≤ p) (hM : M ⊨ buchiAxioms p) (n : ℕ) :
    buchiVp M (buchiNumeral M n) = buchiNumeral M (Nat.powVal p n) := by
  obtain ⟨_, _, _, _, _, hV0, hV1, hV2, hV3, _⟩ := (models_buchiAxioms_iff M p).mp hM
  rw [realize_axiomV0] at hV0
  rw [realize_axiomV1] at hV1
  rw [realize_axiomV2] at hV2
  rw [realize_axiomV3] at hV3
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases n with _ | _ | k
    · rw [buchiNumeral_zero, Nat.powVal_zero, buchiNumeral_zero, hV0]
    · rw [buchiNumeral_succ_eq hM 0, buchiNumeral_zero, Nat.powVal_one,
        buchiNumeral_succ_eq hM 0, buchiNumeral_zero, hV1]
    · set m := k + 2
      have hm_pos : 0 < m := by omega
      have hp_pos : 0 < p := by omega
      have hp_gt1 : 1 < p := by omega
      by_cases hdvd : p ∣ m
      · have hlt : m / p < m := Nat.div_lt_self hm_pos hp_gt1
        have hmul : p * (m / p) = m := Nat.mul_div_cancel' hdvd
        conv_lhs => rw [← hmul, ← buchiNsmul_buchiNumeral hM]
        rw [hV2, ih (m / p) hlt, buchiNsmul_buchiNumeral hM, ← Nat.powVal_mul_left hp, hmul]
      · have hr_lt : m % p < p := Nat.mod_lt m hp_pos
        have hr_pos : 0 < m % p := Nat.pos_of_ne_zero fun hr0 ↦
          hdvd (Nat.dvd_of_mod_eq_zero hr0)
        have hdecomp : p * (m / p) + m % p = m := Nat.div_add_mod m p
        conv_lhs =>
          rw [← hdecomp, ← buchiAdd_buchiNumeral hM, ← buchiNsmul_buchiNumeral hM]
        rw [hV3 (buchiNumeral M (m / p)) (m % p) hr_pos hr_lt,
          Nat.powVal_eq_one_of_not_dvd hdvd, ← buchiNumeral_zero, ← buchiNumeral_succ_eq hM]

/-- Characterization of the bounded-order formula `x ≤ \underline{n}` in any model `M` of
`buchiAxioms p`: `(∃ z, buchiAdd M x z = buchiNumeral M n) ↔ ∃ k ≤ n, x = buchiNumeral M k`. -/
theorem exists_buchiAdd_eq_buchiNumeral_iff (hM : M ⊨ buchiAxioms p) (n : ℕ) (x : M) :
    (∃ z : M, buchiAdd M x z = buchiNumeral M n) ↔ ∃ k ≤ n, x = buchiNumeral M k := by
  obtain ⟨hS0, hS1, hS2, hA0, hA1, _⟩ := (models_buchiAxioms_iff M p).mp hM
  rw [realize_axiomS0] at hS0
  rw [realize_axiomS1] at hS1
  rw [realize_axiomS2] at hS2
  rw [realize_axiomA0] at hA0
  rw [realize_axiomA1] at hA1
  constructor
  · intro ⟨z, hz⟩
    induction n generalizing x z with
    | zero =>
      rw [buchiNumeral_zero] at hz
      rcases hS2 z with rfl | ⟨y, rfl⟩
      · rw [hA0] at hz
        exact ⟨0, le_rfl, hz⟩
      · rw [hA1] at hz
        exact False.elim (hS1 (buchiAdd M x y) hz.symm)
    | succ n ih =>
      rcases hS2 z with rfl | ⟨y, rfl⟩
      · rw [hA0] at hz
        exact ⟨n + 1, le_rfl, hz⟩
      · rw [hA1, buchiNumeral_succ_eq hM n] at hz
        obtain ⟨k, hk, hxk⟩ := ih x y (hS0 _ _ hz)
        exact ⟨k, Nat.le_succ_of_le hk, hxk⟩
  · rintro ⟨k, hk, rfl⟩
    refine ⟨buchiNumeral M (n - k), ?_⟩
    rw [buchiAdd_buchiNumeral hM, Nat.add_sub_of_le hk]

end NumeralArithmetic

/-! ### 3. Non-Isolation of `nonstandardType` and Standard-Model Isomorphism -/

private lemma fin_one_eq_single {α : Type*} (xs : Fin 1 → α) : ![xs 0] = xs := by
  ext i
  rw [Subsingleton.elim i 0]
  rfl

/-- `nonstandardType` is not isolated over `buchiAxioms p`, because any formula `φ` consistent
with `buchiAxioms p` has a numeral witness `k ≤ boundNum p φ` by `(Bound_φ)`. -/
theorem not_isIsolatedType_nonstandardType_buchiAxioms (p : ℕ) :
    ¬ (buchiAxioms p).IsIsolatedType nonstandardType := by
  rw [Theory.isIsolatedType_iff]
  rintro ⟨φ, hsat, hent⟩
  obtain ⟨M⟩ := hsat
  obtain ⟨hM_exs, hM_ax⟩ := Theory.model_insert_iff.mp M.is_model
  rw [Sentence.Realize, BoundedFormula.realize_exs] at hM_exs
  obtain ⟨xs, hxs⟩ := hM_exs
  have hEmpty : (default : Empty → M) = Empty.elim := Subsingleton.elim _ _
  rw [hEmpty, ← fin_one_eq_single xs] at hxs
  have hbound : M ⊨ axiomBound p φ := hM_ax.realize_of_mem _ (axiomBound_mem_buchiAxioms p φ)
  rw [realize_axiomBound] at hbound
  obtain ⟨x, hle, hxφ⟩ := hbound ⟨xs 0, hxs⟩
  obtain ⟨k, _, rfl⟩ := (exists_buchiAdd_eq_buchiNumeral_iff hM_ax (boundNum p φ) x).mp hle
  let θ : Language.buchi.BoundedFormula Empty 1 :=
    ∼((&0 : Language.buchi.Term (Empty ⊕ Fin 1)) =' (k : Language.buchi.Term _))
  have hent_θ : M ⊨ (φ.imp θ).alls :=
    @Theory.ModelsBoundedFormula.realize_sentence Language.buchi (buchiAxioms p)
      (φ.imp θ).alls (hent θ (mem_nonstandardType_iff.mpr ⟨k, rfl⟩)) M _ hM_ax inferInstance
  rw [Sentence.Realize, BoundedFormula.realize_alls, hEmpty] at hent_θ
  have hnot := BoundedFormula.realize_imp.mp (hent_θ ![buchiNumeral M k]) hxφ
  exact ((realize_nonstandardAtom k (buchiNumeral M k)).mp hnot) rfl

/-- If a partial `n`-type `p` is non-isolated over `T` and `insert ψ T` is satisfiable in a
language with countably many symbols, then `insert ψ T` has a countable nonempty model omitting
`p`. -/
theorem exists_countable_model_omitting_insert {L : Language.{0, 0}}
    [Countable (Σ l, L.Functions l)] [Countable (Σ l, L.Relations l)]
    {T : L.Theory} {n : ℕ} {p : Set (L.BoundedFormula Empty n)} (ψ : L.Sentence)
    (hp : ¬ T.IsIsolatedType p) (hsat : (insert ψ T).IsSatisfiable) :
    ∃ (M : Type) (_ : L.Structure M), Countable M ∧ Nonempty M ∧ M ⊨ insert ψ T ∧
      ∀ a : Fin n → M, ∃ θ ∈ p, ¬ θ.Realize Empty.elim a := by
  have hnp : ¬ (insert ψ T).IsIsolatedType p := Theory.not_isIsolatedType_insert ψ hp
  obtain ⟨M, instM, hMc, hMne, hMmod, homit⟩ :=
    Theory.exists_countable_model_omitting.{0, 0, 0} hsat
      (fun _ : Unit ↦ p) (fun _ ↦ by simpa [Theory.isIsolatedType_iff] using hnp)
  exact ⟨M, instM, hMc, hMne, hMmod, fun a ↦ homit () a⟩

/-- Any model `M` of `buchiAxioms p` (`2 ≤ p`) omitting `nonstandardType` is isomorphic as a
`Language.buchi`-structure to the standard model `(ℕ, buchiStructureNat p)`. -/
theorem equivNatOfOmitsNonstandardType {p : ℕ} (hp : 2 ≤ p) (M : Type*)
    [instM : Language.buchi.Structure M] (hM : M ⊨ buchiAxioms p)
    (homit : ∀ x : M, ∃ ψ ∈ nonstandardType, ¬ ψ.Realize Empty.elim ![x]) :
    Nonempty (@Language.Equiv Language.buchi M ℕ instM (buchiStructureNat p)) := by
  have hbij : Function.Bijective (buchiNumeral M) := by
    refine ⟨buchiNumeral_injective hM, fun x ↦ ?_⟩
    obtain ⟨n, hn⟩ := (omits_nonstandardType_at_iff x).mp (homit x)
    exact ⟨n, hn.symm⟩
  let e : @Language.Equiv Language.buchi ℕ M (buchiStructureNat p) instM :=
    @Language.Equiv.mk Language.buchi ℕ M (buchiStructureNat p) instM
      (_root_.Equiv.ofBijective (buchiNumeral M) hbij)
      (by
        intro l f x
        simp only [Equiv.toFun_as_coe, Equiv.coe_ofBijective]
        cases f with
        | zero =>
          rw [@funMap_zero ℕ (buchiStructureNat p), buchiZero_buchiStructureNat,
            @funMap_zero M, buchiNumeral_zero]
        | succ =>
          rw [@funMap_succ ℕ (buchiStructureNat p), buchiSucc_buchiStructureNat,
            @funMap_succ M]
          exact buchiNumeral_succ_eq hM (x 0)
        | add =>
          rw [@funMap_add ℕ (buchiStructureNat p), buchiAdd_buchiStructureNat,
            @funMap_add M]
          exact (buchiAdd_buchiNumeral hM (x 0) (x 1)).symm
        | vp =>
          rw [@funMap_vp ℕ (buchiStructureNat p), buchiVp_buchiStructureNat,
            @funMap_vp M]
          exact (buchiVp_buchiNumeral hp hM (x 0)).symm)
      (fun {_} r _ ↦ r.elim)
  exact ⟨@Language.Equiv.symm Language.buchi ℕ M (buchiStructureNat p) instM e⟩

/-! ### 4. Model-Theoretic Proof of Completeness -/

/-- For `2 ≤ p`, every `Language.buchi`-sentence true in `(ℕ, buchiStructureNat p)` is entailed
by Kovalyov's axiomatization `buchiAxioms p`. -/
theorem buchiAxioms_entails_of_realize_nat {p : ℕ} (hp : 2 ≤ p) {ψ : Language.buchi.Sentence}
    (hψ : @Sentence.Realize Language.buchi ℕ (buchiStructureNat p) ψ) :
    buchiAxioms p ⊨ᵇ ψ := by
  by_contra hnot
  have hsat : (insert (∼ψ) (buchiAxioms p)).IsSatisfiable := by
    have hsat' := (Theory.models_iff_not_satisfiable (T := buchiAxioms p) ψ).not.mp hnot
    rw [not_not, Set.union_singleton] at hsat'
    exact hsat'
  obtain ⟨M, instM, _, _, hMmod, homit⟩ :=
    exists_countable_model_omitting_insert (∼ψ)
      (not_isIsolatedType_nonstandardType_buchiAxioms p) hsat
  obtain ⟨hM_notψ, hM_ax⟩ := Theory.model_insert_iff.mp hMmod
  obtain ⟨e⟩ := equivNatOfOmitsNonstandardType hp M hM_ax (fun x ↦ homit ![x])
  have hM_ψ : M ⊨ ψ :=
    (@StrongHomClass.realize_sentence Language.buchi M ℕ instM (buchiStructureNat p)
      _ _ _ e ψ).mpr hψ
  exact (Sentence.realize_not M).mp hM_notψ hM_ψ

/-- For `2 ≤ p`, `buchiAxioms p` entails every sentence in `buchiTheory p`. -/
theorem buchiAxioms_entails_buchiTheory {p : ℕ} (hp : 2 ≤ p) :
    ∀ σ ∈ buchiTheory p, buchiAxioms p ⊨ᵇ σ := fun _ hσ ↦
  buchiAxioms_entails_of_realize_nat hp ((mem_buchiTheory_iff p _).mp hσ)

/-- Model-theoretic completeness dichotomy for `buchiAxioms p` (`2 ≤ p`): every sentence or its
negation is semantically entailed by `buchiAxioms p`. -/
theorem buchiAxioms_isComplete_modelTheoretic {p : ℕ} (hp : 2 ≤ p) :
    ∀ σ : Language.buchi.Sentence, (buchiAxioms p ⊨ᵇ σ) ∨ (buchiAxioms p ⊨ᵇ ∼σ) := by
  intro σ
  by_cases hσ : @Sentence.Realize Language.buchi ℕ (buchiStructureNat p) σ
  · exact Or.inl (buchiAxioms_entails_of_realize_nat hp hσ)
  · exact Or.inr (buchiAxioms_entails_of_realize_nat hp
      ((@Sentence.realize_not Language.buchi ℕ (buchiStructureNat p) σ).mpr hσ))

/-! ### 5. Sanity Checks -/

/-- Positive benchmark: the standard structure `(ℕ, buchiStructureNat p)` omits
`nonstandardType`. -/
theorem buchiStructureNat_omits_nonstandardType (p : ℕ) :
    ∀ x : ℕ, ∃ ψ ∈ nonstandardType,
      ¬ @BoundedFormula.Realize Language.buchi ℕ (buchiStructureNat p) Empty 1
          ψ Empty.elim ![x] :=
  fun x ↦ ⟨∼((&0 : Language.buchi.Term (Empty ⊕ Fin 1)) =' (x : Language.buchi.Term _)),
    mem_nonstandardType_iff.mpr ⟨x, rfl⟩, by
      simp only [BoundedFormula.realize_not, BoundedFormula.realize_bdEqual, Function.comp_apply,
        Term.realize_var, Sum.elim_inr, Matrix.cons_val_zero, realize_natCast_buchiStructureNat,
        not_not]⟩

/-- Concrete witness: `buchiAxioms 2` entails `V_2(4) = 4`. -/
theorem buchiAxioms_entails_four_vp_four_witness :
    buchiAxioms 2 ⊨ᵇ ((vpTerm (4 : Language.buchi.Term _) =' 4) : Language.buchi.Sentence) := by
  apply buchiAxioms_entails_of_realize_nat (p := 2) (by decide)
  simp only [Sentence.Realize, Formula.Realize, realize_bdEqual, realize_vpTerm,
    realize_ofNat_buchiStructureNat, buchiVp_buchiStructureNat]
  rw [show (4 : ℕ) = 2 ^ 2 by decide, Nat.powVal_pow (by decide)]

end Papers.arxiv_2411_03043
