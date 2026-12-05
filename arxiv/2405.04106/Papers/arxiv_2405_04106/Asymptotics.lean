module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roswitha Rissner, Nicholas J. Werner,
   "Counting core sets in matrix rings over finite fields", arXiv:2405.04106,
   https://arxiv.org/abs/2405.04106, DOI: https://doi.org/10.1016/j.laa.2025.04.006. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_04106.Defs
public import Papers.arxiv_2405_04106.AsymptoticLemmas
public import Papers.arxiv_2405_04106.AsymptoticLimits
public import Papers.arxiv_2405_04106.ClassSizes
public import Papers.arxiv_2405_04106.SQR
public import Papers.arxiv_2405_04106.SQD
public import Mathlib.FieldTheory.Finite.GaloisField

import Papers.arxiv_2405_04106.Similarity
import Papers.arxiv_2405_04106.SingleClass

/-!
# Asymptotic enumeration of core and purely core sets in `M_2(F_q)`

This module formalizes `Lemma \ref{Asymptotic lem}` (part 1), `Theorem \ref{Asymptotic thm}`,
and `Theorem \ref{Asymptotic main thm}` (parts 1–3) from Rissner and Werner, "Counting core sets
in matrix rings over finite fields" (`arXiv:2405.04106`), working under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.arxiv_2405_04106.asymptoticRho_eq_prob`: `asymptoticRho q` is the probability that a
  subset selected uniformly at random from an SQD minimal polynomial class over `F_q` is core
  (`Lemma \ref{Asymptotic lem}` part 1).
* `Papers.arxiv_2405_04106.isLin_or_isIRR_or_isSQR_or_isSQD_minpoly`: classification of the
  minimal polynomial of any `2 × 2` matrix over a field as LIN, IRR, SQR, or SQD.
* `Papers.arxiv_2405_04106.natCard_isPurelyCore_eq_purelyCoreTotalFormula`: exact closed-form
  count `purelyCoreTotalFormula q` of purely core subsets of `M_2(F_q)`.
* `Papers.arxiv_2405_04106.asymptotic_core_not_purelyCore_lt`: the bound
  `c' < (1 / 2 ^ ((q ^ 2 - q) / 2)) * c` relating core non-purely-core subsets to purely core
  subsets (`Theorem \ref{Asymptotic thm}`).
* `Papers.arxiv_2405_04106.theorem_asymptotic_main`,
  `Papers.arxiv_2405_04106.theorem_asymptotic_main_tendsto_primePow`, and
  `Papers.arxiv_2405_04106.theorem_asymptotic_main_tendsto_galoisField`:
  `Theorem \ref{Asymptotic main thm}` parts 1–3.

## Source correspondence

* `section-asymptotics.tex:52-66`: `asymptoticRho_eq_prob` (`Lemma \ref{Asymptotic lem}` part 1).
* `section-asymptotics.tex:84-120`: `asymptotic_core_not_purelyCore_lt`
  (`Theorem \ref{Asymptotic thm}`).
* `section-asymptotics.tex:122-154` and `theorem-asymptotics.tex:1-17`:
  `natCard_isPurelyCore_eq_purelyCoreTotalFormula` and `theorem_asymptotic_main`
  (`Theorem \ref{Asymptotic main thm}`).

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2405_04106

open Matrix Polynomial

section AsymptoticLemPartOne

variable {F : Type*} [Field F]

private lemma natCard_subsets_eq {α : Type*} [Finite α] (T : Set α) :
    Nat.card { S : Set α // S ⊆ T } = 2 ^ T.ncard := by
  classical
  let e : { S : Set α // S ⊆ T } ≃ (↑T → Bool) :=
    { toFun := fun ⟨S, _⟩ x => if x.1 ∈ S then true else false
      invFun := fun f =>
        ⟨{ a | ∃ ha : a ∈ T, f ⟨a, ha⟩ = true }, fun _ ⟨ha, _⟩ => ha⟩
      left_inv := fun ⟨S, hS⟩ => by
        ext a
        simp only [Set.mem_ofPred_eq]
        exact ⟨fun ⟨_, h⟩ => by split_ifs at h with ha; exact ha, fun ha => ⟨hS ha, by simp [ha]⟩⟩
      right_inv := fun f => by
        ext x
        dsimp only
        split_ifs with hx
        · exact hx.2.symm
        · cases hval : f x
          · rfl
          · exact absurd ⟨x.2, hval⟩ hx }
  rw [Nat.card_congr e, Nat.card_fun, Nat.card_eq_fintype_card, Fintype.card_bool,
    Nat.card_coe_set_eq]

private lemma add_two_le_two_pow_succ {q : ℕ} (hq : 2 ≤ q) : q + 2 ≤ 2 ^ (q + 1) := by
  induction q, hq using Nat.le_induction with
  | base => norm_num
  | succ q _ ih => rw [pow_succ']; omega

/-- `Lemma \ref{Asymptotic lem}` part (1): `asymptoticRho q` is the probability that a subset
selected uniformly at random from an SQD minimal polynomial class over `F_q` is core. -/
theorem asymptoticRho_eq_prob [Fintype F] {m : F[X]} (hm : IsSQD m) :
    (Nat.card { S : Set (Matrix (Fin 2) (Fin 2) F) // S ⊆ minpolyClass F m ∧ IsCore S } : ℝ) /
      (Nat.card { S : Set (Matrix (Fin 2) (Fin 2) F) // S ⊆ minpolyClass F m } : ℝ) =
      asymptoticRho (Fintype.card F) := by
  classical
  let q : ℕ := Fintype.card F
  have hq : 2 ≤ q := Fintype.one_lt_card
  have htot : Nat.card { S : Set (Matrix (Fin 2) (Fin 2) F) // S ⊆ minpolyClass F m } =
      2 ^ (q ^ 2 + q) := by
    rw [natCard_subsets_eq, ncard_minpolyClass_isSQD hm]
  let eSplit : { S : Set (Matrix (Fin 2) (Fin 2) F) // S ⊆ minpolyClass F m } ≃
      { S : Set (Matrix (Fin 2) (Fin 2) F) // S ⊆ minpolyClass F m ∧ IsCore S } ⊕
        { S : Set (Matrix (Fin 2) (Fin 2) F) // S ⊆ minpolyClass F m ∧ ¬ IsCore S } :=
    { toFun := fun ⟨S, hS⟩ =>
        if hc : IsCore S then .inl ⟨S, hS, hc⟩ else .inr ⟨S, hS, hc⟩
      invFun := Sum.elim (fun ⟨S, hS, _⟩ => ⟨S, hS⟩) (fun ⟨S, hS, _⟩ => ⟨S, hS⟩)
      left_inv := fun ⟨S, hS⟩ => by by_cases hc : IsCore S <;> simp [hc]
      right_inv := fun x => by rcases x with ⟨S, hS, hc⟩ | ⟨S, hS, hc⟩ <;> simp [hc] }
  have hsum :
      Nat.card { S : Set (Matrix (Fin 2) (Fin 2) F) // S ⊆ minpolyClass F m ∧ IsCore S } +
        (q + 1) * (2 ^ (q + 1) - q - 2) = 2 ^ (q ^ 2 + q) := by
    have hcard := (Nat.card_congr eSplit).symm
    rw [Nat.card_sum, natCard_noncore_subsets_isSQD hm] at hcard
    exact hcard.trans htot
  have hsub2 : q + 2 ≤ 2 ^ (q + 1) := add_two_le_two_pow_succ hq
  have hsumR :
      (Nat.card { S : Set (Matrix (Fin 2) (Fin 2) F) //
          S ⊆ minpolyClass F m ∧ IsCore S } : ℝ) +
        ((q : ℝ) + 1) * ((2 : ℝ) ^ (q + 1) - (q : ℝ) - 2) = (2 : ℝ) ^ (q ^ 2 + q) := by
    have hcast :
        ((Nat.card { S : Set (Matrix (Fin 2) (Fin 2) F) //
            S ⊆ minpolyClass F m ∧ IsCore S } +
          (q + 1) * (2 ^ (q + 1) - q - 2) : ℕ) : ℝ) = ((2 ^ (q ^ 2 + q) : ℕ) : ℝ) := by
      exact_mod_cast hsum
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_sub (by omega)] at hcast
    push_cast at hcast
    linarith
  have hnum :
      (Nat.card { S : Set (Matrix (Fin 2) (Fin 2) F) //
          S ⊆ minpolyClass F m ∧ IsCore S } : ℝ) =
        (2 : ℝ) ^ (q ^ 2 + q) - ((q : ℝ) + 1) * ((2 : ℝ) ^ (q + 1) - (q : ℝ) - 2) :=
    eq_sub_of_add_eq hsumR
  have hden_ne : (2 : ℝ) ^ (q ^ 2 + q) ≠ 0 := by positivity
  rw [htot, Nat.cast_pow, Nat.cast_ofNat, hnum, sub_div, div_self hden_ne, asymptoticRho_def]

end AsymptoticLemPartOne

section MinpolyClassificationAndPurelyCoreCount

variable {F : Type*} [Field F]

/-- Every `2 × 2` matrix over a field `F` has minimal polynomial of type LIN, IRR, SQR, or SQD. -/
theorem isLin_or_isIRR_or_isSQR_or_isSQD_minpoly (A : Matrix (Fin 2) (Fin 2) F) :
    IsLin (minpoly F A) ∨ IsIRR (minpoly F A) ∨ IsSQR (minpoly F A) ∨ IsSQD (minpoly F A) := by
  have hm : (minpoly F A).Monic := minpoly.monic (Matrix.isIntegral A)
  have hpos : 0 < (minpoly F A).natDegree := minpoly.natDegree_pos (Matrix.isIntegral A)
  have hle : (minpoly F A).natDegree ≤ 2 := by
    have hd := Polynomial.natDegree_le_of_dvd (Matrix.minpoly_dvd_charpoly A)
      (Matrix.charpoly_monic A).ne_zero
    rwa [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin] at hd
  by_cases h1 : (minpoly F A).natDegree = 1
  · exact .inl (isLin_iff.mpr ⟨hm, h1⟩)
  · have h2 : (minpoly F A).natDegree = 2 := by omega
    exact .inr (quad_monic_trichotomy hm h2)

private lemma not_isLin_of_isIRR {m : F[X]} (h : IsIRR m) : ¬ IsLin m := fun hlin => by
  have h1 := hlin.natDegree_eq; have h2 := h.natDegree_eq; omega

private lemma not_isLin_of_isSQR {m : F[X]} (h : IsSQR m) : ¬ IsLin m := fun hlin => by
  have h1 := hlin.natDegree_eq; have h2 := h.natDegree_eq; omega

private lemma not_isLin_of_isSQD {m : F[X]} (h : IsSQD m) : ¬ IsLin m := fun hlin => by
  have h1 := hlin.natDegree_eq; have h2 := h.natDegree_eq; omega

private lemma exists_minpoly_eq {m : F[X]}
    (hm : IsLin m ∨ IsIRR m ∨ IsSQR m ∨ IsSQD m) :
    ∃ A : Matrix (Fin 2) (Fin 2) F, minpoly F A = m := by
  rcases hm with hlin | hirr | hsqr | hsqd
  · obtain ⟨a, rfl⟩ := isLin_iff_exists_X_sub_C.mp hlin
    exact ⟨Matrix.scalar (Fin 2) a, minpoly_scalar a⟩
  · obtain ⟨A, hA⟩ := exists_mem_minpolyClass_of_natDegree_eq_two hirr.monic hirr.natDegree_eq
    exact ⟨A, mem_minpolyClass_iff.mp hA⟩
  · obtain ⟨A, hA⟩ := exists_mem_minpolyClass_of_natDegree_eq_two hsqr.monic hsqr.natDegree_eq
    exact ⟨A, mem_minpolyClass_iff.mp hA⟩
  · obtain ⟨A, hA⟩ := exists_mem_minpolyClass_of_natDegree_eq_two hsqd.monic hsqd.natDegree_eq
    exact ⟨A, mem_minpolyClass_iff.mp hA⟩

private lemma finite_of_imp_types [Finite F] {P : F[X] → Prop}
    (hP : ∀ m, P m → IsLin m ∨ IsIRR m ∨ IsSQR m ∨ IsSQD m) :
    Finite { m : F[X] // P m } := by
  let f : { m : F[X] // P m } → Matrix (Fin 2) (Fin 2) F :=
    fun m => Classical.choose (exists_minpoly_eq (hP m.1 m.2))
  refine Finite.of_injective f fun m₁ m₂ heq => Subtype.ext ?_
  have h₁ := Classical.choose_spec (exists_minpoly_eq (hP m₁.1 m₁.2))
  have h₂ := Classical.choose_spec (exists_minpoly_eq (hP m₂.1 m₂.2))
  change Classical.choose (exists_minpoly_eq (hP m₁.1 m₁.2)) =
    Classical.choose (exists_minpoly_eq (hP m₂.1 m₂.2)) at heq
  rw [← h₁, ← h₂, heq]

private noncomputable def purelyCoreSubsetEquivPi (P : F[X] → Prop) :
    { S : Set (Matrix (Fin 2) (Fin 2) F) //
        S ⊆ { A | P (minpoly F A) } ∧ IsPurelyCore S } ≃
      (Π m : { m : F[X] // P m ∧ (IsLin m ∨ IsIRR m ∨ IsSQR m ∨ IsSQD m) },
        { S_m : Set (Matrix (Fin 2) (Fin 2) F) // S_m ⊆ minpolyClass F m.1 ∧ IsCore S_m }) :=
  { toFun := fun ⟨S, _, hpc⟩ m =>
      ⟨S ∩ minpolyClass F m.1, Set.inter_subset_right, (isPurelyCore_def S).mp hpc m.1⟩
    invFun := fun f =>
      ⟨⋃ m, (f m).1,
        by
          intro A ⟨_, ⟨m, rfl⟩, hAm⟩
          have hm : minpoly F A = m.1 := mem_minpolyClass_iff.mp ((f m).2.1 hAm)
          simpa [hm] using m.2.1,
        (isPurelyCore_def _).mpr fun p => by
          by_cases hp : P p ∧ (IsLin p ∨ IsIRR p ∨ IsSQR p ∨ IsSQD p)
          · let m₀ : { m : F[X] // P m ∧ (IsLin m ∨ IsIRR m ∨ IsSQR m ∨ IsSQD m) } := ⟨p, hp⟩
            have hinter : (⋃ m, (f m).1) ∩ minpolyClass F p = (f m₀).1 := by
              ext A
              simp only [Set.mem_inter_iff, Set.mem_iUnion, mem_minpolyClass_iff]
              exact ⟨fun ⟨⟨m, hAm⟩, hAp⟩ => by
                  have hm_eq : m = m₀ :=
                    Subtype.ext ((mem_minpolyClass_iff.mp ((f m).2.1 hAm)).symm.trans hAp)
                  exact hm_eq ▸ hAm,
                fun hA => ⟨⟨m₀, hA⟩, mem_minpolyClass_iff.mp ((f m₀).2.1 hA)⟩⟩
            rw [hinter]
            exact (f m₀).2.2
          · have hempty : (⋃ m, (f m).1) ∩ minpolyClass F p = ∅ := by
              rw [Set.eq_empty_iff_forall_notMem]
              rintro A ⟨hA, hAp⟩
              rw [Set.mem_iUnion] at hA
              obtain ⟨m, hAm⟩ := hA
              have hm_eq : m.1 = p :=
                (mem_minpolyClass_iff.mp ((f m).2.1 hAm)).symm.trans
                  (mem_minpolyClass_iff.mp hAp)
              exact hp (hm_eq ▸ m.2)
            rw [hempty]
            exact isCore_empty⟩
    left_inv := fun ⟨S, hSU, _⟩ => by
      apply Subtype.ext
      ext A
      simp only [Set.mem_iUnion, Set.mem_inter_iff, mem_minpolyClass_iff]
      exact ⟨fun ⟨_, hA, _⟩ => hA,
        fun hA => ⟨⟨minpoly F A, hSU hA, isLin_or_isIRR_or_isSQR_or_isSQD_minpoly A⟩, hA, rfl⟩⟩
    right_inv := fun f => by
      ext m A
      simp only [Set.mem_inter_iff, Set.mem_iUnion, mem_minpolyClass_iff]
      exact ⟨fun ⟨⟨m', hAm'⟩, hAm⟩ =>
          (Subtype.ext ((mem_minpolyClass_iff.mp ((f m').2.1 hAm')).symm.trans hAm)) ▸ hAm',
        fun hA => ⟨⟨m, hA⟩, mem_minpolyClass_iff.mp ((f m).2.1 hA)⟩⟩ }

private lemma natCard_subtype_eq_ncard {α : Type*} (P : α → Prop) :
    Nat.card { x : α // P x } = { x : α | P x }.ncard := by
  rw [← Nat.card_coe_set_eq]
  rfl

/-- Exact closed-form count of purely core subsets of `M_2(F_q)`
(`section-asymptotics.tex:125-137`). -/
theorem natCard_isPurelyCore_eq_purelyCoreTotalFormula [Fintype F] :
    Nat.card { S : Set (Matrix (Fin 2) (Fin 2) F) // IsPurelyCore S } =
      purelyCoreTotalFormula (Fintype.card F) := by
  classical
  let eUniv : { S : Set (Matrix (Fin 2) (Fin 2) F) // IsPurelyCore S } ≃
      { S : Set (Matrix (Fin 2) (Fin 2) F) //
        S ⊆ { A | (fun _ : F[X] => True) (minpoly F A) } ∧ IsPurelyCore S } :=
    { toFun := fun ⟨S, h⟩ => ⟨S, fun _ _ => trivial, h⟩
      invFun := fun ⟨S, _, h⟩ => ⟨S, h⟩
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun ⟨_, _, _⟩ => rfl }
  let eM :
      ({ m : F[X] // IsLin m } ⊕ { m : F[X] // IsIRR m }) ⊕
        ({ m : F[X] // IsSQR m } ⊕ { m : F[X] // IsSQD m }) ≃
      { m : F[X] // True ∧ (IsLin m ∨ IsIRR m ∨ IsSQR m ∨ IsSQD m) } :=
    { toFun := fun
        | .inl (.inl m) => ⟨m.1, trivial, .inl m.2⟩
        | .inl (.inr m) => ⟨m.1, trivial, .inr (.inl m.2)⟩
        | .inr (.inl m) => ⟨m.1, trivial, .inr (.inr (.inl m.2))⟩
        | .inr (.inr m) => ⟨m.1, trivial, .inr (.inr (.inr m.2))⟩
      invFun := fun ⟨m, _, hm⟩ =>
        if h1 : IsLin m then .inl (.inl ⟨m, h1⟩)
        else if h2 : IsIRR m then .inl (.inr ⟨m, h2⟩)
        else if h3 : IsSQR m then .inr (.inl ⟨m, h3⟩)
        else .inr (.inr ⟨m, by tauto⟩)
      left_inv := fun
        | .inl (.inl ⟨m, h⟩) => by simp [h]
        | .inl (.inr ⟨m, h⟩) => by simp [h, not_isLin_of_isIRR h]
        | .inr (.inl ⟨m, h⟩) => by
          simp [h, not_isLin_of_isSQR h, not_isIRR_of_isSQR h]
        | .inr (.inr ⟨m, h⟩) => by
          simp [not_isLin_of_isSQD h, not_isIRR_of_isSQD h, not_isSQR_of_isSQD h]
      right_inv := fun ⟨m, _, _⟩ => by
        dsimp only
        split_ifs <;> rfl }
  have : Finite { m : F[X] // IsLin m } := finite_of_imp_types fun _ h => .inl h
  have : Finite { m : F[X] // IsIRR m } := finite_of_imp_types fun _ h => .inr (.inl h)
  have : Finite { m : F[X] // IsSQR m } := finite_of_imp_types fun _ h => .inr (.inr (.inl h))
  have : Finite { m : F[X] // IsSQD m } := finite_of_imp_types fun _ h => .inr (.inr (.inr h))
  have : Fintype { m : F[X] // IsLin m } := Fintype.ofFinite _
  have : Fintype { m : F[X] // IsIRR m } := Fintype.ofFinite _
  have : Fintype { m : F[X] // IsSQR m } := Fintype.ofFinite _
  have : Fintype { m : F[X] // IsSQD m } := Fintype.ofFinite _
  let ePi := (eUniv.trans (purelyCoreSubsetEquivPi (F := F) (fun _ => True))).trans
    (Equiv.piCongrLeft' (fun m : { m : F[X] // True ∧ (IsLin m ∨ IsIRR m ∨ IsSQR m ∨ IsSQD m) } =>
      { S_m : Set (Matrix (Fin 2) (Fin 2) F) // S_m ⊆ minpolyClass F m.1 ∧ IsCore S_m })
      eM.symm)
  let Q : ({ m : F[X] // IsLin m } ⊕ { m : F[X] // IsIRR m }) ⊕
      ({ m : F[X] // IsSQR m } ⊕ { m : F[X] // IsSQD m }) → Type _ := fun x =>
    { S_m : Set (Matrix (Fin 2) (Fin 2) F) // S_m ⊆ minpolyClass F (eM x).1 ∧ IsCore S_m }
  let eSplit := (Equiv.sumPiEquivProdPi Q).trans
    (Equiv.prodCongr (Equiv.sumPiEquivProdPi (Q ∘ Sum.inl))
      (Equiv.sumPiEquivProdPi (Q ∘ Sum.inr)))
  rw [Nat.card_congr (ePi.trans eSplit), Nat.card_prod, Nat.card_prod, Nat.card_prod]
  have h1 : Nat.card (Π m : { m : F[X] // IsLin m },
      { S_m : Set (Matrix (Fin 2) (Fin 2) F) // S_m ⊆ minpolyClass F m.1 ∧ IsCore S_m }) =
      purelyCoreC1 (Fintype.card F) := by
    rw [Nat.card_pi]
    simp_rw [fun m : { m : F[X] // IsLin m } => natCard_core_subsets_isLin m.2]
    rw [Finset.prod_const, Finset.card_univ, ← Nat.card_eq_fintype_card (α := { m // IsLin m }),
      natCard_subtype_eq_ncard, ncard_isLin, purelyCoreC1_def]
  have h2 : Nat.card (Π m : { m : F[X] // IsIRR m },
      { S_m : Set (Matrix (Fin 2) (Fin 2) F) // S_m ⊆ minpolyClass F m.1 ∧ IsCore S_m }) =
      purelyCoreC2 (Fintype.card F) := by
    rw [Nat.card_pi]
    simp_rw [fun m : { m : F[X] // IsIRR m } => natCard_core_subsets_isIRR m.2]
    rw [Finset.prod_const, Finset.card_univ, ← Nat.card_eq_fintype_card (α := { m // IsIRR m }),
      natCard_subtype_eq_ncard, ncard_isIRR, purelyCoreC2_def]
  have h3 : Nat.card (Π m : { m : F[X] // IsSQR m },
      { S_m : Set (Matrix (Fin 2) (Fin 2) F) // S_m ⊆ minpolyClass F m.1 ∧ IsCore S_m }) =
      purelyCoreC3 (Fintype.card F) := by
    rw [Nat.card_pi]
    simp_rw [fun m : { m : F[X] // IsSQR m } => natCard_core_subsets_isSQR m.2]
    rw [Finset.prod_const, Finset.card_univ, ← Nat.card_eq_fintype_card (α := { m // IsSQR m }),
      natCard_subtype_eq_ncard, ncard_isSQR, purelyCoreC3_def]
  have h4 : Nat.card (Π m : { m : F[X] // IsSQD m },
      { S_m : Set (Matrix (Fin 2) (Fin 2) F) // S_m ⊆ minpolyClass F m.1 ∧ IsCore S_m }) =
      purelyCoreC4 (Fintype.card F) := by
    rw [Nat.card_pi]
    simp_rw [fun m : { m : F[X] // IsSQD m } => natCard_core_subsets_isSQD m.2]
    rw [Finset.prod_const, Finset.card_univ, ← Nat.card_eq_fintype_card (α := { m // IsSQD m }),
      natCard_subtype_eq_ncard, ncard_isSQD_eq_div, purelyCoreC4_def]
  have hprod :
      (Nat.card ((i : { m : F[X] // IsLin m }) → (Q ∘ Sum.inl) (Sum.inl i)) *
        Nat.card ((i' : { m : F[X] // IsIRR m }) → (Q ∘ Sum.inl) (Sum.inr i'))) *
      (Nat.card ((i : { m : F[X] // IsSQR m }) → (Q ∘ Sum.inr) (Sum.inl i)) *
        Nat.card ((i' : { m : F[X] // IsSQD m }) → (Q ∘ Sum.inr) (Sum.inr i'))) =
      purelyCoreC1 (Fintype.card F) * purelyCoreC2 (Fintype.card F) *
        (purelyCoreC3 (Fintype.card F) * purelyCoreC4 (Fintype.card F)) := by
    rw [show Nat.card ((i : { m : F[X] // IsLin m }) → (Q ∘ Sum.inl) (Sum.inl i)) =
        purelyCoreC1 (Fintype.card F) from h1,
      show Nat.card ((i' : { m : F[X] // IsIRR m }) → (Q ∘ Sum.inl) (Sum.inr i')) =
        purelyCoreC2 (Fintype.card F) from h2,
      show Nat.card ((i : { m : F[X] // IsSQR m }) → (Q ∘ Sum.inr) (Sum.inl i)) =
        purelyCoreC3 (Fintype.card F) from h3,
      show Nat.card ((i' : { m : F[X] // IsSQD m }) → (Q ∘ Sum.inr) (Sum.inr i')) =
        purelyCoreC4 (Fintype.card F) from h4]
  rw [hprod, purelyCoreTotalFormula_def]
  ring

end MinpolyClassificationAndPurelyCoreCount

section AsymptoticTheorem

variable {F : Type*} [Field F]

private noncomputable def sqdSubsetEquivPi :
    { T : Set (Matrix (Fin 2) (Fin 2) F) // T ⊆ { A | IsSQD (minpoly F A) } } ≃
      (Π m : { m : F[X] // IsSQD m },
        { T_m : Set (Matrix (Fin 2) (Fin 2) F) // T_m ⊆ minpolyClass F m.1 }) :=
  { toFun := fun ⟨T, _⟩ m => ⟨T ∩ minpolyClass F m.1, Set.inter_subset_right⟩
    invFun := fun f =>
      ⟨⋃ m, (f m).1, by
        intro A ⟨_, ⟨m, rfl⟩, hAm⟩
        have hm : minpoly F A = m.1 := mem_minpolyClass_iff.mp ((f m).2 hAm)
        simpa [hm] using m.2⟩
    left_inv := fun ⟨T, hTD⟩ => by
      apply Subtype.ext
      ext A
      simp only [Set.mem_iUnion, Set.mem_inter_iff, mem_minpolyClass_iff]
      exact ⟨fun ⟨_, hA, _⟩ => hA, fun hA => ⟨⟨minpoly F A, hTD hA⟩, hA, rfl⟩⟩
    right_inv := fun f => by
      ext m A
      simp only [Set.mem_inter_iff, Set.mem_iUnion, mem_minpolyClass_iff]
      exact ⟨fun ⟨⟨m', hAm'⟩, hAm⟩ =>
          (Subtype.ext ((mem_minpolyClass_iff.mp ((f m').2 hAm')).symm.trans hAm)) ▸ hAm',
        fun hA => ⟨⟨m, hA⟩, mem_minpolyClass_iff.mp ((f m).2 hA)⟩⟩ }

private lemma inter_sub_minpolyClass_eq {P : Matrix (Fin 2) (Fin 2) F → Prop}
    {S : Set (Matrix (Fin 2) (Fin 2) F)} {m : F[X]}
    (hm : ∀ A, minpoly F A = m → P A) :
    (S ∩ { A | P A }) ∩ minpolyClass F m = S ∩ minpolyClass F m := by
  ext A
  simp only [Set.mem_inter_iff, mem_minpolyClass_iff, Set.mem_ofPred_eq]
  exact ⟨fun ⟨⟨hAS, _⟩, hAm⟩ => ⟨hAS, hAm⟩, fun ⟨hAS, hAm⟩ => ⟨⟨hAS, hm A hAm⟩, hAm⟩⟩

private lemma inter_sub_minpolyClass_empty {P : Matrix (Fin 2) (Fin 2) F → Prop}
    {S : Set (Matrix (Fin 2) (Fin 2) F)} {m : F[X]}
    (hm : ∀ A, minpoly F A = m → ¬ P A) :
    (S ∩ { A | P A }) ∩ minpolyClass F m = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  rintro A ⟨⟨_, hAP⟩, hAm⟩
  exact hm A (mem_minpolyClass_iff.mp hAm) hAP

private lemma isPurelyCore_inter_nonSQD [Finite F]
    {S : Set (Matrix (Fin 2) (Fin 2) F)} (hS : IsCore S) :
    IsPurelyCore (S ∩ { A | ¬ IsSQD (minpoly F A) }) :=
  (isPurelyCore_def _).mpr fun m => by
    by_cases hm : IsSQD m
    · rw [inter_sub_minpolyClass_empty fun _ h => by rw [h]; exact not_not.mpr hm]
      exact isCore_empty
    · rw [inter_sub_minpolyClass_eq fun _ h => by rw [h]; exact hm]
      exact isCore_inter_minpolyClass_of_isCore_of_not_isSQD hS hm

private lemma isPurelyCore_inter_SQD {S : Set (Matrix (Fin 2) (Fin 2) F)}
    (hS : IsPurelyCore S) :
    IsPurelyCore (S ∩ { A | IsSQD (minpoly F A) }) :=
  (isPurelyCore_def _).mpr fun m => by
    by_cases hm : IsSQD m
    · rw [inter_sub_minpolyClass_eq fun _ h => h ▸ hm]
      exact (isPurelyCore_def S).mp hS m
    · rw [inter_sub_minpolyClass_empty fun _ h => h ▸ hm]
      exact isCore_empty

/-- `Theorem \ref{Asymptotic thm}`: for every finite field `F` of cardinality `q`, the number
`c'` of core subsets of `M_2(F)` that are not purely core satisfies
`c' < (1 / 2 ^ ((q ^ 2 - q) / 2)) * c`, where `c` is the number of purely core subsets. -/
theorem asymptotic_core_not_purelyCore_lt [Fintype F] :
    (Nat.card { S : Set (Matrix (Fin 2) (Fin 2) F) // IsCore S ∧ ¬ IsPurelyCore S } : ℝ) <
      (1 / (2 : ℝ) ^ ((Fintype.card F ^ 2 - Fintype.card F) / 2)) *
        (Nat.card { S : Set (Matrix (Fin 2) (Fin 2) F) // IsPurelyCore S } : ℝ) := by
  classical
  let q : ℕ := Fintype.card F
  let k : ℕ := (q ^ 2 - q) / 2
  have hq : 2 ≤ q := Fintype.one_lt_card
  let C0 : Set (Matrix (Fin 2) (Fin 2) F) := { A | ¬ IsSQD (minpoly F A) }
  let D : Set (Matrix (Fin 2) (Fin 2) F) := { A | IsSQD (minpoly F A) }
  let c0 : ℕ := Nat.card { S : Set (Matrix (Fin 2) (Fin 2) F) // S ⊆ C0 ∧ IsPurelyCore S }
  let d : ℕ := Nat.card { T : Set (Matrix (Fin 2) (Fin 2) F) // T ⊆ D ∧ IsPurelyCore T }
  let c : ℕ := Nat.card { S : Set (Matrix (Fin 2) (Fin 2) F) // IsPurelyCore S }
  let c' : ℕ := Nat.card { S : Set (Matrix (Fin 2) (Fin 2) F) // IsCore S ∧ ¬ IsPurelyCore S }
  let ePure : { S : Set (Matrix (Fin 2) (Fin 2) F) // IsPurelyCore S } ≃
      { S0 : Set (Matrix (Fin 2) (Fin 2) F) // S0 ⊆ C0 ∧ IsPurelyCore S0 } ×
        { T : Set (Matrix (Fin 2) (Fin 2) F) // T ⊆ D ∧ IsPurelyCore T } :=
    { toFun := fun ⟨S, hS⟩ =>
        (⟨S ∩ C0, Set.inter_subset_right, isPurelyCore_inter_nonSQD (isCore_of_isPurelyCore hS)⟩,
         ⟨S ∩ D, Set.inter_subset_right, isPurelyCore_inter_SQD hS⟩)
      invFun := fun ⟨⟨S0, hS0, hpc0⟩, ⟨T, hT, hpcT⟩⟩ =>
        ⟨S0 ∪ T, (isPurelyCore_def _).mpr fun m => by
          by_cases hm : IsSQD m
          · have heq : (S0 ∪ T) ∩ minpolyClass F m = T ∩ minpolyClass F m := by
              ext A; simp only [Set.mem_inter_iff, Set.mem_union, mem_minpolyClass_iff]
              exact ⟨fun ⟨hA, hAm⟩ => ⟨hA.elim (fun h => absurd (hAm ▸ hm) (hS0 h)) id, hAm⟩,
                fun ⟨hA, hAm⟩ => ⟨.inr hA, hAm⟩⟩
            rw [heq]
            exact (isPurelyCore_def T).mp hpcT m
          · have heq : (S0 ∪ T) ∩ minpolyClass F m = S0 ∩ minpolyClass F m := by
              ext A; simp only [Set.mem_inter_iff, Set.mem_union, mem_minpolyClass_iff]
              exact ⟨fun ⟨hA, hAm⟩ => ⟨hA.elim id (fun h => absurd (hAm ▸ hT h) hm), hAm⟩,
                fun ⟨hA, hAm⟩ => ⟨.inl hA, hAm⟩⟩
            rw [heq]
            exact (isPurelyCore_def S0).mp hpc0 m⟩
      left_inv := fun ⟨S, _⟩ => by
        apply Subtype.ext; ext A
        simp only [Set.mem_union, Set.mem_inter_iff, C0, D, Set.mem_ofPred_eq]; tauto
      right_inv := fun ⟨⟨S0, hS0, _⟩, ⟨T, hT, _⟩⟩ => by
        ext1 <;> apply Subtype.ext <;> ext A <;>
          simp only [Set.mem_inter_iff, Set.mem_union, C0, D, Set.mem_ofPred_eq]
        · exact ⟨fun ⟨hA, hC0⟩ => hA.elim id (fun h => absurd (hT h) hC0),
            fun hA => ⟨.inl hA, hS0 hA⟩⟩
        · exact ⟨fun ⟨hA, hD⟩ => hA.elim (fun h => absurd hD (hS0 h)) id,
            fun hA => ⟨.inr hA, hT hA⟩⟩ }
  have hc_eq : c = c0 * d := by
    change Nat.card { S : Set (Matrix (Fin 2) (Fin 2) F) // IsPurelyCore S } = c0 * d
    rw [Nat.card_congr ePure, Nat.card_prod]
  let fInj :
      { S : Set (Matrix (Fin 2) (Fin 2) F) // IsCore S ∧ ¬ IsPurelyCore S } →
        { S0 : Set (Matrix (Fin 2) (Fin 2) F) // S0 ⊆ C0 ∧ IsPurelyCore S0 } ×
          { T : Set (Matrix (Fin 2) (Fin 2) F) // T ⊆ D ∧ ¬ IsPurelyCore T } :=
    fun ⟨S, hcore, hnpc⟩ =>
      (⟨S ∩ C0, Set.inter_subset_right, isPurelyCore_inter_nonSQD hcore⟩,
       ⟨S ∩ D, Set.inter_subset_right, fun hTD => hnpc ((isPurelyCore_def S).mpr fun m => by
          by_cases hm : IsSQD m
          · have heq : S ∩ minpolyClass F m = (S ∩ D) ∩ minpolyClass F m :=
              (inter_sub_minpolyClass_eq (S := S) (P := fun A => IsSQD (minpoly F A))
                fun _ h => h ▸ hm).symm
            rw [heq]
            exact (isPurelyCore_def _).mp hTD m
          · have heq : S ∩ minpolyClass F m = (S ∩ C0) ∩ minpolyClass F m :=
              (inter_sub_minpolyClass_eq (S := S) (P := fun A => ¬ IsSQD (minpoly F A))
                fun _ h => h ▸ hm).symm
            rw [heq]
            exact (isPurelyCore_def _).mp (isPurelyCore_inter_nonSQD hcore) m)⟩)
  have hfInj : Function.Injective fInj := by
    rintro ⟨S1, _, _⟩ ⟨S2, _, _⟩ heq
    have h1 := congrArg (fun p => p.1.1) heq
    have h2 := congrArg (fun p => p.2.1) heq
    dsimp only [fInj] at h1 h2
    apply Subtype.ext; ext A
    by_cases hAD : IsSQD (minpoly F A)
    · simpa [D, hAD] using Set.ext_iff.mp h2 A
    · simpa [C0, hAD] using Set.ext_iff.mp h1 A
  let eDSplit : { T : Set (Matrix (Fin 2) (Fin 2) F) // T ⊆ D } ≃
      { T : Set (Matrix (Fin 2) (Fin 2) F) // T ⊆ D ∧ IsPurelyCore T } ⊕
        { T : Set (Matrix (Fin 2) (Fin 2) F) // T ⊆ D ∧ ¬ IsPurelyCore T } :=
    { toFun := fun ⟨T, hT⟩ =>
        if hpc : IsPurelyCore T then .inl ⟨T, hT, hpc⟩ else .inr ⟨T, hT, hpc⟩
      invFun := Sum.elim (fun ⟨T, hT, _⟩ => ⟨T, hT⟩) (fun ⟨T, hT, _⟩ => ⟨T, hT⟩)
      left_inv := fun ⟨T, hT⟩ => by by_cases hpc : IsPurelyCore T <;> simp [hpc]
      right_inv := fun x => by rcases x with ⟨T, hT, hpc⟩ | ⟨T, hT, hpc⟩ <;> simp [hpc] }
  have hd_sum : d + Nat.card { T : Set (Matrix (Fin 2) (Fin 2) F) // T ⊆ D ∧ ¬ IsPurelyCore T } =
      Nat.card { T : Set (Matrix (Fin 2) (Fin 2) F) // T ⊆ D } := by
    have h := (Nat.card_congr eDSplit).symm
    rwa [Nat.card_sum] at h
  have hc'_le : c' ≤ c0 * (Nat.card { T : Set (Matrix (Fin 2) (Fin 2) F) // T ⊆ D } - d) := by
    have hle := Nat.card_le_card_of_injective fInj hfInj
    rw [Nat.card_prod] at hle
    have hsub : Nat.card { T : Set (Matrix (Fin 2) (Fin 2) F) // T ⊆ D ∧ ¬ IsPurelyCore T } =
        Nat.card { T : Set (Matrix (Fin 2) (Fin 2) F) // T ⊆ D } - d := by omega
    rwa [hsub] at hle
  have : Finite { m : F[X] // IsSQD m } := finite_of_imp_types fun _ h => .inr (.inr (.inr h))
  have : Fintype { m : F[X] // IsSQD m } := Fintype.ofFinite _
  let eSqdEquiv : { m : F[X] // IsSQD m ∧ (IsLin m ∨ IsIRR m ∨ IsSQR m ∨ IsSQD m) } ≃
      { m : F[X] // IsSQD m } :=
    { toFun := fun ⟨m, hm, _⟩ => ⟨m, hm⟩
      invFun := fun ⟨m, hm⟩ => ⟨m, hm, .inr (.inr (.inr hm))⟩
      left_inv := fun ⟨_, _, _⟩ => rfl
      right_inv := fun ⟨_, _⟩ => rfl }
  let eDSqd := (purelyCoreSubsetEquivPi (F := F) IsSQD).trans
    (Equiv.piCongrLeft'
      (fun m : { m : F[X] // IsSQD m ∧ (IsLin m ∨ IsIRR m ∨ IsSQR m ∨ IsSQD m) } =>
        { T_m : Set (Matrix (Fin 2) (Fin 2) F) // T_m ⊆ minpolyClass F m.1 ∧ IsCore T_m })
      eSqdEquiv)
  have hd_prod :
      d = ∏ m : { m : F[X] // IsSQD m },
        Nat.card { T_m : Set (Matrix (Fin 2) (Fin 2) F) //
          T_m ⊆ minpolyClass F m.1 ∧ IsCore T_m } := by
    change Nat.card { T : Set (Matrix (Fin 2) (Fin 2) F) // T ⊆ D ∧ IsPurelyCore T } = _
    rw [Nat.card_congr eDSqd, Nat.card_pi]
    rfl
  have hD_prod :
      Nat.card { T : Set (Matrix (Fin 2) (Fin 2) F) // T ⊆ D } =
        ∏ m : { m : F[X] // IsSQD m },
          Nat.card { T_m : Set (Matrix (Fin 2) (Fin 2) F) // T_m ⊆ minpolyClass F m.1 } := by
    rw [Nat.card_congr sqdSubsetEquivPi, Nat.card_pi]
  have hcard_sqd : Fintype.card { m : F[X] // IsSQD m } = k := by
    rw [← Nat.card_eq_fintype_card, natCard_subtype_eq_ncard]
    exact ncard_isSQD_eq_div
  have hd_ratio :
      (d : ℝ) / (Nat.card { T : Set (Matrix (Fin 2) (Fin 2) F) // T ⊆ D } : ℝ) =
        (asymptoticRho q) ^ k := by
    rw [hd_prod, hD_prod, Nat.cast_prod, Nat.cast_prod, ← Finset.prod_div_distrib]
    simp_rw [fun m : { m : F[X] // IsSQD m } => asymptoticRho_eq_prob m.2]
    rw [Finset.prod_const, Finset.card_univ, hcard_sqd]
  have hc_pos : 0 < c := by
    change 0 < Nat.card { S : Set (Matrix (Fin 2) (Fin 2) F) // IsPurelyCore S }
    rw [natCard_isPurelyCore_eq_purelyCoreTotalFormula]
    exact purelyCoreTotalFormula_pos hq
  have hc0_pos : 0 < c0 := Nat.pos_of_ne_zero fun h => by
    rw [h, zero_mul] at hc_eq; omega
  have hd_pos : 0 < d := Nat.pos_of_ne_zero fun h => by
    rw [h, mul_zero] at hc_eq; omega
  have hd_le : d ≤ Nat.card { T : Set (Matrix (Fin 2) (Fin 2) F) // T ⊆ D } := by omega
  have hc_real_pos : (0 : ℝ) < (c : ℝ) := by exact_mod_cast hc_pos
  have hc0_real_ne : (c0 : ℝ) ≠ 0 := by exact_mod_cast hc0_pos.ne'
  have hd_real_ne : (d : ℝ) ≠ 0 := by exact_mod_cast hd_pos.ne'
  have hD_real_ne :
      (Nat.card { T : Set (Matrix (Fin 2) (Fin 2) F) // T ⊆ D } : ℝ) ≠ 0 := by
    exact_mod_cast (lt_of_lt_of_le hd_pos hd_le).ne'
  have hc'_real_le :
      (c' : ℝ) ≤ (c0 : ℝ) *
        ((Nat.card { T : Set (Matrix (Fin 2) (Fin 2) F) // T ⊆ D } : ℝ) - (d : ℝ)) := by
    have h := (Nat.cast_le (α := ℝ)).mpr hc'_le
    rwa [Nat.cast_mul, Nat.cast_sub hd_le] at h
  have hratio_le : (c' : ℝ) / (c : ℝ) ≤ 1 / (asymptoticRho q) ^ k - 1 := by
    have hc_real : (c : ℝ) = (c0 : ℝ) * (d : ℝ) := by exact_mod_cast hc_eq
    calc
      (c' : ℝ) / (c : ℝ)
          ≤ ((c0 : ℝ) *
              ((Nat.card { T : Set (Matrix (Fin 2) (Fin 2) F) // T ⊆ D } : ℝ) - (d : ℝ))) /
              ((c0 : ℝ) * (d : ℝ)) := by
            rw [hc_real]
            exact div_le_div_of_nonneg_right hc'_real_le (by positivity)
      _ = (Nat.card { T : Set (Matrix (Fin 2) (Fin 2) F) // T ⊆ D } : ℝ) / (d : ℝ) - 1 := by
            field_simp [hc0_real_ne, hd_real_ne]
      _ = 1 / ((d : ℝ) /
            (Nat.card { T : Set (Matrix (Fin 2) (Fin 2) F) // T ⊆ D } : ℝ)) - 1 := by
            field_simp [hd_real_ne, hD_real_ne]
      _ = 1 / (asymptoticRho q) ^ k - 1 := by rw [hd_ratio]
  have hlt := hratio_le.trans_lt (inv_asymptoticRho_pow_sub_one_lt hq)
  exact (div_lt_iff₀ hc_real_pos).mp hlt

end AsymptoticTheorem

section AsymptoticMainTheorem

private lemma natCard_isCore_eq_add {F : Type*} [Field F] [Finite F] :
    Nat.card { S : Set (Matrix (Fin 2) (Fin 2) F) // IsCore S } =
      Nat.card { S : Set (Matrix (Fin 2) (Fin 2) F) // IsPurelyCore S } +
        Nat.card { S : Set (Matrix (Fin 2) (Fin 2) F) // IsCore S ∧ ¬ IsPurelyCore S } := by
  classical
  let e : { S : Set (Matrix (Fin 2) (Fin 2) F) // IsCore S } ≃
      { S : Set (Matrix (Fin 2) (Fin 2) F) // IsPurelyCore S } ⊕
        { S : Set (Matrix (Fin 2) (Fin 2) F) // IsCore S ∧ ¬ IsPurelyCore S } :=
    { toFun := fun ⟨S, hc⟩ =>
        if hpc : IsPurelyCore S then .inl ⟨S, hpc⟩ else .inr ⟨S, hc, hpc⟩
      invFun := Sum.elim (fun ⟨S, hpc⟩ => ⟨S, isCore_of_isPurelyCore hpc⟩)
        (fun ⟨S, hc, _⟩ => ⟨S, hc⟩)
      left_inv := fun ⟨S, hc⟩ => by by_cases hpc : IsPurelyCore S <;> simp [hpc]
      right_inv := fun x => by rcases x with ⟨S, hpc⟩ | ⟨S, hc, hpc⟩ <;> simp [hpc] }
  rw [Nat.card_congr e, Nat.card_sum]

private lemma natCard_set_matrix_fin_two {F : Type*} [Fintype F] :
    Nat.card (Set (Matrix (Fin 2) (Fin 2) F)) = 2 ^ (Fintype.card F ^ 4) := by
  classical
  let e : Set (Matrix (Fin 2) (Fin 2) F) ≃ (Matrix (Fin 2) (Fin 2) F → Bool) :=
    { toFun := fun S A => decide (A ∈ S)
      invFun := fun f => { A | f A = true }
      left_inv := fun S => Set.ext fun A => by simp
      right_inv := fun f => funext fun A => by cases h : f A <;> simp [h] }
  rw [Nat.card_congr e, Nat.card_fun, Nat.card_eq_fintype_card, Fintype.card_bool,
    Nat.card_eq_fintype_card]
  change 2 ^ Fintype.card (Fin 2 → Fin 2 → F) = 2 ^ (Fintype.card F ^ 4)
  rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_fin]
  ring_nf

private lemma natCard_isPurelyCore_le_isCore {F : Type*} [Field F] [Finite F] :
    Nat.card { S : Set (Matrix (Fin 2) (Fin 2) F) // IsPurelyCore S } ≤
      Nat.card { S : Set (Matrix (Fin 2) (Fin 2) F) // IsCore S } := by
  rw [natCard_isCore_eq_add]
  exact Nat.le_add_right _ _

private lemma natCard_isCore_le_set {F : Type*} [Field F] [Finite F] :
    Nat.card { S : Set (Matrix (Fin 2) (Fin 2) F) // IsCore S } ≤
      Nat.card (Set (Matrix (Fin 2) (Fin 2) F)) :=
  Nat.card_le_card_of_injective (fun S => S.1) Subtype.val_injective

/-- `Theorem \ref{Asymptotic main thm}` (parts 1–3): for every `ε > 0`, there exists `N` such
that for every finite field `F` of cardinality at least `N`, the proportions of purely core
subsets among all subsets, purely core subsets among core subsets, and core subsets among all
subsets of `M_2(F)` are all within `ε` of `1`. -/
theorem theorem_asymptotic_main.{u} :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ (F : Type u) [Field F] [Fintype F], N ≤ Fintype.card F →
      |(Nat.card { S : Set (Matrix (Fin 2) (Fin 2) F) // IsPurelyCore S } : ℝ) /
          (Nat.card (Set (Matrix (Fin 2) (Fin 2) F)) : ℝ) - 1| < ε ∧
        |(Nat.card { S : Set (Matrix (Fin 2) (Fin 2) F) // IsPurelyCore S } : ℝ) /
          (Nat.card { S : Set (Matrix (Fin 2) (Fin 2) F) // IsCore S } : ℝ) - 1| < ε ∧
        |(Nat.card { S : Set (Matrix (Fin 2) (Fin 2) F) // IsCore S } : ℝ) /
          (Nat.card (Set (Matrix (Fin 2) (Fin 2) F)) : ℝ) - 1| < ε := by
  intro ε hε
  obtain ⟨N1, hN1⟩ :=
    Metric.tendsto_atTop.mp tendsto_purelyCoreTotalFormula_div_two_pow_pow_four ε hε
  obtain ⟨N2, hN2⟩ :=
    Metric.tendsto_atTop.mp tendsto_inv_two_pow_sq_sub_self_div_two ε hε
  refine ⟨max 2 (max N1 N2), fun F _ _ hcard => ?_⟩
  have hq : 2 ≤ Fintype.card F := le_trans (le_max_left _ _) hcard
  have h1N : N1 ≤ Fintype.card F :=
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hcard)
  have h2N : N2 ≤ Fintype.card F :=
    le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hcard)
  have hpart1_raw :
      |(purelyCoreTotalFormula (Fintype.card F) : ℝ) / (2 : ℝ) ^ (Fintype.card F ^ 4) - 1| <
        ε := by
    simpa [Real.dist_eq] using hN1 (Fintype.card F) h1N
  have hinv_lt : 1 / (2 : ℝ) ^ ((Fintype.card F ^ 2 - Fintype.card F) / 2) < ε := by
    have h := hN2 (Fintype.card F) h2N
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h
    exact h
  have hpc_eq :
      (Nat.card { S : Set (Matrix (Fin 2) (Fin 2) F) // IsPurelyCore S } : ℝ) =
        (purelyCoreTotalFormula (Fintype.card F) : ℝ) := by
    rw [natCard_isPurelyCore_eq_purelyCoreTotalFormula]
  have hset_eq :
      (Nat.card (Set (Matrix (Fin 2) (Fin 2) F)) : ℝ) = (2 : ℝ) ^ (Fintype.card F ^ 4) := by
    rw [natCard_set_matrix_fin_two]
    push_cast
    rfl
  have hpart1 :
      |(Nat.card { S : Set (Matrix (Fin 2) (Fin 2) F) // IsPurelyCore S } : ℝ) /
          (Nat.card (Set (Matrix (Fin 2) (Fin 2) F)) : ℝ) - 1| < ε := by
    simpa only [hpc_eq, hset_eq] using hpart1_raw
  let c : ℝ := Nat.card { S : Set (Matrix (Fin 2) (Fin 2) F) // IsPurelyCore S }
  let c' : ℝ := Nat.card { S : Set (Matrix (Fin 2) (Fin 2) F) // IsCore S ∧ ¬ IsPurelyCore S }
  have hc_pos : 0 < c := by
    dsimp [c]
    rw [natCard_isPurelyCore_eq_purelyCoreTotalFormula]
    exact_mod_cast purelyCoreTotalFormula_pos hq
  have hc'_nonneg : 0 ≤ c' := by positivity
  have hcore_eq :
      (Nat.card { S : Set (Matrix (Fin 2) (Fin 2) F) // IsCore S } : ℝ) = c + c' := by
    dsimp [c, c']
    exact_mod_cast natCard_isCore_eq_add (F := F)
  have hcc'_pos : 0 < c + c' := add_pos_of_pos_of_nonneg hc_pos hc'_nonneg
  have hpart2 :
      |(Nat.card { S : Set (Matrix (Fin 2) (Fin 2) F) // IsPurelyCore S } : ℝ) /
          (Nat.card { S : Set (Matrix (Fin 2) (Fin 2) F) // IsCore S } : ℝ) - 1| < ε := by
    rw [hcore_eq]
    change |c / (c + c') - 1| < ε
    have heq : c / (c + c') - 1 = -(c' / (c + c')) := by
      have hne : c + c' ≠ 0 := hcc'_pos.ne'
      field_simp [hne]
      ring
    rw [heq, abs_neg, abs_of_nonneg (div_nonneg hc'_nonneg hcc'_pos.le)]
    have hle1 : c' / (c + c') ≤ c' / c := by
      by_cases hc'0 : c' = 0
      · simp [hc'0]
      · exact div_le_div_of_nonneg_left hc'_nonneg hc_pos (le_add_of_nonneg_right hc'_nonneg)
    have hlt2 : c' / c < 1 / (2 : ℝ) ^ ((Fintype.card F ^ 2 - Fintype.card F) / 2) := by
      rw [div_lt_iff₀ hc_pos]
      exact asymptotic_core_not_purelyCore_lt
    exact (hle1.trans_lt hlt2).trans hinv_lt
  have hpart3 :
      |(Nat.card { S : Set (Matrix (Fin 2) (Fin 2) F) // IsCore S } : ℝ) /
          (Nat.card (Set (Matrix (Fin 2) (Fin 2) F)) : ℝ) - 1| < ε := by
    have htot_pos : (0 : ℝ) < (Nat.card (Set (Matrix (Fin 2) (Fin 2) F)) : ℝ) := by
      rw [hset_eq]; positivity
    have hle_pc :
        (Nat.card { S : Set (Matrix (Fin 2) (Fin 2) F) // IsPurelyCore S } : ℝ) ≤
          (Nat.card { S : Set (Matrix (Fin 2) (Fin 2) F) // IsCore S } : ℝ) := by
      exact_mod_cast natCard_isPurelyCore_le_isCore (F := F)
    have hle_tot :
        (Nat.card { S : Set (Matrix (Fin 2) (Fin 2) F) // IsCore S } : ℝ) ≤
          (Nat.card (Set (Matrix (Fin 2) (Fin 2) F)) : ℝ) := by
      exact_mod_cast natCard_isCore_le_set (F := F)
    have hdiv_le :
        (Nat.card { S : Set (Matrix (Fin 2) (Fin 2) F) // IsPurelyCore S } : ℝ) /
            (Nat.card (Set (Matrix (Fin 2) (Fin 2) F)) : ℝ) ≤
          (Nat.card { S : Set (Matrix (Fin 2) (Fin 2) F) // IsCore S } : ℝ) /
            (Nat.card (Set (Matrix (Fin 2) (Fin 2) F)) : ℝ) :=
      div_le_div_of_nonneg_right hle_pc htot_pos.le
    have hdiv_le1 :
        (Nat.card { S : Set (Matrix (Fin 2) (Fin 2) F) // IsCore S } : ℝ) /
            (Nat.card (Set (Matrix (Fin 2) (Fin 2) F)) : ℝ) ≤ 1 :=
      (div_le_one htot_pos).mpr hle_tot
    have hdiv_pc_le1 :
        (Nat.card { S : Set (Matrix (Fin 2) (Fin 2) F) // IsPurelyCore S } : ℝ) /
            (Nat.card (Set (Matrix (Fin 2) (Fin 2) F)) : ℝ) ≤ 1 :=
      hdiv_le.trans hdiv_le1
    rw [abs_of_nonpos (sub_nonpos.mpr hdiv_le1), neg_sub]
    rw [abs_of_nonpos (sub_nonpos.mpr hdiv_pc_le1), neg_sub] at hpart1
    linarith
  exact ⟨hpart1, hpart2, hpart3⟩

/-- Every prime power `q` is the cardinality of a finite field (`GaloisField p k`). -/
theorem exists_finiteField_of_isPrimePow {q : ℕ} (hq : IsPrimePow q) :
    ∃ (F : Type) (_ : Field F) (_ : Fintype F), Fintype.card F = q := by
  obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff q).mp hq
  have : Fact p.Prime := ⟨hp⟩
  let instFintype : Fintype (GaloisField p k) := Fintype.ofFinite _
  refine ⟨GaloisField p k, inferInstance, instFintype, ?_⟩
  rw [← @Nat.card_eq_fintype_card (GaloisField p k) instFintype, GaloisField.card p k hk.ne']

/-- Prime-power `Filter.Tendsto` corollary of `Theorem \ref{Asymptotic main thm}` for any
family of finite fields parameterized by prime powers. -/
theorem theorem_asymptotic_main_tendsto_primePow.{u}
    (F : ∀ q : ℕ, IsPrimePow q → Type u)
    [∀ q hq, Field (F q hq)] [∀ q hq, Fintype (F q hq)]
    (hcard : ∀ q hq, Fintype.card (F q hq) = q) :
    Filter.Tendsto
        (fun q : { q : ℕ // IsPrimePow q } =>
          (Nat.card { S : Set (Matrix (Fin 2) (Fin 2) (F q.1 q.2)) //
            IsPurelyCore S } : ℝ) /
            (Nat.card (Set (Matrix (Fin 2) (Fin 2) (F q.1 q.2))) : ℝ))
        (Filter.comap Subtype.val Filter.atTop) (nhds 1) ∧
      Filter.Tendsto
        (fun q : { q : ℕ // IsPrimePow q } =>
          (Nat.card { S : Set (Matrix (Fin 2) (Fin 2) (F q.1 q.2)) //
            IsPurelyCore S } : ℝ) /
            (Nat.card { S : Set (Matrix (Fin 2) (Fin 2) (F q.1 q.2)) //
              IsCore S } : ℝ))
        (Filter.comap Subtype.val Filter.atTop) (nhds 1) ∧
      Filter.Tendsto
        (fun q : { q : ℕ // IsPrimePow q } =>
          (Nat.card { S : Set (Matrix (Fin 2) (Fin 2) (F q.1 q.2)) //
            IsCore S } : ℝ) /
            (Nat.card (Set (Matrix (Fin 2) (Fin 2) (F q.1 q.2))) : ℝ))
        (Filter.comap Subtype.val Filter.atTop) (nhds 1) := by
  simp only [Metric.tendsto_nhds, Real.dist_eq]
  refine ⟨?_, ?_, ?_⟩ <;> intro ε hε <;> obtain ⟨N, hN⟩ := theorem_asymptotic_main.{u} ε hε <;>
    refine Filter.eventually_comap.mpr (Filter.eventually_atTop.mpr ⟨N, fun n hn q hqn => ?_⟩) <;>
    have hcardq : N ≤ Fintype.card (F q.1 q.2) := by rw [hcard, hqn]; exact hn
  · exact (hN (F q.1 q.2) hcardq).1
  · exact (hN (F q.1 q.2) hcardq).2.1
  · exact (hN (F q.1 q.2) hcardq).2.2

/-- Prime-power `Filter.Tendsto` corollary of `Theorem \ref{Asymptotic main thm}` along
`GaloisField p k` as `k → ∞`. -/
theorem theorem_asymptotic_main_tendsto_galoisField (p : ℕ) [Fact p.Prime] :
    Filter.Tendsto
        (fun k : ℕ =>
          (Nat.card { S : Set (Matrix (Fin 2) (Fin 2) (GaloisField p k)) //
            IsPurelyCore S } : ℝ) /
            (Nat.card (Set (Matrix (Fin 2) (Fin 2) (GaloisField p k))) : ℝ))
        Filter.atTop (nhds 1) ∧
      Filter.Tendsto
        (fun k : ℕ =>
          (Nat.card { S : Set (Matrix (Fin 2) (Fin 2) (GaloisField p k)) //
            IsPurelyCore S } : ℝ) /
            (Nat.card { S : Set (Matrix (Fin 2) (Fin 2) (GaloisField p k)) //
              IsCore S } : ℝ))
        Filter.atTop (nhds 1) ∧
      Filter.Tendsto
        (fun k : ℕ =>
          (Nat.card { S : Set (Matrix (Fin 2) (Fin 2) (GaloisField p k)) //
            IsCore S } : ℝ) /
            (Nat.card (Set (Matrix (Fin 2) (Fin 2) (GaloisField p k))) : ℝ))
        Filter.atTop (nhds 1) := by
  have : ∀ k : ℕ, Fintype (GaloisField p k) := fun k => Fintype.ofFinite _
  have hpow : ∀ N : ℕ, ∃ K : ℕ, ∀ k ≥ K, 1 ≤ k ∧ N ≤ p ^ k := fun N => by
    refine ⟨max 1 N, fun k hk => ⟨le_trans (le_max_left _ _) hk, ?_⟩⟩
    have hNk : N ≤ k := le_trans (le_max_right _ _) hk
    have hkp : k ≤ p ^ k := (Nat.lt_pow_self (Fact.out : p.Prime).one_lt).le
    exact hNk.trans hkp
  simp only [Metric.tendsto_atTop, Real.dist_eq]
  refine ⟨?_, ?_, ?_⟩ <;> intro ε hε <;> obtain ⟨N, hN⟩ := theorem_asymptotic_main.{0} ε hε <;>
    obtain ⟨K, hK⟩ := hpow N <;> refine ⟨K, fun k hk => ?_⟩ <;>
    have hk1 : k ≠ 0 := by have := (hK k hk).1; omega
  · have hcard : N ≤ Fintype.card (GaloisField p k) := by
      rw [← Nat.card_eq_fintype_card, GaloisField.card p k hk1]; exact (hK k hk).2
    exact (hN (GaloisField p k) hcard).1
  · have hcard : N ≤ Fintype.card (GaloisField p k) := by
      rw [← Nat.card_eq_fintype_card, GaloisField.card p k hk1]; exact (hK k hk).2
    exact (hN (GaloisField p k) hcard).2.1
  · have hcard : N ≤ Fintype.card (GaloisField p k) := by
      rw [← Nat.card_eq_fintype_card, GaloisField.card p k hk1]; exact (hK k hk).2
    exact (hN (GaloisField p k) hcard).2.2

end AsymptoticMainTheorem

end Papers.arxiv_2405_04106
