module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Igor Sedlár, "Completeness of Finitely
   Weighted Kleene Algebra With Tests", arXiv:2407.07570, https://arxiv.org/abs/2407.07570, DOI:
   https://doi.org/10.1007/978-3-031-62687-6_14. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_07570.GuardedSums

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators

/-!
# Proper Guarded Expressions and Lemma 5 (`lem:proper`)

This module formalizes Definition 11 (`main.tex:647-649`) and Lemma 5 (`lem:proper`,
`main.tex:651-666`) of Igor Sedlár, *Completeness of Finitely Weighted Kleene Algebra With Tests*
(`arXiv:2407.07570`), proving that proper guarded sums (`ℒ(g) = liftGuarded (𝒢(g))`) are closed
under all guarded-sum operations (`[1]`, `[0]`, `[+]`, `[⊙ t]`, `[·]`, and repaired `[*]`) for
every finite `CopiSemiring S` and finite `Φ`.

## Main definitions

* `GuardedExpr.IsProper`, `GuardedSum.IsProper`: properness `ℒ(g) = liftGuarded (𝒢(g))`
  (`main.tex:647-649`).

## Main results

* `GuardedSum.IsProper.stdLang_eq`: proper guarded sums satisfy `ℒ(gs) = liftGuarded (𝒢(gs))`.
* `isProper_zero`, `isProper_atom`, `isProper_ext_char`: properness of base guarded expressions.
* `isProper_gOne`, `isProper_gZero`, `isProper_gAdd`, `isProper_gSact`, `isProper_gMul`,
  `isProper_gStarSingle`, `isProper_coalescedLoopExpr`, `isProper_gStar` (**Lemma 5**,
  `lem:proper`, `main.tex:651-653`).
-/

public section

namespace Papers.arxiv_2407_07570

open scoped Computability

/-! ### Definition 11: Proper Guarded Expressions and Guarded Sums (`main.tex:647-649`) -/

section ProperDef

variable {α Φ S : Type*} [Fintype Φ] [CopiSemiring S] [Fintype S]

/-- **Definition 11 (`main.tex:647-649`)**: A guarded expression `g` is *proper* if its standard
formal power series `ℒ(g)` coincides with the lifted guarded language `liftGuarded (𝒢(g))`. -/
def GuardedExpr.IsProper (g : GuardedExpr α Φ S) : Prop :=
  stdLang CopiSemiring.add_idem g.toKAExp =
    liftGuarded (stdGuardedLang CopiSemiring.add_idem (kaToKAT g.toKAExp))

/-- A guarded sum is *proper* if every term in the sum is proper (`main.tex:647-649`). -/
def GuardedSum.IsProper (gs : GuardedSum α Φ S) : Prop :=
  ∀ g ∈ gs, g.IsProper

/-- Constructor for `GuardedSum.IsProper` from pointwise properness of terms. -/
theorem GuardedSum.isProper_of_forall {gs : GuardedSum α Φ S} (h : ∀ g ∈ gs, g.IsProper) :
    gs.IsProper := h

/-- Any proper guarded sum satisfies `ℒ(gs) = liftGuarded (𝒢(gs))`. -/
theorem GuardedSum.IsProper.stdLang_eq {gs : GuardedSum α Φ S} (h : gs.IsProper) :
    stdLang CopiSemiring.add_idem gs.toKAExp =
      liftGuarded (stdGuardedLang CopiSemiring.add_idem (kaToKAT gs.toKAExp)) := by
  rw [GuardedSum.stdLang_toKAExp, GuardedSum.stdGuardedLang_toKAExp]
  induction gs with
  | nil => simp only [List.map_nil, List.sum_nil, liftGuarded_zero]
  | cons g gs ih =>
    simp only [List.map_cons, List.sum_cons, liftGuarded_add]
    rw [h g (List.mem_cons_self ..), ih (fun g' hg' ↦ h g' (List.mem_cons_of_mem g hg'))]

end ProperDef

/-! ### Private Helpers: Join-Commutation, `IsEmpty Φ`, and Mid-Support -/

section ProperHelpers

/-- In a finite idempotent copo-semiring, finite sums commute with `finSup` (joins commute with
joins). -/
private lemma sum_finSup_eq_finSup_sum {S ι κ : Type*} [CopoSemiring S] [Finite S]
    (hidem : ∀ a : S, a + a = a) (t : Finset ι) (f : ι → κ → S) :
    (∑ i ∈ t, finSup (fun k ↦ f i k)) = finSup (fun k ↦ ∑ i ∈ t, f i k) := by
  refine le_antisymm ?_ ?_
  · refine copo_sum_le_of_idem hidem fun i hi ↦ ?_
    refine finSup_le hidem fun k ↦ ?_
    exact (copo_single_le_sum (f := fun j ↦ f j k) hi).trans
      (le_finSup (fun m ↦ ∑ j ∈ t, f j m) k)
  · refine finSup_le hidem fun k ↦ ?_
    exact copo_sum_le_sum fun i _ ↦ le_finSup (fun m ↦ f i m) k

private lemma stdGuardedLang_kaToKAT_zero {α Φ S : Type*} [CopoSemiring S] [Fintype S]
    (hidem : ∀ a : S, a + a = a) :
    stdGuardedLang (α := α) (Φ := Φ) hidem (kaToKAT (.zero : KAExp (α ⊕ Lit Φ) S)) = 0 := by
  let _inst := GuardedSeries.kleeneSAlgebraWithTestsOfIdem (α := α) (Φ := Φ) hidem
  rw [stdGuardedLang_eq_evalKAT, evalKAT_kaToKAT, evalKA_zero]

private lemma stdGuardedLang_kaToKAT_one {α Φ S : Type*} [CopoSemiring S] [Fintype S]
    (hidem : ∀ a : S, a + a = a) :
    stdGuardedLang (α := α) (Φ := Φ) hidem (kaToKAT (.one : KAExp (α ⊕ Lit Φ) S)) = 1 := by
  let _inst := GuardedSeries.kleeneSAlgebraWithTestsOfIdem (α := α) (Φ := Φ) hidem
  rw [stdGuardedLang_eq_evalKAT, evalKAT_kaToKAT, evalKA_one]

private lemma stdGuardedLang_kaToKAT_char_inl {α Φ S : Type*} [CopoSemiring S] [Fintype S]
    (hidem : ∀ a : S, a + a = a) (a : α) :
    stdGuardedLang (α := α) (Φ := Φ) hidem (kaToKAT (.char (.inl a) : KAExp (α ⊕ Lit Φ) S)) =
      stdGuardedAct a := by
  let _inst := GuardedSeries.kleeneSAlgebraWithTestsOfIdem (α := α) (Φ := Φ) hidem
  rw [stdGuardedLang_eq_evalKAT, evalKAT_kaToKAT, evalKA_char]

private lemma stdGuardedLang_kaToKAT_add {α Φ S : Type*} [CopoSemiring S] [Fintype S]
    (hidem : ∀ a : S, a + a = a) (e₁ e₂ : KAExp (α ⊕ Lit Φ) S) :
    stdGuardedLang hidem (kaToKAT (.add e₁ e₂)) =
      stdGuardedLang hidem (kaToKAT e₁) + stdGuardedLang hidem (kaToKAT e₂) := by
  let _inst := GuardedSeries.kleeneSAlgebraWithTestsOfIdem (α := α) (Φ := Φ) hidem
  rw [stdGuardedLang_eq_evalKAT, stdGuardedLang_eq_evalKAT, stdGuardedLang_eq_evalKAT,
    evalKAT_kaToKAT, evalKA_add, ← evalKAT_kaToKAT, ← evalKAT_kaToKAT]

private lemma stdGuardedLang_kaToKAT_mul {α Φ S : Type*} [CopoSemiring S] [Fintype S]
    (hidem : ∀ a : S, a + a = a) (e₁ e₂ : KAExp (α ⊕ Lit Φ) S) :
    stdGuardedLang hidem (kaToKAT (.mul e₁ e₂)) =
      stdGuardedLang hidem (kaToKAT e₁) * stdGuardedLang hidem (kaToKAT e₂) := by
  let _inst := GuardedSeries.kleeneSAlgebraWithTestsOfIdem (α := α) (Φ := Φ) hidem
  rw [stdGuardedLang_eq_evalKAT, stdGuardedLang_eq_evalKAT, stdGuardedLang_eq_evalKAT,
    evalKAT_kaToKAT, evalKA_mul, ← evalKAT_kaToKAT, ← evalKAT_kaToKAT]

private lemma stdGuardedLang_kaToKAT_sact {α Φ S : Type*} [CopoSemiring S] [Fintype S]
    (hidem : ∀ a : S, a + a = a) (e : KAExp (α ⊕ Lit Φ) S) (s : S) :
    stdGuardedLang hidem (kaToKAT (.sact e s)) =
      (stdGuardedLang hidem (kaToKAT e)).smulRight s := by
  let _inst := GuardedSeries.kleeneSAlgebraWithTestsOfIdem (α := α) (Φ := Φ) hidem
  rw [stdGuardedLang_eq_evalKAT, stdGuardedLang_eq_evalKAT, evalKAT_kaToKAT, evalKA_sact,
    ← evalKAT_kaToKAT]
  rfl

private lemma stdGuardedLang_kaToKAT_star {α Φ S : Type*} [CopoSemiring S] [Fintype S]
    (hidem : ∀ a : S, a + a = a) (e : KAExp (α ⊕ Lit Φ) S) :
    stdGuardedLang hidem (kaToKAT (.star e)) =
      GuardedSeries.kstar (stdGuardedLang hidem (kaToKAT e)) := by
  let _inst := GuardedSeries.kleeneSAlgebraWithTestsOfIdem (α := α) (Φ := Φ) hidem
  rw [stdGuardedLang_eq_evalKAT, stdGuardedLang_eq_evalKAT, evalKAT_kaToKAT, evalKA_star,
    ← evalKAT_kaToKAT]
  rfl

/-- When `Φ` is empty, every word over `α ⊕ Lit Φ` is the word of a unique guarded string, and
`liftGuarded` is a Kleene `S`-algebra isomorphism; hence `ℒ(e) = liftGuarded (𝒢(e))` for every
`e : KAExp (α ⊕ Lit Φ) S`. -/
private lemma stdLang_eq_liftGuarded_of_isEmpty {α Φ S : Type*} [Fintype Φ] [IsEmpty Φ]
    [CopiSemiring S] [Fintype S] (e : KAExp (α ⊕ Lit Φ) S) :
    stdLang CopiSemiring.add_idem e =
      liftGuarded (stdGuardedLang CopiSemiring.add_idem (kaToKAT e)) := by
  classical
  let G₀ : Atom Φ := fun p ↦ (IsEmpty.false p).elim
  have hG_eq : ∀ G : Atom Φ, G = G₀ := fun G ↦ funext fun p ↦ (IsEmpty.false p).elim
  have hG_word : ∀ G : Atom Φ, G.toWord α = [] := by
    intro G
    have hlen := Atom.length_toWord α G
    rw [Fintype.card_eq_zero] at hlen
    exact List.eq_nil_of_length_eq_zero hlen
  have htoWord_eq : ∀ σ : GuardedString α Φ,
      σ.toWord = σ.steps.map fun p ↦ (Sum.inl p.1 : α ⊕ Lit Φ) := by
    intro σ
    cases σ with | mk h s =>
    induction s generalizing h with
    | nil => rw [GuardedString.toWord_nil, hG_word]; rfl
    | cons p ps ih =>
      rw [GuardedString.toWord_cons, hG_word, List.nil_append, List.map_cons, ih p.2]
  have hsurj : ∀ w : List (α ⊕ Lit Φ), ∃ σ : GuardedString α Φ, σ.toWord = w := by
    intro w
    induction w with
    | nil => exact ⟨GuardedString.ofAtom G₀, by rw [htoWord_eq]; rfl⟩
    | cons x xs ih =>
      cases x with
      | inr l =>
        cases l with
        | pos p => exact (IsEmpty.false p).elim
        | neg p => exact (IsEmpty.false p).elim
      | inl a =>
        obtain ⟨σ, hσ⟩ := ih
        refine ⟨⟨G₀, (a, G₀) :: σ.steps⟩, ?_⟩
        rw [htoWord_eq, List.map_cons, ← htoWord_eq, hσ]
  have hlift_one : liftGuarded (1 : GuardedSeries α Φ S) = 1 := by
    rw [liftGuarded_one]
    have huniv : (Finset.univ : Finset (Atom Φ)) = {G₀} := by
      ext G; simp only [Finset.mem_univ, Finset.mem_singleton, hG_eq G]
    rw [huniv, Finset.sum_singleton, hG_word, FPS.single_nil_one]
  have hlift_mul : ∀ r₁ r₂ : GuardedSeries α Φ S,
      liftGuarded (r₁ * r₂) = liftGuarded r₁ * liftGuarded r₂ := by
    intro r₁ r₂
    ext w
    obtain ⟨σ, rfl⟩ := hsurj w
    rw [liftGuarded_coeff_toWord, GuardedSeries.mul_coeff, FPS.mul_coeff]
    have hlen : σ.toWord.length = σ.steps.length := by rw [htoWord_eq, List.length_map]
    rw [hlen]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have ht : (σ.takePrefix k).toWord = σ.toWord.take k := by
      rw [htoWord_eq, htoWord_eq, GuardedString.takePrefix_steps, List.map_take]
    have hd : (σ.dropSuffix k).toWord = σ.toWord.drop k := by
      rw [htoWord_eq, htoWord_eq, GuardedString.dropSuffix_steps, List.map_drop]
    rw [← ht, ← hd, liftGuarded_coeff_toWord, liftGuarded_coeff_toWord]
  have hlift_pow : ∀ (r : GuardedSeries α Φ S) (n : ℕ),
      liftGuarded (r ^ n) = (liftGuarded r) ^ n := by
    intro r n
    induction n with
    | zero => rw [pow_zero, pow_zero, hlift_one]
    | succ n ih => rw [pow_succ, pow_succ, hlift_mul, ih]
  have hlift_kstar : ∀ r : GuardedSeries α Φ S,
      liftGuarded (GuardedSeries.kstar r) = FPS.kstar (liftGuarded r) := by
    intro r
    ext w
    obtain ⟨σ, rfl⟩ := hsurj w
    rw [liftGuarded_coeff_toWord, GuardedSeries.kstar_coeff, FPS.kstar_coeff]
    congr 1; funext n
    rw [← hlift_pow, liftGuarded_coeff_toWord]
  induction e with
  | zero => rw [stdLang_zero, stdGuardedLang_kaToKAT_zero, liftGuarded_zero]
  | one => rw [stdLang_one, stdGuardedLang_kaToKAT_one, hlift_one]
  | char x =>
    cases x with
    | inr l =>
      cases l with
      | pos p => exact (IsEmpty.false p).elim
      | neg p => exact (IsEmpty.false p).elim
    | inl a =>
      rw [stdLang_char, stdGuardedLang_kaToKAT_char_inl]
      ext w
      obtain ⟨σ, rfl⟩ := hsurj w
      rw [liftGuarded_coeff_toWord, FPS.single_coeff, stdGuardedAct_coeff]
      by_cases hsteps : ∃ H : Atom Φ, σ.steps = [(a, H)]
      · obtain ⟨H, hH⟩ := hsteps
        have hweq : σ.toWord = [Sum.inl a] := by rw [htoWord_eq, hH]; rfl
        have hex : ∃ H' : Atom Φ, σ.steps = [(a, H')] := ⟨H, hH⟩
        simp only [hweq, hex, ↓reduceIte]
      · have hwne : σ.toWord ≠ [Sum.inl a] := by
          intro hw
          rw [htoWord_eq] at hw
          cases hs : σ.steps with
          | nil => rw [hs] at hw; cases hw
          | cons p ps =>
            rw [hs, List.map_cons, List.cons.injEq, Sum.inl.injEq] at hw
            have hps : ps = [] := List.map_eq_nil_iff.1 hw.2
            exact hsteps ⟨p.2, by rw [hs, hps]; exact congrArg (fun x ↦ [x]) (Prod.ext hw.1 rfl)⟩
        simp only [hwne, hsteps, ↓reduceIte]
  | add e₁ e₂ ih₁ ih₂ =>
    rw [stdLang_add, stdGuardedLang_kaToKAT_add, liftGuarded_add, ih₁, ih₂]
  | mul e₁ e₂ ih₁ ih₂ =>
    rw [stdLang_mul, stdGuardedLang_kaToKAT_mul, hlift_mul, ih₁, ih₂]
  | sact e₁ s ih₁ =>
    rw [stdLang_sact, stdGuardedLang_kaToKAT_sact, liftGuarded_smulRight, ih₁]
  | star e₁ ih₁ =>
    rw [stdLang_star, stdGuardedLang_kaToKAT_star, hlift_kstar, ih₁]

/-- Left multiplication by a unit monomial `FPS.single v 1` shifts coefficients by prefix `v`. -/
private lemma fps_single_mul_coeff_append {β S : Type*} [CopoSemiring S]
    (v u : List β) (p : FPS β S) :
    (FPS.single v (1 : S) * p).coeff (v ++ u) = p.coeff u := by
  classical
  rw [FPS.mul_coeff, Finset.sum_eq_single v.length]
  · simp only [List.take_left, List.drop_left, FPS.single_coeff, ↓reduceIte, one_mul]
  · intro k hk hne
    by_cases htake : (v ++ u).take k = v
    · have hlen := congrArg List.length htake
      simp only [List.length_take, List.length_append] at hlen
      have hk' : k < (v ++ u).length + 1 := Finset.mem_range.1 hk
      simp only [List.length_append] at hk'
      exact absurd (by omega) hne
    · simp only [FPS.single_coeff, htake, ↓reduceIte, zero_mul]
  · intro hm; exact absurd (Finset.mem_range.2 (by simp only [List.length_append]; omega)) hm

/-- Left multiplication by `FPS.single v 1` vanishes off words starting with `v`. -/
private lemma fps_single_mul_coeff_ne {β S : Type*} [CopoSemiring S]
    (v w : List β) (p : FPS β S) (h : ∀ u, w ≠ v ++ u) :
    (FPS.single v (1 : S) * p).coeff w = 0 := by
  classical
  rw [FPS.mul_coeff]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  by_cases htake : w.take k = v
  · exfalso
    exact h (w.drop k) (by rw [← htake, List.take_append_drop])
  · simp only [FPS.single_coeff, htake, ↓reduceIte, zero_mul]

/-- Right multiplication by a unit monomial `FPS.single v 1` shifts coefficients by suffix `v`. -/
private lemma fps_mul_single_coeff_append {β S : Type*} [CopoSemiring S]
    (u v : List β) (p : FPS β S) :
    (p * FPS.single v (1 : S)).coeff (u ++ v) = p.coeff u := by
  classical
  rw [FPS.mul_coeff, Finset.sum_eq_single u.length]
  · simp only [List.take_left, List.drop_left, FPS.single_coeff, ↓reduceIte, mul_one]
  · intro k hk hne
    by_cases hdrop : (u ++ v).drop k = v
    · have hlen := congrArg List.length hdrop
      simp only [List.length_drop, List.length_append] at hlen
      have hk' : k < (u ++ v).length + 1 := Finset.mem_range.1 hk
      simp only [List.length_append] at hk'
      exact absurd (by omega) hne
    · simp only [FPS.single_coeff, hdrop, ↓reduceIte, mul_zero]
  · intro hm; exact absurd (Finset.mem_range.2 (by simp only [List.length_append]; omega)) hm

/-- Right multiplication by `FPS.single v 1` vanishes off words ending with `v`. -/
private lemma fps_mul_single_coeff_ne {β S : Type*} [CopoSemiring S]
    (v w : List β) (p : FPS β S) (h : ∀ u, w ≠ u ++ v) :
    (p * FPS.single v (1 : S)).coeff w = 0 := by
  classical
  rw [FPS.mul_coeff]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  by_cases hdrop : w.drop k = v
  · exfalso
    exact h (w.take k) (by rw [← hdrop, List.take_append_drop])
  · simp only [FPS.single_coeff, hdrop, ↓reduceIte, mul_zero]

/-- Wrapping `p` with `FPS.single v₁ 1` on the left and `FPS.single v₂ 1` on the right recovers
`p.coeff u` at `v₁ ++ u ++ v₂`. -/
private lemma fps_wrap_coeff_append {β S : Type*} [CopoSemiring S]
    (v₁ u v₂ : List β) (p : FPS β S) :
    (FPS.single v₁ (1 : S) * p * FPS.single v₂ 1).coeff (v₁ ++ u ++ v₂) = p.coeff u := by
  rw [fps_mul_single_coeff_append, fps_single_mul_coeff_append]

/-- Wrapping `p` with `FPS.single v₁ 1` and `FPS.single v₂ 1` vanishes off `v₁ ++ u ++ v₂`. -/
private lemma fps_wrap_coeff_ne {β S : Type*} [CopoSemiring S]
    (v₁ v₂ w : List β) (p : FPS β S) (h : ∀ u, w ≠ v₁ ++ u ++ v₂) :
    (FPS.single v₁ (1 : S) * p * FPS.single v₂ 1).coeff w = 0 := by
  classical
  rw [FPS.mul_coeff]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  by_cases hdrop : w.drop k = v₂
  · rw [fps_single_mul_coeff_ne v₁ (w.take k) p, zero_mul]
    intro u hu
    exact h u (by rw [← List.take_append_drop k w, hu, hdrop])
  · simp only [FPS.single_coeff, hdrop, ↓reduceIte, mul_zero]

/-- Moving scalar multiplication `smulRight` into the middle factor of a wrapped product. -/
private lemma fps_wrap_smulRight {β S : Type*} [CopoSemiring S]
    (v₁ v₂ : List β) (p : FPS β S) (s : S) :
    (FPS.single v₁ (1 : S) * p * FPS.single v₂ 1).smulRight s =
      FPS.single v₁ (1 : S) * p.smulRight s * FPS.single v₂ 1 := by
  ext w
  simp only [FPS.smulRight_coeff, FPS.mul_coeff, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [mul_assoc ((FPS.single v₁ 1).coeff _ * p.coeff _),
    mul_comm ((FPS.single v₂ 1).coeff (w.drop k)) s,
    ← mul_assoc ((FPS.single v₁ 1).coeff _ * p.coeff _),
    mul_assoc ((FPS.single v₁ 1).coeff _)]

/-- Mid-word support predicate: every word with nonzero coefficient in `p` is an interior word
`midToWord a rest`. -/
private def IsMidSupported {α Φ S : Type*} [Fintype Φ] [CopoSemiring S]
    (p : FPS (α ⊕ Lit Φ) S) : Prop :=
  ∀ u, p.coeff u ≠ 0 → ∃ (a : α) (rest : List (Atom Φ × α)), u = midToWord a rest

/-- When `Φ` is nonempty, any proper extended guarded expression `ext G e H s` has mid-supported
weighted interior `(stdLang _ e).smulRight s`. -/
private lemma midSupported_of_ext_isProper {α Φ S : Type*} [Fintype Φ] [Nonempty Φ]
    [CopiSemiring S] [Fintype S] {G H : Atom Φ} {e : KAExp (α ⊕ Lit Φ) S} {s : S}
    (hprop : (GuardedExpr.ext G e H s).IsProper) :
    IsMidSupported ((stdLang CopiSemiring.add_idem e).smulRight s) := by
  intro u hu
  let p := (stdLang CopiSemiring.add_idem e).smulRight s
  let r := stdGuardedLang CopiSemiring.add_idem (kaToKAT (GuardedExpr.ext G e H s).toKAExp)
  have hwrap : FPS.single (G.toWord α) 1 * p * FPS.single (H.toWord α) 1 = liftGuarded r := by
    have h1 : stdLang CopiSemiring.add_idem (GuardedExpr.ext G e H s).toKAExp =
        FPS.single (G.toWord α) 1 * p * FPS.single (H.toWord α) 1 := by
      simp only [GuardedExpr.toKAExp_ext, stdLang_sact, stdLang_mul, Atom.stdLang_toKAExp, p]
      exact fps_wrap_smulRight _ _ _ _
    rw [← h1]
    exact hprop
  have hnz : (liftGuarded r).coeff (G.toWord α ++ u ++ H.toWord α) ≠ 0 := by
    rw [← hwrap, fps_wrap_coeff_append]
    exact hu
  by_contra hnot
  have hno : ∀ σ : GuardedString α Φ, σ.toWord ≠ G.toWord α ++ u ++ H.toWord α := by
    intro σ hσ
    obtain ⟨_, _, a, rest, hu_eq, _⟩ := eq_midToWord_of_toWord_eq_append hσ
    exact hnot ⟨a, rest, hu_eq⟩
  exact hnz (liftGuarded_coeff_not_mem r hno)

/-- Characterization of coefficients of `r` when `liftGuarded r = G · p · H`. -/
private lemma coeff_of_liftGuarded_wrap {α Φ S : Type*} [Fintype Φ] [Nonempty Φ]
    [CopoSemiring S] {G H : Atom Φ} {p : FPS (α ⊕ Lit Φ) S} {r : GuardedSeries α Φ S}
    (hwrap : liftGuarded r = FPS.single (G.toWord α) 1 * p * FPS.single (H.toWord α) 1) :
    (∀ (a : α) (rest : List (Atom Φ × α)),
      r.coeff ⟨G, mkSteps a rest H⟩ = p.coeff (midToWord a rest)) ∧
    (∀ σ : GuardedString α Φ,
      (σ.steps = [] ∨ σ.head ≠ G ∨ σ.tail ≠ H) → r.coeff σ = 0) := by
  constructor
  · intro a rest
    rw [← liftGuarded_coeff_toWord r ⟨G, mkSteps a rest H⟩, hwrap, toWord_mkSteps,
      fps_wrap_coeff_append]
  · intro σ hcond
    rw [← liftGuarded_coeff_toWord r σ, hwrap]
    by_contra hnz
    have hex : ∃ u, σ.toWord = G.toWord α ++ u ++ H.toWord α := by
      by_contra hno
      push Not at hno
      exact hnz (fps_wrap_coeff_ne (G.toWord α) (H.toWord α) σ.toWord p hno)
    obtain ⟨u, hu⟩ := hex
    obtain ⟨hhead, htail, a, rest, _, hsteps⟩ := eq_midToWord_of_toWord_eq_append hu
    rcases hcond with hnil | hneG | hneH
    · exact mkSteps_ne_nil a rest H (hsteps.symm.trans hnil)
    · exact hneG hhead
    · exact hneH htail

/-- Helper: splitting `mkSteps a rest L` at index `k` with `1 ≤ k ≤ rest.length` splits `rest` at
`k - 1` into `r₁`, `(K, a₂)`, `r₂`. -/
private lemma mkSteps_split {α Φ : Type*} (G : Atom Φ) (a : α) (rest : List (Atom Φ × α))
    (L : Atom Φ) {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ rest.length) :
    ∃ (r₁ : List (Atom Φ × α)) (K : Atom Φ) (a₂ : α) (r₂ : List (Atom Φ × α)),
      r₁.length = k - 1 ∧
      rest = r₁ ++ (K, a₂) :: r₂ ∧
      (⟨G, mkSteps a rest L⟩ : GuardedString α Φ).takePrefix k = ⟨G, mkSteps a r₁ K⟩ ∧
      (⟨G, mkSteps a rest L⟩ : GuardedString α Φ).dropSuffix k = ⟨K, mkSteps a₂ r₂ L⟩ := by
  have hklt : k - 1 < rest.length := by omega
  let r₁ := rest.take (k - 1)
  have hr₁_len : r₁.length = k - 1 := List.length_take_of_le (by omega)
  have hdrop_ne : rest.drop (k - 1) ≠ [] := by
    intro hnil
    have hlen := congrArg List.length hnil
    simp only [List.length_drop, List.length_nil] at hlen
    omega
  cases hdrop : rest.drop (k - 1) with
  | nil => exact absurd hdrop hdrop_ne
  | cons p r₂ =>
    have hrest : rest = r₁ ++ p :: r₂ := by
      rw [← hdrop]
      exact (List.take_append_drop (k - 1) rest).symm
    have hmk : mkSteps a rest L = mkSteps a r₁ p.1 ++ mkSteps p.2 r₂ L := by
      rw [hrest, mkSteps_append]
    have hlen1 : (mkSteps a r₁ p.1).length = k := by rw [length_mkSteps, hr₁_len]; omega
    have htp : (⟨G, mkSteps a rest L⟩ : GuardedString α Φ).takePrefix k =
        ⟨G, mkSteps a r₁ p.1⟩ :=
      GuardedString.ext rfl
        (by simp only [GuardedString.takePrefix_steps, hmk, ← hlen1, List.take_left])
    refine ⟨r₁, p.1, p.2, r₂, hr₁_len, hrest, htp, ?_⟩
    exact GuardedString.ext
      (by simp only [GuardedString.dropSuffix_head, htp]; exact tail_mkSteps G p.1 a r₁)
      (by simp only [GuardedString.dropSuffix_steps, hmk, ← hlen1, List.drop_left])

/-- Key fusion lemma for mid-supported wrapped series: if `liftGuarded r₁ = G · p₁ · H` and
`liftGuarded r₂ = H · p₂ · L` with `p₁, p₂` mid-supported, then `p₁ · H · p₂` is mid-supported and
`G · (p₁ · H · p₂) · L = liftGuarded (r₁ * r₂)`. -/
private lemma liftGuarded_mul_of_midSupported {α Φ S : Type*} [Fintype Φ] [Nonempty Φ]
    [CopoSemiring S] {G H L : Atom Φ} {p₁ p₂ : FPS (α ⊕ Lit Φ) S}
    {r₁ r₂ : GuardedSeries α Φ S}
    (hm₁ : IsMidSupported p₁) (hm₂ : IsMidSupported p₂)
    (hw₁ : liftGuarded r₁ = FPS.single (G.toWord α) 1 * p₁ * FPS.single (H.toWord α) 1)
    (hw₂ : liftGuarded r₂ = FPS.single (H.toWord α) 1 * p₂ * FPS.single (L.toWord α) 1) :
    IsMidSupported (p₁ * FPS.single (H.toWord α) 1 * p₂) ∧
    FPS.single (G.toWord α) 1 * (p₁ * FPS.single (H.toWord α) 1 * p₂) *
      FPS.single (L.toWord α) 1 = liftGuarded (r₁ * r₂) := by
  classical
  have hc₁ := coeff_of_liftGuarded_wrap hw₁
  have hc₂ := coeff_of_liftGuarded_wrap hw₂
  let q : FPS (α ⊕ Lit Φ) S := p₁ * FPS.single (H.toWord α) 1 * p₂
  have hq_assoc : p₁ * FPS.single (H.toWord α) 1 * p₂ = p₁ * (FPS.single (H.toWord α) 1 * p₂) :=
    mul_assoc _ _ _
  have hmid_q : IsMidSupported q := by
    intro u hu
    change (p₁ * FPS.single (H.toWord α) 1 * p₂).coeff u ≠ 0 at hu
    rw [hq_assoc, FPS.mul_coeff] at hu
    obtain ⟨j, _, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero hu
    have h1 : p₁.coeff (u.take j) ≠ 0 := fun h0 ↦ hj (by rw [h0, zero_mul])
    have h2 : (FPS.single (H.toWord α) 1 * p₂).coeff (u.drop j) ≠ 0 :=
      fun h0 ↦ hj (by rw [h0, mul_zero])
    obtain ⟨a₁, r₁', hu₁⟩ := hm₁ (u.take j) h1
    have hex2 : ∃ u₂, u.drop j = H.toWord α ++ u₂ := by
      by_contra hno
      push Not at hno
      exact h2 (fps_single_mul_coeff_ne (H.toWord α) (u.drop j) p₂ hno)
    obtain ⟨u₂, hu₂⟩ := hex2
    rw [hu₂, fps_single_mul_coeff_append] at h2
    obtain ⟨a₂, r₂', hu₂'⟩ := hm₂ u₂ h2
    refine ⟨a₁, r₁' ++ (H, a₂) :: r₂', ?_⟩
    rw [← List.take_append_drop j u, hu₁, hu₂, hu₂', ← List.append_assoc, midToWord_append_atom]
  refine ⟨hmid_q, ?_⟩
  ext w
  by_cases hex : ∃ (a : α) (rest : List (Atom Φ × α)),
      w = (⟨G, mkSteps a rest L⟩ : GuardedString α Φ).toWord
  · obtain ⟨a, rest, rfl⟩ := hex
    rw [toWord_mkSteps, fps_wrap_coeff_append, ← toWord_mkSteps, liftGuarded_coeff_toWord,
      GuardedSeries.mul_coeff, hq_assoc, FPS.mul_coeff]
    let u := midToWord a rest
    let σ : GuardedString α Φ := ⟨G, mkSteps a rest L⟩
    let J := (Finset.range (u.length + 1)).filter fun j ↦
      p₁.coeff (u.take j) * (FPS.single (H.toWord α) 1 * p₂).coeff (u.drop j) ≠ 0
    let K := (Finset.range (σ.steps.length + 1)).filter fun k ↦
      r₁.coeff (σ.takePrefix k) * r₂.coeff (σ.dropSuffix k) ≠ 0
    have hsumJ : (∑ j ∈ Finset.range (u.length + 1),
        p₁.coeff (u.take j) * (FPS.single (H.toWord α) 1 * p₂).coeff (u.drop j)) =
        ∑ j ∈ J, p₁.coeff (u.take j) * (FPS.single (H.toWord α) 1 * p₂).coeff (u.drop j) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      split_ifs with h
      · rfl
      · push Not at h; exact h
    have hsumK : (∑ k ∈ Finset.range (σ.steps.length + 1),
        r₁.coeff (σ.takePrefix k) * r₂.coeff (σ.dropSuffix k)) =
        ∑ k ∈ K, r₁.coeff (σ.takePrefix k) * r₂.coeff (σ.dropSuffix k) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      split_ifs with h
      · rfl
      · push Not at h; exact h
    have hK_bounds : ∀ k ∈ K, 1 ≤ k ∧ k ≤ rest.length := by
      intro k hk
      simp only [K, Finset.mem_filter, Finset.mem_range] at hk
      have hk1 : 1 ≤ k := by
        by_contra h0
        have hk0 : k = 0 := by omega
        subst hk0
        have hnil : (σ.takePrefix 0).steps = [] := rfl
        exact hk.2 (by rw [hc₁.2 (σ.takePrefix 0) (Or.inl hnil), zero_mul])
      have hk2 : k ≤ rest.length := by
        have hlen : σ.steps.length = rest.length + 1 := length_mkSteps a rest L
        by_contra hgt
        have hkeq : k = σ.steps.length := by omega
        subst hkeq
        have hnil : (σ.dropSuffix σ.steps.length).steps = [] := by
          simp only [GuardedString.dropSuffix_steps, List.drop_length]
        exact hk.2 (by rw [hc₂.2 (σ.dropSuffix σ.steps.length) (Or.inl hnil), mul_zero])
      exact ⟨hk1, hk2⟩
    rw [hsumJ, hsumK]
    let toJ : ℕ → ℕ := fun k ↦ (midToWord a (rest.take (k - 1))).length
    symm
    refine Finset.sum_nbij toJ ?_ ?_ ?_ ?_
    · intro k hk
      obtain ⟨hk1, hk2⟩ := hK_bounds k hk
      simp only [K, Finset.mem_filter, Finset.mem_range] at hk
      have hnz₁ : r₁.coeff (σ.takePrefix k) ≠ 0 := fun h0 ↦ hk.2 (by rw [h0, zero_mul])
      obtain ⟨r₁', M, a₂, r₂', hr₁_len, hrest, htp, hds⟩ := mkSteps_split G a rest L hk1 hk2
      have hMH : M = H := by
        by_contra hne
        have htail : (σ.takePrefix k).tail = M := by rw [htp]; exact tail_mkSteps G M a r₁'
        exact hnz₁ (hc₁.2 _ (Or.inr (Or.inr (by rw [htail]; exact hne))))
      subst M
      have hr₁_eq : rest.take (k - 1) = r₁' := by rw [hrest, ← hr₁_len, List.take_left]
      have hu_eq : u = midToWord a r₁' ++ H.toWord α ++ midToWord a₂ r₂' := by
        simp only [u, hrest, ← midToWord_append_atom]
      have htake : u.take (toJ k) = midToWord a r₁' := by
        simp only [toJ, hr₁_eq, hu_eq, List.append_assoc, List.take_left]
      have hdrop : u.drop (toJ k) = H.toWord α ++ midToWord a₂ r₂' := by
        simp only [toJ, hr₁_eq, hu_eq, List.append_assoc, List.drop_left]
      have hj_le : toJ k < u.length + 1 := by
        simp only [toJ, hr₁_eq, hu_eq, List.length_append]
        omega
      simp only [J, Finset.mem_filter, Finset.mem_range, htake, hdrop,
        fps_single_mul_coeff_append]
      rw [htp, hc₁.1] at hk
      rw [hds, hc₂.1] at hk
      exact ⟨hj_le, hk.2⟩
    · intro k₁ hk₁ k₂ hk₂ heq
      obtain ⟨hk1_1, hk1_2⟩ := hK_bounds k₁ (Finset.mem_coe.1 hk₁)
      obtain ⟨hk2_1, hk2_2⟩ := hK_bounds k₂ (Finset.mem_coe.1 hk₂)
      simp only [toJ, length_midToWord, List.length_take] at heq
      have hpos : 0 < Fintype.card Φ + 1 := Nat.succ_pos _
      have hmin1 : min (k₁ - 1) rest.length = k₁ - 1 := Nat.min_eq_left (by omega)
      have hmin2 : min (k₂ - 1) rest.length = k₂ - 1 := Nat.min_eq_left (by omega)
      rw [hmin1, hmin2] at heq
      have hmul : (k₁ - 1) * (Fintype.card Φ + 1) = (k₂ - 1) * (Fintype.card Φ + 1) := by omega
      have hsub : k₁ - 1 = k₂ - 1 := Nat.eq_of_mul_eq_mul_right hpos hmul
      omega
    · intro j hj
      simp only [J, Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hj
      have h1 : p₁.coeff (u.take j) ≠ 0 := fun h0 ↦ hj.2 (by rw [h0, zero_mul])
      have h2 : (FPS.single (H.toWord α) 1 * p₂).coeff (u.drop j) ≠ 0 :=
        fun h0 ↦ hj.2 (by rw [h0, mul_zero])
      obtain ⟨a₁, r₁', hu₁⟩ := hm₁ (u.take j) h1
      have hex2 : ∃ u₂, u.drop j = H.toWord α ++ u₂ := by
        by_contra hno; push Not at hno
        exact h2 (fps_single_mul_coeff_ne (H.toWord α) (u.drop j) p₂ hno)
      obtain ⟨u₂, hu₂⟩ := hex2
      rw [hu₂, fps_single_mul_coeff_append] at h2
      obtain ⟨a₂, r₂', hu₂'⟩ := hm₂ u₂ h2
      have hmid_eq : midToWord a rest = midToWord a₁ (r₁' ++ (H, a₂) :: r₂') := by
        calc midToWord a rest = u.take j ++ u.drop j := (List.take_append_drop j u).symm
          _ = midToWord a₁ r₁' ++ H.toWord α ++ midToWord a₂ r₂' := by
            rw [hu₁, hu₂, hu₂', List.append_assoc]
          _ = midToWord a₁ (r₁' ++ (H, a₂) :: r₂') := midToWord_append_atom _ _ _ _ _
      obtain ⟨ha, hrest⟩ := midToWord_injective hmid_eq
      subst ha
      let k := r₁'.length + 1
      have hk1 : 1 ≤ k := Nat.succ_pos _
      have hk2 : k ≤ rest.length := by rw [hrest, List.length_append, List.length_cons]; omega
      have htake_rest : rest.take (k - 1) = r₁' := by
        simp only [k, Nat.add_sub_cancel, hrest, List.take_left]
      have hj_eq : toJ k = j := by
        simp only [toJ, htake_rest, ← hu₁, List.length_take]
        exact Nat.min_eq_left (by omega)
      refine ⟨k, ?_, hj_eq⟩
      simp only [K, Finset.mem_coe, Finset.mem_filter, Finset.mem_range]
      have hklt : k < σ.steps.length + 1 := by
        have hlen : σ.steps.length = rest.length + 1 := length_mkSteps a rest L
        omega
      refine ⟨hklt, ?_⟩
      have hmk : mkSteps a rest L = mkSteps a r₁' H ++ mkSteps a₂ r₂' L := by
        rw [hrest, mkSteps_append]
      have hlen1 : (mkSteps a r₁' H).length = k := by rw [length_mkSteps]
      have htp : σ.takePrefix k = ⟨G, mkSteps a r₁' H⟩ :=
        GuardedString.ext rfl
          (by simp only [GuardedString.takePrefix_steps, σ, hmk, ← hlen1, List.take_left])
      have hds : σ.dropSuffix k = ⟨H, mkSteps a₂ r₂' L⟩ :=
        GuardedString.ext
          (by simp only [GuardedString.dropSuffix_head, htp]; exact tail_mkSteps G H a r₁')
          (by simp only [GuardedString.dropSuffix_steps, σ, hmk, ← hlen1, List.drop_left])
      rw [htp, hds, hc₁.1, hc₂.1]
      simpa only [hu₁, hu₂, hu₂', fps_single_mul_coeff_append] using hj.2
    · intro k hk
      obtain ⟨hk1, hk2⟩ := hK_bounds k hk
      simp only [K, Finset.mem_filter, Finset.mem_range] at hk
      have hnz₁ : r₁.coeff (σ.takePrefix k) ≠ 0 := fun h0 ↦ hk.2 (by rw [h0, zero_mul])
      obtain ⟨r₁', M, a₂, r₂', hr₁_len, hrest, htp, hds⟩ := mkSteps_split G a rest L hk1 hk2
      have hMH : M = H := by
        by_contra hne
        have htail : (σ.takePrefix k).tail = M := by rw [htp]; exact tail_mkSteps G M a r₁'
        exact hnz₁ (hc₁.2 _ (Or.inr (Or.inr (by rw [htail]; exact hne))))
      subst M
      have hr₁_eq : rest.take (k - 1) = r₁' := by rw [hrest, ← hr₁_len, List.take_left]
      have hu_eq : u = midToWord a r₁' ++ H.toWord α ++ midToWord a₂ r₂' := by
        simp only [u, hrest, ← midToWord_append_atom]
      have htake : u.take (toJ k) = midToWord a r₁' := by
        simp only [toJ, hr₁_eq, hu_eq, List.append_assoc, List.take_left]
      have hdrop : u.drop (toJ k) = H.toWord α ++ midToWord a₂ r₂' := by
        simp only [toJ, hr₁_eq, hu_eq, List.append_assoc, List.drop_left]
      rw [htp, hds, hc₁.1, hc₂.1, htake, hdrop, fps_single_mul_coeff_append]
  · have hLHS : (FPS.single (G.toWord α) 1 * q * FPS.single (L.toWord α) 1).coeff w = 0 := by
      by_contra hnz
      have hwrap_ex : ∃ u, w = G.toWord α ++ u ++ L.toWord α := by
        by_contra hno; push Not at hno
        exact hnz (fps_wrap_coeff_ne (G.toWord α) (L.toWord α) w q hno)
      obtain ⟨u, rfl⟩ := hwrap_ex
      rw [fps_wrap_coeff_append] at hnz
      obtain ⟨a, rest, rfl⟩ := hmid_q u hnz
      exact hex ⟨a, rest, (toWord_mkSteps G L a rest).symm⟩
    have hRHS : (liftGuarded (r₁ * r₂)).coeff w = 0 := by
      by_cases hσex : ∃ σ : GuardedString α Φ, σ.toWord = w
      · obtain ⟨σ, rfl⟩ := hσex
        rw [liftGuarded_coeff_toWord, GuardedSeries.mul_coeff]
        refine Finset.sum_eq_zero fun k hk ↦ ?_
        by_cases hG : σ.head ≠ G
        · have htpG : (σ.takePrefix k).head ≠ G := hG
          rw [hc₁.2 (σ.takePrefix k) (Or.inr (Or.inl htpG)), zero_mul]
        · push Not at hG
          by_cases hL : σ.tail ≠ L
          · have htail_ds : (σ.dropSuffix k).tail = σ.tail := GuardedString.tail_dropSuffix σ k
            rw [hc₂.2 (σ.dropSuffix k) (Or.inr (Or.inr (by rw [htail_ds]; exact hL))), mul_zero]
          · push Not at hL
            by_cases hnil : σ.steps = []
            · have hk0 : k = 0 := by
                have hk' := Finset.mem_range.1 hk
                rw [hnil, List.length_nil] at hk'
                omega
              subst hk0
              rw [hc₁.2 (σ.takePrefix 0) (Or.inl rfl), zero_mul]
            · obtain ⟨a, rest, K, hmk⟩ := exists_mkSteps_of_ne_nil hnil
              have hσeq : σ = ⟨G, mkSteps a rest K⟩ := GuardedString.ext hG hmk
              have hKL : K = L := by
                have ht : σ.tail = K := by rw [hσeq]; exact tail_mkSteps G K a rest
                exact ht.symm.trans hL
              subst hKL
              exact absurd ⟨a, rest, by rw [hσeq]⟩ hex
      · exact liftGuarded_coeff_not_mem _ (fun σ hσ ↦ hσex ⟨σ, hσ⟩)
    exact hLHS.trans hRHS.symm

end ProperHelpers

/-! ### Lemma 5: Closure of Proper Guarded Sums (`lem:proper`, `main.tex:651-666`) -/

section Lemma5

variable {α Φ S : Type*} [Fintype Φ] [CopiSemiring S] [Fintype S]

/-- `GuardedExpr.zero` is always proper. -/
theorem isProper_zero : (GuardedExpr.zero : GuardedExpr α Φ S).IsProper := by
  rw [GuardedExpr.IsProper, GuardedExpr.toKAExp_zero, stdLang_sact, stdLang_zero,
    stdGuardedLang_kaToKAT_sact, stdGuardedLang_kaToKAT_zero, liftGuarded_smulRight,
    liftGuarded_zero]

/-- Any single-atom guarded expression `G ⊙ s` is proper. -/
theorem isProper_atom (G : Atom Φ) (s : S) :
    (GuardedExpr.atom (α := α) G s).IsProper := by
  rw [GuardedExpr.IsProper, GuardedExpr.toKAExp_atom, stdLang_sact, Atom.stdLang_toKAExp,
    FPS.single_smulRight, stdGuardedLang_kaToKAT_sact, stdGuardedLang_atom,
    GuardedSeries.single_smulRight, liftGuarded_single, GuardedString.toWord_ofAtom]

/-- Any single-action extended guarded expression `G a H ⊙ 1` is proper. -/
theorem isProper_ext_char (G H : Atom Φ) (a : α) :
    (GuardedExpr.ext G (.char (.inl a) : KAExp (α ⊕ Lit Φ) S) H 1).IsProper := by
  classical
  have hG_eval :
      stdGuardedLang CopiSemiring.add_idem (kaToKAT
        (GuardedExpr.ext G (.char (.inl a) : KAExp (α ⊕ Lit Φ) S) H 1).toKAExp) =
      GuardedSeries.single ⟨G, [(a, H)]⟩ 1 := by
    rw [GuardedExpr.toKAExp_ext, stdGuardedLang_kaToKAT_sact, stdGuardedLang_kaToKAT_mul,
      stdGuardedLang_kaToKAT_mul, stdGuardedLang_atom, stdGuardedLang_atom,
      stdGuardedLang_kaToKAT_char_inl]
    ext σ
    rw [GuardedSeries.smulRight_coeff, GuardedSeries.mul_coeff, GuardedSeries.single_coeff]
    by_cases hσ : σ = ⟨G, [(a, H)]⟩
    · subst hσ
      simp only [↓reduceIte, mul_one]
      rw [Finset.sum_eq_single 1]
      · have htp1 : (⟨G, [(a, H)]⟩ : GuardedString α Φ).takePrefix 1 = ⟨G, [(a, H)]⟩ :=
          GuardedString.takePrefix_length _
        have hds1 : (⟨G, [(a, H)]⟩ : GuardedString α Φ).dropSuffix 1 = GuardedString.ofAtom H := by
          rw [show (1 : ℕ) = (⟨G, [(a, H)]⟩ : GuardedString α Φ).steps.length from rfl,
            GuardedString.dropSuffix_length, GuardedString.tail_singleton]
        rw [htp1, hds1, GuardedSeries.single_coeff]
        simp only [↓reduceIte, mul_one]
        rw [GuardedSeries.mul_coeff, Finset.sum_eq_single 0]
        · rw [GuardedString.takePrefix_zero, GuardedString.dropSuffix_zero,
            GuardedSeries.single_coeff, stdGuardedAct_coeff]
          have hex : ∃ H' : Atom Φ, [(a, H)] = [(a, H')] := ⟨H, rfl⟩
          simp only [hex, ↓reduceIte, one_mul]
        · intro k hk hne
          have hk1 : k = 1 := by
            have := Finset.mem_range.1 hk
            simp only [List.length_singleton] at this
            omega
          subst hk1
          have hne' : (⟨G, [(a, H)]⟩ : GuardedString α Φ).takePrefix 1 ≠
              GuardedString.ofAtom G := by
            intro h
            have hs := congrArg GuardedString.steps h
            simp only [GuardedString.takePrefix_steps, GuardedString.ofAtom_steps,
              List.take_succ_cons, List.take_zero] at hs
            cases hs
          rw [GuardedSeries.single_coeff]
          simp only [hne', ↓reduceIte, zero_mul]
        · intro hm; exact absurd (Finset.mem_range.2 (Nat.zero_lt_succ _)) hm
      · intro k hk hne
        have hk0 : k = 0 := by
          have := Finset.mem_range.1 hk
          simp only [List.length_singleton] at this
          omega
        subst hk0
        have hne' : (⟨G, [(a, H)]⟩ : GuardedString α Φ).dropSuffix 0 ≠ GuardedString.ofAtom H := by
          intro h
          have hs := congrArg GuardedString.steps h
          simp only [GuardedString.dropSuffix_zero, GuardedString.ofAtom_steps] at hs
          cases hs
        rw [GuardedSeries.single_coeff]
        simp only [hne', ↓reduceIte, mul_zero]
      · intro hm; exact absurd (Finset.mem_range.2 (by simp)) hm
    · simp only [hσ, ↓reduceIte]
      have hsum0 : (∑ k ∈ Finset.range (σ.steps.length + 1),
          (GuardedSeries.single (GuardedString.ofAtom G) (1 : S) * stdGuardedAct a).coeff
            (σ.takePrefix k) *
          (GuardedSeries.single (GuardedString.ofAtom H) 1).coeff (σ.dropSuffix k)) = 0 := by
        refine Finset.sum_eq_zero fun k hk ↦ ?_
        by_cases hds : σ.dropSuffix k = GuardedString.ofAtom H
        · have hk_eq : k = σ.steps.length := by
            have hs := congrArg (fun τ ↦ τ.steps.length) hds
            simp only [GuardedString.dropSuffix_steps, GuardedString.ofAtom_steps, List.length_drop,
              List.length_nil] at hs
            have hk' := Nat.le_of_lt_succ (Finset.mem_range.1 hk)
            omega
          subst hk_eq
          have htail : σ.tail = H := by
            have hh := congrArg GuardedString.head hds
            simpa only [GuardedString.dropSuffix_length, GuardedString.ofAtom_head] using hh
          have htp : σ.takePrefix σ.steps.length = σ :=
            GuardedString.ext rfl (List.take_length)
          rw [htp, GuardedSeries.mul_coeff]
          have hinner : (∑ j ∈ Finset.range (σ.steps.length + 1),
              (GuardedSeries.single (GuardedString.ofAtom G) (1 : S)).coeff (σ.takePrefix j) *
              (stdGuardedAct a).coeff (σ.dropSuffix j)) = 0 := by
            refine Finset.sum_eq_zero fun j hj ↦ ?_
            by_cases htpj : σ.takePrefix j = GuardedString.ofAtom G
            · have hj0 : j = 0 := by
                have hs := congrArg (fun τ ↦ τ.steps.length) htpj
                simp only [GuardedString.takePrefix_steps, GuardedString.ofAtom_steps,
                  List.length_take, List.length_nil] at hs
                have hj' := Nat.le_of_lt_succ (Finset.mem_range.1 hj)
                omega
              subst hj0
              have hhead : σ.head = G := by
                have hh := congrArg GuardedString.head htpj
                simpa only [GuardedString.takePrefix_head, GuardedString.ofAtom_head] using hh
              rw [GuardedString.dropSuffix_zero, stdGuardedAct_coeff]
              by_cases hact : ∃ H' : Atom Φ, σ.steps = [(a, H')]
              · obtain ⟨H', hH'⟩ := hact
                have hHH' : H' = H := by
                  have ht : σ.tail = H' := by
                    cases σ
                    dsimp only at hH'
                    subst hH'
                    exact GuardedString.tail_singleton _ a H'
                  exact ht.symm.trans htail
                subst hHH'
                exact absurd (GuardedString.ext hhead hH') hσ
              · simp only [hact, ↓reduceIte, mul_zero]
            · simp only [GuardedSeries.single_coeff, htpj, ↓reduceIte, zero_mul]
          rw [hinner, zero_mul]
        · simp only [GuardedSeries.single_coeff, hds, ↓reduceIte, mul_zero]
      rw [hsum0, zero_mul]
  rw [GuardedExpr.IsProper, hG_eval, liftGuarded_single, GuardedExpr.toKAExp_ext, stdLang_sact,
    stdLang_mul, stdLang_mul, Atom.stdLang_toKAExp, Atom.stdLang_toKAExp, stdLang_char,
    FPS.single_mul_single, FPS.single_mul_single, FPS.single_smulRight, mul_one, mul_one, mul_one,
    GuardedString.toWord_singleton]

/-- **Lemma 5.1 (`lem:proper`)**: `[1]` is proper. -/
theorem isProper_gOne : (gOne α Φ S).IsProper := by
  intro g hg
  obtain ⟨G, rfl⟩ := mem_gOne_iff.1 hg
  exact isProper_atom G 1

/-- **Lemma 5.2 (`lem:proper`)**: `[0]` is proper. -/
theorem isProper_gZero : (gZero α Φ S).IsProper := by
  intro g hg
  rw [mem_gZero_iff.1 hg]
  exact isProper_zero

/-- **Lemma 5.3 (`lem:proper`)**: `e [+] f` preserves properness. -/
theorem isProper_gAdd {e f : GuardedSum α Φ S} (he : e.IsProper) (hf : f.IsProper) :
    (gAdd e f).IsProper := by
  intro g hg
  rcases mem_gAdd_iff.1 hg with hg | hg
  · exact he g hg
  · exact hf g hg

/-- **Lemma 5.4 (`lem:proper`)**: `g ⊙ t` preserves properness. -/
theorem isProper_scale {g : GuardedExpr α Φ S} (hg : g.IsProper) (t : S) :
    (g.scale t).IsProper := by
  cases g with
  | zero => rw [GuardedExpr.scale_zero]; exact isProper_zero
  | atom G s => rw [GuardedExpr.scale_atom]; exact isProper_atom G (s * t)
  | ext G e H s =>
    rw [GuardedExpr.scale_ext, GuardedExpr.IsProper]
    have hL : stdLang CopiSemiring.add_idem (GuardedExpr.ext G e H (s * t)).toKAExp =
        (stdLang CopiSemiring.add_idem (GuardedExpr.ext G e H s).toKAExp).smulRight t := by
      simp only [GuardedExpr.toKAExp_ext, stdLang_sact]
      ext w; simp only [FPS.smulRight_coeff, mul_assoc]
    have hR : stdGuardedLang CopiSemiring.add_idem
          (kaToKAT (GuardedExpr.ext G e H (s * t)).toKAExp) =
        (stdGuardedLang CopiSemiring.add_idem
          (kaToKAT (GuardedExpr.ext G e H s).toKAExp)).smulRight t := by
      simp only [GuardedExpr.toKAExp_ext, stdGuardedLang_kaToKAT_sact]
      ext σ; simp only [GuardedSeries.smulRight_coeff, mul_assoc]
    rw [hL, hg, ← liftGuarded_smulRight, hR]

/-- **Lemma 5.4 (`lem:proper`)**: `e [⊙ t]` preserves properness. -/
theorem isProper_gSact {e : GuardedSum α Φ S} (he : e.IsProper) (t : S) :
    (gSact e t).IsProper := by
  intro g hg
  obtain ⟨g', hg', rfl⟩ := mem_gSact_iff.1 hg
  exact isProper_scale (he g' hg') t

/-- **Lemma 5.5 (`lem:proper`)**: `g₁ • g₂` preserves properness. -/
theorem isProper_fusion {g₁ g₂ : GuardedExpr α Φ S} (h₁ : g₁.IsProper) (h₂ : g₂.IsProper) :
    (g₁.fusion g₂).IsProper := by
  by_cases hne : Nonempty Φ
  · classical
    cases g₁ with
    | zero => rw [GuardedExpr.fusion_zero_left]; exact isProper_zero
    | atom G s₁ =>
      cases g₂ with
      | zero => rw [GuardedExpr.fusion_zero_right]; exact isProper_zero
      | atom H s₂ =>
        rw [GuardedExpr.fusion_atom_atom]
        split_ifs
        · exact isProper_atom G (s₁ * s₂)
        · exact isProper_zero
      | ext H e₂ K s₂ =>
        rw [GuardedExpr.fusion_atom_ext]
        split_ifs with hGH
        · subst hGH
          simpa only [GuardedExpr.scale_ext, mul_comm s₂ s₁] using isProper_scale h₂ s₁
        · exact isProper_zero
    | ext G e₁ H s₁ =>
      cases g₂ with
      | zero => rw [GuardedExpr.fusion_zero_right]; exact isProper_zero
      | atom K s₂ =>
        rw [GuardedExpr.fusion_ext_atom]
        split_ifs with hHK
        · simpa only [GuardedExpr.scale_ext] using isProper_scale h₁ s₂
        · exact isProper_zero
      | ext K e₂ L s₂ =>
        rw [GuardedExpr.fusion_ext_ext]
        split_ifs with hHK
        · subst hHK
          let g₃ := GuardedExpr.ext G (.mul (.mul e₁ (H.toKAExp α S)) e₂) L (s₁ * s₂)
          have hfus_G : stdGuardedLang CopiSemiring.add_idem (kaToKAT g₃.toKAExp) =
              stdGuardedLang CopiSemiring.add_idem
                (kaToKAT (GuardedExpr.ext G e₁ H s₁).toKAExp) *
              stdGuardedLang CopiSemiring.add_idem
                (kaToKAT (GuardedExpr.ext H e₂ L s₂).toKAExp) := by
            let _inst := GuardedSeries.kleeneSAlgebraWithTestsOfIdem
              (α := α) (Φ := Φ) (S := S) CopiSemiring.add_idem
            have hf := evalKAT_fusion
              (stdGuardedAct (α := α) (Φ := Φ) (S := S))
              (fun p ↦ isTest_stdGuardedTest (α := α) (S := S) p)
              (GuardedExpr.ext G e₁ H s₁) (GuardedExpr.ext H e₂ L s₂)
            rw [GuardedExpr.fusion_ext_ext] at hf
            simpa only [↓reduceIte, stdGuardedLang_eq_evalKAT] using hf
          let p₁ := (stdLang CopiSemiring.add_idem e₁).smulRight s₁
          let p₂ := (stdLang CopiSemiring.add_idem e₂).smulRight s₂
          have hm₁ : IsMidSupported p₁ := midSupported_of_ext_isProper h₁
          have hm₂ : IsMidSupported p₂ := midSupported_of_ext_isProper h₂
          have hwrap1 : liftGuarded (stdGuardedLang CopiSemiring.add_idem
                (kaToKAT (GuardedExpr.ext G e₁ H s₁).toKAExp)) =
              FPS.single (G.toWord α) 1 * p₁ * FPS.single (H.toWord α) 1 := by
            rw [← h₁]
            simp only [GuardedExpr.toKAExp_ext, stdLang_sact, stdLang_mul, Atom.stdLang_toKAExp, p₁]
            exact fps_wrap_smulRight _ _ _ _
          have hwrap2 : liftGuarded (stdGuardedLang CopiSemiring.add_idem
                (kaToKAT (GuardedExpr.ext H e₂ L s₂).toKAExp)) =
              FPS.single (H.toWord α) 1 * p₂ * FPS.single (L.toWord α) 1 := by
            rw [← h₂]
            simp only [GuardedExpr.toKAExp_ext, stdLang_sact, stdLang_mul, Atom.stdLang_toKAExp, p₂]
            exact fps_wrap_smulRight _ _ _ _
          have hmain := (liftGuarded_mul_of_midSupported hm₁ hm₂ hwrap1 hwrap2).2
          rw [GuardedExpr.IsProper, hfus_G, ← hmain]
          let _instFPS := FPS.kleeneSAlgebraOfIdem (α := α ⊕ Lit Φ) (S := S) CopiSemiring.add_idem
          simp only [GuardedExpr.toKAExp_ext, stdLang_sact, stdLang_mul, Atom.stdLang_toKAExp,
            p₁, p₂]
          let A := FPS.single (G.toWord α) (1 : S)
          let B := stdLang CopiSemiring.add_idem e₁
          let C := FPS.single (H.toWord α) (1 : S)
          let D := stdLang CopiSemiring.add_idem e₂
          let E := FPS.single (L.toWord α) (1 : S)
          change ((A * ((B * C) * D)) * E) ⊙ (s₁ * s₂) =
            (A * (((B ⊙ s₁) * C) * (D ⊙ s₂))) * E
          calc ((A * ((B * C) * D)) * E) ⊙ (s₁ * s₂)
              = (((A * ((B * C) * D)) * E) ⊙ s₁) ⊙ s₂ := KleeneSAlgebra.sact_mul _ _ _
            _ = (((A * (((B ⊙ s₁) * C) * D)) * E)) ⊙ s₂ := by
                congr 1
                rw [KleeneSAlgebra.mul_sact_eq_mul_left, KleeneSAlgebra.mul_sact_eq_mul_right,
                  KleeneSAlgebra.mul_sact_eq_mul_left, KleeneSAlgebra.mul_sact_eq_mul_left]
            _ = (A * (((B ⊙ s₁) * C) * (D ⊙ s₂))) * E := by
                rw [KleeneSAlgebra.mul_sact_eq_mul_left, KleeneSAlgebra.mul_sact_eq_mul_right,
                  KleeneSAlgebra.mul_sact_eq_mul_right]
        · exact isProper_zero
  · have : IsEmpty Φ := not_nonempty_iff.1 hne
    exact stdLang_eq_liftGuarded_of_isEmpty _

/-- **Lemma 5.5 (`lem:proper`)**: `e [·] f` preserves properness. -/
theorem isProper_gMul {e f : GuardedSum α Φ S} (he : e.IsProper) (hf : f.IsProper) :
    (gMul e f).IsProper := by
  intro g hg
  obtain ⟨g₁, hg₁, g₂, hg₂, rfl⟩ := mem_gMul_iff.1 hg
  exact isProper_fusion (he g₁ hg₁) (hf g₂ hg₂)

/-- **Lemma 5.6 (`lem:proper`)**: Single-expression star `g^{[*]}` preserves properness. -/
theorem isProper_gStarSingle {g : GuardedExpr α Φ S} (hg : g.IsProper) :
    (gStarSingle g).IsProper := by
  by_cases hne : Nonempty Φ
  · classical
    cases g with
    | zero => rw [gStarSingle_zero]; exact isProper_gOne
    | atom G s => rw [gStarSingle_atom]; exact isProper_gOne
    | ext G e H s =>
      by_cases hGH : G = H
      · subst hGH
        rw [gStarSingle_ext_self]
        intro g' hg'
        rcases List.mem_append.1 hg' with hg' | hg'
        · exact isProper_gOne g' hg'
        · simp only [List.mem_singleton] at hg'
          subst hg'
          let p := (stdLang CopiSemiring.add_idem e).smulRight s
          let q := FPS.single (G.toWord α) 1 * p
          let r := stdGuardedLang CopiSemiring.add_idem (kaToKAT (GuardedExpr.ext G e G s).toKAExp)
          have hmid_p : IsMidSupported p := midSupported_of_ext_isProper hg
          have hwrap_r : liftGuarded r =
              FPS.single (G.toWord α) 1 * p * FPS.single (G.toWord α) 1 := by
            rw [← hg]
            simp only [GuardedExpr.toKAExp_ext, stdLang_sact, stdLang_mul, Atom.stdLang_toKAExp, p]
            exact fps_wrap_smulRight _ _ _ _
          have hpow : ∀ n : ℕ,
              IsMidSupported (p * q ^ n) ∧
              FPS.single (G.toWord α) 1 * (p * q ^ n) * FPS.single (G.toWord α) 1 =
                liftGuarded (r ^ (n + 1)) := by
            intro n
            induction n with
            | zero =>
              simp only [pow_zero, mul_one, zero_add, pow_one]
              exact ⟨hmid_p, hwrap_r.symm⟩
            | succ n ih =>
              have hstep := liftGuarded_mul_of_midSupported ih.1 hmid_p ih.2.symm hwrap_r
              have hq_step : p * q ^ (n + 1) = (p * q ^ n) * FPS.single (G.toWord α) 1 * p := by
                rw [pow_succ, ← mul_assoc, mul_assoc (p * q ^ n) (FPS.single (G.toWord α) 1) p]
              rw [hq_step, pow_succ]
              exact hstep
          have hRHS_eq : stdGuardedLang CopiSemiring.add_idem
                (kaToKAT (GuardedExpr.ext G (.mul e (.star (.sact (.mul (G.toKAExp α S) e) s))) G
                  s).toKAExp) = r * GuardedSeries.kstar r := by
            let _inst := GuardedSeries.kleeneSAlgebraWithTestsOfIdem
              (α := α) (Φ := Φ) (S := S) CopiSemiring.add_idem
            let xG := stdGuardedLang CopiSemiring.add_idem (kaToKAT (G.toKAExp α S))
            let xE := stdGuardedLang CopiSemiring.add_idem (kaToKAT e)
            let a := (xG * xE) ⊙ s
            have hr_eq : r = a * xG := by
              simp only [r, a, xG, xE, GuardedExpr.toKAExp_ext, stdGuardedLang_kaToKAT_sact,
                stdGuardedLang_kaToKAT_mul]
              exact KleeneSAlgebra.mul_sact_eq_mul_left (xG * xE) xG s
            have hxGa : xG * a = a := by
              have hself : xG * xG = xG := by
                have h := evalAtom_mul_self (α := α) (S := S)
                  (stdGuardedAct (α := α) (Φ := Φ) (S := S))
                  (fun p ↦ isTest_stdGuardedTest (α := α) (S := S) p) G
                simpa only [xG, stdGuardedLang_eq_evalKAT] using h
              simp only [a]
              rw [← KleeneSAlgebra.mul_sact_eq_mul_right, ← mul_assoc, hself]
            have hslide : xG * (a * xG)∗ = a∗ * xG := by
              calc xG * (a * xG)∗ = (xG * a)∗ * xG := (kstar_sliding xG a).symm
                _ = a∗ * xG := by rw [hxGa]
            have hlhs : stdGuardedLang CopiSemiring.add_idem
                  (kaToKAT (GuardedExpr.ext G (.mul e (.star (.sact (.mul (G.toKAExp α S) e) s))) G
                    s).toKAExp) = a * a∗ * xG := by
              simp only [GuardedExpr.toKAExp_ext, stdGuardedLang_kaToKAT_sact,
                stdGuardedLang_kaToKAT_mul, stdGuardedLang_kaToKAT_star]
              change ((xG * (xE * a∗)) * xG) ⊙ s = a * a∗ * xG
              rw [← mul_assoc, KleeneSAlgebra.mul_sact_eq_mul_left,
                KleeneSAlgebra.mul_sact_eq_mul_left]
            change _ = r * r∗
            rw [hlhs, hr_eq, mul_assoc a xG, hslide, mul_assoc]
          have hLHS_eq : stdLang CopiSemiring.add_idem
                (GuardedExpr.ext G (.mul e (.star (.sact (.mul (G.toKAExp α S) e) s)))
                  G s).toKAExp =
              FPS.single (G.toWord α) 1 * (p * FPS.kstar q) * FPS.single (G.toWord α) 1 := by
            let _instFPS := FPS.kleeneSAlgebraOfIdem (α := α ⊕ Lit Φ) (S := S) CopiSemiring.add_idem
            simp only [GuardedExpr.toKAExp_ext, stdLang_sact, stdLang_mul, stdLang_star,
              Atom.stdLang_toKAExp]
            have hq_eq : (FPS.single (G.toWord α) 1 * stdLang CopiSemiring.add_idem e).smulRight s =
                q := by
              change (FPS.single (G.toWord α) 1 * stdLang CopiSemiring.add_idem e) ⊙ s =
                FPS.single (G.toWord α) 1 * (stdLang CopiSemiring.add_idem e ⊙ s)
              exact KleeneSAlgebra.mul_sact_eq_mul_right _ _ _
            rw [hq_eq]
            change ((FPS.single (G.toWord α) 1 *
              (stdLang CopiSemiring.add_idem e * FPS.kstar q)) * FPS.single (G.toWord α) 1) ⊙ s =
              (FPS.single (G.toWord α) 1 * ((stdLang CopiSemiring.add_idem e ⊙ s) * FPS.kstar q)) *
                FPS.single (G.toWord α) 1
            rw [KleeneSAlgebra.mul_sact_eq_mul_left, KleeneSAlgebra.mul_sact_eq_mul_right,
              KleeneSAlgebra.mul_sact_eq_mul_left]
          rw [GuardedExpr.IsProper, hLHS_eq, hRHS_eq]
          ext w
          have hLHS_finSup :
              (FPS.single (G.toWord α) 1 * (p * FPS.kstar q) * FPS.single (G.toWord α) 1).coeff w =
                finSup (fun n : ℕ ↦
                  (FPS.single (G.toWord α) 1 * (p * q ^ n) *
                    FPS.single (G.toWord α) 1).coeff w) := by
            simp only [FPS.mul_coeff, FPS.kstar_coeff]
            have hstep1 : ∀ u : List (α ⊕ Lit Φ),
                (∑ k ∈ Finset.range (u.length + 1),
                  p.coeff (u.take k) * finSup (fun n ↦ (q ^ n).coeff (u.drop k))) =
                finSup (fun n ↦ (p * q ^ n).coeff u) := by
              intro u
              simp only [mul_finSup CopiSemiring.add_idem, FPS.mul_coeff]
              exact sum_finSup_eq_finSup_sum CopiSemiring.add_idem _ _
            have hstep2 : ∀ u : List (α ⊕ Lit Φ),
                (∑ k ∈ Finset.range (u.length + 1),
                  (FPS.single (G.toWord α) 1).coeff (u.take k) *
                    (∑ j ∈ Finset.range ((u.drop k).length + 1),
                      p.coeff ((u.drop k).take j) *
                        finSup (fun n ↦ (q ^ n).coeff ((u.drop k).drop j)))) =
                finSup (fun n ↦ (FPS.single (G.toWord α) 1 * (p * q ^ n)).coeff u) := by
              intro u
              have hcongr : ∀ k ∈ Finset.range (u.length + 1),
                  (FPS.single (G.toWord α) 1).coeff (u.take k) *
                    (∑ j ∈ Finset.range ((u.drop k).length + 1),
                      p.coeff ((u.drop k).take j) *
                        finSup (fun n ↦ (q ^ n).coeff ((u.drop k).drop j))) =
                  finSup (fun n ↦ (FPS.single (G.toWord α) 1).coeff (u.take k) *
                    (p * q ^ n).coeff (u.drop k)) := by
                intro k _
                rw [hstep1, mul_finSup CopiSemiring.add_idem]
              rw [Finset.sum_congr rfl hcongr, sum_finSup_eq_finSup_sum CopiSemiring.add_idem]
              congr 1
            have hcongr3 : ∀ k ∈ Finset.range (w.length + 1),
                (∑ j ∈ Finset.range ((w.take k).length + 1),
                  (FPS.single (G.toWord α) 1).coeff ((w.take k).take j) *
                    (∑ i ∈ Finset.range (((w.take k).drop j).length + 1),
                      p.coeff (((w.take k).drop j).take i) *
                        finSup (fun n ↦ (q ^ n).coeff (((w.take k).drop j).drop i)))) *
                  (FPS.single (G.toWord α) 1).coeff (w.drop k) =
                finSup (fun n ↦
                  (FPS.single (G.toWord α) 1 * (p * q ^ n)).coeff (w.take k) *
                    (FPS.single (G.toWord α) 1).coeff (w.drop k)) := by
              intro k _
              rw [hstep2, finSup_mul CopiSemiring.add_idem]
            rw [Finset.sum_congr rfl hcongr3, sum_finSup_eq_finSup_sum CopiSemiring.add_idem]
            rfl
          rw [hLHS_finSup]
          have hcongr_n : (fun n : ℕ ↦
              (FPS.single (G.toWord α) 1 * (p * q ^ n) * FPS.single (G.toWord α) 1).coeff w) =
              (fun n : ℕ ↦ (liftGuarded (r ^ (n + 1))).coeff w) := by
            funext n; rw [(hpow n).2]
          rw [hcongr_n]
          by_cases hex : ∃ σ : GuardedString α Φ, σ.toWord = w
          · obtain ⟨σ, rfl⟩ := hex
            simp only [liftGuarded_coeff_toWord, GuardedSeries.mul_coeff, GuardedSeries.kstar_coeff,
              mul_finSup CopiSemiring.add_idem]
            rw [sum_finSup_eq_finSup_sum CopiSemiring.add_idem]
            congr 1; funext n
            rw [pow_succ', GuardedSeries.mul_coeff]
          · have hno : ∀ σ : GuardedString α Φ, σ.toWord ≠ w := fun σ hσ ↦ hex ⟨σ, hσ⟩
            simp only [liftGuarded_coeff_not_mem _ hno]
            exact le_antisymm (finSup_le CopiSemiring.add_idem fun _ ↦ le_rfl)
              (CopoSemiring.zero_le _)
      · rw [gStarSingle_ext_ne hGH]
        intro g' hg'
        rcases List.mem_append.1 hg' with hg' | hg'
        · exact isProper_gOne g' hg'
        · simp only [List.mem_singleton] at hg'
          subst hg'
          exact hg
  · have : IsEmpty Φ := not_nonempty_iff.1 hne
    intro g' _
    exact stdLang_eq_liftGuarded_of_isEmpty _

/-- **Lemma 5.7 (repaired coalesced loop expression)**: `coalescedLoopExpr G e₁ H s eStar` is
proper whenever `ext G e₁ H s` and `eStar` are proper. -/
theorem isProper_coalescedLoopExpr {G H : Atom Φ} {e₁ : KAExp (α ⊕ Lit Φ) S} {s : S}
    {eStar : GuardedSum α Φ S} (hg : (GuardedExpr.ext G e₁ H s).IsProper)
    (heStar : eStar.IsProper) :
    (coalescedLoopExpr G e₁ H s eStar).IsProper := by
  let prod := gMul (gMul [.ext G e₁ H s] eStar) [.atom G 1]
  have hprod_prop : prod.IsProper := by
    refine isProper_gMul (isProper_gMul ?_ heStar) ?_
    · intro x hx; simp only [List.mem_singleton] at hx; subst hx; exact hg
    · intro x hx; simp only [List.mem_singleton] at hx; subst hx; exact isProper_atom G 1
  have hRHS : stdGuardedLang CopiSemiring.add_idem
        (kaToKAT (coalescedLoopExpr G e₁ H s eStar).toKAExp) =
      stdGuardedLang CopiSemiring.add_idem (kaToKAT prod.toKAExp) := by
    let _inst := GuardedSeries.kleeneSAlgebraWithTestsOfIdem
      (α := α) (Φ := Φ) (S := S) CopiSemiring.add_idem
    have hhP : ∀ p : Φ,
        KleeneSAlgebraWithTests.isTest (S := S) (stdGuardedTest (α := α) (S := S) p) :=
      fun p ↦ isTest_stdGuardedTest (α := α) (S := S) p
    rw [stdGuardedLang_eq_evalKAT, stdGuardedLang_eq_evalKAT,
      evalKAT_coalescedLoopExpr _ hhP]
    simp only [prod]
    rw [guardedSum_eval_gMul _ hhP, guardedSum_eval_gMul _ hhP,
      GuardedSum.toKAExp_singleton, GuardedSum.toKAExp_singleton]
    have ha1 : evalKAT (stdGuardedAct (α := α) (Φ := Φ) (S := S))
        (stdGuardedTest (α := α) (S := S)) (kaToKAT (GuardedExpr.atom G (1 : S)).toKAExp) =
        evalKAT (stdGuardedAct (α := α) (Φ := Φ) (S := S))
          (stdGuardedTest (α := α) (S := S)) (kaToKAT (G.toKAExp α S)) := by
      rw [GuardedExpr.toKAExp_atom, evalKAT_kaToKAT, evalKA_sact, KleeneSAlgebra.sact_one,
        ← evalKAT_kaToKAT]
    rw [ha1]
  rw [GuardedExpr.IsProper, stdLang_coalescedLoopExpr, hRHS]
  exact hprod_prop.stdLang_eq

/-- **Lemma 5 (`lem:proper`, `main.tex:651-653`)**: `e^{[*]}` preserves properness for every
guarded sum `e`. -/
theorem isProper_gStar {e : GuardedSum α Φ S} (he : e.IsProper) :
    (gStar e).IsProper := by
  induction e with
  | nil => rw [gStar_nil]; exact isProper_gOne
  | cons g gs ih =>
    cases gs with
    | nil => rw [gStar_singleton]; exact isProper_gStarSingle (he g (List.mem_cons_self ..))
    | cons g' gs' =>
      have hrest : GuardedSum.IsProper (g' :: gs') :=
        fun x hx ↦ he x (List.mem_cons_of_mem g hx)
      have heStar : (gStar (g' :: gs')).IsProper := ih hrest
      cases g with
      | zero => rw [gStar_cons_cons_zero]; exact heStar
      | atom G s => rw [gStar_cons_cons_atom]; exact heStar
      | ext G e₁ H s =>
        rw [gStar_cons_cons_ext]
        have hg : (GuardedExpr.ext G e₁ H s).IsProper := he _ (List.mem_cons_self ..)
        have hf : (coalescedLoopExpr G e₁ H s (gStar (g' :: gs'))).IsProper :=
          isProper_coalescedLoopExpr hg heStar
        have hsing : GuardedSum.IsProper [GuardedExpr.ext G e₁ H s] := by
          intro x hx; simp only [List.mem_singleton] at hx; subst hx; exact hg
        exact isProper_gAdd heStar
          (isProper_gMul (isProper_gMul (isProper_gMul heStar (isProper_gStarSingle hf)) hsing)
            heStar)

end Lemma5

end Papers.arxiv_2407_07570
