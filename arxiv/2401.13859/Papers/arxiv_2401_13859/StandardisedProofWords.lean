module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Colin Ramsay, "Proving the 5-Engel identity
   in the 2-generator group of exponent four", arXiv:2401.13859,
   https://arxiv.org/abs/2401.13859. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no endorsement by
   the original authors is implied. See README.md.
-/

public import Mathlib.GroupTheory.FreeGroup.CyclicallyReduced
public import Papers.arxiv_2401_13859.ProofWords

import TauCeti.GroupTheory.FreeGroup.Reduce

/-!
# Explicit Proof Words and Standardised Reduced Form

Formalization of Section 3 (explicit parenthesized proof words, standardised reduced form, and
folding border generator-inverse pairs) of Colin Ramsay, *Proving the 5-Engel identity in the
2-generator group of exponent four* (`main.tex`, `arXiv:2401.13859`).

## Main declarations

- **Explicit proof words and lengths**: `PresentedGroup.alternatingWordProd`,
  `PresentedGroup.ExplicitProofWord`, `PresentedGroup.ExplicitProofWord.eval`,
  `PresentedGroup.ExplicitProofWord.excise`, `PresentedGroup.ExplicitProofWord.totalLength`,
  `PresentedGroup.ExplicitProofWord.totalLengthWithParens`,
  `PresentedGroup.ReducedProofWord.toExplicitProofWord`,
  `PresentedGroup.ReducedProofWord.eval_toExplicitProofWord`,
  `PresentedGroup.ReducedProofWord.excise_toExplicitProofWord`.
- **Standardised reduced form and border folding**:
  `PresentedGroup.ExplicitProofWord.HasFoldableBorderAt`,
  `PresentedGroup.ExplicitProofWord.IsStandardisedReducedForm`,
  `PresentedGroup.ExplicitProofWord.foldBorder`,
  `PresentedGroup.ExplicitProofWord.foldBorder_eval`,
  `PresentedGroup.ExplicitProofWord.foldBorder_excise`,
  `PresentedGroup.ExplicitProofWord.foldBorder_rel_isRotated`,
  `PresentedGroup.ExplicitProofWord.foldBorder_totalLengthWithParens`,
  `PresentedGroup.ExplicitProofWord.foldBorder_isReduced_spacers`,
  `PresentedGroup.ExplicitProofWord.foldBorder_isCyclicallyReduced_rels`,
  `PresentedGroup.ExplicitProofWord.standardise`,
  `PresentedGroup.ExplicitProofWord.standardise_eval`,
  `PresentedGroup.ExplicitProofWord.standardise_excise`,
  `PresentedGroup.ExplicitProofWord.standardise_rels_isRotated`,
  `PresentedGroup.ExplicitProofWord.isStandardisedReducedForm_standardise`,
  `PresentedGroup.foldBorder_ramsay_example`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2401.13859`), Section 3
(`lines 251–260`): `PresentedGroup.ExplicitProofWord`,
`PresentedGroup.ExplicitProofWord.HasFoldableBorderAt`,
`PresentedGroup.ExplicitProofWord.IsStandardisedReducedForm`,
`PresentedGroup.ExplicitProofWord.foldBorder`,
`PresentedGroup.ExplicitProofWord.standardise`, `PresentedGroup.foldBorder_ramsay_example`.
-/

public section

namespace Papers.arxiv_2401_13859

namespace PresentedGroup

variable {α : Type*}

/-- Alternating product `v₁ * r₁ * v₂ * ⋯ * r_N * v_{N+1}` of raw signed-letter spacer words and
relator words in `FreeGroup α`. -/
@[expose] def alternatingWordProd :
    List (List (α × Bool)) → List (List (α × Bool)) → FreeGroup α
  | v :: vs, r :: rs => FreeGroup.mk v * FreeGroup.mk r * alternatingWordProd vs rs
  | vs, [] => (vs.map FreeGroup.mk).prod
  | [], _ :: _ => 1

/-- Definitional recursion formula for `PresentedGroup.alternatingWordProd`. -/
theorem alternatingWordProd_def (vs : List (List (α × Bool)))
    (rs : List (List (α × Bool))) :
    alternatingWordProd vs rs = match vs, rs with
      | v :: vs, r :: rs => FreeGroup.mk v * FreeGroup.mk r * alternatingWordProd vs rs
      | vs, [] => (vs.map FreeGroup.mk).prod
      | [], _ :: _ => 1 := by
  cases vs <;> cases rs <;> rfl

@[simp, grind =]
theorem alternatingWordProd_cons_cons (v : List (α × Bool)) (vs : List (List (α × Bool)))
    (r : List (α × Bool)) (rs : List (List (α × Bool))) :
    alternatingWordProd (v :: vs) (r :: rs) =
      FreeGroup.mk v * FreeGroup.mk r * alternatingWordProd vs rs := rfl

@[simp, grind =]
theorem alternatingWordProd_nil_right (vs : List (List (α × Bool))) :
    alternatingWordProd vs ([] : List (List (α × Bool))) = (vs.map FreeGroup.mk).prod := by
  cases vs <;> rfl

@[simp, grind =]
theorem alternatingWordProd_nil_cons (r : List (α × Bool)) (rs : List (List (α × Bool))) :
    alternatingWordProd ([] : List (List (α × Bool))) (r :: rs) = 1 := rfl

/-- An explicit proof word represents both spacers and relators explicitly as lists of signed
letters `List (α × Bool)`, corresponding to parenthesizing each relator in the word. -/
@[ext]
structure ExplicitProofWord (α : Type*) where
  /-- The conjugating spacer words `v₁, …, v_{N+1}`. -/
  spacers : List (List (α × Bool))
  /-- The explicit relator words `r₁, …, r_N`. -/
  rels : List (List (α × Bool))
  /-- There is one more spacer than relator. -/
  length_spacers : spacers.length = rels.length + 1

/-- Evaluation of an `ExplicitProofWord` in `FreeGroup α`. -/
@[expose] def ExplicitProofWord.eval (E : ExplicitProofWord α) : FreeGroup α :=
  alternatingWordProd E.spacers E.rels

/-- Definitional unfolding of `ExplicitProofWord.eval`. -/
theorem ExplicitProofWord.eval_def (E : ExplicitProofWord α) :
    E.eval = alternatingWordProd E.spacers E.rels := (rfl)

/-- The excised spacer product `v₁ * v₂ * ⋯ * v_{N+1}` of an `ExplicitProofWord` in
`FreeGroup α`. -/
@[expose] def ExplicitProofWord.excise (E : ExplicitProofWord α) : FreeGroup α :=
  (E.spacers.map FreeGroup.mk).prod

/-- Definitional unfolding of `ExplicitProofWord.excise`. -/
theorem ExplicitProofWord.excise_def (E : ExplicitProofWord α) :
    E.excise = (E.spacers.map FreeGroup.mk).prod := (rfl)

/-- Total symbol length of an `ExplicitProofWord` excluding relator parentheses: the sum of all
spacer lengths plus the sum of all relator lengths. -/
@[expose] def ExplicitProofWord.totalLength (E : ExplicitProofWord α) : ℕ :=
  (E.spacers.map List.length).sum + (E.rels.map List.length).sum

/-- Definitional unfolding of `ExplicitProofWord.totalLength`. -/
theorem ExplicitProofWord.totalLength_def (E : ExplicitProofWord α) :
    E.totalLength = (E.spacers.map List.length).sum + (E.rels.map List.length).sum := (rfl)

/-- Total length of an `ExplicitProofWord` including two delimiter parentheses per relator. -/
@[expose] def ExplicitProofWord.totalLengthWithParens (E : ExplicitProofWord α) : ℕ :=
  E.totalLength + 2 * E.rels.length

/-- Definitional unfolding of `ExplicitProofWord.totalLengthWithParens`. -/
theorem ExplicitProofWord.totalLengthWithParens_def (E : ExplicitProofWord α) :
    E.totalLengthWithParens = E.totalLength + 2 * E.rels.length := (rfl)

private lemma alternatingWordProd_map_toWord [DecidableEq α] :
    ∀ (vs : List (List (α × Bool))) (rs : List (FreeGroup α × Bool)),
      vs.length = rs.length + 1 →
      alternatingWordProd vs (rs.map fun p ↦ (cond p.2 p.1 p.1⁻¹).toWord) =
        alternatingProd vs rs
  | vs, [], _ => by
    simp only [List.map_nil, alternatingWordProd_nil_right, alternatingProd_nil_right]
  | v :: vs, (r, s) :: rs, hlen => by
    simp only [List.length_cons, Nat.succ.injEq] at hlen
    simp only [List.map_cons, alternatingWordProd_cons_cons, alternatingProd_cons_cons,
      FreeGroup.mk_toWord, alternatingWordProd_map_toWord vs rs hlen]
  | [], _ :: _, hlen => by simp at hlen

/-- Converts a `ReducedProofWord` into an `ExplicitProofWord` by expanding each signed relator
`(r, s)` into its reduced signed word `(cond s r r⁻¹).toWord`. -/
def ReducedProofWord.toExplicitProofWord [DecidableEq α] (U : ReducedProofWord α) :
    ExplicitProofWord α where
  spacers := U.spacers
  rels := U.rels.map fun p ↦ (cond p.2 p.1 p.1⁻¹).toWord
  length_spacers := by simp [U.length_spacers]

@[simp, grind =]
theorem ReducedProofWord.toExplicitProofWord_spacers [DecidableEq α] (U : ReducedProofWord α) :
    U.toExplicitProofWord.spacers = U.spacers := by
  rfl

@[simp, grind =]
theorem ReducedProofWord.toExplicitProofWord_rels [DecidableEq α] (U : ReducedProofWord α) :
    U.toExplicitProofWord.rels = U.rels.map fun p ↦ (cond p.2 p.1 p.1⁻¹).toWord := by
  rfl

/-- Expanding a `ReducedProofWord` to an `ExplicitProofWord` preserves evaluation in
`FreeGroup α`. -/
@[simp, grind =]
theorem ReducedProofWord.eval_toExplicitProofWord [DecidableEq α] (U : ReducedProofWord α) :
    U.toExplicitProofWord.eval = U.eval := by
  simpa [ExplicitProofWord.eval_def, ReducedProofWord.eval_def] using
    alternatingWordProd_map_toWord U.spacers U.rels U.length_spacers

/-- Expanding a `ReducedProofWord` to an `ExplicitProofWord` preserves the excised spacer product
`1`. -/
@[simp, grind =]
theorem ReducedProofWord.excise_toExplicitProofWord [DecidableEq α] (U : ReducedProofWord α) :
    U.toExplicitProofWord.excise = 1 :=
  U.prod_spacers_eq_one

/-- An `ExplicitProofWord` has a foldable generator-inverse border at relator index `i` if the
spacer `vᵢ` ends in some letter `x`, the next spacer `v_{i+1}` begins with `x⁻¹`, and `rᵢ` either
begins with `x⁻¹` or ends with `x`. -/
@[expose] def ExplicitProofWord.HasFoldableBorderAt (E : ExplicitProofWord α) (i : ℕ) : Prop :=
  ∃ (v₁ v₂ r : List (α × Bool)) (x : α × Bool),
    E.spacers[i]? = some v₁ ∧ E.spacers[i + 1]? = some v₂ ∧ E.rels[i]? = some r ∧
    v₁.getLast? = some x ∧ v₂.head? = some (x.1, !x.2) ∧
    (r.head? = some (x.1, !x.2) ∨ r.getLast? = some x)

/-- Definitional unfolding of `ExplicitProofWord.HasFoldableBorderAt`. -/
theorem ExplicitProofWord.hasFoldableBorderAt_def (E : ExplicitProofWord α) (i : ℕ) :
    E.HasFoldableBorderAt i =
      ∃ (v₁ v₂ r : List (α × Bool)) (x : α × Bool),
        E.spacers[i]? = some v₁ ∧ E.spacers[i + 1]? = some v₂ ∧ E.rels[i]? = some r ∧
        v₁.getLast? = some x ∧ v₂.head? = some (x.1, !x.2) ∧
        (r.head? = some (x.1, !x.2) ∨ r.getLast? = some x) := (rfl)

/-- An `ExplicitProofWord` is in standardised reduced form if every spacer is freely reduced,
every relator is nonempty and cyclically reduced, the excised spacer product is `1`, and no
relator index has a foldable border. -/
@[expose] def ExplicitProofWord.IsStandardisedReducedForm (E : ExplicitProofWord α) : Prop :=
  (∀ v ∈ E.spacers, FreeGroup.IsReduced v) ∧
  (∀ r ∈ E.rels, r ≠ [] ∧ FreeGroup.IsCyclicallyReduced r) ∧
  E.excise = 1 ∧
  ∀ i, ¬ E.HasFoldableBorderAt i

/-- Definitional unfolding of `ExplicitProofWord.IsStandardisedReducedForm`. -/
theorem ExplicitProofWord.isStandardisedReducedForm_def (E : ExplicitProofWord α) :
    E.IsStandardisedReducedForm =
      ((∀ v ∈ E.spacers, FreeGroup.IsReduced v) ∧
        (∀ r ∈ E.rels, r ≠ [] ∧ FreeGroup.IsCyclicallyReduced r) ∧
        E.excise = 1 ∧
        ∀ i, ¬ E.HasFoldableBorderAt i) := (rfl)

/-- Single-border folding operation on `(v₁, v₂, r)`. Returns the updated triple `(v₁', v₂', r')`,
leaving `(v₁, v₂, r)` unchanged if no foldable border exists. -/
@[expose] def foldBorderTriple [DecidableEq α] (v₁ v₂ r : List (α × Bool)) :
    List (α × Bool) × List (α × Bool) × List (α × Bool) :=
  match v₁.getLast?, v₂.head? with
  | some x, some y =>
    if y = (x.1, !x.2) then
      if r.head? = some (x.1, !x.2) then
        (v₁.dropLast, v₂.tail, r.tail ++ [(x.1, !x.2)])
      else if r.getLast? = some x then
        (v₁.dropLast, v₂.tail, x :: r.dropLast)
      else (v₁, v₂, r)
    else (v₁, v₂, r)
  | _, _ => (v₁, v₂, r)

/-- Raw list update for `ExplicitProofWord.foldBorder` at relator index `i`. -/
@[expose] def foldBorderLists [DecidableEq α]
    (vs rs : List (List (α × Bool))) (i : ℕ) :
    List (List (α × Bool)) × List (List (α × Bool)) :=
  match i, vs, rs with
  | 0, v₁ :: v₂ :: vs, r :: rs =>
    let t := foldBorderTriple v₁ v₂ r
    (t.1 :: t.2.1 :: vs, t.2.2 :: rs)
  | i + 1, v :: vs, r :: rs =>
    let res := foldBorderLists vs rs i
    (v :: res.1, r :: res.2)
  | _, vs, rs => (vs, rs)

private lemma length_foldBorderLists [DecidableEq α] :
    ∀ (vs rs : List (List (α × Bool))) (i : ℕ),
      vs.length = rs.length + 1 →
      (foldBorderLists vs rs i).1.length = (foldBorderLists vs rs i).2.length + 1 ∧
        (foldBorderLists vs rs i).2.length = rs.length
  | _ :: _ :: vs, _ :: rs, 0, hlen => by
    have hvs : vs.length + 1 = rs.length + 1 := by simpa using hlen
    simp [foldBorderLists, hvs]
  | _ :: vs, _ :: rs, i + 1, hlen => by
    simp only [List.length_cons, Nat.succ.injEq] at hlen
    simp [foldBorderLists, length_foldBorderLists vs rs i hlen]
  | [], _, _, hlen => by simp at hlen
  | [_], [], 0, _ => by simp [foldBorderLists]
  | [_], [], i + 1, _ => by simp [foldBorderLists]
  | [_], _ :: _, _, hlen => by simp at hlen
  | _ :: _ :: _, [], _, hlen => by simp at hlen

/-- Folds a matching generator-inverse pair bordering relator `i` into the relator (rotating the
relator and deleting one letter from each adjacent spacer), if a foldable border exists at `i`. -/
def ExplicitProofWord.foldBorder [DecidableEq α] (E : ExplicitProofWord α) (i : ℕ) :
    ExplicitProofWord α where
  spacers := (foldBorderLists E.spacers E.rels i).1
  rels := (foldBorderLists E.spacers E.rels i).2
  length_spacers := (length_foldBorderLists E.spacers E.rels i E.length_spacers).1

@[simp, grind =]
theorem ExplicitProofWord.foldBorder_spacers [DecidableEq α] (E : ExplicitProofWord α) (i : ℕ) :
    (E.foldBorder i).spacers = (foldBorderLists E.spacers E.rels i).1 := by
  rfl

@[simp, grind =]
theorem ExplicitProofWord.foldBorder_rels [DecidableEq α] (E : ExplicitProofWord α) (i : ℕ) :
    (E.foldBorder i).rels = (foldBorderLists E.spacers E.rels i).2 := by
  rfl

/-- Definitional unfolding of `ExplicitProofWord.foldBorder`. -/
theorem ExplicitProofWord.foldBorder_def [DecidableEq α] (E : ExplicitProofWord α) (i : ℕ) :
    E.foldBorder i =
      { spacers := (foldBorderLists E.spacers E.rels i).1
        rels := (foldBorderLists E.spacers E.rels i).2
        length_spacers :=
          (congrArg List.length (E.foldBorder_spacers i)).symm.trans
            ((E.foldBorder i).length_spacers.trans
              (congrArg (· + 1) (congrArg List.length (E.foldBorder_rels i)))) } := by
  rfl

private lemma foldBorderTriple_props [DecidableEq α] (v₁ v₂ r : List (α × Bool)) :
    let t := foldBorderTriple v₁ v₂ r
    FreeGroup.mk t.1 * FreeGroup.mk t.2.2 * FreeGroup.mk t.2.1 =
      FreeGroup.mk v₁ * FreeGroup.mk r * FreeGroup.mk v₂ ∧
    FreeGroup.mk t.1 * FreeGroup.mk t.2.1 = FreeGroup.mk v₁ * FreeGroup.mk v₂ ∧
    List.IsRotated t.2.2 r ∧
    (FreeGroup.IsReduced v₁ → FreeGroup.IsReduced t.1) ∧
    (FreeGroup.IsReduced v₂ → FreeGroup.IsReduced t.2.1) := by
  dsimp only [foldBorderTriple]
  cases h1 : v₁.getLast? with
  | none => exact ⟨rfl, rfl, List.IsRotated.refl r, id, id⟩
  | some x =>
    cases h2 : v₂.head? with
    | none => exact ⟨rfl, rfl, List.IsRotated.refl r, id, id⟩
    | some y =>
      dsimp only
      split_ifs with hy hhead hlast
      · subst hy
        have hne₁ : v₁ ≠ [] := fun h ↦ by simp [h] at h1
        have hlast1 : v₁.getLast hne₁ = x := by
          obtain ⟨ys, hys⟩ := List.getLast?_eq_some_iff.mp h1; simp [hys]
        have hv₁_eq : v₁ = v₁.dropLast ++ [x] := by
          simpa [hlast1] using (List.dropLast_append_getLast hne₁).symm
        have hv₂_eq : v₂ = (x.1, !x.2) :: v₂.tail := (List.cons_head?_tail h2).symm
        have hr_eq : r = (x.1, !x.2) :: r.tail := (List.cons_head?_tail hhead).symm
        have hcancel : FreeGroup.mk [x] * FreeGroup.mk [(x.1, !x.2)] = 1 := by
          rw [← FreeGroup.inv_mk_singleton, mul_inv_cancel]
        refine ⟨?_, ?_, ?_, fun h ↦ h.infix (List.dropLast_prefix _).isInfix,
          fun h ↦ h.infix (List.tail_suffix _).isInfix⟩
        · conv_rhs => rw [hv₁_eq, hr_eq, hv₂_eq]
          rw [show (x.1, !x.2) :: r.tail = [(x.1, !x.2)] ++ r.tail from rfl,
            show (x.1, !x.2) :: v₂.tail = [(x.1, !x.2)] ++ v₂.tail from rfl]
          simp only [← FreeGroup.mul_mk, mul_assoc]
          rw [← mul_assoc (FreeGroup.mk [x]) (FreeGroup.mk [(x.1, !x.2)]), hcancel, one_mul]
        · conv_rhs => rw [hv₁_eq, hv₂_eq]
          rw [show (x.1, !x.2) :: v₂.tail = [(x.1, !x.2)] ++ v₂.tail from rfl]
          simp only [← FreeGroup.mul_mk, mul_assoc]
          rw [← mul_assoc (FreeGroup.mk [x]) (FreeGroup.mk [(x.1, !x.2)]), hcancel, one_mul]
        · nth_rw 2 [hr_eq]; exact List.IsRotated.cons_append_singleton.symm
      · subst hy
        have hne₁ : v₁ ≠ [] := fun h ↦ by simp [h] at h1
        have hner : r ≠ [] := fun h ↦ by simp [h] at hlast
        have hlast1 : v₁.getLast hne₁ = x := by
          obtain ⟨ys, hys⟩ := List.getLast?_eq_some_iff.mp h1; simp [hys]
        have hlastr : r.getLast hner = x := by
          obtain ⟨ys, hys⟩ := List.getLast?_eq_some_iff.mp hlast; simp [hys]
        have hv₁_eq : v₁ = v₁.dropLast ++ [x] := by
          simpa [hlast1] using (List.dropLast_append_getLast hne₁).symm
        have hv₂_eq : v₂ = (x.1, !x.2) :: v₂.tail := (List.cons_head?_tail h2).symm
        have hr_eq : r = r.dropLast ++ [x] := by
          simpa [hlastr] using (List.dropLast_append_getLast hner).symm
        have hcancel : FreeGroup.mk [x] * FreeGroup.mk [(x.1, !x.2)] = 1 := by
          rw [← FreeGroup.inv_mk_singleton, mul_inv_cancel]
        refine ⟨?_, ?_, ?_, fun h ↦ h.infix (List.dropLast_prefix _).isInfix,
          fun h ↦ h.infix (List.tail_suffix _).isInfix⟩
        · conv_rhs => rw [hv₁_eq, hr_eq, hv₂_eq]
          rw [show x :: r.dropLast = [x] ++ r.dropLast from rfl,
            show (x.1, !x.2) :: v₂.tail = [(x.1, !x.2)] ++ v₂.tail from rfl]
          simp only [← FreeGroup.mul_mk, mul_assoc]
          rw [← mul_assoc (FreeGroup.mk [x]) (FreeGroup.mk [(x.1, !x.2)]), hcancel, one_mul]
        · conv_rhs => rw [hv₁_eq, hv₂_eq]
          rw [show (x.1, !x.2) :: v₂.tail = [(x.1, !x.2)] ++ v₂.tail from rfl]
          simp only [← FreeGroup.mul_mk, mul_assoc]
          rw [← mul_assoc (FreeGroup.mk [x]) (FreeGroup.mk [(x.1, !x.2)]), hcancel, one_mul]
        · rw [← hlastr]; exact List.IsRotated.cons_getLast_dropLast r hner
      · exact ⟨rfl, rfl, List.IsRotated.refl r, id, id⟩
      · exact ⟨rfl, rfl, List.IsRotated.refl r, id, id⟩

private lemma alternatingWordProd_split {vs rs : List (List (α × Bool))}
    (hlen : vs.length = rs.length) :
    ∃ tail : FreeGroup α, ∀ v : List (α × Bool),
      alternatingWordProd (v :: vs) rs = FreeGroup.mk v * tail := by
  cases vs with
  | nil =>
    cases rs with
    | nil => exact ⟨1, fun v ↦ by simp [alternatingWordProd]⟩
    | cons _ _ => simp at hlen
  | cons v₃ vs' =>
    cases rs with
    | nil => simp at hlen
    | cons r₂ rs' =>
      refine ⟨FreeGroup.mk r₂ * alternatingWordProd (v₃ :: vs') rs', fun v ↦ ?_⟩
      rw [alternatingWordProd, mul_assoc]

private lemma alternatingWordProd_foldBorderLists [DecidableEq α] :
    ∀ (vs rs : List (List (α × Bool))) (i : ℕ),
      vs.length = rs.length + 1 →
      alternatingWordProd (foldBorderLists vs rs i).1 (foldBorderLists vs rs i).2 =
        alternatingWordProd vs rs
  | v₁ :: v₂ :: vs, r :: rs, 0, hlen => by
    obtain ⟨tail, htail⟩ := alternatingWordProd_split (by simp_all : vs.length = rs.length)
    have hmul := (foldBorderTriple_props v₁ v₂ r).1
    simp only [foldBorderLists, alternatingWordProd, htail, ← mul_assoc, hmul]
  | v :: vs, r :: rs, i + 1, hlen => by
    simp only [List.length_cons, Nat.succ.injEq] at hlen
    simp only [foldBorderLists, alternatingWordProd,
      alternatingWordProd_foldBorderLists vs rs i hlen]
  | [], _, _, hlen => by simp at hlen
  | [_], [], 0, _ => rfl
  | [_], [], _ + 1, _ => rfl
  | [_], _ :: _, _, hlen => by simp at hlen
  | _ :: _ :: _, [], _, hlen => by simp at hlen

/-- Folding a border generator-inverse pair preserves evaluation in `FreeGroup α`. -/
@[simp, grind =]
theorem ExplicitProofWord.foldBorder_eval [DecidableEq α] (E : ExplicitProofWord α) (i : ℕ) :
    (E.foldBorder i).eval = E.eval :=
  alternatingWordProd_foldBorderLists E.spacers E.rels i E.length_spacers

private lemma prod_foldBorderLists [DecidableEq α] :
    ∀ (vs rs : List (List (α × Bool))) (i : ℕ),
      vs.length = rs.length + 1 →
      ((foldBorderLists vs rs i).1.map FreeGroup.mk).prod = (vs.map FreeGroup.mk).prod
  | v₁ :: v₂ :: vs, r :: rs, 0, _ => by
    have hmul := (foldBorderTriple_props v₁ v₂ r).2.1
    simp only [foldBorderLists, List.map_cons, List.prod_cons, ← mul_assoc, hmul]
  | v :: vs, r :: rs, i + 1, hlen => by
    simp only [List.length_cons, Nat.succ.injEq] at hlen
    simp only [foldBorderLists, List.map_cons, List.prod_cons,
      prod_foldBorderLists vs rs i hlen]
  | [], _, _, hlen => by simp at hlen
  | [_], [], 0, _ => rfl
  | [_], [], _ + 1, _ => rfl
  | [_], _ :: _, _, hlen => by simp at hlen
  | _ :: _ :: _, [], _, hlen => by simp at hlen

/-- Folding a border generator-inverse pair preserves the excised spacer product. -/
@[simp, grind =]
theorem ExplicitProofWord.foldBorder_excise [DecidableEq α] (E : ExplicitProofWord α) (i : ℕ) :
    (E.foldBorder i).excise = E.excise :=
  prod_foldBorderLists E.spacers E.rels i E.length_spacers

private lemma foldBorderLists_rels_forall₂ [DecidableEq α] :
    ∀ (vs rs : List (List (α × Bool))) (i : ℕ),
      vs.length = rs.length + 1 →
      List.Forall₂ List.IsRotated (foldBorderLists vs rs i).2 rs
  | v₁ :: v₂ :: _, r :: rs, 0, _ =>
    List.Forall₂.cons (foldBorderTriple_props v₁ v₂ r).2.2.1
      (List.forall₂_same.mpr fun _ _ ↦ List.IsRotated.refl _)
  | _ :: vs, r :: rs, i + 1, hlen => by
    simp only [List.length_cons, Nat.succ.injEq] at hlen
    exact List.Forall₂.cons (List.IsRotated.refl r) (foldBorderLists_rels_forall₂ vs rs i hlen)
  | [], _, _, hlen => by simp at hlen
  | [_], [], 0, _ => List.Forall₂.nil
  | [_], [], i + 1, _ => List.Forall₂.nil
  | [_], _ :: _, _, hlen => by simp at hlen
  | _ :: _ :: _, [], 0, _ => List.Forall₂.nil
  | _ :: _ :: _, [], _ + 1, _ => List.Forall₂.nil

/-- Folding a border at relator index `i` replaces `E.rels[i]` by a cyclic rotation. -/
theorem ExplicitProofWord.foldBorder_rel_isRotated [DecidableEq α] (E : ExplicitProofWord α)
    {i : ℕ} {r₀ : List (α × Bool)} (hr₀ : E.rels[i]? = some r₀) :
    ∃ r', (E.foldBorder i).rels[i]? = some r' ∧ List.IsRotated r' r₀ := by
  have hfor := foldBorderLists_rels_forall₂ E.spacers E.rels i E.length_spacers
  have hi : i < E.rels.length := (List.getElem?_eq_some_iff.mp hr₀).1
  have hi' : i < (E.foldBorder i).rels.length := by
    simpa [ExplicitProofWord.foldBorder, hfor.length_eq] using hi
  refine ⟨(E.foldBorder i).rels[i], List.getElem?_eq_getElem hi', ?_⟩
  have hget : E.rels[i] = r₀ := by simpa [hr₀] using (List.getElem?_eq_getElem hi).symm
  simpa [ExplicitProofWord.foldBorder, hget] using hfor.get hi' hi

private lemma foldBorderLists_length_sum [DecidableEq α] :
    ∀ (vs rs : List (List (α × Bool))) (i : ℕ) (v₁ v₂ r : List (α × Bool)) (x : α × Bool),
      vs[i]? = some v₁ → vs[i + 1]? = some v₂ → rs[i]? = some r →
      v₁.getLast? = some x → v₂.head? = some (x.1, !x.2) →
      (r.head? = some (x.1, !x.2) ∨ r.getLast? = some x) →
      ((foldBorderLists vs rs i).1.map List.length).sum +
        ((foldBorderLists vs rs i).2.map List.length).sum + 2 =
        (vs.map List.length).sum + (rs.map List.length).sum
  | v₁' :: v₂' :: vs, r' :: rs, 0, v₁, v₂, r, x, hv₁, hv₂, hr, hlast1, hhead2, hrel => by
    simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at hv₁ hv₂ hr
    rcases hv₁ with rfl; rcases hv₂ with rfl; rcases hr with rfl
    have hne1 : v₁' ≠ [] := fun h ↦ by simp [h] at hlast1
    have hne2 : v₂' ≠ [] := fun h ↦ by simp [h] at hhead2
    have hner : r' ≠ [] := by rcases hrel with h | h <;> intro hnil <;> simp [hnil] at h
    have hd1 : v₁'.dropLast.length + 1 = v₁'.length := by
      rw [List.length_dropLast]; exact Nat.sub_add_cancel (List.length_pos_of_ne_nil hne1)
    have ht2 : v₂'.tail.length + 1 = v₂'.length := by
      rw [List.length_tail]; exact Nat.sub_add_cancel (List.length_pos_of_ne_nil hne2)
    have htr : r'.tail.length + 1 = r'.length := by
      rw [List.length_tail]; exact Nat.sub_add_cancel (List.length_pos_of_ne_nil hner)
    have hdr : 1 + r'.dropLast.length = r'.length := by
      rw [List.length_dropLast, Nat.add_comm]
      exact Nat.sub_add_cancel (List.length_pos_of_ne_nil hner)
    simp only [foldBorderLists, foldBorderTriple, hlast1, hhead2, ↓reduceIte]
    rcases hrel with hhead | hlast
    · simp only [hhead, ↓reduceIte, List.map_cons, List.sum_cons, List.length_append,
        List.length_singleton]
      omega
    · by_cases hhead : r'.head? = some (x.1, !x.2)
      · simp only [hhead, ↓reduceIte, List.map_cons, List.sum_cons, List.length_append,
          List.length_singleton]
        omega
      · simp only [hhead, hlast, ↓reduceIte, List.map_cons, List.sum_cons, List.length_cons]
        omega
  | v :: vs, r :: rs, i + 1, v₁, v₂, r₀, x, hv₁, hv₂, hr, hlast1, hhead2, hrel => by
    simp only [List.getElem?_cons_succ] at hv₁ hv₂ hr
    have ih := foldBorderLists_length_sum vs rs i v₁ v₂ r₀ x hv₁ hv₂ hr hlast1 hhead2 hrel
    simp only [foldBorderLists, List.map_cons, List.sum_cons]
    omega
  | [], _, _, _, _, _, _, hv₁, _, _, _, _, _ => by simp at hv₁
  | [_], _, _, _, _, _, _, _, hv₂, _, _, _, _ => by simp at hv₂
  | _ :: _ :: _, [], _, _, _, _, _, _, _, hr, _, _, _ => by simp at hr

/-- Folding a valid border at index `i` strictly decreases `totalLengthWithParens` by `2`. -/
theorem ExplicitProofWord.foldBorder_totalLengthWithParens [DecidableEq α]
    {E : ExplicitProofWord α} {i : ℕ} (hi : E.HasFoldableBorderAt i) :
    (E.foldBorder i).totalLengthWithParens + 2 = E.totalLengthWithParens := by
  obtain ⟨v₁, v₂, r, x, hv₁, hv₂, hr, hlast1, hhead2, hrel⟩ := hi
  have hsum := foldBorderLists_length_sum E.spacers E.rels i v₁ v₂ r x hv₁ hv₂ hr
    hlast1 hhead2 hrel
  have hlen : (foldBorderLists E.spacers E.rels i).2.length = E.rels.length :=
    (length_foldBorderLists E.spacers E.rels i E.length_spacers).2
  simp only [ExplicitProofWord.totalLengthWithParens_def, ExplicitProofWord.totalLength_def,
    ExplicitProofWord.foldBorder, hlen]
  omega

private lemma foldBorderLists_isReduced_spacers [DecidableEq α] :
    ∀ (vs rs : List (List (α × Bool))) (i : ℕ),
      (∀ v ∈ vs, FreeGroup.IsReduced v) →
      ∀ v ∈ (foldBorderLists vs rs i).1, FreeGroup.IsReduced v
  | v₁ :: v₂ :: vs, r :: rs, 0, hvs, v, hv => by
    simp only [foldBorderLists, List.mem_cons] at hv
    rcases hv with rfl | rfl | hv
    · exact (foldBorderTriple_props v₁ v₂ r).2.2.2.1 (hvs v₁ List.mem_cons_self)
    · exact (foldBorderTriple_props v₁ v₂ r).2.2.2.2
        (hvs v₂ (List.mem_cons_of_mem _ List.mem_cons_self))
    · exact hvs v (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hv))
  | _ :: vs, _ :: rs, i + 1, hvs, v, hv => by
    simp only [foldBorderLists, List.mem_cons] at hv
    rcases hv with rfl | hv
    · exact hvs v List.mem_cons_self
    · exact foldBorderLists_isReduced_spacers vs rs i
        (fun w hw ↦ hvs w (List.mem_cons_of_mem _ hw)) v hv
  | [], _, _, _, v, hv => by simp [foldBorderLists] at hv
  | [v₀], [], 0, hvs, v, hv => hvs v (by simpa [foldBorderLists] using hv)
  | [v₀], [], i + 1, hvs, v, hv => hvs v (by simpa [foldBorderLists] using hv)
  | [v₀], r :: rs, 0, hvs, v, hv => hvs v (by simpa [foldBorderLists] using hv)
  | _ :: _ :: _, [], 0, hvs, v, hv => hvs v (by simpa [foldBorderLists] using hv)
  | _ :: _ :: _, [], i + 1, hvs, v, hv => hvs v (by simpa [foldBorderLists] using hv)

/-- Folding a border preserves free reducedness of every spacer word. -/
theorem ExplicitProofWord.foldBorder_isReduced_spacers [DecidableEq α]
    {E : ExplicitProofWord α} (hvs : ∀ v ∈ E.spacers, FreeGroup.IsReduced v) (i : ℕ) :
    ∀ v ∈ (E.foldBorder i).spacers, FreeGroup.IsReduced v :=
  foldBorderLists_isReduced_spacers E.spacers E.rels i hvs

private lemma isCyclicallyReduced_of_isRotated {l₁ l₂ : List (α × Bool)}
    (hrot : List.IsRotated l₁ l₂) (h₂ : FreeGroup.IsCyclicallyReduced l₂) :
    FreeGroup.IsCyclicallyReduced l₁ := by
  have h1 : ∀ {l : List (α × Bool)},
      FreeGroup.IsCyclicallyReduced l → FreeGroup.IsCyclicallyReduced (l.rotate 1) := by
    intro l hl
    cases l with
    | nil => simp
    | cons a l =>
      rcases hl with ⟨hred, hcyc⟩
      simp only [List.rotate_cons_succ, List.rotate_zero, FreeGroup.isCyclicallyReduced_iff]
      refine ⟨List.isChain_append.mpr
        ⟨hred.tail, FreeGroup.IsReduced.singleton, fun x hx y hy ↦ ?_⟩, fun x hx y hy ↦ ?_⟩
      · simp only [List.head?_singleton, Option.mem_def, Option.some.injEq] at hy; subst hy
        have hx' : x ∈ (a :: l).getLast? := by
          cases l with
          | nil => simp at hx
          | cons b l' => simpa using hx
        exact hcyc x hx' a rfl
      · simp only [List.getLast?_concat, Option.mem_def, Option.some.injEq] at hx; subst hx
        cases l with
        | nil =>
          simp only [List.nil_append, List.head?_singleton, Option.mem_def, Option.some.injEq]
            at hy
          subst hy; exact fun _ ↦ rfl
        | cons b l' =>
          simp only [List.cons_append, List.head?_cons, Option.mem_def, Option.some.injEq] at hy
          subst hy; exact (FreeGroup.isReduced_cons_cons.mp hred).1
  obtain ⟨n, hn⟩ := hrot.symm
  subst hn
  clear hrot
  induction n with
  | zero => simpa using h₂
  | succ n ih => rw [← List.rotate_rotate]; exact h1 ih

/-- Folding a border preserves nonemptiness and cyclic reducedness of every relator word. -/
theorem ExplicitProofWord.foldBorder_isCyclicallyReduced_rels [DecidableEq α]
    {E : ExplicitProofWord α}
    (hrels : ∀ r ∈ E.rels, r ≠ [] ∧ FreeGroup.IsCyclicallyReduced r) (i : ℕ) :
    ∀ r ∈ (E.foldBorder i).rels, r ≠ [] ∧ FreeGroup.IsCyclicallyReduced r := by
  have hfor := foldBorderLists_rels_forall₂ E.spacers E.rels i E.length_spacers
  intro r hr
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hr
  have hj_len : j < E.rels.length := by
    simpa [ExplicitProofWord.foldBorder, hfor.length_eq] using hj
  have hrot : List.IsRotated (E.foldBorder i).rels[j] E.rels[j] := hfor.get hj hj_len
  obtain ⟨hne, hcyc⟩ := hrels E.rels[j] (List.getElem_mem hj_len)
  exact ⟨fun hnil ↦ hne (List.isRotated_nil_iff'.mp (hnil ▸ hrot)).symm,
    isCyclicallyReduced_of_isRotated hrot hcyc⟩

/-- Finds the least relator index with a foldable generator-inverse border, if one exists. -/
@[expose] def findFoldableBorderAux [DecidableEq α] :
    List (List (α × Bool)) → List (List (α × Bool)) → ℕ → Option ℕ
  | v₁ :: v₂ :: vs, r :: rs, idx =>
    match v₁.getLast?, v₂.head? with
    | some x, some y =>
      if y = (x.1, !x.2) ∧ (r.head? = some (x.1, !x.2) ∨ r.getLast? = some x) then
        some idx
      else findFoldableBorderAux (v₂ :: vs) rs (idx + 1)
    | _, _ => findFoldableBorderAux (v₂ :: vs) rs (idx + 1)
  | _, _, _ => none

/-- Finds the least relator index `i` at which `E` has a foldable border, or `none`. -/
@[expose] def ExplicitProofWord.findFoldableBorder? [DecidableEq α] (E : ExplicitProofWord α) :
    Option ℕ :=
  findFoldableBorderAux E.spacers E.rels 0

/-- Definitional unfolding of `ExplicitProofWord.findFoldableBorder?`. -/
theorem ExplicitProofWord.findFoldableBorder?_def [DecidableEq α] (E : ExplicitProofWord α) :
    E.findFoldableBorder? = findFoldableBorderAux E.spacers E.rels 0 := rfl

private lemma findFoldableBorderAux_shift [DecidableEq α]
    (vs rs : List (List (α × Bool))) (k : ℕ) :
    findFoldableBorderAux vs rs k = (findFoldableBorderAux vs rs 0).map (· + k) := by
  match vs, rs with
  | v₁ :: v₂ :: vs, r :: rs =>
    dsimp only [findFoldableBorderAux]
    cases h1 : v₁.getLast? <;> cases h2 : v₂.head?
    · simp only
      rw [findFoldableBorderAux_shift (v₂ :: vs) rs (k + 1),
        findFoldableBorderAux_shift (v₂ :: vs) rs 1, Option.map_map]
      congr 1; funext n; dsimp; omega
    · simp only
      rw [findFoldableBorderAux_shift (v₂ :: vs) rs (k + 1),
        findFoldableBorderAux_shift (v₂ :: vs) rs 1, Option.map_map]
      congr 1; funext n; dsimp; omega
    · simp only
      rw [findFoldableBorderAux_shift (v₂ :: vs) rs (k + 1),
        findFoldableBorderAux_shift (v₂ :: vs) rs 1, Option.map_map]
      congr 1; funext n; dsimp; omega
    · simp only
      split_ifs
      · simp
      · rw [findFoldableBorderAux_shift (v₂ :: vs) rs (k + 1),
          findFoldableBorderAux_shift (v₂ :: vs) rs 1, Option.map_map]
        congr 1; funext n; dsimp; omega
  | [], _ => rfl
  | [_], _ => rfl
  | _ :: _ :: _, [] => rfl

private lemma hasFoldableBorder_of_findFoldableBorderAux [DecidableEq α] :
    ∀ (vs rs : List (List (α × Bool))) {i : ℕ},
      findFoldableBorderAux vs rs 0 = some i →
      ∃ v₁ v₂ r x, vs[i]? = some v₁ ∧ vs[i + 1]? = some v₂ ∧ rs[i]? = some r ∧
        v₁.getLast? = some x ∧ v₂.head? = some (x.1, !x.2) ∧
        (r.head? = some (x.1, !x.2) ∨ r.getLast? = some x)
  | v₁ :: v₂ :: vs, r :: rs, i, hfind => by
    dsimp only [findFoldableBorderAux] at hfind
    cases h1 : v₁.getLast? with
    | none =>
      rw [h1, findFoldableBorderAux_shift] at hfind
      obtain ⟨j, hj, rfl⟩ := Option.map_eq_some_iff.mp hfind
      exact hasFoldableBorder_of_findFoldableBorderAux (v₂ :: vs) rs hj
    | some x =>
      cases h2 : v₂.head? with
      | none =>
        rw [h1, h2, findFoldableBorderAux_shift] at hfind
        obtain ⟨j, hj, rfl⟩ := Option.map_eq_some_iff.mp hfind
        exact hasFoldableBorder_of_findFoldableBorderAux (v₂ :: vs) rs hj
      | some y =>
        rw [h1, h2] at hfind; dsimp only at hfind
        split_ifs at hfind with hc
        · simp only [Option.some.injEq] at hfind; subst hfind
          exact ⟨v₁, v₂, r, x, rfl, rfl, rfl, h1, hc.1 ▸ h2, hc.2⟩
        · rw [findFoldableBorderAux_shift] at hfind
          obtain ⟨j, hj, rfl⟩ := Option.map_eq_some_iff.mp hfind
          exact hasFoldableBorder_of_findFoldableBorderAux (v₂ :: vs) rs hj
  | [], _, _, hfind => by simp [findFoldableBorderAux] at hfind
  | [_], _, _, hfind => by simp [findFoldableBorderAux] at hfind
  | _ :: _ :: _, [], _, hfind => by simp [findFoldableBorderAux] at hfind

private lemma not_hasFoldableBorder_of_findFoldableBorderAux_none [DecidableEq α] :
    ∀ (vs rs : List (List (α × Bool))),
      findFoldableBorderAux vs rs 0 = none →
      ∀ i v₁ v₂ r x, vs[i]? = some v₁ → vs[i + 1]? = some v₂ → rs[i]? = some r →
        v₁.getLast? = some x → v₂.head? = some (x.1, !x.2) →
        ¬ (r.head? = some (x.1, !x.2) ∨ r.getLast? = some x)
  | v₁ :: v₂ :: vs, r :: rs, hnone, i, u₁, u₂, r', x, hu₁, hu₂, hr', hl1, hh2, hrel => by
    dsimp only [findFoldableBorderAux] at hnone
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq, List.getElem?_cons_succ]
        at hu₁ hu₂ hr'
      rcases hu₁ with rfl; rcases hu₂ with rfl; rcases hr' with rfl
      rw [hl1, hh2] at hnone
      simp [hrel] at hnone
    | succ i =>
      simp only [List.getElem?_cons_succ] at hu₁ hu₂ hr'
      have hsub : findFoldableBorderAux (v₂ :: vs) rs 0 = none := by
        cases h1 : v₁.getLast? with
        | none => rw [h1, findFoldableBorderAux_shift] at hnone; simpa using hnone
        | some x0 => cases h2 : v₂.head? with
          | none => rw [h1, h2, findFoldableBorderAux_shift] at hnone; simpa using hnone
          | some y0 =>
            rw [h1, h2] at hnone; dsimp only at hnone; split_ifs at hnone
            rw [findFoldableBorderAux_shift] at hnone; simpa using hnone
      exact not_hasFoldableBorder_of_findFoldableBorderAux_none (v₂ :: vs) rs hsub i
        u₁ u₂ r' x hu₁ hu₂ hr' hl1 hh2 hrel
  | [], _, _, _, _, _, _, _, hu₁, _, _, _, _, _ => by simp at hu₁
  | [_], _, _, _, _, _, _, _, _, hu₂, _, _, _, _ => by simp at hu₂
  | _ :: _ :: _, [], _, _, _, _, _, _, _, _, hr', _, _, _ => by simp at hr'

/-- If `findFoldableBorder?` returns `some i`, then `E` has a foldable border at relator index
`i`. -/
theorem ExplicitProofWord.hasFoldableBorderAt_of_findFoldableBorder?_eq_some [DecidableEq α]
    {E : ExplicitProofWord α} {i : ℕ} (h : E.findFoldableBorder? = some i) :
    E.HasFoldableBorderAt i :=
  hasFoldableBorder_of_findFoldableBorderAux E.spacers E.rels h

/-- If `findFoldableBorder?` returns `none`, then `E` has no foldable border at any index. -/
theorem ExplicitProofWord.not_hasFoldableBorderAt_of_findFoldableBorder?_eq_none [DecidableEq α]
    {E : ExplicitProofWord α} (h : E.findFoldableBorder? = none) (i : ℕ) :
    ¬ E.HasFoldableBorderAt i := by
  rintro ⟨v₁, v₂, r, x, hv₁, hv₂, hr, hlast1, hhead2, hrel⟩
  exact not_hasFoldableBorder_of_findFoldableBorderAux_none E.spacers E.rels h i
    v₁ v₂ r x hv₁ hv₂ hr hlast1 hhead2 hrel

/-- Repeatedly folds matching generator-inverse borders into relators until no foldable border
remains, producing a standardised reduced form. -/
def ExplicitProofWord.standardise [DecidableEq α] (E : ExplicitProofWord α) :
    ExplicitProofWord α :=
  match h : E.findFoldableBorder? with
  | none => E
  | some i =>
    have _hlt : (E.foldBorder i).totalLengthWithParens < E.totalLengthWithParens := by
      have hhas : E.HasFoldableBorderAt i :=
        hasFoldableBorder_of_findFoldableBorderAux E.spacers E.rels h
      have hdec := E.foldBorder_totalLengthWithParens hhas
      omega
    (E.foldBorder i).standardise
termination_by E.totalLengthWithParens

/-- An `ExplicitProofWord` with no foldable border is fixed by `standardise`. -/
theorem ExplicitProofWord.standardise_eq_self_of_findFoldableBorder?_eq_none [DecidableEq α]
    {E : ExplicitProofWord α} (h : E.findFoldableBorder? = none) :
    E.standardise = E := by
  rw [ExplicitProofWord.standardise.eq_1]
  split <;> simp_all

/-- Unfolding step for `ExplicitProofWord.standardise` when `findFoldableBorder?` returns `some
i`. -/
theorem ExplicitProofWord.standardise_eq_of_findFoldableBorder?_eq_some [DecidableEq α]
    {E : ExplicitProofWord α} {i : ℕ} (h : E.findFoldableBorder? = some i) :
    E.standardise = (E.foldBorder i).standardise := by
  rw [ExplicitProofWord.standardise.eq_1]
  split <;> simp_all

/-- Definitional unfolding of `ExplicitProofWord.standardise`. -/
theorem ExplicitProofWord.standardise_def [DecidableEq α] (E : ExplicitProofWord α) :
    E.standardise = match E.findFoldableBorder? with
      | none => E
      | some i => (E.foldBorder i).standardise := by
  cases h : E.findFoldableBorder? with
  | none => simpa using ExplicitProofWord.standardise_eq_self_of_findFoldableBorder?_eq_none h
  | some i => simpa using ExplicitProofWord.standardise_eq_of_findFoldableBorder?_eq_some h

/-- Standardising an `ExplicitProofWord` preserves its evaluation in `FreeGroup α`. -/
@[simp, grind =]
theorem ExplicitProofWord.standardise_eval [DecidableEq α] (E : ExplicitProofWord α) :
    E.standardise.eval = E.eval := by
  fun_induction ExplicitProofWord.standardise E with
  | case1 E hnone => rfl
  | case2 E i hsome _ ih => rw [ih, ExplicitProofWord.foldBorder_eval]

/-- Standardising an `ExplicitProofWord` preserves its excised spacer product. -/
@[simp, grind =]
theorem ExplicitProofWord.standardise_excise [DecidableEq α] (E : ExplicitProofWord α) :
    E.standardise.excise = E.excise := by
  fun_induction ExplicitProofWord.standardise E with
  | case1 E hnone => rfl
  | case2 E i hsome _ ih => rw [ih, ExplicitProofWord.foldBorder_excise]

private lemma forall₂_isRotated_trans :
    ∀ {l₁ l₂ l₃ : List (List (α × Bool))},
      List.Forall₂ List.IsRotated l₁ l₂ → List.Forall₂ List.IsRotated l₂ l₃ →
      List.Forall₂ List.IsRotated l₁ l₃
  | [], [], [], .nil, .nil => .nil
  | _ :: _, _ :: _, _ :: _, .cons h₁ h₁s, .cons h₂ h₂s =>
    .cons (h₁.trans h₂) (forall₂_isRotated_trans h₁s h₂s)

/-- Standardising an `ExplicitProofWord` preserves each relator up to cyclic rotation. -/
theorem ExplicitProofWord.standardise_rels_isRotated [DecidableEq α] (E : ExplicitProofWord α) :
    List.Forall₂ List.IsRotated E.standardise.rels E.rels := by
  fun_induction ExplicitProofWord.standardise E with
  | case1 E hnone => exact List.forall₂_same.mpr fun _ _ ↦ List.IsRotated.refl _
  | case2 E i hsome _ ih =>
    exact forall₂_isRotated_trans ih
      (foldBorderLists_rels_forall₂ E.spacers E.rels i E.length_spacers)

/-- Every `ExplicitProofWord` with freely reduced spacers, nonempty cyclically reduced relators,
and excised spacer product `1` standardises to an `IsStandardisedReducedForm`. -/
theorem ExplicitProofWord.isStandardisedReducedForm_standardise [DecidableEq α]
    {E : ExplicitProofWord α} (hsp : ∀ v ∈ E.spacers, FreeGroup.IsReduced v)
    (hrels : ∀ r ∈ E.rels, r ≠ [] ∧ FreeGroup.IsCyclicallyReduced r) (hexc : E.excise = 1) :
    E.standardise.IsStandardisedReducedForm := by
  fun_induction ExplicitProofWord.standardise E with
  | case1 E hnone =>
    refine ⟨hsp, hrels, hexc,
      ExplicitProofWord.not_hasFoldableBorderAt_of_findFoldableBorder?_eq_none hnone⟩
  | case2 E i hsome _ ih =>
    exact ih (E.foldBorder_isReduced_spacers hsp i)
      (E.foldBorder_isCyclicallyReduced_rels hrels i) (by simpa using hexc)

/-- Non-vacuity benchmark: folding the border pair `(a, A)` in `a(babababa)A` yields
`(abababab)` in standardised reduced form, preserving evaluation and reducing
`totalLengthWithParens` from `12` to `10`. -/
theorem foldBorder_ramsay_example :
    let a : Bool × Bool := (true, true)
    let A : Bool × Bool := (true, false)
    let b : Bool × Bool := (false, true)
    let E : ExplicitProofWord Bool := {
      spacers := [[a], [A]]
      rels := [[b, a, b, a, b, a, b, a]]
      length_spacers := rfl
    }
    (E.foldBorder 0).spacers = [[], []] ∧
    (E.foldBorder 0).rels = [[a, b, a, b, a, b, a, b]] ∧
    (E.foldBorder 0).eval = E.eval ∧
    (E.foldBorder 0).totalLengthWithParens = 10 ∧
    E.totalLengthWithParens = 12 ∧
    (E.foldBorder 0).IsStandardisedReducedForm := by
  intro a A b E
  have hsp : (E.foldBorder 0).spacers = [[], []] := rfl
  have hrels : (E.foldBorder 0).rels = [[a, b, a, b, a, b, a, b]] := rfl
  refine ⟨hsp, hrels, ExplicitProofWord.foldBorder_eval E 0, rfl, rfl, ?_⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro v hv; rw [hsp] at hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl <;> exact FreeGroup.IsReduced.nil
  · intro r hr; rw [hrels] at hr; simp only [List.mem_singleton] at hr; subst hr
    refine ⟨by simp, ?_⟩
    rw [FreeGroup.isCyclicallyReduced_iff]
    exact ⟨by simp [FreeGroup.IsReduced, a, b], by simp [a, b]⟩
  · rw [ExplicitProofWord.excise_def, hsp]; simp [FreeGroup.one_eq_mk]
  · rintro i ⟨v₁, v₂, r, x, hv₁, hv₂, hr, hlast1, _, _⟩
    cases i with
    | zero =>
      rw [hsp] at hv₁; simp only [List.getElem?_cons_zero, Option.some.injEq] at hv₁
      subst hv₁; simp at hlast1
    | succ i =>
      rw [hrels] at hr; simp at hr

end PresentedGroup

end Papers.arxiv_2401_13859

end
