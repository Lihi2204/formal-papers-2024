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

public import PaperLib.Computability.EffectiveAlgebra.Presentation

import TauCeti.GroupTheory.FreeGroup.Reduce

/-!
# Proof Words, Reduced Proof Words, Target Reduction, and Recursive Enumerability

Formalization of the proof-word framework from Sections 1 and 2 of Colin Ramsay,
*Proving the 5-Engel identity in the 2-generator group of exponent four*
(`main.tex`, `arXiv:2401.13859`).

## Main declarations

- **Proof words (Equation (1))**: `PresentedGroup.ProofFactor`, `PresentedGroup.ProofFactor.eval`,
  `PresentedGroup.ProofFactor.inv`, `PresentedGroup.ProofWord`, `PresentedGroup.ProofWord.eval`,
  `PresentedGroup.ProofWord.Valid`, `PresentedGroup.ProofWord.inv`,
  `PresentedGroup.mem_normalClosure_iff_exists_proofWord`,
  `PresentedGroup.mk_eq_one_iff_exists_proofWord`.
- **Reduced proof words**: `PresentedGroup.ReducedProofWord`,
  `PresentedGroup.ReducedProofWord.empty`, `PresentedGroup.ReducedProofWord.Valid`,
  `PresentedGroup.ReducedProofWord.eval`, `PresentedGroup.ReducedProofWord.excise`,
  `PresentedGroup.ReducedProofWord.excise_eq_one`,
  `PresentedGroup.ReducedProofWord.eval_mem_normalClosure`,
  `PresentedGroup.ReducedProofWord.ofProofWord`,
  `PresentedGroup.ReducedProofWord.eval_ofProofWord`,
  `PresentedGroup.ReducedProofWord.valid_ofProofWord`,
  `PresentedGroup.mem_normalClosure_iff_exists_reducedProofWord`.
- **Moves and generation from the empty word**: `PresentedGroup.ProofMove`,
  `PresentedGroup.ReducedProofWord.applyMove`, `PresentedGroup.ReducedProofWord.applyMoves`,
  `PresentedGroup.ReducedProofWord.applyMove_valid`,
  `PresentedGroup.ReducedProofWord.applyMove_eval`, `PresentedGroup.GeneratedFromEmpty`,
  `PresentedGroup.theorem1_reducedProofWord_generatedFromEmpty`,
  `PresentedGroup.mk_eq_one_iff_exists_generatedFromEmpty`.
- **Target reduction (Equations (3)–(4))**: `PresentedGroup.targetReduceWord`,
  `PresentedGroup.targetReduceWord_eq_one_iff`.
- **Recursive enumerability of trivial words**:
  `PresentedGroup.rePred_trivialWord_via_moves`,
  `PresentedGroup.rePred_trivialWord_via_moves_of_finite`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2401.13859`):
- Section 1 (`lines 72–78`): `PresentedGroup.rePred_trivialWord_via_moves`,
  `PresentedGroup.rePred_trivialWord_via_moves_of_finite`.
- Section 2 (`lines 91–185`):
  - Equation (1) (`\label{eqn1}`, `lines 103–113`): `PresentedGroup.ProofFactor`,
    `PresentedGroup.ProofWord`, `PresentedGroup.mem_normalClosure_iff_exists_proofWord`,
    `PresentedGroup.mk_eq_one_iff_exists_proofWord`.
  - Reduced proof words (`lines 114–122`): `PresentedGroup.ReducedProofWord`,
    `PresentedGroup.ReducedProofWord.ofProofWord`,
    `PresentedGroup.mem_normalClosure_iff_exists_reducedProofWord`.
  - Theorem 1 (`\label{thm1}`, Eq. (2) `\label{eqn2}`, `lines 123–153`):
    `PresentedGroup.ProofMove`, `PresentedGroup.GeneratedFromEmpty`,
    `PresentedGroup.theorem1_reducedProofWord_generatedFromEmpty`,
    `PresentedGroup.mk_eq_one_iff_exists_generatedFromEmpty`.
  - Target reduction (Eqs. (3)–(4) `\label{eqn3}`, `\label{eqn4}`, `lines 155–185`):
    `PresentedGroup.targetReduceWord`, `PresentedGroup.targetReduceWord_eq_one_iff`.
-/

public section

namespace Papers.arxiv_2401_13859

namespace PresentedGroup

section ProofWord

variable {α : Type*}

/-- A single conjugated relator factor `u⁻¹ * r^{±1} * u` in a free group `FreeGroup α`. -/
@[ext]
structure ProofFactor (α : Type*) where
  /-- The conjugating word `u`. -/
  conjWord : FreeGroup α
  /-- The relator word `r`. -/
  rel : FreeGroup α
  /-- Sign flag: `true` for `r`, `false` for `r⁻¹`. -/
  sign : Bool

/-- Evaluation of a `ProofFactor` in `FreeGroup α` as `u⁻¹ * r^{±1} * u`. -/
@[expose] def ProofFactor.eval (f : ProofFactor α) : FreeGroup α :=
  f.conjWord⁻¹ * cond f.sign f.rel f.rel⁻¹ * f.conjWord

/-- Definitional unfolding of `ProofFactor.eval`. -/
theorem ProofFactor.eval_def (f : ProofFactor α) :
    f.eval = f.conjWord⁻¹ * cond f.sign f.rel f.rel⁻¹ * f.conjWord := (rfl)

@[simp, grind =]
theorem ProofFactor.eval_mk (u r : FreeGroup α) (s : Bool) :
    (ProofFactor.mk u r s).eval = u⁻¹ * cond s r r⁻¹ * u := (rfl)

/-- Formal inverse of a `ProofFactor`, obtained by flipping its relator sign. -/
@[expose] def ProofFactor.inv (f : ProofFactor α) : ProofFactor α :=
  ⟨f.conjWord, f.rel, !f.sign⟩

/-- Definitional unfolding of `ProofFactor.inv`. -/
theorem ProofFactor.inv_def (f : ProofFactor α) :
    f.inv = ⟨f.conjWord, f.rel, !f.sign⟩ := (rfl)

@[simp, grind =]
theorem ProofFactor.eval_inv (f : ProofFactor α) : f.inv.eval = f.eval⁻¹ := by
  cases f with
  | mk u r s => cases s <;> simp [ProofFactor.eval_def, ProofFactor.inv_def, mul_assoc]

/-- A proof word is a list of conjugated relator factors `uᵢ⁻¹ * rᵢ^{±1} * uᵢ`. -/
abbrev ProofWord (α : Type*) := List (ProofFactor α)

/-- Evaluation of a `ProofWord` as the product of its factors in `FreeGroup α`. -/
@[expose] def ProofWord.eval (p : ProofWord α) : FreeGroup α :=
  (p.map ProofFactor.eval).prod

/-- Definitional unfolding of `ProofWord.eval`. -/
theorem ProofWord.eval_def (p : ProofWord α) :
    p.eval = (p.map ProofFactor.eval).prod := (rfl)

@[simp, grind =]
theorem ProofWord.eval_nil : ProofWord.eval ([] : ProofWord α) = 1 := (rfl)

@[simp, grind =]
theorem ProofWord.eval_cons (f : ProofFactor α) (p : ProofWord α) :
    ProofWord.eval (f :: p) = f.eval * p.eval := by
  simp [ProofWord.eval_def]

@[simp, grind =]
theorem ProofWord.eval_append (p q : ProofWord α) :
    ProofWord.eval (p ++ q) = p.eval * q.eval := by
  simp [ProofWord.eval_def]

/-- Validity of a `ProofWord` with respect to a relator set `R`: every factor uses `r ∈ R`. -/
@[expose] def ProofWord.Valid (R : Set (FreeGroup α)) (p : ProofWord α) : Prop :=
  ∀ f ∈ p, f.rel ∈ R

/-- Definitional unfolding of `ProofWord.Valid`. -/
theorem ProofWord.valid_def (R : Set (FreeGroup α)) (p : ProofWord α) :
    p.Valid R = ∀ f ∈ p, f.rel ∈ R := (rfl)

@[simp]
theorem ProofWord.valid_nil (R : Set (FreeGroup α)) : ProofWord.Valid R ([] : ProofWord α) :=
  fun _ h ↦ by simp at h

@[simp, grind =]
theorem ProofWord.valid_cons (R : Set (FreeGroup α)) (f : ProofFactor α) (p : ProofWord α) :
    ProofWord.Valid R (f :: p) ↔ f.rel ∈ R ∧ p.Valid R := by
  simp [ProofWord.valid_def]

@[simp, grind =]
theorem ProofWord.valid_append (R : Set (FreeGroup α)) (p q : ProofWord α) :
    ProofWord.Valid R (p ++ q) ↔ p.Valid R ∧ q.Valid R := by
  simp [ProofWord.valid_def, or_imp, forall_and]

/-- Formal inverse of a `ProofWord`, reversing the factors and inverting each relator sign. -/
@[expose] def ProofWord.inv (p : ProofWord α) : ProofWord α :=
  (p.map ProofFactor.inv).reverse

/-- Definitional unfolding of `ProofWord.inv`. -/
theorem ProofWord.inv_def (p : ProofWord α) :
    p.inv = (p.map ProofFactor.inv).reverse := (rfl)

@[simp, grind =]
theorem ProofWord.eval_inv (p : ProofWord α) : p.inv.eval = p.eval⁻¹ := by
  induction p with
  | nil => simp [ProofWord.inv_def, ProofWord.eval_def]
  | cons f p ih =>
    rw [ProofWord.inv_def, List.map_cons, List.reverse_cons, ProofWord.eval_def, List.map_append,
      List.prod_append]
    simp [← ProofWord.inv_def, ← ProofWord.eval_def, ih, mul_inv_rev]

@[simp, grind =]
theorem ProofWord.valid_inv (R : Set (FreeGroup α)) (p : ProofWord α) :
    p.inv.Valid R ↔ p.Valid R := by
  simp [ProofWord.valid_def, ProofWord.inv_def, ProofFactor.inv_def]

private lemma ProofFactor.eval_mem_normalClosure {R : Set (FreeGroup α)} {f : ProofFactor α}
    (hf : f.rel ∈ R) : f.eval ∈ Subgroup.normalClosure R := by
  have hr : cond f.sign f.rel f.rel⁻¹ ∈ Subgroup.normalClosure R := by
    cases f.sign
    · exact (Subgroup.normalClosure R).inv_mem (Subgroup.subset_normalClosure hf)
    · exact Subgroup.subset_normalClosure hf
  simpa [ProofFactor.eval_def] using
    (Subgroup.normalClosure_normal (s := R)).conj_mem _ hr f.conjWord⁻¹

/-- An element `w : FreeGroup α` lies in the normal closure of `R` if and only if it is the
evaluation of a valid `ProofWord` over `R`. -/
theorem mem_normalClosure_iff_exists_proofWord {R : Set (FreeGroup α)} {w : FreeGroup α} :
    w ∈ Subgroup.normalClosure R ↔ ∃ p : ProofWord α, p.Valid R ∧ p.eval = w := by
  constructor
  · intro hw
    rw [Subgroup.normalClosure] at hw
    refine Subgroup.closure_induction ?_ ?_ ?_ ?_ hw
    · intro x hx
      obtain ⟨r, hr, hconj⟩ := Group.mem_conjugatesOfSet_iff.mp hx
      obtain ⟨u, rfl⟩ := isConj_iff.mp hconj
      exact ⟨[⟨u⁻¹, r, true⟩], by simp [hr], by simp [ProofWord.eval_def]⟩
    · exact ⟨[], ProofWord.valid_nil R, rfl⟩
    · rintro x y _ _ ⟨px, hpx, rfl⟩ ⟨py, hpy, rfl⟩
      exact ⟨px ++ py, (ProofWord.valid_append R px py).mpr ⟨hpx, hpy⟩,
        ProofWord.eval_append px py⟩
    · rintro x _ ⟨p, hp, rfl⟩
      exact ⟨p.inv, (ProofWord.valid_inv R p).mpr hp, ProofWord.eval_inv p⟩
  · rintro ⟨p, hp, rfl⟩
    induction p with
    | nil => simp [ProofWord.eval_def]
    | cons f p ih =>
      rw [ProofWord.valid_cons] at hp
      rw [ProofWord.eval_cons]
      exact (Subgroup.normalClosure R).mul_mem (ProofFactor.eval_mem_normalClosure hp.1) (ih hp.2)

/-- An element `w : FreeGroup α` is trivial in `PresentedGroup R` if and only if it is the
evaluation of a valid `ProofWord` over `R`. -/
theorem mk_eq_one_iff_exists_proofWord {R : Set (FreeGroup α)} {w : FreeGroup α} :
    PresentedGroup.mk R w = 1 ↔ ∃ p : ProofWord α, p.Valid R ∧ p.eval = w :=
  PresentedGroup.mk_eq_one_iff.trans mem_normalClosure_iff_exists_proofWord

end ProofWord

section ReducedProofWord

variable {α : Type*}

/-- Alternating product `v₁ * r₁^{±1} * v₂ * ⋯ * r_N^{±1} * v_{N+1}` of spacer words `vs` and
signed relators `rs` in `FreeGroup α`. -/
@[expose] def alternatingProd : List (List (α × Bool)) → List (FreeGroup α × Bool) → FreeGroup α
  | v :: vs, (r, s) :: rs => FreeGroup.mk v * cond s r r⁻¹ * alternatingProd vs rs
  | vs, [] => (vs.map FreeGroup.mk).prod
  | [], _ :: _ => 1

/-- Definitional recursion formula for `PresentedGroup.alternatingProd`. -/
theorem alternatingProd_def (vs : List (List (α × Bool)))
    (rs : List (FreeGroup α × Bool)) :
    alternatingProd vs rs = match vs, rs with
      | v :: vs, (r, s) :: rs => FreeGroup.mk v * cond s r r⁻¹ * alternatingProd vs rs
      | vs, [] => (vs.map FreeGroup.mk).prod
      | [], _ :: _ => 1 := by
  cases vs <;> cases rs <;> rfl

@[simp, grind =]
theorem alternatingProd_cons_cons (v : List (α × Bool)) (vs : List (List (α × Bool)))
    (r : FreeGroup α) (s : Bool) (rs : List (FreeGroup α × Bool)) :
    alternatingProd (v :: vs) ((r, s) :: rs) =
      FreeGroup.mk v * cond s r r⁻¹ * alternatingProd vs rs := rfl

@[simp, grind =]
theorem alternatingProd_nil_right (vs : List (List (α × Bool))) :
    alternatingProd vs ([] : List (FreeGroup α × Bool)) = (vs.map FreeGroup.mk).prod := by
  cases vs <;> rfl

@[simp, grind =]
theorem alternatingProd_nil_cons (x : FreeGroup α × Bool) (rs : List (FreeGroup α × Bool)) :
    alternatingProd ([] : List (List (α × Bool))) (x :: rs) = 1 := rfl

/-- Prefix alternating product `v₁ * r₁^{±1} * ⋯ * v_N * r_N^{±1}` for lists of equal length. -/
@[expose] def alternatingPrefix : List (List (α × Bool)) → List (FreeGroup α × Bool) → FreeGroup α
  | v :: vs, (r, s) :: rs => FreeGroup.mk v * cond s r r⁻¹ * alternatingPrefix vs rs
  | _, _ => 1

/-- Definitional recursion formula for `PresentedGroup.alternatingPrefix`. -/
theorem alternatingPrefix_def (vs : List (List (α × Bool)))
    (rs : List (FreeGroup α × Bool)) :
    alternatingPrefix vs rs = match vs, rs with
      | v :: vs, (r, s) :: rs => FreeGroup.mk v * cond s r r⁻¹ * alternatingPrefix vs rs
      | _, _ => 1 := by
  cases vs <;> cases rs <;> rfl

@[simp, grind =]
theorem alternatingPrefix_cons_cons (v : List (α × Bool)) (vs : List (List (α × Bool)))
    (r : FreeGroup α) (s : Bool) (rs : List (FreeGroup α × Bool)) :
    alternatingPrefix (v :: vs) ((r, s) :: rs) =
      FreeGroup.mk v * cond s r r⁻¹ * alternatingPrefix vs rs := rfl

@[simp, grind =]
theorem alternatingPrefix_nil_left (rs : List (FreeGroup α × Bool)) :
    alternatingPrefix ([] : List (List (α × Bool))) rs = 1 := by
  cases rs <;> rfl

@[simp, grind =]
theorem alternatingPrefix_cons_nil (v : List (α × Bool)) (vs : List (List (α × Bool))) :
    alternatingPrefix (v :: vs) ([] : List (FreeGroup α × Bool)) = 1 := rfl

private lemma alternatingProd_append_singleton :
    ∀ (vs : List (List (α × Bool))) (rs : List (FreeGroup α × Bool))
      (w : List (α × Bool)) (r : FreeGroup α) (s : Bool),
      vs.length = rs.length + 1 →
      alternatingProd (vs ++ [w]) (rs ++ [(r, s)]) =
        alternatingProd vs rs * cond s r r⁻¹ * FreeGroup.mk w
  | [v], [], w, r, s, _ => by
    simp only [List.singleton_append, List.nil_append, alternatingProd_cons_cons,
      alternatingProd_nil_right, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
      mul_one, mul_assoc]
  | v :: v' :: vs, (r0, s0) :: rs, w, r, s, hlen => by
    have hlen' : (v' :: vs).length = rs.length + 1 := by simpa using hlen
    have ih := alternatingProd_append_singleton (v' :: vs) rs w r s hlen'
    simp only [List.cons_append, alternatingProd_cons_cons] at ih ⊢
    rw [ih]; simp only [mul_assoc]
  | [], _, _, _, _, hlen => by simp at hlen
  | _ :: _ :: _, [], _, _, _, hlen => by simp at hlen
  | [_], _ :: _, _, _, _, hlen => by simp at hlen

private lemma alternatingProd_append_last :
    ∀ (vs : List (List (α × Bool))) (rs : List (FreeGroup α × Bool)) (w : List (α × Bool)),
      vs.length = rs.length →
      alternatingProd (vs ++ [w]) rs = alternatingPrefix vs rs * FreeGroup.mk w
  | [], [], w, _ => by simp
  | v :: vs, (r, s) :: rs, w, hlen => by
    simp only [List.length_cons, Nat.succ.injEq] at hlen
    simp only [List.cons_append, alternatingProd_cons_cons, alternatingPrefix_cons_cons,
      alternatingProd_append_last vs rs w hlen, mul_assoc]
  | [], _ :: _, _, hlen => by simp at hlen
  | _ :: _, [], _, hlen => by simp at hlen

private lemma mk_alternatingProd_eq (R : Set (FreeGroup α)) :
    ∀ (vs : List (List (α × Bool))) (rs : List (FreeGroup α × Bool)),
      vs.length = rs.length + 1 → (∀ x ∈ rs, x.1 ∈ R) →
      PresentedGroup.mk R (alternatingProd vs rs) =
        PresentedGroup.mk R (vs.map FreeGroup.mk).prod
  | vs, [], _, _ => by simp
  | v :: vs, (r, s) :: rs, hlen, hvalid => by
    simp only [List.length_cons, Nat.succ.injEq] at hlen
    have hr : r ∈ R := hvalid (r, s) List.mem_cons_self
    have hmk : PresentedGroup.mk R (cond s r r⁻¹) = 1 := by
      cases s <;> simp [PresentedGroup.one_of_mem hr]
    have ih := mk_alternatingProd_eq R vs rs hlen fun x hx ↦ hvalid x (List.mem_cons_of_mem _ hx)
    simp only [alternatingProd_cons_cons, map_mul, hmk, mul_one, ih, List.map_cons, List.prod_cons]
  | [], _ :: _, hlen, _ => by simp at hlen

/-- A reduced proof word consists of freely reduced spacer words `v₁, …, v_{N+1}` alternating
with signed relators `r₁^{±1}, …, r_N^{±1}` such that the excised spacer product `v₁⋯v_{N+1}`
equals `1` in `FreeGroup α`. -/
@[ext]
structure ReducedProofWord (α : Type*) where
  /-- The freely reduced spacer words `v₁, …, v_{N+1}`. -/
  spacers : List (List (α × Bool))
  /-- The signed relators `(r₁, s₁), …, (r_N, s_N)`. -/
  rels : List (FreeGroup α × Bool)
  /-- There is one more spacer than relator. -/
  length_spacers : spacers.length = rels.length + 1
  /-- Every spacer word is freely reduced. -/
  isReduced_spacers : ∀ v ∈ spacers, FreeGroup.IsReduced v
  /-- Deleting all relators leaves the identity element of `FreeGroup α`. -/
  prod_spacers_eq_one : (spacers.map FreeGroup.mk).prod = 1

/-- The empty reduced proof word, with a single empty spacer `[]` and no relators. -/
@[expose] def ReducedProofWord.empty : ReducedProofWord α where
  spacers := [[]]
  rels := []
  length_spacers := rfl
  isReduced_spacers := by simp
  prod_spacers_eq_one := by simp [FreeGroup.one_eq_mk]

@[simp, grind =]
theorem ReducedProofWord.empty_spacers :
    (ReducedProofWord.empty : ReducedProofWord α).spacers = [[]] := (rfl)

@[simp, grind =]
theorem ReducedProofWord.empty_rels :
    (ReducedProofWord.empty : ReducedProofWord α).rels = [] := (rfl)

/-- Validity of a `ReducedProofWord` with respect to `R`: every relator belongs to `R`. -/
@[expose] def ReducedProofWord.Valid (R : Set (FreeGroup α)) (U : ReducedProofWord α) : Prop :=
  ∀ rs ∈ U.rels, rs.1 ∈ R

/-- Definitional unfolding of `ReducedProofWord.Valid`. -/
theorem ReducedProofWord.valid_def (R : Set (FreeGroup α)) (U : ReducedProofWord α) :
    U.Valid R = ∀ rs ∈ U.rels, rs.1 ∈ R := (rfl)

@[simp]
theorem ReducedProofWord.valid_empty (R : Set (FreeGroup α)) :
    (ReducedProofWord.empty : ReducedProofWord α).Valid R :=
  fun _ hrs ↦ by simp at hrs

/-- Evaluation of a `ReducedProofWord` as `v₁ * r₁^{±1} * v₂ * ⋯ * r_N^{±1} * v_{N+1}` in
`FreeGroup α`. -/
@[expose] def ReducedProofWord.eval (U : ReducedProofWord α) : FreeGroup α :=
  alternatingProd U.spacers U.rels

/-- Definitional unfolding of `ReducedProofWord.eval`. -/
theorem ReducedProofWord.eval_def (U : ReducedProofWord α) :
    U.eval = alternatingProd U.spacers U.rels := (rfl)

@[simp, grind =]
theorem ReducedProofWord.eval_empty :
    (ReducedProofWord.empty : ReducedProofWord α).eval = 1 := by
  simp [ReducedProofWord.eval_def, FreeGroup.one_eq_mk]

/-- The excised spacer product `v₁ * v₂ * ⋯ * v_{N+1}` of a `ReducedProofWord` in `FreeGroup α`. -/
@[expose] def ReducedProofWord.excise (U : ReducedProofWord α) : FreeGroup α :=
  (U.spacers.map FreeGroup.mk).prod

/-- Definitional unfolding of `ReducedProofWord.excise`. -/
theorem ReducedProofWord.excise_def (U : ReducedProofWord α) :
    U.excise = (U.spacers.map FreeGroup.mk).prod := (rfl)

/-- The excised spacer product of any `ReducedProofWord` is `1`. -/
@[simp, grind =]
theorem ReducedProofWord.excise_eq_one (U : ReducedProofWord α) : U.excise = 1 :=
  U.prod_spacers_eq_one

/-- Every valid `ReducedProofWord` over `R` evaluates into `Subgroup.normalClosure R`. -/
theorem ReducedProofWord.eval_mem_normalClosure {R : Set (FreeGroup α)} {U : ReducedProofWord α}
    (hU : U.Valid R) : U.eval ∈ Subgroup.normalClosure R := by
  rw [← PresentedGroup.mk_eq_one_iff, ReducedProofWord.eval_def,
    mk_alternatingProd_eq R U.spacers U.rels U.length_spacers hU, U.prod_spacers_eq_one, map_one]

/-- Helper constructing `[(prev * u₁⁻¹).toWord, (u₁ * u₂⁻¹).toWord, ..., u_N.toWord]`
for `ReducedProofWord.ofProofWord`. -/
@[expose] def ofProofWordSpacers [DecidableEq α] (prev : FreeGroup α) :
    List (ProofFactor α) → List (List (α × Bool))
  | [] => [prev.toWord]
  | f :: p => (prev * f.conjWord⁻¹).toWord :: ofProofWordSpacers f.conjWord p

@[simp, grind =]
theorem ofProofWordSpacers_nil [DecidableEq α] (prev : FreeGroup α) :
    ofProofWordSpacers prev ([] : List (ProofFactor α)) = [prev.toWord] := (rfl)

@[simp, grind =]
theorem ofProofWordSpacers_cons [DecidableEq α] (prev : FreeGroup α)
    (f : ProofFactor α) (p : List (ProofFactor α)) :
    ofProofWordSpacers prev (f :: p) =
      (prev * f.conjWord⁻¹).toWord :: ofProofWordSpacers f.conjWord p := (rfl)

private lemma length_ofProofWordSpacers [DecidableEq α] (prev : FreeGroup α)
    (p : List (ProofFactor α)) : (ofProofWordSpacers prev p).length = p.length + 1 := by
  induction p generalizing prev with
  | nil => simp
  | cons f p ih => simp [ih]

private lemma isReduced_ofProofWordSpacers [DecidableEq α] (prev : FreeGroup α)
    (p : List (ProofFactor α)) : ∀ v ∈ ofProofWordSpacers prev p, FreeGroup.IsReduced v := by
  induction p generalizing prev with
  | nil =>
    intro v hv
    simp only [ofProofWordSpacers_nil, List.mem_singleton] at hv
    exact hv ▸ FreeGroup.isReduced_toWord
  | cons f p ih =>
    intro v hv; simp only [ofProofWordSpacers_cons, List.mem_cons] at hv
    rcases hv with rfl | hv
    · exact FreeGroup.isReduced_toWord
    · exact ih f.conjWord v hv

private lemma prod_ofProofWordSpacers [DecidableEq α] (prev : FreeGroup α)
    (p : List (ProofFactor α)) :
    ((ofProofWordSpacers prev p).map FreeGroup.mk).prod = prev := by
  induction p generalizing prev with
  | nil => simp [FreeGroup.mk_toWord]
  | cons f p ih => simp [FreeGroup.mk_toWord, ih f.conjWord]

private lemma alternatingProd_ofProofWordSpacers [DecidableEq α] (prev : FreeGroup α)
    (p : List (ProofFactor α)) :
    alternatingProd (ofProofWordSpacers prev p) (p.map fun f ↦ (f.rel, f.sign)) =
      prev * ProofWord.eval p := by
  induction p generalizing prev with
  | nil => simp [FreeGroup.mk_toWord]
  | cons f p ih =>
    rw [ofProofWordSpacers_cons, List.map_cons, alternatingProd_cons_cons, FreeGroup.mk_toWord,
      ih f.conjWord, ProofWord.eval_cons, ProofFactor.eval_def]
    simp [mul_assoc]

/-- Converts any `ProofWord` into a `ReducedProofWord` by setting `v₁ = u₁⁻¹`,
`vᵢ = uᵢ₋₁ * uᵢ⁻¹` (`2 ≤ i ≤ N`), and `v_{N+1} = u_N`, each freely reduced. -/
def ReducedProofWord.ofProofWord [DecidableEq α] (p : ProofWord α) : ReducedProofWord α where
  spacers := ofProofWordSpacers 1 p
  rels := p.map fun f ↦ (f.rel, f.sign)
  length_spacers := by simp [length_ofProofWordSpacers]
  isReduced_spacers := isReduced_ofProofWordSpacers 1 p
  prod_spacers_eq_one := prod_ofProofWordSpacers 1 p

@[simp, grind =]
theorem ReducedProofWord.ofProofWord_spacers [DecidableEq α] (p : ProofWord α) :
    (ReducedProofWord.ofProofWord p).spacers = ofProofWordSpacers 1 p := (rfl)

@[simp, grind =]
theorem ReducedProofWord.ofProofWord_rels [DecidableEq α] (p : ProofWord α) :
    (ReducedProofWord.ofProofWord p).rels = p.map fun f ↦ (f.rel, f.sign) := (rfl)

/-- Converting a `ProofWord` to a `ReducedProofWord` preserves its evaluation in `FreeGroup α`. -/
@[simp, grind =]
theorem ReducedProofWord.eval_ofProofWord [DecidableEq α] (p : ProofWord α) :
    (ReducedProofWord.ofProofWord p).eval = p.eval := by
  simpa [ReducedProofWord.eval_def, ReducedProofWord.ofProofWord] using
    alternatingProd_ofProofWordSpacers 1 p

/-- Converting a valid `ProofWord` to a `ReducedProofWord` preserves validity over `R`. -/
theorem ReducedProofWord.valid_ofProofWord [DecidableEq α] {R : Set (FreeGroup α)}
    {p : ProofWord α} (hp : p.Valid R) : (ReducedProofWord.ofProofWord p).Valid R := by
  intro rs hrs
  simp only [ReducedProofWord.ofProofWord, List.mem_map] at hrs
  obtain ⟨f, hf, rfl⟩ := hrs
  exact hp f hf

/-- An element `w : FreeGroup α` lies in the normal closure of `R` if and only if it is the
evaluation of a valid `ReducedProofWord` over `R`. -/
theorem mem_normalClosure_iff_exists_reducedProofWord {R : Set (FreeGroup α)}
    {w : FreeGroup α} :
    w ∈ Subgroup.normalClosure R ↔ ∃ U : ReducedProofWord α, U.Valid R ∧ U.eval = w := by
  classical
  constructor
  · intro hw
    obtain ⟨p, hp, rfl⟩ := mem_normalClosure_iff_exists_proofWord.mp hw
    exact ⟨ReducedProofWord.ofProofWord p, ReducedProofWord.valid_ofProofWord hp,
      ReducedProofWord.eval_ofProofWord p⟩
  · rintro ⟨U, hU, rfl⟩
    exact U.eval_mem_normalClosure hU

end ReducedProofWord

section MovesAndTheorem1

variable {α : Type*}

/-- Elementary moves constructing reduced proof words: appending a relator `r^{±1}` (`r ∈ R`) or
conjugating the entire proof word by a generator or its inverse. -/
inductive ProofMove (α : Type*) (R : Set (FreeGroup α)) where
  /-- Append `(r, s)` (representing `r` or `r⁻¹`) at the right end of the proof word. -/
  | appendRelator (r : FreeGroup α) (hr : r ∈ R) (s : Bool)
  /-- Conjugate the entire proof word by a single signed generator `l : α × Bool`. -/
  | conjugateBy (l : α × Bool)

/-- Appends a signed letter `l` (with free reduction) to the last spacer word in a list. -/
@[expose] def conjLast [DecidableEq α] (l : α × Bool) :
    List (List (α × Bool)) → List (List (α × Bool))
  | [] => []
  | [v] => [FreeGroup.reduce (v ++ [l])]
  | v :: w :: rest => v :: conjLast l (w :: rest)

@[simp, grind =]
theorem conjLast_nil [DecidableEq α] (l : α × Bool) :
    conjLast l ([] : List (List (α × Bool))) = [] := (rfl)

@[simp, grind =]
theorem conjLast_singleton [DecidableEq α] (l : α × Bool) (v : List (α × Bool)) :
    conjLast l [v] = [FreeGroup.reduce (v ++ [l])] := (rfl)

@[simp, grind =]
theorem conjLast_cons_cons [DecidableEq α] (l : α × Bool) (v w : List (α × Bool))
    (rest : List (List (α × Bool))) :
    conjLast l (v :: w :: rest) = v :: conjLast l (w :: rest) := (rfl)

/-- Conjugates the outer spacer words of a list by `l` (prepending `l⁻¹` to the first spacer and
appending `l` to the last spacer, freely reducing both ends). -/
@[expose] def conjEnds [DecidableEq α] (l : α × Bool) :
    List (List (α × Bool)) → List (List (α × Bool))
  | v :: w :: rest => FreeGroup.reduce ((l.1, !l.2) :: v) :: conjLast l (w :: rest)
  | other => other

@[simp, grind =]
theorem conjEnds_nil [DecidableEq α] (l : α × Bool) :
    conjEnds l ([] : List (List (α × Bool))) = [] := (rfl)

@[simp, grind =]
theorem conjEnds_singleton [DecidableEq α] (l : α × Bool) (v : List (α × Bool)) :
    conjEnds l [v] = [v] := (rfl)

@[simp, grind =]
theorem conjEnds_cons_cons [DecidableEq α] (l : α × Bool) (v w : List (α × Bool))
    (rest : List (List (α × Bool))) :
    conjEnds l (v :: w :: rest) =
      FreeGroup.reduce ((l.1, !l.2) :: v) :: conjLast l (w :: rest) := (rfl)

private lemma length_conjLast [DecidableEq α] (l : α × Bool) :
    ∀ vs : List (List (α × Bool)), (conjLast l vs).length = vs.length
  | [] => rfl
  | [_] => rfl
  | _ :: w :: rest => by simp [length_conjLast l (w :: rest)]

private lemma length_conjEnds [DecidableEq α] (l : α × Bool) (vs : List (List (α × Bool))) :
    (conjEnds l vs).length = vs.length := by
  cases vs with
  | nil => rfl
  | cons _ tl => cases tl with
    | nil => rfl
    | cons _ _ => simp [length_conjLast]

private lemma isReduced_conjLast [DecidableEq α] (l : α × Bool) :
    ∀ {vs : List (List (α × Bool))}, (∀ v ∈ vs, FreeGroup.IsReduced v) →
      ∀ v ∈ conjLast l vs, FreeGroup.IsReduced v
  | [], _, v, hv => by simp at hv
  | [u], _, v, hv => by
    simp only [conjLast_singleton, List.mem_singleton] at hv
    rw [hv, FreeGroup.isReduced_iff_reduce_eq]; exact FreeGroup.reduce.idem
  | _ :: w :: rest, hvs, v, hv => by
    simp only [conjLast_cons_cons, List.mem_cons] at hv
    rcases hv with rfl | hv
    · exact hvs v List.mem_cons_self
    · exact isReduced_conjLast l (fun x hx ↦ hvs x (List.mem_cons_of_mem _ hx)) v hv

private lemma isReduced_conjEnds [DecidableEq α] (l : α × Bool) {vs : List (List (α × Bool))}
    (hvs : ∀ v ∈ vs, FreeGroup.IsReduced v) : ∀ v ∈ conjEnds l vs, FreeGroup.IsReduced v := by
  cases vs with
  | nil => exact hvs
  | cons u tl => cases tl with
    | nil => exact hvs
    | cons w rest =>
      intro v hv; simp only [conjEnds_cons_cons, List.mem_cons] at hv
      rcases hv with rfl | hv
      · rw [FreeGroup.isReduced_iff_reduce_eq]; exact FreeGroup.reduce.idem
      · exact isReduced_conjLast l (fun x hx ↦ hvs x (List.mem_cons_of_mem _ hx)) v hv

private lemma prod_conjLast [DecidableEq α] (l : α × Bool) :
    ∀ {vs : List (List (α × Bool))}, vs ≠ [] →
      ((conjLast l vs).map FreeGroup.mk).prod = (vs.map FreeGroup.mk).prod * FreeGroup.mk [l]
  | [], hne => (hne rfl).elim
  | [u], _ => by simp [FreeGroup.reduce.self, FreeGroup.mul_mk]
  | _ :: w :: rest, _ => by
    have ih := prod_conjLast l (vs := w :: rest) (List.cons_ne_nil _ _)
    simp only [conjLast_cons_cons, List.map_cons, List.prod_cons, ih, mul_assoc]

private lemma prod_conjEnds [DecidableEq α] (l : α × Bool) {vs : List (List (α × Bool))}
    (hne : 2 ≤ vs.length) :
    ((conjEnds l vs).map FreeGroup.mk).prod =
      (FreeGroup.mk [l])⁻¹ * (vs.map FreeGroup.mk).prod * FreeGroup.mk [l] := by
  match vs with
  | [] => simp at hne
  | [_] => simp at hne
  | u :: w :: rest =>
    have ih := prod_conjLast l (vs := w :: rest) (List.cons_ne_nil _ _)
    simp only [conjEnds_cons_cons, List.map_cons, List.prod_cons, ih, FreeGroup.reduce.self]
    rw [show (l.1, !l.2) :: u = [(l.1, !l.2)] ++ u from rfl, ← FreeGroup.mul_mk,
      ← FreeGroup.inv_mk_singleton]
    simp only [mul_assoc]

private lemma alternatingProd_conjLast [DecidableEq α] (l : α × Bool) :
    ∀ {vs : List (List (α × Bool))} {rs : List (FreeGroup α × Bool)},
      vs.length = rs.length + 1 →
      alternatingProd (conjLast l vs) rs = alternatingProd vs rs * FreeGroup.mk [l]
  | [u], [], _ => by simp [FreeGroup.reduce.self, FreeGroup.mul_mk]
  | u :: w :: rest, (r, s) :: rs, hlen => by
    have hlen' : (w :: rest).length = rs.length + 1 := by simp_all
    simp only [conjLast_cons_cons, alternatingProd_cons_cons, alternatingProd_conjLast l hlen',
      mul_assoc]
  | [], _, hlen => by simp at hlen
  | [_], _ :: _, hlen => by simp at hlen
  | _ :: _ :: _, [], hlen => by simp at hlen

private lemma conjEnds_cons_append_singleton [DecidableEq α] (l : α × Bool)
    (a : List (α × Bool)) (mid : List (List (α × Bool))) (b : List (α × Bool)) :
    conjEnds l (a :: (mid ++ [b])) =
      FreeGroup.reduce ((l.1, !l.2) :: a) :: (mid ++ [FreeGroup.reduce (b ++ [l])]) := by
  have hcl : ∀ m : List (List (α × Bool)),
      conjLast l (m ++ [b]) = m ++ [FreeGroup.reduce (b ++ [l])] := by
    intro m; induction m with
    | nil => rfl
    | cons x m ih =>
      obtain ⟨w, rest, hwr⟩ := List.exists_cons_of_ne_nil
        (List.append_ne_nil_of_right_ne_nil m (List.cons_ne_nil b []))
      rw [List.cons_append, hwr, conjLast_cons_cons, ← hwr, ih]; rfl
  obtain ⟨w, rest, hwr⟩ := List.exists_cons_of_ne_nil
    (List.append_ne_nil_of_right_ne_nil mid (List.cons_ne_nil b []))
  rw [hwr, conjEnds_cons_cons, ← hwr, hcl]

/-- Applies a single `ProofMove` to a `ReducedProofWord`, preserving reducedness of all spacers
and the excised spacer product identity `= 1`. -/
def ReducedProofWord.applyMove [DecidableEq α] {R : Set (FreeGroup α)}
    (U : ReducedProofWord α) : ProofMove α R → ReducedProofWord α
  | .appendRelator r _ s =>
    { spacers := U.spacers ++ [[]]
      rels := U.rels ++ [(r, s)]
      length_spacers := by simp [U.length_spacers]
      isReduced_spacers := by
        intro v hv; simp only [List.mem_append, List.mem_singleton] at hv
        rcases hv with hv | rfl
        · exact U.isReduced_spacers v hv
        · exact FreeGroup.IsReduced.nil
      prod_spacers_eq_one := by simp [U.prod_spacers_eq_one, FreeGroup.one_eq_mk] }
  | .conjugateBy l =>
    if h : U.rels = [] then
      ReducedProofWord.empty
    else
      { spacers := conjEnds l U.spacers
        rels := U.rels
        length_spacers := by rw [length_conjEnds, U.length_spacers]
        isReduced_spacers := isReduced_conjEnds l U.isReduced_spacers
        prod_spacers_eq_one := by
          have hlen : 2 ≤ U.spacers.length := by
            have := List.length_pos_of_ne_nil h
            have := U.length_spacers
            omega
          rw [prod_conjEnds l hlen, U.prod_spacers_eq_one, mul_one, inv_mul_cancel] }

@[simp, grind =]
theorem ReducedProofWord.applyMove_appendRelator_spacers [DecidableEq α] {R : Set (FreeGroup α)}
    (U : ReducedProofWord α) (r : FreeGroup α) (hr : r ∈ R) (s : Bool) :
    (U.applyMove (.appendRelator r hr s)).spacers = U.spacers ++ [[]] := by
  rfl

@[simp, grind =]
theorem ReducedProofWord.applyMove_appendRelator_rels [DecidableEq α] {R : Set (FreeGroup α)}
    (U : ReducedProofWord α) (r : FreeGroup α) (hr : r ∈ R) (s : Bool) :
    (U.applyMove (.appendRelator r hr s)).rels = U.rels ++ [(r, s)] := by
  rfl

@[simp, grind =]
theorem ReducedProofWord.applyMove_conjugateBy_eq_empty [DecidableEq α] {R : Set (FreeGroup α)}
    {U : ReducedProofWord α} (h : U.rels = []) (l : α × Bool) :
    U.applyMove (.conjugateBy (R := R) l) = ReducedProofWord.empty := by
  simp [ReducedProofWord.applyMove, h]

@[simp, grind =]
theorem ReducedProofWord.applyMove_conjugateBy_spacers [DecidableEq α] {R : Set (FreeGroup α)}
    {U : ReducedProofWord α} (h : U.rels ≠ []) (l : α × Bool) :
    (U.applyMove (.conjugateBy (R := R) l)).spacers = conjEnds l U.spacers := by
  simp [ReducedProofWord.applyMove, h]

@[simp, grind =]
theorem ReducedProofWord.applyMove_conjugateBy_rels [DecidableEq α] {R : Set (FreeGroup α)}
    {U : ReducedProofWord α} (h : U.rels ≠ []) (l : α × Bool) :
    (U.applyMove (.conjugateBy (R := R) l)).rels = U.rels := by
  simp [ReducedProofWord.applyMove, h]

/-- Applies a list of `ProofMove`s from left to right starting from `U`. -/
def ReducedProofWord.applyMoves [DecidableEq α] {R : Set (FreeGroup α)}
    (U : ReducedProofWord α) (ms : List (ProofMove α R)) : ReducedProofWord α :=
  ms.foldl ReducedProofWord.applyMove U

/-- Definitional unfolding of `ReducedProofWord.applyMoves`. -/
theorem ReducedProofWord.applyMoves_def [DecidableEq α] {R : Set (FreeGroup α)}
    (U : ReducedProofWord α) (ms : List (ProofMove α R)) :
    U.applyMoves ms = ms.foldl ReducedProofWord.applyMove U := (rfl)

@[simp, grind =]
theorem ReducedProofWord.applyMoves_nil [DecidableEq α] {R : Set (FreeGroup α)}
    (U : ReducedProofWord α) : U.applyMoves ([] : List (ProofMove α R)) = U := (rfl)

@[simp, grind =]
theorem ReducedProofWord.applyMoves_cons [DecidableEq α] {R : Set (FreeGroup α)}
    (U : ReducedProofWord α) (m : ProofMove α R) (ms : List (ProofMove α R)) :
    U.applyMoves (m :: ms) = (U.applyMove m).applyMoves ms := (rfl)

@[simp, grind =]
theorem ReducedProofWord.applyMoves_append [DecidableEq α] {R : Set (FreeGroup α)}
    (U : ReducedProofWord α) (ms₁ ms₂ : List (ProofMove α R)) :
    U.applyMoves (ms₁ ++ ms₂) = (U.applyMoves ms₁).applyMoves ms₂ := by
  simp [ReducedProofWord.applyMoves_def, List.foldl_append]

/-- Every `ProofMove` preserves validity of a `ReducedProofWord` over `R`. -/
theorem ReducedProofWord.applyMove_valid [DecidableEq α] {R : Set (FreeGroup α)}
    {U : ReducedProofWord α} (hU : U.Valid R) (m : ProofMove α R) :
    (U.applyMove m).Valid R := by
  cases m with
  | appendRelator r hr s =>
    intro rs hrs
    simp only [ReducedProofWord.applyMove_appendRelator_rels, List.mem_append,
      List.mem_singleton] at hrs
    rcases hrs with hrs | rfl
    · exact hU rs hrs
    · exact hr
  | conjugateBy l =>
    by_cases h : U.rels = []
    · simp [h]
    · intro rs hrs
      rw [ReducedProofWord.applyMove_conjugateBy_rels h] at hrs
      exact hU rs hrs

/-- Applying a sequence of `ProofMove`s preserves validity over `R`. -/
theorem ReducedProofWord.applyMoves_valid [DecidableEq α] {R : Set (FreeGroup α)}
    {U : ReducedProofWord α} (hU : U.Valid R) (ms : List (ProofMove α R)) :
    (U.applyMoves ms).Valid R := by
  induction ms generalizing U with
  | nil => exact hU
  | cons m ms ih => exact ih (U.applyMove_valid hU m)

/-- Effect of a `ProofMove` on `ReducedProofWord.eval`. -/
theorem ReducedProofWord.applyMove_eval [DecidableEq α] {R : Set (FreeGroup α)}
    (U : ReducedProofWord α) (m : ProofMove α R) :
    (U.applyMove m).eval = match m with
      | .appendRelator r _ s => U.eval * cond s r r⁻¹
      | .conjugateBy l => (FreeGroup.mk [l])⁻¹ * U.eval * FreeGroup.mk [l] := by
  cases m with
  | appendRelator r hr s =>
    simp only [ReducedProofWord.eval_def, ReducedProofWord.applyMove_appendRelator_spacers,
      ReducedProofWord.applyMove_appendRelator_rels]
    rw [alternatingProd_append_singleton U.spacers U.rels [] r s U.length_spacers,
      ← FreeGroup.one_eq_mk, mul_one]
  | conjugateBy l =>
    by_cases h : U.rels = []
    · have hlen1 : U.spacers.length = 1 := by simp [U.length_spacers, h]
      obtain ⟨v, hv⟩ := List.length_eq_one_iff.mp hlen1
      have hprod : FreeGroup.mk v = 1 := by simpa [hv] using U.prod_spacers_eq_one
      have heval : U.eval = 1 := by simp [ReducedProofWord.eval_def, hv, h, hprod]
      dsimp only
      rw [ReducedProofWord.applyMove_conjugateBy_eq_empty h, ReducedProofWord.eval_empty,
        heval, mul_one, inv_mul_cancel]
    · rw [ReducedProofWord.eval_def, ReducedProofWord.applyMove_conjugateBy_spacers h,
        ReducedProofWord.applyMove_conjugateBy_rels h]
      rcases U with ⟨spacers, rels, length_spacers, isReduced_spacers, prod_spacers_eq_one⟩
      dsimp only at h
      match spacers, rels, length_spacers with
      | v₁ :: v₂ :: vs, (r₀, s₀) :: rs₀, hlen =>
        have hlen' : (v₂ :: vs).length = rs₀.length + 1 := by simp_all
        simp only [ReducedProofWord.eval_def, conjEnds_cons_cons, alternatingProd_cons_cons]
        rw [alternatingProd_conjLast l hlen', FreeGroup.reduce.self,
          show (l.1, !l.2) :: v₁ = [(l.1, !l.2)] ++ v₁ from rfl, ← FreeGroup.mul_mk,
          ← FreeGroup.inv_mk_singleton]
        simp only [mul_assoc]
      | [], _, hlen => simp at hlen
      | [_], [], _ => exact (h rfl).elim
      | [_], _ :: _, hlen => simp at hlen
      | _ :: _ :: _, [], _ => exact (h rfl).elim

/-- Predicate asserting that a `ReducedProofWord` can be generated from `ReducedProofWord.empty`
by a finite sequence of `ProofMove`s. -/
def GeneratedFromEmpty [DecidableEq α] (R : Set (FreeGroup α))
    (U : ReducedProofWord α) : Prop :=
  ∃ ms : List (ProofMove α R), ReducedProofWord.empty.applyMoves ms = U

/-- Definitional unfolding of `GeneratedFromEmpty`. -/
theorem generatedFromEmpty_def [DecidableEq α] (R : Set (FreeGroup α))
    (U : ReducedProofWord α) :
    GeneratedFromEmpty R U =
      ∃ ms : List (ProofMove α R), ReducedProofWord.empty.applyMoves ms = U := (rfl)

/-- Any `ReducedProofWord` generated from `ReducedProofWord.empty` by `ProofMove`s is valid over
`R`. -/
theorem valid_of_generatedFromEmpty [DecidableEq α] {R : Set (FreeGroup α)}
    {U : ReducedProofWord α} (h : GeneratedFromEmpty R U) : U.Valid R := by
  obtain ⟨ms, rfl⟩ := h
  exact ReducedProofWord.applyMoves_valid (ReducedProofWord.valid_empty R) ms

private lemma applyMoves_conjugateBy_list [DecidableEq α] (R : Set (FreeGroup α))
    (v : List (α × Bool)) (W : ReducedProofWord α) (a : List (α × Bool))
    (mid : List (List (α × Bool))) (b : List (α × Bool))
    (hrels : W.rels ≠ []) (hsp : W.spacers = a :: (mid ++ [b])) :
    (W.applyMoves (v.map (ProofMove.conjugateBy (R := R)))).rels = W.rels ∧
      (W.applyMoves (v.map (ProofMove.conjugateBy (R := R)))).spacers =
        ((FreeGroup.mk v)⁻¹ * FreeGroup.mk a).toWord ::
          (mid ++ [(FreeGroup.mk b * FreeGroup.mk v).toWord]) := by
  induction v generalizing W a b with
  | nil =>
    have ha := W.isReduced_spacers a (by simp [hsp])
    have hb := W.isReduced_spacers b (by simp [hsp])
    simp [hsp, ha.reduce_eq, hb.reduce_eq]
  | cons l v ih =>
    let W₁ := W.applyMove (ProofMove.conjugateBy (R := R) l)
    have hW₁_rels : W₁.rels = W.rels := by simp [W₁, ReducedProofWord.applyMove, hrels]
    have hW₁_sp : W₁.spacers =
        FreeGroup.reduce ((l.1, !l.2) :: a) :: (mid ++ [FreeGroup.reduce (b ++ [l])]) := by
      simp [W₁, ReducedProofWord.applyMove, hrels, hsp, conjEnds_cons_append_singleton]
    obtain ⟨ih_rels, ih_sp⟩ := ih W₁ (FreeGroup.reduce ((l.1, !l.2) :: a))
      (FreeGroup.reduce (b ++ [l])) (hW₁_rels ▸ hrels) hW₁_sp
    refine ⟨ih_rels.trans hW₁_rels, ?_⟩
    simp only [List.map_cons, ReducedProofWord.applyMoves_cons]
    change (W₁.applyMoves (v.map (ProofMove.conjugateBy (R := R)))).spacers = _
    rw [ih_sp]
    have hl_left : (FreeGroup.mk v)⁻¹ * FreeGroup.mk (FreeGroup.reduce ((l.1, !l.2) :: a)) =
        (FreeGroup.mk (l :: v))⁻¹ * FreeGroup.mk a := by
      rw [FreeGroup.reduce.self, ← List.singleton_append, ← FreeGroup.mul_mk,
        ← FreeGroup.inv_mk_singleton, ← List.singleton_append (l := v), ← FreeGroup.mul_mk,
        mul_inv_rev, mul_assoc]
    have hl_right : FreeGroup.mk (FreeGroup.reduce (b ++ [l])) * FreeGroup.mk v =
        FreeGroup.mk b * FreeGroup.mk (l :: v) := by
      rw [FreeGroup.reduce.self, ← List.singleton_append (l := v), ← FreeGroup.mul_mk,
        ← FreeGroup.mul_mk, mul_assoc]
    rw [hl_left, hl_right]

private lemma generatedFromEmpty_closeLeft [DecidableEq α] {R : Set (FreeGroup α)}
    (rsPref : List (FreeGroup α × Bool)) :
    ∀ vsPref : List (List (α × Bool)),
      vsPref.length = rsPref.length →
      (∀ v ∈ vsPref, FreeGroup.IsReduced v) →
      (∀ x ∈ rsPref, x.1 ∈ R) →
      rsPref ≠ [] →
      ∃ U : ReducedProofWord α,
        U.spacers = ((vsPref.map FreeGroup.mk).prod⁻¹).toWord :: vsPref ∧
        U.rels = rsPref ∧ GeneratedFromEmpty R U := by
  induction rsPref using List.reverseRecOn with
  | nil => intro _ _ _ _ hne; exact (hne rfl).elim
  | append_singleton rs0 rlast ih =>
    intro vsPref hlen hred hvalid _
    have hne_vs : vsPref ≠ [] := fun h ↦ by simp [h] at hlen
    obtain ⟨vs0, vlast, rfl⟩ : ∃ vs0 vlast, vsPref = vs0 ++ [vlast] :=
      ⟨vsPref.dropLast, vsPref.getLast hne_vs, (List.dropLast_append_getLast hne_vs).symm⟩
    have hlen0 : vs0.length = rs0.length := by simpa using hlen
    have hred0 : ∀ v ∈ vs0, FreeGroup.IsReduced v :=
      fun v hv ↦ hred v (List.mem_append_left [vlast] hv)
    have hvlast : FreeGroup.IsReduced vlast := hred vlast (by simp)
    have hrlast : rlast.1 ∈ R := hvalid rlast (by simp)
    have hvalid0 : ∀ x ∈ rs0, x.1 ∈ R := fun x hx ↦ hvalid x (List.mem_append_left [rlast] hx)
    by_cases hrs0 : rs0 = []
    · subst hrs0
      cases vs0 with
      | cons _ _ => simp at hlen0
      | nil =>
        let ms : List (ProofMove α R) :=
          [ProofMove.appendRelator rlast.1 hrlast rlast.2] ++
            vlast.map (ProofMove.conjugateBy (R := R))
        let W := (ReducedProofWord.empty : ReducedProofWord α).applyMove
          (.appendRelator rlast.1 hrlast rlast.2)
        have hW_rels : W.rels = [rlast] := by cases rlast; rfl
        obtain ⟨hrels_eq, hsp_eq⟩ := applyMoves_conjugateBy_list R vlast W [] [] []
          (by simp [hW_rels]) rfl
        refine ⟨(ReducedProofWord.empty : ReducedProofWord α).applyMoves ms, ?_, ?_, ⟨ms, rfl⟩⟩
        · change (W.applyMoves (vlast.map (ProofMove.conjugateBy (R := R)))).spacers = _
          rw [hsp_eq]; simp [hvlast.reduce_eq, FreeGroup.one_eq_mk]
        · change (W.applyMoves (vlast.map (ProofMove.conjugateBy (R := R)))).rels = _
          rw [hrels_eq, hW_rels]; simp
    · obtain ⟨U0, hU0_sp, hU0_rels, ⟨ms0, hms0⟩⟩ := ih vs0 hlen0 hred0 hvalid0 hrs0
      let ms : List (ProofMove α R) :=
        ms0 ++ [ProofMove.appendRelator rlast.1 hrlast rlast.2] ++
          vlast.map (ProofMove.conjugateBy (R := R))
      let W := U0.applyMove (.appendRelator rlast.1 hrlast rlast.2)
      have hW_rels : W.rels = rs0 ++ [rlast] := by
        cases rlast; simp [W, ReducedProofWord.applyMove, hU0_rels]
      have hW_sp : W.spacers = ((vs0.map FreeGroup.mk).prod⁻¹).toWord :: (vs0 ++ [[]]) := by
        simp [W, ReducedProofWord.applyMove, hU0_sp]
      obtain ⟨hrels_eq, hsp_eq⟩ := applyMoves_conjugateBy_list R vlast W
        ((vs0.map FreeGroup.mk).prod⁻¹).toWord vs0 [] (by simp [hW_rels]) hW_sp
      have hms_eq : (ReducedProofWord.empty : ReducedProofWord α).applyMoves ms =
          W.applyMoves (vlast.map (ProofMove.conjugateBy (R := R))) := by
        simp [ms, W, ← hms0]
      refine ⟨(ReducedProofWord.empty : ReducedProofWord α).applyMoves ms, ?_, ?_, ⟨ms, rfl⟩⟩
      · rw [hms_eq, hsp_eq, FreeGroup.mk_toWord, ← FreeGroup.one_eq_mk, one_mul,
          FreeGroup.toWord_mk, hvlast.reduce_eq]
        simp [mul_inv_rev]
      · rw [hms_eq, hrels_eq, hW_rels]

/-- Every valid `ReducedProofWord` over `R` can be generated from `ReducedProofWord.empty` by a
finite sequence of relator-append and conjugation moves. -/
theorem theorem1_reducedProofWord_generatedFromEmpty [DecidableEq α]
    {R : Set (FreeGroup α)} {U : ReducedProofWord α} (hU : U.Valid R) :
    GeneratedFromEmpty R U := by
  by_cases hrels : U.rels = []
  · refine ⟨[], ?_⟩
    have hlen1 : U.spacers.length = 1 := by simp [U.length_spacers, hrels]
    obtain ⟨v, hv⟩ := List.length_eq_one_iff.mp hlen1
    have hred : FreeGroup.IsReduced v := U.isReduced_spacers v (by simp [hv])
    have hmk : FreeGroup.mk v = 1 := by simpa [hv] using U.prod_spacers_eq_one
    have hv_nil : v = [] :=
      hred.eq_of_mk_eq FreeGroup.IsReduced.nil (hmk.trans FreeGroup.one_eq_mk)
    ext1 <;> simp [hv, hv_nil, hrels]
  · obtain ⟨v1, vsTail, hv_eq⟩ :=
      List.exists_cons_of_ne_nil (List.ne_nil_of_length_eq_add_one U.length_spacers)
    have hlen : vsTail.length = U.rels.length := by
      have := U.length_spacers; rw [hv_eq, List.length_cons] at this; omega
    have hredTail : ∀ v ∈ vsTail, FreeGroup.IsReduced v :=
      fun v hv ↦ U.isReduced_spacers v (hv_eq ▸ List.mem_cons_of_mem v1 hv)
    obtain ⟨U', hU'_sp, hU'_rels, hgen⟩ :=
      generatedFromEmpty_closeLeft U.rels vsTail hlen hredTail hU hrels
    have hv1_red : FreeGroup.IsReduced v1 := U.isReduced_spacers v1 (by simp [hv_eq])
    have hv1_mk : (vsTail.map FreeGroup.mk).prod⁻¹ = FreeGroup.mk v1 := by
      have hprod := U.prod_spacers_eq_one
      rw [hv_eq, List.map_cons, List.prod_cons] at hprod
      exact (eq_inv_of_mul_eq_one_left hprod).symm
    have hUU' : U' = U := by
      ext1
      · rw [hU'_sp, hv_eq, hv1_mk, FreeGroup.toWord_mk, hv1_red.reduce_eq]
      · exact hU'_rels
    exact hUU' ▸ hgen

/-- An element `w : FreeGroup α` is trivial in `PresentedGroup R` if and only if it is the
evaluation of a `ReducedProofWord` generated from `ReducedProofWord.empty` by `ProofMove`s. -/
theorem mk_eq_one_iff_exists_generatedFromEmpty [DecidableEq α]
    {R : Set (FreeGroup α)} {w : FreeGroup α} :
    PresentedGroup.mk R w = 1 ↔
      ∃ U : ReducedProofWord α, GeneratedFromEmpty R U ∧ U.eval = w := by
  rw [PresentedGroup.mk_eq_one_iff, mem_normalClosure_iff_exists_reducedProofWord]
  constructor
  · rintro ⟨U, hU, rfl⟩
    exact ⟨U, theorem1_reducedProofWord_generatedFromEmpty hU, rfl⟩
  · rintro ⟨U, hU, rfl⟩
    exact ⟨U, valid_of_generatedFromEmpty hU, rfl⟩

end MovesAndTheorem1

section TargetReduction

variable {α : Type*}

/-- Iterative loop computing `v_N⁻¹ ⋯ v₁⁻¹ acc v₁ r₁^{±1} ⋯ v_N r_N^{±1}`. -/
@[expose] def targetReduceLoop (acc : FreeGroup α) :
    List (List (α × Bool)) → List (FreeGroup α × Bool) → FreeGroup α
  | v :: vs, (r, s) :: rs =>
      targetReduceLoop ((FreeGroup.mk v)⁻¹ * acc * FreeGroup.mk v * cond s r r⁻¹) vs rs
  | _, _ => acc

/-- Definitional recursion formula for `PresentedGroup.targetReduceLoop`. -/
theorem targetReduceLoop_def (acc : FreeGroup α) (vs : List (List (α × Bool)))
    (rs : List (FreeGroup α × Bool)) :
    targetReduceLoop acc vs rs = match vs, rs with
      | v :: vs, (r, s) :: rs =>
          targetReduceLoop ((FreeGroup.mk v)⁻¹ * acc * FreeGroup.mk v * cond s r r⁻¹) vs rs
      | _, _ => acc := by
  cases vs <;> cases rs <;> rfl

@[simp, grind =]
theorem targetReduceLoop_cons_cons (acc : FreeGroup α) (v : List (α × Bool))
    (vs : List (List (α × Bool))) (r : FreeGroup α) (s : Bool)
    (rs : List (FreeGroup α × Bool)) :
    targetReduceLoop acc (v :: vs) ((r, s) :: rs) =
      targetReduceLoop ((FreeGroup.mk v)⁻¹ * acc * FreeGroup.mk v * cond s r r⁻¹) vs rs := rfl

@[simp, grind =]
theorem targetReduceLoop_nil_left (acc : FreeGroup α) (rs : List (FreeGroup α × Bool)) :
    targetReduceLoop acc ([] : List (List (α × Bool))) rs = acc := by
  cases rs <;> rfl

@[simp, grind =]
theorem targetReduceLoop_cons_nil (acc : FreeGroup α) (v : List (α × Bool))
    (vs : List (List (α × Bool))) :
    targetReduceLoop acc (v :: vs) ([] : List (FreeGroup α × Bool)) = acc := rfl

/-- Target-reduction word `v_N⁻¹ ⋯ v₁⁻¹ T⁻¹ v₁ r₁^{±1} ⋯ v_N r_N^{±1}` obtained by starting at
`T⁻¹` and alternating conjugation by `vᵢ` with appending `rᵢ^{±1}`. -/
@[expose] def targetReduceWord (T : FreeGroup α) (vs : List (List (α × Bool)))
    (rs : List (FreeGroup α × Bool)) : FreeGroup α :=
  targetReduceLoop T⁻¹ vs rs

/-- Definitional unfolding of `targetReduceWord`. -/
theorem targetReduceWord_def (T : FreeGroup α) (vs : List (List (α × Bool)))
    (rs : List (FreeGroup α × Bool)) :
    targetReduceWord T vs rs = targetReduceLoop T⁻¹ vs rs := (rfl)

private lemma targetReduceLoop_eq (acc : FreeGroup α) :
    ∀ (vs : List (List (α × Bool))) (rs : List (FreeGroup α × Bool)),
      vs.length = rs.length →
      targetReduceLoop acc vs rs =
        (vs.map FreeGroup.mk).prod⁻¹ * acc * alternatingPrefix vs rs
  | [], [], _ => by simp
  | v :: vs, (r, s) :: rs, hlen => by
    simp only [List.length_cons, Nat.succ.injEq] at hlen
    rw [targetReduceLoop_cons_cons,
      targetReduceLoop_eq ((FreeGroup.mk v)⁻¹ * acc * FreeGroup.mk v * cond s r r⁻¹) vs rs hlen]
    simp [mul_inv_rev, mul_assoc]
  | [], _ :: _, hlen => by simp at hlen
  | _ :: _, [], hlen => by simp at hlen

/-- Characterization of target reduction: when `vs` are freely reduced spacers of the same length
as valid relators `rs`, `targetReduceWord T vs rs = 1` if and only if appending
`v_{N+1} = ((v₁⋯v_N)⁻¹).toWord` yields a valid `ReducedProofWord` evaluating to `T`. -/
theorem targetReduceWord_eq_one_iff [DecidableEq α] {R : Set (FreeGroup α)}
    {T : FreeGroup α} {vs : List (List (α × Bool))} {rs : List (FreeGroup α × Bool)}
    (hlen : vs.length = rs.length) (hvs : ∀ v ∈ vs, FreeGroup.IsReduced v)
    (hrs : ∀ x ∈ rs, x.1 ∈ R) :
    targetReduceWord T vs rs = 1 ↔
      ∃ U : ReducedProofWord α,
        U.spacers = vs ++ [((vs.map FreeGroup.mk).prod⁻¹).toWord] ∧
        U.rels = rs ∧ U.Valid R ∧ U.eval = T := by
  rw [targetReduceWord_def, targetReduceLoop_eq T⁻¹ vs rs hlen]
  set p := (vs.map FreeGroup.mk).prod
  set P := alternatingPrefix vs rs
  constructor
  · intro h
    have hT : P * p⁻¹ = T := by
      have hTP : T * p * (p⁻¹ * T⁻¹ * P) = T * p * 1 := congrArg (T * p * ·) h
      have hP : P = T * p := by simpa [mul_assoc] using hTP
      rw [hP, mul_assoc, mul_inv_cancel, mul_one]
    refine ⟨{
      spacers := vs ++ [p⁻¹.toWord]
      rels := rs
      length_spacers := by simp [hlen]
      isReduced_spacers := by
        intro v hv; simp only [List.mem_append, List.mem_singleton] at hv
        rcases hv with hv | rfl
        · exact hvs v hv
        · exact FreeGroup.isReduced_toWord
      prod_spacers_eq_one := by
        rw [List.map_append, List.map_singleton, List.prod_append, List.prod_singleton,
          FreeGroup.mk_toWord, mul_inv_cancel]
    }, rfl, rfl, hrs, ?_⟩
    simp only [ReducedProofWord.eval_def]
    rw [alternatingProd_append_last vs rs p⁻¹.toWord hlen, FreeGroup.mk_toWord]
    exact hT
  · rintro ⟨U, hsp, hrels, _, heval⟩
    have hUeval : P * p⁻¹ = T := by
      rw [← heval, ReducedProofWord.eval_def, hsp, hrels,
        alternatingProd_append_last vs rs p⁻¹.toWord hlen, FreeGroup.mk_toWord]
    rw [← hUeval, mul_inv_rev, inv_inv]
    simp

end TargetReduction

section RecursiveEnumerability

/-- In any c.e.-presented group (`REPred (· ∈ R)`), the set of words generated from the empty
proof word by relator-append and conjugation moves is computably enumerable. -/
theorem rePred_trivialWord_via_moves {α : Type*} [Primcodable α] [DecidableEq α]
    {R : Set (FreeGroup α)} (hR : REPred (· ∈ R)) :
    REPred fun w : FreeGroup α ↦
      ∃ U : ReducedProofWord α, GeneratedFromEmpty R U ∧ U.eval = w :=
  (PresentedGroup.rePred_mk_eq_one hR).of_eq fun _ ↦ mk_eq_one_iff_exists_generatedFromEmpty

/-- For every finite relator set `R` over a `Primcodable` generator type, the set of trivial
words generated from the empty proof word by moves is computably enumerable. -/
theorem rePred_trivialWord_via_moves_of_finite {α : Type*} [Primcodable α] [DecidableEq α]
    {R : Set (FreeGroup α)} (hR : R.Finite) :
    REPred fun w : FreeGroup α ↦
      ∃ U : ReducedProofWord α, GeneratedFromEmpty R U ∧ U.eval = w :=
  (PresentedGroup.rePred_mk_eq_one_of_finite hR).of_eq
    fun _ ↦ mk_eq_one_iff_exists_generatedFromEmpty

end RecursiveEnumerability

end PresentedGroup

end Papers.arxiv_2401_13859

end
