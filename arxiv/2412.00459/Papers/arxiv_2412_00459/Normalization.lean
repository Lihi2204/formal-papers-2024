module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fatemeh Shirmohammadzadeh Maleki, "Natural
   Deduction systems for some weak Subintuitionistic Logics", arXiv:2412.00459,
   https://arxiv.org/abs/2412.00459. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_00459.NatDed

/-!
# Normalization and Canonical Forms for `WFI` and `F`

Formalizes the positive Section 4 normalization results (Theorems 4.12 and 4.13) of Fatemeh
Shirmohammadzadeh Maleki, *Natural Deduction systems for some weak Subintuitionistic Logics*
(`arXiv:2412.00459v1`), under standard Lean axioms over an arbitrary propositional variable
carrier `P : Type u`.

For any subintuitionistic natural deduction logic `L : SubintLogic`, no closed normal derivation
satisfies `IsAssumptionOrNonOrElim`, so no normal derivation contains `impElim` and every closed
normal derivation ends with an introduction rule. For every `L` with `L.hasImpTr = true` (`WFI`
and `F`), we construct a constructive normalizer `NatDedDeriv.normalize` and deduce normalization
(Theorems 4.12 and 4.13), closed canonical forms, conjunction inversion, and the disjunction
property.

## Main declarations

- `Papers.arxiv_2412_00459.NatDedDeriv.not_isAssumptionOrNonOrElim_of_empty`,
  `Papers.arxiv_2412_00459.NatDedDeriv.NoImpElim`,
  `Papers.arxiv_2412_00459.NatDedDeriv.IsNormal.noImpElim`,
  `Papers.arxiv_2412_00459.NatDedDeriv.isIntro_of_empty_normal`,
  `Papers.arxiv_2412_00459.NatDedDeriv.and_inversion_of_empty_normal`,
  `Papers.arxiv_2412_00459.NatDedDeriv.or_inversion_of_empty_normal`,
  `Papers.arxiv_2412_00459.NatDedDeriv.empty_normal_imp_cases_of_hasImpTr`.
- `Papers.arxiv_2412_00459.NatDedDeriv.normalize`,
  `Papers.arxiv_2412_00459.NatDedDeriv.exists_normal_of_hasImpTr`,
  `Papers.arxiv_2412_00459.NatDedProves.exists_normal_of_WFI`,
  `Papers.arxiv_2412_00459.NatDedProves.exists_normal_of_F`,
  `Papers.arxiv_2412_00459.NatDedClosed.disjunction_property_WFI`,
  `Papers.arxiv_2412_00459.NatDedClosed.disjunction_property_F`,
  `Papers.arxiv_2412_00459.NatDedClosed.and_inversion_of_hasImpTr`.

## Source correspondence

- `Final-natural_deduction.tex` (Section 4, lines 1156–1227):
  Theorems 4.12 (`WFI`) and 4.13 (`F`), canonical forms, conjunction inversion, and the
  disjunction property. (See `README.md#formalization-notes` for `WF`–`WFD`.)
-/

public section

namespace Papers.arxiv_2412_00459

universe u

/-! ### Closed Normal Structural Properties and `NoImpElim` -/

namespace NatDedDeriv
section ClosedNormal
variable {P : Type u} {L : SubintLogic} {Δ Δ₀ Δ₁ Δ₂ Δ₃ : Set (IntFormula P)}
  {A B C D : IntFormula P}

private lemma union_eq_empty {s t : Set (IntFormula P)} (h : s ∪ t = ∅) : s = ∅ ∧ t = ∅ :=
  ⟨Set.Subset.antisymm (fun _ hx ↦ h ▸ Or.inl hx) (Set.empty_subset _),
   Set.Subset.antisymm (fun _ hx ↦ h ▸ Or.inr hx) (Set.empty_subset _)⟩

private lemma hasImpTr_false_flags {L : SubintLogic} (h1 : L.hasImpTr = true) :
    L.hasImpCongr ≠ true ∧ L.hasImpN ≠ true ∧ L.hasImpN2 ≠ true ∧
      L.hasImpHatC ≠ true ∧ L.hasImpHatD ≠ true := by
  cases L <;> first | exact absurd h1 Bool.false_ne_true | decide

private lemma not_isAssumptionOrNonOrElim_aux (d : NatDedDeriv L Δ A) (hΔ : Δ = ∅)
    (hd : d.IsNormal) (ha : d.IsAssumptionOrNonOrElim) : False := by
  induction d with
  | hyp X => exact Set.singleton_ne_empty X hΔ
  | andElimLeft _ ih | andElimRight _ ih => exact ih hΔ hd.2 hd.1
  | impElim _ _ ihmaj _ => exact ihmaj rfl hd.2.1 hd.1
  | _ => exact ha

/-- No closed normal natural deduction derivation `d : NatDedDeriv L ∅ A` can satisfy
`IsAssumptionOrNonOrElim`. -/
theorem not_isAssumptionOrNonOrElim_of_empty (d : NatDedDeriv L ∅ A) (hd : d.IsNormal) :
    ¬ d.IsAssumptionOrNonOrElim :=
  fun ha ↦ not_isAssumptionOrNonOrElim_aux d rfl hd ha

/-- Predicate asserting that no `impElim` constructor occurs anywhere inside `d`. -/
def NoImpElim : {Δ : Set (IntFormula P)} → {A : IntFormula P} → NatDedDeriv L Δ A → Prop
  | _, _, .hyp _ => True
  | _, _, .andIntro d₁ d₂ | _, _, .impIntro1 _ _ d₁ d₂ _ _
  | _, _, .impIntro2 _ _ d₁ d₂ _ _ | _, _, .impIntroN2 _ d₁ d₂ _ _
  | _, _, .impAndIntro _ d₁ d₂ | _, _, .impOrIntro _ d₁ d₂
  | _, _, .impTrIntro _ d₁ d₂ => d₁.NoImpElim ∧ d₂.NoImpElim
  | _, _, .andElimLeft maj | _, _, .andElimRight maj => maj.NoImpElim
  | _, _, .orIntroLeft _ d | _, _, .orIntroRight _ d | _, _, .botElim _ d
  | _, _, .impIntro _ d _ | _, _, .impIntroHatC _ _ d _
  | _, _, .impIntroHatD _ _ d _ => d.NoImpElim
  | _, _, .orElim maj min₁ min₂ => maj.NoImpElim ∧ min₁.NoImpElim ∧ min₂.NoImpElim
  | _, _, .impElim _ _ => False
  | _, _, .impIntroN _ d₀ d₁ d₂ d₃ _ _ _ _ =>
      d₀.NoImpElim ∧ d₁.NoImpElim ∧ d₂.NoImpElim ∧ d₃.NoImpElim

/-- `hyp` contains no `impElim`. -/
@[simp, grind =] lemma noImpElim_hyp (A : IntFormula P) :
    (NatDedDeriv.hyp (L := L) A).NoImpElim ↔ True := Iff.rfl
/-- `NoImpElim` unfolding for `andIntro`. -/
@[simp, grind =] lemma noImpElim_andIntro (d₁ : NatDedDeriv L Δ₁ A) (d₂ : NatDedDeriv L Δ₂ B) :
    (d₁.andIntro d₂).NoImpElim ↔ d₁.NoImpElim ∧ d₂.NoImpElim := Iff.rfl
/-- `NoImpElim` unfolding for `andElimLeft`. -/
@[simp, grind =] lemma noImpElim_andElimLeft (maj : NatDedDeriv L Δ (A.and B)) :
    maj.andElimLeft.NoImpElim ↔ maj.NoImpElim := Iff.rfl
/-- `NoImpElim` unfolding for `andElimRight`. -/
@[simp, grind =] lemma noImpElim_andElimRight (maj : NatDedDeriv L Δ (A.and B)) :
    maj.andElimRight.NoImpElim ↔ maj.NoImpElim := Iff.rfl
/-- `NoImpElim` unfolding for `orIntroLeft`. -/
@[simp, grind =] lemma noImpElim_orIntroLeft (B : IntFormula P) (d : NatDedDeriv L Δ A) :
    (d.orIntroLeft B).NoImpElim ↔ d.NoImpElim := Iff.rfl
/-- `NoImpElim` unfolding for `orIntroRight`. -/
@[simp, grind =] lemma noImpElim_orIntroRight (A : IntFormula P) (d : NatDedDeriv L Δ B) :
    (d.orIntroRight A).NoImpElim ↔ d.NoImpElim := Iff.rfl
/-- `NoImpElim` unfolding for `orElim`. -/
@[simp, grind =] lemma noImpElim_orElim (maj : NatDedDeriv L Δ₀ (A.or B))
    (min₁ : NatDedDeriv L Δ₁ C) (min₂ : NatDedDeriv L Δ₂ C) : (maj.orElim min₁ min₂).NoImpElim ↔
      maj.NoImpElim ∧ min₁.NoImpElim ∧ min₂.NoImpElim := Iff.rfl
/-- `NoImpElim` unfolding for `botElim`. -/
@[simp, grind =] lemma noImpElim_botElim (A : IntFormula P) (d : NatDedDeriv L Δ .bot) :
    (d.botElim A).NoImpElim ↔ d.NoImpElim := Iff.rfl
/-- `NoImpElim` unfolding for `impIntro`. -/
@[simp, grind =] lemma noImpElim_impIntro (A : IntFormula P) (d : NatDedDeriv L Δ B)
    (h : Δ ⊆ {A}) : (NatDedDeriv.impIntro A d h).NoImpElim ↔ d.NoImpElim := Iff.rfl
/-- `impElim` never satisfies `NoImpElim`. -/
@[simp, grind =] lemma noImpElim_impElim (maj : NatDedDeriv L ∅ (A.imp B))
    (min : NatDedDeriv L Δ A) : (maj.impElim min).NoImpElim ↔ False := Iff.rfl
/-- `NoImpElim` unfolding for `impIntro1`. -/
@[simp, grind =] lemma noImpElim_impIntro1 (hL : L.hasImpCongr = true) (A : IntFormula P)
    (d₁ : NatDedDeriv L Δ₁ D) (d₂ : NatDedDeriv L Δ₂ B) (h₁ : Δ₁ ⊆ {B}) (h₂ : Δ₂ ⊆ {D}) :
    (NatDedDeriv.impIntro1 hL A d₁ d₂ h₁ h₂).NoImpElim ↔ d₁.NoImpElim ∧ d₂.NoImpElim := Iff.rfl
/-- `NoImpElim` unfolding for `impIntro2`. -/
@[simp, grind =] lemma noImpElim_impIntro2 (hL : L.hasImpCongr = true) (A : IntFormula P)
    (d₁ : NatDedDeriv L Δ₁ D) (d₂ : NatDedDeriv L Δ₂ B) (h₁ : Δ₁ ⊆ {B}) (h₂ : Δ₂ ⊆ {D}) :
    (NatDedDeriv.impIntro2 hL A d₁ d₂ h₁ h₂).NoImpElim ↔ d₁.NoImpElim ∧ d₂.NoImpElim := Iff.rfl
/-- `NoImpElim` unfolding for `impIntroN`. -/
@[simp, grind =] lemma noImpElim_impIntroN (hL : L.hasImpN = true)
    (d₀ : NatDedDeriv L Δ₀ (C.or B)) (d₁ : NatDedDeriv L Δ₁ B)
    (d₂ : NatDedDeriv L Δ₂ (A.or D)) (d₃ : NatDedDeriv L Δ₃ D)
    (h₀ : Δ₀ ⊆ {A}) (h₁ : Δ₁ ⊆ {A, D}) (h₂ : Δ₂ ⊆ {C}) (h₃ : Δ₃ ⊆ {C, B}) :
    (NatDedDeriv.impIntroN hL d₀ d₁ d₂ d₃ h₀ h₁ h₂ h₃).NoImpElim ↔
      d₀.NoImpElim ∧ d₁.NoImpElim ∧ d₂.NoImpElim ∧ d₃.NoImpElim := Iff.rfl
/-- `NoImpElim` unfolding for `impIntroN2`. -/
@[simp, grind =] lemma noImpElim_impIntroN2 (hL : L.hasImpN2 = true)
    (d₀ : NatDedDeriv L Δ₀ (A.or D)) (d₁ : NatDedDeriv L Δ₁ D)
    (h₀ : Δ₀ ⊆ {C}) (h₁ : Δ₁ ⊆ {C, B}) :
    (NatDedDeriv.impIntroN2 hL d₀ d₁ h₀ h₁).NoImpElim ↔ d₀.NoImpElim ∧ d₁.NoImpElim := Iff.rfl
/-- `NoImpElim` unfolding for `impIntroHatC`. -/
@[simp, grind =] lemma noImpElim_impIntroHatC (hL : L.hasImpHatC = true) (C : IntFormula P)
    (d : NatDedDeriv L Δ B) (h : Δ ⊆ {A}) :
    (NatDedDeriv.impIntroHatC hL C d h).NoImpElim ↔ d.NoImpElim := Iff.rfl
/-- `NoImpElim` unfolding for `impIntroHatD`. -/
@[simp, grind =] lemma noImpElim_impIntroHatD (hL : L.hasImpHatD = true) (C : IntFormula P)
    (d : NatDedDeriv L Δ B) (h : Δ ⊆ {A}) :
    (NatDedDeriv.impIntroHatD hL C d h).NoImpElim ↔ d.NoImpElim := Iff.rfl
/-- `NoImpElim` unfolding for `impAndIntro`. -/
@[simp, grind =] lemma noImpElim_impAndIntro (hL : L.hasImpAnd = true)
    (d₀ : NatDedDeriv L Δ₀ (A.imp B)) (d₁ : NatDedDeriv L Δ₁ (A.imp C)) :
    (NatDedDeriv.impAndIntro hL d₀ d₁).NoImpElim ↔ d₀.NoImpElim ∧ d₁.NoImpElim := Iff.rfl
/-- `NoImpElim` unfolding for `impOrIntro`. -/
@[simp, grind =] lemma noImpElim_impOrIntro (hL : L.hasImpOr = true)
    (d₀ : NatDedDeriv L Δ₀ (A.imp C)) (d₁ : NatDedDeriv L Δ₁ (B.imp C)) :
    (NatDedDeriv.impOrIntro hL d₀ d₁).NoImpElim ↔ d₀.NoImpElim ∧ d₁.NoImpElim := Iff.rfl
/-- `NoImpElim` unfolding for `impTrIntro`. -/
@[simp, grind =] lemma noImpElim_impTrIntro (hL : L.hasImpTr = true)
    (d₀ : NatDedDeriv L Δ₀ (A.imp B)) (d₁ : NatDedDeriv L Δ₁ (B.imp C)) :
    (NatDedDeriv.impTrIntro hL d₀ d₁).NoImpElim ↔ d₀.NoImpElim ∧ d₁.NoImpElim := Iff.rfl

/-- Every normal derivation contains no `impElim` constructor anywhere. -/
theorem IsNormal.noImpElim {d : NatDedDeriv L Δ A} (hd : d.IsNormal) : d.NoImpElim := by
  induction d with
  | impElim maj _ _ _ => exact False.elim (maj.not_isAssumptionOrNonOrElim_of_empty hd.2.1 hd.1)
  | _ => simp_all [NoImpElim]

/-- No normal derivation of `L` can have `impElim` as its root rule. -/
theorem not_isNormal_impElim (maj : NatDedDeriv L ∅ (A.imp B)) (min : NatDedDeriv L Δ A) :
    ¬ (maj.impElim min).IsNormal :=
  fun h ↦ maj.not_isAssumptionOrNonOrElim_of_empty h.2.1 h.1

/-- No closed derivation of `L` can have `andElimLeft` as a normal root. -/
theorem not_isNormal_andElimLeft_empty (maj : NatDedDeriv L ∅ (A.and B)) :
    ¬ maj.andElimLeft.IsNormal :=
  fun h ↦ maj.not_isAssumptionOrNonOrElim_of_empty h.2 h.1

/-- No closed derivation of `L` can have `andElimRight` as a normal root. -/
theorem not_isNormal_andElimRight_empty (maj : NatDedDeriv L ∅ (A.and B)) :
    ¬ maj.andElimRight.IsNormal :=
  fun h ↦ maj.not_isAssumptionOrNonOrElim_of_empty h.2 h.1

/-- No closed normal derivation `d : NatDedDeriv L ∅ C` can have `orElim` as its root rule. -/
theorem not_isOrElim_of_empty (d : NatDedDeriv L ∅ C) (hd : d.IsNormal) : ¬ d.IsOrElim := by
  have aux : ∀ {Δ}, (d : NatDedDeriv L Δ C) → Δ = ∅ → d.IsNormal → d.IsOrElim → False := by
    intro _ d hΔ hd ho
    cases d with
    | orElim maj _ _ =>
      exact not_isAssumptionOrNonOrElim_aux maj
        (union_eq_empty (union_eq_empty hΔ).1).1 hd.2.1 hd.1
    | _ => exact ho
  exact aux d rfl hd

/-- No closed derivation `d : NatDedDeriv L ∅ C` can have `botElim` as its root rule. -/
theorem not_isBotElim_of_empty (d : NatDedDeriv L ∅ C) : ¬ d.IsBotElim := by
  have aux : ∀ {Δ}, (d : NatDedDeriv L Δ C) → Δ = ∅ → d.IsBotElim → False := by
    intro _ d hΔ hb
    cases d with
    | botElim _ d₁ => subst hΔ; exact (instIsEmptyNatDedDerivBot (P := P) L).false d₁
    | _ => exact hb
  exact aux d rfl

/-- Every closed normal derivation ends with an introduction rule (`IsIntroOrOrElim` and not
`IsOrElim`). -/
theorem isIntro_of_empty_normal (d : NatDedDeriv L ∅ C) (hd : d.IsNormal) :
    d.IsIntroOrOrElim ∧ ¬ d.IsOrElim := by
  have h1 : ¬ d.IsAssumptionOrNonOrElim := d.not_isAssumptionOrNonOrElim_of_empty hd
  have h2 : ¬ d.IsBotElim := d.not_isBotElim_of_empty
  rw [isAssumptionOrNonOrElim_iff] at h1
  exact ⟨by tauto, d.not_isOrElim_of_empty hd⟩

/-- There is no closed derivation of an atomic formula `IntFormula.var p` in any logic `L`. -/
theorem isEmpty_empty_var (p : P) : IsEmpty (NatDedDeriv L (∅ : Set (IntFormula P)) (.var p)) :=
  ⟨fun d ↦ Bool.false_ne_true (d.boolEval_eq_true (fun _ ↦ false) fun _ h ↦ h.elim)⟩

private lemma not_intro_of_empty_normal {d : NatDedDeriv L Δ C} (hΔ : Δ = ∅)
    (hd : d.IsNormal) (h : ¬ d.IsIntroOrOrElim ∨ d.IsOrElim) : False := by
  subst hΔ; have hi := d.isIntro_of_empty_normal hd; exact h.elim (fun h1 ↦ h1 hi.1) hi.2

private lemma and_inversion_aux (d : NatDedDeriv L Δ C) (hΔ : Δ = ∅) (hd : d.IsNormal)
    (hC : C = A.and B) :
    (∃ d₁ : NatDedDeriv L ∅ A, d₁.IsNormal) ∧ (∃ d₂ : NatDedDeriv L ∅ B, d₂.IsNormal) := by
  cases d with
  | andIntro d₁ d₂ =>
    cases hC; obtain ⟨rfl, rfl⟩ := union_eq_empty hΔ; exact ⟨⟨d₁, hd.1⟩, ⟨d₂, hd.2⟩⟩
  | orElim _ _ _ => exact False.elim (not_intro_of_empty_normal hΔ hd (Or.inr trivial))
  | hyp _ | andElimLeft _ | andElimRight _ | botElim _ _ | impElim _ _ =>
    exact False.elim (not_intro_of_empty_normal hΔ hd (Or.inl not_false))
  | _ => cases hC

/-- Closed normal conjunction inversion for any logic `L`: a closed normal derivation of `A.and B`
yields closed normal derivations of `A` and `B`. -/
theorem and_inversion_of_empty_normal (d : NatDedDeriv L ∅ (A.and B)) (hd : d.IsNormal) :
    (∃ d₁ : NatDedDeriv L ∅ A, d₁.IsNormal) ∧ (∃ d₂ : NatDedDeriv L ∅ B, d₂.IsNormal) :=
  and_inversion_aux d rfl hd rfl

private lemma or_inversion_aux (d : NatDedDeriv L Δ C) (hΔ : Δ = ∅) (hd : d.IsNormal)
    (hC : C = A.or B) :
    (∃ d₁ : NatDedDeriv L ∅ A, hC ▸ hΔ ▸ d = .orIntroLeft B d₁ ∧ d₁.IsNormal) ∨
      (∃ d₂ : NatDedDeriv L ∅ B, hC ▸ hΔ ▸ d = .orIntroRight A d₂ ∧ d₂.IsNormal) := by
  cases d with
  | orIntroLeft _ d₁ => cases hC; subst hΔ; exact Or.inl ⟨d₁, rfl, hd⟩
  | orIntroRight _ d₂ => cases hC; subst hΔ; exact Or.inr ⟨d₂, rfl, hd⟩
  | orElim _ _ _ => exact False.elim (not_intro_of_empty_normal hΔ hd (Or.inr trivial))
  | hyp _ | andElimLeft _ | andElimRight _ | botElim _ _ | impElim _ _ =>
    exact False.elim (not_intro_of_empty_normal hΔ hd (Or.inl not_false))
  | _ => cases hC

/-- Closed normal disjunction property for any logic `L`: a closed normal derivation of `A.or B`
must come from a closed normal derivation of `A` or of `B` via `orIntroLeft` or `orIntroRight`. -/
theorem or_inversion_of_empty_normal (d : NatDedDeriv L ∅ (A.or B)) (hd : d.IsNormal) :
    (∃ d₁ : NatDedDeriv L ∅ A, d = .orIntroLeft B d₁ ∧ d₁.IsNormal) ∨
      (∃ d₂ : NatDedDeriv L ∅ B, d = .orIntroRight A d₂ ∧ d₂.IsNormal) :=
  or_inversion_aux d rfl hd rfl

private lemma empty_normal_imp_cases_aux (hL : L.hasImpTr = true) (d : NatDedDeriv L Δ C)
    (hΔ : Δ = ∅) (hd : d.IsNormal) (hC : C = A.imp B) :
    (∃ (Δ₀ : Set (IntFormula P)) (_ : Δ₀ ⊆ {A}) (d₀ : NatDedDeriv L Δ₀ B), d₀.IsNormal) ∨
    (∃ (B₁ B₂ : IntFormula P), B = B₁.and B₂ ∧ L.hasImpAnd = true ∧
      (∃ d₁ : NatDedDeriv L ∅ (A.imp B₁), d₁.IsNormal) ∧
      (∃ d₂ : NatDedDeriv L ∅ (A.imp B₂), d₂.IsNormal)) ∨
    (∃ (A₁ A₂ : IntFormula P), A = A₁.or A₂ ∧ L.hasImpOr = true ∧
      (∃ d₁ : NatDedDeriv L ∅ (A₁.imp B), d₁.IsNormal) ∧
      (∃ d₂ : NatDedDeriv L ∅ (A₂.imp B), d₂.IsNormal)) ∨
    (∃ (E : IntFormula P),
      (∃ d₁ : NatDedDeriv L ∅ (A.imp E), d₁.IsNormal) ∧
      (∃ d₂ : NatDedDeriv L ∅ (E.imp B), d₂.IsNormal)) := by
  have hno := hasImpTr_false_flags hL
  cases d with
  | orElim _ _ _ => exact False.elim (not_intro_of_empty_normal hΔ hd (Or.inr trivial))
  | impIntro _ d₀ hsub => cases hC; exact Or.inl ⟨_, hsub, d₀, hd⟩
  | impIntro1 h _ _ _ _ _ | impIntro2 h _ _ _ _ _ => exact False.elim (hno.1 h)
  | impIntroN h _ _ _ _ _ _ _ _ => exact False.elim (hno.2.1 h)
  | impIntroN2 h _ _ _ _ => exact False.elim (hno.2.2.1 h)
  | impIntroHatC h _ _ _ => exact False.elim (hno.2.2.2.1 h)
  | impIntroHatD h _ _ _ => exact False.elim (hno.2.2.2.2 h)
  | impAndIntro hA d₁ d₂ =>
    cases hC; obtain ⟨rfl, rfl⟩ := union_eq_empty hΔ
    exact Or.inr (Or.inl ⟨_, _, rfl, hA, ⟨d₁, hd.1⟩, ⟨d₂, hd.2⟩⟩)
  | impOrIntro hO d₁ d₂ =>
    cases hC; obtain ⟨rfl, rfl⟩ := union_eq_empty hΔ
    exact Or.inr (Or.inr (Or.inl ⟨_, _, rfl, hO, ⟨d₁, hd.1⟩, ⟨d₂, hd.2⟩⟩))
  | impTrIntro _ d₁ d₂ =>
    cases hC; obtain ⟨rfl, rfl⟩ := union_eq_empty hΔ
    exact Or.inr (Or.inr (Or.inr ⟨_, ⟨d₁, hd.1⟩, ⟨d₂, hd.2⟩⟩))
  | hyp _ | andElimLeft _ | andElimRight _ | botElim _ _ | impElim _ _ =>
    exact False.elim (not_intro_of_empty_normal hΔ hd (Or.inl not_false))
  | _ => cases hC

/-- Canonical form of a closed normal implication derivation when `L.hasImpTr = true` (`WFI` or
`F`): the root rule must be `impIntro`, `impAndIntro`, `impOrIntro`, or `impTrIntro`. -/
theorem empty_normal_imp_cases_of_hasImpTr (hL : L.hasImpTr = true)
    (d : NatDedDeriv L ∅ (A.imp B)) (hd : d.IsNormal) :
    (∃ (Δ₀ : Set (IntFormula P)) (_ : Δ₀ ⊆ {A}) (d₀ : NatDedDeriv L Δ₀ B), d₀.IsNormal) ∨
    (∃ (B₁ B₂ : IntFormula P), B = B₁.and B₂ ∧ L.hasImpAnd = true ∧
      (∃ d₁ : NatDedDeriv L ∅ (A.imp B₁), d₁.IsNormal) ∧
      (∃ d₂ : NatDedDeriv L ∅ (A.imp B₂), d₂.IsNormal)) ∨
    (∃ (A₁ A₂ : IntFormula P), A = A₁.or A₂ ∧ L.hasImpOr = true ∧
      (∃ d₁ : NatDedDeriv L ∅ (A₁.imp B), d₁.IsNormal) ∧
      (∃ d₂ : NatDedDeriv L ∅ (A₂.imp B), d₂.IsNormal)) ∨
    (∃ (E : IntFormula P),
      (∃ d₁ : NatDedDeriv L ∅ (A.imp E), d₁.IsNormal) ∧
      (∃ d₂ : NatDedDeriv L ∅ (E.imp B), d₂.IsNormal)) :=
  empty_normal_imp_cases_aux hL d rfl hd rfl

end ClosedNormal
end NatDedDeriv

/-! ### Constructive Normalizer for `L.hasImpTr = true` (`WFI` and `F`) -/

namespace NatDedDeriv
section Normalizer
variable {P : Type u} {L : SubintLogic}

private def decIsAssumptionOrNonOrElim {Δ : Set (IntFormula P)} {A : IntFormula P}
    (d : NatDedDeriv L Δ A) : Decidable d.IsAssumptionOrNonOrElim :=
  match d with
  | .hyp _ | .andElimLeft _ | .andElimRight _ | .impElim _ _ => isTrue trivial
  | .andIntro _ _ | .orIntroLeft _ _ | .orIntroRight _ _ | .orElim _ _ _
  | .botElim _ _ | .impIntro _ _ _ | .impIntro1 _ _ _ _ _ _ | .impIntro2 _ _ _ _ _ _
  | .impIntroN _ _ _ _ _ _ _ _ _ | .impIntroN2 _ _ _ _ _ | .impIntroHatC _ _ _ _
  | .impIntroHatD _ _ _ _ | .impAndIntro _ _ _ | .impOrIntro _ _ _
  | .impTrIntro _ _ _ => isFalse not_false

private lemma subst_union_sub_aux {Δ₁ Δ₂ Δ₁' Δ₂' Δ_sub : Set (IntFormula P)} {A : IntFormula P}
    (h₁ : Δ₁' ⊆ (Δ₁ \ {A}) ∪ Δ_sub) (h₂ : Δ₂' ⊆ (Δ₂ \ {A}) ∪ Δ_sub) :
    Δ₁' ∪ Δ₂' ⊆ ((Δ₁ ∪ Δ₂) \ {A}) ∪ Δ_sub := by
  rintro x (hx | hx)
  · exact (h₁ hx).imp (fun ⟨hΔ, hA⟩ ↦ ⟨Or.inl hΔ, hA⟩) id
  · exact (h₂ hx).imp (fun ⟨hΔ, hA⟩ ↦ ⟨Or.inr hΔ, hA⟩) id

private lemma orElim_subset_aux {Δ₀ Δ₁ Δ₂ Δ₀' Δ₁' Δ₂' : Set (IntFormula P)} {U V : IntFormula P}
    (h₀ : Δ₀' ⊆ Δ₀) (h₁ : Δ₁' ⊆ Δ₁) (h₂ : Δ₂' ⊆ Δ₂) :
    Δ₀' ∪ (Δ₁' \ {U}) ∪ (Δ₂' \ {V}) ⊆ Δ₀ ∪ (Δ₁ \ {U}) ∪ (Δ₂ \ {V}) := by
  rintro x ((hx | ⟨hx, hxU⟩) | ⟨hx, hxV⟩)
  · exact Or.inl (Or.inl (h₀ hx))
  · exact Or.inl (Or.inr ⟨h₁ hx, hxU⟩)
  · exact Or.inr ⟨h₂ hx, hxV⟩

private lemma orElim_comm_subset_aux
    {Δ₀₀ Δ₀₁ Δ₀₂ Δ₁ Δ₂ Δ₁' Δ₂' : Set (IntFormula P)} {X Y U V : IntFormula P}
    (h₁ : Δ₁' ⊆ Δ₀₁ ∪ (Δ₁ \ {U}) ∪ (Δ₂ \ {V}))
    (h₂ : Δ₂' ⊆ Δ₀₂ ∪ (Δ₁ \ {U}) ∪ (Δ₂ \ {V})) :
    Δ₀₀ ∪ (Δ₁' \ {X}) ∪ (Δ₂' \ {Y}) ⊆
      (Δ₀₀ ∪ (Δ₀₁ \ {X}) ∪ (Δ₀₂ \ {Y})) ∪ (Δ₁ \ {U}) ∪ (Δ₂ \ {V}) := by
  rintro x ((hx | ⟨hx, hxX⟩) | ⟨hx, hxY⟩)
  · exact Or.inl (Or.inl (Or.inl (Or.inl hx)))
  · exact (h₁ hx).imp (fun h ↦ h.imp (fun h01 ↦ Or.inl (Or.inr ⟨h01, hxX⟩)) id) id
  · exact (h₂ hx).imp (fun h ↦ h.imp (fun h02 ↦ Or.inr ⟨h02, hxY⟩) id) id

private abbrev ProjRes (P : Type u) (L : SubintLogic)
    (Δ : Set (IntFormula P)) {C : IntFormula P} (d : NatDedDeriv L Δ C) (X : IntFormula P) :
    Type u :=
  Σ Δ' : Set (IntFormula P), PLift (Δ' ⊆ Δ) ×
    {d' : NatDedDeriv L Δ' X //
      d'.IsNormal ∧ (d.IsAssumptionOrNonOrElim → d'.IsAssumptionOrNonOrElim)}

private noncomputable def mkAndElimPairAux :
    {Δ : Set (IntFormula P)} → {C : IntFormula P} → (d : NatDedDeriv L Δ C) → d.IsNormal →
    ∀ {A B : IntFormula P}, C = A.and B → ProjRes P L Δ d A × ProjRes P L Δ d B
  | _, _, .hyp _, hd, _, _, hC => by
    cases hC
    exact ⟨⟨_, ⟨Set.Subset.rfl⟩, .andElimLeft (.hyp _), ⟨trivial, hd⟩, fun _ ↦ trivial⟩,
           ⟨_, ⟨Set.Subset.rfl⟩, .andElimRight (.hyp _), ⟨trivial, hd⟩, fun _ ↦ trivial⟩⟩
  | _, _, .andElimLeft m, hd, _, _, hC => by
    cases hC
    exact ⟨⟨_, ⟨Set.Subset.rfl⟩, .andElimLeft (.andElimLeft m), ⟨trivial, hd⟩, fun _ ↦ trivial⟩,
           ⟨_, ⟨Set.Subset.rfl⟩, .andElimRight (.andElimLeft m), ⟨trivial, hd⟩, fun _ ↦ trivial⟩⟩
  | _, _, .andElimRight m, hd, _, _, hC => by
    cases hC
    exact ⟨⟨_, ⟨Set.Subset.rfl⟩, .andElimLeft (.andElimRight m), ⟨trivial, hd⟩, fun _ ↦ trivial⟩,
           ⟨_, ⟨Set.Subset.rfl⟩, .andElimRight (.andElimRight m), ⟨trivial, hd⟩, fun _ ↦ trivial⟩⟩
  | _, _, .impElim m₁ m₂, hd, _, _, hC => by
    cases hC
    exact ⟨⟨_, ⟨Set.Subset.rfl⟩, .andElimLeft (.impElim m₁ m₂), ⟨trivial, hd⟩, fun _ ↦ trivial⟩,
           ⟨_, ⟨Set.Subset.rfl⟩, .andElimRight (.impElim m₁ m₂), ⟨trivial, hd⟩, fun _ ↦ trivial⟩⟩
  | _, _, .andIntro d₁ d₂, hd, _, _, hC => by
    cases hC
    exact ⟨⟨_, ⟨Set.subset_union_left⟩, d₁, hd.1, False.elim⟩,
           ⟨_, ⟨Set.subset_union_right⟩, d₂, hd.2, False.elim⟩⟩
  | _, _, .orElim maj min₁ min₂, hd, _, _, hC =>
    let p₁ := mkAndElimPairAux min₁ hd.2.2.1 hC
    let p₂ := mkAndElimPairAux min₂ hd.2.2.2 hC
    ⟨⟨_, ⟨orElim_subset_aux Set.Subset.rfl p₁.1.2.1.down p₂.1.2.1.down⟩,
        .orElim maj p₁.1.2.2.1 p₂.1.2.2.1, ⟨hd.1, hd.2.1, p₁.1.2.2.2.1, p₂.1.2.2.2.1⟩, False.elim⟩,
     ⟨_, ⟨orElim_subset_aux Set.Subset.rfl p₁.2.2.1.down p₂.2.2.1.down⟩,
        .orElim maj p₁.2.2.2.1 p₂.2.2.2.1, ⟨hd.1, hd.2.1, p₁.2.2.2.2.1, p₂.2.2.2.2.1⟩, False.elim⟩⟩
  | _, _, .botElim _ d₁, hd, A, B, _ =>
    ⟨⟨_, ⟨Set.Subset.rfl⟩, .botElim A d₁, hd, False.elim⟩,
     ⟨_, ⟨Set.Subset.rfl⟩, .botElim B d₁, hd, False.elim⟩⟩
  | _, _, .orIntroLeft _ _, _, _, _, hC | _, _, .orIntroRight _ _, _, _, _, hC
  | _, _, .impIntro _ _ _, _, _, _, hC | _, _, .impIntro1 _ _ _ _ _ _, _, _, _, hC
  | _, _, .impIntro2 _ _ _ _ _ _, _, _, _, hC | _, _, .impIntroN _ _ _ _ _ _ _ _ _, _, _, _, hC
  | _, _, .impIntroN2 _ _ _ _ _, _, _, _, hC | _, _, .impIntroHatC _ _ _ _, _, _, _, hC
  | _, _, .impIntroHatD _ _ _ _, _, _, _, hC | _, _, .impAndIntro _ _ _, _, _, _, hC
  | _, _, .impOrIntro _ _ _, _, _, _, hC | _, _, .impTrIntro _ _ _, _, _, _, hC => nomatch hC

private abbrev OrElimSpec (P : Type u) (L : SubintLogic) (n : ℕ) : Type u :=
  ∀ (Δ₀ Δ₁ Δ₂ : Set (IntFormula P)) (U V C : IntFormula P),
    formulaRank (U.or V) ≤ n →
    (maj : NatDedDeriv L Δ₀ (U.or V)) → maj.IsNormal →
    (min₁ : NatDedDeriv L Δ₁ C) → min₁.IsNormal →
    (min₂ : NatDedDeriv L Δ₂ C) → min₂.IsNormal →
    Σ Δ' : Set (IntFormula P), PLift (Δ' ⊆ Δ₀ ∪ (Δ₁ \ {U}) ∪ (Δ₂ \ {V})) ×
      {d' : NatDedDeriv L Δ' C // d'.IsNormal}

private abbrev SubstSpec (P : Type u) (L : SubintLogic) (n : ℕ) : Type u :=
  ∀ (Δ_sub Δ : Set (IntFormula P)) (A B : IntFormula P),
    formulaRank A ≤ n → (dSub : NatDedDeriv L Δ_sub A) → dSub.IsNormal →
    (d : NatDedDeriv L Δ B) → d.IsNormal →
    Σ Δ' : Set (IntFormula P), PLift (Δ' ⊆ (Δ \ {A}) ∪ Δ_sub) ×
      {d' : NatDedDeriv L Δ' B // d'.IsNormal ∧
        (d.IsAssumptionOrNonOrElim → d'.IsAssumptionOrNonOrElim ∨ formulaRank B ≤ formulaRank A)}

private noncomputable def mkOrElimAux (n : ℕ) (substLT : ∀ m < n, SubstSpec P L m)
    {Δ₀ Δ₁ Δ₂ : Set (IntFormula P)} {U V C : IntFormula P}
    (hrank : formulaRank (U.or V) ≤ n) :
    {X : IntFormula P} → (maj : NatDedDeriv L Δ₀ X) → X = U.or V → maj.IsNormal →
    (min₁ : NatDedDeriv L Δ₁ C) → min₁.IsNormal →
    (min₂ : NatDedDeriv L Δ₂ C) → min₂.IsNormal →
    Σ Δ' : Set (IntFormula P), PLift (Δ' ⊆ Δ₀ ∪ (Δ₁ \ {U}) ∪ (Δ₂ \ {V})) ×
      {d' : NatDedDeriv L Δ' C // d'.IsNormal}
  | _, .hyp _, hX, hmaj, min₁, hmin₁, min₂, hmin₂ => by
    cases hX; exact ⟨_, ⟨Set.Subset.rfl⟩, .orElim (.hyp _) min₁ min₂, trivial, hmaj, hmin₁, hmin₂⟩
  | _, .andElimLeft m, hX, hmaj, min₁, hmin₁, min₂, hmin₂ => by
    cases hX
    exact ⟨_, ⟨Set.Subset.rfl⟩, .orElim (.andElimLeft m) min₁ min₂, trivial, hmaj, hmin₁, hmin₂⟩
  | _, .andElimRight m, hX, hmaj, min₁, hmin₁, min₂, hmin₂ => by
    cases hX
    exact ⟨_, ⟨Set.Subset.rfl⟩, .orElim (.andElimRight m) min₁ min₂, trivial, hmaj, hmin₁, hmin₂⟩
  | _, .impElim m₁ m₂, hX, hmaj, min₁, hmin₁, min₂, hmin₂ => by
    cases hX
    exact ⟨_, ⟨Set.Subset.rfl⟩, .orElim (.impElim m₁ m₂) min₁ min₂, trivial, hmaj, hmin₁, hmin₂⟩
  | _, .orIntroLeft _ maj₀, hX, hmaj, min₁, hmin₁, _, _ => by
    cases hX
    have hm : formulaRank U < n := by simp only [formulaRank_or] at hrank; omega
    let r := substLT (formulaRank U) hm _ _ U C le_rfl maj₀ hmaj min₁ hmin₁
    exact ⟨r.1, ⟨r.2.1.down.trans (by rintro x (hx | hx) <;> simp_all)⟩, r.2.2.1, r.2.2.2.1⟩
  | _, .orIntroRight _ maj₀, hX, hmaj, _, _, min₂, hmin₂ => by
    cases hX
    have hm : formulaRank V < n := by simp only [formulaRank_or] at hrank; omega
    let r := substLT (formulaRank V) hm _ _ V C le_rfl maj₀ hmaj min₂ hmin₂
    exact ⟨r.1, ⟨r.2.1.down.trans (by rintro x (hx | hx) <;> simp_all)⟩, r.2.2.1, r.2.2.2.1⟩
  | _, .orElim maj₀ m₁ m₂, hX, hmaj, min₁, hmin₁, min₂, hmin₂ =>
    let r₁ := mkOrElimAux n substLT hrank m₁ hX hmaj.2.2.1 min₁ hmin₁ min₂ hmin₂
    let r₂ := mkOrElimAux n substLT hrank m₂ hX hmaj.2.2.2 min₁ hmin₁ min₂ hmin₂
    ⟨_, ⟨orElim_comm_subset_aux r₁.2.1.down r₂.2.1.down⟩,
      .orElim maj₀ r₁.2.2.1 r₂.2.2.1, hmaj.1, hmaj.2.1, r₁.2.2.2, r₂.2.2.2⟩
  | _, .botElim _ maj₀, _, hmaj, _, _, _, _ =>
    ⟨_, ⟨Set.subset_union_left.trans Set.subset_union_left⟩, .botElim C maj₀, hmaj⟩
  | _, .andIntro _ _, hX, _, _, _, _, _ | _, .impIntro _ _ _, hX, _, _, _, _, _
  | _, .impIntro1 _ _ _ _ _ _, hX, _, _, _, _, _ | _, .impIntro2 _ _ _ _ _ _, hX, _, _, _, _, _
  | _, .impIntroN _ _ _ _ _ _ _ _ _, hX, _, _, _, _, _ | _, .impIntroN2 _ _ _ _ _, hX, _, _, _, _, _
  | _, .impIntroHatC _ _ _ _, hX, _, _, _, _, _ | _, .impIntroHatD _ _ _ _, hX, _, _, _, _, _
  | _, .impAndIntro _ _ _, hX, _, _, _, _, _ | _, .impOrIntro _ _ _, hX, _, _, _, _, _
  | _, .impTrIntro _ _ _, hX, _, _, _, _, _ => nomatch hX

private noncomputable def mkOrElimAt (n : ℕ) (substLT : ∀ m < n, SubstSpec P L m) :
    OrElimSpec P L n :=
  fun _ _ _ _ _ _ hrank maj hmaj min₁ hmin₁ min₂ hmin₂ ↦
    mkOrElimAux n substLT hrank maj rfl hmaj min₁ hmin₁ min₂ hmin₂

private abbrev MinorRes (P : Type u) (L : SubintLogic)
    (Δ_sub Δᵢ : Set (IntFormula P)) (U A B : IntFormula P) : Type u :=
  Σ Δ' : Set (IntFormula P),
    PLift (Δ' \ {U} ⊆ ((Δᵢ \ {U}) \ {A}) ∪ Δ_sub) × {d' : NatDedDeriv L Δ' B // d'.IsNormal}

private noncomputable def mkSubstAt (n : ℕ) (orElimLe : OrElimSpec P L n) :
    SubstSpec P L n :=
  fun Δ_sub Δ A B hA dSub hdSub d hd ↦
    match d with
    | .hyp X =>
      @dite _ (X = A) (Classical.propDecidable (X = A))
        (fun h ↦ ⟨Δ_sub, ⟨Set.subset_union_right⟩,
          Eq.ndrec (motive := fun Y ↦ NatDedDeriv L Δ_sub Y) dSub h.symm,
          by cases h; exact hdSub, fun _ ↦ by cases h; exact Or.inr le_rfl⟩)
        (fun h ↦ ⟨{X}, ⟨fun x hx ↦ by
            rw [Set.mem_singleton_iff.mp hx]; exact Or.inl ⟨Set.mem_singleton X, h⟩⟩,
          .hyp X, trivial, fun _ ↦ Or.inl trivial⟩)
    | .andIntro d₁ d₂ =>
      let r₁ := mkSubstAt n orElimLe _ _ A _ hA dSub hdSub d₁ hd.1
      let r₂ := mkSubstAt n orElimLe _ _ A _ hA dSub hdSub d₂ hd.2
      ⟨_, ⟨subst_union_sub_aux r₁.2.1.down r₂.2.1.down⟩,
        .andIntro r₁.2.2.1 r₂.2.2.1, ⟨r₁.2.2.2.1, r₂.2.2.2.1⟩, False.elim⟩
    | .andElimLeft (B := C) maj =>
      let rm := mkSubstAt n orElimLe _ _ A _ hA dSub hdSub maj hd.2
      let ra := (mkAndElimPairAux rm.2.2.1 rm.2.2.2.1 rfl).1
      ⟨ra.1, ⟨ra.2.1.down.trans rm.2.1.down⟩, ra.2.2.1, ra.2.2.2.1, fun _ ↦ by
        rcases rm.2.2.2.2 hd.1 with hAss | hle
        · exact Or.inl (ra.2.2.2.2 hAss)
        · exact Or.inr (by simp only [formulaRank_and] at hle; omega)⟩
    | .andElimRight (A := C) maj =>
      let rm := mkSubstAt n orElimLe _ _ A _ hA dSub hdSub maj hd.2
      let ra := (mkAndElimPairAux rm.2.2.1 rm.2.2.2.1 rfl).2
      ⟨ra.1, ⟨ra.2.1.down.trans rm.2.1.down⟩, ra.2.2.1, ra.2.2.2.1, fun _ ↦ by
        rcases rm.2.2.2.2 hd.1 with hAss | hle
        · exact Or.inl (ra.2.2.2.2 hAss)
        · exact Or.inr (by simp only [formulaRank_and] at hle; omega)⟩
    | .orIntroLeft C d₁ =>
      let r := mkSubstAt n orElimLe _ _ A _ hA dSub hdSub d₁ hd
      ⟨r.1, r.2.1, .orIntroLeft C r.2.2.1, r.2.2.2.1, False.elim⟩
    | .orIntroRight C d₁ =>
      let r := mkSubstAt n orElimLe _ _ A _ hA dSub hdSub d₁ hd
      ⟨r.1, r.2.1, .orIntroRight C r.2.2.1, r.2.2.2.1, False.elim⟩
    | @NatDedDeriv.orElim _ _ Δ₀ Δ₁ Δ₂ U V _ maj min₁ min₂ =>
      let r₀ := mkSubstAt n orElimLe _ _ A _ hA dSub hdSub maj hd.2.1
      let r₁ : MinorRes P L Δ_sub Δ₁ U A B :=
        @dite _ (U = A) (Classical.propDecidable (U = A))
          (fun hU ↦ ⟨Δ₁, ⟨by subst hU; exact fun x hx ↦ Or.inl ⟨hx, hx.2⟩⟩, min₁, hd.2.2.1⟩)
          (fun _ ↦
            let s₁ := mkSubstAt n orElimLe _ _ A _ hA dSub hdSub min₁ hd.2.2.1
            ⟨s₁.1, ⟨fun x ⟨hx₁, hxU⟩ ↦ (s₁.2.1.down hx₁).elim
              (fun ⟨hΔ₁, hnot⟩ ↦ Or.inl ⟨⟨hΔ₁, hxU⟩, hnot⟩) Or.inr⟩, s₁.2.2.1, s₁.2.2.2.1⟩)
      let r₂ : MinorRes P L Δ_sub Δ₂ V A B :=
        @dite _ (V = A) (Classical.propDecidable (V = A))
          (fun hV ↦ ⟨Δ₂, ⟨by subst hV; exact fun x hx ↦ Or.inl ⟨hx, hx.2⟩⟩, min₂, hd.2.2.2⟩)
          (fun _ ↦
            let s₂ := mkSubstAt n orElimLe _ _ A _ hA dSub hdSub min₂ hd.2.2.2
            ⟨s₂.1, ⟨fun x ⟨hx₂, hxV⟩ ↦ (s₂.2.1.down hx₂).elim
              (fun ⟨hΔ₂, hnot⟩ ↦ Or.inl ⟨⟨hΔ₂, hxV⟩, hnot⟩) Or.inr⟩, s₂.2.2.1, s₂.2.2.2.1⟩)
      let hctx : r₀.1 ∪ (r₁.1 \ {U}) ∪ (r₂.1 \ {V}) ⊆
          ((Δ₀ ∪ (Δ₁ \ {U}) ∪ (Δ₂ \ {V})) \ {A}) ∪ Δ_sub :=
        subst_union_sub_aux (subst_union_sub_aux r₀.2.1.down r₁.2.1.down) r₂.2.1.down
      match decIsAssumptionOrNonOrElim r₀.2.2.1 with
      | isTrue hAss =>
        ⟨_, ⟨hctx⟩, .orElim r₀.2.2.1 r₁.2.2.1 r₂.2.2.1,
          ⟨hAss, r₀.2.2.2.1, r₁.2.2.2, r₂.2.2.2⟩, False.elim⟩
      | isFalse hNot =>
        let hle : formulaRank (U.or V) ≤ n := ((r₀.2.2.2.2 hd.1).resolve_left hNot).trans hA
        let r := orElimLe _ _ _ U V B hle r₀.2.2.1 r₀.2.2.2.1 r₁.2.2.1 r₁.2.2.2 r₂.2.2.1 r₂.2.2.2
        ⟨r.1, ⟨r.2.1.down.trans hctx⟩, r.2.2.1, r.2.2.2, False.elim⟩
    | .botElim _ d₁ =>
      let r := mkSubstAt n orElimLe _ _ A _ hA dSub hdSub d₁ hd
      ⟨r.1, r.2.1, .botElim B r.2.2.1, r.2.2.2.1, False.elim⟩
    | .impIntro C d₀ hsub => ⟨∅, ⟨Set.empty_subset _⟩, .impIntro C d₀ hsub, hd, False.elim⟩
    | .impElim maj _ => False.elim (maj.not_isAssumptionOrNonOrElim_of_empty hd.2.1 hd.1)
    | .impIntro1 hC C d₁ d₂ h₁ h₂ =>
      ⟨∅, ⟨Set.empty_subset _⟩, .impIntro1 hC C d₁ d₂ h₁ h₂, hd, False.elim⟩
    | .impIntro2 hC C d₁ d₂ h₁ h₂ =>
      ⟨∅, ⟨Set.empty_subset _⟩, .impIntro2 hC C d₁ d₂ h₁ h₂, hd, False.elim⟩
    | .impIntroN hN d₀ d₁ d₂ d₃ h₀ h₁ h₂ h₃ =>
      ⟨∅, ⟨Set.empty_subset _⟩, .impIntroN hN d₀ d₁ d₂ d₃ h₀ h₁ h₂ h₃, hd, False.elim⟩
    | .impIntroN2 hN2 d₀ d₁ h₀ h₁ =>
      ⟨∅, ⟨Set.empty_subset _⟩, .impIntroN2 hN2 d₀ d₁ h₀ h₁, hd, False.elim⟩
    | .impIntroHatC hHC C d₀ h =>
      ⟨∅, ⟨Set.empty_subset _⟩, .impIntroHatC hHC C d₀ h, hd, False.elim⟩
    | .impIntroHatD hHD C d₀ h =>
      ⟨∅, ⟨Set.empty_subset _⟩, .impIntroHatD hHD C d₀ h, hd, False.elim⟩
    | .impAndIntro hL d₀ d₁ =>
      let r₀ := mkSubstAt n orElimLe _ _ A _ hA dSub hdSub d₀ hd.1
      let r₁ := mkSubstAt n orElimLe _ _ A _ hA dSub hdSub d₁ hd.2
      ⟨_, ⟨subst_union_sub_aux r₀.2.1.down r₁.2.1.down⟩,
        .impAndIntro hL r₀.2.2.1 r₁.2.2.1, ⟨r₀.2.2.2.1, r₁.2.2.2.1⟩, False.elim⟩
    | .impOrIntro hL d₀ d₁ =>
      let r₀ := mkSubstAt n orElimLe _ _ A _ hA dSub hdSub d₀ hd.1
      let r₁ := mkSubstAt n orElimLe _ _ A _ hA dSub hdSub d₁ hd.2
      ⟨_, ⟨subst_union_sub_aux r₀.2.1.down r₁.2.1.down⟩,
        .impOrIntro hL r₀.2.2.1 r₁.2.2.1, ⟨r₀.2.2.2.1, r₁.2.2.2.1⟩, False.elim⟩
    | .impTrIntro hL d₀ d₁ =>
      let r₀ := mkSubstAt n orElimLe _ _ A _ hA dSub hdSub d₀ hd.1
      let r₁ := mkSubstAt n orElimLe _ _ A _ hA dSub hdSub d₁ hd.2
      ⟨_, ⟨subst_union_sub_aux r₀.2.1.down r₁.2.1.down⟩,
        .impTrIntro hL r₀.2.2.1 r₁.2.2.1, ⟨r₀.2.2.2.1, r₁.2.2.2.1⟩, False.elim⟩

private noncomputable def orElimSubstPair (P : Type u) (L : SubintLogic) (n : ℕ) :
    OrElimSpec P L n × SubstSpec P L n :=
  Nat.strongRecOn (motive := fun k ↦ OrElimSpec P L k × SubstSpec P L k) n fun k ih ↦
    let oe : OrElimSpec P L k := mkOrElimAt k (fun m hm ↦ (ih m hm).2)
    (oe, mkSubstAt k oe)

private noncomputable def mkOrElim {Δ₀ Δ₁ Δ₂ : Set (IntFormula P)} {U V C : IntFormula P}
    (maj : NatDedDeriv L Δ₀ (U.or V)) (hmaj : maj.IsNormal)
    (min₁ : NatDedDeriv L Δ₁ C) (hmin₁ : min₁.IsNormal)
    (min₂ : NatDedDeriv L Δ₂ C) (hmin₂ : min₂.IsNormal) :
    Σ Δ' : Set (IntFormula P), PLift (Δ' ⊆ Δ₀ ∪ (Δ₁ \ {U}) ∪ (Δ₂ \ {V})) ×
      {d' : NatDedDeriv L Δ' C // d'.IsNormal} :=
  (orElimSubstPair P L (formulaRank (U.or V))).1 _ _ _ U V C le_rfl maj hmaj min₁ hmin₁ min₂ hmin₂

private noncomputable def mkSubst (A : IntFormula P) {Δ_sub Δ : Set (IntFormula P)}
    {B : IntFormula P} (dSub : NatDedDeriv L Δ_sub A) (hdSub : dSub.IsNormal)
    (d : NatDedDeriv L Δ B) (hd : d.IsNormal) :
    Σ Δ' : Set (IntFormula P), PLift (Δ' ⊆ (Δ \ {A}) ∪ Δ_sub) ×
      {d' : NatDedDeriv L Δ' B // d'.IsNormal} :=
  let r := (orElimSubstPair P L (formulaRank A)).2 _ _ A B le_rfl dSub hdSub d hd
  ⟨r.1, r.2.1, r.2.2.1, r.2.2.2.1⟩

private noncomputable def mkImpElimAux (hTr : L.hasImpTr = true) :
    {Δ₀ : Set (IntFormula P)} → {C : IntFormula P} →
    (maj : NatDedDeriv L Δ₀ C) → Δ₀ = ∅ → maj.IsNormal →
    ∀ {A B : IntFormula P}, C = A.imp B →
    ∀ {Δ : Set (IntFormula P)} (min : NatDedDeriv L Δ A), min.IsNormal →
    Σ Δ' : Set (IntFormula P), PLift (Δ' ⊆ Δ) × {d' : NatDedDeriv L Δ' B // d'.IsNormal}
  | _, _, .orElim _ _ _, hΔ₀, hmaj, _, _, _, _, _, _ =>
    False.elim (not_intro_of_empty_normal hΔ₀ hmaj (Or.inr trivial))
  | _, _, .hyp _, hΔ₀, hmaj, _, _, _, _, _, _
  | _, _, .andElimLeft _, hΔ₀, hmaj, _, _, _, _, _, _
  | _, _, .andElimRight _, hΔ₀, hmaj, _, _, _, _, _, _
  | _, _, .impElim _ _, hΔ₀, hmaj, _, _, _, _, _, _
  | _, _, .botElim _ _, hΔ₀, hmaj, _, _, _, _, _, _ =>
    False.elim (not_intro_of_empty_normal hΔ₀ hmaj (Or.inl not_false))
  | _, _, .andIntro _ _, _, _, _, _, hC, _, _, _
  | _, _, .orIntroLeft _ _, _, _, _, _, hC, _, _, _
  | _, _, .orIntroRight _ _, _, _, _, _, hC, _, _, _ => nomatch hC
  | _, _, .impIntro1 hC _ _ _ _ _, _, _, _, _, _, _, _, _
  | _, _, .impIntro2 hC _ _ _ _ _, _, _, _, _, _, _, _, _ =>
    False.elim ((hasImpTr_false_flags hTr).1 hC)
  | _, _, .impIntroN hN _ _ _ _ _ _ _ _, _, _, _, _, _, _, _, _ =>
    False.elim ((hasImpTr_false_flags hTr).2.1 hN)
  | _, _, .impIntroN2 hN2 _ _ _ _, _, _, _, _, _, _, _, _ =>
    False.elim ((hasImpTr_false_flags hTr).2.2.1 hN2)
  | _, _, .impIntroHatC hHC _ _ _, _, _, _, _, _, _, _, _ =>
    False.elim ((hasImpTr_false_flags hTr).2.2.2.1 hHC)
  | _, _, .impIntroHatD hHD _ _ _, _, _, _, _, _, _, _, _ =>
    False.elim ((hasImpTr_false_flags hTr).2.2.2.2 hHD)
  | _, _, .impIntro X d₀ hsub, _, hmaj, _, _, hC, _, min, hmin => by
    cases hC
    let r := mkSubst X min hmin d₀ hmaj
    exact ⟨r.1, ⟨r.2.1.down.trans (fun x hx ↦
      hx.elim (fun ⟨hxΔ, hxX⟩ ↦ absurd (hsub hxΔ) hxX) id)⟩, r.2.2⟩
  | _, _, .impTrIntro _ d₁ d₂, hΔ₀, hmaj, _, _, hC, _, min, hmin => by
    cases hC; obtain ⟨h₁, h₂⟩ := union_eq_empty hΔ₀
    let r₁ := mkImpElimAux hTr d₁ h₁ hmaj.1 rfl min hmin
    let r₂ := mkImpElimAux hTr d₂ h₂ hmaj.2 rfl r₁.2.2.1 r₁.2.2.2
    exact ⟨r₂.1, ⟨r₂.2.1.down.trans r₁.2.1.down⟩, r₂.2.2⟩
  | _, _, .impAndIntro _ d₁ d₂, hΔ₀, hmaj, _, _, hC, _, min, hmin => by
    cases hC; obtain ⟨h₁, h₂⟩ := union_eq_empty hΔ₀
    let r₁ := mkImpElimAux hTr d₁ h₁ hmaj.1 rfl min hmin
    let r₂ := mkImpElimAux hTr d₂ h₂ hmaj.2 rfl min hmin
    exact ⟨r₁.1 ∪ r₂.1, ⟨Set.union_subset r₁.2.1.down r₂.2.1.down⟩,
      .andIntro r₁.2.2.1 r₂.2.2.1, r₁.2.2.2, r₂.2.2.2⟩
  | _, _, .impOrIntro _ d₁ d₂, hΔ₀, hmaj, _, _, hC, _, min, hmin => by
    cases hC; obtain ⟨h₁, h₂⟩ := union_eq_empty hΔ₀
    let r₁ := mkImpElimAux hTr d₁ h₁ hmaj.1 rfl (.hyp _) trivial
    let r₂ := mkImpElimAux hTr d₂ h₂ hmaj.2 rfl (.hyp _) trivial
    let r := mkOrElim min hmin r₁.2.2.1 r₁.2.2.2 r₂.2.2.1 r₂.2.2.2
    refine ⟨r.1, ⟨r.2.1.down.trans ?_⟩, r.2.2⟩
    rintro x ((hx | ⟨hx, hxA⟩) | ⟨hx, hxB⟩)
    · exact hx
    · exact absurd (r₁.2.1.down hx) hxA
    · exact absurd (r₂.2.1.down hx) hxB

/-- Constructive normalization procedure for any subintuitionistic natural deduction logic `L`
satisfying `L.hasImpTr = true` (`WFI` and `F`): transforms `d : NatDedDeriv L Δ A` into a normal
derivation `d' : NatDedDeriv L Δ' A` with `Δ' ⊆ Δ`. -/
noncomputable def normalize (hTr : L.hasImpTr = true) :
    {Δ : Set (IntFormula P)} → {A : IntFormula P} → NatDedDeriv L Δ A →
    Σ Δ' : Set (IntFormula P), PLift (Δ' ⊆ Δ) × {d' : NatDedDeriv L Δ' A // d'.IsNormal}
  | _, _, .hyp X => ⟨{X}, ⟨Set.Subset.rfl⟩, .hyp X, trivial⟩
  | _, _, .andIntro d₁ d₂ =>
    let r₁ := normalize hTr d₁; let r₂ := normalize hTr d₂
    ⟨r₁.1 ∪ r₂.1, ⟨Set.union_subset_union r₁.2.1.down r₂.2.1.down⟩,
      .andIntro r₁.2.2.1 r₂.2.2.1, r₁.2.2.2, r₂.2.2.2⟩
  | _, _, .andElimLeft maj =>
    let r := normalize hTr maj; let ra := (mkAndElimPairAux r.2.2.1 r.2.2.2 rfl).1
    ⟨ra.1, ⟨ra.2.1.down.trans r.2.1.down⟩, ra.2.2.1, ra.2.2.2.1⟩
  | _, _, .andElimRight maj =>
    let r := normalize hTr maj; let ra := (mkAndElimPairAux r.2.2.1 r.2.2.2 rfl).2
    ⟨ra.1, ⟨ra.2.1.down.trans r.2.1.down⟩, ra.2.2.1, ra.2.2.2.1⟩
  | _, _, .orIntroLeft B d₁ =>
    let r := normalize hTr d₁; ⟨r.1, r.2.1, .orIntroLeft B r.2.2.1, r.2.2.2⟩
  | _, _, .orIntroRight A d₁ =>
    let r := normalize hTr d₁; ⟨r.1, r.2.1, .orIntroRight A r.2.2.1, r.2.2.2⟩
  | _, _, .orElim maj min₁ min₂ =>
    let r₀ := normalize hTr maj; let r₁ := normalize hTr min₁; let r₂ := normalize hTr min₂
    let r := mkOrElim r₀.2.2.1 r₀.2.2.2 r₁.2.2.1 r₁.2.2.2 r₂.2.2.1 r₂.2.2.2
    ⟨r.1, ⟨r.2.1.down.trans (orElim_subset_aux r₀.2.1.down r₁.2.1.down r₂.2.1.down)⟩, r.2.2⟩
  | _, _, .botElim A d₁ => let r := normalize hTr d₁; ⟨r.1, r.2.1, .botElim A r.2.2.1, r.2.2.2⟩
  | _, _, .impIntro A d₁ hsub =>
    let r := normalize hTr d₁
    ⟨∅, ⟨Set.Subset.rfl⟩, .impIntro A r.2.2.1 (r.2.1.down.trans hsub), r.2.2.2⟩
  | _, _, .impElim maj min =>
    let rmaj := normalize hTr maj; let rmin := normalize hTr min
    let r := mkImpElimAux hTr rmaj.2.2.1 (Set.subset_empty_iff.mp rmaj.2.1.down)
      rmaj.2.2.2 rfl rmin.2.2.1 rmin.2.2.2
    ⟨r.1, ⟨r.2.1.down.trans rmin.2.1.down⟩, r.2.2⟩
  | _, _, .impIntro1 hC _ _ _ _ _ | _, _, .impIntro2 hC _ _ _ _ _ =>
    False.elim ((hasImpTr_false_flags hTr).1 hC)
  | _, _, .impIntroN hN _ _ _ _ _ _ _ _ => False.elim ((hasImpTr_false_flags hTr).2.1 hN)
  | _, _, .impIntroN2 hN2 _ _ _ _ => False.elim ((hasImpTr_false_flags hTr).2.2.1 hN2)
  | _, _, .impIntroHatC hHC _ _ _ => False.elim ((hasImpTr_false_flags hTr).2.2.2.1 hHC)
  | _, _, .impIntroHatD hHD _ _ _ => False.elim ((hasImpTr_false_flags hTr).2.2.2.2 hHD)
  | _, _, .impAndIntro hA d₁ d₂ =>
    let r₁ := normalize hTr d₁; let r₂ := normalize hTr d₂
    ⟨r₁.1 ∪ r₂.1, ⟨Set.union_subset_union r₁.2.1.down r₂.2.1.down⟩,
      .impAndIntro hA r₁.2.2.1 r₂.2.2.1, r₁.2.2.2, r₂.2.2.2⟩
  | _, _, .impOrIntro hO d₁ d₂ =>
    let r₁ := normalize hTr d₁; let r₂ := normalize hTr d₂
    ⟨r₁.1 ∪ r₂.1, ⟨Set.union_subset_union r₁.2.1.down r₂.2.1.down⟩,
      .impOrIntro hO r₁.2.2.1 r₂.2.2.1, r₁.2.2.2, r₂.2.2.2⟩
  | _, _, .impTrIntro hT d₁ d₂ =>
    let r₁ := normalize hTr d₁; let r₂ := normalize hTr d₂
    ⟨r₁.1 ∪ r₂.1, ⟨Set.union_subset_union r₁.2.1.down r₂.2.1.down⟩,
      .impTrIntro hT r₁.2.2.1 r₂.2.2.1, r₁.2.2.2, r₂.2.2.2⟩

end Normalizer
end NatDedDeriv

/-! ### Normalization Theorems for `WFI` and `F` and Closed Corollaries -/

section NormalizationTheorems
variable {P : Type u} {L : SubintLogic} {Γ Δ : Set (IntFormula P)} {A B : IntFormula P}

/-- Every natural deduction derivation in `L` with `L.hasImpTr = true` (`WFI` or `F`)
normalizes to a derivation of the same conclusion from a subset of its assumptions. -/
theorem NatDedDeriv.exists_normal_of_hasImpTr (hL : L.hasImpTr = true) (d : NatDedDeriv L Δ A) :
    ∃ Δ' ⊆ Δ, ∃ d' : NatDedDeriv L Δ' A, d'.IsNormal :=
  let r := NatDedDeriv.normalize hL d; ⟨r.1, r.2.1.down, r.2.2.1, r.2.2.2⟩
/-- Every derivable sequent `Γ ⊢_{NL} A` in `L` with `L.hasImpTr = true` admits a normal
derivation from a subset of `Γ`. -/
theorem NatDedProves.exists_normal_of_hasImpTr (hL : L.hasImpTr = true) (h : NatDedProves L Γ A) :
    ∃ Δ ⊆ Γ, ∃ d : NatDedDeriv L Δ A, d.IsNormal := by
  rcases h with ⟨Δ₀, hΔ₀, ⟨d₀⟩⟩
  rcases d₀.exists_normal_of_hasImpTr hL with ⟨Δ', hΔ', d', hd'⟩
  exact ⟨Δ', hΔ'.trans hΔ₀, d', hd'⟩
/-- Every theorem `⊢_{NL} A` in a logic `L` with `L.hasImpTr = true` admits a closed normal
derivation. -/
theorem NatDedClosed.exists_normal_of_hasImpTr (hL : L.hasImpTr = true) (h : NatDedClosed L A) :
    ∃ d : NatDedDeriv L ∅ A, d.IsNormal := by
  rcases NatDedProves.exists_normal_of_hasImpTr hL h with ⟨Δ, hΔ, d, hd⟩
  obtain rfl := Set.subset_empty_iff.mp hΔ; exact ⟨d, hd⟩
/-- Derivation-level normalization theorem for `WFI`. -/
theorem NatDedDeriv.exists_normal_of_WFI (d : NatDedDeriv .WFI Δ A) :
    ∃ Δ' ⊆ Δ, ∃ d' : NatDedDeriv .WFI Δ' A, d'.IsNormal :=
  d.exists_normal_of_hasImpTr SubintLogic.hasImpTr_WFI
/-- Normalization theorem for `WFI`: every derivation witnessing `Γ ⊢_{N WFI} A` normalizes. -/
theorem NatDedProves.exists_normal_of_WFI (h : NatDedProves .WFI Γ A) :
    ∃ Δ ⊆ Γ, ∃ d : NatDedDeriv .WFI Δ A, d.IsNormal :=
  h.exists_normal_of_hasImpTr SubintLogic.hasImpTr_WFI
/-- Closed-theorem normalization for `WFI`. -/
theorem NatDedClosed.exists_normal_of_WFI (h : NatDedClosed .WFI A) :
    ∃ d : NatDedDeriv .WFI ∅ A, d.IsNormal :=
  h.exists_normal_of_hasImpTr SubintLogic.hasImpTr_WFI
/-- Derivation-level normalization theorem for `F`. -/
theorem NatDedDeriv.exists_normal_of_F (d : NatDedDeriv .F Δ A) :
    ∃ Δ' ⊆ Δ, ∃ d' : NatDedDeriv .F Δ' A, d'.IsNormal :=
  d.exists_normal_of_hasImpTr SubintLogic.hasImpTr_F
/-- Normalization theorem for `F`: every derivation witnessing `Γ ⊢_{N F} A` normalizes. -/
theorem NatDedProves.exists_normal_of_F (h : NatDedProves .F Γ A) :
    ∃ Δ ⊆ Γ, ∃ d : NatDedDeriv .F Δ A, d.IsNormal :=
  h.exists_normal_of_hasImpTr SubintLogic.hasImpTr_F
/-- Closed-theorem normalization for `F`. -/
theorem NatDedClosed.exists_normal_of_F (h : NatDedClosed .F A) :
    ∃ d : NatDedDeriv .F ∅ A, d.IsNormal :=
  h.exists_normal_of_hasImpTr SubintLogic.hasImpTr_F
/-- Disjunction property for any subintuitionistic logic `L` satisfying `L.hasImpTr = true`. -/
theorem NatDedClosed.disjunction_property_of_hasImpTr (hL : L.hasImpTr = true)
    (h : NatDedClosed L (A.or B)) : NatDedClosed L A ∨ NatDedClosed L B := by
  rcases h.exists_normal_of_hasImpTr hL with ⟨d, hd⟩
  rcases NatDedDeriv.or_inversion_of_empty_normal d hd with ⟨d₁, _, _⟩ | ⟨d₂, _, _⟩
  · exact Or.inl d₁.toTheorem
  · exact Or.inr d₂.toTheorem
/-- Disjunction property for `WFI`: if `⊢_{N WFI} A ∨ B`, then `⊢_{N WFI} A` or `⊢_{N WFI} B`. -/
theorem NatDedClosed.disjunction_property_WFI (h : NatDedClosed .WFI (A.or B)) :
    NatDedClosed .WFI A ∨ NatDedClosed .WFI B :=
  h.disjunction_property_of_hasImpTr SubintLogic.hasImpTr_WFI
/-- Disjunction property for `F`: if `⊢_{N F} A ∨ B`, then `⊢_{N F} A` or `⊢_{N F} B`. -/
theorem NatDedClosed.disjunction_property_F (h : NatDedClosed .F (A.or B)) :
    NatDedClosed .F A ∨ NatDedClosed .F B :=
  h.disjunction_property_of_hasImpTr SubintLogic.hasImpTr_F
/-- Closed conjunction inversion for any logic `L` satisfying `L.hasImpTr = true`. -/
theorem NatDedClosed.and_inversion_of_hasImpTr (hL : L.hasImpTr = true)
    (h : NatDedClosed L (A.and B)) : NatDedClosed L A ∧ NatDedClosed L B := by
  rcases h.exists_normal_of_hasImpTr hL with ⟨d, hd⟩
  rcases NatDedDeriv.and_inversion_of_empty_normal d hd with ⟨⟨d₁, _⟩, ⟨d₂, _⟩⟩
  exact ⟨d₁.toTheorem, d₂.toTheorem⟩
/-- Closed conjunction inversion for `WFI`. -/
theorem NatDedClosed.and_inversion_WFI (h : NatDedClosed .WFI (A.and B)) :
    NatDedClosed .WFI A ∧ NatDedClosed .WFI B :=
  h.and_inversion_of_hasImpTr SubintLogic.hasImpTr_WFI
/-- Closed conjunction inversion for `F`. -/
theorem NatDedClosed.and_inversion_F (h : NatDedClosed .F (A.and B)) :
    NatDedClosed .F A ∧ NatDedClosed .F B :=
  h.and_inversion_of_hasImpTr SubintLogic.hasImpTr_F

end NormalizationTheorems

end Papers.arxiv_2412_00459
