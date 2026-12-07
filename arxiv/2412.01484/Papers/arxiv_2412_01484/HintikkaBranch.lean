module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrzej Indrzejczak, Michał Zawidzki,
   "Definite Descriptions and Hybrid Tense Logic", arXiv:2412.01484 (v1),
   https://arxiv.org/abs/2412.01484v1, DOI: https://doi.org/10.1007/s11229-023-04319-8. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_01484.TableauRules

/-!
# Hintikka Branches, Branch Equivalences, and Branch Invariance

This module defines open, fully expanded (Hintikka) branches for
$\mathscr{TC}'(\mathsf{FOHL}^{\mathsf{F,P}}_{\lambda,\iota})$ with `@_j ⊥ / ⊥`, proves that the
branch object and nominal relations `SimRel` and `ApproxRel` are equivalence relations, and
establishes branch invariance under partial replacement and
nominal identification (`Fact`).

## Main declarations

- `Papers.arxiv_2412_01484.IsHintikkaBranch`: open, rule-saturated branch predicate for
  $\mathscr{TC}'$ with `@_j ⊥ / ⊥`.
- `Papers.arxiv_2412_01484.SimRel`, `Papers.arxiv_2412_01484.ApproxRel`: canonical branch
  equivalence relations (`Eq. (P)`, `Eq. (N)` at `main.tex:584`).
- `Papers.arxiv_2412_01484.sim_equivalence`, `Papers.arxiv_2412_01484.approx_equivalence`:
  equivalence proofs.
- `Papers.arxiv_2412_01484.IsHintikkaBranch.objRepl_iff`,
  `Papers.arxiv_2412_01484.IsHintikkaBranch.atNom_iff`: branch invariance (`Fact 1`).

## Source correspondence

- `main.tex:576-627`:
  Proposition 5 (`main.tex:590`) and `Fact 1` (`main.tex:621`).

## Formalization Notes

- In Section 4.2 (`main.tex:576`), openness and saturation use `IsHintikkaBranch` for
  $\mathscr{TC}'$ with `@_j ⊥ / ⊥` rather than cut-free $\mathscr{TC}$, which is incomplete even
  with `@_j ⊥ / ⊥` (see `Incompleteness.lean`).
-/

public section

namespace Papers.arxiv_2412_01484

universe u v w

/-! ### Hintikka Branches for $\mathscr{TC}'$ with `@_j ⊥ / ⊥` -/

section Hintikka

variable {Pred : ℕ → Type u} {Cons : Type v} {Nom : Type w}

/-- An open and fully expanded (Hintikka) branch for $\mathscr{TC}'$ with `@_j ⊥ / ⊥`. -/
structure IsHintikkaBranch (B : Set (Form Pred Cons Nom)) : Prop where
  /-- Openness against explicit `⊥`. -/
  bot_not_mem : .bot ∉ B
  /-- Openness against contradictory pairs (`close`). -/
  close_open : ∀ φ, φ ∈ B → .neg φ ∉ B
  /-- Openness against `@_j ⊥` (`closeAt`). -/
  closeAt_open : ∀ j : Nom, .atNom j .bot ∉ B
  /-- At least one nominal occurs on the branch. -/
  nonemptyNoms : (BranchNoms B).Nonempty
  /-- At least one object atom occurs on the branch (`ned`). -/
  nonemptyObjAtoms : (BranchObjAtoms B).Nonempty
  /-- Saturation under `negElim`. -/
  negElim : ∀ {j φ}, .atNom j (.neg φ) ∈ B → .neg (.atNom j φ) ∈ B
  /-- Saturation under `negNeg`. -/
  negNeg : ∀ {j φ}, .neg (.atNom j (.neg φ)) ∈ B → .atNom j φ ∈ B
  /-- Saturation under `conj`. -/
  conj : ∀ {j φ ψ}, .atNom j (.and φ ψ) ∈ B → .atNom j φ ∈ B ∧ .atNom j ψ ∈ B
  /-- Saturation under `negConj`. -/
  negConj : ∀ {j φ ψ}, .neg (.atNom j (.and φ ψ)) ∈ B →
    .neg (.atNom j φ) ∈ B ∨ .neg (.atNom j ψ) ∈ B
  /-- Saturation under `ex`. -/
  ex : ∀ {j x φ}, .atNom j (.ex x φ) ∈ B → ∃ a : ℕ, .atNom j (φ.substBVar x (.fvar a)) ∈ B
  /-- Saturation under `negEx`. -/
  negEx : ∀ {j x φ}, .neg (.atNom j (.ex x φ)) ∈ B →
    ∀ b ∈ BranchObjAtoms B, .neg (.atNom j (φ.substBVar x b)) ∈ B
  /-- Saturation under `future`. -/
  future : ∀ {j φ}, .atNom j (.future φ) ∈ B →
    ∃ i : Nom, .atNom j (.future (.tenseAtom (.nom i))) ∈ B ∧ .atNom i φ ∈ B
  /-- Saturation under `negFuture`. -/
  negFuture : ∀ {j₁ j₂ φ}, .neg (.atNom j₁ (.future φ)) ∈ B →
    .atNom j₁ (.future (.tenseAtom (.nom j₂))) ∈ B → .neg (.atNom j₂ φ) ∈ B
  /-- Saturation under `past`. -/
  past : ∀ {j φ}, .atNom j (.past φ) ∈ B →
    ∃ i : Nom, .atNom i (.future (.tenseAtom (.nom j))) ∈ B ∧ .atNom i φ ∈ B
  /-- Saturation under `negPast`. -/
  negPast : ∀ {j₁ j₂ φ}, .neg (.atNom j₁ (.past φ)) ∈ B →
    .atNom j₂ (.future (.tenseAtom (.nom j₁))) ∈ B → .neg (.atNom j₂ φ) ∈ B
  /-- Saturation under `gl`. -/
  gl : ∀ {j₁ j₂ φ}, .atNom j₁ (.atNom j₂ φ) ∈ B → .atNom j₂ φ ∈ B
  /-- Saturation under `negGl`. -/
  negGl : ∀ {j₁ j₂ φ}, .neg (.atNom j₁ (.atNom j₂ φ)) ∈ B → .neg (.atNom j₂ φ) ∈ B
  /-- Saturation under `refJ`. -/
  refJ : ∀ {j}, j ∈ BranchNoms B → .atNom j (.tenseAtom (.nom j)) ∈ B
  /-- Saturation under `nomRule`. -/
  nomRule : ∀ {j₁ j₂ φ}, .atNom j₁ (.tenseAtom (.nom j₂)) ∈ B →
    .atNom j₁ φ ∈ B → .atNom j₂ φ ∈ B
  /-- Saturation under `bridge`. -/
  bridge : ∀ {j₁ j₂ j₃}, .atNom j₁ (.tenseAtom (.nom j₂)) ∈ B →
    .atNom j₃ (.future (.tenseAtom (.nom j₁))) ∈ B →
    .atNom j₃ (.future (.tenseAtom (.nom j₂))) ∈ B
  /-- Saturation under `down`. -/
  down : ∀ {j x φ}, .atNom j (.down x φ) ∈ B → .atNom j (φ.substTVar x (.nom j)) ∈ B
  /-- Saturation under `negDown`. -/
  negDown : ∀ {j x φ}, .neg (.atNom j (.down x φ)) ∈ B →
    .neg (.atNom j (φ.substTVar x (.nom j))) ∈ B
  /-- Saturation under `eqRule`. -/
  eqRule : ∀ {j b₁ b₂}, .atNom j (.eq b₁ b₂) ∈ B →
    b₁.isFreeOrCons = true → b₂.isFreeOrCons = true → .eq b₁ b₂ ∈ B
  /-- Saturation under `negEq`. -/
  negEq : ∀ {j b₁ b₂}, .neg (.atNom j (.eq b₁ b₂)) ∈ B →
    b₁.isFreeOrCons = true → b₂.isFreeOrCons = true → .neq b₁ b₂ ∈ B
  /-- Saturation under `iota1O`. -/
  iota1O : ∀ {j x y ψ φ}, .atNom j (.lambdaIota x ψ y φ) ∈ B →
    ∃ a : ℕ, .atNom j (φ.substBVar y (.fvar a)) ∈ B ∧ .atNom j (ψ.substBVar x (.fvar a)) ∈ B
  /-- Saturation under `iota2OPrime`. -/
  iota2OPrime : ∀ {j x y ψ φ}, .atNom j (.lambdaIota x ψ y φ) ∈ B →
    ∀ b₁ ∈ BranchObjAtoms B, ∀ b₂ ∈ BranchObjAtoms B,
      .neg (.atNom j (φ.substBVar y b₁)) ∈ B ∨
      .neg (.atNom j (φ.substBVar y b₂)) ∈ B ∨ .eq b₁ b₂ ∈ B
  /-- Saturation under `negIotaO`. -/
  negIotaO : ∀ {j x y ψ φ}, .neg (.atNom j (.lambdaIota x ψ y φ)) ∈ B →
    ∀ b ∈ BranchObjAtoms B,
      .neg (.atNom j (ψ.substBVar x b)) ∈ B ∨
      .neg (.atNom j (φ.substBVar y b)) ∈ B ∨
      ∃ a : ℕ, .atNom j (φ.substBVar y (.fvar a)) ∈ B ∧ .neq (.fvar a) b ∈ B
  /-- Saturation under `iota1T`. -/
  iota1T : ∀ {j x φ}, .atNom j (.tenseIota x φ) ∈ B →
    .atNom j (φ.substTVar x (.nom j)) ∈ B
  /-- Saturation under `iota2TPrime`. -/
  iota2TPrime : ∀ {j₁ x φ}, .atNom j₁ (.tenseIota x φ) ∈ B →
    ∀ j₂ ∈ BranchNoms B,
      .neg (.atNom j₂ (φ.substTVar x (.nom j₂))) ∈ B ∨ .atNom j₁ (.tenseAtom (.nom j₂)) ∈ B
  /-- Saturation under `negIotaT`. -/
  negIotaT : ∀ {j x φ}, .neg (.atNom j (.tenseIota x φ)) ∈ B →
    .neg (.atNom j (φ.substTVar x (.nom j))) ∈ B ∨
    ∃ i : Nom, .atNom i (φ.substTVar x (.nom i)) ∈ B ∧ .neg (.atNom j (.tenseAtom (.nom i))) ∈ B
  /-- Saturation under `atIotaT`. -/
  atIotaT : ∀ {j x φ ψ}, .atNom j (.atIota x φ ψ) ∈ B →
    ∃ i : Nom, .atNom i (.tenseIota x φ) ∈ B ∧ .atNom i ψ ∈ B
  /-- Saturation under `negAtIotaT`. -/
  negAtIotaT : ∀ {j₁ x φ ψ}, .neg (.atNom j₁ (.atIota x φ ψ)) ∈ B →
    ∀ j₂ ∈ BranchNoms B, .neg (.atNom j₂ (.tenseIota x φ)) ∈ B ∨ .neg (.atNom j₂ ψ) ∈ B
  /-- Saturation under `lambdaRule`. -/
  lambdaRule : ∀ {j x b ψ}, .atNom j (.lambdaAtom x ψ b) ∈ B →
    b ∈ BranchObjAtoms B → .atNom j (ψ.substBVar x b) ∈ B
  /-- Saturation under `negLambda`. -/
  negLambda : ∀ {j x b ψ}, .neg (.atNom j (.lambdaAtom x ψ b)) ∈ B →
    b ∈ BranchObjAtoms B → .neg (.atNom j (ψ.substBVar x b)) ∈ B
  /-- Saturation under `refObj`. -/
  refObj : ∀ {b}, b ∈ BranchObjAtoms B → .eq b b ∈ B
  /-- Saturation under `replRule`. -/
  replRule : ∀ {b₁ b₂ φ φ'}, φ ∈ B → .eq b₁ b₂ ∈ B →
    b₁ ∈ BranchObjAtoms B → b₂ ∈ BranchObjAtoms B → Form.IsObjRepl b₁ b₂ φ φ' → φ' ∈ B

/-! ### Branch Equivalence Relations (Proposition 5 and `Fact 1`) -/

/-- Object atoms (`FVAR ∪ CONS`) occurring on branch `B`. -/
abbrev BranchObjAtom (B : Set (Form Pred Cons Nom)) : Type v :=
  {b : ObjAtom Cons // b ∈ BranchObjAtoms B}

/-- Nominals (`NOM`) occurring on branch `B`. -/
abbrev BranchNom (B : Set (Form Pred Cons Nom)) : Type w :=
  {j : Nom // j ∈ BranchNoms B}

/-- Branch equality relation $\sim_{\mathfrak{B}}$ on $\mathsf{FVAR}_{\mathfrak{B}} \cup
\mathsf{CONS}_{\mathfrak{B}}$ (`Eq. (P)`, `main.tex:584`). -/
def SimRel (B : Set (Form Pred Cons Nom)) (b₁ b₂ : BranchObjAtom B) : Prop :=
  .eq b₁.1 b₂.1 ∈ B

/-- Branch nominal co-designation relation $\approx_{\mathfrak{B}}$ on
$\mathsf{NOM}_{\mathfrak{B}}$ (`Eq. (N)`, `main.tex:584`). -/
def ApproxRel (B : Set (Form Pred Cons Nom)) (j₁ j₂ : BranchNom B) : Prop :=
  .atNom j₁.1 (.tenseAtom (.nom j₂.1)) ∈ B

/-- Proposition 5 (`main.tex:590`, part 1): $\sim_{\mathfrak{B}}$ is an
equivalence relation on `BranchObjAtom B`. -/
theorem sim_equivalence {B : Set (Form Pred Cons Nom)} (hB : IsHintikkaBranch B) :
    Equivalence (SimRel B) where
  refl b := hB.refObj b.2
  symm {b₁ b₂} h := by
    have href : (.eq b₁.1 b₁.1 : Form Pred Cons Nom) ∈ B := hB.refObj b₁.2
    have hrepl : Form.IsObjRepl (Pred := Pred) (Nom := Nom)
        b₁.1 b₂.1 (.eq b₁.1 b₁.1) (.eq b₂.1 b₁.1) :=
      .eq (.inr ⟨rfl, rfl⟩) (.inl rfl)
    exact hB.replRule href h b₁.2 b₂.2 hrepl
  trans {b₁ b₂ b₃} h₁₂ h₂₃ := by
    have hrepl : Form.IsObjRepl (Pred := Pred) (Nom := Nom)
        b₂.1 b₃.1 (.eq b₁.1 b₂.1) (.eq b₁.1 b₃.1) :=
      .eq (.inl rfl) (.inr ⟨rfl, rfl⟩)
    exact hB.replRule h₁₂ h₂₃ b₂.2 b₃.2 hrepl

/-- Proposition 5 (`main.tex:590`, part 2): $\approx_{\mathfrak{B}}$ is an
equivalence relation on `BranchNom B`. -/
theorem approx_equivalence {B : Set (Form Pred Cons Nom)} (hB : IsHintikkaBranch B) :
    Equivalence (ApproxRel B) where
  refl j := hB.refJ j.2
  symm {j₁ j₂} h := hB.nomRule h (hB.refJ j₁.2)
  trans {j₁ j₂ j₃} h₁₂ h₂₃ := by
    have h₂₁ : ApproxRel B j₂ j₁ := hB.nomRule h₁₂ (hB.refJ j₁.2)
    exact hB.nomRule h₂₁ h₂₃

/-- Setoid induced by $\sim_{\mathfrak{B}}$ on `BranchObjAtom B`. -/
def simSetoid {B : Set (Form Pred Cons Nom)} (hB : IsHintikkaBranch B) :
    Setoid (BranchObjAtom B) where
  r := SimRel B
  iseqv := sim_equivalence hB

/-- Setoid induced by $\approx_{\mathfrak{B}}$ on `BranchNom B`. -/
def approxSetoid {B : Set (Form Pred Cons Nom)} (hB : IsHintikkaBranch B) :
    Setoid (BranchNom B) where
  r := ApproxRel B
  iseqv := approx_equivalence hB

lemma simRel_iff {B : Set (Form Pred Cons Nom)} {b₁ b₂ : BranchObjAtom B} :
    SimRel B b₁ b₂ ↔ .eq b₁.1 b₂.1 ∈ B := Iff.rfl

lemma approxRel_iff {B : Set (Form Pred Cons Nom)} {j₁ j₂ : BranchNom B} :
    ApproxRel B j₁ j₂ ↔ .atNom j₁.1 (.tenseAtom (.nom j₂.1)) ∈ B := Iff.rfl

lemma simSetoid_iff {B : Set (Form Pred Cons Nom)} (hB : IsHintikkaBranch B)
    {b₁ b₂ : BranchObjAtom B} :
    (simSetoid hB) b₁ b₂ ↔ .eq b₁.1 b₂.1 ∈ B := by rfl

lemma approxSetoid_iff {B : Set (Form Pred Cons Nom)} (hB : IsHintikkaBranch B)
    {j₁ j₂ : BranchNom B} :
    (approxSetoid hB) j₁ j₂ ↔ .atNom j₁.1 (.tenseAtom (.nom j₂.1)) ∈ B := by rfl

lemma quotient_sim_eq_iff {B : Set (Form Pred Cons Nom)} (hB : IsHintikkaBranch B)
    (b₁ b₂ : BranchObjAtom B) :
    Quotient.mk (simSetoid hB) b₁ = Quotient.mk (simSetoid hB) b₂ ↔ .eq b₁.1 b₂.1 ∈ B :=
  (@Quotient.eq (BranchObjAtom B) (simSetoid hB) b₁ b₂).trans (simSetoid_iff hB)

lemma quotient_approx_eq_iff {B : Set (Form Pred Cons Nom)} (hB : IsHintikkaBranch B)
    (j₁ j₂ : BranchNom B) :
    Quotient.mk (approxSetoid hB) j₁ = Quotient.mk (approxSetoid hB) j₂ ↔
      .atNom j₁.1 (.tenseAtom (.nom j₂.1)) ∈ B :=
  (@Quotient.eq (BranchNom B) (approxSetoid hB) j₁ j₂).trans (approxSetoid_iff hB)

lemma quotient_sim_exact {B : Set (Form Pred Cons Nom)} (hB : IsHintikkaBranch B)
    {b₁ b₂ : BranchObjAtom B} (h : Quotient.mk (simSetoid hB) b₁ = Quotient.mk (simSetoid hB) b₂) :
    .eq b₁.1 b₂.1 ∈ B :=
  (quotient_sim_eq_iff hB b₁ b₂).mp h

lemma quotient_approx_exact {B : Set (Form Pred Cons Nom)} (hB : IsHintikkaBranch B)
    {j₁ j₂ : BranchNom B}
    (h : Quotient.mk (approxSetoid hB) j₁ = Quotient.mk (approxSetoid hB) j₂) :
    .atNom j₁.1 (.tenseAtom (.nom j₂.1)) ∈ B :=
  (quotient_approx_eq_iff hB j₁ j₂).mp h

lemma Form.IsObjRepl.symm {b₁ b₂ : ObjAtom Cons} {φ φ' : Form Pred Cons Nom}
    (h : Form.IsObjRepl b₁ b₂ φ φ') : Form.IsObjRepl b₂ b₁ φ' φ := by
  have hAt : ∀ {a a' : ObjAtom Cons},
      a' = a ∨ (a = b₁ ∧ a' = b₂) → a = a' ∨ (a' = b₂ ∧ a = b₁) := by
    rintro a a' (rfl | ⟨rfl, rfl⟩)
    · exact .inl rfl
    · exact .inr ⟨rfl, rfl⟩
  induction h with
  | bot => exact .bot
  | pred P hargs => exact .pred P fun i ↦ hAt (hargs i)
  | eq h₁ h₂ => exact .eq (hAt h₁) (hAt h₂)
  | tenseAtom ξ => exact .tenseAtom ξ
  | tenseIota x _ ih => exact .tenseIota x ih
  | neg _ ih => exact .neg ih
  | and _ _ ih₁ ih₂ => exact .and ih₁ ih₂
  | future _ ih => exact .future ih
  | past _ ih => exact .past ih
  | ex x _ ih => exact .ex x ih
  | lambdaAtom x _ hη ih => exact .lambdaAtom x ih (hAt hη)
  | lambdaIota x y _ _ ih₁ ih₂ => exact .lambdaIota x y ih₁ ih₂
  | atAtom ξ _ ih => exact .atAtom ξ ih
  | atIota x _ _ ih₁ ih₂ => exact .atIota x ih₁ ih₂
  | down x _ ih => exact .down x ih

/-- `Fact` (part 1): if `b₁ ~_B b₂` and `φ' = φ[b₁ // b₂]`, then `φ ∈ B ↔ φ' ∈ B`. -/
theorem IsHintikkaBranch.objRepl_iff {B : Set (Form Pred Cons Nom)} (hB : IsHintikkaBranch B)
    {b₁ b₂ : ObjAtom Cons} (hb₁ : b₁ ∈ BranchObjAtoms B) (hb₂ : b₂ ∈ BranchObjAtoms B)
    (heq : .eq b₁ b₂ ∈ B) {φ φ' : Form Pred Cons Nom} (hrepl : Form.IsObjRepl b₁ b₂ φ φ') :
    φ ∈ B ↔ φ' ∈ B := by
  have heq' : .eq b₂ b₁ ∈ B := (sim_equivalence hB).symm (x := ⟨b₁, hb₁⟩) (y := ⟨b₂, hb₂⟩) heq
  exact ⟨fun h ↦ hB.replRule h heq hb₁ hb₂ hrepl,
    fun h ↦ hB.replRule h heq' hb₂ hb₁ hrepl.symm⟩

/-- `Fact` (part 2): if `j₁ ≈_B j₂`, then `@_{j₁} ψ ∈ B ↔ @_{j₂} ψ ∈ B`. -/
theorem IsHintikkaBranch.atNom_iff {B : Set (Form Pred Cons Nom)} (hB : IsHintikkaBranch B)
    {j₁ j₂ : Nom} (hj₁ : j₁ ∈ BranchNoms B) (hj₂ : j₂ ∈ BranchNoms B)
    (heq : .atNom j₁ (.tenseAtom (.nom j₂)) ∈ B) (ψ : Form Pred Cons Nom) :
    .atNom j₁ ψ ∈ B ↔ .atNom j₂ ψ ∈ B := by
  have heq' : .atNom j₂ (.tenseAtom (.nom j₁)) ∈ B :=
    (approx_equivalence hB).symm (x := ⟨j₁, hj₁⟩) (y := ⟨j₂, hj₂⟩) heq
  exact ⟨fun h ↦ hB.nomRule heq h, fun h ↦ hB.nomRule heq' h⟩

private lemma IsHintikkaBranch.atNom_pred_repl {B : Set (Form Pred Cons Nom)}
    (hB : IsHintikkaBranch B) (j : Nom) {n : ℕ} (P : Pred n)
    {args₁ args₂ : Fin n → ObjAtom Cons}
    (h₁ : ∀ i, args₁ i ∈ BranchObjAtoms B) (h₂ : ∀ i, args₂ i ∈ BranchObjAtoms B)
    (heq : ∀ i, .eq (args₁ i) (args₂ i) ∈ B) :
    ∀ k : ℕ, .atNom j (.pred P args₁) ∈ B →
      .atNom j (.pred P (fun i : Fin n ↦ if (i : ℕ) < k then args₂ i else args₁ i)) ∈ B
  | 0, hmem => by simpa using hmem
  | k + 1, hmem => by
    have hk_ih := hB.atNom_pred_repl j P h₁ h₂ heq k hmem
    by_cases hk : k < n
    · let idx : Fin n := ⟨k, hk⟩
      have hrepl : Form.IsObjRepl (args₁ idx) (args₂ idx)
          (.atNom j (.pred P (fun i : Fin n ↦ if (i : ℕ) < k then args₂ i else args₁ i)))
          (.atNom j (.pred P (fun i : Fin n ↦ if (i : ℕ) < k + 1 then args₂ i else args₁ i))) := by
        refine .atAtom (.nom j) (.pred P fun i ↦ ?_)
        by_cases hi : (i : ℕ) = k
        · have hiidx : i = idx := Fin.ext hi
          subst hiidx
          simp [idx]
        · have hlt : ((i : ℕ) < k + 1) ↔ ((i : ℕ) < k) := by omega
          simp [hlt]
      exact hB.replRule hk_ih (heq idx) (h₁ idx) (h₂ idx) hrepl
    · have hfn : (fun i : Fin n ↦ if (i : ℕ) < k + 1 then args₂ i else args₁ i) =
          (fun i : Fin n ↦ if (i : ℕ) < k then args₂ i else args₁ i) := by
        funext i
        have hlt : ((i : ℕ) < k + 1) ↔ ((i : ℕ) < k) := by
          have := i.isLt
          omega
        simp [hlt]
      rw [hfn]
      exact hk_ih

lemma IsHintikkaBranch.atNom_pred_iff {B : Set (Form Pred Cons Nom)} (hB : IsHintikkaBranch B)
    {j₁ j₂ : Nom} (hj₁ : j₁ ∈ BranchNoms B) (hj₂ : j₂ ∈ BranchNoms B)
    (hej : .atNom j₁ (.tenseAtom (.nom j₂)) ∈ B)
    {n : ℕ} (P : Pred n) {args₁ args₂ : Fin n → ObjAtom Cons}
    (h₁ : ∀ i, args₁ i ∈ BranchObjAtoms B) (h₂ : ∀ i, args₂ i ∈ BranchObjAtoms B)
    (heq : ∀ i, .eq (args₁ i) (args₂ i) ∈ B) :
    .atNom j₁ (.pred P args₁) ∈ B ↔ .atNom j₂ (.pred P args₂) ∈ B := by
  have heq' : ∀ i, .eq (args₂ i) (args₁ i) ∈ B :=
    fun i ↦ (sim_equivalence hB).symm (x := ⟨args₁ i, h₁ i⟩) (y := ⟨args₂ i, h₂ i⟩) (heq i)
  have hL : .atNom j₁ (.pred P args₁) ∈ B → .atNom j₁ (.pred P args₂) ∈ B := fun hm ↦ by
    have hstep := hB.atNom_pred_repl j₁ P h₁ h₂ heq n hm
    have hfn : (fun i : Fin n ↦ if (i : ℕ) < n then args₂ i else args₁ i) = args₂ := by
      funext i; simp [i.isLt]
    rwa [hfn] at hstep
  have hR : .atNom j₁ (.pred P args₂) ∈ B → .atNom j₁ (.pred P args₁) ∈ B := fun hm ↦ by
    have hstep := hB.atNom_pred_repl j₁ P h₂ h₁ heq' n hm
    have hfn : (fun i : Fin n ↦ if (i : ℕ) < n then args₁ i else args₂ i) = args₁ := by
      funext i; simp [i.isLt]
    rwa [hfn] at hstep
  exact ⟨fun hm ↦ (hB.atNom_iff hj₁ hj₂ hej _).mp (hL hm),
    fun hm ↦ hR ((hB.atNom_iff hj₁ hj₂ hej _).mpr hm)⟩

lemma IsHintikkaBranch.atNom_future_tenseNom_iff {B : Set (Form Pred Cons Nom)}
    (hB : IsHintikkaBranch B) {j₁ j₂ k₁ k₂ : Nom}
    (hj₁ : j₁ ∈ BranchNoms B) (hj₂ : j₂ ∈ BranchNoms B)
    (hk₁ : k₁ ∈ BranchNoms B) (hk₂ : k₂ ∈ BranchNoms B)
    (hej : .atNom j₁ (.tenseAtom (.nom j₂)) ∈ B)
    (hek : .atNom k₁ (.tenseAtom (.nom k₂)) ∈ B) :
    .atNom j₁ (.future (.tenseAtom (.nom k₁))) ∈ B ↔
      .atNom j₂ (.future (.tenseAtom (.nom k₂))) ∈ B := by
  have hek' := (approx_equivalence hB).symm (x := ⟨k₁, hk₁⟩) (y := ⟨k₂, hk₂⟩) hek
  constructor
  · intro hm
    exact hB.bridge hek ((hB.atNom_iff hj₁ hj₂ hej _).mp hm)
  · intro hm
    exact (hB.atNom_iff hj₁ hj₂ hej _).mpr (hB.bridge hek' hm)

end Hintikka

end Papers.arxiv_2412_01484
