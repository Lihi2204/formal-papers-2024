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

public import Papers.arxiv_2412_01484.BranchModel
public import Papers.arxiv_2412_01484.Derivations
public import Papers.arxiv_2412_01484.Soundness
public import Papers.arxiv_2412_01484.FormulaEncoding
public import Papers.arxiv_2412_01484.FrameClassRules

import Mathlib.Basic.Countable.Basic
import Mathlib.Data.Finset.Dedup
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Nat.Pairing
import Mathlib.Data.Set.Finite.Lattice

/-!
# Completeness, Cut Admissibility, and Calculus Equivalence

This module proves semantic completeness for the repaired tableau
calculus $\mathscr{TC}'(\mathsf{FOHL}^{\mathsf{F,P}}_{\lambda,\iota})$ with `@_j ⊥ / ⊥`
(`CalculusVariant.tchflkPrimeAtBot`) over arbitrary signatures with an infinite supply of
nominals, and derives cut admissibility and equivalence with
$\mathscr{TC} + (\mathsf{cut})$ for `@_j ⊥ / ⊥`-closed tableaux.

## Main declarations

- `Papers.arxiv_2412_01484.valid_iff_valid_atNom_of_notMem`: semantic equivalence of $\varphi$
  and $@_{\bm{j}}\varphi$ when $\bm{j} \notin \mathrm{NOM}(\varphi)$.
- `completeness_tchflkPrimeAtBot`: Completeness Theorem for `tchflkPrimeAtBot` on
  `NoFreeBinders` formulas.
- `Papers.arxiv_2412_01484.closedTab_tchflkPrimeAtBot_of_unsat_signed`,
  `Papers.arxiv_2412_01484.closedTab_tchflkPrimeAtBot_imp`: branch completeness for finite
  $@_j$-signed `NoFreeBinders` branches and valid implications.
- `Papers.arxiv_2412_01484.ClosedTabWithCut`,
  `Papers.arxiv_2412_01484.cut_admissible_tchflkPrimeAtBot`,
  `Papers.arxiv_2412_01484.cut_admissible_tchflkCutAtBot`: Cut Admissibility.
- `Papers.arxiv_2412_01484.tabProof_tchflkPrimeAtBot_iff_tchflkCutAtBot`,
  `tabProof_tchflkPrimeAtBot_iff_valid`: Calculus Equivalence and soundness-and-completeness
  characterization.

## Source correspondence

- `main.tex`: Hintikka saturation and completeness.
- `main.tex`: cut admissibility and calculus equivalence.

## Formalization Notes

- As established in `Incompleteness.lean`, cut-free $\mathscr{TC}$, $\mathscr{TC}$ with
  $@_{\bm{j}}\bot/\bot$, $\mathscr{TC} + (\mathsf{cut})$ without $@_{\bm{j}}\bot/\bot$, and
  $\mathscr{TC}'$ without $@_{\bm{j}}\bot/\bot$ are all incomplete, and $(\mathsf{cut})$ is not
  admissible in cut-free $\mathscr{TC}$ or $\mathscr{TC}$ with $@_{\bm{j}}\bot/\bot$.
- Completeness, $(\mathsf{cut})$-admissibility, and full equivalence with
  $\mathscr{TC} + (\mathsf{cut})$ hold for $\mathscr{TC}'$ equipped with `@_j ⊥ / ⊥`
  (`CalculusVariant.tchflkPrimeAtBot`) on all `NoFreeBinders` formulas (`freeBVars = ∅ ∧
  freeTVars = ∅`, permitting arbitrary free `FVAR`s; tableau rules do not decompose free `BVAR`s
  or free `TVAR`s).
-/

public section

namespace Papers.arxiv_2412_01484

universe u v w u₁ u₂

/-! ### Countable Hintikka Saturation for `tchflkPrimeAtBot` -/

section HintikkaSaturation

private inductive SatTask (Pred : ℕ → Type u) (Cons : Type v) (Nom : Type w) :
    Type (max u v w)
  | negElim (j : Nom) (φ : Form Pred Cons Nom)
  | negNeg (j : Nom) (φ : Form Pred Cons Nom)
  | conj (j : Nom) (φ ψ : Form Pred Cons Nom)
  | negConj (j : Nom) (φ ψ : Form Pred Cons Nom)
  | ex (j : Nom) (x : ℕ) (φ : Form Pred Cons Nom)
  | negEx (j : Nom) (x : ℕ) (b : ObjAtom Cons) (φ : Form Pred Cons Nom)
  | future (j : Nom) (φ : Form Pred Cons Nom)
  | negFuture (j₁ j₂ : Nom) (φ : Form Pred Cons Nom)
  | past (j : Nom) (φ : Form Pred Cons Nom)
  | negPast (j₁ j₂ : Nom) (φ : Form Pred Cons Nom)
  | gl (j₁ j₂ : Nom) (φ : Form Pred Cons Nom)
  | negGl (j₁ j₂ : Nom) (φ : Form Pred Cons Nom)
  | refJ (j : Nom)
  | nomRule (j₁ j₂ : Nom) (φ : Form Pred Cons Nom)
  | bridge (j₁ j₂ j₃ : Nom)
  | down (j : Nom) (x : ℕ) (φ : Form Pred Cons Nom)
  | negDown (j : Nom) (x : ℕ) (φ : Form Pred Cons Nom)
  | eqRule (j : Nom) (b₁ b₂ : ObjAtom Cons)
  | negEq (j : Nom) (b₁ b₂ : ObjAtom Cons)
  | iota1O (j : Nom) (x y : ℕ) (ψ φ : Form Pred Cons Nom)
  | iota2OPrime (j : Nom) (x y : ℕ) (b₁ b₂ : ObjAtom Cons) (ψ φ : Form Pred Cons Nom)
  | negIotaO (j : Nom) (x y : ℕ) (b : ObjAtom Cons) (ψ φ : Form Pred Cons Nom)
  | iota1T (j : Nom) (x : ℕ) (φ : Form Pred Cons Nom)
  | iota2TPrime (j₁ j₂ : Nom) (x : ℕ) (φ : Form Pred Cons Nom)
  | negIotaT (j : Nom) (x : ℕ) (φ : Form Pred Cons Nom)
  | atIotaT (j : Nom) (x : ℕ) (φ ψ : Form Pred Cons Nom)
  | negAtIotaT (j₁ j₂ : Nom) (x : ℕ) (φ ψ : Form Pred Cons Nom)
  | lambdaRule (j : Nom) (x : ℕ) (b : ObjAtom Cons) (ψ : Form Pred Cons Nom)
  | negLambda (j : Nom) (x : ℕ) (b : ObjAtom Cons) (ψ : Form Pred Cons Nom)
  | refObj (b : ObjAtom Cons)
  | replRule (b₁ b₂ : ObjAtom Cons) (φ φ' : Form Pred Cons Nom)
  | axRule (j : Nom) (α : Form Pred Cons Nom)

private abbrev SatTaskKey (Pred : ℕ → Type u) (Cons : Type v) (Nom : Type w) :=
  Fin 32 × Option (Form Pred Cons Nom) × Option (Form Pred Cons Nom) ×
    Option (ObjAtom Cons) × Option (ObjAtom Cons) ×
    Option Nom × Option Nom × Option Nom × ℕ × ℕ

private def satTaskKey {Pred : ℕ → Type u} {Cons : Type v} {Nom : Type w} :
    SatTask Pred Cons Nom → SatTaskKey Pred Cons Nom
  | .negElim j φ => (0, some φ, none, none, none, some j, none, none, 0, 0)
  | .negNeg j φ => (1, some φ, none, none, none, some j, none, none, 0, 0)
  | .conj j φ ψ => (2, some φ, some ψ, none, none, some j, none, none, 0, 0)
  | .negConj j φ ψ => (3, some φ, some ψ, none, none, some j, none, none, 0, 0)
  | .ex j x φ => (4, some φ, none, none, none, some j, none, none, x, 0)
  | .negEx j x b φ => (5, some φ, none, some b, none, some j, none, none, x, 0)
  | .future j φ => (6, some φ, none, none, none, some j, none, none, 0, 0)
  | .negFuture j₁ j₂ φ => (7, some φ, none, none, none, some j₁, some j₂, none, 0, 0)
  | .past j φ => (8, some φ, none, none, none, some j, none, none, 0, 0)
  | .negPast j₁ j₂ φ => (9, some φ, none, none, none, some j₁, some j₂, none, 0, 0)
  | .gl j₁ j₂ φ => (10, some φ, none, none, none, some j₁, some j₂, none, 0, 0)
  | .negGl j₁ j₂ φ => (11, some φ, none, none, none, some j₁, some j₂, none, 0, 0)
  | .refJ j => (12, none, none, none, none, some j, none, none, 0, 0)
  | .nomRule j₁ j₂ φ => (13, some φ, none, none, none, some j₁, some j₂, none, 0, 0)
  | .bridge j₁ j₂ j₃ => (14, none, none, none, none, some j₁, some j₂, some j₃, 0, 0)
  | .down j x φ => (15, some φ, none, none, none, some j, none, none, x, 0)
  | .negDown j x φ => (16, some φ, none, none, none, some j, none, none, x, 0)
  | .eqRule j b₁ b₂ => (17, none, none, some b₁, some b₂, some j, none, none, 0, 0)
  | .negEq j b₁ b₂ => (18, none, none, some b₁, some b₂, some j, none, none, 0, 0)
  | .iota1O j x y ψ φ => (19, some ψ, some φ, none, none, some j, none, none, x, y)
  | .iota2OPrime j x y b₁ b₂ ψ φ => (20, some ψ, some φ, some b₁, some b₂, some j, none, none, x, y)
  | .negIotaO j x y b ψ φ => (21, some ψ, some φ, some b, none, some j, none, none, x, y)
  | .iota1T j x φ => (22, some φ, none, none, none, some j, none, none, x, 0)
  | .iota2TPrime j₁ j₂ x φ => (23, some φ, none, none, none, some j₁, some j₂, none, x, 0)
  | .negIotaT j x φ => (24, some φ, none, none, none, some j, none, none, x, 0)
  | .atIotaT j x φ ψ => (25, some φ, some ψ, none, none, some j, none, none, x, 0)
  | .negAtIotaT j₁ j₂ x φ ψ => (26, some φ, some ψ, none, none, some j₁, some j₂, none, x, 0)
  | .lambdaRule j x b ψ => (27, some ψ, none, some b, none, some j, none, none, x, 0)
  | .negLambda j x b ψ => (28, some ψ, none, some b, none, some j, none, none, x, 0)
  | .refObj b => (29, none, none, some b, none, none, none, none, 0, 0)
  | .replRule b₁ b₂ φ φ' => (30, some φ, some φ', some b₁, some b₂, none, none, none, 0, 0)
  | .axRule j α => (31, some α, none, none, none, some j, none, none, 0, 0)

private lemma satTaskKey_injective {Pred : ℕ → Type u} {Cons : Type v} {Nom : Type w} :
    Function.Injective (satTaskKey (Pred := Pred) (Cons := Cons) (Nom := Nom)) := by
  intro t₁ t₂ h
  cases t₁ <;> cases t₂ <;> simp only [satTaskKey, Prod.mk.injEq, Option.some.injEq] at h
  all_goals first
    | exact absurd (congrArg Fin.val h.1) (by decide)
    | (rcases h with ⟨_, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩; subst_vars; rfl)

private instance instCountableSatTask {Pred : ℕ → Type u} {Cons : Type v} {Nom : Type w}
    [∀ n, Countable (Pred n)] [Countable Cons] [Countable Nom] :
    Countable (SatTask Pred Cons Nom) :=
  satTaskKey_injective.countable

private noncomputable def enumSatTask {Pred : ℕ → Type u} {Cons : Type v} {Nom : Type w}
    [∀ n, Countable (Pred n)] [Countable Cons] [Countable Nom] (j₀ : Nom) :
    ℕ → SatTask Pred Cons Nom := by
  have : Nonempty (SatTask Pred Cons Nom) := ⟨.refJ j₀⟩
  exact Classical.choose (exists_surjective_nat (SatTask Pred Cons Nom))

private lemma enumSatTask_surjective {Pred : ℕ → Type u} {Cons : Type v} {Nom : Type w}
    [∀ n, Countable (Pred n)] [Countable Cons] [Countable Nom] (j₀ : Nom) :
    Function.Surjective (enumSatTask (Pred := Pred) (Cons := Cons) j₀) := by
  have : Nonempty (SatTask Pred Cons Nom) := ⟨.refJ j₀⟩
  exact Classical.choose_spec (exists_surjective_nat (SatTask Pred Cons Nom))

private def Consistent {Pred : ℕ → Type u} {Cons : Type v} {Nom : Type w}
    (Ax B : Set (Form Pred Cons Nom)) : Prop :=
  ¬ ClosedTabAx Ax .tchflkPrimeAtBot B

private lemma consistent_branch_exists {Pred : ℕ → Type u} {Cons : Type v} {Nom : Type w}
    {Ax B : Set (Form Pred Cons Nom)} {cs : List (Set (Form Pred Cons Nom))}
    (hstep : RuleStepAx Ax .tchflkPrimeAtBot B cs) (hc : Consistent Ax B) :
    ∃ C ∈ cs, Consistent Ax (B ∪ C) := by
  by_contra h
  push Not at h
  exact hc (.step B cs hstep fun C hC ↦ Classical.not_not.mp (h C hC))

private noncomputable def freshFVar {s : Set ℕ} (hs : s.Finite) : ℕ :=
  Classical.choose (Infinite.exists_notMem_finset hs.toFinset)

private lemma freshFVar_notMem {s : Set ℕ} (hs : s.Finite) : freshFVar hs ∉ s := by
  have h := Classical.choose_spec (Infinite.exists_notMem_finset hs.toFinset)
  exact fun hm ↦ h (hs.mem_toFinset.mpr hm)

private noncomputable def freshNom {Nom : Type w} [Infinite Nom] {s : Set Nom} (hs : s.Finite) :
    Nom :=
  Classical.choose (Infinite.exists_notMem_finset hs.toFinset)

private lemma freshNom_notMem {Nom : Type w} [Infinite Nom] {s : Set Nom} (hs : s.Finite) :
    freshNom hs ∉ s := by
  have h := Classical.choose_spec (Infinite.exists_notMem_finset hs.toFinset)
  exact fun hm ↦ h (hs.mem_toFinset.mpr hm)

private noncomputable def taskStep {Pred : ℕ → Type u} {Cons : Type v} {Nom : Type w}
    [Infinite Nom] (Ax : Set (Form Pred Cons Nom)) (B : Set (Form Pred Cons Nom))
    (hFinF : (BranchFVars B).Finite) (hFinN : (BranchNoms B).Finite)
    (t : SatTask Pred Cons Nom) : Option (List (Set (Form Pred Cons Nom))) := by
  classical
  exact match t with
  | .negElim j φ =>
    if .atNom j (.neg φ) ∈ B then some [{.neg (.atNom j φ)}] else none
  | .negNeg j φ =>
    if .neg (.atNom j (.neg φ)) ∈ B then some [{.atNom j φ}] else none
  | .conj j φ ψ =>
    if .atNom j (.and φ ψ) ∈ B then some [{.atNom j φ, .atNom j ψ}] else none
  | .negConj j φ ψ =>
    if .neg (.atNom j (.and φ ψ)) ∈ B then some [{.neg (.atNom j φ)}, {.neg (.atNom j ψ)}] else none
  | .ex j x φ =>
    if .atNom j (.ex x φ) ∈ B then
      let a := freshFVar hFinF
      some [{.atNom j (φ.substBVar x (.fvar a))}]
    else none
  | .negEx j x b φ =>
    if .neg (.atNom j (.ex x φ)) ∈ B ∧ b ∈ BranchObjAtoms B then
      some [{.neg (.atNom j (φ.substBVar x b))}]
    else none
  | .future j φ =>
    if .atNom j (.future φ) ∈ B then
      let i := freshNom hFinN
      some [{.atNom j (.future (.tenseAtom (.nom i))), .atNom i φ}]
    else none
  | .negFuture j₁ j₂ φ =>
    if .neg (.atNom j₁ (.future φ)) ∈ B ∧ .atNom j₁ (.future (.tenseAtom (.nom j₂))) ∈ B then
      some [{.neg (.atNom j₂ φ)}]
    else none
  | .past j φ =>
    if .atNom j (.past φ) ∈ B then
      let i := freshNom hFinN
      some [{.atNom i (.future (.tenseAtom (.nom j))), .atNom i φ}]
    else none
  | .negPast j₁ j₂ φ =>
    if .neg (.atNom j₁ (.past φ)) ∈ B ∧ .atNom j₂ (.future (.tenseAtom (.nom j₁))) ∈ B then
      some [{.neg (.atNom j₂ φ)}]
    else none
  | .gl j₁ j₂ φ =>
    if .atNom j₁ (.atNom j₂ φ) ∈ B then some [{.atNom j₂ φ}] else none
  | .negGl j₁ j₂ φ =>
    if .neg (.atNom j₁ (.atNom j₂ φ)) ∈ B then some [{.neg (.atNom j₂ φ)}] else none
  | .refJ j =>
    if j ∈ BranchNoms B then some [{.atNom j (.tenseAtom (.nom j))}] else none
  | .nomRule j₁ j₂ φ =>
    if .atNom j₁ (.tenseAtom (.nom j₂)) ∈ B ∧ .atNom j₁ φ ∈ B then
      some [{.atNom j₂ φ}]
    else none
  | .bridge j₁ j₂ j₃ =>
    if .atNom j₁ (.tenseAtom (.nom j₂)) ∈ B ∧
        .atNom j₃ (.future (.tenseAtom (.nom j₁))) ∈ B then
      some [{.atNom j₃ (.future (.tenseAtom (.nom j₂)))}]
    else none
  | .down j x φ =>
    if .atNom j (.down x φ) ∈ B then some [{.atNom j (φ.substTVar x (.nom j))}] else none
  | .negDown j x φ =>
    if .neg (.atNom j (.down x φ)) ∈ B then
      some [{.neg (.atNom j (φ.substTVar x (.nom j)))}]
    else none
  | .eqRule j b₁ b₂ =>
    if .atNom j (.eq b₁ b₂) ∈ B ∧ b₁.isFreeOrCons = true ∧ b₂.isFreeOrCons = true then
      some [{.eq b₁ b₂}]
    else none
  | .negEq j b₁ b₂ =>
    if .neg (.atNom j (.eq b₁ b₂)) ∈ B ∧ b₁.isFreeOrCons = true ∧ b₂.isFreeOrCons = true then
      some [{.neq b₁ b₂}]
    else none
  | .iota1O j x y ψ φ =>
    if .atNom j (.lambdaIota x ψ y φ) ∈ B then
      let a := freshFVar hFinF
      some [{.atNom j (φ.substBVar y (.fvar a)), .atNom j (ψ.substBVar x (.fvar a))}]
    else none
  | .iota2OPrime j x y b₁ b₂ ψ φ =>
    if .atNom j (.lambdaIota x ψ y φ) ∈ B ∧ b₁ ∈ BranchObjAtoms B ∧ b₂ ∈ BranchObjAtoms B then
      some [{.neg (.atNom j (φ.substBVar y b₁))},
        {.neg (.atNom j (φ.substBVar y b₂))}, {.eq b₁ b₂}]
    else none
  | .negIotaO j x y b ψ φ =>
    if .neg (.atNom j (.lambdaIota x ψ y φ)) ∈ B ∧ b ∈ BranchObjAtoms B then
      let a := freshFVar hFinF
      some [{.neg (.atNom j (ψ.substBVar x b))}, {.neg (.atNom j (φ.substBVar y b))},
        {.atNom j (φ.substBVar y (.fvar a)), .neq (.fvar a) b}]
    else none
  | .iota1T j x φ =>
    if .atNom j (.tenseIota x φ) ∈ B then some [{.atNom j (φ.substTVar x (.nom j))}] else none
  | .iota2TPrime j₁ j₂ x φ =>
    if .atNom j₁ (.tenseIota x φ) ∈ B ∧ j₂ ∈ BranchNoms B then
      some [{.neg (.atNom j₂ (φ.substTVar x (.nom j₂)))}, {.atNom j₁ (.tenseAtom (.nom j₂))}]
    else none
  | .negIotaT j x φ =>
    if .neg (.atNom j (.tenseIota x φ)) ∈ B then
      let i := freshNom hFinN
      some [{.neg (.atNom j (φ.substTVar x (.nom j)))},
        {.atNom i (φ.substTVar x (.nom i)), .neg (.atNom j (.tenseAtom (.nom i)))}]
    else none
  | .atIotaT j x φ ψ =>
    if .atNom j (.atIota x φ ψ) ∈ B then
      let i := freshNom hFinN
      some [{.atNom i (.tenseIota x φ), .atNom i ψ}]
    else none
  | .negAtIotaT j₁ j₂ x φ ψ =>
    if .neg (.atNom j₁ (.atIota x φ ψ)) ∈ B ∧ j₂ ∈ BranchNoms B then
      some [{.neg (.atNom j₂ (.tenseIota x φ))}, {.neg (.atNom j₂ ψ)}]
    else none
  | .lambdaRule j x b ψ =>
    if .atNom j (.lambdaAtom x ψ b) ∈ B ∧ b ∈ BranchObjAtoms B then
      some [{.atNom j (ψ.substBVar x b)}]
    else none
  | .negLambda j x b ψ =>
    if .neg (.atNom j (.lambdaAtom x ψ b)) ∈ B ∧ b ∈ BranchObjAtoms B then
      some [{.neg (.atNom j (ψ.substBVar x b))}]
    else none
  | .refObj b =>
    if b ∈ BranchObjAtoms B then some [{.eq b b}] else none
  | .replRule b₁ b₂ φ φ' =>
    if φ ∈ B ∧ .eq b₁ b₂ ∈ B ∧ b₁ ∈ BranchObjAtoms B ∧ b₂ ∈ BranchObjAtoms B ∧
        Form.IsObjRepl b₁ b₂ φ φ' then
      some [{φ'}]
    else none
  | .axRule j α =>
    if α ∈ Ax ∧ j ∈ BranchNoms B then some [{.atNom j α}] else none

private lemma taskStep_ruleStep {Pred : ℕ → Type u} {Cons : Type v} {Nom : Type w}
    [Infinite Nom] (Ax : Set (Form Pred Cons Nom)) (B : Set (Form Pred Cons Nom))
    (hFinF : (BranchFVars B).Finite) (hFinN : (BranchNoms B).Finite)
    (t : SatTask Pred Cons Nom) {cs : List (Set (Form Pred Cons Nom))}
    (h : taskStep Ax B hFinF hFinN t = some cs) :
    RuleStepAx Ax .tchflkPrimeAtBot B cs := by
  cases t with
  | negElim j φ =>
    dsimp only [taskStep] at h; split_ifs at h with hc; injection h with h; subst h
    exact .base (.negElim .tchflkPrimeAtBot B j φ hc)
  | negNeg j φ =>
    dsimp only [taskStep] at h; split_ifs at h with hc; injection h with h; subst h
    exact .base (.negNeg .tchflkPrimeAtBot B j φ hc)
  | conj j φ ψ =>
    dsimp only [taskStep] at h; split_ifs at h with hc; injection h with h; subst h
    exact .base (.conj .tchflkPrimeAtBot B j φ ψ hc)
  | negConj j φ ψ =>
    dsimp only [taskStep] at h; split_ifs at h with hc; injection h with h; subst h
    exact .base (.negConj .tchflkPrimeAtBot B j φ ψ hc)
  | ex j x φ =>
    dsimp only [taskStep] at h; split_ifs at h with hc; injection h with h; subst h
    exact .base (.ex .tchflkPrimeAtBot B j x (freshFVar hFinF) φ hc (freshFVar_notMem hFinF))
  | negEx j x b φ =>
    dsimp only [taskStep] at h; split_ifs at h with hc; injection h with h; subst h
    exact .base (.negEx .tchflkPrimeAtBot B j x b φ hc.1 hc.2)
  | future j φ =>
    dsimp only [taskStep] at h; split_ifs at h with hc; injection h with h; subst h
    exact .base (.future .tchflkPrimeAtBot B j (freshNom hFinN) φ hc (freshNom_notMem hFinN))
  | negFuture j₁ j₂ φ =>
    dsimp only [taskStep] at h; split_ifs at h with hc; injection h with h; subst h
    exact .base (.negFuture .tchflkPrimeAtBot B j₁ j₂ φ hc.1 hc.2)
  | past j φ =>
    dsimp only [taskStep] at h; split_ifs at h with hc; injection h with h; subst h
    exact .base (.past .tchflkPrimeAtBot B j (freshNom hFinN) φ hc (freshNom_notMem hFinN))
  | negPast j₁ j₂ φ =>
    dsimp only [taskStep] at h; split_ifs at h with hc; injection h with h; subst h
    exact .base (.negPast .tchflkPrimeAtBot B j₁ j₂ φ hc.1 hc.2)
  | gl j₁ j₂ φ =>
    dsimp only [taskStep] at h; split_ifs at h with hc; injection h with h; subst h
    exact .base (.gl .tchflkPrimeAtBot B j₁ j₂ φ hc)
  | negGl j₁ j₂ φ =>
    dsimp only [taskStep] at h; split_ifs at h with hc; injection h with h; subst h
    exact .base (.negGl .tchflkPrimeAtBot B j₁ j₂ φ hc)
  | refJ j =>
    dsimp only [taskStep] at h; split_ifs at h with hc; injection h with h; subst h
    exact .base (.refJ .tchflkPrimeAtBot B j hc)
  | nomRule j₁ j₂ φ =>
    dsimp only [taskStep] at h; split_ifs at h with hc; injection h with h; subst h
    exact .base (.nomRule .tchflkPrimeAtBot B j₁ j₂ φ hc.1 hc.2)
  | bridge j₁ j₂ j₃ =>
    dsimp only [taskStep] at h; split_ifs at h with hc; injection h with h; subst h
    exact .base (.bridge .tchflkPrimeAtBot B j₁ j₂ j₃ hc.1 hc.2)
  | down j x φ =>
    dsimp only [taskStep] at h; split_ifs at h with hc; injection h with h; subst h
    exact .base (.down .tchflkPrimeAtBot B j x φ hc)
  | negDown j x φ =>
    dsimp only [taskStep] at h; split_ifs at h with hc; injection h with h; subst h
    exact .base (.negDown .tchflkPrimeAtBot B j x φ hc)
  | eqRule j b₁ b₂ =>
    dsimp only [taskStep] at h; split_ifs at h with hc; injection h with h; subst h
    exact .base (.eqRule .tchflkPrimeAtBot B j b₁ b₂ hc.1 hc.2.1 hc.2.2)
  | negEq j b₁ b₂ =>
    dsimp only [taskStep] at h; split_ifs at h with hc; injection h with h; subst h
    exact .base (.negEq .tchflkPrimeAtBot B j b₁ b₂ hc.1 hc.2.1 hc.2.2)
  | iota1O j x y ψ φ =>
    dsimp only [taskStep] at h; split_ifs at h with hc; injection h with h; subst h
    exact .base (.iota1O .tchflkPrimeAtBot B j x y (freshFVar hFinF) ψ φ hc
      (freshFVar_notMem hFinF))
  | iota2OPrime j x y b₁ b₂ ψ φ =>
    dsimp only [taskStep] at h; split_ifs at h with hc; injection h with h; subst h
    exact .base (.iota2OPrime .tchflkPrimeAtBot B j x y b₁ b₂ ψ φ rfl hc.1 hc.2.1 hc.2.2)
  | negIotaO j x y b ψ φ =>
    dsimp only [taskStep] at h; split_ifs at h with hc; injection h with h; subst h
    exact .base (.negIotaO .tchflkPrimeAtBot B j x y (freshFVar hFinF) b ψ φ hc.1 hc.2
      (freshFVar_notMem hFinF))
  | iota1T j x φ =>
    dsimp only [taskStep] at h; split_ifs at h with hc; injection h with h; subst h
    exact .base (.iota1T .tchflkPrimeAtBot B j x φ hc)
  | iota2TPrime j₁ j₂ x φ =>
    dsimp only [taskStep] at h; split_ifs at h with hc; injection h with h; subst h
    exact .base (.iota2TPrime .tchflkPrimeAtBot B j₁ j₂ x φ rfl hc.1 hc.2)
  | negIotaT j x φ =>
    dsimp only [taskStep] at h; split_ifs at h with hc; injection h with h; subst h
    exact .base (.negIotaT .tchflkPrimeAtBot B j (freshNom hFinN) x φ hc (freshNom_notMem hFinN))
  | atIotaT j x φ ψ =>
    dsimp only [taskStep] at h; split_ifs at h with hc; injection h with h; subst h
    exact .base (.atIotaT .tchflkPrimeAtBot B j (freshNom hFinN) x φ ψ hc (freshNom_notMem hFinN))
  | negAtIotaT j₁ j₂ x φ ψ =>
    dsimp only [taskStep] at h; split_ifs at h with hc; injection h with h; subst h
    exact .base (.negAtIotaT .tchflkPrimeAtBot B j₁ j₂ x φ ψ hc.1 hc.2)
  | lambdaRule j x b ψ =>
    dsimp only [taskStep] at h; split_ifs at h with hc; injection h with h; subst h
    exact .base (.lambdaRule .tchflkPrimeAtBot B j x b ψ hc.1 hc.2)
  | negLambda j x b ψ =>
    dsimp only [taskStep] at h; split_ifs at h with hc; injection h with h; subst h
    exact .base (.negLambda .tchflkPrimeAtBot B j x b ψ hc.1 hc.2)
  | refObj b =>
    dsimp only [taskStep] at h; split_ifs at h with hc; injection h with h; subst h
    exact .base (.refObj .tchflkPrimeAtBot B b hc)
  | replRule b₁ b₂ φ φ' =>
    dsimp only [taskStep] at h; split_ifs at h with hc; injection h with h; subst h
    exact .base (.replRule .tchflkPrimeAtBot B b₁ b₂ φ φ'
      hc.1 hc.2.1 hc.2.2.1 hc.2.2.2.1 hc.2.2.2.2)
  | axRule j α =>
    dsimp only [taskStep] at h; split_ifs at h with hc; injection h with h; subst h
    exact .axRule .tchflkPrimeAtBot B α j hc.1 hc.2

private structure ChainState {Pred : ℕ → Type u} {Cons : Type v} {Nom : Type w}
    (Ax : Set (Form Pred Cons Nom)) where
  B : Set (Form Pred Cons Nom)
  fin : B.Finite
  cons : Consistent Ax B

private noncomputable def nextChainState {Pred : ℕ → Type u} {Cons : Type v} {Nom : Type w}
    [Infinite Nom] {Ax : Set (Form Pred Cons Nom)}
    (st : ChainState Ax) (t : SatTask Pred Cons Nom) : ChainState Ax := by
  classical
  have hFinF : (BranchFVars st.B).Finite := finite_branchFVars_of_finite st.fin
  have hFinN : (BranchNoms st.B).Finite := finite_branchNoms_of_finite st.fin
  exact match h : taskStep Ax st.B hFinF hFinN t with
  | none => st
  | some cs =>
    have hstep := taskStep_ruleStep Ax st.B hFinF hFinN t h
    have hex := consistent_branch_exists hstep st.cons
    let C := Classical.choose hex
    have hC := Classical.choose_spec hex
    { B := st.B ∪ C
      fin := st.fin.union (ruleStepAx_finite_conclusions hstep C hC.1)
      cons := hC.2 }

private lemma subset_nextChainState {Pred : ℕ → Type u} {Cons : Type v} {Nom : Type w}
    [Infinite Nom] {Ax : Set (Form Pred Cons Nom)}
    (st : ChainState Ax) (t : SatTask Pred Cons Nom) :
    st.B ⊆ (nextChainState st t).B := by
  dsimp only [nextChainState]
  split
  · exact Set.Subset.rfl
  · exact Set.subset_union_left

private lemma nextChainState_fired {Pred : ℕ → Type u} {Cons : Type v} {Nom : Type w}
    [Infinite Nom] {Ax : Set (Form Pred Cons Nom)}
    (st : ChainState Ax) (t : SatTask Pred Cons Nom)
    {cs : List (Set (Form Pred Cons Nom))}
    (h : taskStep Ax st.B (finite_branchFVars_of_finite st.fin)
      (finite_branchNoms_of_finite st.fin) t = some cs) :
    ∃ C ∈ cs, C ⊆ (nextChainState st t).B := by
  dsimp only [nextChainState]
  split
  · rename_i heq
    rw [h] at heq
    cases heq
  · rename_i cs' heq
    rw [h] at heq
    injection heq with heq'
    subst heq'
    have hstep := taskStep_ruleStep Ax st.B (finite_branchFVars_of_finite st.fin)
      (finite_branchNoms_of_finite st.fin) t h
    have hex := consistent_branch_exists hstep st.cons
    exact ⟨Classical.choose hex, (Classical.choose_spec hex).1, Set.subset_union_right⟩

private noncomputable def satChain {Pred : ℕ → Type u} {Cons : Type v} {Nom : Type w}
    [∀ n, Countable (Pred n)] [Countable Cons] [Countable Nom] [Infinite Nom]
    {Ax : Set (Form Pred Cons Nom)} (st₀ : ChainState Ax) (j₀ : Nom) :
    ℕ → ChainState Ax
  | 0 => st₀
  | n + 1 => nextChainState (satChain st₀ j₀ n) (enumSatTask j₀ (Nat.unpair n).1)

private lemma satChain_mono {Pred : ℕ → Type u} {Cons : Type v} {Nom : Type w}
    [∀ n, Countable (Pred n)] [Countable Cons] [Countable Nom] [Infinite Nom]
    {Ax : Set (Form Pred Cons Nom)} (st₀ : ChainState Ax) (j₀ : Nom)
    {m n : ℕ} (hmn : m ≤ n) :
    (satChain st₀ j₀ m).B ⊆ (satChain st₀ j₀ n).B := by
  induction n with
  | zero =>
    have hm : m = 0 := Nat.le_zero.mp hmn
    subst hm; exact Set.Subset.rfl
  | succ n ih =>
    rcases Nat.le_succ_iff.mp hmn with hle | rfl
    · exact (ih hle).trans (subset_nextChainState _ _)
    · exact Set.Subset.rfl

private noncomputable def limitBranch {Pred : ℕ → Type u} {Cons : Type v} {Nom : Type w}
    [∀ n, Countable (Pred n)] [Countable Cons] [Countable Nom] [Infinite Nom]
    {Ax : Set (Form Pred Cons Nom)} (st₀ : ChainState Ax) (j₀ : Nom) :
    Set (Form Pred Cons Nom) :=
  ⋃ n : ℕ, (satChain st₀ j₀ n).B

private lemma stage_of_mem_limit {Pred : ℕ → Type u} {Cons : Type v} {Nom : Type w}
    [∀ n, Countable (Pred n)] [Countable Cons] [Countable Nom] [Infinite Nom]
    {Ax : Set (Form Pred Cons Nom)} {st₀ : ChainState Ax} {j₀ : Nom}
    {φ : Form Pred Cons Nom}
    (h : φ ∈ limitBranch st₀ j₀) : ∃ n : ℕ, φ ∈ (satChain st₀ j₀ n).B :=
  Set.mem_iUnion.mp h

private lemma stage_of_nom_limit {Pred : ℕ → Type u} {Cons : Type v} {Nom : Type w}
    [∀ n, Countable (Pred n)] [Countable Cons] [Countable Nom] [Infinite Nom]
    {Ax : Set (Form Pred Cons Nom)} {st₀ : ChainState Ax} {j₀ j : Nom}
    (h : j ∈ BranchNoms (limitBranch st₀ j₀)) :
    ∃ n : ℕ, j ∈ BranchNoms (satChain st₀ j₀ n).B := by
  rcases mem_branchNoms_iff.mp h with ⟨φ, hφ, hj⟩
  rcases stage_of_mem_limit hφ with ⟨n, hn⟩
  exact ⟨n, mem_branchNoms_iff.mpr ⟨φ, hn, hj⟩⟩

private lemma stage_of_obj_limit {Pred : ℕ → Type u} {Cons : Type v} {Nom : Type w}
    [∀ n, Countable (Pred n)] [Countable Cons] [Countable Nom] [Infinite Nom]
    {Ax : Set (Form Pred Cons Nom)} {st₀ : ChainState Ax} {j₀ : Nom}
    {b : ObjAtom Cons}
    (h : b ∈ BranchObjAtoms (limitBranch st₀ j₀)) :
    ∃ n : ℕ, b ∈ BranchObjAtoms (satChain st₀ j₀ n).B := by
  rw [mem_branchObjAtoms_iff] at h
  rcases h with ⟨a, rfl, ha⟩ | ⟨c, rfl, hc⟩
  · rcases mem_branchFVars_iff.mp ha with ⟨φ, hφ, haφ⟩
    rcases stage_of_mem_limit hφ with ⟨n, hn⟩
    exact ⟨n, mem_branchObjAtoms_fvar.mpr (mem_branchFVars_iff.mpr ⟨φ, hn, haφ⟩)⟩
  · rcases mem_branchCons_iff.mp hc with ⟨φ, hφ, hcφ⟩
    rcases stage_of_mem_limit hφ with ⟨n, hn⟩
    exact ⟨n, mem_branchObjAtoms_cons.mpr (mem_branchCons_iff.mpr ⟨φ, hn, hcφ⟩)⟩

private lemma right_le_nat_pair (a b : ℕ) : b ≤ Nat.pair a b := by
  simp only [Nat.pair]
  split_ifs with h
  · have hb : 1 ≤ b := Nat.lt_of_le_of_lt (Nat.zero_le a) h
    have hb2 : b ≤ b * b := Nat.le_mul_self b
    exact hb2.trans (Nat.le_add_right _ _)
  · exact Nat.le_add_left b (a * a + a)

private lemma task_fired_in_limit {Pred : ℕ → Type u} {Cons : Type v} {Nom : Type w}
    [∀ n, Countable (Pred n)] [Countable Cons] [Countable Nom] [Infinite Nom]
    {Ax : Set (Form Pred Cons Nom)} (st₀ : ChainState Ax) (j₀ : Nom)
    (t : SatTask Pred Cons Nom) (m : ℕ)
    {cs : List (Set (Form Pred Cons Nom))}
    (h : ∀ n ≥ m, taskStep Ax (satChain st₀ j₀ n).B
      (finite_branchFVars_of_finite (satChain st₀ j₀ n).fin)
      (finite_branchNoms_of_finite (satChain st₀ j₀ n).fin) t = some cs) :
    ∃ C ∈ cs, C ⊆ limitBranch st₀ j₀ := by
  rcases enumSatTask_surjective (Pred := Pred) (Cons := Cons) j₀ t with ⟨k, hk⟩
  let n := Nat.pair k m
  have hmn : m ≤ n := right_le_nat_pair k m
  have htask : enumSatTask j₀ (Nat.unpair n).1 = t := by
    rw [Nat.unpair_pair, hk]
  have hfire := h n hmn
  rw [← htask] at hfire
  rcases nextChainState_fired (satChain st₀ j₀ n) (enumSatTask j₀ (Nat.unpair n).1) hfire with
    ⟨C, hC, hsub⟩
  refine ⟨C, hC, hsub.trans ?_⟩
  exact Set.subset_iUnion (fun i ↦ (satChain st₀ j₀ i).B) (n + 1)

private lemma limitBranch_isHintikka {Pred : ℕ → Type u} {Cons : Type v} {Nom : Type w}
    [∀ n, Countable (Pred n)] [Countable Cons] [Countable Nom] [Infinite Nom]
    {Ax : Set (Form Pred Cons Nom)} (st₀ : ChainState Ax) (j₀ : Nom)
    (hneN : (BranchNoms st₀.B).Nonempty) (hneO : (BranchObjAtoms st₀.B).Nonempty) :
    IsHintikkaBranch (limitBranch st₀ j₀) := by
  have hsub0 : st₀.B ⊆ limitBranch st₀ j₀ :=
    Set.subset_iUnion (fun i ↦ (satChain st₀ j₀ i).B) 0
  refine
    { bot_not_mem := fun hbot ↦ ?_
      close_open := fun φ h1 h2 ↦ ?_
      closeAt_open := fun j h1 ↦ ?_
      nonemptyNoms := hneN.mono (branchNoms_mono hsub0)
      nonemptyObjAtoms := hneO.mono (branchObjAtoms_mono hsub0)
      negElim := fun {j φ} h1 ↦ ?_
      negNeg := fun {j φ} h1 ↦ ?_
      conj := fun {j φ ψ} h1 ↦ ?_
      negConj := fun {j φ ψ} h1 ↦ ?_
      ex := fun {j x φ} h1 ↦ ?_
      negEx := fun {j x φ} h1 b hb ↦ ?_
      future := fun {j φ} h1 ↦ ?_
      negFuture := fun {j₁ j₂ φ} h1 h2 ↦ ?_
      past := fun {j φ} h1 ↦ ?_
      negPast := fun {j₁ j₂ φ} h1 h2 ↦ ?_
      gl := fun {j₁ j₂ φ} h1 ↦ ?_
      negGl := fun {j₁ j₂ φ} h1 ↦ ?_
      refJ := fun {j} hj ↦ ?_
      nomRule := fun {j₁ j₂ φ} h1 h2 ↦ ?_
      bridge := fun {j₁ j₂ j₃} h1 h2 ↦ ?_
      down := fun {j x φ} h1 ↦ ?_
      negDown := fun {j x φ} h1 ↦ ?_
      eqRule := fun {j b₁ b₂} h1 hb₁ hb₂ ↦ ?_
      negEq := fun {j b₁ b₂} h1 hb₁ hb₂ ↦ ?_
      iota1O := fun {j x y ψ φ} h1 ↦ ?_
      iota2OPrime := fun {j x y ψ φ} h1 b₁ hb₁ b₂ hb₂ ↦ ?_
      negIotaO := fun {j x y ψ φ} h1 b hb ↦ ?_
      iota1T := fun {j x φ} h1 ↦ ?_
      iota2TPrime := fun {j₁ x φ} h1 j₂ hj₂ ↦ ?_
      negIotaT := fun {j x φ} h1 ↦ ?_
      atIotaT := fun {j x φ ψ} h1 ↦ ?_
      negAtIotaT := fun {j₁ x φ ψ} h1 j₂ hj₂ ↦ ?_
      lambdaRule := fun {j x b ψ} h1 hb ↦ ?_
      negLambda := fun {j x b ψ} h1 hb ↦ ?_
      refObj := fun {b} hb ↦ ?_
      replRule := fun {b₁ b₂ φ φ'} h1 h2 hb₁ hb₂ hrepl ↦ ?_ }
  · rcases stage_of_mem_limit hbot with ⟨n, hn⟩
    exact (satChain st₀ j₀ n).cons (.closed _ hn)
  · rcases stage_of_mem_limit h1 with ⟨n₁, hn₁⟩
    rcases stage_of_mem_limit h2 with ⟨n₂, hn₂⟩
    let n := max n₁ n₂
    have hn₁' := satChain_mono st₀ j₀ (Nat.le_max_left n₁ n₂) hn₁
    have hn₂' := satChain_mono st₀ j₀ (Nat.le_max_right n₁ n₂) hn₂
    exact (satChain st₀ j₀ n).cons (.step _ _ (.base (.close .tchflkPrimeAtBot _ φ hn₁' hn₂'))
      fun C hC ↦ by rw [List.mem_singleton] at hC; subst hC; exact .closed _ (by simp))
  · rcases stage_of_mem_limit h1 with ⟨n, hn⟩
    exact (satChain st₀ j₀ n).cons (.step _ _ (.base (.closeAt .tchflkPrimeAtBot _ j rfl hn))
      fun C hC ↦ by rw [List.mem_singleton] at hC; subst hC; exact .closed _ (by simp))
  · rcases stage_of_mem_limit h1 with ⟨m, hm⟩
    rcases task_fired_in_limit st₀ j₀ (.negElim j φ) m (fun n hmn ↦ by
      simp [taskStep, satChain_mono st₀ j₀ hmn hm]; rfl) with ⟨C, hC, hsub⟩
    rw [List.mem_singleton] at hC; subst hC
    exact hsub rfl
  · rcases stage_of_mem_limit h1 with ⟨m, hm⟩
    rcases task_fired_in_limit st₀ j₀ (.negNeg j φ) m (fun n hmn ↦ by
      simp [taskStep, satChain_mono st₀ j₀ hmn hm]; rfl) with ⟨C, hC, hsub⟩
    rw [List.mem_singleton] at hC; subst hC
    exact hsub rfl
  · rcases stage_of_mem_limit h1 with ⟨m, hm⟩
    rcases task_fired_in_limit st₀ j₀ (.conj j φ ψ) m (fun n hmn ↦ by
      simp [taskStep, satChain_mono st₀ j₀ hmn hm]; rfl) with ⟨C, hC, hsub⟩
    rw [List.mem_singleton] at hC; subst hC
    exact ⟨hsub (by simp), hsub (by simp)⟩
  · rcases stage_of_mem_limit h1 with ⟨m, hm⟩
    rcases task_fired_in_limit st₀ j₀ (.negConj j φ ψ) m (fun n hmn ↦ by
      simp [taskStep, satChain_mono st₀ j₀ hmn hm]; rfl) with ⟨C, hC, hsub⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hC
    rcases hC with rfl | rfl
    · exact .inl (hsub rfl)
    · exact .inr (hsub rfl)
  · rcases stage_of_mem_limit h1 with ⟨m, hm⟩
    rcases enumSatTask_surjective (Pred := Pred) (Cons := Cons) j₀ (.ex j x φ) with ⟨k, hk⟩
    let n := Nat.pair k m
    have hmn : m ≤ n := right_le_nat_pair k m
    have htask : enumSatTask j₀ (Nat.unpair n).1 = .ex j x φ := by rw [Nat.unpair_pair, hk]
    let a := freshFVar (finite_branchFVars_of_finite (satChain st₀ j₀ n).fin)
    have hfire : taskStep Ax (satChain st₀ j₀ n).B
        (finite_branchFVars_of_finite (satChain st₀ j₀ n).fin)
        (finite_branchNoms_of_finite (satChain st₀ j₀ n).fin)
        (enumSatTask j₀ (Nat.unpair n).1) =
        some [{.atNom j (φ.substBVar x (.fvar a))}] := by
      rw [htask]; simp [taskStep, satChain_mono st₀ j₀ hmn hm, a]
    rcases nextChainState_fired (satChain st₀ j₀ n) _ hfire with ⟨C, hC, hsub⟩
    rw [List.mem_singleton] at hC; subst hC
    exact ⟨_, Set.subset_iUnion (fun i ↦ (satChain st₀ j₀ i).B) (n + 1) (hsub rfl)⟩
  · rcases stage_of_mem_limit h1 with ⟨m₁, hm₁⟩
    rcases stage_of_obj_limit hb with ⟨m₂, hm₂⟩
    let m := max m₁ m₂
    rcases task_fired_in_limit st₀ j₀ (.negEx j x b φ) m (fun n hmn ↦ by
      simp [taskStep, satChain_mono st₀ j₀ ((Nat.le_max_left m₁ m₂).trans hmn) hm₁,
        branchObjAtoms_mono (satChain_mono st₀ j₀ ((Nat.le_max_right m₁ m₂).trans hmn)) hm₂]
      rfl) with ⟨C, hC, hsub⟩
    rw [List.mem_singleton] at hC; subst hC
    exact hsub rfl
  · rcases stage_of_mem_limit h1 with ⟨m, hm⟩
    rcases enumSatTask_surjective (Pred := Pred) (Cons := Cons) j₀ (.future j φ) with ⟨k, hk⟩
    let n := Nat.pair k m
    have hmn : m ≤ n := right_le_nat_pair k m
    have htask : enumSatTask j₀ (Nat.unpair n).1 = .future j φ := by rw [Nat.unpair_pair, hk]
    let i := freshNom (finite_branchNoms_of_finite (satChain st₀ j₀ n).fin)
    have hfire : taskStep Ax (satChain st₀ j₀ n).B
        (finite_branchFVars_of_finite (satChain st₀ j₀ n).fin)
        (finite_branchNoms_of_finite (satChain st₀ j₀ n).fin)
        (enumSatTask j₀ (Nat.unpair n).1) =
        some [{.atNom j (.future (.tenseAtom (.nom i))), .atNom i φ}] := by
      rw [htask]; simp [taskStep, satChain_mono st₀ j₀ hmn hm, i]
    rcases nextChainState_fired (satChain st₀ j₀ n) _ hfire with ⟨C, hC, hsub⟩
    rw [List.mem_singleton] at hC; subst hC
    have hsub' := hsub.trans (Set.subset_iUnion (fun l ↦ (satChain st₀ j₀ l).B) (n + 1))
    exact ⟨i, hsub' (by simp), hsub' (by simp)⟩
  · rcases stage_of_mem_limit h1 with ⟨m₁, hm₁⟩
    rcases stage_of_mem_limit h2 with ⟨m₂, hm₂⟩
    let m := max m₁ m₂
    rcases task_fired_in_limit st₀ j₀ (.negFuture j₁ j₂ φ) m (fun n hmn ↦ by
      simp [taskStep, satChain_mono st₀ j₀ ((Nat.le_max_left m₁ m₂).trans hmn) hm₁,
        satChain_mono st₀ j₀ ((Nat.le_max_right m₁ m₂).trans hmn) hm₂]; rfl) with ⟨C, hC, hsub⟩
    rw [List.mem_singleton] at hC; subst hC
    exact hsub rfl
  · rcases stage_of_mem_limit h1 with ⟨m, hm⟩
    rcases enumSatTask_surjective (Pred := Pred) (Cons := Cons) j₀ (.past j φ) with ⟨k, hk⟩
    let n := Nat.pair k m
    have hmn : m ≤ n := right_le_nat_pair k m
    have htask : enumSatTask j₀ (Nat.unpair n).1 = .past j φ := by rw [Nat.unpair_pair, hk]
    let i := freshNom (finite_branchNoms_of_finite (satChain st₀ j₀ n).fin)
    have hfire : taskStep Ax (satChain st₀ j₀ n).B
        (finite_branchFVars_of_finite (satChain st₀ j₀ n).fin)
        (finite_branchNoms_of_finite (satChain st₀ j₀ n).fin)
        (enumSatTask j₀ (Nat.unpair n).1) =
        some [{.atNom i (.future (.tenseAtom (.nom j))), .atNom i φ}] := by
      rw [htask]; simp [taskStep, satChain_mono st₀ j₀ hmn hm, i]
    rcases nextChainState_fired (satChain st₀ j₀ n) _ hfire with ⟨C, hC, hsub⟩
    rw [List.mem_singleton] at hC; subst hC
    have hsub' := hsub.trans (Set.subset_iUnion (fun l ↦ (satChain st₀ j₀ l).B) (n + 1))
    exact ⟨i, hsub' (by simp), hsub' (by simp)⟩
  · rcases stage_of_mem_limit h1 with ⟨m₁, hm₁⟩
    rcases stage_of_mem_limit h2 with ⟨m₂, hm₂⟩
    let m := max m₁ m₂
    rcases task_fired_in_limit st₀ j₀ (.negPast j₁ j₂ φ) m (fun n hmn ↦ by
      simp [taskStep, satChain_mono st₀ j₀ ((Nat.le_max_left m₁ m₂).trans hmn) hm₁,
        satChain_mono st₀ j₀ ((Nat.le_max_right m₁ m₂).trans hmn) hm₂]; rfl) with ⟨C, hC, hsub⟩
    rw [List.mem_singleton] at hC; subst hC
    exact hsub rfl
  · rcases stage_of_mem_limit h1 with ⟨m, hm⟩
    rcases task_fired_in_limit st₀ j₀ (.gl j₁ j₂ φ) m (fun n hmn ↦ by
      simp [taskStep, satChain_mono st₀ j₀ hmn hm]; rfl) with ⟨C, hC, hsub⟩
    rw [List.mem_singleton] at hC; subst hC
    exact hsub rfl
  · rcases stage_of_mem_limit h1 with ⟨m, hm⟩
    rcases task_fired_in_limit st₀ j₀ (.negGl j₁ j₂ φ) m (fun n hmn ↦ by
      simp [taskStep, satChain_mono st₀ j₀ hmn hm]; rfl) with ⟨C, hC, hsub⟩
    rw [List.mem_singleton] at hC; subst hC
    exact hsub rfl
  · rcases stage_of_nom_limit hj with ⟨m, hm⟩
    rcases task_fired_in_limit st₀ j₀ (.refJ j) m (fun n hmn ↦ by
      simp [taskStep, branchNoms_mono (satChain_mono st₀ j₀ hmn) hm]; rfl)
      with ⟨C, hC, hsub⟩
    rw [List.mem_singleton] at hC; subst hC
    exact hsub rfl
  · rcases stage_of_mem_limit h1 with ⟨m₁, hm₁⟩
    rcases stage_of_mem_limit h2 with ⟨m₂, hm₂⟩
    let m := max m₁ m₂
    rcases task_fired_in_limit st₀ j₀ (.nomRule j₁ j₂ φ) m (fun n hmn ↦ by
      simp [taskStep, satChain_mono st₀ j₀ ((Nat.le_max_left m₁ m₂).trans hmn) hm₁,
        satChain_mono st₀ j₀ ((Nat.le_max_right m₁ m₂).trans hmn) hm₂]; rfl) with ⟨C, hC, hsub⟩
    rw [List.mem_singleton] at hC; subst hC
    exact hsub rfl
  · rcases stage_of_mem_limit h1 with ⟨m₁, hm₁⟩
    rcases stage_of_mem_limit h2 with ⟨m₂, hm₂⟩
    let m := max m₁ m₂
    rcases task_fired_in_limit st₀ j₀ (.bridge j₁ j₂ j₃) m (fun n hmn ↦ by
      simp [taskStep, satChain_mono st₀ j₀ ((Nat.le_max_left m₁ m₂).trans hmn) hm₁,
        satChain_mono st₀ j₀ ((Nat.le_max_right m₁ m₂).trans hmn) hm₂]; rfl) with ⟨C, hC, hsub⟩
    rw [List.mem_singleton] at hC; subst hC
    exact hsub rfl
  · rcases stage_of_mem_limit h1 with ⟨m, hm⟩
    rcases task_fired_in_limit st₀ j₀ (.down j x φ) m (fun n hmn ↦ by
      simp [taskStep, satChain_mono st₀ j₀ hmn hm]; rfl) with ⟨C, hC, hsub⟩
    rw [List.mem_singleton] at hC; subst hC
    exact hsub rfl
  · rcases stage_of_mem_limit h1 with ⟨m, hm⟩
    rcases task_fired_in_limit st₀ j₀ (.negDown j x φ) m (fun n hmn ↦ by
      simp [taskStep, satChain_mono st₀ j₀ hmn hm]; rfl) with ⟨C, hC, hsub⟩
    rw [List.mem_singleton] at hC; subst hC
    exact hsub rfl
  · rcases stage_of_mem_limit h1 with ⟨m, hm⟩
    rcases task_fired_in_limit st₀ j₀ (.eqRule j b₁ b₂) m (fun n hmn ↦ by
      simp [taskStep, satChain_mono st₀ j₀ hmn hm, hb₁, hb₂]; rfl)
      with ⟨C, hC, hsub⟩
    rw [List.mem_singleton] at hC; subst hC
    exact hsub rfl
  · rcases stage_of_mem_limit h1 with ⟨m, hm⟩
    rcases task_fired_in_limit st₀ j₀ (.negEq j b₁ b₂) m (fun n hmn ↦ by
      simp [taskStep, satChain_mono st₀ j₀ hmn hm, hb₁, hb₂]; rfl)
      with ⟨C, hC, hsub⟩
    rw [List.mem_singleton] at hC; subst hC
    exact hsub rfl
  · rcases stage_of_mem_limit h1 with ⟨m, hm⟩
    rcases enumSatTask_surjective (Pred := Pred) (Cons := Cons) j₀ (.iota1O j x y ψ φ)
      with ⟨k, hk⟩
    let n := Nat.pair k m
    have hmn : m ≤ n := right_le_nat_pair k m
    have htask : enumSatTask j₀ (Nat.unpair n).1 = .iota1O j x y ψ φ := by rw [Nat.unpair_pair, hk]
    let a := freshFVar (finite_branchFVars_of_finite (satChain st₀ j₀ n).fin)
    have hfire : taskStep Ax (satChain st₀ j₀ n).B
        (finite_branchFVars_of_finite (satChain st₀ j₀ n).fin)
        (finite_branchNoms_of_finite (satChain st₀ j₀ n).fin)
        (enumSatTask j₀ (Nat.unpair n).1) =
        some [{.atNom j (φ.substBVar y (.fvar a)), .atNom j (ψ.substBVar x (.fvar a))}] := by
      rw [htask]; simp [taskStep, satChain_mono st₀ j₀ hmn hm, a]
    rcases nextChainState_fired (satChain st₀ j₀ n) _ hfire with ⟨C, hC, hsub⟩
    rw [List.mem_singleton] at hC; subst hC
    have hsub' := hsub.trans (Set.subset_iUnion (fun l ↦ (satChain st₀ j₀ l).B) (n + 1))
    exact ⟨a, hsub' (by simp), hsub' (by simp)⟩
  · rcases stage_of_mem_limit h1 with ⟨m₁, hm₁⟩
    rcases stage_of_obj_limit hb₁ with ⟨m₂, hm₂⟩
    rcases stage_of_obj_limit hb₂ with ⟨m₃, hm₃⟩
    let m := max m₁ (max m₂ m₃)
    rcases task_fired_in_limit st₀ j₀ (.iota2OPrime j x y b₁ b₂ ψ φ) m (fun n hmn ↦ by
      simp [taskStep, satChain_mono st₀ j₀ ((Nat.le_max_left _ _).trans hmn) hm₁,
        branchObjAtoms_mono (satChain_mono st₀ j₀
          (((Nat.le_max_left _ _).trans (Nat.le_max_right _ _)).trans hmn)) hm₂,
        branchObjAtoms_mono (satChain_mono st₀ j₀
          (((Nat.le_max_right _ _).trans (Nat.le_max_right _ _)).trans hmn)) hm₃]
      rfl) with ⟨C, hC, hsub⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hC
    rcases hC with rfl | rfl | rfl
    · exact .inl (hsub rfl)
    · exact .inr (.inl (hsub rfl))
    · exact .inr (.inr (hsub rfl))
  · rcases stage_of_mem_limit h1 with ⟨m₁, hm₁⟩
    rcases stage_of_obj_limit hb with ⟨m₂, hm₂⟩
    let m := max m₁ m₂
    rcases enumSatTask_surjective (Pred := Pred) (Cons := Cons) j₀ (.negIotaO j x y b ψ φ)
      with ⟨k, hk⟩
    let n := Nat.pair k m
    have hmn : m ≤ n := right_le_nat_pair k m
    have htask : enumSatTask j₀ (Nat.unpair n).1 = .negIotaO j x y b ψ φ := by
      rw [Nat.unpair_pair, hk]
    let a := freshFVar (finite_branchFVars_of_finite (satChain st₀ j₀ n).fin)
    have hfire : taskStep Ax (satChain st₀ j₀ n).B
        (finite_branchFVars_of_finite (satChain st₀ j₀ n).fin)
        (finite_branchNoms_of_finite (satChain st₀ j₀ n).fin)
        (enumSatTask j₀ (Nat.unpair n).1) =
        some [{.neg (.atNom j (ψ.substBVar x b))}, {.neg (.atNom j (φ.substBVar y b))},
          {.atNom j (φ.substBVar y (.fvar a)), .neq (.fvar a) b}] := by
      rw [htask]
      simp [taskStep, satChain_mono st₀ j₀ ((Nat.le_max_left m₁ m₂).trans hmn) hm₁,
        branchObjAtoms_mono (satChain_mono st₀ j₀ ((Nat.le_max_right m₁ m₂).trans hmn)) hm₂, a]
    rcases nextChainState_fired (satChain st₀ j₀ n) _ hfire with ⟨C, hC, hsub⟩
    have hsub' := hsub.trans (Set.subset_iUnion (fun l ↦ (satChain st₀ j₀ l).B) (n + 1))
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hC
    rcases hC with rfl | rfl | rfl
    · exact .inl (hsub' rfl)
    · exact .inr (.inl (hsub' rfl))
    · exact .inr (.inr ⟨a, hsub' (by simp), hsub' (by simp)⟩)
  · rcases stage_of_mem_limit h1 with ⟨m, hm⟩
    rcases task_fired_in_limit st₀ j₀ (.iota1T j x φ) m (fun n hmn ↦ by
      simp [taskStep, satChain_mono st₀ j₀ hmn hm]; rfl) with ⟨C, hC, hsub⟩
    rw [List.mem_singleton] at hC; subst hC
    exact hsub rfl
  · rcases stage_of_mem_limit h1 with ⟨m₁, hm₁⟩
    rcases stage_of_nom_limit hj₂ with ⟨m₂, hm₂⟩
    let m := max m₁ m₂
    rcases task_fired_in_limit st₀ j₀ (.iota2TPrime j₁ j₂ x φ) m (fun n hmn ↦ by
      simp [taskStep, satChain_mono st₀ j₀ ((Nat.le_max_left m₁ m₂).trans hmn) hm₁,
        branchNoms_mono (satChain_mono st₀ j₀ ((Nat.le_max_right m₁ m₂).trans hmn)) hm₂]
      rfl) with ⟨C, hC, hsub⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hC
    rcases hC with rfl | rfl
    · exact .inl (hsub rfl)
    · exact .inr (hsub rfl)
  · rcases stage_of_mem_limit h1 with ⟨m, hm⟩
    rcases enumSatTask_surjective (Pred := Pred) (Cons := Cons) j₀ (.negIotaT j x φ)
      with ⟨k, hk⟩
    let n := Nat.pair k m
    have hmn : m ≤ n := right_le_nat_pair k m
    have htask : enumSatTask j₀ (Nat.unpair n).1 = .negIotaT j x φ := by
      rw [Nat.unpair_pair, hk]
    let i := freshNom (finite_branchNoms_of_finite (satChain st₀ j₀ n).fin)
    have hfire : taskStep Ax (satChain st₀ j₀ n).B
        (finite_branchFVars_of_finite (satChain st₀ j₀ n).fin)
        (finite_branchNoms_of_finite (satChain st₀ j₀ n).fin)
        (enumSatTask j₀ (Nat.unpair n).1) =
        some [{.neg (.atNom j (φ.substTVar x (.nom j)))},
          {.atNom i (φ.substTVar x (.nom i)), .neg (.atNom j (.tenseAtom (.nom i)))}] := by
      rw [htask]; simp [taskStep, satChain_mono st₀ j₀ hmn hm, i]
    rcases nextChainState_fired (satChain st₀ j₀ n) _ hfire with ⟨C, hC, hsub⟩
    have hsub' := hsub.trans (Set.subset_iUnion (fun l ↦ (satChain st₀ j₀ l).B) (n + 1))
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hC
    rcases hC with rfl | rfl
    · exact .inl (hsub' rfl)
    · exact .inr ⟨i, hsub' (by simp), hsub' (by simp)⟩
  · rcases stage_of_mem_limit h1 with ⟨m, hm⟩
    rcases enumSatTask_surjective (Pred := Pred) (Cons := Cons) j₀ (.atIotaT j x φ ψ)
      with ⟨k, hk⟩
    let n := Nat.pair k m
    have hmn : m ≤ n := right_le_nat_pair k m
    have htask : enumSatTask j₀ (Nat.unpair n).1 = .atIotaT j x φ ψ := by
      rw [Nat.unpair_pair, hk]
    let i := freshNom (finite_branchNoms_of_finite (satChain st₀ j₀ n).fin)
    have hfire : taskStep Ax (satChain st₀ j₀ n).B
        (finite_branchFVars_of_finite (satChain st₀ j₀ n).fin)
        (finite_branchNoms_of_finite (satChain st₀ j₀ n).fin)
        (enumSatTask j₀ (Nat.unpair n).1) =
        some [{.atNom i (.tenseIota x φ), .atNom i ψ}] := by
      rw [htask]; simp [taskStep, satChain_mono st₀ j₀ hmn hm, i]
    rcases nextChainState_fired (satChain st₀ j₀ n) _ hfire with ⟨C, hC, hsub⟩
    rw [List.mem_singleton] at hC; subst hC
    have hsub' := hsub.trans (Set.subset_iUnion (fun l ↦ (satChain st₀ j₀ l).B) (n + 1))
    exact ⟨i, hsub' (by simp), hsub' (by simp)⟩
  · rcases stage_of_mem_limit h1 with ⟨m₁, hm₁⟩
    rcases stage_of_nom_limit hj₂ with ⟨m₂, hm₂⟩
    let m := max m₁ m₂
    rcases task_fired_in_limit st₀ j₀ (.negAtIotaT j₁ j₂ x φ ψ) m (fun n hmn ↦ by
      simp [taskStep, satChain_mono st₀ j₀ ((Nat.le_max_left m₁ m₂).trans hmn) hm₁,
        branchNoms_mono (satChain_mono st₀ j₀ ((Nat.le_max_right m₁ m₂).trans hmn)) hm₂]
      rfl) with ⟨C, hC, hsub⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hC
    rcases hC with rfl | rfl
    · exact .inl (hsub rfl)
    · exact .inr (hsub rfl)
  · rcases stage_of_mem_limit h1 with ⟨m₁, hm₁⟩
    rcases stage_of_obj_limit hb with ⟨m₂, hm₂⟩
    let m := max m₁ m₂
    rcases task_fired_in_limit st₀ j₀ (.lambdaRule j x b ψ) m (fun n hmn ↦ by
      simp [taskStep, satChain_mono st₀ j₀ ((Nat.le_max_left m₁ m₂).trans hmn) hm₁,
        branchObjAtoms_mono (satChain_mono st₀ j₀ ((Nat.le_max_right m₁ m₂).trans hmn)) hm₂]
      rfl) with ⟨C, hC, hsub⟩
    rw [List.mem_singleton] at hC; subst hC
    exact hsub rfl
  · rcases stage_of_mem_limit h1 with ⟨m₁, hm₁⟩
    rcases stage_of_obj_limit hb with ⟨m₂, hm₂⟩
    let m := max m₁ m₂
    rcases task_fired_in_limit st₀ j₀ (.negLambda j x b ψ) m (fun n hmn ↦ by
      simp [taskStep, satChain_mono st₀ j₀ ((Nat.le_max_left m₁ m₂).trans hmn) hm₁,
        branchObjAtoms_mono (satChain_mono st₀ j₀ ((Nat.le_max_right m₁ m₂).trans hmn)) hm₂]
      rfl) with ⟨C, hC, hsub⟩
    rw [List.mem_singleton] at hC; subst hC
    exact hsub rfl
  · rcases stage_of_obj_limit hb with ⟨m, hm⟩
    rcases task_fired_in_limit st₀ j₀ (.refObj b) m (fun n hmn ↦ by
      simp [taskStep, branchObjAtoms_mono (satChain_mono st₀ j₀ hmn) hm]; rfl)
      with ⟨C, hC, hsub⟩
    rw [List.mem_singleton] at hC; subst hC
    exact hsub rfl
  · rcases stage_of_mem_limit h1 with ⟨m₁, hm₁⟩
    rcases stage_of_mem_limit h2 with ⟨m₂, hm₂⟩
    rcases stage_of_obj_limit hb₁ with ⟨m₃, hm₃⟩
    rcases stage_of_obj_limit hb₂ with ⟨m₄, hm₄⟩
    let m := max (max m₁ m₂) (max m₃ m₄)
    rcases task_fired_in_limit st₀ j₀ (.replRule b₁ b₂ φ φ') m (fun n hmn ↦ by
      simp [taskStep,
        satChain_mono st₀ j₀ (((Nat.le_max_left _ _).trans (Nat.le_max_left _ _)).trans hmn) hm₁,
        satChain_mono st₀ j₀ (((Nat.le_max_right _ _).trans (Nat.le_max_left _ _)).trans hmn) hm₂,
        branchObjAtoms_mono (satChain_mono st₀ j₀
          (((Nat.le_max_left _ _).trans (Nat.le_max_right _ _)).trans hmn)) hm₃,
        branchObjAtoms_mono (satChain_mono st₀ j₀
          (((Nat.le_max_right _ _).trans (Nat.le_max_right _ _)).trans hmn)) hm₄,
        hrepl]
      rfl) with ⟨C, hC, hsub⟩
    rw [List.mem_singleton] at hC; subst hC
    exact hsub rfl

private lemma limitBranch_ax {Pred : ℕ → Type u} {Cons : Type v} {Nom : Type w}
    [∀ n, Countable (Pred n)] [Countable Cons] [Countable Nom] [Infinite Nom]
    {Ax : Set (Form Pred Cons Nom)} (st₀ : ChainState Ax) (j₀ : Nom)
    {α : Form Pred Cons Nom} {j : Nom}
    (hα : α ∈ Ax) (hj : j ∈ BranchNoms (limitBranch st₀ j₀)) :
    .atNom j α ∈ limitBranch st₀ j₀ := by
  rcases stage_of_nom_limit hj with ⟨m, hm⟩
  rcases task_fired_in_limit st₀ j₀ (.axRule j α) m (fun n hmn ↦ by
    simp [taskStep, hα, branchNoms_mono (satChain_mono st₀ j₀ hmn) hm]; rfl) with ⟨C, hC, hsub⟩
  rw [List.mem_singleton] at hC; subst hC
  exact hsub rfl

end HintikkaSaturation

/-! ### Completeness Theorem -/

section Completeness

/-- Public Hintikka saturation theorem with zero-premise axiom rules: any finite nominal-nonempty
consistent formula set under an arbitrary set `Ax` of symbol-free axioms embeds into a Hintikka
branch over countable restricted predicate/constant signatures and `ℕ` nominals where every
pulled-back axiom holds at every branch nominal. -/
theorem exists_hintikka_of_consistent_finite_ax {Pred : ℕ → Type u} {Cons : Type v}
    {Nom : Type w} [Infinite Nom] {Ax : Set (Form Pred Cons Nom)}
    (hAx : ∀ α ∈ Ax, α.preds = ∅ ∧ α.consSet = ∅ ∧ α.noms = ∅)
    {Γ : Set (Form Pred Cons Nom)} (hFin : Γ.Finite) (hNoms : (BranchNoms Γ).Nonempty)
    (hCons : ¬ ClosedTabAx Ax .tchflkPrimeAtBot Γ) :
    ∃ (Pred₀ : ℕ → Type) (Cons₀ : Type)
      (fP : ∀ {n : ℕ}, Pred₀ n → Pred n) (fC : Cons₀ → Cons) (fN : ℕ → Nom)
      (B₀ : Set (Form Pred₀ Cons₀ ℕ)), IsHintikkaBranch B₀ ∧
      (∀ {n : ℕ}, Function.Injective (@fP n)) ∧ Function.Injective fC ∧
        Function.Injective fN ∧
      (∀ φ ∈ Γ, ∃ φ₀ ∈ B₀, φ₀.mapSymbols fP fC fN = φ) ∧
      (∀ α ∈ Ax, ∃ α₀ : Form Pred₀ Cons₀ ℕ,
        α₀.mapSymbols fP fC fN = α ∧ ∀ n₀ ∈ BranchNoms B₀, .atNom n₀ α₀ ∈ B₀) := by
  classical
  let sP : Set (Σ n, Pred n) := ⋃ φ ∈ Γ, φ.preds
  have hFinP : sP.Finite := Set.Finite.biUnion hFin fun φ _ ↦ φ.finite_preds
  let LP : List (Σ n, Pred n) := hFinP.toFinset.toList
  have hndP : LP.Nodup := Finset.nodup_toList _
  let sC : Set Cons := ⋃ φ ∈ Γ, φ.consSet
  have hFinC : sC.Finite := Set.Finite.biUnion hFin fun φ _ ↦ φ.finite_consSet
  let LC : List Cons := hFinC.toFinset.toList
  have hndC : LC.Nodup := Finset.nodup_toList _
  have hFinN : (BranchNoms Γ).Finite := finite_branchNoms_of_finite hFin
  rcases exists_inj_nat_to_nom hFinN.toFinset with ⟨fN, hfN, hcovN⟩
  let gP : ∀ {n : ℕ}, Pred n → Option (FinitePred LP n) := fun {n} P ↦
    if h : ∃ p : FinitePred LP n, toFinitePred LP p = P then some h.choose else none
  let gC : Cons → Option (FiniteCons LC) := fun c ↦
    if h : ∃ c₀ : FiniteCons LC, toFiniteCons LC c₀ = c then some h.choose else none
  let gN : Nom → Option ℕ := fun j ↦
    if h : ∃ k : ℕ, fN k = j then some h.choose else none
  have hspec (φ : Form Pred Cons Nom) (hφ : φ ∈ Γ) :
      ∃ φ₀ : Form (FinitePred LP) (FiniteCons LC) ℕ,
        φ.restrictSymbols gP gC gN = some φ₀ ∧
        φ₀.mapSymbols (toFinitePred LP) (toFiniteCons LC) fN = φ := by
    refine Form.restrictSymbols_spec (toFinitePred LP) (toFiniteCons LC) fN gP gC gN φ
      (fun {n} P hP ↦ ?_) (fun c hc ↦ ?_) (fun j hj ↦ ?_)
    · have hmem : (⟨n, P⟩ : Σ m, Pred m) ∈ LP :=
        Finset.mem_toList.mpr (hFinP.mem_toFinset.mpr (Set.mem_biUnion hφ hP))
      rcases List.mem_iff_getElem.mp hmem with ⟨k, hk, heq⟩
      have hk1 : (LP[k]).1 = n := congrArg Sigma.fst heq
      let p : FinitePred LP n := ⟨⟨k, hk⟩, hk1⟩
      have hp : toFinitePred LP p = P := by
        have hsig : (⟨n, toFinitePred LP p⟩ : Σ m, Pred m) = ⟨n, P⟩ :=
          (sigma_toFinitePred LP p).trans heq
        exact eq_of_heq (Sigma.mk.inj_iff.mp hsig).2
      have hex : ∃ q : FinitePred LP n, toFinitePred LP q = P := ⟨p, hp⟩
      exact ⟨hex.choose, by dsimp only [gP]; split_ifs; rfl, hex.choose_spec⟩
    · have hmem : c ∈ LC :=
        Finset.mem_toList.mpr (hFinC.mem_toFinset.mpr (Set.mem_biUnion hφ hc))
      rcases List.mem_iff_getElem.mp hmem with ⟨k, hk, heq⟩
      have hc0 : toFiniteCons LC ⟨k, hk⟩ = c := (toFiniteCons_def LC ⟨k, hk⟩).trans heq
      have hex : ∃ c₀ : FiniteCons LC, toFiniteCons LC c₀ = c := ⟨⟨k, hk⟩, hc0⟩
      exact ⟨hex.choose, by dsimp only [gC]; split_ifs; rfl, hex.choose_spec⟩
    · have hmem : j ∈ hFinN.toFinset :=
        hFinN.mem_toFinset.mpr (mem_branchNoms_iff.mpr ⟨φ, hφ, hj⟩)
      rcases hcovN j hmem with ⟨k, hk⟩
      have hex : ∃ k' : ℕ, fN k' = j := ⟨k, hk⟩
      exact ⟨hex.choose, by dsimp only [gN]; split_ifs; rfl, hex.choose_spec⟩
  have hspecAx (α : Form Pred Cons Nom) (hα : α ∈ Ax) :
      ∃ α₀ : Form (FinitePred LP) (FiniteCons LC) ℕ,
        α.restrictSymbols gP gC gN = some α₀ ∧
        α₀.mapSymbols (toFinitePred LP) (toFiniteCons LC) fN = α := by
    rcases hAx α hα with ⟨hp, hc, hn⟩
    exact Form.restrictSymbols_spec (toFinitePred LP) (toFiniteCons LC) fN gP gC gN α
      (fun {n} P hP ↦ by rw [hp] at hP; exact absurd hP (Set.notMem_empty _))
      (fun c hc' ↦ by rw [hc] at hc'; exact absurd hc' (Set.notMem_empty _))
      (fun j hj ↦ by rw [hn] at hj; exact absurd hj (Set.notMem_empty _))
  let Γ₀ : Set (Form (FinitePred LP) (FiniteCons LC) ℕ) :=
    {φ₀ | ∃ φ ∈ Γ, φ.restrictSymbols gP gC gN = some φ₀}
  have himg : (fun φ₀ ↦ φ₀.mapSymbols (toFinitePred LP) (toFiniteCons LC) fN) '' Γ₀ = Γ := by
    ext φ; constructor
    · rintro ⟨φ₀, ⟨ψ, hψ, hres⟩, rfl⟩
      rcases hspec ψ hψ with ⟨ψ₀, hres', hmap⟩
      rw [hres] at hres'
      injection hres' with heq
      subst heq
      change φ₀.mapSymbols (toFinitePred LP) (toFiniteCons LC) fN ∈ Γ
      rwa [hmap]
    · intro hφ
      rcases hspec φ hφ with ⟨φ₀, hres, hmap⟩
      exact ⟨φ₀, ⟨φ, hφ, hres⟩, hmap⟩
  have hFinΓ₀ : Γ₀.Finite := by
    let proj : Form Pred Cons Nom → Form (FinitePred LP) (FiniteCons LC) ℕ := fun φ ↦
      if h : φ ∈ Γ then Classical.choose (hspec φ h) else .bot
    refine (hFin.image proj).subset ?_
    rintro φ₀ ⟨φ, hφ, hres⟩
    refine ⟨φ, hφ, ?_⟩
    simp only [proj, hφ, ↓reduceDIte]
    have hsp := (Classical.choose_spec (hspec φ hφ)).1
    exact Option.some.inj (hsp.symm.trans hres)
  let Ax₀ : Set (Form (FinitePred LP) (FiniteCons LC) ℕ) :=
    {α₀ | α₀.mapSymbols (toFinitePred LP) (toFiniteCons LC) fN ∈ Ax}
  have hConsΓ₀ : Consistent Ax₀ Γ₀ := fun hc ↦
    hCons (himg ▸ ClosedTabAx.mapSymbols (toFinitePred LP) (toFiniteCons LC) fN hfN
      (fun _ hα₀ ↦ hα₀) hc)
  have hFinF₀ : (BranchFVars Γ₀).Finite := finite_branchFVars_of_finite hFinΓ₀
  let a₀ : ℕ := freshFVar hFinF₀
  have ha₀ : a₀ ∉ BranchFVars Γ₀ := freshFVar_notMem hFinF₀
  let Binit : Set (Form (FinitePred LP) (FiniteCons LC) ℕ) := Γ₀ ∪ {.eq (.fvar a₀) (.fvar a₀)}
  have hConsInit : Consistent Ax₀ Binit := fun hc ↦
    hConsΓ₀ (.step Γ₀ [{.eq (.fvar a₀) (.fvar a₀)}]
      (.base (.ned .tchflkPrimeAtBot Γ₀ a₀ ha₀))
      fun C hC ↦ by rw [List.mem_singleton] at hC; subst hC; exact hc)
  let st₀ : ChainState Ax₀ :=
    { B := Binit, fin := hFinΓ₀.union (Set.finite_singleton _), cons := hConsInit }
  have hneN_init : (BranchNoms st₀.B).Nonempty := by
    rcases hNoms with ⟨j, hj⟩
    rcases mem_branchNoms_iff.mp hj with ⟨φ, hφ, hjφ⟩
    rcases hspec φ hφ with ⟨φ₀, hres, hmap⟩
    have hj_in : j ∈ φ₀.noms.image fN := by
      rw [← Form.noms_mapSymbols (toFinitePred LP) (toFiniteCons LC) fN, hmap]
      exact hjφ
    rcases hj_in with ⟨n₀, hn₀, _⟩
    exact ⟨n₀, mem_branchNoms_iff.mpr ⟨φ₀, Set.mem_union_left _ ⟨φ, hφ, hres⟩, hn₀⟩⟩
  have hneO_init : (BranchObjAtoms st₀.B).Nonempty :=
    ⟨.fvar a₀, mem_branchObjAtoms_fvar.mpr
      (mem_branchFVars_iff.mpr ⟨.eq (.fvar a₀) (.fvar a₀), Set.mem_union_right _ rfl, by simp⟩)⟩
  let B₀ := limitBranch st₀ 0
  have hB₀ : IsHintikkaBranch B₀ := limitBranch_isHintikka st₀ 0 hneN_init hneO_init
  refine ⟨FinitePred LP, FiniteCons LC, toFinitePred LP, toFiniteCons LC, fN, B₀, hB₀,
    fun {n} ↦ toFinitePred_injective hndP, toFiniteCons_injective hndC, hfN,
    fun φ hφ ↦ ?_, fun α hα ↦ ?_⟩
  · rcases hspec φ hφ with ⟨φ₀, hres, hmap⟩
    refine ⟨φ₀, ?_, hmap⟩
    exact Set.subset_iUnion (fun i ↦ (satChain st₀ 0 i).B) 0 (Set.mem_union_left _ ⟨φ, hφ, hres⟩)
  · rcases hspecAx α hα with ⟨α₀, _, hmap⟩
    have hα₀ : α₀ ∈ Ax₀ := show α₀.mapSymbols _ _ _ ∈ Ax from hmap.symm ▸ hα
    exact ⟨α₀, hmap, fun n₀ hn₀ ↦ limitBranch_ax st₀ 0 hα₀ hn₀⟩

/-- Public Hintikka saturation theorem: any finite nominal-nonempty consistent formula set
embeds into a Hintikka branch over countable restricted predicate/constant signatures and `ℕ`
nominals. -/
theorem exists_hintikka_of_consistent_finite {Pred : ℕ → Type u} {Cons : Type v}
    {Nom : Type w} [Infinite Nom] {Γ : Set (Form Pred Cons Nom)}
    (hFin : Γ.Finite) (hNoms : (BranchNoms Γ).Nonempty)
    (hCons : ¬ ClosedTab .tchflkPrimeAtBot Γ) :
    ∃ (Pred₀ : ℕ → Type) (Cons₀ : Type)
      (fP : ∀ {n : ℕ}, Pred₀ n → Pred n) (fC : Cons₀ → Cons) (fN : ℕ → Nom)
      (B₀ : Set (Form Pred₀ Cons₀ ℕ)), IsHintikkaBranch B₀ ∧
      (∀ {n : ℕ}, Function.Injective (@fP n)) ∧ Function.Injective fC ∧
        Function.Injective fN ∧ ∀ φ ∈ Γ, ∃ φ₀ ∈ B₀, φ₀.mapSymbols fP fC fN = φ := by
  have hConsAx : ¬ ClosedTabAx (∅ : Set (Form Pred Cons Nom)) .tchflkPrimeAtBot Γ :=
    fun h ↦ hCons (closedTabAx_empty_iff.mp h)
  rcases exists_hintikka_of_consistent_finite_ax (Ax := ∅)
      (fun _ h ↦ absurd h (Set.notMem_empty _)) hFin hNoms hConsAx with
    ⟨Pred₀, Cons₀, fP, fC, fN, B₀, hB₀, hfP, hfC, hfN, hmem, _⟩
  exact ⟨Pred₀, Cons₀, fP, fC, fN, B₀, hB₀, @hfP, hfC, hfN, hmem⟩

/-- Semantic equivalence of $\varphi$ and $@_{\bm{j}}\varphi$ when
$\bm{j} \notin \mathrm{NOM}(\varphi)$. -/
theorem valid_iff_valid_atNom_of_notMem {Pred : ℕ → Type u} {Cons : Type v} {Nom : Type w}
    {φ : Form Pred Cons Nom} {j : Nom} (hj : j ∉ φ.noms) :
    Valid.{u, v, w, u₁, u₂} φ ↔ Valid.{u, v, w, u₁, u₂} (.atNom j φ) := by
  classical
  rw [valid_iff, valid_iff]
  constructor
  · intro h M val _
    rw [sat_atAtom, evalTenseAtom_nom]
    exact h M val (M.interpNom j)
  · intro h M val t
    have hsat : Sat (M.withNom j t) t val φ := by
      have h0 := (sat_atAtom (M.withNom j t) t val (.nom j) φ).mp (h (M.withNom j t) val t)
      rw [evalTenseAtom_nom (M.withNom j t) val j, TenseModel.withNom_interpNom_self] at h0
      exact h0
    exact (sat_withNom_of_notMem hj).mp hsat

/-- Completeness Theorem: every valid `NoFreeBinders` formula
$\varphi$ over an infinite nominal vocabulary has a closed tableau proof in
$\mathscr{TC}'(\mathsf{FOHL}^{\mathsf{F,P}}_{\lambda,\iota})$ with `@_j ⊥ / ⊥`
(`CalculusVariant.tchflkPrimeAtBot`). -/
theorem completeness_tchflkPrimeAtBot {Pred : ℕ → Type u} {Cons : Type v} {Nom : Type w}
    [Infinite Nom] {φ : Form Pred Cons Nom} (hnfb : φ.NoFreeBinders)
    (hvalid : Valid.{u, v, w, u₁, u₂} φ) :
    TabProof .tchflkPrimeAtBot φ := by
  classical
  have hvalid0 : Valid.{u, v, w, 0, 0} φ := valid_ulift.{u, v, w, 0, 0, u₁, u₂} hvalid
  rcases Infinite.exists_notMem_finset φ.finite_noms.toFinset with ⟨j₀, hj₀'⟩
  have hj₀ : j₀ ∉ φ.noms := fun hm ↦ hj₀' (φ.finite_noms.mem_toFinset.mpr hm)
  rw [tabProof_iff]
  refine ⟨j₀, hj₀, ?_⟩
  by_contra hcons
  have hNoms : (BranchNoms ({.neg (.atNom j₀ φ)} : Set (Form Pred Cons Nom))).Nonempty :=
    ⟨j₀, mem_branchNoms_iff.mpr ⟨.neg (.atNom j₀ φ), rfl, by simp⟩⟩
  rcases exists_hintikka_of_consistent_finite (Set.finite_singleton _) hNoms hcons with
    ⟨Pred₀, Cons₀, fP, fC, fN, B₀, hB₀, hfP, hfC, hfN, hmem⟩
  rcases hmem (.neg (.atNom j₀ φ)) rfl with ⟨χ₀, hχ₀, hmap⟩
  rcases Form.mapSymbols_eq_neg_atNom fP fC fN hmap with ⟨n₀, φ₀, rfl, _, hφ₀⟩
  have hnfb₀ : φ₀.NoFreeBinders :=
    (Form.noFreeBinders_mapSymbols_iff fP fC fN φ₀).mp (hφ₀.symm ▸ hnfb)
  have hnsat0 := branchModel_not_sat_of_neg_mem hB₀ hnfb₀ hχ₀
  let M : TenseModel.{u, v, w, 0, 0} Pred Cons Nom := (branchModel hB₀).pushforward fP fC fN
  have hnsat : ¬ Sat M ((branchModel hB₀).interpNom n₀) (branchAssign hB₀) φ := by
    rw [← hφ₀]
    intro hsat
    exact hnsat0 ((sat_pushforward_mapSymbols fP fC fN @hfP hfC hfN φ₀).mp hsat)
  exact hnsat (hvalid0.sat M ((branchModel hB₀).interpNom n₀) (branchAssign hB₀))

/-- Every valid implication $\varphi \to \psi$ between `NoFreeBinders` formulas has a closed
`tchflkPrimeAtBot` tableau starting from $\{@_{\bm{j}}\varphi, \neg @_{\bm{j}}\psi\}$ for any
nominal $\bm{j}$ when `Nom` is infinite. -/
theorem closedTab_tchflkPrimeAtBot_imp {Pred : ℕ → Type u} {Cons : Type v} {Nom : Type w}
    [Infinite Nom] {φ ψ : Form Pred Cons Nom}
    (hφ : φ.NoFreeBinders) (hψ : ψ.NoFreeBinders)
    (hvalid : Valid.{u, v, w, u₁, u₂} (φ.imp ψ)) (j : Nom) :
    ClosedTab .tchflkPrimeAtBot {.atNom j φ, .neg (.atNom j ψ)} := by
  classical
  have hvalid0 : Valid.{u, v, w, 0, 0} (φ.imp ψ) := valid_ulift.{u, v, w, 0, 0, u₁, u₂} hvalid
  by_contra hcons
  have hFin : ({.atNom j φ, .neg (.atNom j ψ)} : Set (Form Pred Cons Nom)).Finite :=
    Set.Finite.insert _ (Set.finite_singleton _)
  have hNoms : (BranchNoms ({.atNom j φ, .neg (.atNom j ψ)} :
      Set (Form Pred Cons Nom))).Nonempty :=
    ⟨j, mem_branchNoms_iff.mpr ⟨.atNom j φ, Set.mem_insert _ _, by simp⟩⟩
  rcases exists_hintikka_of_consistent_finite hFin hNoms hcons with
    ⟨Pred₀, Cons₀, fP, fC, fN, B₀, hB₀, hfP, hfC, hfN, hmem⟩
  rcases hmem (.atNom j φ) (Set.mem_insert _ _) with ⟨α₀, hα₀, hmapα⟩
  rcases hmem (.neg (.atNom j ψ)) (Set.mem_insert_of_mem _ rfl) with ⟨β₀, hβ₀, hmapβ⟩
  rcases Form.mapSymbols_eq_atNom fP fC fN hmapα with ⟨n₁, φ₀, rfl, hn₁, hφ₀⟩
  rcases Form.mapSymbols_eq_neg_atNom fP fC fN hmapβ with ⟨n₂, ψ₀, rfl, hn₂, hψ₀⟩
  have hn_eq : n₁ = n₂ := hfN (hn₁.trans hn₂.symm)
  subst hn_eq
  have hnfbφ₀ : φ₀.NoFreeBinders :=
    (Form.noFreeBinders_mapSymbols_iff fP fC fN φ₀).mp (hφ₀.symm ▸ hφ)
  have hnfbψ₀ : ψ₀.NoFreeBinders :=
    (Form.noFreeBinders_mapSymbols_iff fP fC fN ψ₀).mp (hψ₀.symm ▸ hψ)
  have hsatφ₀ := branchModel_sat_of_mem hB₀ hnfbφ₀ hα₀
  have hsatψ₀ := branchModel_not_sat_of_neg_mem hB₀ hnfbψ₀ hβ₀
  let M₀ := branchModel hB₀
  let M : TenseModel.{u, v, w, 0, 0} Pred Cons Nom := M₀.pushforward fP fC fN
  let v : Assignment M.frame := branchAssign hB₀
  have hp : Sat M (M₀.interpNom n₁) v φ := by
    rw [← hφ₀]
    exact (sat_pushforward_mapSymbols fP fC fN @hfP hfC hfN φ₀).mpr hsatφ₀
  have hnq : ¬ Sat M (M₀.interpNom n₁) v ψ := by
    rw [← hψ₀]
    intro hsat
    exact hsatψ₀ ((sat_pushforward_mapSymbols fP fC fN @hfP hfC hfN ψ₀).mp hsat)
  exact hnq ((sat_imp M (M₀.interpNom n₁) v φ ψ).mp
    (hvalid0.sat M (M₀.interpNom n₁) v) hp)

/-- Branch completeness for finite sets of `@_j`-signed `NoFreeBinders` formulas: if $\Gamma$ is
a finite set of formulas of the form $@_{\bm{j}}\chi$ or $\neg @_{\bm{j}}\chi$ with
$\chi.\mathrm{NoFreeBinders}$, has at least one nominal, and is unsatisfiable in lower universes
`0, 0`, then $\Gamma$ closes in `tchflkPrimeAtBot`. -/
theorem closedTab_tchflkPrimeAtBot_of_unsat_signed {Pred : ℕ → Type u} {Cons : Type v}
    {Nom : Type w} [Infinite Nom] {Γ : Set (Form Pred Cons Nom)}
    (hFin : Γ.Finite)
    (hsigned : ∀ θ ∈ Γ, (∃ j χ, χ.NoFreeBinders ∧ θ = .atNom j χ) ∨
      (∃ j χ, χ.NoFreeBinders ∧ θ = .neg (.atNom j χ)))
    (hNoms : (BranchNoms Γ).Nonempty)
    (hunsat : ¬ SetSatisfiable.{u, v, w, 0, 0} Γ) :
    ClosedTab .tchflkPrimeAtBot Γ := by
  classical
  by_contra hcons
  rcases exists_hintikka_of_consistent_finite hFin hNoms hcons with
    ⟨Pred₀, Cons₀, fP, fC, fN, B₀, hB₀, hfP, hfC, hfN, hmem⟩
  let M₀ := branchModel hB₀
  let M : TenseModel.{u, v, w, 0, 0} Pred Cons Nom := M₀.pushforward fP fC fN
  let val : Assignment M.frame := branchAssign hB₀
  let t₀ : M.frame.Time := M.frame.nonemptyTime.some
  have hsat0 : ∀ θ ∈ Γ, Sat M t₀ val θ := by
    intro θ hθ
    rcases hmem θ hθ with ⟨θ₀, hθ₀, hmap⟩
    rcases hsigned θ hθ with ⟨j, χ, hnfb, rfl⟩ | ⟨j, χ, hnfb, rfl⟩
    · rcases Form.mapSymbols_eq_atNom fP fC fN hmap with ⟨n₀, χ₀, rfl, hn₀, hχ₀⟩
      subst hn₀
      have hnfb₀ : χ₀.NoFreeBinders :=
        (Form.noFreeBinders_mapSymbols_iff fP fC fN χ₀).mp (hχ₀.symm ▸ hnfb)
      have h0 := branchModel_sat_of_mem hB₀ hnfb₀ hθ₀
      have h1 : Sat M (M₀.interpNom n₀) val χ := by
        rw [← hχ₀]
        exact (sat_pushforward_mapSymbols fP fC fN @hfP hfC hfN χ₀).mpr h0
      rw [sat_atAtom, evalTenseAtom_nom]
      have hnom : M.interpNom (fN n₀) = M₀.interpNom n₀ := by
        change (if h : ∃ k, fN k = fN n₀ then M₀.interpNom h.choose else _) = M₀.interpNom n₀
        split_ifs with hex
        · exact congrArg M₀.interpNom (hfN hex.choose_spec)
        · exact absurd ⟨n₀, rfl⟩ hex
      rwa [hnom]
    · rcases Form.mapSymbols_eq_neg_atNom fP fC fN hmap with ⟨n₀, χ₀, rfl, hn₀, hχ₀⟩
      subst hn₀
      have hnfb₀ : χ₀.NoFreeBinders :=
        (Form.noFreeBinders_mapSymbols_iff fP fC fN χ₀).mp (hχ₀.symm ▸ hnfb)
      have h0 := branchModel_not_sat_of_neg_mem hB₀ hnfb₀ hθ₀
      have h1 : ¬ Sat M (M₀.interpNom n₀) val χ := by
        rw [← hχ₀]
        intro hsat
        exact h0 ((sat_pushforward_mapSymbols fP fC fN @hfP hfC hfN χ₀).mp hsat)
      rw [sat_neg, sat_atAtom, evalTenseAtom_nom]
      have hnom : M.interpNom (fN n₀) = M₀.interpNom n₀ := by
        change (if h : ∃ k, fN k = fN n₀ then M₀.interpNom h.choose else _) = M₀.interpNom n₀
        split_ifs with hex
        · exact congrArg M₀.interpNom (hfN hex.choose_spec)
        · exact absurd ⟨n₀, rfl⟩ hex
      rwa [hnom]
  exact hunsat ((setSatisfiable_iff Γ).mpr ⟨M, t₀, val, hsat0⟩)

end Completeness

/-!
### Cut Admissibility and Calculus Equivalence
-/

section CutAndEquivalence

/-- Closed tableau derivation extending calculus variant `v` with the `(cut)` rule. -/
inductive ClosedTabWithCut {Pred : ℕ → Type u} {Cons : Type v} {Nom : Type w}
    (v : CalculusVariant) : Set (Form Pred Cons Nom) → Prop
  | closed (B : Set (Form Pred Cons Nom)) : .bot ∈ B → ClosedTabWithCut v B
  | step (B : Set (Form Pred Cons Nom)) (cs : List (Set (Form Pred Cons Nom))) :
      RuleStep v B cs → (∀ C ∈ cs, ClosedTabWithCut v (B ∪ C)) → ClosedTabWithCut v B
  | cut (B : Set (Form Pred Cons Nom)) (φ : Form Pred Cons Nom) :
      ClosedTabWithCut v (B ∪ {φ}) → ClosedTabWithCut v (B ∪ {.neg φ}) → ClosedTabWithCut v B

/-- Every closed tableau with `(cut)` guarantees unsatisfiability of its root branch. -/
theorem closedTabWithCut_unsat {Pred : ℕ → Type u} {Cons : Type v} {Nom : Type w}
    {v : CalculusVariant} {B : Set (Form Pred Cons Nom)} (h : ClosedTabWithCut v B) :
    ¬ SetSatisfiable.{u, v, w, u₁, u₂} B := by
  classical
  induction h with
  | closed B hbot =>
    intro hsat
    rw [setSatisfiable_iff] at hsat
    rcases hsat with ⟨M, t, val, hB⟩
    exact absurd (hB .bot hbot) (by simp)
  | step B cs hstep _ ih =>
    intro hsat
    rcases ruleStep_sound_sat.{u, v, w, u₁, u₂} hstep hsat with ⟨C, hC, hCsat⟩
    exact ih C hC hCsat
  | cut B φ _ _ ih₁ ih₂ =>
    intro hsat
    rw [setSatisfiable_iff] at hsat
    rcases hsat with ⟨M, t, val, hB⟩
    by_cases hφ : Sat M t val φ
    · exact ih₁ ((setSatisfiable_iff _).mpr ⟨M, t, val, fun ψ hψ ↦ by
        rcases hψ with hψ | rfl
        · exact hB ψ hψ
        · exact hφ⟩)
    · exact ih₂ ((setSatisfiable_iff _).mpr ⟨M, t, val, fun ψ hψ ↦ by
        rcases hψ with hψ | rfl
        · exact hB ψ hψ
        · simpa [sat_neg] using hφ⟩)

/-- Every `ClosedTab .tchflkCutAtBot B` induces a `ClosedTabWithCut .tchflkAtBot B`. -/
theorem closedTab_tchflkCutAtBot_to_withCut {Pred : ℕ → Type u} {Cons : Type v} {Nom : Type w}
    {B : Set (Form Pred Cons Nom)} (h : ClosedTab .tchflkCutAtBot B) :
    ClosedTabWithCut .tchflkAtBot B := by
  induction h with
  | closed B hbot => exact .closed B hbot
  | step B cs hstep _ ih =>
    cases hstep with
    | cut φ _ =>
      exact .cut B φ (ih {φ} (by simp)) (ih {.neg φ} (by simp))
    | close φ h₁ h₂ =>
      exact .step B _ (.close .tchflkAtBot B φ h₁ h₂) fun C hC ↦ ih C hC
    | closeAt j _ h₁ =>
      exact .step B _ (.closeAt .tchflkAtBot B j rfl h₁) fun C hC ↦ ih C hC
    | negElim j φ h₁ =>
      exact .step B _ (.negElim .tchflkAtBot B j φ h₁) fun C hC ↦ ih C hC
    | negNeg j φ h₁ =>
      exact .step B _ (.negNeg .tchflkAtBot B j φ h₁) fun C hC ↦ ih C hC
    | conj j φ ψ h₁ =>
      exact .step B _ (.conj .tchflkAtBot B j φ ψ h₁) fun C hC ↦ ih C hC
    | negConj j φ ψ h₁ =>
      exact .step B _ (.negConj .tchflkAtBot B j φ ψ h₁) fun C hC ↦ ih C hC
    | ex j x a φ h₁ ha =>
      exact .step B _ (.ex .tchflkAtBot B j x a φ h₁ ha) fun C hC ↦ ih C hC
    | negEx j x b φ h₁ hb =>
      exact .step B _ (.negEx .tchflkAtBot B j x b φ h₁ hb) fun C hC ↦ ih C hC
    | future j i φ h₁ hi =>
      exact .step B _ (.future .tchflkAtBot B j i φ h₁ hi) fun C hC ↦ ih C hC
    | negFuture j₁ j₂ φ h₁ h₂ =>
      exact .step B _ (.negFuture .tchflkAtBot B j₁ j₂ φ h₁ h₂) fun C hC ↦ ih C hC
    | past j i φ h₁ hi =>
      exact .step B _ (.past .tchflkAtBot B j i φ h₁ hi) fun C hC ↦ ih C hC
    | negPast j₁ j₂ φ h₁ h₂ =>
      exact .step B _ (.negPast .tchflkAtBot B j₁ j₂ φ h₁ h₂) fun C hC ↦ ih C hC
    | gl j₁ j₂ φ h₁ =>
      exact .step B _ (.gl .tchflkAtBot B j₁ j₂ φ h₁) fun C hC ↦ ih C hC
    | negGl j₁ j₂ φ h₁ =>
      exact .step B _ (.negGl .tchflkAtBot B j₁ j₂ φ h₁) fun C hC ↦ ih C hC
    | refJ j hj =>
      exact .step B _ (.refJ .tchflkAtBot B j hj) fun C hC ↦ ih C hC
    | nomRule j₁ j₂ φ h₁ h₂ =>
      exact .step B _ (.nomRule .tchflkAtBot B j₁ j₂ φ h₁ h₂) fun C hC ↦ ih C hC
    | bridge j₁ j₂ j₃ h₁ h₂ =>
      exact .step B _ (.bridge .tchflkAtBot B j₁ j₂ j₃ h₁ h₂) fun C hC ↦ ih C hC
    | down j x φ h₁ =>
      exact .step B _ (.down .tchflkAtBot B j x φ h₁) fun C hC ↦ ih C hC
    | negDown j x φ h₁ =>
      exact .step B _ (.negDown .tchflkAtBot B j x φ h₁) fun C hC ↦ ih C hC
    | eqRule j b₁ b₂ h₁ hb₁ hb₂ =>
      exact .step B _ (.eqRule .tchflkAtBot B j b₁ b₂ h₁ hb₁ hb₂) fun C hC ↦ ih C hC
    | negEq j b₁ b₂ h₁ hb₁ hb₂ =>
      exact .step B _ (.negEq .tchflkAtBot B j b₁ b₂ h₁ hb₁ hb₂) fun C hC ↦ ih C hC
    | iota1O j x y a ψ φ h₁ ha =>
      exact .step B _ (.iota1O .tchflkAtBot B j x y a ψ φ h₁ ha) fun C hC ↦ ih C hC
    | iota2O j x y b₁ b₂ ψ φ hv h₁ h₂ hb₁ h₃ hb₂ =>
      exact .step B _ (.iota2O .tchflkAtBot B j x y b₁ b₂ ψ φ rfl h₁ h₂ hb₁ h₃ hb₂)
        fun C hC ↦ ih C hC
    | iota2OPrime _ _ _ _ _ _ _ hv _ _ _ => cases hv
    | negIotaO j x y a b ψ φ h₁ hb ha =>
      exact .step B _ (.negIotaO .tchflkAtBot B j x y a b ψ φ h₁ hb ha) fun C hC ↦ ih C hC
    | iota1T j x φ h₁ =>
      exact .step B _ (.iota1T .tchflkAtBot B j x φ h₁) fun C hC ↦ ih C hC
    | iota2T j₁ j₂ x φ hv h₁ h₂ hj₂ =>
      exact .step B _ (.iota2T .tchflkAtBot B j₁ j₂ x φ rfl h₁ h₂ hj₂) fun C hC ↦ ih C hC
    | iota2TPrime _ _ _ _ hv _ _ => cases hv
    | negIotaT j i x φ h₁ hi =>
      exact .step B _ (.negIotaT .tchflkAtBot B j i x φ h₁ hi) fun C hC ↦ ih C hC
    | atIotaT j i x φ ψ h₁ hi =>
      exact .step B _ (.atIotaT .tchflkAtBot B j i x φ ψ h₁ hi) fun C hC ↦ ih C hC
    | negAtIotaT j₁ j₂ x φ ψ h₁ hj₂ =>
      exact .step B _ (.negAtIotaT .tchflkAtBot B j₁ j₂ x φ ψ h₁ hj₂) fun C hC ↦ ih C hC
    | lambdaRule j x b ψ h₁ hb =>
      exact .step B _ (.lambdaRule .tchflkAtBot B j x b ψ h₁ hb) fun C hC ↦ ih C hC
    | negLambda j x b ψ h₁ hb =>
      exact .step B _ (.negLambda .tchflkAtBot B j x b ψ h₁ hb) fun C hC ↦ ih C hC
    | refObj b hb =>
      exact .step B _ (.refObj .tchflkAtBot B b hb) fun C hC ↦ ih C hC
    | replRule b₁ b₂ φ φ' h₁ h₂ hb₁ hb₂ hrepl =>
      exact .step B _ (.replRule .tchflkAtBot B b₁ b₂ φ φ' h₁ h₂ hb₁ hb₂ hrepl)
        fun C hC ↦ ih C hC
    | ned a ha =>
      exact .step B _ (.ned .tchflkAtBot B a ha) fun C hC ↦ ih C hC

/-- Cut Admissibility (`Proposition 8`, for $\mathscr{TC}'$ with `@_j ⊥ / ⊥`):
if $\varphi$ is `NoFreeBinders` and has a closed tableau with `(cut)` from
$\{\neg@_{\bm{j}}\varphi\}$ (with $\bm{j} \notin \mathrm{NOM}(\varphi)$), then $\varphi$ has a
cut-free `tchflkPrimeAtBot` proof. -/
theorem cut_admissible_tchflkPrimeAtBot {Pred : ℕ → Type u} {Cons : Type v} {Nom : Type w}
    [Infinite Nom] {φ : Form Pred Cons Nom} (hnfb : φ.NoFreeBinders)
    (hcut : ∃ j : Nom, j ∉ φ.noms ∧ ClosedTabWithCut .tchflkPrimeAtBot {.neg (.atNom j φ)}) :
    TabProof .tchflkPrimeAtBot φ := by
  classical
  rcases hcut with ⟨j, hj, hclosed⟩
  refine completeness_tchflkPrimeAtBot.{u, v, w, 0, 0} hnfb ?_
  rw [valid_iff]
  intro M val t
  by_contra hnsat
  apply closedTabWithCut_unsat.{u, v, w, 0, 0} hclosed
  rw [setSatisfiable_iff]
  refine ⟨M.withNom j t, t, val, fun ψ hψ ↦ ?_⟩
  rcases Set.mem_singleton_iff.mp hψ with rfl
  refine (sat_neg (M.withNom j t) t val (.atNom j φ)).mpr fun hsat ↦ ?_
  have hsat' : Sat (M.withNom j t) t val φ := by
    have h0 := (sat_atAtom (M.withNom j t) t val (.nom j) φ).mp hsat
    rw [evalTenseAtom_nom (M.withNom j t) val j, TenseModel.withNom_interpNom_self] at h0
    exact h0
  exact hnsat ((sat_withNom_of_notMem hj).mp hsat')

/-- Cut elimination from $\mathscr{TC} + (\mathsf{cut})$ (with `@_j ⊥ / ⊥`) into
$\mathscr{TC}'$ (with `@_j ⊥ / ⊥`) on `NoFreeBinders` formulas. -/
theorem cut_admissible_tchflkCutAtBot {Pred : ℕ → Type u} {Cons : Type v} {Nom : Type w}
    [Infinite Nom] {φ : Form Pred Cons Nom} (hnfb : φ.NoFreeBinders)
    (hcut : TabProof .tchflkCutAtBot φ) : TabProof .tchflkPrimeAtBot φ :=
  completeness_tchflkPrimeAtBot.{u, v, w, 0, 0} hnfb (tabProof_valid.{u, v, w, 0, 0} hcut)

/-- Equivalence Theorem (`Lemma 9`, repaired for `@_j ⊥ / ⊥`): over an infinite nominal vocabulary
and on `NoFreeBinders` formulas, a formula is provable in $\mathscr{TC}'_\bot$ if and only if it is
provable in $\mathscr{TC}_\bot + (\mathsf{cut})$. -/
theorem tabProof_tchflkPrimeAtBot_iff_tchflkCutAtBot {Pred : ℕ → Type u} {Cons : Type v}
    {Nom : Type w} [Infinite Nom] {φ : Form Pred Cons Nom} (hnfb : φ.NoFreeBinders) :
    TabProof .tchflkPrimeAtBot φ ↔ TabProof .tchflkCutAtBot φ := by
  constructor
  · intro h
    rw [tabProof_iff] at h ⊢
    rcases h with ⟨j, hj, hclosed⟩
    refine ⟨j, hj, closedTab_tchflkPrimeAtBot_to_cutAtBot ?_ ?_ hclosed⟩
    · exact finite_branchFVars_of_finite (Set.finite_singleton _)
    · exact finite_branchNoms_of_finite (Set.finite_singleton _)
  · exact cut_admissible_tchflkCutAtBot hnfb

/-- Soundness and Completeness Equivalence:
over an infinite nominal vocabulary, a `NoFreeBinders` formula is provable in
$\mathscr{TC}'_\bot$ iff it is universally valid. -/
theorem tabProof_tchflkPrimeAtBot_iff_valid {Pred : ℕ → Type u} {Cons : Type v} {Nom : Type w}
    [Infinite Nom] {φ : Form Pred Cons Nom} (hnfb : φ.NoFreeBinders) :
    TabProof .tchflkPrimeAtBot φ ↔ Valid.{u, v, w, u₁, u₂} φ :=
  ⟨fun h ↦ tabProof_valid h, completeness_tchflkPrimeAtBot hnfb⟩

/-- Every cut-free closed tableau in variant `v` embeds into `ClosedTabWithCut v`. -/
theorem closedTab_to_closedTabWithCut {Pred : ℕ → Type u} {Cons : Type v} {Nom : Type w}
    {v : CalculusVariant} {B : Set (Form Pred Cons Nom)} (h : ClosedTab v B) :
    ClosedTabWithCut v B := by
  induction h with
  | closed B hbot => exact .closed B hbot
  | step B cs hstep _ ih => exact .step B cs hstep fun C hC ↦ ih C hC

end CutAndEquivalence

end Papers.arxiv_2412_01484
