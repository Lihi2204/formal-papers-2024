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

public import Papers.arxiv_2412_01484.PartialReplacement
public import Papers.arxiv_2412_01484.Semantics

/-!
# Tableau Calculi $\mathscr{TC}(\mathsf{FOHL}^{\mathsf{F,P}}_{\lambda,\iota})$ and
$\mathscr{TC}'(\mathsf{FOHL}^{\mathsf{F,P}}_{\lambda,\iota})$

This module defines the branching tableau rules and inductive closed-tableau derivations for both
calculi $\mathscr{TC}(\mathsf{FOHL}^{\mathsf{F,P}}_{\lambda,\iota})$ and
$\mathscr{TC}'(\mathsf{FOHL}^{\mathsf{F,P}}_{\lambda,\iota})$ (Section 5) of Indrzejczak and
Zawidzki (`arXiv:2412.01484v1`).

## Main declarations

- `Papers.arxiv_2412_01484.CalculusVariant`: calculus selector (`tchflk`, `tchflkCut`,
  `tchflkPrime`).
- `Papers.arxiv_2412_01484.RuleStep`: single-step multi-conclusion tableau inference rules
  parametrized by `CalculusVariant`.
- `Papers.arxiv_2412_01484.ClosedTab`, `Papers.arxiv_2412_01484.TabProof`: closed tableau
  trees from a branch set and tableau proofs of formulas.
- `Papers.arxiv_2412_01484.BranchFVars`, `Papers.arxiv_2412_01484.BranchCons`,
  `Papers.arxiv_2412_01484.BranchObjAtoms`, `Papers.arxiv_2412_01484.BranchNoms`: atoms
  occurring on a branch.
- `Papers.arxiv_2412_01484.ClosedTab.renameFVar`, `Papers.arxiv_2412_01484.ClosedTab.renameNom`,
  `Papers.arxiv_2412_01484.ClosedTab.mono`: alpha-renaming of fresh variables/nominals and branch
  monotonicity (weakening).

## Source correspondence

- `main.tex`:
  tableau rules of $\mathscr{TC}(\mathsf{FOHL}^{\mathsf{F,P}}_{\lambda,\iota})$.
- `main.tex`: single-premise rules
  $({\iota_2^o}')$, $({\imath_2^t}')$, calculus $\mathscr{TC}'$, and $(\mathsf{cut})$.

## Formalization Notes

- In Figure 2 (`main.tex:363`), rule $(\imath_2^t)$ prints its second premise as
  $@_{\bm{j}_2} \varphi$ rather than $@_{\bm{j}_2} \varphi[\bm{x}/\bm{j}_2]$ (unlike Lemma 3,
  `main.tex:552`, and $({\imath_2^t}')$). Rule `iota2T` uses
  $@_{\bm{j}_2} \varphi[\bm{x}/\bm{j}_2]$.
- Rules $(\mathsf{ref}_{\bm{j}})$, $(\mathsf{ref})$, $(\neg\exists)$, $(\neg\imath^o)$,
  $(\imath_2^o)'$, $(\imath_2^t)'$, $(\neg@\imath^t)$, $(\lambda)$, $(\neg\lambda)$, and
  $(\mathsf{RR})$ require the instantiated atom/nominal to occur on the branch, and freshness rules
  require fresh object variables / nominals not occurring on the branch.
-/

public section

namespace Papers.arxiv_2412_01484

universe u v w

/-! ### Branch Atom Occurrence Sets -/

section BranchSymbols

variable {Pred : ℕ → Type u} {Cons : Type v} {Nom : Type w}

/-- All free object variable indices (`FVAR`) occurring in some formula of `B`. -/
def BranchFVars (B : Set (Form Pred Cons Nom)) : Set ℕ :=
  ⋃ φ ∈ B, φ.fvars

/-- All individual constants (`CONS`) occurring in some formula of `B`. -/
def BranchCons (B : Set (Form Pred Cons Nom)) : Set Cons :=
  ⋃ φ ∈ B, φ.consSet

/-- All object atoms (`FVAR ∪ CONS`) occurring in some formula of `B`. -/
def BranchObjAtoms (B : Set (Form Pred Cons Nom)) : Set (ObjAtom Cons) :=
  {η | (∃ a, η = .fvar a ∧ a ∈ BranchFVars B) ∨ (∃ c, η = .cons c ∧ c ∈ BranchCons B)}

/-- All nominals (`NOM`) occurring in some formula of `B`. -/
def BranchNoms (B : Set (Form Pred Cons Nom)) : Set Nom :=
  ⋃ φ ∈ B, φ.noms

@[simp] lemma mem_branchFVars_iff {B : Set (Form Pred Cons Nom)} {a : ℕ} :
    a ∈ BranchFVars B ↔ ∃ φ ∈ B, a ∈ φ.fvars := by
  simp [BranchFVars]

@[simp] lemma mem_branchCons_iff {B : Set (Form Pred Cons Nom)} {c : Cons} :
    c ∈ BranchCons B ↔ ∃ φ ∈ B, c ∈ φ.consSet := by
  simp [BranchCons]

@[simp] lemma mem_branchNoms_iff {B : Set (Form Pred Cons Nom)} {j : Nom} :
    j ∈ BranchNoms B ↔ ∃ φ ∈ B, j ∈ φ.noms := by
  simp [BranchNoms]

lemma mem_branchObjAtoms_fvar {B : Set (Form Pred Cons Nom)} {a : ℕ} :
    (.fvar a : ObjAtom Cons) ∈ BranchObjAtoms B ↔ a ∈ BranchFVars B := by
  simp [BranchObjAtoms]

lemma mem_branchObjAtoms_cons {B : Set (Form Pred Cons Nom)} {c : Cons} :
    (.cons c : ObjAtom Cons) ∈ BranchObjAtoms B ↔ c ∈ BranchCons B := by
  simp [BranchObjAtoms]

lemma mem_branchObjAtoms_iff {B : Set (Form Pred Cons Nom)} {η : ObjAtom Cons} :
    η ∈ BranchObjAtoms B ↔ (∃ a, η = .fvar a ∧ a ∈ BranchFVars B) ∨
      (∃ c, η = .cons c ∧ c ∈ BranchCons B) := by rfl

lemma mem_branchObjAtoms_isFreeOrCons {B : Set (Form Pred Cons Nom)} {η : ObjAtom Cons}
    (h : η ∈ BranchObjAtoms B) : η.isFreeOrCons = true := by
  rw [mem_branchObjAtoms_iff] at h
  rcases h with ⟨a, rfl, _⟩ | ⟨c, rfl, _⟩ <;> simp

lemma branchFVars_mono {B₁ B₂ : Set (Form Pred Cons Nom)} (h : B₁ ⊆ B₂) :
    BranchFVars B₁ ⊆ BranchFVars B₂ := by
  intro a ha; rcases mem_branchFVars_iff.mp ha with ⟨φ, hφ, ha'⟩
  exact mem_branchFVars_iff.mpr ⟨φ, h hφ, ha'⟩

lemma branchCons_mono {B₁ B₂ : Set (Form Pred Cons Nom)} (h : B₁ ⊆ B₂) :
    BranchCons B₁ ⊆ BranchCons B₂ := by
  intro c hc; rcases mem_branchCons_iff.mp hc with ⟨φ, hφ, hc'⟩
  exact mem_branchCons_iff.mpr ⟨φ, h hφ, hc'⟩

lemma branchNoms_mono {B₁ B₂ : Set (Form Pred Cons Nom)} (h : B₁ ⊆ B₂) :
    BranchNoms B₁ ⊆ BranchNoms B₂ := by
  intro j hj; rcases mem_branchNoms_iff.mp hj with ⟨φ, hφ, hj'⟩
  exact mem_branchNoms_iff.mpr ⟨φ, h hφ, hj'⟩

lemma branchObjAtoms_mono {B₁ B₂ : Set (Form Pred Cons Nom)} (h : B₁ ⊆ B₂) :
    BranchObjAtoms B₁ ⊆ BranchObjAtoms B₂ := by
  rintro η (⟨a, rfl, ha⟩ | ⟨c, rfl, hc⟩)
  · exact mem_branchObjAtoms_fvar.mpr (branchFVars_mono h ha)
  · exact mem_branchObjAtoms_cons.mpr (branchCons_mono h hc)

end BranchSymbols

/-! ### Tableau Calculi Rules -/

/-- Calculus variants: `tchflk` ($\mathscr{TC}$), `tchflkCut` ($\mathscr{TC} + (\mathsf{cut})$),
`tchflkPrime` ($\mathscr{TC}'$), and their repaired counterparts `*AtBot` including the
$@_{\bm{j}}\bot \to \bot$ closure rule (`closeAt`). -/
inductive CalculusVariant : Type
  | tchflk : CalculusVariant
  | tchflkCut : CalculusVariant
  | tchflkPrime : CalculusVariant
  | tchflkAtBot : CalculusVariant
  | tchflkCutAtBot : CalculusVariant
  | tchflkPrimeAtBot : CalculusVariant
  deriving DecidableEq

namespace CalculusVariant

/-- Whether the variant uses the single-premise prime rules `iota2OPrime`/`iota2TPrime`. -/
@[expose] def isPrime : CalculusVariant → Bool
  | .tchflkPrime | .tchflkPrimeAtBot => true
  | _ => false

/-- Whether the variant permits the analytic/non-analytic `cut` rule. -/
@[expose] def allowsCut : CalculusVariant → Bool
  | .tchflkCut | .tchflkCutAtBot => true
  | _ => false

/-- Whether the variant permits the `@_j ⊥ / ⊥` closure rule `closeAt`. -/
@[expose] def allowsAtBot : CalculusVariant → Bool
  | .tchflkAtBot | .tchflkCutAtBot | .tchflkPrimeAtBot => true
  | _ => false

/-- Map a calculus variant to its prime-rule counterpart preserving `allowsAtBot`. -/
@[expose] def toPrime : CalculusVariant → CalculusVariant
  | .tchflk | .tchflkCut | .tchflkPrime => .tchflkPrime
  | .tchflkAtBot | .tchflkCutAtBot | .tchflkPrimeAtBot => .tchflkPrimeAtBot

/-- Map a calculus variant to its cut-extended counterpart preserving `allowsAtBot`. -/
@[expose] def toCut : CalculusVariant → CalculusVariant
  | .tchflk | .tchflkCut | .tchflkPrime => .tchflkCut
  | .tchflkAtBot | .tchflkCutAtBot | .tchflkPrimeAtBot => .tchflkCutAtBot

@[simp] lemma isPrime_tchflk : isPrime .tchflk = false := rfl
@[simp] lemma isPrime_tchflkCut : isPrime .tchflkCut = false := rfl
@[simp] lemma isPrime_tchflkPrime : isPrime .tchflkPrime = true := rfl
@[simp] lemma isPrime_tchflkAtBot : isPrime .tchflkAtBot = false := rfl
@[simp] lemma isPrime_tchflkCutAtBot : isPrime .tchflkCutAtBot = false := rfl
@[simp] lemma isPrime_tchflkPrimeAtBot : isPrime .tchflkPrimeAtBot = true := rfl

@[simp] lemma allowsCut_tchflk : allowsCut .tchflk = false := rfl
@[simp] lemma allowsCut_tchflkCut : allowsCut .tchflkCut = true := rfl
@[simp] lemma allowsCut_tchflkPrime : allowsCut .tchflkPrime = false := rfl
@[simp] lemma allowsCut_tchflkAtBot : allowsCut .tchflkAtBot = false := rfl
@[simp] lemma allowsCut_tchflkCutAtBot : allowsCut .tchflkCutAtBot = true := rfl
@[simp] lemma allowsCut_tchflkPrimeAtBot : allowsCut .tchflkPrimeAtBot = false := rfl

@[simp] lemma allowsAtBot_tchflk : allowsAtBot .tchflk = false := rfl
@[simp] lemma allowsAtBot_tchflkCut : allowsAtBot .tchflkCut = false := rfl
@[simp] lemma allowsAtBot_tchflkPrime : allowsAtBot .tchflkPrime = false := rfl
@[simp] lemma allowsAtBot_tchflkAtBot : allowsAtBot .tchflkAtBot = true := rfl
@[simp] lemma allowsAtBot_tchflkCutAtBot : allowsAtBot .tchflkCutAtBot = true := rfl
@[simp] lemma allowsAtBot_tchflkPrimeAtBot : allowsAtBot .tchflkPrimeAtBot = true := rfl

@[simp] lemma isPrime_toPrime (v : CalculusVariant) : v.toPrime.isPrime = true := by
  cases v <;> rfl

@[simp] lemma allowsAtBot_toPrime (v : CalculusVariant) :
    v.toPrime.allowsAtBot = v.allowsAtBot := by
  cases v <;> rfl

@[simp] lemma isPrime_toCut (v : CalculusVariant) : v.toCut.isPrime = false := by
  cases v <;> rfl

@[simp] lemma allowsCut_toCut (v : CalculusVariant) : v.toCut.allowsCut = true := by
  cases v <;> rfl

@[simp] lemma allowsAtBot_toCut (v : CalculusVariant) :
    v.toCut.allowsAtBot = v.allowsAtBot := by
  cases v <;> rfl

end CalculusVariant

/-- A single tableau rule application on branch `B`, producing a finite list of extension sets
(each branch extension `B ∪ C` for `C ∈ conclusions` is a child branch). -/
inductive RuleStep {Pred : ℕ → Type u} {Cons : Type v} {Nom : Type w} :
    CalculusVariant → Set (Form Pred Cons Nom) → List (Set (Form Pred Cons Nom)) → Prop
  | close (v : CalculusVariant) (B : Set (Form Pred Cons Nom)) (φ : Form Pred Cons Nom) :
      φ ∈ B → .neg φ ∈ B → RuleStep v B [{.bot}]
  | closeAt (v : CalculusVariant) (B : Set (Form Pred Cons Nom)) (j : Nom) :
      v.allowsAtBot = true → .atNom j .bot ∈ B → RuleStep v B [{.bot}]
  | negElim (v : CalculusVariant) (B : Set (Form Pred Cons Nom)) (j : Nom)
      (φ : Form Pred Cons Nom) :
      .atNom j (.neg φ) ∈ B → RuleStep v B [{.neg (.atNom j φ)}]
  | negNeg (v : CalculusVariant) (B : Set (Form Pred Cons Nom)) (j : Nom)
      (φ : Form Pred Cons Nom) :
      .neg (.atNom j (.neg φ)) ∈ B → RuleStep v B [{.atNom j φ}]
  | conj (v : CalculusVariant) (B : Set (Form Pred Cons Nom)) (j : Nom)
      (φ ψ : Form Pred Cons Nom) :
      .atNom j (.and φ ψ) ∈ B → RuleStep v B [{.atNom j φ, .atNom j ψ}]
  | negConj (v : CalculusVariant) (B : Set (Form Pred Cons Nom)) (j : Nom)
      (φ ψ : Form Pred Cons Nom) :
      .neg (.atNom j (.and φ ψ)) ∈ B → RuleStep v B [{.neg (.atNom j φ)}, {.neg (.atNom j ψ)}]
  | ex (v : CalculusVariant) (B : Set (Form Pred Cons Nom)) (j : Nom) (x a : ℕ)
      (φ : Form Pred Cons Nom) :
      .atNom j (.ex x φ) ∈ B → a ∉ BranchFVars B →
        RuleStep v B [{.atNom j (φ.substBVar x (.fvar a))}]
  | negEx (v : CalculusVariant) (B : Set (Form Pred Cons Nom)) (j : Nom) (x : ℕ)
      (b : ObjAtom Cons) (φ : Form Pred Cons Nom) :
      .neg (.atNom j (.ex x φ)) ∈ B → b ∈ BranchObjAtoms B →
        RuleStep v B [{.neg (.atNom j (φ.substBVar x b))}]
  | future (v : CalculusVariant) (B : Set (Form Pred Cons Nom)) (j i : Nom)
      (φ : Form Pred Cons Nom) :
      .atNom j (.future φ) ∈ B → i ∉ BranchNoms B →
        RuleStep v B [{.atNom j (.future (.tenseAtom (.nom i))), .atNom i φ}]
  | negFuture (v : CalculusVariant) (B : Set (Form Pred Cons Nom)) (j₁ j₂ : Nom)
      (φ : Form Pred Cons Nom) :
      .neg (.atNom j₁ (.future φ)) ∈ B →
        .atNom j₁ (.future (.tenseAtom (.nom j₂))) ∈ B →
        RuleStep v B [{.neg (.atNom j₂ φ)}]
  | past (v : CalculusVariant) (B : Set (Form Pred Cons Nom)) (j i : Nom)
      (φ : Form Pred Cons Nom) :
      .atNom j (.past φ) ∈ B → i ∉ BranchNoms B →
        RuleStep v B [{.atNom i (.future (.tenseAtom (.nom j))), .atNom i φ}]
  | negPast (v : CalculusVariant) (B : Set (Form Pred Cons Nom)) (j₁ j₂ : Nom)
      (φ : Form Pred Cons Nom) :
      .neg (.atNom j₁ (.past φ)) ∈ B →
        .atNom j₂ (.future (.tenseAtom (.nom j₁))) ∈ B →
        RuleStep v B [{.neg (.atNom j₂ φ)}]
  | gl (v : CalculusVariant) (B : Set (Form Pred Cons Nom)) (j₁ j₂ : Nom)
      (φ : Form Pred Cons Nom) :
      .atNom j₁ (.atNom j₂ φ) ∈ B → RuleStep v B [{.atNom j₂ φ}]
  | negGl (v : CalculusVariant) (B : Set (Form Pred Cons Nom)) (j₁ j₂ : Nom)
      (φ : Form Pred Cons Nom) :
      .neg (.atNom j₁ (.atNom j₂ φ)) ∈ B → RuleStep v B [{.neg (.atNom j₂ φ)}]
  | refJ (v : CalculusVariant) (B : Set (Form Pred Cons Nom)) (j : Nom) :
      j ∈ BranchNoms B → RuleStep v B [{.atNom j (.tenseAtom (.nom j))}]
  | nomRule (v : CalculusVariant) (B : Set (Form Pred Cons Nom)) (j₁ j₂ : Nom)
      (φ : Form Pred Cons Nom) :
      .atNom j₁ (.tenseAtom (.nom j₂)) ∈ B → .atNom j₁ φ ∈ B →
        RuleStep v B [{.atNom j₂ φ}]
  | bridge (v : CalculusVariant) (B : Set (Form Pred Cons Nom)) (j₁ j₂ j₃ : Nom) :
      .atNom j₁ (.tenseAtom (.nom j₂)) ∈ B →
        .atNom j₃ (.future (.tenseAtom (.nom j₁))) ∈ B →
        RuleStep v B [{.atNom j₃ (.future (.tenseAtom (.nom j₂)))}]
  | down (v : CalculusVariant) (B : Set (Form Pred Cons Nom)) (j : Nom) (x : ℕ)
      (φ : Form Pred Cons Nom) :
      .atNom j (.down x φ) ∈ B → RuleStep v B [{.atNom j (φ.substTVar x (.nom j))}]
  | negDown (v : CalculusVariant) (B : Set (Form Pred Cons Nom)) (j : Nom) (x : ℕ)
      (φ : Form Pred Cons Nom) :
      .neg (.atNom j (.down x φ)) ∈ B → RuleStep v B [{.neg (.atNom j (φ.substTVar x (.nom j)))}]
  | eqRule (v : CalculusVariant) (B : Set (Form Pred Cons Nom)) (j : Nom)
      (b₁ b₂ : ObjAtom Cons) :
      .atNom j (.eq b₁ b₂) ∈ B → b₁.isFreeOrCons = true → b₂.isFreeOrCons = true →
        RuleStep v B [{.eq b₁ b₂}]
  | negEq (v : CalculusVariant) (B : Set (Form Pred Cons Nom)) (j : Nom)
      (b₁ b₂ : ObjAtom Cons) :
      .neg (.atNom j (.eq b₁ b₂)) ∈ B → b₁.isFreeOrCons = true → b₂.isFreeOrCons = true →
        RuleStep v B [{.neq b₁ b₂}]
  | iota1O (v : CalculusVariant) (B : Set (Form Pred Cons Nom)) (j : Nom) (x y a : ℕ)
      (ψ φ : Form Pred Cons Nom) :
      .atNom j (.lambdaIota x ψ y φ) ∈ B → a ∉ BranchFVars B →
        RuleStep v B [{.atNom j (φ.substBVar y (.fvar a)), .atNom j (ψ.substBVar x (.fvar a))}]
  | iota2O (v : CalculusVariant) (B : Set (Form Pred Cons Nom)) (j : Nom) (x y : ℕ)
      (b₁ b₂ : ObjAtom Cons) (ψ φ : Form Pred Cons Nom) :
      v.isPrime = false →
      .atNom j (.lambdaIota x ψ y φ) ∈ B →
        .atNom j (φ.substBVar y b₁) ∈ B → b₁ ∈ BranchObjAtoms B →
        .atNom j (φ.substBVar y b₂) ∈ B → b₂ ∈ BranchObjAtoms B →
        RuleStep v B [{.eq b₁ b₂}]
  | iota2OPrime (v : CalculusVariant) (B : Set (Form Pred Cons Nom)) (j : Nom) (x y : ℕ)
      (b₁ b₂ : ObjAtom Cons) (ψ φ : Form Pred Cons Nom) :
      v.isPrime = true →
      .atNom j (.lambdaIota x ψ y φ) ∈ B →
        b₁ ∈ BranchObjAtoms B → b₂ ∈ BranchObjAtoms B →
        RuleStep v B
          [{.neg (.atNom j (φ.substBVar y b₁))}, {.neg (.atNom j (φ.substBVar y b₂))}, {.eq b₁ b₂}]
  | negIotaO (v : CalculusVariant) (B : Set (Form Pred Cons Nom)) (j : Nom) (x y a : ℕ)
      (b : ObjAtom Cons) (ψ φ : Form Pred Cons Nom) :
      .neg (.atNom j (.lambdaIota x ψ y φ)) ∈ B →
        b ∈ BranchObjAtoms B → a ∉ BranchFVars B →
        RuleStep v B
          [ {.neg (.atNom j (ψ.substBVar x b))},
            {.neg (.atNom j (φ.substBVar y b))},
            {.atNom j (φ.substBVar y (.fvar a)), .neq (.fvar a) b} ]
  | iota1T (v : CalculusVariant) (B : Set (Form Pred Cons Nom)) (j : Nom) (x : ℕ)
      (φ : Form Pred Cons Nom) :
      .atNom j (.tenseIota x φ) ∈ B → RuleStep v B [{.atNom j (φ.substTVar x (.nom j))}]
  | iota2T (v : CalculusVariant) (B : Set (Form Pred Cons Nom)) (j₁ j₂ : Nom) (x : ℕ)
      (φ : Form Pred Cons Nom) :
      v.isPrime = false →
      .atNom j₁ (.tenseIota x φ) ∈ B →
        .atNom j₂ (φ.substTVar x (.nom j₂)) ∈ B → j₂ ∈ BranchNoms B →
        RuleStep v B [{.atNom j₁ (.tenseAtom (.nom j₂))}]
  | iota2TPrime (v : CalculusVariant) (B : Set (Form Pred Cons Nom)) (j₁ j₂ : Nom) (x : ℕ)
      (φ : Form Pred Cons Nom) :
      v.isPrime = true →
      .atNom j₁ (.tenseIota x φ) ∈ B → j₂ ∈ BranchNoms B →
        RuleStep v B
          [{.neg (.atNom j₂ (φ.substTVar x (.nom j₂)))}, {.atNom j₁ (.tenseAtom (.nom j₂))}]
  | negIotaT (v : CalculusVariant) (B : Set (Form Pred Cons Nom)) (j i : Nom) (x : ℕ)
      (φ : Form Pred Cons Nom) :
      .neg (.atNom j (.tenseIota x φ)) ∈ B → i ∉ BranchNoms B →
        RuleStep v B
          [ {.neg (.atNom j (φ.substTVar x (.nom j)))},
            {.atNom i (φ.substTVar x (.nom i)), .neg (.atNom j (.tenseAtom (.nom i)))} ]
  | atIotaT (v : CalculusVariant) (B : Set (Form Pred Cons Nom)) (j i : Nom) (x : ℕ)
      (φ ψ : Form Pred Cons Nom) :
      .atNom j (.atIota x φ ψ) ∈ B → i ∉ BranchNoms B →
        RuleStep v B [{.atNom i (.tenseIota x φ), .atNom i ψ}]
  | negAtIotaT (v : CalculusVariant) (B : Set (Form Pred Cons Nom)) (j₁ j₂ : Nom) (x : ℕ)
      (φ ψ : Form Pred Cons Nom) :
      .neg (.atNom j₁ (.atIota x φ ψ)) ∈ B → j₂ ∈ BranchNoms B →
        RuleStep v B [{.neg (.atNom j₂ (.tenseIota x φ))}, {.neg (.atNom j₂ ψ)}]
  | lambdaRule (v : CalculusVariant) (B : Set (Form Pred Cons Nom)) (j : Nom) (x : ℕ)
      (b : ObjAtom Cons) (ψ : Form Pred Cons Nom) :
      .atNom j (.lambdaAtom x ψ b) ∈ B → b ∈ BranchObjAtoms B →
        RuleStep v B [{.atNom j (ψ.substBVar x b)}]
  | negLambda (v : CalculusVariant) (B : Set (Form Pred Cons Nom)) (j : Nom) (x : ℕ)
      (b : ObjAtom Cons) (ψ : Form Pred Cons Nom) :
      .neg (.atNom j (.lambdaAtom x ψ b)) ∈ B → b ∈ BranchObjAtoms B →
        RuleStep v B [{.neg (.atNom j (ψ.substBVar x b))}]
  | refObj (v : CalculusVariant) (B : Set (Form Pred Cons Nom)) (b : ObjAtom Cons) :
      b ∈ BranchObjAtoms B → RuleStep v B [{.eq b b}]
  | replRule (v : CalculusVariant) (B : Set (Form Pred Cons Nom))
      (b₁ b₂ : ObjAtom Cons) (φ φ' : Form Pred Cons Nom) :
      φ ∈ B → .eq b₁ b₂ ∈ B →
        b₁ ∈ BranchObjAtoms B → b₂ ∈ BranchObjAtoms B →
        Form.IsObjRepl b₁ b₂ φ φ' → RuleStep v B [{φ'}]
  | ned (v : CalculusVariant) (B : Set (Form Pred Cons Nom)) (a : ℕ) :
      a ∉ BranchFVars B → RuleStep v B [{.eq (.fvar a) (.fvar a)}]
  | cut (v : CalculusVariant) (B : Set (Form Pred Cons Nom)) (φ : Form Pred Cons Nom) :
      v.allowsCut = true → RuleStep v B [{φ}, {.neg φ}]

/-- Closed tableau derivation tree starting from branch set `B` in calculus variant `v`. -/
inductive ClosedTab {Pred : ℕ → Type u} {Cons : Type v} {Nom : Type w}
    (v : CalculusVariant) : Set (Form Pred Cons Nom) → Prop
  | closed (B : Set (Form Pred Cons Nom)) : .bot ∈ B → ClosedTab v B
  | step (B : Set (Form Pred Cons Nom)) (cs : List (Set (Form Pred Cons Nom))) :
      RuleStep v B cs → (∀ C ∈ cs, ClosedTab v (B ∪ C)) → ClosedTab v B

/-- A tableau proof of $\varphi$ in calculus variant `v` is a closed tableau starting from
$\{\neg @_{\bm{i}} \varphi\}$ for some nominal $\bm{i} \notin \mathrm{NOM}(\varphi)$. -/
def TabProof {Pred : ℕ → Type u} {Cons : Type v} {Nom : Type w}
    (v : CalculusVariant) (φ : Form Pred Cons Nom) : Prop :=
  ∃ j : Nom, j ∉ φ.noms ∧ ClosedTab v {.neg (.atNom j φ)}

lemma tabProof_iff {Pred : ℕ → Type u} {Cons : Type v} {Nom : Type w}
    (v : CalculusVariant) (φ : Form Pred Cons Nom) :
    TabProof v φ ↔ ∃ j : Nom, j ∉ φ.noms ∧ ClosedTab v {.neg (.atNom j φ)} := by rfl

end Papers.arxiv_2412_01484
