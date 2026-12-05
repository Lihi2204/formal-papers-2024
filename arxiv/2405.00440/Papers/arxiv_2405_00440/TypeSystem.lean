module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fairouz Kamareddine, Joe Wells,
   "Intersection Types via Finite-Set Declarations", arXiv:2405.00440 (v1),
   https://arxiv.org/abs/2405.00440. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_00440.Rewriting

import Mathlib.Data.Nat.Notation

/-!
# The $\lambda$- and $\mathsf{f}$-Cube Type Systems, Restriction Satisfaction, and Type Erasure

This module defines the 8 cube rule sets of Figure `fig_par_bcube`, restriction satisfaction
judgements $\Gamma \Vdash B\,\rho$ (`RestrSat`, Figure `fig:restrsat`), the typing judgements
$\Delta \vdash^{\mathbfit{R}}_{\mathsf{f}} A : B$ and
$\Delta \vdash^{\mathbfit{R}}_{\lambda} A : B$ (`HasType`, `HasTypeF`, `HasTypeLambdaCube`,
`HasType3`, Figure `newsimplifiedtypes`), Barendregt's $\lambda$-cube variant `HasTypeBarendregt`
and their equivalence (`hasTypeLambdaCube_iff_barendregt`), type erasure `TE` (`def:te`), and
typability of pure $\lambda$-terms `IsTypable` (`typabilitydef`).

## Main declarations

- `Papers.arxiv_2405_00440.RuleSet.lambdaArrow` .. `Papers.arxiv_2405_00440.RuleSet.lambdaC`:
  the 8 rule sets of the $\lambda$- and $\mathsf{f}$-cubes (`fig_par_bcube`).
- `Papers.arxiv_2405_00440.RestrSat`: restriction satisfaction $\Gamma \Vdash B\,\rho$
  (`fig:restrsat`).
- `Papers.arxiv_2405_00440.HasType`, `Papers.arxiv_2405_00440.HasTypeF`,
  `Papers.arxiv_2405_00440.HasTypeLambdaCube`, `Papers.arxiv_2405_00440.HasType3`,
  `Papers.arxiv_2405_00440.HasTypeF3`: typing judgements of the $\mathsf{f}$- and
  $\lambda$-cubes (`newsimplifiedtypes`).
- `Papers.arxiv_2405_00440.HasTypeBarendregt`,
  `Papers.arxiv_2405_00440.hasTypeLambdaCube_iff_barendregt`: Barendregt's $\lambda$-cube
  `(weak)` equivalence (`defsystems` footnote).
- `Papers.arxiv_2405_00440.TE`, `Papers.arxiv_2405_00440.IsTypable`: type erasure and
  typability of pure untyped $\lambda$-terms (`def:te`, `typabilitydef`).

## Source correspondence

Corresponds to `main.tex` (Figures `fig_par_bcube`,
`fig:restrsat`, `newsimplifiedtypes`; Definitions `defsystems`, `def:te`, `typabilitydef`).

## Formalization Notes

None.
-/

namespace Papers.arxiv_2405_00440

public section

/-! ### The Eight Cube Rule Sets (`fig_par_bcube`) -/

namespace RuleSet

/-- $\widehat{\lambda{\rightarrow}}$ rule set: $\{(*, *)\}$. -/
def lambdaArrow : RuleSet :=
  ⟨{(.star, .star)}, by simp⟩

/-- $\widehat{\lambda 2}$ rule set: $\{(*, *), (\square, *)\}$. -/
def lambda2 : RuleSet :=
  ⟨{(.star, .star), (.box, .star)}, by simp⟩

/-- $\widehat{\lambda P}$ rule set: $\{(*, *), (*, \square)\}$. -/
def lambdaP : RuleSet :=
  ⟨{(.star, .star), (.star, .box)}, by simp⟩

/-- $\widehat{\lambda P2}$ rule set: $\{(*, *), (\square, *), (*, \square)\}$. -/
def lambdaP2 : RuleSet :=
  ⟨{(.star, .star), (.box, .star), (.star, .box)}, by simp⟩

/-- $\widehat{\lambda\underline{\omega}}$ rule set: $\{(*, *), (\square, \square)\}$. -/
def lambdaOmegaUnder : RuleSet :=
  ⟨{(.star, .star), (.box, .box)}, by simp⟩

/-- $\widehat{\lambda\omega}$ rule set: $\{(*, *), (\square, *), (\square, \square)\}$. -/
def lambdaOmega : RuleSet :=
  ⟨{(.star, .star), (.box, .star), (.box, .box)}, by simp⟩

/-- $\widehat{\lambda P\underline{\omega}}$ rule set:
$\{(*, *), (*, \square), (\square, \square)\}$. -/
def lambdaPOmegaUnder : RuleSet :=
  ⟨{(.star, .star), (.star, .box), (.box, .box)}, by simp⟩

/-- $\widehat{\lambda C}$ rule set:
$\{(*, *), (\square, *), (*, \square), (\square, \square)\}$. -/
def lambdaC : RuleSet :=
  ⟨{(.star, .star), (.box, .star), (.star, .box), (.box, .box)}, by simp⟩

lemma mem_lambdaArrow_iff {r : Rule} : r ∈ lambdaArrow ↔ r = (.star, .star) := by
  simp [lambdaArrow]

@[simp]
lemma mem_lambdaArrow_rules_iff {r : Rule} : r ∈ lambdaArrow.rules ↔ r = (.star, .star) := by
  simp [lambdaArrow]

lemma mem_lambda2_iff {r : Rule} :
    r ∈ lambda2 ↔ r = (.star, .star) ∨ r = (.box, .star) := by
  simp [lambda2]

@[simp]
lemma mem_lambda2_rules_iff {r : Rule} :
    r ∈ lambda2.rules ↔ r = (.star, .star) ∨ r = (.box, .star) := by
  simp [lambda2]

lemma mem_lambdaP_iff {r : Rule} :
    r ∈ lambdaP ↔ r = (.star, .star) ∨ r = (.star, .box) := by
  simp [lambdaP]

@[simp]
lemma mem_lambdaP_rules_iff {r : Rule} :
    r ∈ lambdaP.rules ↔ r = (.star, .star) ∨ r = (.star, .box) := by
  simp [lambdaP]

lemma mem_lambdaP2_iff {r : Rule} :
    r ∈ lambdaP2 ↔ r = (.star, .star) ∨ r = (.box, .star) ∨ r = (.star, .box) := by
  simp [lambdaP2]

@[simp]
lemma mem_lambdaP2_rules_iff {r : Rule} :
    r ∈ lambdaP2.rules ↔ r = (.star, .star) ∨ r = (.box, .star) ∨ r = (.star, .box) := by
  simp [lambdaP2]

lemma mem_lambdaOmegaUnder_iff {r : Rule} :
    r ∈ lambdaOmegaUnder ↔ r = (.star, .star) ∨ r = (.box, .box) := by
  simp [lambdaOmegaUnder]

@[simp]
lemma mem_lambdaOmegaUnder_rules_iff {r : Rule} :
    r ∈ lambdaOmegaUnder.rules ↔ r = (.star, .star) ∨ r = (.box, .box) := by
  simp [lambdaOmegaUnder]

lemma mem_lambdaOmega_iff {r : Rule} :
    r ∈ lambdaOmega ↔ r = (.star, .star) ∨ r = (.box, .star) ∨ r = (.box, .box) := by
  simp [lambdaOmega]

@[simp]
lemma mem_lambdaOmega_rules_iff {r : Rule} :
    r ∈ lambdaOmega.rules ↔ r = (.star, .star) ∨ r = (.box, .star) ∨ r = (.box, .box) := by
  simp [lambdaOmega]

lemma mem_lambdaPOmegaUnder_iff {r : Rule} :
    r ∈ lambdaPOmegaUnder ↔ r = (.star, .star) ∨ r = (.star, .box) ∨ r = (.box, .box) := by
  simp [lambdaPOmegaUnder]

@[simp]
lemma mem_lambdaPOmegaUnder_rules_iff {r : Rule} :
    r ∈ lambdaPOmegaUnder.rules ↔ r = (.star, .star) ∨ r = (.star, .box) ∨ r = (.box, .box) := by
  simp [lambdaPOmegaUnder]

lemma mem_lambdaC_iff {r : Rule} : r ∈ lambdaC := by
  rcases r with ⟨a, b⟩
  cases a <;> cases b <;> simp [lambdaC]

@[simp]
lemma mem_lambdaC_rules_iff {r : Rule} : r ∈ lambdaC.rules := by
  rcases r with ⟨a, b⟩
  cases a <;> cases b <;> simp [lambdaC]

/-- Every `RuleSet` is one of the 8 systems of Figure `fig_par_bcube`. -/
theorem eq_one_of_eight (R : RuleSet) :
    R = lambdaArrow ∨ R = lambda2 ∨ R = lambdaP ∨ R = lambdaP2 ∨
      R = lambdaOmegaUnder ∨ R = lambdaOmega ∨ R = lambdaPOmegaUnder ∨ R = lambdaC := by
  have hext : ∀ R' : RuleSet,
      ((.box, .star) ∈ R ↔ (.box, .star) ∈ R') →
      ((.star, .box) ∈ R ↔ (.star, .box) ∈ R') →
      ((.box, .box) ∈ R ↔ (.box, .box) ∈ R') → R = R' := by
    intro R' h1 h2 h3
    ext ⟨a, b⟩
    cases a <;> cases b
    · exact ⟨fun _ ↦ R'.star_mem, fun _ ↦ R.star_mem⟩
    · change (.star, .box) ∈ R ↔ (.star, .box) ∈ R'; exact h2
    · change (.box, .star) ∈ R ↔ (.box, .star) ∈ R'; exact h1
    · change (.box, .box) ∈ R ↔ (.box, .box) ∈ R'; exact h3
  by_cases h1 : (.box, .star) ∈ R <;>
    by_cases h2 : (.star, .box) ∈ R <;>
    by_cases h3 : (.box, .box) ∈ R
  · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (hext lambdaC ?_ ?_ ?_))))))) <;>
      simp [lambdaC, h1, h2, h3]
  · refine Or.inr (Or.inr (Or.inr (Or.inl (hext lambdaP2 ?_ ?_ ?_)))) <;>
      simp [lambdaP2, h1, h2, h3]
  · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      (hext lambdaOmega ?_ ?_ ?_)))))) <;>
      simp [lambdaOmega, h1, h2, h3]
  · refine Or.inr (Or.inl (hext lambda2 ?_ ?_ ?_)) <;>
      simp [lambda2, h1, h2, h3]
  · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      (hext lambdaPOmegaUnder ?_ ?_ ?_))))))) <;>
      simp [lambdaPOmegaUnder, h1, h2, h3]
  · refine Or.inr (Or.inr (Or.inl (hext lambdaP ?_ ?_ ?_))) <;>
      simp [lambdaP, h1, h2, h3]
  · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      (hext lambdaOmegaUnder ?_ ?_ ?_))))) <;>
      simp [lambdaOmegaUnder, h1, h2, h3]
  · refine Or.inl (hext lambdaArrow ?_ ?_ ?_) <;>
      simp [lambdaArrow, h1, h2, h3]

end RuleSet

/-! ### Restriction Satisfaction Judgements (`fig:restrsat`) -/

/-- Restriction satisfaction judgement $\Gamma \Vdash B\,\rho$ from Figure `fig:restrsat`. -/
inductive RestrSat : RContext → Term → Restriction → Prop
  /-- Rule `(ref)`: $\varepsilon \Vdash B\,\overline{\in}\{A_1, \dots, A_n\}$ when $B =_\beta A_i$
  for some $i \in 1..n$. -/
  | ref {B : Term} {ρ : Restriction} {a : Term} :
      a ∈ ρ → Term.BetaConv B a → RestrSat [] B ρ
  /-- Rule `(ctR)`: $x\,\overline{\in}\{A_1, \dots, A_n\}, \Gamma \Vdash B\,\rho$ when
  $x \notin \mathrm{vars}(\Gamma)$ and $\Gamma[x := A_i] \Vdash B[x := A_i]\,\rho[x := A_i]$
  for all $i \in 1..n$. -/
  | ctR {γ : RDecl} {Γ : RContext} {B : Term} {ρ : Restriction} :
      γ.var ∉ Γ.vars →
      (∀ a ∈ γ.restr,
        RestrSat (RContext.subst Γ γ.var a) (B.subst γ.var a) (Restriction.subst ρ γ.var a)) →
      RestrSat (γ :: Γ) B ρ

@[simp]
lemma restrSat_nil_iff {B : Term} {ρ : Restriction} :
    RestrSat [] B ρ ↔ ∃ a ∈ ρ, Term.BetaConv B a := by
  constructor
  · intro h
    cases h with
    | ref ha hconv => exact ⟨_, ha, hconv⟩
  · rintro ⟨a, ha, hconv⟩
    exact .ref ha hconv

lemma restrSat_nil_singleton_iff {B C : Term} :
    RestrSat [] B {C} ↔ Term.BetaConv B C := by
  simp

@[simp]
lemma restrSat_cons_iff {γ : RDecl} {Γ : RContext} {B : Term} {ρ : Restriction} :
    RestrSat (γ :: Γ) B ρ ↔
      γ.var ∉ Γ.vars ∧
      ∀ a ∈ γ.restr,
        RestrSat (RContext.subst Γ γ.var a) (B.subst γ.var a) (Restriction.subst ρ γ.var a) := by
  constructor
  · intro h
    cases h with
    | ctR hnot hsub => exact ⟨hnot, hsub⟩
  · rintro ⟨hnot, hsub⟩
    exact .ctR hnot hsub

/-! ### Typing Judgements of the $\lambda$- and $\mathsf{f}$-Cubes (`newsimplifiedtypes`) -/

/-- Typing judgement for both the $\lambda$-cube (`isFCube = false`) and the $\mathsf{f}$-cube
(`isFCube = true`) in rule system `R`, from Figure `newsimplifiedtypes`. -/
inductive HasType (isFCube : Bool) (R : RuleSet) : Context → Term → Term → Prop
  /-- `(axiom)`: $\varepsilon \vdash^{\mathbfit{R}} * : \square$. -/
  | ax : HasType isFCube R [] (Term.sort .star) (Term.sort .box)
  /-- `(weak)`: if $\Delta, \delta \vdash^{\mathbfit{R}} A : B$ and
  $\Delta \vdash^{\mathbfit{R}} C : D$, then $\Delta, \delta \vdash^{\mathbfit{R}} C : D$. -/
  | weak {Δ : Context} {δ : Decl} {A B C D : Term} :
      HasType isFCube R (Δ.snoc δ) A B →
      HasType isFCube R Δ C D →
      HasType isFCube R (Δ.snoc δ) C D
  /-- `(start)`: $\Delta, x^\varsigma\,\rho : A \vdash^{\mathbfit{R}} x^\varsigma : A$. -/
  | start {Δ : Context} {x : Var} {ρ : Restriction} {A : Term} :
      x ∉ Δ.vars →
      HasType isFCube R Δ A (Term.sort x.sort) →
      (isFCube = true → ρ.Nonempty → ∀ b ∈ ρ, HasType isFCube R Δ b A) →
      (isFCube = false → ρ = diamond) →
      HasType isFCube R (Δ.snoc ⟨x, ρ, A⟩) (Term.var x) A
  /-- `(\Pi)`: $\Delta \vdash^{\mathbfit{R}} \Pi (x\,\rho : A).\, B : \varsigma$. -/
  | pi {Δ : Context} {x : Var} {ρ : Restriction} {A B : Term} {ς ς' : CubeSort} :
      HasType isFCube R (Δ.snoc ⟨x, ρ, A⟩) B (Term.sort ς) →
      HasType isFCube R Δ A (Term.sort ς') →
      (ς', ς) ∈ R →
      HasType isFCube R Δ (Term.bind .pi x ρ A B) (Term.sort ς)
  /-- `(\lambda)`: $\Delta \vdash^{\mathbfit{R}} \lambda \delta.\, B' : \Pi \delta.\, B$. -/
  | lam {Δ : Context} {δ : Decl} {B' B : Term} {ς : CubeSort} :
      HasType isFCube R (Δ.snoc δ) B' B →
      HasType isFCube R Δ (Term.bind .pi δ.var δ.restr δ.type B) (Term.sort ς) →
      HasType isFCube R Δ (Term.bind .lam δ.var δ.restr δ.type B')
        (Term.bind .pi δ.var δ.restr δ.type B)
  /-- `(app)`: $\Delta \vdash^{\mathbfit{R}} F\,A : B[x := A]$. -/
  | app {Δ : Context} {x : Var} {ρ : Restriction} {F A C B : Term} :
      HasType isFCube R Δ F (Term.bind .pi x ρ C B) →
      HasType isFCube R Δ A C →
      (isFCube = true → ρ.Nonempty → RestrSat (rdec Δ) A ρ) →
      HasType isFCube R Δ (Term.app F A) (B.subst x A)
  /-- `(conv)`: $\Delta \vdash^{\mathbfit{R}} A : C$ from $\Delta \vdash^{\mathbfit{R}} A : B$,
  $\Delta \vdash^{\mathbfit{R}} C : \varsigma$, and $\mathrm{rdec}(\Delta) \Vdash B\,\{C\}$. -/
  | conv {Δ : Context} {A B C : Term} {ς : CubeSort} :
      HasType isFCube R Δ A B →
      HasType isFCube R Δ C (Term.sort ς) →
      (isFCube = true → RestrSat (rdec Δ) B {C}) →
      (isFCube = false → Term.BetaConv B C) →
      HasType isFCube R Δ A C

/-- The $\mathsf{f}$-cube typing judgement $\Delta \vdash^{\mathbfit{R}}_{\mathsf{f}} A : B$. -/
abbrev HasTypeF (R : RuleSet) (Δ : Context) (A B : Term) : Prop :=
  HasType true R Δ A B

/-- The $\lambda$-cube typing judgement
$\Delta \vdash^{\mathbfit{R}}_{\lambda} A : B$. -/
abbrev HasTypeLambdaCube (R : RuleSet) (Δ : Context) (A B : Term) : Prop :=
  HasType false R Δ A B

/-- Chained typing judgement $\Delta \vdash^{\mathbfit{R}} A : B : C$. -/
def HasType3 (isFCube : Bool) (R : RuleSet) (Δ : Context) (A B C : Term) : Prop :=
  HasType isFCube R Δ A B ∧ HasType isFCube R Δ B C

/-- Chained $\mathsf{f}$-cube typing judgement
$\Delta \vdash^{\mathbfit{R}}_{\mathsf{f}} A : B : C$. -/
abbrev HasTypeF3 (R : RuleSet) (Δ : Context) (A B C : Term) : Prop :=
  HasType3 true R Δ A B C

/-- Legality of a typing context $\Delta$ in $\lambda^{\mathbfit{R}}$ (`defsystems`). -/
def IsLegalCtx (isFCube : Bool) (R : RuleSet) (Δ : Context) : Prop :=
  ∃ A B : Term, HasType isFCube R Δ A B

/-- A term $A$ is a $\Delta$-term (`defsystems`) iff $\Delta \vdash A : B$ or $\Delta \vdash B : A$
for some $B$. -/
def IsDeltaTerm (isFCube : Bool) (R : RuleSet) (Δ : Context) (A : Term) : Prop :=
  ∃ B : Term, HasType isFCube R Δ A B ∨ HasType isFCube R Δ B A

lemma hasType3_def (isFCube : Bool) (R : RuleSet) (Δ : Context) (A B C : Term) :
    HasType3 isFCube R Δ A B C =
      (HasType isFCube R Δ A B ∧ HasType isFCube R Δ B C) := by rfl

lemma isLegalCtx_def (isFCube : Bool) (R : RuleSet) (Δ : Context) :
    IsLegalCtx isFCube R Δ = ∃ A B : Term, HasType isFCube R Δ A B := by rfl

lemma isDeltaTerm_def (isFCube : Bool) (R : RuleSet) (Δ : Context) (A : Term) :
    IsDeltaTerm isFCube R Δ A =
      ∃ B : Term, HasType isFCube R Δ A B ∨ HasType isFCube R Δ B A := by
  rfl

lemma isLegalCtx_nil (isFCube : Bool) (R : RuleSet) : IsLegalCtx isFCube R [] :=
  ⟨Term.sort .star, Term.sort .box, .ax⟩

lemma hasType_isLegalCtx {isFCube : Bool} {R : RuleSet} {Δ : Context} {A B : Term}
    (h : HasType isFCube R Δ A B) : IsLegalCtx isFCube R Δ :=
  ⟨A, B, h⟩

lemma hasType_weak_legal {isFCube : Bool} {R : RuleSet} {Δ : Context} {δ : Decl} {C D : Term}
    (hΔ : IsLegalCtx isFCube R (Δ.snoc δ)) (hCD : HasType isFCube R Δ C D) :
    HasType isFCube R (Δ.snoc δ) C D :=
  let ⟨_, _, h⟩ := hΔ
  .weak h hCD

/-! ### Equivalence with Barendregt's $\lambda$-Cube `(weak)` Rule (`defsystems` Footnote) -/

private lemma exists_rawList (ρ : Finset Term) :
    ∃ l : List RawTerm, ∀ t : Term, t ∈ ρ ↔ ∃ a ∈ l, Quotient.mk AlphaEq.setoid a = t := by
  classical
  induction ρ using Finset.induction_on with
  | empty => exact ⟨[], fun t ↦ by simp⟩
  | @insert u s _ ih =>
    obtain ⟨ru, hru⟩ := Quotient.exists_rep u
    rcases ih with ⟨ls, hls⟩
    refine ⟨ru :: ls, fun t ↦ ?_⟩
    simp only [Finset.mem_insert, List.mem_cons]
    constructor
    · rintro (rfl | hts)
      · exact ⟨ru, Or.inl rfl, hru⟩
      · rcases (hls t).mp hts with ⟨a, ha, rfl⟩
        exact ⟨a, Or.inr ha, rfl⟩
    · rintro ⟨a, rfl | ha, rfl⟩
      · exact Or.inl hru
      · exact Or.inr ((hls _).mpr ⟨a, ha, rfl⟩)

private def RawTerm.isDiamondOnly : RawTerm → Bool
  | .sort _ | .var _ => true
  | .app A B => A.isDiamondOnly && B.isDiamondOnly
  | .bind _ _ ρ A B => ρ.isEmpty && A.isDiamondOnly && B.isDiamondOnly

private lemma RawTerm.isDiamondOnly_perm (π : VarPerm) (r : RawTerm) :
    (r.perm π).isDiamondOnly = r.isDiamondOnly := by
  induction r using RawTerm.recOn_strong with
  | hsort s => simp [RawTerm.perm_sort, RawTerm.isDiamondOnly]
  | hvar v => simp [RawTerm.perm_var, RawTerm.isDiamondOnly]
  | happ A B ihA ihB => simp [RawTerm.perm_app, RawTerm.isDiamondOnly, ihA, ihB]
  | hbind b x ρ A B _ ihA ihB =>
    cases ρ <;> simp [RawTerm.perm_bind, RawTerm.isDiamondOnly, ihA, ihB]

private lemma RawTerm.isDiamondOnly_alphaEq_aux :
    ∀ n : ℕ, ∀ r₁ r₂ : RawTerm, r₁.size ≤ n → AlphaEq r₁ r₂ →
      r₁.isDiamondOnly = r₂.isDiamondOnly := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro r₁ r₂ hsz h
    cases h with
    | sort _ | var _ => rfl
    | @app A₁ A₂ B₁ B₂ hA hB =>
      simp only [RawTerm.size_app] at hsz
      simp only [RawTerm.isDiamondOnly]
      rw [ih A₁.size (by omega) A₁ A₂ (Nat.le_refl _) hA,
        ih B₁.size (by omega) B₁ B₂ (Nat.le_refl _) hB]
    | @bind b x₁ x₂ ρ₁ ρ₂ A₁ A₂ B₁ B₂ L _ hρ₁ hρ₂ hA hB =>
      simp only [RawTerm.size_bind] at hsz
      have hAeq := ih A₁.size (by omega) A₁ A₂ (Nat.le_refl _) hA
      obtain ⟨z, hz⟩ := exists_fresh_nat L
      have hBeq := ih (RawTerm.swapVar x₁ (Var.mk x₁.sort z) B₁).size
        (by simp; omega) _ _ (Nat.le_refl _) (hB z hz)
      simp only [RawTerm.swapVar_def, RawTerm.isDiamondOnly_perm] at hBeq
      have hrempty : ρ₁.isEmpty = ρ₂.isEmpty := by
        cases ρ₁ <;> cases ρ₂
        · rfl
        · rcases alphaEqSub_iff.mp hρ₂ _ List.mem_cons_self with ⟨_, ha, _⟩; cases ha
        · rcases alphaEqSub_iff.mp hρ₁ _ List.mem_cons_self with ⟨_, hb, _⟩; cases hb
        · rfl
      simp [RawTerm.isDiamondOnly, hrempty, hAeq, hBeq]

private lemma RawTerm.isDiamondOnly_alphaEq {r₁ r₂ : RawTerm} (h : AlphaEq r₁ r₂) :
    r₁.isDiamondOnly = r₂.isDiamondOnly :=
  RawTerm.isDiamondOnly_alphaEq_aux r₁.size r₁ r₂ (Nat.le_refl _) h

/-- Predicate expressing that a `Term` contains only null ($\diamond$) restrictions. -/
def Term.IsDiamondOnly : Term → Prop :=
  Quotient.lift (fun r ↦ r.isDiamondOnly = true) fun _ _ h ↦
    propext (by rw [RawTerm.isDiamondOnly_alphaEq h])

private lemma isDiamondOnly_sort (s : CubeSort) : (Term.sort s).IsDiamondOnly := by
  rw [Term.IsDiamondOnly, Term.sort_mk, Quotient.lift_mk]; rfl

private lemma isDiamondOnly_var (v : Var) : (Term.var v).IsDiamondOnly := by
  rw [Term.IsDiamondOnly, Term.var_mk, Quotient.lift_mk]; rfl

private lemma isDiamondOnly_app_iff {A B : Term} :
    (Term.app A B).IsDiamondOnly ↔ A.IsDiamondOnly ∧ B.IsDiamondOnly := by
  induction A using Quotient.inductionOn with | h rA =>
  induction B using Quotient.inductionOn with | h rB =>
    dsimp only [Term.IsDiamondOnly]
    rw [Term.app_mk, Quotient.lift_mk, Quotient.lift_mk, Quotient.lift_mk]
    simp [RawTerm.isDiamondOnly]

private lemma isDiamondOnly_bind_iff {b : Binder} {x : Var} {ρ : Finset Term} {A B : Term} :
    (Term.bind b x ρ A B).IsDiamondOnly ↔ ρ = diamond ∧ A.IsDiamondOnly ∧ B.IsDiamondOnly := by
  induction A using Quotient.inductionOn with | h rA =>
  induction B using Quotient.inductionOn with | h rB =>
    obtain ⟨l, hl⟩ := exists_rawList ρ
    dsimp only [Term.IsDiamondOnly]
    rw [Term.bind_mk b x hl rA rB, Quotient.lift_mk, Quotient.lift_mk, Quotient.lift_mk]
    have hrem : l.isEmpty = true ↔ ρ = diamond := by
      cases l with
      | nil =>
        simp only [List.isEmpty_nil, true_iff]
        ext t
        constructor
        · intro ht
          rcases (hl t).mp ht with ⟨_, ha, _⟩
          cases ha
        · intro ht
          exact absurd ht (Finset.notMem_empty t)
      | cons a as =>
        simp only [List.isEmpty_cons, Bool.false_eq_true, false_iff]
        intro h
        have hmem : Quotient.mk AlphaEq.setoid a ∈ ρ := (hl _).mpr ⟨a, List.mem_cons_self, rfl⟩
        rw [h] at hmem
        exact Finset.notMem_empty _ hmem
    simp [RawTerm.isDiamondOnly, hrem, and_assoc]

private lemma isDiamondOnly_subst {M N : Term} (hM : M.IsDiamondOnly) (hN : N.IsDiamondOnly)
    (x : Var) : (M.subst x N).IsDiamondOnly := by
  induction M using Term.recOn_fresh (insert x N.freeVars) with
  | hsort _ => simp [isDiamondOnly_sort]
  | hvar v =>
    rw [Term.subst_var]
    split_ifs
    · exact hN
    · exact isDiamondOnly_var v
  | happ A B ihA ihB =>
    rw [isDiamondOnly_app_iff] at hM
    rw [Term.subst_app, isDiamondOnly_app_iff]
    exact ⟨ihA hM.1, ihB hM.2⟩
  | hbind b y ρ A B hy _ ihA ihB =>
    have hyx : y ≠ x := fun h ↦ hy (by simp [h])
    have hyN : y ∉ N.freeVars := fun h ↦ hy (by simp [h])
    rw [isDiamondOnly_bind_iff] at hM
    rcases hM with ⟨rfl, hA, hB⟩
    have hdiam : (Finset.image (fun a ↦ a.subst x N) diamond) = diamond := Finset.image_empty _
    rw [Term.subst_bind b hyx hyN, hdiam, isDiamondOnly_bind_iff]
    exact ⟨rfl, ihA hA, ihB hB⟩

/-- Barendregt's $\lambda$-cube typing judgement (`Barendregt:HLCS-1992`), using the standard
`(weak)` rule rather than `HasType.weak`. -/
inductive HasTypeBarendregt (R : RuleSet) : Context → Term → Term → Prop
  /-- `(axiom)`: $\varepsilon \vdash^{\mathbfit{R}} * : \square$. -/
  | ax : HasTypeBarendregt R [] (Term.sort .star) (Term.sort .box)
  /-- Barendregt `(weak)`: if $\Delta \vdash C : D$, $\Delta \vdash A : x.\mathrm{sort}$, and
  $x \notin \mathrm{vars}(\Delta)$, then $\Delta, (x\,\diamond : A) \vdash C : D$. -/
  | weak {Δ : Context} {x : Var} {A C D : Term} :
      x ∉ Δ.vars →
      HasTypeBarendregt R Δ C D →
      HasTypeBarendregt R Δ A (Term.sort x.sort) →
      HasTypeBarendregt R (Δ.snoc (Decl.ofVar x A)) C D
  /-- `(start)`: $\Delta, (x\,\diamond : A) \vdash x : A$. -/
  | start {Δ : Context} {x : Var} {A : Term} :
      x ∉ Δ.vars →
      HasTypeBarendregt R Δ A (Term.sort x.sort) →
      HasTypeBarendregt R (Δ.snoc (Decl.ofVar x A)) (Term.var x) A
  /-- `(\Pi)`: $\Delta \vdash \Pi (x\,\diamond : A).\, B : \varsigma$. -/
  | pi {Δ : Context} {x : Var} {A B : Term} {ς ς' : CubeSort} :
      HasTypeBarendregt R (Δ.snoc (Decl.ofVar x A)) B (Term.sort ς) →
      HasTypeBarendregt R Δ A (Term.sort ς') →
      (ς', ς) ∈ R →
      HasTypeBarendregt R Δ (Term.bind .pi x diamond A B) (Term.sort ς)
  /-- `(\lambda)`: $\Delta \vdash \lambda (x\,\diamond : A).\, B' : \Pi (x\,\diamond : A).\, B$. -/
  | lam {Δ : Context} {x : Var} {A B' B : Term} {ς : CubeSort} :
      HasTypeBarendregt R (Δ.snoc (Decl.ofVar x A)) B' B →
      HasTypeBarendregt R Δ (Term.bind .pi x diamond A B) (Term.sort ς) →
      HasTypeBarendregt R Δ (Term.bind .lam x diamond A B') (Term.bind .pi x diamond A B)
  /-- `(app)`: $\Delta \vdash F\,A : B[x := A]$. -/
  | app {Δ : Context} {x : Var} {F A C B : Term} :
      HasTypeBarendregt R Δ F (Term.bind .pi x diamond C B) →
      HasTypeBarendregt R Δ A C →
      HasTypeBarendregt R Δ (Term.app F A) (B.subst x A)
  /-- `(conv)`: $\Delta \vdash A : C$. -/
  | conv {Δ : Context} {A B C : Term} {ς : CubeSort} :
      HasTypeBarendregt R Δ A B →
      HasTypeBarendregt R Δ C (Term.sort ς) →
      Term.BetaConv B C →
      HasTypeBarendregt R Δ A C

private lemma hasTypeLambdaCube_diamond {R : RuleSet} {Δ : Context} {M T : Term}
    (h : HasTypeLambdaCube R Δ M T) :
    (∀ δ ∈ Δ, δ.restr = diamond) ∧ M.IsDiamondOnly ∧ T.IsDiamondOnly := by
  induction h with
  | ax => exact ⟨fun _ hm ↦ (by cases hm), isDiamondOnly_sort _, isDiamondOnly_sort _⟩
  | weak _ _ ih₁ ih₂ => exact ⟨ih₁.1, ih₂.2.1, ih₂.2.2⟩
  | @start Δ x ρ A _ _ _ hρ ihA _ =>
    have hρ' : ρ = diamond := hρ rfl
    refine ⟨fun δ hm ↦ ?_, isDiamondOnly_var x, ihA.2.1⟩
    simp only [Context.snoc_eq_append, List.mem_append, List.mem_singleton] at hm
    rcases hm with hmem | rfl
    · exact ihA.1 δ hmem
    · exact hρ'
  | @pi Δ x ρ A B ς ς' _ _ _ ihB ihA =>
    have hρ : ρ = diamond := ihB.1 ⟨x, ρ, A⟩ (by simp)
    refine ⟨ihA.1, ?_, isDiamondOnly_sort ς⟩
    rw [isDiamondOnly_bind_iff]
    exact ⟨hρ, ihA.2.1, ihB.2.1⟩
  | @lam Δ δ B' B ς _ _ ihB' ihPi =>
    have hδ : δ.restr = diamond := ihB'.1 δ (by simp)
    have hPiD := ihPi.2.1
    rw [isDiamondOnly_bind_iff] at hPiD
    refine ⟨ihPi.1, ?_, ihPi.2.1⟩
    rw [isDiamondOnly_bind_iff]
    exact ⟨hδ, hPiD.2.1, ihB'.2.1⟩
  | @app Δ x ρ F A C B _ _ _ ihF ihA =>
    have hPi := ihF.2.2
    rw [isDiamondOnly_bind_iff] at hPi
    refine ⟨ihF.1, ?_, isDiamondOnly_subst hPi.2.2 ihA.2.1 x⟩
    rw [isDiamondOnly_app_iff]
    exact ⟨ihF.2.1, ihA.2.1⟩
  | conv _ _ _ _ ih₁ ih₂ => exact ⟨ih₁.1, ih₁.2.1, ih₂.2.1⟩

private lemma hasTypeBarendregt_snoc_inv {R : RuleSet} {Δ : Context} {δ : Decl} {M T : Term}
    (h : HasTypeBarendregt R (Δ.snoc δ) M T) :
    δ.var ∉ Δ.vars ∧ δ.restr = diamond ∧
      HasTypeBarendregt R Δ δ.type (Term.sort δ.var.sort) := by
  have aux : ∀ Δ₀ M₀ T₀, HasTypeBarendregt R Δ₀ M₀ T₀ → ∀ Δ' δ', Δ₀ = Δ'.snoc δ' →
      δ'.var ∉ Δ'.vars ∧ δ'.restr = diamond ∧
        HasTypeBarendregt R Δ' δ'.type (Term.sort δ'.var.sort) := by
    intro Δ₀ M₀ T₀ h
    induction h with
    | ax =>
      intro Δ' δ' hΔ
      rw [Context.snoc_eq_append] at hΔ
      simp at hΔ
    | @weak Δ₀ x A C D hnot _ hA _ _ =>
      intro Δ' δ' hΔ
      simp only [Context.snoc_eq_append] at hΔ
      have hlen : Δ₀.length = Δ'.length := by
        have := congrArg List.length hΔ
        simp only [List.length_append, List.length_cons, List.length_nil] at this
        omega
      have hδ := List.singleton_inj.mp (List.append_inj_right hΔ hlen)
      obtain rfl := List.append_inj_left hΔ hlen
      subst hδ
      simp only [Decl.ofVar_var, Decl.ofVar_restr, Decl.ofVar_type]
      exact ⟨hnot, trivial, hA⟩
    | @start Δ₀ x A hnot hA _ =>
      intro Δ' δ' hΔ
      simp only [Context.snoc_eq_append] at hΔ
      have hlen : Δ₀.length = Δ'.length := by
        have := congrArg List.length hΔ
        simp only [List.length_append, List.length_cons, List.length_nil] at this
        omega
      have hδ := List.singleton_inj.mp (List.append_inj_right hΔ hlen)
      obtain rfl := List.append_inj_left hΔ hlen
      subst hδ
      simp only [Decl.ofVar_var, Decl.ofVar_restr, Decl.ofVar_type]
      exact ⟨hnot, trivial, hA⟩
    | pi _ _ _ _ ih₂ => intro Δ' δ' hΔ; exact ih₂ Δ' δ' hΔ
    | lam _ _ _ ih₂ => intro Δ' δ' hΔ; exact ih₂ Δ' δ' hΔ
    | app _ _ ih₁ _ => intro Δ' δ' hΔ; exact ih₁ Δ' δ' hΔ
    | conv _ _ _ ih₁ _ => intro Δ' δ' hΔ; exact ih₁ Δ' δ' hΔ
  exact aux (Δ.snoc δ) M T h Δ δ rfl

/-- Footnote in Definition `defsystems`: the paper's $\lambda$-cube typing judgement is equivalent
to Barendregt's `(weak)`-based formalisation (`Barendregt:HLCS-1992`). -/
theorem hasTypeLambdaCube_iff_barendregt {R : RuleSet} {Δ : Context} {A B : Term} :
    HasTypeLambdaCube R Δ A B ↔ HasTypeBarendregt R Δ A B := by
  constructor
  · intro h
    induction h with
    | ax => exact .ax
    | @weak Δ δ A B C D _ _ ih₁ ih₂ =>
      obtain ⟨hnot, hρ, htype⟩ := hasTypeBarendregt_snoc_inv ih₁
      have hδ : δ = Decl.ofVar δ.var δ.type := by
        rw [Decl.ofVar_def]
        exact Decl.ext rfl hρ rfl
      rw [hδ]
      exact .weak hnot ih₂ htype
    | @start Δ x ρ A hnot _ _ hρ ihA _ =>
      have hρ' : ρ = diamond := hρ rfl
      subst hρ'
      rw [← Decl.ofVar_def x A]
      exact .start hnot ihA
    | @pi Δ x ρ A B ς ς' _ _ hR ihB ihA =>
      obtain ⟨_, hρ, _⟩ := hasTypeBarendregt_snoc_inv ihB
      dsimp at hρ
      subst hρ
      rw [← Decl.ofVar_def x A] at ihB
      exact .pi ihB ihA hR
    | @lam Δ δ B' B ς _ _ ihB' ihPi =>
      obtain ⟨_, hρ, _⟩ := hasTypeBarendregt_snoc_inv ihB'
      have hδ : δ = Decl.ofVar δ.var δ.type := by
        rw [Decl.ofVar_def]
        exact Decl.ext rfl hρ rfl
      rw [hδ] at ihB'
      change HasTypeBarendregt R Δ (Term.bind .pi δ.var δ.restr δ.type B) (Term.sort ς) at ihPi
      rw [hρ] at ihPi ⊢
      exact .lam ihB' ihPi
    | @app Δ x ρ F A C B hF _ _ ihF ihA =>
      have hρ : ρ = diamond := by
        have hd := (hasTypeLambdaCube_diamond hF).2.2
        rw [isDiamondOnly_bind_iff] at hd
        exact hd.1
      subst hρ
      exact .app ihF ihA
    | conv _ _ _ hconv ih₁ ih₂ => exact .conv ih₁ ih₂ (hconv rfl)
  · intro h
    induction h with
    | ax => exact .ax
    | @weak Δ x A C D hnot _ _ ihC ihA =>
      rw [Decl.ofVar_def]
      exact .weak (.start hnot ihA (fun hc ↦ by cases hc) fun _ ↦ rfl) ihC
    | @start Δ x A hnot _ ihA =>
      rw [Decl.ofVar_def]
      exact .start hnot ihA (fun hc ↦ by cases hc) fun _ ↦ rfl
    | @pi Δ x A B ς ς' _ _ hR ihB ihA =>
      rw [Decl.ofVar_def] at ihB
      exact .pi ihB ihA hR
    | @lam Δ x A B' B ς _ _ ihB' ihPi =>
      rw [Decl.ofVar_def] at ihB'
      exact .lam (δ := ⟨x, diamond, A⟩) ihB' ihPi
    | app _ _ ihF ihA => exact .app ihF ihA fun hc ↦ by cases hc
    | conv _ _ hconv ih₁ ih₂ => exact .conv ih₁ ih₂ (fun hc ↦ by cases hc) fun _ ↦ hconv

/-! ### Type Erasure (`def:te`) and Typability (`typabilitydef`) -/

private def rawTE : RawTerm → LTerm
  | .sort _ => LTerm.lam 0 (LTerm.var 0)
  | .var (.star n) => LTerm.var n
  | .var (.box _) => LTerm.lam 0 (LTerm.var 0)
  | .app A B => if B.sharp = 0 then LTerm.app (rawTE A) (rawTE B) else rawTE A
  | .bind .lam (.star n) _ _ B => LTerm.lam n (rawTE B)
  | .bind .lam (.box _) _ _ B => rawTE B
  | .bind .pi _ _ _ _ => LTerm.lam 0 (LTerm.var 0)

private lemma lterm_id_perm (p : Equiv.Perm ℕ) :
    (LTerm.lam 0 (LTerm.var 0)).perm p = LTerm.lam 0 (LTerm.var 0) := by
  rw [LTerm.perm_lam, LTerm.perm_var]
  by_cases h0 : p 0 = 0
  · simp [h0]
  · rw [LTerm.lam_alpha (p 0) 0 (LTerm.var (p 0)) (Or.inr (by simp [Ne.symm h0]))]
    simp

private lemma rawTE_perm (π : VarPerm) (r : RawTerm) :
    rawTE (r.perm π) = (rawTE r).perm π.starPerm := by
  induction r using RawTerm.recOn_strong with
  | hsort s =>
    simp only [RawTerm.perm_sort, rawTE]
    exact (lterm_id_perm π.starPerm).symm
  | hvar v =>
    cases v with
    | star n => simp [RawTerm.perm_var, rawTE]
    | box n =>
      simp only [RawTerm.perm_var, rawTE]
      exact (lterm_id_perm π.starPerm).symm
  | happ A B ihA ihB =>
    simp only [RawTerm.perm_app, rawTE, RawTerm.sharp_perm]
    split_ifs <;> simp [ihA, ihB]
  | hbind b x ρ A B _ _ ihB =>
    cases b with
    | lam =>
      cases x with
      | star n => simp [RawTerm.perm_bind, rawTE, ihB]
      | box n => simp [RawTerm.perm_bind, rawTE, ihB]
    | pi =>
      simp only [RawTerm.perm_bind, rawTE]
      exact (lterm_id_perm π.starPerm).symm

private lemma rawTE_alphaEq_aux :
    ∀ n : ℕ, ∀ r₁ r₂ : RawTerm, r₁.size ≤ n → AlphaEq r₁ r₂ → rawTE r₁ = rawTE r₂ := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro r₁ r₂ hsz h
    cases h with
    | sort _ | var _ => rfl
    | @app A₁ A₂ B₁ B₂ hA hB =>
      simp only [RawTerm.size_app] at hsz
      have hAeq := ih A₁.size (by omega) A₁ A₂ (Nat.le_refl _) hA
      have hBeq := ih B₁.size (by omega) B₁ B₂ (Nat.le_refl _) hB
      simp only [rawTE, AlphaEq.sharp_eq hB]
      split_ifs <;> simp [hAeq, hBeq]
    | @bind b x₁ x₂ ρ₁ ρ₂ A₁ A₂ B₁ B₂ L hs _ _ _ hB =>
      simp only [RawTerm.size_bind] at hsz
      cases b with
      | pi => rfl
      | lam =>
        cases x₁ with
        | star n₀ =>
          cases x₂ with
          | box _ => simp at hs
          | star m₀ =>
            let avoid := L ++
              (rawTE B₁).freeVars.toList ++ (rawTE B₂).freeVars.toList
            obtain ⟨z, hz⟩ := exists_fresh_nat avoid
            have hzL : z ∉ L := fun h ↦ hz (by simp [avoid, h])
            have hz₁ : z ∉ (rawTE B₁).freeVars := fun h ↦ hz (by simp [avoid, h])
            have hz₂ : z ∉ (rawTE B₂).freeVars := fun h ↦ hz (by simp [avoid, h])
            have hsw := ih (RawTerm.swapVar (.star n₀) (.star z) B₁).size
              (by simp; omega) _ _ (Nat.le_refl _) (hB z hzL)
            simp only [Var.sort_star, Var.mk_star, RawTerm.swapVar_def, rawTE_perm] at hsw
            have hsp : ∀ a b : ℕ,
                (VarPerm.swap (.star a) (.star b)).starPerm = Equiv.swap a b := by
              intro a b; ext k
              have happ : Var.star ((VarPerm.swap (.star a) (.star b)).starPerm k) =
                  (VarPerm.swap (.star a) (.star b)).apply (.star k) :=
                (VarPerm.apply_star _ k).symm
              by_cases hka : k = a
              · subst hka
                rw [VarPerm.swap_apply_left (x := .star k) (y := .star b) rfl] at happ
                simpa [Equiv.swap_apply_left] using congrArg Var.idx happ
              · by_cases hkb : k = b
                · subst hkb
                  rw [VarPerm.swap_apply_right (x := .star a) (y := .star k) rfl] at happ
                  simpa [Equiv.swap_apply_right] using congrArg Var.idx happ
                · rw [VarPerm.swap_apply_of_ne (by simp [hka]) (by simp [hkb])] at happ
                  simpa [Equiv.swap_apply_of_ne_of_ne hka hkb] using congrArg Var.idx happ
            rw [hsp n₀ z, hsp m₀ z, ← LTerm.swapVar_def, ← LTerm.swapVar_def] at hsw
            simp only [rawTE]
            rw [LTerm.lam_alpha n₀ z (rawTE B₁) (Or.inr hz₁),
              LTerm.lam_alpha m₀ z (rawTE B₂) (Or.inr hz₂), hsw]
        | box n₀ =>
          cases x₂ with
          | star _ => simp at hs
          | box m₀ =>
            obtain ⟨z, hz⟩ := exists_fresh_nat L
            have hsw := ih (RawTerm.swapVar (.box n₀) (.box z) B₁).size
              (by simp; omega) _ _ (Nat.le_refl _) (hB z hz)
            simp only [Var.sort_box, Var.mk_box, RawTerm.swapVar_def, rawTE_perm] at hsw
            have hsp : ∀ a b : ℕ, (VarPerm.swap (.box a) (.box b)).starPerm = 1 := by
              intro a b; ext k
              have happ : Var.star ((VarPerm.swap (.box a) (.box b)).starPerm k) =
                  (VarPerm.swap (.box a) (.box b)).apply (.star k) :=
                (VarPerm.apply_star _ k).symm
              rw [VarPerm.swap_apply_ne_sort (x := .box a) (y := .box b) (by simp)] at happ
              simpa using congrArg Var.idx happ
            rw [hsp n₀ z, hsp m₀ z] at hsw
            simpa [rawTE] using hsw

private lemma rawTE_alphaEq {r₁ r₂ : RawTerm} (h : AlphaEq r₁ r₂) : rawTE r₁ = rawTE r₂ :=
  rawTE_alphaEq_aux r₁.size r₁ r₂ (Nat.le_refl _) h

private lemma sharp_mk (r : RawTerm) :
    Term.sharp (Quotient.mk AlphaEq.setoid r) = r.sharp := by
  induction r using RawTerm.recOn_strong with
  | hsort s => rw [← Term.sort_mk, Term.sharp_sort]; rfl
  | hvar v => rw [← Term.var_mk, Term.sharp_var]; rfl
  | happ A B ihA _ => rw [← Term.app_mk, Term.sharp_app, ihA]; rfl
  | hbind b x ρ A B _ _ ihB =>
    classical
    let s : Finset Term := ρ.toFinset.image (Quotient.mk AlphaEq.setoid)
    have hl : ∀ t, t ∈ s ↔ ∃ a ∈ ρ, Quotient.mk AlphaEq.setoid a = t := by
      intro t; simp [s]
    rw [← Term.bind_mk b x hl A B, Term.sharp_bind, ihB]
    rfl

/-- Type erasure $\mathrm{TE} : \mathrm{Term} \to \mathrm{LTerm}$ (`def:te`). -/
def TE : Term → LTerm :=
  Quotient.lift rawTE fun _ _ h ↦ rawTE_alphaEq h

@[simp]
lemma TE_var_star (n : ℕ) : TE (Term.var (.star n)) = LTerm.var n := by
  rw [TE, Term.var_mk, Quotient.lift_mk]
  rfl

lemma TE_app_of_sharp_zero {A B : Term} (h : B.sharp = 0) :
    TE (Term.app A B) = LTerm.app (TE A) (TE B) := by
  induction A using Quotient.inductionOn with | h rA =>
  induction B using Quotient.inductionOn with | h rB =>
    have hb : rB.sharp = 0 := by rwa [← sharp_mk rB]
    dsimp only [TE]
    rw [Term.app_mk, Quotient.lift_mk, Quotient.lift_mk, Quotient.lift_mk, rawTE]
    simp [hb]

lemma TE_app_of_sharp_ne_zero {A B : Term} (h : B.sharp ≠ 0) :
    TE (Term.app A B) = TE A := by
  induction A using Quotient.inductionOn with | h rA =>
  induction B using Quotient.inductionOn with | h rB =>
    have hb : rB.sharp ≠ 0 := by rwa [← sharp_mk rB]
    dsimp only [TE]
    rw [Term.app_mk, Quotient.lift_mk, Quotient.lift_mk, rawTE]
    simp [hb]

lemma TE_app_of_sharp_one {A B : Term} (h : B.sharp = 1) :
    TE (Term.app A B) = TE A :=
  TE_app_of_sharp_ne_zero (by omega)

@[simp]
lemma TE_lam_star (n : ℕ) (ρ : Restriction) (A B : Term) :
    TE (Term.bind .lam (.star n) ρ A B) = LTerm.lam n (TE B) := by
  induction A using Quotient.inductionOn with | h rA =>
  induction B using Quotient.inductionOn with | h rB =>
    obtain ⟨l, hl⟩ := exists_rawList ρ
    dsimp only [TE]
    rw [Term.bind_mk .lam (.star n) hl rA rB, Quotient.lift_mk, Quotient.lift_mk, rawTE]

@[simp]
lemma TE_lam_box (n : ℕ) (ρ : Restriction) (A B : Term) :
    TE (Term.bind .lam (.box n) ρ A B) = TE B := by
  induction A using Quotient.inductionOn with | h rA =>
  induction B using Quotient.inductionOn with | h rB =>
    obtain ⟨l, hl⟩ := exists_rawList ρ
    dsimp only [TE]
    rw [Term.bind_mk .lam (.box n) hl rA rB, Quotient.lift_mk, Quotient.lift_mk, rawTE]

lemma TE_perm (π : VarPerm) (A : Term) : TE (A.perm π) = (TE A).perm π.starPerm := by
  induction A using Quotient.inductionOn with | h rA =>
    dsimp only [TE]
    rw [Term.perm_mk, Quotient.lift_mk, Quotient.lift_mk, rawTE_perm]

/-- Typability of a pure untyped $\lambda$-term $\dot{M}$ in the $\mathsf{f}$-cube system
$\lambda^{\mathbfit{R}}_{\mathsf{f}}$ (`typabilitydef`). -/
def IsTypable (R : RuleSet) (M : LTerm) : Prop :=
  ∃ Δ A B, HasTypeF3 R Δ A B (Term.sort .star) ∧ TE A = M

lemma isTypable_def (R : RuleSet) (M : LTerm) :
    IsTypable R M = (∃ Δ A B, HasTypeF3 R Δ A B (Term.sort .star) ∧ TE A = M) := by rfl

end

end Papers.arxiv_2405_00440
