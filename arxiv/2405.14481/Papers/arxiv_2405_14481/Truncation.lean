module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivo Pezlar, "A logic of judgmental
   existence and its relation to proof irrelevance", arXiv:2405.14481 (v1),
   https://arxiv.org/abs/2405.14481v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2405_14481.CompSyntax
public import Papers.arxiv_2405_14481.LogicalProperties

/-!
# Propositional Truncation and Judgmental Existence

Formalization of the relationship between homotopy-type-theoretic propositional truncation
$\|\varphi\|$ and the judgmental/propositional existence calculus ($\therefore$ and $\triangle$)
from Ivo Pezlar, *A logic of judgmental existence and its relation to proof irrelevance*
(`arXiv:2405.14481v1`), verified under standard Lean axioms.

We formalize de Bruijn's real logarithm example contrasting proof-relevant positivity certificates
with proof-irrelevant truncated witnesses (`trunc_domain_proof_irrelevant`, `IsPositiveReal`,
`deBruijnLogTrunc`, `relevant_domain_can_distinguish`), the computational and logical correlates
of propositional truncation introduction (`trunc_intro_comp`, `trunc_intro_logical`) together with
the strict separation between pre-truncation `HasType.exiIntro` and direct term truncation
(`trunc_exiIntro_strictly_stronger`), the computational and logical correlates of propositional
truncation elimination (`truncElimExpr`, `trunc_elim_comp`, `truncElimCanonical`,
`trunc_elim_canonical_hasType`, `exists_trunc_elim_comp`, `trunc_elim_logical`), and the
proof-irrelevant equivalence $\varphi \leftrightarrow \triangle \varphi$ along with the
mere-proposition correlates (`justTrue_iff_exi_logical`, `justTrue_to_exi_comp`,
`exi_to_justTrue_comp`, `trunc_mere_prop_of_rel_comp`, `trunc_mere_prop_of_irr_comp`,
`trunc_mere_prop_logical`).

## Main declarations

- `trunc_domain_proof_irrelevant`, `IsPositiveReal`, `deBruijnLogTrunc`,
  `deBruijnLogTrunc_proof_irrelevant`, `exp_deBruijnLogTrunc`,
  `relevant_domain_can_distinguish`: de Bruijn's real logarithm illustration of proof relevance
  versus propositional truncation.
- `trunc_intro_comp`, `trunc_intro_logical`, `trunc_exiIntro_strictly_stronger`: derivability of
  the truncation introduction correlate via `just` and `exiIntro`, and strict generality of
  `HasType.exiIntro` over direct term truncation.
- `truncElimExpr`, `trunc_elim_comp`, `truncElimCanonical`, `trunc_elim_canonical_hasType`,
  `exists_trunc_elim_comp`, `trunc_elim_logical`: derivability of the truncation elimination
  correlate $g = \lambda_{\mathrm{j}} y.\, \mathsf{let}\;\langle x \rangle\;\mathsf{be}\;y\;
  \mathsf{in}\;\mathsf{ap}_{\mathrm{j}}(f, x)$ in both the computational and logical calculi.
- `justTrue_iff_exi_logical`, `rel_to_exi_comp`, `justTrue_to_exi_comp`, `exi_to_justTrue_comp`,
  `trunc_mere_prop_of_rel_comp`, `trunc_mere_prop_of_irr_comp`, `trunc_mere_prop_logical`:
  proof-irrelevant bi-implication between $\varphi$ and $\triangle \varphi$ and judgmental
  mere-proposition correlates.

## Source correspondence

- `main.tex`, Section 4.1 (lines 1486–1512):
  `trunc_domain_proof_irrelevant`, `IsPositiveReal`, `IsPositiveReal.pos`,
  `nonempty_isPositiveReal_iff`, `deBruijnLogTrunc`, `deBruijnLogTrunc_proof_irrelevant`,
  `exp_deBruijnLogTrunc`, `relevant_domain_can_distinguish`.
- `main.tex`, Section 4.2, Clause (a) and Note (lines 1518,
  1526–1528, 1538–1540, 1551–1558, 1593–1604) and Section 5.1 (line 1687): `trunc_intro_comp`,
  `trunc_intro_logical`, `trunc_exiIntro_strictly_stronger`.
- `main.tex`, Section 4.2, Clause (b) (lines 1519, 1530–1532,
  1542–1544, 1560–1590): `truncElimExpr`, `trunc_elim_comp`, `truncElimCanonical`,
  `trunc_elim_canonical_hasType`, `exists_trunc_elim_comp`, `trunc_elim_logical`.
- `main.tex`, Section 4.2, Clause (c) and Footnote 14
  (lines 1607–1634): `justTrue_iff_exi_logical`, `rel_to_exi_comp`, `justTrue_to_exi_comp`,
  `exi_to_justTrue_comp`, `trunc_mere_prop_of_rel_comp`, `trunc_mere_prop_of_irr_comp`,
  `trunc_mere_prop_logical`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2405_14481

universe u

/-! ### 1. De Bruijn's Positivity Example: Proof Relevance vs. Propositional Truncation -/

/-- Any function whose domain witness family `W : α → Type*` is passed through propositional
truncation `Nonempty (W x)` is proof-irrelevant in the witness argument: for all `x : α` and
`q₁ q₂ : W x`, `f x ⟨q₁⟩ = f x ⟨q₂⟩`. -/
theorem trunc_domain_proof_irrelevant {α : Type*} {W : α → Type*} {β : Type*}
    (f : (x : α) → Nonempty (W x) → β) (x : α) (q₁ q₂ : W x) :
    f x ⟨q₁⟩ = f x ⟨q₂⟩ := by rfl

/-- Proof-relevant family of constructive positivity certificates for a real number `x : ℝ`,
witnessing `0 < x` either as a nonzero square `x = y ^ 2` or as an exponential `Real.exp t`. -/
inductive IsPositiveReal (x : ℝ) : Type
  /-- Positivity certificate exhibiting `x` as the square of a nonzero real `y`. -/
  | ofSq (y : ℝ) (hy : y ≠ 0) (heq : x = y ^ 2) : IsPositiveReal x
  /-- Positivity certificate exhibiting `x` as `Real.exp t` for `t : ℝ`. -/
  | ofExp (t : ℝ) (heq : x = Real.exp t) : IsPositiveReal x

/-- Every constructive certificate in `IsPositiveReal x` entails `0 < x`. -/
theorem IsPositiveReal.pos {x : ℝ} : IsPositiveReal x → 0 < x
  | .ofSq _ hy heq => heq ▸ sq_pos_of_ne_zero hy
  | .ofExp t heq => heq ▸ Real.exp_pos t

/-- Propositional truncation `Nonempty (IsPositiveReal x)` is equivalent to `0 < x`. -/
theorem nonempty_isPositiveReal_iff (x : ℝ) : Nonempty (IsPositiveReal x) ↔ 0 < x :=
  ⟨fun ⟨q⟩ ↦ q.pos, fun hx ↦ ⟨.ofExp (Real.log x) (Real.exp_log hx).symm⟩⟩

/-- De Bruijn's real logarithm on a truncated positivity witness
`Nonempty (IsPositiveReal x) → ℝ`. -/
noncomputable def deBruijnLogTrunc (x : ℝ) (_ : Nonempty (IsPositiveReal x)) : ℝ :=
  Real.log x

/-- Unapplied definitional equality for `deBruijnLogTrunc`. -/
theorem deBruijnLogTrunc_def :
    deBruijnLogTrunc = fun x _ ↦ Real.log x := by rfl

@[simp, grind =] theorem deBruijnLogTrunc_apply (x : ℝ) (h : Nonempty (IsPositiveReal x)) :
    deBruijnLogTrunc x h = Real.log x := by rfl

/-- `deBruijnLogTrunc` returns identical values regardless of which positivity certificate
`q₁, q₂ : IsPositiveReal x` witnesses `Nonempty (IsPositiveReal x)`. -/
theorem deBruijnLogTrunc_proof_irrelevant (x : ℝ) (q₁ q₂ : IsPositiveReal x) :
    deBruijnLogTrunc x ⟨q₁⟩ = deBruijnLogTrunc x ⟨q₂⟩ :=
  trunc_domain_proof_irrelevant deBruijnLogTrunc x q₁ q₂

/-- Guarded inverse law confirming `deBruijnLogTrunc` acts strictly on positive reals `0 < x`:
`Real.exp (deBruijnLogTrunc x h) = x`. -/
theorem exp_deBruijnLogTrunc (x : ℝ) (h : Nonempty (IsPositiveReal x)) :
    Real.exp (deBruijnLogTrunc x h) = x := by
  rcases h with ⟨q⟩
  rw [deBruijnLogTrunc_apply]
  exact Real.exp_log q.pos

/-- Without truncation, a proof-relevant function `(x : ℝ) → IsPositiveReal x → ℝ` can
distinguish distinct constructive positivity proofs `q₁ ≠ q₂` for the same real number `1 : ℝ`. -/
theorem relevant_domain_can_distinguish :
    ∃ (g : (x : ℝ) → IsPositiveReal x → ℝ) (q₁ q₂ : IsPositiveReal 1),
      q₁ ≠ q₂ ∧ g 1 q₁ ≠ g 1 q₂ := by
  let g : (x : ℝ) → IsPositiveReal x → ℝ := fun _ q ↦
    match q with
    | .ofSq y _ _ => y
    | .ofExp t _ => t
  let q₁ : IsPositiveReal 1 := .ofSq 1 one_ne_zero (one_pow 2).symm
  let q₂ : IsPositiveReal 1 := .ofExp 0 Real.exp_zero.symm
  have hg : g 1 q₁ ≠ g 1 q₂ := one_ne_zero
  exact ⟨g, q₁, q₂, fun h ↦ hg (congrArg (g 1) h), hg⟩

/-! ### 2. Truncation Introduction Correlate and Two-Step Pre-Truncation -/

section TruncIntro
variable {P : Type u}

/-- Computational correlate of propositional truncation introduction: from a proof-relevant
typing judgment $\Gamma \vdash t : \varphi$, derive $\Gamma \vdash \langle t \rangle : \triangle
\varphi$ in two steps via `HasType.just` (pre-truncation $t \therefore \varphi$) followed by
`HasType.exiIntro`. -/
theorem trunc_intro_comp {Γ : CompCtx P} {t : Expr} {φ : PropForm P}
    (ht : HasType Γ t .rel φ) : HasType Γ (.box t) .rel (.exi φ) :=
  .exiIntro (.just ht)

/-- Logical correlate of propositional truncation introduction: from
$\Gamma \vdash \varphi\;\textit{true}$, derive $\Gamma \vdash \triangle \varphi\;\textit{true}$
via `LogicalDerives.just` followed by `LogicalDerives.exiIntro`. -/
theorem trunc_intro_logical {Γ : LogicalCtx P} {φ : PropForm P}
    (h : LogicalDerives Γ φ .trueJ) : LogicalDerives Γ (.exi φ) .trueJ :=
  .exiIntro (.just h)

/-- `HasType.exiIntro` strictly generalizes direct term truncation `trunc_intro_comp`: for every
atom $p$, the boxed existential expression
$\langle \lambda_{\mathrm{j}} 0.\, \mathsf{let}\;\langle 1 \rangle\;\mathsf{be}\;0\;\mathsf{in}\;1
\rangle$ has proof-relevant type $\triangle(\triangle p \to p)$ in the empty context via
`HasType.exiIntro`, whereas no proof term $t$ satisfies $\cdot \vdash t : \triangle p \to p$. -/
theorem trunc_exiIntro_strictly_stronger (p : P) :
    HasType ([] : CompCtx P) (.box (.lamJ 0 (.letBox 1 (.var 0) (.var 1))))
        .rel (.exi (.imp (.exi (.atom p)) (.atom p))) ∧
      ¬ ∃ t : Expr, HasType ([] : CompCtx P) t .rel (.imp (.exi (.atom p)) (.atom p)) := by
  refine ⟨?_, ?_⟩
  · refine .exiIntro (.impIntroJ ?_)
    refine .exiElim (.hyp (CompCtx.lookup_cons_self [] 0 (.exi (.atom p)))) ?_
    exact .just (.hyp (CompCtx.lookup_cons_self _ 1 (.atom p)))
  · rintro ⟨t, ht⟩
    have hlog := ht.toLogicalDerives
    rw [CompCtx.toLogicalCtx_nil, TypingMode.toJudgmentKind_rel] at hlog
    exact not_logicalDerives_exi_imp_self p hlog

end TruncIntro

/-! ### 3. Truncation Elimination Correlate -/

/-- Proof expression witnessing the computational correlate of propositional truncation
elimination:
$g = \lambda_{\mathrm{j}} y.\, \mathsf{let}\;\langle x \rangle\;\mathsf{be}\;y\;\mathsf{in}\;
\mathsf{ap}_{\mathrm{j}}(f, x)$. -/
def truncElimExpr (y x : Nat) (f : Expr) : Expr :=
  .lamJ y (.letBox x (.var y) (.apJ f (.var x)))

/-- Unapplied definitional equality for `truncElimExpr`. -/
theorem truncElimExpr_def :
    truncElimExpr = fun y x f ↦ .lamJ y (.letBox x (.var y) (.apJ f (.var x))) := by rfl

@[simp, grind =] theorem truncElimExpr_apply (y x : Nat) (f : Expr) :
    truncElimExpr y x f = .lamJ y (.letBox x (.var y) (.apJ f (.var x))) := by rfl

/-- Canonical fresh-variable choice for `truncElimExpr`, binding $y = \mathrm{maxVar}(f) + 1$ and
$x = \mathrm{maxVar}(f) + 2$ so no freshness hypotheses on $f$ are needed. -/
def truncElimCanonical (f : Expr) : Expr :=
  truncElimExpr (f.maxVar + 1) (f.maxVar + 2) f

/-- Unapplied definitional equality for `truncElimCanonical`. -/
theorem truncElimCanonical_def :
    truncElimCanonical = fun f ↦ truncElimExpr (f.maxVar + 1) (f.maxVar + 2) f := by rfl

@[simp, grind =] theorem truncElimCanonical_apply (f : Expr) :
    truncElimCanonical f = truncElimExpr (f.maxVar + 1) (f.maxVar + 2) f := by rfl

section TruncElim
variable {P : Type u}

/-- Computational correlate of propositional truncation elimination: from
$\Gamma \vdash f \therefore \varphi \to \psi$ and distinct variables $x \neq y$ fresh for $f$,
derive $\Gamma \vdash \lambda_{\mathrm{j}} y.\, \mathsf{let}\;\langle x \rangle\;\mathsf{be}\;y\;
\mathsf{in}\;\mathsf{ap}_{\mathrm{j}}(f, x) \therefore \triangle \varphi \to \psi$. -/
theorem trunc_elim_comp {Γ : CompCtx P} {f : Expr} {φ ψ : PropForm P} {y x : Nat}
    (hxy : x ≠ y) (hy : y ∉ f.freeVars) (hx : x ∉ f.freeVars)
    (hf : HasType Γ f .irr (.imp φ ψ)) :
    HasType Γ (truncElimExpr y x f) .irr (.imp (.exi φ) ψ) := by
  rw [truncElimExpr_apply]
  have hf_w : HasType ((x, φ) :: Γ) f .irr (.imp φ ψ) := hf.weaken_fresh hx
  have hx_hyp : HasType ((x, φ) :: Γ) (.var x) .rel φ :=
    .hyp (CompCtx.lookup_cons_self Γ x φ)
  have hap : HasType ((x, φ) :: Γ) (.apJ f (.var x)) .irr ψ := .impElimJ hf_w hx_hyp
  have hy_ap : y ∉ (Expr.apJ f (.var x)).freeVars := by
    simp [hy, Ne.symm hxy]
  have hap_w : HasType ((y, .exi φ) :: (x, φ) :: Γ) (.apJ f (.var x)) .irr ψ :=
    hap.weaken_fresh hy_ap
  have hap_ex : HasType ((x, φ) :: (y, .exi φ) :: Γ) (.apJ f (.var x)) .irr ψ :=
    hap_w.exchange hxy
  have hy_hyp : HasType ((y, .exi φ) :: Γ) (.var y) .rel (.exi φ) :=
    .hyp (CompCtx.lookup_cons_self Γ y (.exi φ))
  exact .impIntroJ (.exiElim hy_hyp hap_ex)

/-- Unconditional single-premise computational truncation elimination using canonical fresh
variables: $\Gamma \vdash f \therefore \varphi \to \psi$ implies
$\Gamma \vdash \mathrm{truncElimCanonical}(f) \therefore \triangle \varphi \to \psi$. -/
theorem trunc_elim_canonical_hasType {Γ : CompCtx P} {f : Expr} {φ ψ : PropForm P}
    (hf : HasType Γ f .irr (.imp φ ψ)) :
    HasType Γ (truncElimCanonical f) .irr (.imp (.exi φ) ψ) := by
  rw [truncElimCanonical_apply]
  refine trunc_elim_comp (by omega) ?_ ?_ hf
  · exact Expr.not_mem_freeVars_of_maxVar_lt (by omega)
  · exact Expr.not_mem_freeVars_of_maxVar_lt (by omega)

/-- Existential form of the computational truncation elimination rule: whenever
$\Gamma \vdash f \therefore \varphi \to \psi$, there exists an expression $g$ satisfying
$\Gamma \vdash g \therefore \triangle \varphi \to \psi$. -/
theorem exists_trunc_elim_comp {Γ : CompCtx P} {f : Expr} {φ ψ : PropForm P}
    (hf : HasType Γ f .irr (.imp φ ψ)) :
    ∃ g : Expr, HasType Γ g .irr (.imp (.exi φ) ψ) :=
  ⟨truncElimCanonical f, trunc_elim_canonical_hasType hf⟩

/-- Logical correlate of propositional truncation elimination: from
$\Gamma \vdash \varphi \to \psi\;\textit{just true}$, derive
$\Gamma \vdash \triangle \varphi \to \psi\;\textit{just true}$. -/
theorem trunc_elim_logical {Γ : LogicalCtx P} {φ ψ : PropForm P}
    (h : LogicalDerives Γ (.imp φ ψ) .justTrueJ) :
    LogicalDerives Γ (.imp (.exi φ) ψ) .justTrueJ :=
  (prop4_imp_justTrue_iff_exi_imp_justTrue Γ φ ψ).mp h

end TruncElim

/-! ### 4. Mere-Proposition Correlates and Proof-Irrelevant Equivalence $\varphi \leftrightarrow
\triangle \varphi$ -/

section MereProposition
variable {P : Type u}

/-- Under the proof-irrelevant judgment $\textit{just true}$, every proposition $\varphi$ is
equivalent to its existence modality $\triangle \varphi$: both
$\Gamma \vdash \varphi \to \triangle \varphi\;\textit{just true}$ and
$\Gamma \vdash \triangle \varphi \to \varphi\;\textit{just true}$ hold. -/
theorem justTrue_iff_exi_logical (Γ : LogicalCtx P) (φ : PropForm P) :
    LogicalDerives Γ (.imp φ (.exi φ)) .justTrueJ ∧
      LogicalDerives Γ (.imp (.exi φ) φ) .justTrueJ :=
  ⟨.just (prop7_lax_return Γ φ), logicalDerives_exi_imp_self_justTrue Γ φ⟩

/-- Proof-relevant computational witness $\lambda 0.\, \langle 0 \rangle$ for
$\Gamma \vdash \varphi \to \triangle \varphi$. -/
theorem rel_to_exi_comp (Γ : CompCtx P) (φ : PropForm P) :
    HasType Γ (.lam 0 (.box (.var 0))) .rel (.imp φ (.exi φ)) :=
  .impIntro (.exiIntro (.just (.hyp (CompCtx.lookup_cons_self Γ 0 φ))))

/-- Proof-irrelevant computational witness $\lambda_{\mathrm{j}} 0.\, \langle 0 \rangle$ for
$\Gamma \vdash \lambda_{\mathrm{j}} 0.\, \langle 0 \rangle \therefore \varphi \to \triangle
\varphi$. -/
theorem justTrue_to_exi_comp (Γ : CompCtx P) (φ : PropForm P) :
    HasType Γ (.lamJ 0 (.box (.var 0))) .irr (.imp φ (.exi φ)) :=
  .impIntroJ (.just (.exiIntro (.just (.hyp (CompCtx.lookup_cons_self Γ 0 φ)))))

/-- Proof-irrelevant computational witness
$\lambda_{\mathrm{j}} 0.\, \mathsf{let}\;\langle 1 \rangle\;\mathsf{be}\;0\;\mathsf{in}\;1$ for
$\Gamma \vdash \triangle \varphi \to \varphi$ in mode $\therefore$. -/
theorem exi_to_justTrue_comp (Γ : CompCtx P) (φ : PropForm P) :
    HasType Γ (.lamJ 0 (.letBox 1 (.var 0) (.var 1))) .irr (.imp (.exi φ) φ) := by
  refine .impIntroJ (.exiElim (.hyp (CompCtx.lookup_cons_self Γ 0 (.exi φ))) ?_)
  exact .just (.hyp (CompCtx.lookup_cons_self _ 1 φ))

/-- Judgmental mere-proposition correlate on proof-relevant modality witnesses: any
$\Gamma \vdash t : \triangle \varphi$ yields $\Gamma \vdash t \therefore \triangle \varphi$. -/
theorem trunc_mere_prop_of_rel_comp {Γ : CompCtx P} {t : Expr} {φ : PropForm P}
    (ht : HasType Γ t .rel (.exi φ)) : HasType Γ t .irr (.exi φ) :=
  .just ht

/-- Judgmental mere-proposition correlate on proof-irrelevant witnesses: any
$\Gamma \vdash e \therefore \varphi$ yields $\Gamma \vdash \langle e \rangle_{\mathrm{j}}
\therefore \triangle \varphi$. -/
theorem trunc_mere_prop_of_irr_comp {Γ : CompCtx P} {e : Expr} {φ : PropForm P}
    (he : HasType Γ e .irr φ) : HasType Γ (.boxJ e) .irr (.exi φ) :=
  .exiIntroJ he

/-- Logical mere-proposition correlate: from $\Gamma \vdash \varphi\;\textit{just true}$, derive
$\Gamma \vdash \triangle \varphi\;\textit{just true}$. -/
theorem trunc_mere_prop_logical {Γ : LogicalCtx P} {φ : PropForm P}
    (h : LogicalDerives Γ φ .justTrueJ) : LogicalDerives Γ (.exi φ) .justTrueJ :=
  .exiIntro h

end MereProposition

end Papers.arxiv_2405_14481
