module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuta Takahashi, "Interpretation of
   Inaccessible Sets in Martin-Löf Type Theory with One Mahlo Universe", arXiv:2402.15074 (v5),
   https://arxiv.org/abs/2402.15074v5, DOI: https://doi.org/10.46298/lmcs-21(4:16)2025. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_15074.MLMSyntax

/-!
# Inference Rules and Syntactic Derivations of `MLM`

This module formalizes the mutual inductive judgement system and derived projection/reflection
rules of Setzer's intensional Martin-Löf type theory with one Mahlo universe $\mathbf{MLM}$ from
Yuta Takahashi, *Interpretation of Inaccessible Sets in Martin-Löf Type Theory with One Mahlo
Universe* (`arXiv:2402.15074v5`). All definitions and theorems in this module hold under standard
Lean axioms.

1. **Mutual inductive judgements of $\mathbf{MLM}$**: context validity `MLMValidCtx`, type
   formation `MLMHasType`, term typing `MLMHasTerm`, definitional type equality `MLMDefEqType`, and
   definitional term equality `MLMDefEqTerm`, covering contexts, assumptions, substitutions,
   conversion/congruence rules, standard type formers ($\Pi$, $\Sigma$, $+$, $\mathrm{N}$,
   $\mathrm{N}_n$, $\mathrm{W}$, $\mathrm{Id}$), the Mahlo universe $(\mathbb{M},
   \mathrm{T}_{\mathbb{M}})$, and recursive subuniverses $(\mathrm{U}_f, \widehat{\mathrm{T}}_f)$
   with restriction constructors $\mathsf{res}^0_f, \mathsf{res}^1_f$.
2. **Derived $\Sigma$-projection rules**: typing and $\beta$-computation rules `mlmHasTerm_proj1`,
   `mlmDefEqTerm_proj1_pair`, `mlmHasTerm_proj2`, and `mlmDefEqTerm_proj2_pair`.
3. **Concrete syntactic $\mathbf{MLM}$ derivations**: well-formedness of $\emptyset$, $\mathbb{M}$,
   $\widehat{\mathrm{N}}_{\mathbb{M}}$, $\mathrm{Fam}(\mathbb{M})$, and Mahlo reflection on the
   identity universe operator $\lambda x. x$.

## Main declarations
* `Papers.arxiv_2402_15074.MLMValidCtx`, `Papers.arxiv_2402_15074.MLMHasType`,
  `Papers.arxiv_2402_15074.MLMHasTerm`, `Papers.arxiv_2402_15074.MLMDefEqType`,
  `Papers.arxiv_2402_15074.MLMDefEqTerm`
* `Papers.arxiv_2402_15074.mlmHasTerm_proj1`,
  `Papers.arxiv_2402_15074.mlmDefEqTerm_proj1_pair`,
  `Papers.arxiv_2402_15074.mlmHasTerm_proj2`,
  `Papers.arxiv_2402_15074.mlmDefEqTerm_proj2_pair`
* `Papers.arxiv_2402_15074.mlmHasType_famMTy_nil`,
  `Papers.arxiv_2402_15074.mlmHasTerm_idOp_subUniverse`

## Source correspondence
* `mahlo_czf_final.tex` (`arXiv:2402.15074v5`):
  - Section 2.1 (`\label{sec:mlm}`, lines 269–397): judgement forms and Mahlo universe rules for
    $(\mathbb{M}, \mathrm{T}_{\mathbb{M}})$ and $(\mathrm{U}_f, \widehat{\mathrm{T}}_f)$.
  - Appendix A (`\label{sec:mlmrules}`, Definition A.1, lines 1233–1719): full inference rule
    system `MLMValidCtx`, `MLMHasType`, `MLMHasTerm`, `MLMDefEqType`, `MLMDefEqTerm`, and derived
    $\Sigma$-projection rules `mlmHasTerm_proj1`, `mlmDefEqTerm_proj1_pair`, `mlmHasTerm_proj2`,
    `mlmDefEqTerm_proj2_pair` (lines 1371–1393).

## Formalization Notes
None.
-/

public section

namespace Papers.arxiv_2402_15074

/-! ### 1. Inference Rules and Judgements of $\mathbf{MLM}$ -/

mutual
  /-- Context validity judgement $\vdash \Gamma\;\mathrm{ctxt}$ in $\mathbf{MLM}$. -/
  inductive MLMValidCtx : MLMCtx → Prop where
    | empty : MLMValidCtx []
    | extend {Γ x A} : MLMHasType Γ A → x ∉ ctxVars Γ → MLMValidCtx (Γ ++ [(x, A)])

  /-- Type formation judgement $\Gamma \vdash A\;\mathrm{type}$ in $\mathbf{MLM}$. -/
  inductive MLMHasType : MLMCtx → PreType → Prop where
    | weakenType {Γ Δ x A B} : MLMHasType Γ A → MLMHasType (Γ ++ Δ) B →
        x ∉ ctxVars (Γ ++ Δ) → MLMHasType (Γ ++ (x, A) :: Δ) B
    | substTypeRule {Γ Δ x a A B} : MLMHasTerm Γ a A → MLMHasType (Γ ++ (x, A) :: Δ) B →
        MLMHasType (Γ ++ substCtx Δ x a) (substType B x a)
    | typeAlpha {Γ A B} : MLMHasType Γ A → AlphaEqType A B → MLMHasType Γ B
    | piFm {Γ x A B} : MLMHasType Γ A → MLMHasType (Γ ++ [(x, A)]) B → MLMHasType Γ (.piTy x A B)
    | sigmaFm {Γ x A B} :
        MLMHasType Γ A → MLMHasType (Γ ++ [(x, A)]) B → MLMHasType Γ (.sigmaTy x A B)
    | sumFm {Γ A B} : MLMHasType Γ A → MLMHasType Γ B → MLMHasType Γ (.sumTy A B)
    | natFm {Γ} : MLMValidCtx Γ → MLMHasType Γ .natTy
    | finFm {Γ} (n : ℕ) : MLMValidCtx Γ → MLMHasType Γ (.finTy n)
    | wFm {Γ x A B} : MLMHasType Γ A → MLMHasType (Γ ++ [(x, A)]) B → MLMHasType Γ (.wTy x A B)
    | idFm {Γ A a₁ a₂} :
        MLMHasType Γ A → MLMHasTerm Γ a₁ A → MLMHasTerm Γ a₂ A → MLMHasType Γ (.idTy A a₁ a₂)
    | mahloFm {Γ} : MLMValidCtx Γ → MLMHasType Γ .mahloTy
    | decodeMFm {Γ a} : MLMHasTerm Γ a .mahloTy → MLMHasType Γ (.decodeMTy a)
    | subUFm {Γ f} : MLMHasTerm Γ f firstOrderOpTy → MLMHasType Γ (.subUTy f)

  /-- Term typing judgement $\Gamma \vdash a : A$ in $\mathbf{MLM}$. -/
  inductive MLMHasTerm : MLMCtx → PreTerm → PreType → Prop where
    | assumption {Γ Δ x A} :
        MLMValidCtx (Γ ++ (x, A) :: Δ) → MLMHasTerm (Γ ++ (x, A) :: Δ) (.var x) A
    | weakenTerm {Γ Δ x a A B} : MLMHasType Γ A → MLMHasTerm (Γ ++ Δ) a B →
        x ∉ ctxVars (Γ ++ Δ) → MLMHasTerm (Γ ++ (x, A) :: Δ) a B
    | substTermRule {Γ Δ x a c A B} : MLMHasTerm Γ a A → MLMHasTerm (Γ ++ (x, A) :: Δ) c B →
        MLMHasTerm (Γ ++ substCtx Δ x a) (substTerm c x a) (substType B x a)
    | termConv {Γ a A B} : MLMHasTerm Γ a A → MLMDefEqType Γ A B → MLMHasTerm Γ a B
    | termAlpha {Γ a b A} : MLMHasTerm Γ a A → AlphaEqTerm a b → MLMHasTerm Γ b A
    | piIntro {Γ x b A B} : MLMHasTerm (Γ ++ [(x, A)]) b B → MLMHasTerm Γ (.lam x b) (.piTy x A B)
    | piElim {Γ x a b A B} : MLMHasType (Γ ++ [(x, A)]) B → MLMHasTerm Γ b (.piTy x A B) →
        MLMHasTerm Γ a A → MLMHasTerm Γ (.app b a) (substType B x a)
    | sigmaIntro {Γ x a b A B} : MLMHasType (Γ ++ [(x, A)]) B → MLMHasTerm Γ a A →
        MLMHasTerm Γ b (substType B x a) → MLMHasTerm Γ (.pair a b) (.sigmaTy x A B)
    | sigmaElim {Γ x y z b c A B C} : MLMHasType (Γ ++ [(z, .sigmaTy x A B)]) C →
        MLMHasTerm Γ c (.piTy x A (.piTy y B (substType C z (.pair (.var x) (.var y))))) →
        MLMHasTerm Γ b (.sigmaTy x A B) → x ≠ y → x ∉ (freeVarsType C).erase z →
        y ∉ (freeVarsType C).erase z → MLMHasTerm Γ (.elimSigma b c) (substType C z b)
    | sumIntroInl {Γ a A B} :
        MLMHasTerm Γ a A → MLMHasType Γ B → MLMHasTerm Γ (.inl a) (.sumTy A B)
    | sumIntroInr {Γ b A B} :
        MLMHasType Γ A → MLMHasTerm Γ b B → MLMHasTerm Γ (.inr b) (.sumTy A B)
    | sumElim {Γ x y z d c₁ c₂ A B C} : MLMHasType (Γ ++ [(x, .sumTy A B)]) C →
        MLMHasTerm Γ c₁ (.piTy y A (substType C x (.inl (.var y)))) →
        MLMHasTerm Γ c₂ (.piTy z B (substType C x (.inr (.var z)))) →
        MLMHasTerm Γ d (.sumTy A B) → y ∉ (freeVarsType C).erase x →
        z ∉ (freeVarsType C).erase x → MLMHasTerm Γ (.elimSum d c₁ c₂) (substType C x d)
    | natIntroZero {Γ} : MLMValidCtx Γ → MLMHasTerm Γ .zero .natTy
    | natIntroSucc {Γ a} : MLMHasTerm Γ a .natTy → MLMHasTerm Γ (.succ a) .natTy
    | natElim {Γ x a b c C} : MLMHasType (Γ ++ [(x, .natTy)]) C → MLMHasTerm Γ a .natTy →
        MLMHasTerm Γ b (substType C x .zero) →
        MLMHasTerm Γ c (.piTy x .natTy (arrowTy C (substType C x (.succ (.var x))))) →
        MLMHasTerm Γ (.elimNat a b c) (substType C x a)
    | finIntro {Γ m n} : MLMValidCtx Γ → m < n → MLMHasTerm Γ (.finLit m n) (.finTy n)
    | finElim {Γ n x a bs C} : MLMHasType (Γ ++ [(x, .finTy n)]) C → MLMHasTerm Γ a (.finTy n) →
        (∀ i : Fin n, MLMHasTerm Γ (bs i) (substType C x (.finLit i.1 n))) →
        MLMHasTerm Γ (.elimFin n a bs) (substType C x a)
    | wIntro {Γ x a b A B} : MLMHasType (Γ ++ [(x, A)]) B → MLMHasTerm Γ a A →
        MLMHasTerm Γ b (arrowTy (substType B x a) (.wTy x A B)) →
        MLMHasTerm Γ (.sup a b) (.wTy x A B)
    | wElim {Γ x y z v y' a b A B C} : MLMHasType (Γ ++ [(x, A)]) B →
        MLMHasType (Γ ++ [(y', .wTy x A B)]) C → MLMHasTerm Γ a (.wTy x A B) →
        MLMHasTerm Γ b (.piTy y A (.piTy z (arrowTy (substType B x (.var y)) (.wTy x A B))
          (arrowTy (.piTy v (substType B x (.var y)) (substType C y' (.app (.var z) (.var v))))
            (substType C y' (.sup (.var y) (.var z)))))) →
        y ≠ z → y ≠ v → z ≠ v → y ∉ freeVarsType (.wTy x A B) → z ∉ freeVarsType (.wTy x A B) →
        y ∉ (freeVarsType C).erase y' → z ∉ (freeVarsType C).erase y' →
        v ∉ (freeVarsType C).erase y' → MLMHasTerm Γ (.elimW a b) (substType C y' a)
    | idIntro {Γ a A} : MLMHasTerm Γ a A → MLMHasTerm Γ (.refl a) (.idTy A a a)
    | idElim {Γ x y z v a b c d A C} :
        MLMHasType (Γ ++ [(x, A), (y, A), (z, .idTy A (.var x) (.var y))]) C →
        MLMHasTerm Γ c (.piTy v A (substType3 C x (.var v) y (.var v) z (.refl (.var v)))) →
        MLMHasTerm Γ a A → MLMHasTerm Γ b A → MLMHasTerm Γ d (.idTy A a b) →
        v ≠ y → v ≠ z → v ∉ (((freeVarsType C).erase x).erase y).erase z →
        MLMHasTerm Γ (.elimId d c) (substType3 C x a y b z d)
    | natCodeMIntro {Γ} : MLMValidCtx Γ → MLMHasTerm Γ .natCodeM .mahloTy
    | finCodeMIntro {Γ} (n : ℕ) : MLMValidCtx Γ → MLMHasTerm Γ (.finCodeM n) .mahloTy
    | piCodeMIntro {Γ a b} : MLMHasTerm Γ a .mahloTy →
        MLMHasTerm Γ b (arrowTy (.decodeMTy a) .mahloTy) → MLMHasTerm Γ (.piCodeM a b) .mahloTy
    | sigmaCodeMIntro {Γ a b} : MLMHasTerm Γ a .mahloTy →
        MLMHasTerm Γ b (arrowTy (.decodeMTy a) .mahloTy) → MLMHasTerm Γ (.sigmaCodeM a b) .mahloTy
    | sumCodeMIntro {Γ a b} :
        MLMHasTerm Γ a .mahloTy → MLMHasTerm Γ b .mahloTy → MLMHasTerm Γ (.sumCodeM a b) .mahloTy
    | wCodeMIntro {Γ a b} : MLMHasTerm Γ a .mahloTy →
        MLMHasTerm Γ b (arrowTy (.decodeMTy a) .mahloTy) → MLMHasTerm Γ (.wCodeM a b) .mahloTy
    | idCodeMIntro {Γ a b c} : MLMHasTerm Γ a .mahloTy → MLMHasTerm Γ b (.decodeMTy a) →
        MLMHasTerm Γ c (.decodeMTy a) → MLMHasTerm Γ (.idCodeM a b c) .mahloTy
    | uCodeMIntro {Γ f} : MLMHasTerm Γ f firstOrderOpTy → MLMHasTerm Γ (.uCodeM f) .mahloTy
    | decodeSubMIntro {Γ f a} :
        MLMHasTerm Γ f firstOrderOpTy → MLMHasTerm Γ a (.subUTy f) →
        MLMHasTerm Γ (.decodeSubM f a) .mahloTy
    | natCodeSubIntro {Γ f} :
        MLMHasTerm Γ f firstOrderOpTy → MLMHasTerm Γ (.natCodeSub f) (.subUTy f)
    | finCodeSubIntro {Γ f} (n : ℕ) :
        MLMHasTerm Γ f firstOrderOpTy → MLMHasTerm Γ (.finCodeSub f n) (.subUTy f)
    | piCodeSubIntro {Γ f a b} : MLMHasTerm Γ f firstOrderOpTy → MLMHasTerm Γ a (.subUTy f) →
        MLMHasTerm Γ b (arrowTy (decodeSubTy f a) (.subUTy f)) →
        MLMHasTerm Γ (.piCodeSub f a b) (.subUTy f)
    | sigmaCodeSubIntro {Γ f a b} : MLMHasTerm Γ f firstOrderOpTy → MLMHasTerm Γ a (.subUTy f) →
        MLMHasTerm Γ b (arrowTy (decodeSubTy f a) (.subUTy f)) →
        MLMHasTerm Γ (.sigmaCodeSub f a b) (.subUTy f)
    | sumCodeSubIntro {Γ f a b} : MLMHasTerm Γ f firstOrderOpTy → MLMHasTerm Γ a (.subUTy f) →
        MLMHasTerm Γ b (.subUTy f) → MLMHasTerm Γ (.sumCodeSub f a b) (.subUTy f)
    | wCodeSubIntro {Γ f a b} : MLMHasTerm Γ f firstOrderOpTy → MLMHasTerm Γ a (.subUTy f) →
        MLMHasTerm Γ b (arrowTy (decodeSubTy f a) (.subUTy f)) →
        MLMHasTerm Γ (.wCodeSub f a b) (.subUTy f)
    | idCodeSubIntro {Γ f a b c} : MLMHasTerm Γ f firstOrderOpTy → MLMHasTerm Γ a (.subUTy f) →
        MLMHasTerm Γ b (decodeSubTy f a) → MLMHasTerm Γ c (decodeSubTy f a) →
        MLMHasTerm Γ (.idCodeSub f a b c) (.subUTy f)
    | res0Intro {Γ f a b} : MLMHasTerm Γ f firstOrderOpTy → MLMHasTerm Γ a (.subUTy f) →
        MLMHasTerm Γ b (arrowTy (decodeSubTy f a) (.subUTy f)) →
        MLMHasTerm Γ (.res0 f a b) (.subUTy f)
    | res1Intro {Γ f a b c} : MLMHasTerm Γ f firstOrderOpTy → MLMHasTerm Γ a (.subUTy f) →
        MLMHasTerm Γ b (arrowTy (decodeSubTy f a) (.subUTy f)) →
        MLMHasTerm Γ c (decodeSubTy f (.res0 f a b)) → MLMHasTerm Γ (.res1 f a b c) (.subUTy f)

  /-- Definitional type equality judgement $\Gamma \vdash A = B$ in $\mathbf{MLM}$. -/
  inductive MLMDefEqType : MLMCtx → PreType → PreType → Prop where
    | weakenDefEqType {Γ Δ x A B₁ B₂} : MLMHasType Γ A → MLMDefEqType (Γ ++ Δ) B₁ B₂ →
        x ∉ ctxVars (Γ ++ Δ) → MLMDefEqType (Γ ++ (x, A) :: Δ) B₁ B₂
    | substDefEqType {Γ Δ x a A B₁ B₂} : MLMHasTerm Γ a A →
        MLMDefEqType (Γ ++ (x, A) :: Δ) B₁ B₂ →
        MLMDefEqType (Γ ++ substCtx Δ x a) (substType B₁ x a) (substType B₂ x a)
    | substCongType {Γ Δ x a b A B} : MLMDefEqTerm Γ a b A →
        MLMHasType (Γ ++ (x, A) :: Δ) B →
        MLMDefEqType (Γ ++ substCtx Δ x a) (substType B x a) (substType B x b)
    | typeRefl {Γ A} : MLMHasType Γ A → MLMDefEqType Γ A A
    | typeSymm {Γ A B} : MLMDefEqType Γ A B → MLMDefEqType Γ B A
    | typeTrans {Γ A B C} : MLMDefEqType Γ A B → MLMDefEqType Γ B C → MLMDefEqType Γ A C
    | typeEqAlpha {Γ A B} : MLMHasType Γ A → AlphaEqType A B → MLMDefEqType Γ A B
    | piFmCong {Γ x A₁ A₂ B₁ B₂} : MLMDefEqType Γ A₁ A₂ → MLMDefEqType (Γ ++ [(x, A₁)]) B₁ B₂ →
        MLMDefEqType Γ (.piTy x A₁ B₁) (.piTy x A₂ B₂)
    | sigmaFmCong {Γ x A₁ A₂ B₁ B₂} :
        MLMDefEqType Γ A₁ A₂ → MLMDefEqType (Γ ++ [(x, A₁)]) B₁ B₂ →
        MLMDefEqType Γ (.sigmaTy x A₁ B₁) (.sigmaTy x A₂ B₂)
    | sumFmCong {Γ A₁ A₂ B₁ B₂} :
        MLMDefEqType Γ A₁ A₂ → MLMDefEqType Γ B₁ B₂ →
        MLMDefEqType Γ (.sumTy A₁ B₁) (.sumTy A₂ B₂)
    | wFmCong {Γ x A₁ A₂ B₁ B₂} : MLMDefEqType Γ A₁ A₂ → MLMDefEqType (Γ ++ [(x, A₁)]) B₁ B₂ →
        MLMDefEqType Γ (.wTy x A₁ B₁) (.wTy x A₂ B₂)
    | idFmCong {Γ A₁ A₂ a₁ a₁' a₂ a₂'} : MLMDefEqType Γ A₁ A₂ → MLMDefEqTerm Γ a₁ a₁' A₁ →
        MLMDefEqTerm Γ a₂ a₂' A₁ → MLMDefEqType Γ (.idTy A₁ a₁ a₂) (.idTy A₂ a₁' a₂')
    | decodeMFmCong {Γ a₁ a₂} :
        MLMDefEqTerm Γ a₁ a₂ .mahloTy → MLMDefEqType Γ (.decodeMTy a₁) (.decodeMTy a₂)
    | subUFmCong {Γ f₁ f₂} :
        MLMDefEqTerm Γ f₁ f₂ firstOrderOpTy → MLMDefEqType Γ (.subUTy f₁) (.subUTy f₂)
    | natCodeMEq {Γ} : MLMValidCtx Γ → MLMDefEqType Γ (.decodeMTy .natCodeM) .natTy
    | finCodeMEq {Γ} (n : ℕ) : MLMValidCtx Γ → MLMDefEqType Γ (.decodeMTy (.finCodeM n)) (.finTy n)
    | piCodeMEq {Γ x a b} : MLMHasTerm Γ a .mahloTy →
        MLMHasTerm Γ b (arrowTy (.decodeMTy a) .mahloTy) → x ∉ freeVarsTerm b →
        MLMDefEqType Γ (.decodeMTy (.piCodeM a b))
          (.piTy x (.decodeMTy a) (.decodeMTy (.app b (.var x))))
    | sigmaCodeMEq {Γ x a b} : MLMHasTerm Γ a .mahloTy →
        MLMHasTerm Γ b (arrowTy (.decodeMTy a) .mahloTy) → x ∉ freeVarsTerm b →
        MLMDefEqType Γ (.decodeMTy (.sigmaCodeM a b))
          (.sigmaTy x (.decodeMTy a) (.decodeMTy (.app b (.var x))))
    | sumCodeMEq {Γ a b} : MLMHasTerm Γ a .mahloTy → MLMHasTerm Γ b .mahloTy →
        MLMDefEqType Γ (.decodeMTy (.sumCodeM a b)) (.sumTy (.decodeMTy a) (.decodeMTy b))
    | wCodeMEq {Γ x a b} : MLMHasTerm Γ a .mahloTy →
        MLMHasTerm Γ b (arrowTy (.decodeMTy a) .mahloTy) → x ∉ freeVarsTerm b →
        MLMDefEqType Γ (.decodeMTy (.wCodeM a b))
          (.wTy x (.decodeMTy a) (.decodeMTy (.app b (.var x))))
    | idCodeMEq {Γ a b c} : MLMHasTerm Γ a .mahloTy → MLMHasTerm Γ b (.decodeMTy a) →
        MLMHasTerm Γ c (.decodeMTy a) →
        MLMDefEqType Γ (.decodeMTy (.idCodeM a b c)) (.idTy (.decodeMTy a) b c)
    | uCodeMEq {Γ f} :
        MLMHasTerm Γ f firstOrderOpTy → MLMDefEqType Γ (.decodeMTy (.uCodeM f)) (.subUTy f)

  /-- Definitional term equality judgement $\Gamma \vdash a = b : A$ in $\mathbf{MLM}$. -/
  inductive MLMDefEqTerm : MLMCtx → PreTerm → PreTerm → PreType → Prop where
    | weakenDefEqTerm {Γ Δ x a b A B} : MLMHasType Γ A → MLMDefEqTerm (Γ ++ Δ) a b B →
        x ∉ ctxVars (Γ ++ Δ) → MLMDefEqTerm (Γ ++ (x, A) :: Δ) a b B
    | substDefEqTerm {Γ Δ x a c₁ c₂ A B} : MLMHasTerm Γ a A →
        MLMDefEqTerm (Γ ++ (x, A) :: Δ) c₁ c₂ B →
        MLMDefEqTerm (Γ ++ substCtx Δ x a) (substTerm c₁ x a) (substTerm c₂ x a) (substType B x a)
    | substCongTerm {Γ Δ x a b c A B} : MLMDefEqTerm Γ a b A →
        MLMHasTerm (Γ ++ (x, A) :: Δ) c B →
        MLMDefEqTerm (Γ ++ substCtx Δ x a) (substTerm c x a) (substTerm c x b) (substType B x a)
    | termRefl {Γ a A} : MLMHasTerm Γ a A → MLMDefEqTerm Γ a a A
    | termSymm {Γ a b A} : MLMDefEqTerm Γ a b A → MLMDefEqTerm Γ b a A
    | termTrans {Γ a b c A} :
        MLMDefEqTerm Γ a b A → MLMDefEqTerm Γ b c A → MLMDefEqTerm Γ a c A
    | termEqConv {Γ a b A B} : MLMDefEqTerm Γ a b A → MLMDefEqType Γ A B → MLMDefEqTerm Γ a b B
    | termEqAlpha {Γ a b A} : MLMHasTerm Γ a A → AlphaEqTerm a b → MLMDefEqTerm Γ a b A
    | piEqBeta {Γ x a b A B} : MLMHasTerm (Γ ++ [(x, A)]) b B → MLMHasTerm Γ a A →
        MLMDefEqTerm Γ (.app (.lam x b) a) (substTerm b x a) (substType B x a)
    | piEqEta {Γ x y b A B} : MLMHasType (Γ ++ [(x, A)]) B → MLMHasTerm Γ b (.piTy x A B) →
        y ∉ freeVarsTerm b → MLMDefEqTerm Γ (.lam y (.app b (.var y))) b (.piTy x A B)
    | piIntroCong {Γ x b₁ b₂ A B} : MLMDefEqTerm (Γ ++ [(x, A)]) b₁ b₂ B →
        MLMDefEqTerm Γ (.lam x b₁) (.lam x b₂) (.piTy x A B)
    | piElimCong {Γ x a₁ a₂ b₁ b₂ A B} : MLMHasType (Γ ++ [(x, A)]) B →
        MLMDefEqTerm Γ b₁ b₂ (.piTy x A B) → MLMDefEqTerm Γ a₁ a₂ A →
        MLMDefEqTerm Γ (.app b₁ a₁) (.app b₂ a₂) (substType B x a₁)
    | sigmaEq {Γ x y z a b c A B C} : MLMHasType (Γ ++ [(x, A)]) B → MLMHasTerm Γ a A →
        MLMHasTerm Γ b (substType B x a) → MLMHasType (Γ ++ [(z, .sigmaTy x A B)]) C →
        MLMHasTerm Γ c (.piTy x A (.piTy y B (substType C z (.pair (.var x) (.var y))))) →
        x ≠ y → x ∉ (freeVarsType C).erase z → y ∉ (freeVarsType C).erase z →
        MLMDefEqTerm Γ (.elimSigma (.pair a b) c) (.app (.app c a) b) (substType C z (.pair a b))
    | sigmaIntroCong {Γ x a₁ a₂ b₁ b₂ A B} : MLMHasType (Γ ++ [(x, A)]) B →
        MLMDefEqTerm Γ a₁ a₂ A → MLMDefEqTerm Γ b₁ b₂ (substType B x a₁) →
        MLMDefEqTerm Γ (.pair a₁ b₁) (.pair a₂ b₂) (.sigmaTy x A B)
    | sigmaElimCong {Γ x y z b₁ b₂ c₁ c₂ A B C} : MLMHasType (Γ ++ [(z, .sigmaTy x A B)]) C →
        MLMDefEqTerm Γ c₁ c₂ (.piTy x A (.piTy y B (substType C z (.pair (.var x) (.var y))))) →
        MLMDefEqTerm Γ b₁ b₂ (.sigmaTy x A B) → x ≠ y →
        x ∉ (freeVarsType C).erase z → y ∉ (freeVarsType C).erase z →
        MLMDefEqTerm Γ (.elimSigma b₁ c₁) (.elimSigma b₂ c₂) (substType C z b₁)
    | sumEqInl {Γ x y z a c₁ c₂ A B C} : MLMHasType (Γ ++ [(x, .sumTy A B)]) C →
        MLMHasTerm Γ c₁ (.piTy y A (substType C x (.inl (.var y)))) →
        MLMHasTerm Γ c₂ (.piTy z B (substType C x (.inr (.var z)))) → MLMHasTerm Γ a A →
        y ∉ (freeVarsType C).erase x → z ∉ (freeVarsType C).erase x →
        MLMDefEqTerm Γ (.elimSum (.inl a) c₁ c₂) (.app c₁ a) (substType C x (.inl a))
    | sumEqInr {Γ x y z b c₁ c₂ A B C} : MLMHasType (Γ ++ [(x, .sumTy A B)]) C →
        MLMHasTerm Γ c₁ (.piTy y A (substType C x (.inl (.var y)))) →
        MLMHasTerm Γ c₂ (.piTy z B (substType C x (.inr (.var z)))) → MLMHasTerm Γ b B →
        y ∉ (freeVarsType C).erase x → z ∉ (freeVarsType C).erase x →
        MLMDefEqTerm Γ (.elimSum (.inr b) c₁ c₂) (.app c₂ b) (substType C x (.inr b))
    | sumIntroInlCong {Γ a₁ a₂ A B} :
        MLMDefEqTerm Γ a₁ a₂ A → MLMHasType Γ B → MLMDefEqTerm Γ (.inl a₁) (.inl a₂) (.sumTy A B)
    | sumIntroInrCong {Γ b₁ b₂ A B} :
        MLMHasType Γ A → MLMDefEqTerm Γ b₁ b₂ B → MLMDefEqTerm Γ (.inr b₁) (.inr b₂) (.sumTy A B)
    | sumElimCong {Γ x y z d d' c₁ c₁' c₂ c₂' A B C} : MLMHasType (Γ ++ [(x, .sumTy A B)]) C →
        MLMDefEqTerm Γ c₁ c₁' (.piTy y A (substType C x (.inl (.var y)))) →
        MLMDefEqTerm Γ c₂ c₂' (.piTy z B (substType C x (.inr (.var z)))) →
        MLMDefEqTerm Γ d d' (.sumTy A B) → y ∉ (freeVarsType C).erase x →
        z ∉ (freeVarsType C).erase x →
        MLMDefEqTerm Γ (.elimSum d c₁ c₂) (.elimSum d' c₁' c₂') (substType C x d)
    | natEqZero {Γ x b c C} : MLMHasType (Γ ++ [(x, .natTy)]) C →
        MLMHasTerm Γ b (substType C x .zero) →
        MLMHasTerm Γ c (.piTy x .natTy (arrowTy C (substType C x (.succ (.var x))))) →
        MLMDefEqTerm Γ (.elimNat .zero b c) b (substType C x .zero)
    | natEqSucc {Γ x a b c C} : MLMHasType (Γ ++ [(x, .natTy)]) C → MLMHasTerm Γ a .natTy →
        MLMHasTerm Γ b (substType C x .zero) →
        MLMHasTerm Γ c (.piTy x .natTy (arrowTy C (substType C x (.succ (.var x))))) →
        MLMDefEqTerm Γ (.elimNat (.succ a) b c) (.app (.app c a) (.elimNat a b c))
          (substType C x (.succ a))
    | natIntroSuccCong {Γ a₁ a₂} :
        MLMDefEqTerm Γ a₁ a₂ .natTy → MLMDefEqTerm Γ (.succ a₁) (.succ a₂) .natTy
    | natElimCong {Γ x a₁ a₂ b₁ b₂ c₁ c₂ C} : MLMHasType (Γ ++ [(x, .natTy)]) C →
        MLMDefEqTerm Γ a₁ a₂ .natTy → MLMDefEqTerm Γ b₁ b₂ (substType C x .zero) →
        MLMDefEqTerm Γ c₁ c₂ (.piTy x .natTy (arrowTy C (substType C x (.succ (.var x))))) →
        MLMDefEqTerm Γ (.elimNat a₁ b₁ c₁) (.elimNat a₂ b₂ c₂) (substType C x a₁)
    | finEq {Γ m n x bs C} : MLMHasType (Γ ++ [(x, .finTy n)]) C → (hm : m < n) →
        (∀ i : Fin n, MLMHasTerm Γ (bs i) (substType C x (.finLit i.1 n))) →
        MLMDefEqTerm Γ (.elimFin n (.finLit m n) bs) (bs ⟨m, hm⟩) (substType C x (.finLit m n))
    | finElimCong {Γ n x a₁ a₂ bs₁ bs₂ C} : MLMHasType (Γ ++ [(x, .finTy n)]) C →
        MLMDefEqTerm Γ a₁ a₂ (.finTy n) →
        (∀ i : Fin n, MLMDefEqTerm Γ (bs₁ i) (bs₂ i) (substType C x (.finLit i.1 n))) →
        MLMDefEqTerm Γ (.elimFin n a₁ bs₁) (.elimFin n a₂ bs₂) (substType C x a₁)
    | wEq {Γ x y z v y' a b c A B C} : MLMHasType (Γ ++ [(x, A)]) B →
        MLMHasType (Γ ++ [(y', .wTy x A B)]) C → MLMHasTerm Γ a A →
        MLMHasTerm Γ b (arrowTy (substType B x a) (.wTy x A B)) →
        MLMHasTerm Γ c (.piTy y A (.piTy z (arrowTy (substType B x (.var y)) (.wTy x A B))
          (arrowTy (.piTy v (substType B x (.var y)) (substType C y' (.app (.var z) (.var v))))
            (substType C y' (.sup (.var y) (.var z)))))) →
        y ≠ z → y ≠ v → z ≠ v → y ∉ freeVarsType (.wTy x A B) → z ∉ freeVarsType (.wTy x A B) →
        y ∉ (freeVarsType C).erase y' → z ∉ (freeVarsType C).erase y' →
        v ∉ (freeVarsType C).erase y' → v ∉ freeVarsTerm b ∪ freeVarsTerm c →
        MLMDefEqTerm Γ (.elimW (.sup a b) c)
          (.app (.app (.app c a) b) (.lam v (.elimW (.app b (.var v)) c)))
          (substType C y' (.sup a b))
    | wIntroCong {Γ x a₁ a₂ b₁ b₂ A B} : MLMHasType (Γ ++ [(x, A)]) B →
        MLMDefEqTerm Γ a₁ a₂ A → MLMDefEqTerm Γ b₁ b₂ (arrowTy (substType B x a₁) (.wTy x A B)) →
        MLMDefEqTerm Γ (.sup a₁ b₁) (.sup a₂ b₂) (.wTy x A B)
    | wElimCong {Γ x y z v y' a₁ a₂ b₁ b₂ A B C} : MLMHasType (Γ ++ [(x, A)]) B →
        MLMHasType (Γ ++ [(y', .wTy x A B)]) C → MLMDefEqTerm Γ a₁ a₂ (.wTy x A B) →
        MLMDefEqTerm Γ b₁ b₂ (.piTy y A (.piTy z (arrowTy (substType B x (.var y)) (.wTy x A B))
          (arrowTy (.piTy v (substType B x (.var y)) (substType C y' (.app (.var z) (.var v))))
            (substType C y' (.sup (.var y) (.var z)))))) →
        y ≠ z → y ≠ v → z ≠ v → y ∉ freeVarsType (.wTy x A B) → z ∉ freeVarsType (.wTy x A B) →
        y ∉ (freeVarsType C).erase y' → z ∉ (freeVarsType C).erase y' →
        v ∉ (freeVarsType C).erase y' →
        MLMDefEqTerm Γ (.elimW a₁ b₁) (.elimW a₂ b₂) (substType C y' a₁)
    | idEq {Γ x y z v a c A C} :
        MLMHasType (Γ ++ [(x, A), (y, A), (z, .idTy A (.var x) (.var y))]) C →
        MLMHasTerm Γ c (.piTy v A (substType3 C x (.var v) y (.var v) z (.refl (.var v)))) →
        MLMHasTerm Γ a A → v ≠ y → v ≠ z → v ∉ (((freeVarsType C).erase x).erase y).erase z →
        MLMDefEqTerm Γ (.elimId (.refl a) c) (.app c a) (substType3 C x a y a z (.refl a))
    | idIntroCong {Γ a₁ a₂ A} :
        MLMDefEqTerm Γ a₁ a₂ A → MLMDefEqTerm Γ (.refl a₁) (.refl a₂) (.idTy A a₁ a₂)
    | idElimCong {Γ x y z v a b c₁ c₂ d₁ d₂ A C} :
        MLMHasType (Γ ++ [(x, A), (y, A), (z, .idTy A (.var x) (.var y))]) C →
        MLMDefEqTerm Γ c₁ c₂ (.piTy v A (substType3 C x (.var v) y (.var v) z (.refl (.var v)))) →
        MLMHasTerm Γ a A → MLMHasTerm Γ b A → MLMDefEqTerm Γ d₁ d₂ (.idTy A a b) →
        v ≠ y → v ≠ z → v ∉ (((freeVarsType C).erase x).erase y).erase z →
        MLMDefEqTerm Γ (.elimId d₁ c₁) (.elimId d₂ c₂) (substType3 C x a y b z d₁)
    | piCodeMCong {Γ a₁ a₂ b₁ b₂} : MLMDefEqTerm Γ a₁ a₂ .mahloTy →
        MLMDefEqTerm Γ b₁ b₂ (arrowTy (.decodeMTy a₁) .mahloTy) →
        MLMDefEqTerm Γ (.piCodeM a₁ b₁) (.piCodeM a₂ b₂) .mahloTy
    | sigmaCodeMCong {Γ a₁ a₂ b₁ b₂} : MLMDefEqTerm Γ a₁ a₂ .mahloTy →
        MLMDefEqTerm Γ b₁ b₂ (arrowTy (.decodeMTy a₁) .mahloTy) →
        MLMDefEqTerm Γ (.sigmaCodeM a₁ b₁) (.sigmaCodeM a₂ b₂) .mahloTy
    | sumCodeMCong {Γ a₁ a₂ b₁ b₂} : MLMDefEqTerm Γ a₁ a₂ .mahloTy →
        MLMDefEqTerm Γ b₁ b₂ .mahloTy →
        MLMDefEqTerm Γ (.sumCodeM a₁ b₁) (.sumCodeM a₂ b₂) .mahloTy
    | wCodeMCong {Γ a₁ a₂ b₁ b₂} : MLMDefEqTerm Γ a₁ a₂ .mahloTy →
        MLMDefEqTerm Γ b₁ b₂ (arrowTy (.decodeMTy a₁) .mahloTy) →
        MLMDefEqTerm Γ (.wCodeM a₁ b₁) (.wCodeM a₂ b₂) .mahloTy
    | idCodeMCong {Γ a₁ a₂ b₁ b₂ c₁ c₂} : MLMDefEqTerm Γ a₁ a₂ .mahloTy →
        MLMDefEqTerm Γ b₁ b₂ (.decodeMTy a₁) → MLMDefEqTerm Γ c₁ c₂ (.decodeMTy a₁) →
        MLMDefEqTerm Γ (.idCodeM a₁ b₁ c₁) (.idCodeM a₂ b₂ c₂) .mahloTy
    | uCodeMCong {Γ f₁ f₂} :
        MLMDefEqTerm Γ f₁ f₂ firstOrderOpTy → MLMDefEqTerm Γ (.uCodeM f₁) (.uCodeM f₂) .mahloTy
    | decodeSubMCong {Γ f₁ f₂ a₁ a₂} : MLMDefEqTerm Γ f₁ f₂ firstOrderOpTy →
        MLMDefEqTerm Γ a₁ a₂ (.subUTy f₁) →
        MLMDefEqTerm Γ (.decodeSubM f₁ a₁) (.decodeSubM f₂ a₂) .mahloTy
    | natCodeSubEq {Γ f} : MLMHasTerm Γ f firstOrderOpTy →
        MLMDefEqTerm Γ (.decodeSubM f (.natCodeSub f)) .natCodeM .mahloTy
    | finCodeSubEq {Γ f} (n : ℕ) : MLMHasTerm Γ f firstOrderOpTy →
        MLMDefEqTerm Γ (.decodeSubM f (.finCodeSub f n)) (.finCodeM n) .mahloTy
    | piCodeSubEq {Γ x f a b} : MLMHasTerm Γ f firstOrderOpTy → MLMHasTerm Γ a (.subUTy f) →
        MLMHasTerm Γ b (arrowTy (decodeSubTy f a) (.subUTy f)) →
        x ∉ freeVarsTerm f ∪ freeVarsTerm b →
        MLMDefEqTerm Γ (.decodeSubM f (.piCodeSub f a b))
          (.piCodeM (.decodeSubM f a) (.lam x (.decodeSubM f (.app b (.var x))))) .mahloTy
    | sigmaCodeSubEq {Γ x f a b} : MLMHasTerm Γ f firstOrderOpTy → MLMHasTerm Γ a (.subUTy f) →
        MLMHasTerm Γ b (arrowTy (decodeSubTy f a) (.subUTy f)) →
        x ∉ freeVarsTerm f ∪ freeVarsTerm b →
        MLMDefEqTerm Γ (.decodeSubM f (.sigmaCodeSub f a b))
          (.sigmaCodeM (.decodeSubM f a) (.lam x (.decodeSubM f (.app b (.var x))))) .mahloTy
    | sumCodeSubEq {Γ f a b} : MLMHasTerm Γ f firstOrderOpTy → MLMHasTerm Γ a (.subUTy f) →
        MLMHasTerm Γ b (.subUTy f) →
        MLMDefEqTerm Γ (.decodeSubM f (.sumCodeSub f a b))
          (.sumCodeM (.decodeSubM f a) (.decodeSubM f b)) .mahloTy
    | wCodeSubEq {Γ x f a b} : MLMHasTerm Γ f firstOrderOpTy → MLMHasTerm Γ a (.subUTy f) →
        MLMHasTerm Γ b (arrowTy (decodeSubTy f a) (.subUTy f)) →
        x ∉ freeVarsTerm f ∪ freeVarsTerm b →
        MLMDefEqTerm Γ (.decodeSubM f (.wCodeSub f a b))
          (.wCodeM (.decodeSubM f a) (.lam x (.decodeSubM f (.app b (.var x))))) .mahloTy
    | idCodeSubEq {Γ f a b c} : MLMHasTerm Γ f firstOrderOpTy → MLMHasTerm Γ a (.subUTy f) →
        MLMHasTerm Γ b (decodeSubTy f a) → MLMHasTerm Γ c (decodeSubTy f a) →
        MLMDefEqTerm Γ (.decodeSubM f (.idCodeSub f a b c))
          (.idCodeM (.decodeSubM f a) b c) .mahloTy
    | res0Eq {Γ x f a b} : MLMHasTerm Γ f firstOrderOpTy → MLMHasTerm Γ a (.subUTy f) →
        MLMHasTerm Γ b (arrowTy (decodeSubTy f a) (.subUTy f)) →
        x ∉ freeVarsTerm f ∪ freeVarsTerm b →
        MLMDefEqTerm Γ (.decodeSubM f (.res0 f a b))
          (proj1Term (.app f (.pair (.decodeSubM f a)
            (.lam x (.decodeSubM f (.app b (.var x))))))) .mahloTy
    | res1Eq {Γ x f a b c} : MLMHasTerm Γ f firstOrderOpTy → MLMHasTerm Γ a (.subUTy f) →
        MLMHasTerm Γ b (arrowTy (decodeSubTy f a) (.subUTy f)) →
        MLMHasTerm Γ c (decodeSubTy f (.res0 f a b)) → x ∉ freeVarsTerm f ∪ freeVarsTerm b →
        MLMDefEqTerm Γ (.decodeSubM f (.res1 f a b c))
          (.app (proj2Term (.app f (.pair (.decodeSubM f a)
            (.lam x (.decodeSubM f (.app b (.var x))))))) c) .mahloTy
    | natCodeSubCong {Γ f₁ f₂} : MLMDefEqTerm Γ f₁ f₂ firstOrderOpTy →
        MLMDefEqTerm Γ (.natCodeSub f₁) (.natCodeSub f₂) (.subUTy f₁)
    | finCodeSubCong {Γ f₁ f₂} (n : ℕ) : MLMDefEqTerm Γ f₁ f₂ firstOrderOpTy →
        MLMDefEqTerm Γ (.finCodeSub f₁ n) (.finCodeSub f₂ n) (.subUTy f₁)
    | piCodeSubCong {Γ f₁ f₂ a₁ a₂ b₁ b₂} : MLMDefEqTerm Γ f₁ f₂ firstOrderOpTy →
        MLMDefEqTerm Γ a₁ a₂ (.subUTy f₁) →
        MLMDefEqTerm Γ b₁ b₂ (arrowTy (decodeSubTy f₁ a₁) (.subUTy f₁)) →
        MLMDefEqTerm Γ (.piCodeSub f₁ a₁ b₁) (.piCodeSub f₂ a₂ b₂) (.subUTy f₁)
    | sigmaCodeSubCong {Γ f₁ f₂ a₁ a₂ b₁ b₂} : MLMDefEqTerm Γ f₁ f₂ firstOrderOpTy →
        MLMDefEqTerm Γ a₁ a₂ (.subUTy f₁) →
        MLMDefEqTerm Γ b₁ b₂ (arrowTy (decodeSubTy f₁ a₁) (.subUTy f₁)) →
        MLMDefEqTerm Γ (.sigmaCodeSub f₁ a₁ b₁) (.sigmaCodeSub f₂ a₂ b₂) (.subUTy f₁)
    | sumCodeSubCong {Γ f₁ f₂ a₁ a₂ b₁ b₂} : MLMDefEqTerm Γ f₁ f₂ firstOrderOpTy →
        MLMDefEqTerm Γ a₁ a₂ (.subUTy f₁) → MLMDefEqTerm Γ b₁ b₂ (.subUTy f₁) →
        MLMDefEqTerm Γ (.sumCodeSub f₁ a₁ b₁) (.sumCodeSub f₂ a₂ b₂) (.subUTy f₁)
    | wCodeSubCong {Γ f₁ f₂ a₁ a₂ b₁ b₂} : MLMDefEqTerm Γ f₁ f₂ firstOrderOpTy →
        MLMDefEqTerm Γ a₁ a₂ (.subUTy f₁) →
        MLMDefEqTerm Γ b₁ b₂ (arrowTy (decodeSubTy f₁ a₁) (.subUTy f₁)) →
        MLMDefEqTerm Γ (.wCodeSub f₁ a₁ b₁) (.wCodeSub f₂ a₂ b₂) (.subUTy f₁)
    | idCodeSubCong {Γ f₁ f₂ a₁ a₂ b₁ b₂ c₁ c₂} : MLMDefEqTerm Γ f₁ f₂ firstOrderOpTy →
        MLMDefEqTerm Γ a₁ a₂ (.subUTy f₁) → MLMDefEqTerm Γ b₁ b₂ (decodeSubTy f₁ a₁) →
        MLMDefEqTerm Γ c₁ c₂ (decodeSubTy f₁ a₁) →
        MLMDefEqTerm Γ (.idCodeSub f₁ a₁ b₁ c₁) (.idCodeSub f₂ a₂ b₂ c₂) (.subUTy f₁)
    | res0Cong {Γ f₁ f₂ a₁ a₂ b₁ b₂} : MLMDefEqTerm Γ f₁ f₂ firstOrderOpTy →
        MLMDefEqTerm Γ a₁ a₂ (.subUTy f₁) →
        MLMDefEqTerm Γ b₁ b₂ (arrowTy (decodeSubTy f₁ a₁) (.subUTy f₁)) →
        MLMDefEqTerm Γ (.res0 f₁ a₁ b₁) (.res0 f₂ a₂ b₂) (.subUTy f₁)
    | res1Cong {Γ f₁ f₂ a₁ a₂ b₁ b₂ c₁ c₂} : MLMDefEqTerm Γ f₁ f₂ firstOrderOpTy →
        MLMDefEqTerm Γ a₁ a₂ (.subUTy f₁) →
        MLMDefEqTerm Γ b₁ b₂ (arrowTy (decodeSubTy f₁ a₁) (.subUTy f₁)) →
        MLMDefEqTerm Γ c₁ c₂ (decodeSubTy f₁ (.res0 f₁ a₁ b₁)) →
        MLMDefEqTerm Γ (.res1 f₁ a₁ b₁ c₁) (.res1 f₂ a₂ b₂ c₂) (.subUTy f₁)
end

/-! ### 2. Derived $\Sigma$-Projections and Concrete $\mathbf{MLM}$ Derivations -/

private lemma validCtx_snoc_inv {Γ : MLMCtx} {x : ℕ} {A : PreType}
    (h : MLMValidCtx (Γ ++ [(x, A)])) : MLMHasType Γ A ∧ x ∉ ctxVars Γ := by
  generalize hΔ : Γ ++ [(x, A)] = Δ at h
  cases h with
  | empty => simp at hΔ
  | extend hA hx =>
      obtain ⟨rfl, htail⟩ := List.append_inj' hΔ rfl
      injection htail with hcons
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hcons
      exact ⟨hA, hx⟩

private def ValidPrefixes (Δ : MLMCtx) : Prop :=
  MLMValidCtx Δ ∧ ∀ Γ₁ Γ₂, Δ = Γ₁ ++ Γ₂ → MLMValidCtx Γ₁

private lemma validPrefixes_snoc {Γ : MLMCtx} {x : ℕ} {A : PreType}
    (ih : ValidPrefixes Γ) (hA : MLMHasType Γ A) (hx : x ∉ ctxVars Γ) :
    ValidPrefixes (Γ ++ [(x, A)]) := by
  refine ⟨.extend hA hx, fun Γ₁ Γ₂ h ↦ ?_⟩
  rcases List.eq_nil_or_concat Γ₂ with rfl | ⟨Γ₂', p, rfl⟩
  · simp only [List.append_nil] at h; subst h; exact .extend hA hx
  · rw [List.concat_eq_append, ← List.append_assoc] at h
    exact ih.2 Γ₁ Γ₂' (List.append_inj' h rfl).1

private lemma validPrefixes_drop_snoc {Γ : MLMCtx} {x : ℕ} {A : PreType}
    (ih : ValidPrefixes (Γ ++ [(x, A)])) : ValidPrefixes Γ :=
  ⟨ih.2 Γ [(x, A)] rfl, fun Γ₁ Γ₂ h ↦ ih.2 Γ₁ (Γ₂ ++ [(x, A)]) (by simp [h, List.append_assoc])⟩

private lemma validPrefixes_weaken {Γ Δ : MLMCtx} {x : ℕ} {A : PreType}
    (ihΓ : ValidPrefixes Γ) (hA : MLMHasType Γ A) (ihΔ : ValidPrefixes (Γ ++ Δ))
    (hx : x ∉ ctxVars (Γ ++ Δ)) : ValidPrefixes (Γ ++ (x, A) :: Δ) := by
  induction Δ using List.reverseRecOn with
  | nil => exact validPrefixes_snoc ihΓ hA (by simpa using hx)
  | append_singleton Δ' p ih =>
      rcases p with ⟨y, D⟩; rw [← List.append_assoc] at ihΔ hx
      have ⟨hD, hy⟩ := validCtx_snoc_inv ihΔ.1
      have hx' : x ∉ ctxVars (Γ ++ Δ') := fun hm ↦ hx (by
        rw [ctxVars_append]; exact Finset.mem_union_left _ hm)
      have hy' : y ∉ ctxVars (Γ ++ (x, A) :: Δ') := by
        simp only [ctxVars_append, ctxVars_cons, Finset.mem_union, Finset.mem_insert,
          not_or] at hy ⊢
        exact ⟨hy.1, fun h ↦ hx (by simp [h]), hy.2⟩
      simpa [List.append_assoc] using validPrefixes_snoc
        (ih (validPrefixes_drop_snoc ihΔ) hx') (.weakenType hA hD hx') hy'

private lemma validPrefixes_subst {Γ Δ : MLMCtx} {x : ℕ} {a : PreTerm} {A : PreType}
    (iha : ValidPrefixes Γ) (ha : MLMHasTerm Γ a A)
    (ihΔ : ValidPrefixes (Γ ++ (x, A) :: Δ)) : ValidPrefixes (Γ ++ substCtx Δ x a) := by
  induction Δ using List.reverseRecOn with
  | nil => simpa using iha
  | append_singleton Δ' p ih =>
      rcases p with ⟨y, D⟩
      rw [show Γ ++ (x, A) :: (Δ' ++ [(y, D)]) = (Γ ++ (x, A) :: Δ') ++ [(y, D)] by
        simp [List.append_assoc]] at ihΔ
      have ⟨hD, hy⟩ := validCtx_snoc_inv ihΔ.1
      have hy' : y ∉ ctxVars (Γ ++ substCtx Δ' x a) := by
        simp only [ctxVars_append, ctxVars_cons, ctxVars_substCtx, Finset.mem_union,
          Finset.mem_insert, not_or] at hy ⊢; exact ⟨hy.1, hy.2.2⟩
      simpa [List.append_assoc] using validPrefixes_snoc
        (ih (validPrefixes_drop_snoc ihΔ)) (.substTypeRule ha hD) hy'

private lemma validPrefixes_ty {Γ : MLMCtx} {A : PreType} (h : MLMHasType Γ A) :
    ValidPrefixes Γ :=
  @MLMHasType.rec
    (fun Δ _ ↦ ValidPrefixes Δ)
    (fun Δ _ _ ↦ ValidPrefixes Δ)
    (fun Δ _ _ _ ↦ ValidPrefixes Δ)
    (fun _ _ _ _ ↦ True)
    (fun _ _ _ _ _ ↦ True)
    -- MLMValidCtx (2)
    ⟨.empty, fun Γ₁ Γ₂ hEq ↦ by
      obtain ⟨rfl, _⟩ := List.append_eq_nil_iff.mp hEq.symm; exact .empty⟩
    (fun hA hx ihA ↦ validPrefixes_snoc ihA hA hx)
    -- MLMHasType (13)
    (fun hA _ hx ihA ihB ↦ validPrefixes_weaken ihA hA ihB hx)
    (fun ha _ iha ihB ↦ validPrefixes_subst iha ha ihB)
    (fun _ _ ihA ↦ ihA)
    (fun _ _ ihA _ ↦ ihA)
    (fun _ _ ihA _ ↦ ihA)
    (fun _ _ ihA _ ↦ ihA)
    (fun _ ihΓ ↦ ihΓ)
    (fun _ _ ihΓ ↦ ihΓ)
    (fun _ _ ihA _ ↦ ihA)
    (fun _ _ _ ihA _ _ ↦ ihA)
    (fun _ ihΓ ↦ ihΓ)
    (fun _ iha ↦ iha)
    (fun _ ihf ↦ ihf)
    -- MLMHasTerm (38)
    (fun _ ih ↦ ih)
    (fun hA _ hx ihA ihb ↦ validPrefixes_weaken ihA hA ihb hx)
    (fun ha _ iha ihc ↦ validPrefixes_subst iha ha ihc)
    (fun _ _ iha _ ↦ iha)
    (fun _ _ iha ↦ iha)
    (fun _ ihb ↦ validPrefixes_drop_snoc ihb)
    (fun _ _ _ _ ihb _ ↦ ihb)
    (fun _ _ _ _ iha _ ↦ iha)
    (fun _ _ _ _ _ _ _ ihc _ ↦ ihc)
    (fun _ _ iha _ ↦ iha)
    (fun _ _ ihA _ ↦ ihA)
    (fun _ _ _ _ _ _ _ ihc₁ _ _ ↦ ihc₁)
    (fun _ ihΓ ↦ ihΓ)
    (fun _ iha ↦ iha)
    (fun _ _ _ _ _ iha _ _ ↦ iha)
    (fun _ _ ihΓ ↦ ihΓ)
    (fun _ _ _ _ iha _ ↦ iha)
    (fun _ _ _ _ iha _ ↦ iha)
    (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ iha _ ↦ iha)
    (fun _ iha ↦ iha)
    (fun _ _ _ _ _ _ _ _ _ ihc _ _ _ ↦ ihc)
    (fun _ ihΓ ↦ ihΓ)
    (fun _ _ ihΓ ↦ ihΓ)
    (fun _ _ iha _ ↦ iha)
    (fun _ _ iha _ ↦ iha)
    (fun _ _ iha _ ↦ iha)
    (fun _ _ iha _ ↦ iha)
    (fun _ _ _ iha _ _ ↦ iha)
    (fun _ ihf ↦ ihf)
    (fun _ _ ihf _ ↦ ihf)
    (fun _ ihf ↦ ihf)
    (fun _ _ ihf ↦ ihf)
    (fun _ _ _ ihf _ _ ↦ ihf)
    (fun _ _ _ ihf _ _ ↦ ihf)
    (fun _ _ _ ihf _ _ ↦ ihf)
    (fun _ _ _ ihf _ _ ↦ ihf)
    (fun _ _ _ _ ihf _ _ _ ↦ ihf)
    (fun _ _ _ ihf _ _ ↦ ihf)
    (fun _ _ _ _ ihf _ _ _ ↦ ihf)
    -- MLMDefEqType (22)
    (fun _ _ _ _ _ ↦ trivial) (fun _ _ _ _ ↦ trivial) (fun _ _ _ _ ↦ trivial)
    (fun _ _ ↦ trivial) (fun _ _ ↦ trivial) (fun _ _ _ _ ↦ trivial) (fun _ _ _ ↦ trivial)
    (fun _ _ _ _ ↦ trivial) (fun _ _ _ _ ↦ trivial) (fun _ _ _ _ ↦ trivial)
    (fun _ _ _ _ ↦ trivial) (fun _ _ _ _ _ _ ↦ trivial) (fun _ _ ↦ trivial)
    (fun _ _ ↦ trivial) (fun _ _ ↦ trivial) (fun _ _ _ ↦ trivial)
    (fun _ _ _ _ _ ↦ trivial) (fun _ _ _ _ _ ↦ trivial) (fun _ _ _ _ ↦ trivial)
    (fun _ _ _ _ _ ↦ trivial) (fun _ _ _ _ _ _ ↦ trivial) (fun _ _ ↦ trivial)
    -- MLMDefEqTerm (57)
    (fun _ _ _ _ _ ↦ trivial) (fun _ _ _ _ ↦ trivial) (fun _ _ _ _ ↦ trivial)
    (fun _ _ ↦ trivial) (fun _ _ ↦ trivial) (fun _ _ _ _ ↦ trivial) (fun _ _ _ _ ↦ trivial)
    (fun _ _ _ ↦ trivial) (fun _ _ _ _ ↦ trivial) (fun _ _ _ _ _ ↦ trivial)
    (fun _ _ ↦ trivial) (fun _ _ _ _ _ _ ↦ trivial) (fun _ _ _ _ _ _ _ _ _ _ _ _ _ ↦ trivial)
    (fun _ _ _ _ _ _ ↦ trivial) (fun _ _ _ _ _ _ _ _ _ ↦ trivial)
    (fun _ _ _ _ _ _ _ _ _ _ ↦ trivial) (fun _ _ _ _ _ _ _ _ _ _ ↦ trivial)
    (fun _ _ _ _ ↦ trivial) (fun _ _ _ _ ↦ trivial) (fun _ _ _ _ _ _ _ _ _ _ ↦ trivial)
    (fun _ _ _ _ _ _ ↦ trivial) (fun _ _ _ _ _ _ _ _ ↦ trivial) (fun _ _ ↦ trivial)
    (fun _ _ _ _ _ _ _ _ ↦ trivial) (fun _ _ _ _ _ ↦ trivial) (fun _ _ _ _ _ _ ↦ trivial)
    (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ↦ trivial) (fun _ _ _ _ _ _ ↦ trivial)
    (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ↦ trivial) (fun _ _ _ _ _ _ _ _ _ ↦ trivial)
    (fun _ _ ↦ trivial) (fun _ _ _ _ _ _ _ _ _ _ _ _ _ ↦ trivial)
    (fun _ _ _ _ ↦ trivial) (fun _ _ _ _ ↦ trivial) (fun _ _ _ _ ↦ trivial)
    (fun _ _ _ _ ↦ trivial) (fun _ _ _ _ _ _ ↦ trivial) (fun _ _ ↦ trivial)
    (fun _ _ _ _ ↦ trivial) (fun _ _ ↦ trivial) (fun _ _ _ ↦ trivial)
    (fun _ _ _ _ _ _ _ ↦ trivial) (fun _ _ _ _ _ _ _ ↦ trivial)
    (fun _ _ _ _ _ _ ↦ trivial) (fun _ _ _ _ _ _ _ ↦ trivial)
    (fun _ _ _ _ _ _ _ _ ↦ trivial) (fun _ _ _ _ _ _ _ ↦ trivial)
    (fun _ _ _ _ _ _ _ _ _ ↦ trivial) (fun _ _ ↦ trivial) (fun _ _ _ ↦ trivial)
    (fun _ _ _ _ _ _ ↦ trivial) (fun _ _ _ _ _ _ ↦ trivial) (fun _ _ _ _ _ _ ↦ trivial)
    (fun _ _ _ _ _ _ ↦ trivial) (fun _ _ _ _ _ _ _ _ ↦ trivial)
    (fun _ _ _ _ _ _ ↦ trivial) (fun _ _ _ _ _ _ _ _ ↦ trivial)
    Γ A h

private lemma substTypeRule_nil {Γ : MLMCtx} {x : ℕ} {a : PreTerm} {A B : PreType}
    (ha : MLMHasTerm Γ a A) (hB : MLMHasType (Γ ++ [(x, A)]) B) :
    MLMHasType Γ (substType B x a) := by
  simpa using MLMHasType.substTypeRule (Δ := []) ha hB

private lemma substCongType_nil {Γ : MLMCtx} {x : ℕ} {a b : PreTerm} {A B : PreType}
    (hab : MLMDefEqTerm Γ a b A) (hB : MLMHasType (Γ ++ [(x, A)]) B) :
    MLMDefEqType Γ (substType B x a) (substType B x b) := by
  simpa using MLMDefEqType.substCongType (Δ := []) hab hB

private lemma sigma_alpha_setup {Γ : MLMCtx} {x x' : ℕ} {A B : PreType}
    (hB : MLMHasType (Γ ++ [(x, A)]) B) (hx'Γ : x' ∉ ctxVars Γ) (hx'B : x' ∉ freeVarsType B)
    (hx'x : x' ≠ x) :
    MLMHasType Γ A ∧ MLMHasType (Γ ++ [(x', A)]) (substType B x (.var x')) ∧
      MLMDefEqType Γ (.sigmaTy x A B) (.sigmaTy x' A (substType B x (.var x'))) := by
  have ⟨hA, _⟩ := validCtx_snoc_inv (validPrefixes_ty hB).1
  have hB' : MLMHasType (Γ ++ [(x', A)]) (substType B x (.var x')) := substTypeRule_nil
    (.assumption (Γ := Γ) (Δ := []) (.extend hA hx'Γ))
    (by
      have hw : MLMHasType (Γ ++ (x', A) :: [(x, A)]) B :=
        MLMHasType.weakenType (Δ := [(x, A)]) hA hB (by simp [hx'Γ, hx'x])
      simpa [List.append_assoc] using hw)
  exact ⟨hA, hB', .typeEqAlpha (.sigmaFm hA hB) (alphaEqType_sigma_rename A B hx'B)⟩

/-- Derived $\Sigma$-first-projection typing rule:
$\Gamma, x : A \vdash B\;\mathrm{type}$ and $\Gamma \vdash c : \Sigma_{(x : A)} B$ imply
$\Gamma \vdash \mathsf{p}_1(c) : A$. -/
theorem mlmHasTerm_proj1 {Γ : MLMCtx} {x : ℕ} {A B : PreType} {c : PreTerm}
    (hB : MLMHasType (Γ ++ [(x, A)]) B) (hc : MLMHasTerm Γ c (.sigmaTy x A B)) :
    MLMHasTerm Γ (proj1Term c) A := by
  set S₀ := ctxVars Γ ∪ (freeVarsType A ∪ (freeVarsType B ∪ {x}))
  set x' := freshVar S₀; have hx'S : x' ∉ S₀ := freshVar_notMem S₀
  simp only [S₀, Finset.mem_union, Finset.mem_singleton, not_or] at hx'S
  rcases hx'S with ⟨hx'Γ, hx'A, hx'B, hx'x⟩
  obtain ⟨hA, hB', hEqSig⟩ := sigma_alpha_setup hB hx'Γ hx'B hx'x
  set B' := substType B x (.var x')
  set z := freshVar (insert x' S₀); have hzS : z ∉ insert x' S₀ := freshVar_notMem _
  simp only [S₀, Finset.mem_insert, Finset.mem_union, Finset.mem_singleton, not_or] at hzS
  rcases hzS with ⟨_, hzΓ, hzA, _, _⟩
  set y' := freshVar (insert z (insert x' S₀))
  have hy'S : y' ∉ insert z (insert x' S₀) := freshVar_notMem _
  simp only [S₀, Finset.mem_insert, Finset.mem_union, Finset.mem_singleton, not_or] at hy'S
  rcases hy'S with ⟨_, hy'x', hy'Γ, hy'A, _, _⟩
  have hMot : MLMHasType (Γ ++ [(z, .sigmaTy x' A B')]) A :=
    .weakenType (Δ := []) (.sigmaFm hA hB') (by simpa using hA) (by simpa using hzΓ)
  have hvx : MLMHasTerm (Γ ++ [(x', A), (y', B')]) (.var x')
      (substType A z (.pair (.var x') (.var y'))) := by
    rw [substType_of_notMem_freeVars hzA]
    exact .assumption (Γ := Γ) (Δ := [(y', B')]) (by
      simpa [List.append_assoc] using MLMValidCtx.extend hB' (by simp [hy'Γ, hy'x']))
  have hd₀ : MLMHasTerm Γ (.lam 0 (.lam 1 (.var 0)))
      (.piTy x' A (.piTy y' B' (substType A z (.pair (.var x') (.var y'))))) :=
    .termAlpha (.piIntro (.piIntro (by simpa [List.append_assoc] using hvx)))
      (alphaEqTerm_proj1_lam (Ne.symm hy'x'))
  have hres := MLMHasTerm.sigmaElim hMot hd₀ (.termConv hc hEqSig) (Ne.symm hy'x')
    (fun hm ↦ hx'A (Finset.mem_of_mem_erase hm)) (fun hm ↦ hy'A (Finset.mem_of_mem_erase hm))
  rwa [substType_of_notMem_freeVars hzA] at hres

/-- Derived $\Sigma$-first-projection $\beta$-equality rule:
$\Gamma, x : A \vdash B\;\mathrm{type}$, $\Gamma \vdash a : A$, and
$\Gamma \vdash b : B[a / x]$ imply $\Gamma \vdash \mathsf{p}_1((a, b)) = a : A$. -/
theorem mlmDefEqTerm_proj1_pair {Γ : MLMCtx} {x : ℕ} {A B : PreType} {a b : PreTerm}
    (hB : MLMHasType (Γ ++ [(x, A)]) B) (ha : MLMHasTerm Γ a A)
    (hb : MLMHasTerm Γ b (substType B x a)) :
    MLMDefEqTerm Γ (proj1Term (.pair a b)) a A := by
  set S₀ := ctxVars Γ ∪ (freeVarsType A ∪ (freeVarsType B ∪ (freeVarsTerm a ∪ {x})))
  set x' := freshVar S₀; have hx'S : x' ∉ S₀ := freshVar_notMem S₀
  simp only [S₀, Finset.mem_union, Finset.mem_singleton, not_or] at hx'S
  rcases hx'S with ⟨hx'Γ, hx'A, hx'B, _, hx'x⟩
  obtain ⟨hA, hB', _⟩ := sigma_alpha_setup hB hx'Γ hx'B hx'x
  set B' := substType B x (.var x')
  have hB'a_ty : MLMHasType Γ (substType B' x' a) := substTypeRule_nil ha hB'
  have hb' : MLMHasTerm Γ b (substType B' x' a) := .termConv hb (.typeSymm (.typeEqAlpha hB'a_ty
    (by simpa [B'] using alphaEqType_substType_comp B x x' (.var x') a (Or.inr hx'B))))
  set z := freshVar (insert x' S₀); have hzS : z ∉ insert x' S₀ := freshVar_notMem _
  simp only [S₀, Finset.mem_insert, Finset.mem_union, Finset.mem_singleton, not_or] at hzS
  rcases hzS with ⟨_, hzΓ, hzA, _, _, _⟩
  set y' := freshVar (insert z (insert x' S₀))
  have hy'S : y' ∉ insert z (insert x' S₀) := freshVar_notMem _
  simp only [S₀, Finset.mem_insert, Finset.mem_union, Finset.mem_singleton, not_or] at hy'S
  rcases hy'S with ⟨_, hy'x', hy'Γ, hy'A, _, hy'a, _⟩
  have hMot : MLMHasType (Γ ++ [(z, .sigmaTy x' A B')]) A :=
    .weakenType (Δ := []) (.sigmaFm hA hB') (by simpa using hA) (by simpa using hzΓ)
  have hvx : MLMHasTerm (Γ ++ [(x', A), (y', B')]) (.var x') A :=
    .assumption (Γ := Γ) (Δ := [(y', B')]) (by
      simpa [List.append_assoc] using MLMValidCtx.extend hB' (by simp [hy'Γ, hy'x']))
  have hlam1 : MLMHasTerm (Γ ++ [(x', A)]) (.lam y' (.var x')) (.piTy y' B' A) :=
    .piIntro (by simpa [List.append_assoc] using hvx)
  have hd : MLMHasTerm Γ (.lam x' (.lam y' (.var x'))) (.piTy x' A (.piTy y' B' A)) :=
    .piIntro hlam1
  have hstep1 : MLMDefEqTerm Γ (proj1Term (.pair a b))
      (.app (.app (.lam 0 (.lam 1 (.var 0))) a) b) A := by
    have h := MLMDefEqTerm.sigmaEq hB' ha hb' hMot
      (by rw [substType_of_notMem_freeVars hzA]
          exact .termAlpha hd (alphaEqTerm_proj1_lam (Ne.symm hy'x')))
      (Ne.symm hy'x') (fun hm ↦ hx'A (Finset.mem_of_mem_erase hm))
      (fun hm ↦ hy'A (Finset.mem_of_mem_erase hm))
    rwa [substType_of_notMem_freeVars hzA] at h
  have happ1 : MLMDefEqTerm Γ (.app (.lam 0 (.lam 1 (.var 0))) a) (.lam y' a)
      (.piTy y' (substType B' x' a) A) := by
    have hA_x' : MLMHasType (Γ ++ [(x', A)]) A :=
      .weakenType (Δ := []) hA (by simpa using hA) (by simpa using hx'Γ)
    have hA_x'y' : MLMHasType ((Γ ++ [(x', A)]) ++ [(y', B')]) A :=
      .weakenType (Δ := []) hB' (by simpa using hA_x') (by simp [hy'Γ, hy'x'])
    have hc1 := MLMDefEqTerm.piElimCong (.piFm hB' hA_x'y')
      (.termSymm (.termEqAlpha hd (alphaEqTerm_proj1_lam (Ne.symm hy'x')))) (.termRefl ha)
    have hb1 := MLMDefEqTerm.piEqBeta hlam1 ha
    rw [substTerm_lam_simple (.var x') a hy'x' hy'a, substTerm_var_eq] at hb1
    rw [substType_pi_simple B' A a hy'x' hy'a, substType_of_notMem_freeVars hx'A] at hc1 hb1
    exact .termTrans hc1 hb1
  have happ2 : MLMDefEqTerm Γ (.app (.app (.lam 0 (.lam 1 (.var 0))) a) b) a A := by
    have hc2 := MLMDefEqTerm.piElimCong
      (.weakenType (Δ := []) hB'a_ty (by simpa using hA) (by simpa using hy'Γ))
      happ1 (.termRefl hb')
    have hb2 := MLMDefEqTerm.piEqBeta
      (.weakenTerm (Δ := []) hB'a_ty (by simpa using ha) (by simpa using hy'Γ)) hb'
    rw [substTerm_of_notMem_freeVars hy'a, substType_of_notMem_freeVars hy'A] at hb2
    rw [substType_of_notMem_freeVars hy'A] at hc2
    exact .termTrans hc2 hb2
  exact .termTrans hstep1 happ2

private lemma proj2_elim_setup {Γ : MLMCtx} {x' z y' : ℕ} {A B' : PreType}
    (hA : MLMHasType Γ A) (hB' : MLMHasType (Γ ++ [(x', A)]) B')
    (hx'Γ : x' ∉ ctxVars Γ) (hzΓ : z ∉ ctxVars Γ) (hzB' : z ∉ freeVarsType B')
    (hzx' : z ≠ x') (hy'Γ : y' ∉ ctxVars Γ) (hy'x' : y' ≠ x') (hy'z : y' ≠ z)
    (hy'C : y' ∉ freeVarsType (substType B' x' (proj1Term (.var z)))) :
    let C := substType B' x' (proj1Term (.var z))
    MLMHasType (Γ ++ [(z, .sigmaTy x' A B')]) C ∧
      MLMHasTerm Γ (.lam 0 (.lam 1 (.var 1)))
        (.piTy x' A (.piTy y' B' (substType C z (.pair (.var x') (.var y'))))) ∧
      x' ∉ (freeVarsType C).erase z ∧ y' ∉ (freeVarsType C).erase z ∧
      ∀ t, AlphaEqType (substType C z t) (substType B' x' (proj1Term t)) := by
  dsimp only; set C := substType B' x' (proj1Term (.var z))
  have hSig' : MLMHasType Γ (.sigmaTy x' A B') := .sigmaFm hA hB'
  have hB'z : MLMHasType ((Γ ++ [(z, .sigmaTy x' A B')]) ++ [(x', A)]) B' := by
    simpa [List.append_assoc] using MLMHasType.weakenType (Δ := [(x', A)]) hSig' hB'
      (by simp [hzΓ, hzx'])
  have hp1z : MLMHasTerm (Γ ++ [(z, .sigmaTy x' A B')]) (proj1Term (.var z)) A :=
    mlmHasTerm_proj1 hB'z (.assumption (Γ := Γ) (Δ := []) (.extend hSig' (by simp [hzΓ])))
  have hMot : MLMHasType (Γ ++ [(z, .sigmaTy x' A B')]) C := substTypeRule_nil hp1z hB'z
  have hx'C : x' ∉ (freeVarsType C).erase z := fun hm ↦
    notMem_freeVarsType_substType_self (by simp [hzx'.symm]) (Finset.mem_of_mem_erase hm)
  have hC_sub : ∀ t, AlphaEqType (substType C z t) (substType B' x' (proj1Term t)) := fun t ↦ by
    simpa [C, substTerm_proj1_var] using
      alphaEqType_substType_comp B' x' z (proj1Term (.var z)) t (Or.inr hzB')
  set Δ := Γ ++ [(x', A), (y', B')]
  have hvΔ : MLMValidCtx Δ := by
    simpa [Δ, List.append_assoc] using MLMValidCtx.extend hB' (by simp [hy'Γ, hy'x'])
  set Sw := ctxVars Δ ∪ (freeVarsType A ∪ freeVarsType B')
  set w := freshVar Sw; have hwS : w ∉ Sw := freshVar_notMem Sw
  simp only [Sw, Finset.mem_union, not_or] at hwS; rcases hwS with ⟨hwΔ, _, hwB'⟩
  have hwΓ : w ∉ ctxVars Γ := fun hm ↦ hwΔ (by simp [Δ, hm])
  have hwx' : w ≠ x' := fun h ↦ hwΔ (by simp [Δ, h])
  have hwy' : w ≠ y' := fun h ↦ hwΔ (by simp [Δ, h])
  obtain ⟨_, hBw₀, hEqSig_w⟩ := sigma_alpha_setup hB' hwΓ hwB' hwx'
  set Bw := substType B' x' (.var w)
  have hBw_x' : MLMHasType ((Γ ++ [(x', A)]) ++ [(w, A)]) Bw := by
    simpa [List.append_assoc] using MLMHasType.weakenType (Δ := [(w, A)]) hA hBw₀
      (by simp [hx'Γ, hwx'.symm])
  have hBw_Δ : MLMHasType (Δ ++ [(w, A)]) Bw := by
    simpa [Δ, List.append_assoc] using MLMHasType.weakenType (Δ := [(w, A)]) hB' hBw_x'
      (by simp [hy'Γ, hy'x', hwy'.symm])
  have hx'_Δ : MLMHasTerm Δ (.var x') A := .assumption (Γ := Γ) (Δ := [(y', B')]) hvΔ
  have hy'_B' : MLMHasTerm Δ (.var y') B' := by
    have h := MLMHasTerm.assumption (Γ := Γ ++ [(x', A)]) (x := y') (A := B') (Δ := [])
      (by simpa [List.append_assoc] using hvΔ)
    simpa [Δ, List.append_assoc] using h
  have hy'ctx : y' ∉ ctxVars (Γ ++ [(x', A)]) := by
    simp [hy'Γ, hy'x']
  have hB'_Δ : MLMHasType Δ B' := by
    have h1 := MLMHasType.weakenType (Δ := []) (x := y') hB' (by simpa using hB')
      (by simpa using hy'ctx)
    simpa [Δ, List.append_assoc] using h1
  have hEq_B'_Bw : MLMDefEqType Δ B' (substType Bw w (.var x')) := .typeEqAlpha hB'_Δ
    (by simpa [Bw] using
      (alphaEqType_substType_comp B' x' w (.var w) (.var x') (Or.inr hwB')).symm)
  have hy'_Bw : MLMHasTerm Δ (.var y') (substType Bw w (.var x')) := .termConv hy'_B' hEq_B'_Bw
  have hp1_eq := mlmDefEqTerm_proj1_pair hBw_Δ hx'_Δ hy'_Bw
  have hCong := substCongType_nil (.termSymm hp1_eq) hBw_Δ
  have hSigw_Δ : MLMDefEqType Δ (.sigmaTy x' A B') (.sigmaTy w A Bw) := by
    have h1 : MLMDefEqType (Γ ++ (x', A) :: []) (.sigmaTy x' A B') (.sigmaTy w A Bw) :=
      MLMDefEqType.weakenDefEqType (Δ := []) hA (by simpa using hEqSig_w) (by simpa using hx'Γ)
    have h2 := MLMDefEqType.weakenDefEqType (Δ := []) (x := y') hB' (by simpa using h1)
      (by simpa [List.append_assoc] using hy'ctx)
    simpa [Δ, List.append_assoc] using h2
  have hpair_Δ : MLMHasTerm Δ (.pair (.var x') (.var y')) (.sigmaTy x' A B') :=
    .termConv (.sigmaIntro hBw_Δ hx'_Δ hy'_Bw) (.typeSymm hSigw_Δ)
  have hMot_x' : MLMHasType ((Γ ++ [(x', A)]) ++ [(z, .sigmaTy x' A B')]) C := by
    simpa [List.append_assoc] using MLMHasType.weakenType (Δ := [(z, .sigmaTy x' A B')]) hA hMot
      (by simp [hx'Γ, hzx'.symm])
  have hMot_Δ : MLMHasType (Δ ++ [(z, .sigmaTy x' A B')]) C := by
    simpa [Δ, List.append_assoc] using MLMHasType.weakenType (Δ := [(z, .sigmaTy x' A B')]) hB'
      hMot_x' (by simp [hy'Γ, hy'x', hy'z])
  have hCpair_Δ : MLMHasType Δ (substType C z (.pair (.var x') (.var y'))) :=
    substTypeRule_nil hpair_Δ hMot_Δ
  have hα_pair : AlphaEqType (substType C z (.pair (.var x') (.var y')))
      (substType Bw w (proj1Term (.pair (.var x') (.var y')))) :=
    (hC_sub _).trans (by simpa [Bw] using
      (alphaEqType_substType_comp B' x' w (.var w) _ (Or.inr hwB')).symm)
  have hy'_C : MLMHasTerm Δ (.var y') (substType C z (.pair (.var x') (.var y'))) :=
    .termConv hy'_B' (.typeTrans hEq_B'_Bw (.typeTrans hCong
      (.typeSymm (.typeEqAlpha hCpair_Δ hα_pair))))
  have hd₀ : MLMHasTerm Γ (.lam 0 (.lam 1 (.var 1)))
      (.piTy x' A (.piTy y' B' (substType C z (.pair (.var x') (.var y'))))) :=
    .termAlpha (.piIntro (.piIntro (by simpa [Δ, List.append_assoc] using hy'_C)))
      (alphaEqTerm_proj2_lam x' y')
  exact ⟨hMot, hd₀, hx'C, fun hm ↦ hy'C (Finset.mem_of_mem_erase hm), hC_sub⟩

/-- Derived $\Sigma$-second-projection typing rule:
$\Gamma, x : A \vdash B\;\mathrm{type}$ and $\Gamma \vdash c : \Sigma_{(x : A)} B$ imply
$\Gamma \vdash \mathsf{p}_2(c) : B[\mathsf{p}_1(c) / x]$. -/
theorem mlmHasTerm_proj2 {Γ : MLMCtx} {x : ℕ} {A B : PreType} {c : PreTerm}
    (hB : MLMHasType (Γ ++ [(x, A)]) B) (hc : MLMHasTerm Γ c (.sigmaTy x A B)) :
    MLMHasTerm Γ (proj2Term c) (substType B x (proj1Term c)) := by
  set S₀ := ctxVars Γ ∪ (freeVarsType A ∪ (freeVarsType B ∪ {x}))
  set x' := freshVar S₀; have hx'S : x' ∉ S₀ := freshVar_notMem S₀
  simp only [S₀, Finset.mem_union, Finset.mem_singleton, not_or] at hx'S
  rcases hx'S with ⟨hx'Γ, _, hx'B, hx'x⟩
  obtain ⟨hA, hB', hEqSig⟩ := sigma_alpha_setup hB hx'Γ hx'B hx'x
  set B' := substType B x (.var x')
  have hc' : MLMHasTerm Γ c (.sigmaTy x' A B') := .termConv hc hEqSig
  set S₁ := insert x' (S₀ ∪ freeVarsType B')
  set z := freshVar S₁; have hzS : z ∉ S₁ := freshVar_notMem S₁
  simp only [S₁, S₀, Finset.mem_insert, Finset.mem_union, Finset.mem_singleton, not_or] at hzS
  rcases hzS with ⟨hzx', ⟨hzΓ, _, _, _⟩, hzB'⟩
  set C := substType B' x' (proj1Term (.var z))
  set S₂ := insert z (S₁ ∪ freeVarsType C)
  set y' := freshVar S₂; have hy'S : y' ∉ S₂ := freshVar_notMem S₂
  simp only [S₂, S₁, S₀, Finset.mem_insert, Finset.mem_union, Finset.mem_singleton, not_or] at hy'S
  rcases hy'S with ⟨hy'z, ⟨hy'x', ⟨hy'Γ, _, _, _⟩, _⟩, hy'C⟩
  obtain ⟨hMot, hd₀, hx'C, hy'Ce, hC_sub⟩ :=
    proj2_elim_setup hA hB' hx'Γ hzΓ hzB' hzx' hy'Γ hy'x' hy'z hy'C
  have hres := MLMHasTerm.sigmaElim hMot hd₀ hc' (Ne.symm hy'x') hx'C hy'Ce
  have hα : AlphaEqType (substType C z c) (substType B x (proj1Term c)) :=
    (hC_sub c).trans (by simpa [B'] using
      alphaEqType_substType_comp B x x' (.var x') (proj1Term c) (Or.inr hx'B))
  exact .termConv hres (.typeEqAlpha (substTypeRule_nil hc' hMot) hα)

/-- Derived $\Sigma$-second-projection $\beta$-equality rule:
$\Gamma, x : A \vdash B\;\mathrm{type}$, $\Gamma \vdash a : A$, and
$\Gamma \vdash b : B[a / x]$ imply
$\Gamma \vdash \mathsf{p}_2((a, b)) = b : B[\mathsf{p}_1((a, b)) / x]$. -/
theorem mlmDefEqTerm_proj2_pair {Γ : MLMCtx} {x : ℕ} {A B : PreType} {a b : PreTerm}
    (hB : MLMHasType (Γ ++ [(x, A)]) B) (ha : MLMHasTerm Γ a A)
    (hb : MLMHasTerm Γ b (substType B x a)) :
    MLMDefEqTerm Γ (proj2Term (.pair a b)) b (substType B x (proj1Term (.pair a b))) := by
  set S₀ := ctxVars Γ ∪ (freeVarsType A ∪ (freeVarsType B ∪ (freeVarsTerm a ∪ {x})))
  set x' := freshVar S₀; have hx'S : x' ∉ S₀ := freshVar_notMem S₀
  simp only [S₀, Finset.mem_union, Finset.mem_singleton, not_or] at hx'S
  rcases hx'S with ⟨hx'Γ, _, hx'B, _, hx'x⟩
  obtain ⟨hA, hB', _⟩ := sigma_alpha_setup hB hx'Γ hx'B hx'x
  set B' := substType B x (.var x')
  have hB'a_ty : MLMHasType Γ (substType B' x' a) := substTypeRule_nil ha hB'
  have hα_Ba : AlphaEqType (substType B' x' a) (substType B x a) := by
    simpa [B'] using alphaEqType_substType_comp B x x' (.var x') a (Or.inr hx'B)
  have hb' : MLMHasTerm Γ b (substType B' x' a) :=
    .termConv hb (.typeSymm (.typeEqAlpha hB'a_ty hα_Ba))
  set S₁ := insert x' (S₀ ∪ freeVarsType B')
  set z := freshVar S₁; have hzS : z ∉ S₁ := freshVar_notMem S₁
  simp only [S₁, S₀, Finset.mem_insert, Finset.mem_union, Finset.mem_singleton, not_or] at hzS
  rcases hzS with ⟨hzx', ⟨hzΓ, _, _, _, _⟩, hzB'⟩
  set C := substType B' x' (proj1Term (.var z))
  set S₂ := insert z (S₁ ∪ (freeVarsType C ∪ freeVarsType (substType B' x' a)))
  set y' := freshVar S₂; have hy'S : y' ∉ S₂ := freshVar_notMem S₂
  simp only [S₂, S₁, S₀, Finset.mem_insert, Finset.mem_union, Finset.mem_singleton, not_or] at hy'S
  rcases hy'S with ⟨hy'z, ⟨hy'x', ⟨hy'Γ, _, _, hy'a, _⟩, _⟩, hy'C, hy'B'a⟩
  obtain ⟨hMot, hd₀, hx'C, hy'Ce, hC_sub⟩ :=
    proj2_elim_setup hA hB' hx'Γ hzΓ hzB' hzx' hy'Γ hy'x' hy'z hy'C
  have hstep1_raw := MLMDefEqTerm.sigmaEq hB' ha hb' hMot hd₀ (Ne.symm hy'x') hx'C hy'Ce
  have hα_pair : AlphaEqType (substType C z (.pair a b))
      (substType B x (proj1Term (.pair a b))) :=
    (hC_sub _).trans (by simpa [B'] using
      alphaEqType_substType_comp B x x' (.var x') (proj1Term (.pair a b)) (Or.inr hx'B))
  have hstep1 : MLMDefEqTerm Γ (proj2Term (.pair a b))
      (.app (.app (.lam 0 (.lam 1 (.var 1))) a) b) (substType B x (proj1Term (.pair a b))) :=
    .termEqConv hstep1_raw (.typeEqAlpha
      (substTypeRule_nil (.sigmaIntro hB' ha hb') hMot) hα_pair)
  have hvy' : MLMHasTerm (Γ ++ [(x', A), (y', B')]) (.var y') B' := by
    have h := MLMHasTerm.assumption (Γ := Γ ++ [(x', A)]) (x := y') (A := B') (Δ := [])
      (by simpa [List.append_assoc] using MLMValidCtx.extend hB' (by simp [hy'Γ, hy'x']))
    simpa [List.append_assoc] using h
  have hlam1 : MLMHasTerm (Γ ++ [(x', A)]) (.lam y' (.var y')) (.piTy y' B' B') :=
    .piIntro (by simpa [List.append_assoc] using hvy')
  have hd_s : MLMHasTerm Γ (.lam x' (.lam y' (.var y'))) (.piTy x' A (.piTy y' B' B')) :=
    .piIntro hlam1
  have happ1 : MLMDefEqTerm Γ (.app (.lam 0 (.lam 1 (.var 1))) a) (.lam y' (.var y'))
      (.piTy y' (substType B' x' a) (substType B' x' a)) := by
    have hc1 := MLMDefEqTerm.piElimCong (.piFm hB' (.weakenType (Δ := []) hB'
      (by simpa using hB') (by simp [hy'Γ, hy'x'])))
      (.termSymm (.termEqAlpha hd_s (alphaEqTerm_proj2_lam x' y'))) (.termRefl ha)
    have hb1 := MLMDefEqTerm.piEqBeta hlam1 ha
    rw [substTerm_of_notMem_freeVars (by simp)] at hb1
    rw [substType_pi_simple B' B' a hy'x' hy'a] at hc1 hb1
    exact .termTrans hc1 hb1
  have happ2 : MLMDefEqTerm Γ (.app (.app (.lam 0 (.lam 1 (.var 1))) a) b) b
      (substType B' x' a) := by
    have hc2 := MLMDefEqTerm.piElimCong
      (.weakenType (Δ := []) hB'a_ty (by simpa using hB'a_ty) (by simpa using hy'Γ))
      happ1 (.termRefl hb')
    have hb2 := MLMDefEqTerm.piEqBeta (.assumption (Γ := Γ) (Δ := []) (x := y')
      (.extend hB'a_ty hy'Γ)) hb'
    rw [substTerm_var_eq, substType_of_notMem_freeVars hy'B'a] at hb2
    rw [substType_of_notMem_freeVars hy'B'a] at hc2
    exact .termTrans hc2 hb2
  have hEq_ty : MLMDefEqType Γ (substType B' x' a) (substType B x (proj1Term (.pair a b))) :=
    .typeTrans (.typeEqAlpha hB'a_ty hα_Ba)
      (substCongType_nil (.termSymm (mlmDefEqTerm_proj1_pair hB ha hb)) hB)
  exact .termTrans hstep1 (.termEqConv happ2 hEq_ty)

/-- The empty context $\emptyset$ is a valid $\mathbf{MLM}$ context. -/
theorem mlmValidCtx_nil : MLMValidCtx [] := .empty

/-- The Mahlo universe $\mathbb{M}$ is a well-formed type in the empty context. -/
theorem mlmHasType_mahlo_nil : MLMHasType [] .mahloTy := .mahloFm .empty

/-- The natural-number code $\widehat{\mathrm{N}}_{\mathbb{M}}$ has type $\mathbb{M}$ in the empty
context. -/
theorem mlmHasTerm_natCodeM_nil : MLMHasTerm [] .natCodeM .mahloTy := .natCodeMIntro .empty

/-- Decoding $\widehat{\mathrm{N}}_{\mathbb{M}}$ via $\mathrm{T}_{\mathbb{M}}$ is definitionally
equal to $\mathrm{N}$ in the empty context. -/
theorem mlmDefEqType_decodeM_natCodeM_nil : MLMDefEqType [] (.decodeMTy .natCodeM) .natTy :=
  .natCodeMEq .empty

/-- The small-family type $\mathrm{Fam}(\mathbb{M}) = \Sigma_{(x : \mathbb{M})}
(\mathrm{T}_{\mathbb{M}}(x) \to \mathbb{M})$ is well-formed in the empty context. -/
theorem mlmHasType_famMTy_nil : MLMHasType [] famMTy := by
  have hM : MLMHasType [] .mahloTy := .mahloFm .empty
  have hv0 : MLMValidCtx [(0, .mahloTy)] := .extend hM (by simp)
  have hT0 : MLMHasType [(0, .mahloTy)] (.decodeMTy (.var 0)) :=
    .decodeMFm (.assumption (Γ := []) (Δ := []) hv0)
  set S := freeVarsType (.decodeMTy (.var 0)) ∪ freeVarsType .mahloTy
  set u := freshVar S
  have hu0 : u ≠ 0 := by
    intro h
    have hmem : (0 : ℕ) ∈ S := by simp [S]
    have hfresh : u ∉ S := freshVar_notMem S
    rw [h] at hfresh
    exact hfresh hmem
  have hu_ctx : u ∉ ctxVars [(0, .mahloTy)] := by
    simpa [ctxVars_cons, ctxVars_nil] using hu0
  have hArr : MLMHasType [(0, .mahloTy)] (arrowTy (.decodeMTy (.var 0)) .mahloTy) :=
    .piFm hT0 (.mahloFm (.extend hT0 hu_ctx))
  exact .sigmaFm hM hArr

/-- Mahlo reflection on the identity universe operator $\lambda x. x$:
$\emptyset \vdash \widehat{\mathrm{U}}_{\lambda x. x} : \mathbb{M}$ and
$\emptyset \vdash \mathrm{T}_{\mathbb{M}}(\widehat{\mathrm{U}}_{\lambda x. x}) =
\mathrm{U}_{\lambda x. x}$. -/
theorem mlmHasTerm_idOp_subUniverse (x : ℕ) :
    MLMHasTerm [] (.uCodeM (.lam x (.var x))) .mahloTy ∧
      MLMDefEqType [] (.decodeMTy (.uCodeM (.lam x (.var x)))) (.subUTy (.lam x (.var x))) := by
  have hFam := mlmHasType_famMTy_nil
  set v := freshVar (freeVarsType famMTy ∪ freeVarsType famMTy)
  have hid_v : MLMHasTerm [] (.lam v (.var v)) firstOrderOpTy :=
    .piIntro (.assumption (Γ := []) (Δ := []) (.extend hFam (by simp)))
  have hid_x : MLMHasTerm [] (.lam x (.var x)) firstOrderOpTy :=
    .termAlpha hid_v (alphaEqTerm_lam_id v x)
  exact ⟨.uCodeMIntro hid_x, .uCodeMEq hid_x⟩

end Papers.arxiv_2402_15074

end
