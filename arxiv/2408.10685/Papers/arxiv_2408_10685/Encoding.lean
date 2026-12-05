module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Raz Lotan, Eden Frenkel, Sharon Shoham,
   "Proving Cutoff Bounds for Safety Properties in First-Order Logic", arXiv:2408.10685,
   https://arxiv.org/abs/2408.10685. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_10685.Cutoff

import Mathlib.Basic.Finite.Sum
import Mathlib.Data.Set.Card

/-!
# First-Order Encoding of Size-Reducing Simulations

This module formalizes Section 4 (`sec:smt_encoding`, `main.tex:528-784`), the corresponding
appendix proofs (`main.tex:1067-1191`), and the hint soundness rule of Section 5.1
(`main.tex:860-883`) of Raz Lotan, Eden Frenkel, and Sharon Shoham, *Proving Cutoff Bounds for
Safety Properties in First-Order Logic* (`arXiv:2408.10685`):

- Definition 4 (`def: relation_from_sq`, `main.tex:571-580`): `IsEtaSubstructure`,
  `sizeReducingRel` ($H_\eta$), and `finSizeReducingRel` ($H_\eta \cap (S_{\mathrm{fin}} \times
  S_{\mathrm{fin}})$).
- Lemma 2 (`lem:size_reduction` / `lem:size_reduction_app`, `main.tex:588-590, 1067-1072`):
  `card_lt_of_sizeReducingRel`.
- Definition 5 (`main.tex:603-612`): $z$-excluded representation `excludeBoundedFormula`,
  `excludeFormula`, and `excludeSentence` ($[\alpha]_{\setminus z}$).
- Lemma 3 (`lem:domain_extension` / `lem:domain_extension_app`, `main.tex:620-626, 1079-1122`):
  `realize_excludeBoundedFormula` (open-formula generalization) and `realize_excludeSentence`
  (closed-formula statement).
- Identity/stutter sentence `idSentence` ($\mathrm{id}_\Sigma$, `main.tex:656`), four-copy
  vocabulary `QuadLang` ($\Sigma^h \uplus \Sigma^\ell \uplus \Sigma^{h'} \uplus \Sigma^{\ell'}$),
  and projectability closure formulas `closedFormula` / `closureFormula` (`main.tex:746-747`).
- Figure 1 (`fig:verificationsconditions`, `main.tex:675-705`): all seven verification conditions
  `vcIota` (1), `vcTau` (2), `vcSafety` (3), `vcProject` (4), `vcGamma` (5), `vcMuInit` (6), and
  `vcMuConsec` (7), grouped into `SimulationVCs`, `TotalityVCs`, and `AllVCs`.
- Lemma 4 (`lem:vc_simulation` / `lem:vc_simulation_app`, `main.tex:667-670, 1128-1151`):
  `vc_simulation`.
- Definition 6 (`def:mu-update`, `main.tex:714-721`): `HighLowUpdate` and `HighLowUpdate.formula`.
- Lemma 5 (`lem:totality` / `lem:totality_app`, `main.tex:732-734, 1153-1163`):
  `HighLowUpdate.exists_low_interp`.
- Lemma 6 (`lem:vc_inductive_totality` / `lem:vc_inductive_totality_app`,
  `main.tex:761-765, 1166-1181`) and Theorem 2 (`theo:summary` / `theo:summary_app`,
  `main.tex:779-783, 1184-1191`): proved under the sharp side condition `1 ≤ k` (and also for
  arbitrary `k` whenever `Nonempty L.Constants`), addressing the $k = 0$ empty-substructure edge
  case documented in `README.md` (`## Formalization Notes`) and witnessed in `Examples.lean`.
- Remark 1 (`remark:invariants`, `main.tex:768-770`) and Section 5.1 hint soundness
  (`main.tex:865-872`).
-/

public section

namespace Papers.arxiv_2408_10685

open FirstOrder FirstOrder.Language

universe u v w

/-! ## Finite-Vocabulary Helpers and Stutter / Closure Formulas -/

section VocabFormulas

variable {L : FirstOrder.Language.{u, v}}

private theorem finite_sigma_functions (L : FirstOrder.Language.{u, v}) [Finite L.Symbols] :
    Finite (Σ n, L.Functions n) :=
  Finite.of_injective (Sum.inl : (Σ n, L.Functions n) → L.Symbols) Sum.inl_injective

private theorem finite_sigma_relations (L : FirstOrder.Language.{u, v}) [Finite L.Symbols] :
    Finite (Σ n, L.Relations n) :=
  Finite.of_injective (Sum.inr : (Σ n, L.Relations n) → L.Symbols) Sum.inr_injective

/-- Lift a closed sentence `φ : L.Sentence` to a formula with a single (unused) free variable
`z : Unit`. -/
def liftSentence (φ : L.Sentence) : L.Formula Unit :=
  φ.relabel Empty.elim

/-- `liftSentence φ` holds under any assignment `v : Unit → M` iff `M ⊨ φ`. -/
@[simp]
theorem realize_liftSentence_iff {M : Type w} [L.Structure M] (φ : L.Sentence) (v : Unit → M) :
    (liftSentence φ).Realize v ↔ M ⊨ φ := by
  simp only [liftSentence, Formula.realize_relabel, Sentence.Realize]
  exact iff_of_eq (congrArg (Formula.Realize (M := M) φ) (funext fun e ↦ Empty.elim e))

/-- Existential quantification $\exists z.\ \theta(z)$ over the single free variable `z : Unit`. -/
def exVar (θ : L.Formula Unit) : L.Sentence :=
  ∃' (BoundedFormula.relabel (fun _ : Unit ↦ (Sum.inr (0 : Fin 1) : Empty ⊕ Fin 1)) θ)

/-- Realization of `exVar θ`: `M ⊨ exVar θ ↔ ∃ d : M, θ.Realize (fun _ ↦ d)`. -/
theorem realize_exVar_iff {M : Type w} [L.Structure M] (θ : L.Formula Unit) :
    M ⊨ exVar θ ↔ ∃ d : M, θ.Realize (fun _ ↦ d) := by
  simp only [exVar, Sentence.Realize, Formula.Realize, BoundedFormula.realize_ex,
    BoundedFormula.realize_relabel, Function.comp_def, Sum.elim_inr]
  refine exists_congr fun d ↦ ?_
  rw [iff_iff_eq]
  congr 1
  funext i
  exact i.elim0

/-- Relation-preservation conjunct $\forall \vec{x}.\ r'(\vec{x}) \leftrightarrow r(\vec{x})$
in $\mathrm{id}_\Sigma$ (`main.tex:656`). -/
def idRelSentence {n : ℕ} (r : L.Relations n) : (L.sum L).Sentence :=
  BoundedFormula.alls
    ((Relations.boundedFormula (L := L.sum L) (Sum.inr r) fun i ↦ &i).iff
      (Relations.boundedFormula (L := L.sum L) (Sum.inl r) fun i ↦ &i))

/-- Function-preservation conjunct $\forall \vec{x}.\ f'(\vec{x}) = f(\vec{x})$ in
$\mathrm{id}_\Sigma$ (`main.tex:656`). -/
def idFunSentence {n : ℕ} (f : L.Functions n) : (L.sum L).Sentence :=
  BoundedFormula.alls
    (Term.bdEqual
      (Term.func (Sum.inr f : (L.sum L).Functions n) fun i ↦ &i)
      (Term.func (Sum.inl f : (L.sum L).Functions n) fun i ↦ &i))

/-- Stutter formula $\mathrm{id}_\Sigma$ over $\Sigma \uplus \Sigma'$ (`main.tex:656`):
asserts that all relation and function symbols have identical interpretations in the pre- and
post-states. -/
noncomputable def idSentence (L : FirstOrder.Language.{u, v}) [Finite L.Symbols] :
    (L.sum L).Sentence :=
  have : Finite (Σ n, L.Relations n) := finite_sigma_relations L
  have : Finite (Σ n, L.Functions n) := finite_sigma_functions L
  Formula.iInf (fun r : Σ n, L.Relations n ↦ idRelSentence r.2) ⊓
    Formula.iInf (fun f : Σ n, L.Functions n ↦ idFunSentence f.2)

/-- Realization of `idSentence L`: the paired structure `(M, I₁ ⊎ I₂)` satisfies `idSentence L`
iff `I₁ = I₂`. -/
theorem realize_idSentence_iff [Finite L.Symbols] {M : Type w} (I₁ I₂ : L.Structure M) :
    @Sentence.Realize (L.sum L) M (@Language.sumStructure L L M I₁ I₂) (idSentence L) ↔
      I₁ = I₂ := by
  let _ : (L.sum L).Structure M := @Language.sumStructure L L M I₁ I₂
  have : Finite (Σ n, L.Relations n) := finite_sigma_relations L
  have : Finite (Σ n, L.Functions n) := finite_sigma_functions L
  rw [idSentence, Sentence.realize_inf]
  simp only [Sentence.Realize, Formula.realize_iInf, idRelSentence, idFunSentence,
    BoundedFormula.realize_alls, BoundedFormula.realize_iff,
    BoundedFormula.realize_bdEqual, Function.comp_apply]
  constructor
  · rintro ⟨hrel, hfun⟩
    refine Structure.ext ?_ ?_
    · funext n f x
      exact (hfun ⟨n, f⟩ x).symm
    · funext n r x
      exact propext (hrel ⟨n, r⟩ x).symm
  · rintro rfl
    exact ⟨fun _ _ ↦ Iff.rfl, fun _ _ ↦ rfl⟩

/-- Projectability formula $\mathrm{closed}_f(z) := \forall \vec{x}.\
(\bigwedge_{i=1}^m x_i \neq z) \to f(\vec{x}) \neq z$ for a single function symbol `f`
(`main.tex:746-747`). -/
noncomputable def closedFormula {n : ℕ} (f : L.Functions n) : L.Formula Unit :=
  BoundedFormula.alls
    ((BoundedFormula.iInf fun i : Fin n ↦
        ∼(Term.bdEqual (&i : L.Term (Unit ⊕ Fin n)) (Term.var (Sum.inl ())))).imp
      (∼(Term.bdEqual
        (Term.func f fun i ↦ (&i : L.Term (Unit ⊕ Fin n)))
        (Term.var (Sum.inl ())))))

/-- Projectability formula $\mathrm{closure}_\Sigma(z) := \bigwedge_{f \in \Sigma}
\mathrm{closed}_f(z)$ asserting closure of $\mathcal{D} \setminus \{z\}$ under all function
symbols of $\Sigma$ (`main.tex:746-747`). -/
noncomputable def closureFormula (L : FirstOrder.Language.{u, v}) [Finite L.Symbols] :
    L.Formula Unit :=
  have : Finite (Σ n, L.Functions n) := finite_sigma_functions L
  Formula.iInf fun f : Σ n, L.Functions n ↦ closedFormula f.2

/-- Realization of `closedFormula f`: holds at `d₀` iff `{x : M | x ≠ d₀}` is closed under `f`. -/
theorem realize_closedFormula_iff {M : Type w} [L.Structure M] {n : ℕ} (f : L.Functions n)
    (d₀ : M) :
    (closedFormula f).Realize (fun _ ↦ d₀) ↔ ClosedUnder f {x : M | x ≠ d₀} := by
  simp only [closedFormula, BoundedFormula.realize_alls, BoundedFormula.realize_imp,
    BoundedFormula.realize_iInf, BoundedFormula.realize_not, BoundedFormula.realize_bdEqual,
    Term.realize_func, Function.comp_apply, Term.realize_var, Sum.elim_inr, Sum.elim_inl,
    ClosedUnder, Set.mem_ofPred_eq]

/-- Realization of `closureFormula L`: holds at `d₀` iff `{x : M | x ≠ d₀}` is closed under every
function symbol of `L`. -/
theorem realize_closureFormula_iff [Finite L.Symbols] {M : Type w} [L.Structure M] (d₀ : M) :
    (closureFormula L).Realize (fun _ ↦ d₀) ↔
      ∀ {n : ℕ} (f : L.Functions n), ClosedUnder f {x : M | x ≠ d₀} := by
  have : Finite (Σ n, L.Functions n) := finite_sigma_functions L
  simp only [closureFormula, Formula.realize_iInf, realize_closedFormula_iff, Sigma.forall]

end VocabFormulas

/-! ## Four-Copy Vocabulary $\Sigma^h \uplus \Sigma^\ell \uplus \Sigma^{h'} \uplus
\Sigma^{\ell'}$ -/

section QuadVocab

variable {L : FirstOrder.Language.{u, v}}

/-- Four-copy vocabulary $(\Sigma^h \uplus \Sigma^\ell) \uplus (\Sigma^{h'} \uplus \Sigma^{\ell'})$
used in the $\tau$-preservation verification condition (2) (`item:vc-tau`, `main.tex:684`). -/
abbrev QuadLang (L : FirstOrder.Language.{u, v}) : FirstOrder.Language.{u, v} :=
  (L.sum L).sum (L.sum L)

/-- Embedding $\Sigma^h \to \mathrm{QuadLang}(\Sigma)$. -/
def inlH (L : FirstOrder.Language.{u, v}) : L →ᴸ QuadLang L :=
  (LHom.sumInl : L.sum L →ᴸ QuadLang L).comp LHom.sumInl

/-- Embedding $\Sigma^\ell \to \mathrm{QuadLang}(\Sigma)$. -/
def inlL (L : FirstOrder.Language.{u, v}) : L →ᴸ QuadLang L :=
  (LHom.sumInl : L.sum L →ᴸ QuadLang L).comp LHom.sumInr

/-- Embedding $\Sigma^{h'} \to \mathrm{QuadLang}(\Sigma)$. -/
def inrH (L : FirstOrder.Language.{u, v}) : L →ᴸ QuadLang L :=
  (LHom.sumInr : L.sum L →ᴸ QuadLang L).comp LHom.sumInl

/-- Embedding $\Sigma^{\ell'} \to \mathrm{QuadLang}(\Sigma)$. -/
def inrL (L : FirstOrder.Language.{u, v}) : L →ᴸ QuadLang L :=
  (LHom.sumInr : L.sum L →ᴸ QuadLang L).comp LHom.sumInr

/-- Embedding $\Sigma^h \uplus \Sigma^\ell \to \mathrm{QuadLang}(\Sigma)$ (pre-state pair). -/
def preHL (L : FirstOrder.Language.{u, v}) : L.sum L →ᴸ QuadLang L :=
  LHom.sumInl

/-- Embedding $\Sigma^{h'} \uplus \Sigma^{\ell'} \to \mathrm{QuadLang}(\Sigma)$
(post-state pair). -/
def postHL (L : FirstOrder.Language.{u, v}) : L.sum L →ᴸ QuadLang L :=
  LHom.sumInr

/-- Embedding $\Sigma^h \uplus \Sigma^{h'} \to \mathrm{QuadLang}(\Sigma)$ (high transition). -/
def highTrans (L : FirstOrder.Language.{u, v}) : L.sum L →ᴸ QuadLang L :=
  (inlH L).sumElim (inrH L)

/-- Embedding $\Sigma^\ell \uplus \Sigma^{\ell'} \to \mathrm{QuadLang}(\Sigma)$ (low transition). -/
def lowTrans (L : FirstOrder.Language.{u, v}) : L.sum L →ᴸ QuadLang L :=
  (inlL L).sumElim (inrL L)

/-- Combine four `L`-structures `Ih, Il, Ih', Il'` on `M` into a `QuadLang L`-structure. -/
@[instance_reducible]
def quadStructure {M : Type w} (Ih Il Ih' Il' : L.Structure M) : (QuadLang L).Structure M :=
  @Language.sumStructure (L.sum L) (L.sum L) M
    (@Language.sumStructure L L M Ih Il)
    (@Language.sumStructure L L M Ih' Il')

private theorem isExpansionOn_inlH {M : Type w} (Ih Il Ih' Il' : L.Structure M) :
    @LHom.IsExpansionOn L (QuadLang L) (inlH L) M Ih (quadStructure Ih Il Ih' Il') :=
  @LHom.IsExpansionOn.mk L (QuadLang L) (inlH L) M Ih (quadStructure Ih Il Ih' Il')
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

private theorem isExpansionOn_inrH {M : Type w} (Ih Il Ih' Il' : L.Structure M) :
    @LHom.IsExpansionOn L (QuadLang L) (inrH L) M Ih' (quadStructure Ih Il Ih' Il') :=
  @LHom.IsExpansionOn.mk L (QuadLang L) (inrH L) M Ih' (quadStructure Ih Il Ih' Il')
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

private theorem isExpansionOn_preHL {M : Type w} (Ih Il Ih' Il' : L.Structure M) :
    @LHom.IsExpansionOn (L.sum L) (QuadLang L) (preHL L) M
      (@Language.sumStructure L L M Ih Il) (quadStructure Ih Il Ih' Il') :=
  @LHom.IsExpansionOn.mk (L.sum L) (QuadLang L) (preHL L) M
    (@Language.sumStructure L L M Ih Il) (quadStructure Ih Il Ih' Il')
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

private theorem isExpansionOn_postHL {M : Type w} (Ih Il Ih' Il' : L.Structure M) :
    @LHom.IsExpansionOn (L.sum L) (QuadLang L) (postHL L) M
      (@Language.sumStructure L L M Ih' Il') (quadStructure Ih Il Ih' Il') :=
  @LHom.IsExpansionOn.mk (L.sum L) (QuadLang L) (postHL L) M
    (@Language.sumStructure L L M Ih' Il') (quadStructure Ih Il Ih' Il')
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

private theorem isExpansionOn_highTrans {M : Type w} (Ih Il Ih' Il' : L.Structure M) :
    @LHom.IsExpansionOn (L.sum L) (QuadLang L) (highTrans L) M
      (@Language.sumStructure L L M Ih Ih') (quadStructure Ih Il Ih' Il') :=
  @LHom.IsExpansionOn.mk (L.sum L) (QuadLang L) (highTrans L) M
    (@Language.sumStructure L L M Ih Ih') (quadStructure Ih Il Ih' Il')
    (fun f _ ↦ by cases f <;> rfl) (fun r _ ↦ by cases r <;> rfl)

private theorem isExpansionOn_lowTrans {M : Type w} (Ih Il Ih' Il' : L.Structure M) :
    @LHom.IsExpansionOn (L.sum L) (QuadLang L) (lowTrans L) M
      (@Language.sumStructure L L M Il Il') (quadStructure Ih Il Ih' Il') :=
  @LHom.IsExpansionOn.mk (L.sum L) (QuadLang L) (lowTrans L) M
    (@Language.sumStructure L L M Il Il') (quadStructure Ih Il Ih' Il')
    (fun f _ ↦ by cases f <;> rfl) (fun r _ ↦ by cases r <;> rfl)

/-- Every `(L₁.sum L₂).Structure M` decomposes as `sumStructure` of its left and right reducts. -/
theorem sumStructure_reduct_eq {L₁ L₂ : FirstOrder.Language.{u, v}} {M : Type w}
    (I : (L₁.sum L₂).Structure M) :
    @Language.sumStructure L₁ L₂ M (@LHom.reduct L₁ (L₁.sum L₂) LHom.sumInl M I)
      (@LHom.reduct L₂ (L₁.sum L₂) LHom.sumInr M I) = I := by
  refine Structure.ext ?_ ?_
  · funext n f x
    cases f <;> rfl
  · funext n r x
    cases r <;> rfl

/-- Every `(QuadLang L).Structure M` decomposes as `quadStructure` of its four component reducts. -/
theorem quadStructure_reduct_eq {M : Type w} (I : (QuadLang L).Structure M) :
    quadStructure (@LHom.reduct L (QuadLang L) (inlH L) M I)
      (@LHom.reduct L (QuadLang L) (inlL L) M I)
      (@LHom.reduct L (QuadLang L) (inrH L) M I)
      (@LHom.reduct L (QuadLang L) (inrL L) M I) = I := by
  refine Structure.ext ?_ ?_
  · funext n f x
    rcases f with (f | f) | (f | f) <;> rfl
  · funext n r x
    rcases r with (r | r) | (r | r) <;> rfl

/-- Realization of `(inlH L).onSentence φ` in `quadStructure Ih Il Ih' Il'`. -/
theorem realize_inlH_onSentence {M : Type w} (Ih Il Ih' Il' : L.Structure M) (φ : L.Sentence) :
    @Sentence.Realize (QuadLang L) M (quadStructure Ih Il Ih' Il') ((inlH L).onSentence φ) ↔
      @Sentence.Realize L M Ih φ :=
  @LHom.realize_onSentence L (QuadLang L) M Ih (quadStructure Ih Il Ih' Il') (inlH L)
    (isExpansionOn_inlH Ih Il Ih' Il') φ

/-- Realization of `(inrH L).onSentence φ` in `quadStructure Ih Il Ih' Il'`. -/
theorem realize_inrH_onSentence {M : Type w} (Ih Il Ih' Il' : L.Structure M) (φ : L.Sentence) :
    @Sentence.Realize (QuadLang L) M (quadStructure Ih Il Ih' Il') ((inrH L).onSentence φ) ↔
      @Sentence.Realize L M Ih' φ :=
  @LHom.realize_onSentence L (QuadLang L) M Ih' (quadStructure Ih Il Ih' Il') (inrH L)
    (isExpansionOn_inrH Ih Il Ih' Il') φ

/-- Realization of `(preHL L).onFormula φ` in `quadStructure Ih Il Ih' Il'`. -/
theorem realize_preHL_onFormula {M : Type w} {α : Type*} (Ih Il Ih' Il' : L.Structure M)
    (φ : (L.sum L).Formula α) (v : α → M) :
    @Formula.Realize (QuadLang L) M (quadStructure Ih Il Ih' Il') α
      ((preHL L).onFormula φ) v ↔
      @Formula.Realize (L.sum L) M (@Language.sumStructure L L M Ih Il) α φ v :=
  @LHom.realize_onFormula (L.sum L) (QuadLang L) M (@Language.sumStructure L L M Ih Il) α
    (quadStructure Ih Il Ih' Il') (preHL L) (isExpansionOn_preHL Ih Il Ih' Il') φ v

/-- Realization of `(postHL L).onFormula φ` in `quadStructure Ih Il Ih' Il'`. -/
theorem realize_postHL_onFormula {M : Type w} {α : Type*} (Ih Il Ih' Il' : L.Structure M)
    (φ : (L.sum L).Formula α) (v : α → M) :
    @Formula.Realize (QuadLang L) M (quadStructure Ih Il Ih' Il') α
      ((postHL L).onFormula φ) v ↔
      @Formula.Realize (L.sum L) M (@Language.sumStructure L L M Ih' Il') α φ v :=
  @LHom.realize_onFormula (L.sum L) (QuadLang L) M (@Language.sumStructure L L M Ih' Il') α
    (quadStructure Ih Il Ih' Il') (postHL L) (isExpansionOn_postHL Ih Il Ih' Il') φ v

/-- Realization of `(highTrans L).onSentence φ` in `quadStructure Ih Il Ih' Il'`. -/
theorem realize_highTrans_onSentence {M : Type w} (Ih Il Ih' Il' : L.Structure M)
    (φ : (L.sum L).Sentence) :
    @Sentence.Realize (QuadLang L) M (quadStructure Ih Il Ih' Il')
      ((highTrans L).onSentence φ) ↔
      @Sentence.Realize (L.sum L) M (@Language.sumStructure L L M Ih Ih') φ :=
  @LHom.realize_onSentence (L.sum L) (QuadLang L) M (@Language.sumStructure L L M Ih Ih')
    (quadStructure Ih Il Ih' Il') (highTrans L) (isExpansionOn_highTrans Ih Il Ih' Il') φ

/-- Realization of `(lowTrans L).onFormula φ` in `quadStructure Ih Il Ih' Il'`. -/
theorem realize_lowTrans_onFormula {M : Type w} {α : Type*} (Ih Il Ih' Il' : L.Structure M)
    (φ : (L.sum L).Formula α) (v : α → M) :
    @Formula.Realize (QuadLang L) M (quadStructure Ih Il Ih' Il') α
      ((lowTrans L).onFormula φ) v ↔
      @Formula.Realize (L.sum L) M (@Language.sumStructure L L M Il Il') α φ v :=
  @LHom.realize_onFormula (L.sum L) (QuadLang L) M (@Language.sumStructure L L M Il Il') α
    (quadStructure Ih Il Ih' Il') (lowTrans L) (isExpansionOn_lowTrans Ih Il Ih' Il') φ v

end QuadVocab

/-! ## Encoding Size-Reducing Relations via Substructures (§4.1, `main.tex:544-627`) -/

section SubstructureEncoding

variable {L : FirstOrder.Language.{u, v}} {U : Type w}

/-- Definition 4 (`def: relation_from_sq`, `main.tex:571-580`): `sl` is an *$\eta$-substructure*
of `sh` if there exist $d_0 \in \mathrm{dom}(s^h)$ and an interpretation $\mathcal{I}^\ell$ on
$\mathrm{dom}(s^h)$ such that $(\mathrm{dom}(s^h), \mathcal{I}^h \uplus \mathcal{I}^\ell),
[z \mapsto d_0] \models \eta(z)$, $\mathrm{dom}(s^\ell) = \mathrm{dom}(s^h) \setminus \{d_0\}$,
and $s^\ell$ is a substructure of $(\mathrm{dom}(s^h), \mathcal{I}^\ell)$. -/
def IsEtaSubstructure (η : (L.sum L).Formula Unit) (sh sl : FOState L U) : Prop :=
  ∃ (d₀ : sh.dom) (Il : L.Structure sh.dom),
    @Formula.Realize (L.sum L) sh.dom
      (@Language.sumStructure L L sh.dom sh.interp Il) Unit η (fun _ ↦ d₀) ∧
    sl.dom = sh.dom \ {(d₀ : U)} ∧
    sl.IsSubstructure ⟨sh.dom, sh.dom_nonempty, Il⟩

/-- Characterization of `IsEtaSubstructure`. -/
theorem isEtaSubstructure_iff (η : (L.sum L).Formula Unit) (sh sl : FOState L U) :
    IsEtaSubstructure η sh sl ↔
      ∃ (d₀ : sh.dom) (Il : L.Structure sh.dom),
        @Formula.Realize (L.sum L) sh.dom
          (@Language.sumStructure L L sh.dom sh.interp Il) Unit η (fun _ ↦ d₀) ∧
        sl.dom = sh.dom \ {(d₀ : U)} ∧
        sl.IsSubstructure ⟨sh.dom, sh.dom_nonempty, Il⟩ :=
  Iff.rfl

/-- Definition 4 (`def: relation_from_sq`, `main.tex:574-578`): the size-reducing relation
$H_\eta$ induced by a formula $\eta(z)$ over $\Sigma^h \uplus \Sigma^\ell$. -/
def sizeReducingRel (η : (L.sum L).Formula Unit) (sh sl : FOState L U) : Prop :=
  IsEtaSubstructure η sh sl

/-- Characterization of `sizeReducingRel`. -/
theorem sizeReducingRel_iff (η : (L.sum L).Formula Unit) (sh sl : FOState L U) :
    sizeReducingRel η sh sl ↔ IsEtaSubstructure η sh sl :=
  Iff.rfl

/-- The restriction $H_\eta \cap (S_{\mathrm{fin}} \times S_{\mathrm{fin}})$ used in Lemmas 4 and 6
and Theorem 2 (`main.tex:634, 669, 764, 782`). -/
def finSizeReducingRel (spec : FOSpec L) (U : Type w) (η : (L.sum L).Formula Unit)
    (sh sl : FOState L U) : Prop :=
  sizeReducingRel η sh sl ∧ sh ∈ (spec.finTS U).states ∧ sl ∈ (spec.finTS U).states

/-- Characterization of `finSizeReducingRel`. -/
theorem finSizeReducingRel_iff (spec : FOSpec L) (U : Type w) (η : (L.sum L).Formula Unit)
    (sh sl : FOState L U) :
    finSizeReducingRel spec U η sh sl ↔
      sizeReducingRel η sh sl ∧ sh ∈ (spec.finTS U).states ∧ sl ∈ (spec.finTS U).states :=
  Iff.rfl

/-- Lemma 2 (`lem:size_reduction`, `main.tex:588-590`; `lem:size_reduction_app`,
`main.tex:1067-1072`): for any pair $(s^h, s^\ell) \in H_\eta$ with $s^h$ finite,
$|s^\ell| < |s^h|$. -/
theorem card_lt_of_sizeReducingRel {η : (L.sum L).Formula Unit} {sh sl : FOState L U}
    (hrel : sizeReducingRel η sh sl) (hfin : sh.dom.Finite) :
    sl.dom.ncard < sh.dom.ncard := by
  rw [sizeReducingRel_iff, isEtaSubstructure_iff] at hrel
  rcases hrel with ⟨d₀, _, _, hdom, _⟩
  have hadd : (sh.dom \ {(d₀ : U)}).ncard + 1 = sh.dom.ncard :=
    Set.ncard_sdiff_singleton_add_one d₀.2 hfin
  rw [hdom]
  omega

/-- Definition 5 (`main.tex:603-612`): the $z$-excluded representation $[\alpha]_{\setminus z}$
for a bounded formula $\alpha$ with free variables `α` (disjoint from the fresh variable
`z = Sum.inr () : α ⊕ Unit`). Every quantifier is guarded by $x \neq z$. -/
def excludeBoundedFormula {α : Type*} :
    ∀ {n : ℕ}, L.BoundedFormula α n → L.BoundedFormula (α ⊕ Unit) n
  | _, .falsum => .falsum
  | _, .equal t₁ t₂ =>
    .equal (t₁.relabel (Sum.map Sum.inl id)) (t₂.relabel (Sum.map Sum.inl id))
  | _, .rel r ts =>
    .rel r fun i ↦ (ts i).relabel (Sum.map Sum.inl id)
  | _, .imp f₁ f₂ =>
    .imp (excludeBoundedFormula f₁) (excludeBoundedFormula f₂)
  | n, .all f =>
    .all ((∼(Term.bdEqual
      (&(Fin.last n) : L.Term ((α ⊕ Unit) ⊕ Fin (n + 1)))
      (Term.var (Sum.inl (Sum.inr ()))))).imp (excludeBoundedFormula f))

/-- The $z$-excluded representation of a formula with free variables `α`. -/
def excludeFormula {α : Type*} (φ : L.Formula α) : L.Formula (α ⊕ Unit) :=
  excludeBoundedFormula φ

/-- The $z$-excluded representation $[\alpha]_{\setminus z}$ of a closed formula (sentence)
$\alpha$, as a formula in the single free variable $z : \mathrm{Unit}$. -/
def excludeSentence (φ : L.Sentence) : L.Formula Unit :=
  (excludeFormula φ).relabel (Sum.elim Empty.elim id)

/-- `excludeBoundedFormula` commutes with negation (`main.tex:607`). -/
@[simp]
theorem excludeBoundedFormula_not {α : Type*} {n : ℕ} (φ : L.BoundedFormula α n) :
    excludeBoundedFormula (∼φ) = ∼(excludeBoundedFormula φ) := by
  rfl

/-- `excludeBoundedFormula` commutes with implication (`main.tex:608`). -/
@[simp]
theorem excludeBoundedFormula_imp {α : Type*} {n : ℕ} (φ ψ : L.BoundedFormula α n) :
    excludeBoundedFormula (φ.imp ψ) =
      (excludeBoundedFormula φ).imp (excludeBoundedFormula ψ) := by
  rfl

/-- `excludeBoundedFormula` commutes with conjunction (`main.tex:608`). -/
@[simp]
theorem excludeBoundedFormula_inf {α : Type*} {n : ℕ} (φ ψ : L.BoundedFormula α n) :
    excludeBoundedFormula (φ ⊓ ψ) = excludeBoundedFormula φ ⊓ excludeBoundedFormula ψ := by
  rfl

/-- `excludeBoundedFormula` commutes with disjunction (`main.tex:608`). -/
@[simp]
theorem excludeBoundedFormula_sup {α : Type*} {n : ℕ} (φ ψ : L.BoundedFormula α n) :
    excludeBoundedFormula (φ ⊔ ψ) = excludeBoundedFormula φ ⊔ excludeBoundedFormula ψ := by
  rfl

/-- Realization of `excludeBoundedFormula (∃' φ)` matches $\exists x.\ (x \neq z) \wedge
[\varphi]_{\setminus z}$ (`main.tex:610`). -/
theorem realize_excludeBoundedFormula_ex {M : Type w} [L.Structure M] {α : Type*} {n : ℕ}
    (φ : L.BoundedFormula α (n + 1)) (v : α ⊕ Unit → M) (xs : Fin n → M) :
    (excludeBoundedFormula (∃' φ)).Realize v xs ↔
      ∃ x : M, x ≠ v (Sum.inr ()) ∧ (excludeBoundedFormula φ).Realize v (Fin.snoc xs x) := by
  classical
  simp only [excludeBoundedFormula, BoundedFormula.Realize, BoundedFormula.realize_bdEqual,
    Function.comp_apply, Term.realize_var, Sum.elim_inr, Sum.elim_inl, Fin.snoc_last, imp_false,
    not_forall, Classical.not_not, exists_prop]

/-- Term-evaluation step of Lemma 3 (`main.tex:1093-1097`): a term with variables outside `z`
evaluates identically in `sSub` and in `s` under any assignment into `sSub`. -/
private theorem realize_term_relabel_substructure {sSub s : FOState L U}
    (hsub : sSub.IsSubstructure s) {α : Type*} {n : ℕ} (t : L.Term (α ⊕ Fin n))
    (v : α → sSub.dom) (xs : Fin n → sSub.dom) (d₀ : s.dom) :
    @Term.realize L s.dom s.interp ((α ⊕ Unit) ⊕ Fin n)
      (Sum.elim (Sum.elim (Set.inclusion hsub.dom_subset ∘ v) (fun _ ↦ d₀))
        (Set.inclusion hsub.dom_subset ∘ xs))
      (t.relabel (Sum.map Sum.inl id)) =
    Set.inclusion hsub.dom_subset
      (@Term.realize L sSub.dom sSub.interp (α ⊕ Fin n) (Sum.elim v xs) t) := by
  induction t with
  | var x =>
    cases x with
    | inl a => rfl
    | inr i => rfl
  | func f ts ih =>
    simp only [Term.relabel, Term.realize]
    have hargs : (fun i ↦ @Term.realize L s.dom s.interp ((α ⊕ Unit) ⊕ Fin n)
        (Sum.elim (Sum.elim (Set.inclusion hsub.dom_subset ∘ v) (fun _ ↦ d₀))
          (Set.inclusion hsub.dom_subset ∘ xs))
        ((ts i).relabel (Sum.map Sum.inl id))) =
      Set.inclusion hsub.dom_subset ∘
        fun i ↦ @Term.realize L sSub.dom sSub.interp (α ⊕ Fin n) (Sum.elim v xs) (ts i) := by
      funext i
      exact ih i
    rw [hargs]
    exact Subtype.ext (hsub.map_fun f _).symm

/-- Strengthened open-formula version of Lemma 3 (`lem:domain_extension_app`,
`main.tex:1088-1122`): for any bounded formula $\alpha$ not mentioning $z$, any substructure
$s_\times$ of $s$ with $\mathrm{dom}(s_\times) = \mathrm{dom}(s) \setminus \{d_0\}$, and any
assignments into $\mathrm{dom}(s_\times)$, satisfaction of $\alpha$ in $s_\times$ is equivalent
to satisfaction of $[\alpha]_{\setminus z}$ in $s$ with $z \mapsto d_0$. -/
theorem realize_excludeBoundedFormula {sSub s : FOState L U} (hsub : sSub.IsSubstructure s)
    (d₀ : s.dom) (hdom : sSub.dom = s.dom \ {(d₀ : U)}) {α : Type*} {n : ℕ}
    (φ : L.BoundedFormula α n) (v : α → sSub.dom) (xs : Fin n → sSub.dom) :
    @BoundedFormula.Realize L sSub.dom sSub.interp α n φ v xs ↔
      @BoundedFormula.Realize L s.dom s.interp (α ⊕ Unit) n (excludeBoundedFormula φ)
        (Sum.elim (Set.inclusion hsub.dom_subset ∘ v) (fun _ ↦ d₀))
        (Set.inclusion hsub.dom_subset ∘ xs) := by
  induction φ with
  | falsum => exact Iff.rfl
  | equal t₁ t₂ =>
    simp only [excludeBoundedFormula, BoundedFormula.Realize,
      realize_term_relabel_substructure hsub _ v xs d₀]
    exact (Set.inclusion_injective hsub.dom_subset).eq_iff.symm
  | rel r ts =>
    simp only [excludeBoundedFormula, BoundedFormula.Realize]
    have hargs : (fun i ↦ @Term.realize L s.dom s.interp ((α ⊕ Unit) ⊕ Fin _)
        (Sum.elim (Sum.elim (Set.inclusion hsub.dom_subset ∘ v) (fun _ ↦ d₀))
          (Set.inclusion hsub.dom_subset ∘ xs))
        ((ts i).relabel (Sum.map Sum.inl id))) =
      Set.inclusion hsub.dom_subset ∘
        fun i ↦ @Term.realize L sSub.dom sSub.interp (α ⊕ Fin _) (Sum.elim v xs) (ts i) := by
      funext i
      exact realize_term_relabel_substructure hsub (ts i) v xs d₀
    rw [hargs]
    exact hsub.map_rel r _
  | imp f₁ f₂ ih₁ ih₂ =>
    simp only [excludeBoundedFormula, BoundedFormula.Realize]
    exact imp_congr (ih₁ xs) (ih₂ xs)
  | all f ih =>
    simp only [excludeBoundedFormula, BoundedFormula.Realize, BoundedFormula.realize_bdEqual,
      Function.comp_apply, Term.realize_var, Sum.elim_inr, Sum.elim_inl, Fin.snoc_last]
    constructor
    · intro h x hne
      have hxSub : (x : U) ∈ sSub.dom := by
        rw [hdom]
        exact ⟨x.2, fun heq ↦ hne (Subtype.ext heq)⟩
      let x' : sSub.dom := ⟨(x : U), hxSub⟩
      have hsnoc : Fin.snoc (Set.inclusion hsub.dom_subset ∘ xs) x =
          Set.inclusion hsub.dom_subset ∘ Fin.snoc xs x' := by
        have hxEq : Set.inclusion hsub.dom_subset x' = x := Subtype.ext rfl
        rw [← hxEq, Fin.comp_snoc]
      rw [hsnoc]
      exact (ih (Fin.snoc xs x')).1 (h x')
    · intro h x
      have hxne : Set.inclusion hsub.dom_subset x ≠ d₀ := by
        intro heq
        have hxmem : (x : U) ∈ s.dom \ {(d₀ : U)} := hdom ▸ x.2
        exact hxmem.2 (congrArg Subtype.val heq)
      have hsnoc : Fin.snoc (Set.inclusion hsub.dom_subset ∘ xs) (Set.inclusion hsub.dom_subset x) =
          Set.inclusion hsub.dom_subset ∘ Fin.snoc xs x :=
        (Fin.comp_snoc _ _ _).symm
      exact (ih (Fin.snoc xs x)).2 (hsnoc ▸ h (Set.inclusion hsub.dom_subset x) hxne)

/-- Lemma 3 (`lem:domain_extension`, `main.tex:620-626`; `lem:domain_extension_app`,
`main.tex:1079-1122`): for any closed formula $\alpha$ over $\Sigma$ and any substructure
$(\mathcal{D}_\times, \mathcal{I}_\times)$ of $(\mathcal{D}, \mathcal{I})$ with
$\mathcal{D}_\times = \mathcal{D} \setminus \{d_0\}$,
$(\mathcal{D}_\times, \mathcal{I}_\times) \models \alpha \iff
(\mathcal{D}, \mathcal{I}), [z \mapsto d_0] \models [\alpha]_{\setminus z}$. -/
theorem realize_excludeSentence {sSub s : FOState L U} (hsub : sSub.IsSubstructure s)
    (d₀ : s.dom) (hdom : sSub.dom = s.dom \ {(d₀ : U)}) (φ : L.Sentence) :
    sSub.Satisfies φ ↔ s.SatisfiesFormula (excludeSentence φ) (fun _ ↦ d₀) := by
  let _ : L.Structure s.dom := s.interp
  let _ : L.Structure sSub.dom := sSub.interp
  rw [FOState.satisfies_iff, FOState.satisfiesFormula_iff, Sentence.Realize, excludeSentence,
    Formula.realize_relabel, excludeFormula, Formula.Realize, Formula.Realize]
  have h := realize_excludeBoundedFormula hsub d₀ hdom φ Empty.elim finZeroElim
  have h1 : (default : Empty → sSub.dom) = Empty.elim := funext fun e ↦ Empty.elim e
  have h2 : (default : Fin 0 → sSub.dom) = finZeroElim := funext finZeroElim
  have h3 : ((fun _ : Unit ↦ d₀) ∘ Sum.elim Empty.elim id) =
      Sum.elim (Set.inclusion hsub.dom_subset ∘ Empty.elim) (fun _ ↦ d₀) := by
    funext x
    cases x with
    | inl e => exact Empty.elim e
    | inr u => rfl
  have h4 : (default : Fin 0 → s.dom) = Set.inclusion hsub.dom_subset ∘ finZeroElim :=
    funext finZeroElim
  rw [h1, h2, h3, h4]
  exact h

/-- `excludeSentence ⊤` holds at every element of every structure. -/
theorem realize_excludeSentence_top {M : Type w} (I : L.Structure M) (d₀ : M) :
    @Formula.Realize L M I Unit (excludeSentence (⊤ : L.Sentence)) (fun _ ↦ d₀) := by
  let _ : L.Structure M := I
  simp only [excludeSentence, excludeFormula, Top.top, excludeBoundedFormula_not,
    Formula.realize_relabel, Formula.realize_not]
  exact id

/-- `excludeSentence` distributes over disjunction. -/
theorem realize_excludeSentence_sup {M : Type w} (I : L.Structure M) (d₀ : M)
    (φ ψ : L.Sentence) :
    @Formula.Realize L M I Unit (excludeSentence (φ ⊔ ψ)) (fun _ ↦ d₀) ↔
      @Formula.Realize L M I Unit (excludeSentence φ) (fun _ ↦ d₀) ∨
      @Formula.Realize L M I Unit (excludeSentence ψ) (fun _ ↦ d₀) := by
  let _ : L.Structure M := I
  simp only [excludeSentence, excludeFormula, excludeBoundedFormula_sup, Formula.realize_relabel,
    Formula.realize_sup]

/-- Carrier-level corollary of Lemma 3 (`realize_excludeSentence`): for any structure `I` on `M`,
element `d₀ : M`, and substructure `Isub` on `Set.univ \ {d₀}`, satisfaction of a sentence `φ`
in `Isub` is equivalent to satisfaction of `excludeSentence φ` in `(M, I)` at `d₀`. -/
theorem realize_excludeSentence_univ_sdiff {M : Type w} (I : L.Structure M) (d₀ : M)
    (hne : ((Set.univ : Set M) \ {d₀}).Nonempty)
    (Isub : L.Structure ((Set.univ : Set M) \ {d₀} : Set M))
    (hfun : ∀ {n : ℕ} (f : L.Functions n) (xs : Fin n → ((Set.univ : Set M) \ {d₀} : Set M)),
      ((@Structure.funMap L ((Set.univ : Set M) \ {d₀} : Set M) Isub n f xs) : M) =
        @Structure.funMap L M I n f (Subtype.val ∘ xs))
    (hrel : ∀ {n : ℕ} (r : L.Relations n) (xs : Fin n → ((Set.univ : Set M) \ {d₀} : Set M)),
      @Structure.RelMap L ((Set.univ : Set M) \ {d₀} : Set M) Isub n r xs ↔
        @Structure.RelMap L M I n r (Subtype.val ∘ xs))
    (φ : L.Sentence) :
    @Sentence.Realize L ((Set.univ : Set M) \ {d₀} : Set M) Isub φ ↔
      @Formula.Realize L M I Unit (excludeSentence φ) (fun _ ↦ d₀) := by
  let IU : L.Structure (Set.univ : Set M) :=
    { funMap := fun {n} f xs ↦ ⟨@Structure.funMap L M I n f (Subtype.val ∘ xs), trivial⟩
      RelMap := fun {n} r xs ↦ @Structure.RelMap L M I n r (Subtype.val ∘ xs) }
  let s : FOState L M := ⟨Set.univ, ⟨d₀, trivial⟩, IU⟩
  let sSub : FOState L M := ⟨Set.univ \ {d₀}, hne, Isub⟩
  have hsub : sSub.IsSubstructure s :=
    { dom_subset := Set.sdiff_subset
      map_fun := fun f xs ↦ hfun f xs
      map_rel := fun r xs ↦ hrel r xs }
  have hdom : sSub.dom = s.dom \ {((⟨d₀, trivial⟩ : s.dom) : M)} := rfl
  have hlem := realize_excludeSentence hsub ⟨d₀, trivial⟩ hdom φ
  rw [FOState.satisfies_iff, FOState.satisfiesFormula_iff] at hlem
  let _ : L.Structure (Set.univ : Set M) := IU
  let _ : L.Structure M := I
  let e : (Set.univ : Set M) ≃[L] M :=
    { toEquiv := Equiv.Set.univ M
      map_fun' := fun _ _ ↦ rfl
      map_rel' := fun _ _ ↦ Iff.rfl }
  have htrans := StrongHomClass.realize_formula (g := e) (excludeSentence φ)
    (v := fun _ : Unit ↦ (⟨d₀, trivial⟩ : s.dom))
  exact hlem.trans htrans.symm

end SubstructureEncoding

/-! ## High-Low Updates and Verification Conditions (§4.2–4.4, `main.tex:629-784`) -/

section HighLowAndVCs

variable {L : FirstOrder.Language.{u, v}}

/-- Definition 6 (`def:mu-update`, `main.tex:714-721`): a *high-low update* consists of a
precondition $\theta(z)$ over $\Sigma^h$, an update formula $\alpha_r(\vec{x}, z)$ over $\Sigma^h$
for each $m$-ary relation symbol $r \in \Sigma$, and an update term $t_f(\vec{x}, z)$ over
$\Sigma^h$ for each $m$-ary function symbol $f \in \Sigma$. -/
structure HighLowUpdate (L : FirstOrder.Language.{u, v}) where
  /-- Precondition $\theta(z)$ over $\Sigma^h$ with free variable $z$. -/
  precond : L.Formula Unit
  /-- Update formula $\alpha_r(\vec{x}, z)$ over $\Sigma^h$ for each relation symbol $r$. -/
  relUpdate : ∀ {n : ℕ}, L.Relations n → L.Formula (Fin n ⊕ Unit)
  /-- Update term $t_f(\vec{x}, z)$ over $\Sigma^h$ for each function symbol $f$. -/
  funUpdate : ∀ {n : ℕ}, L.Functions n → L.Term (Fin n ⊕ Unit)

namespace HighLowUpdate

/-- Relation-update conjunct $\forall \vec{x}.\ r^\ell(\vec{x}) \leftrightarrow
\alpha_r(\vec{x}, z)$ in `HighLowUpdate.formula`. -/
def relUpdateFormula (u : HighLowUpdate L) {n : ℕ} (r : L.Relations n) :
    (L.sum L).Formula Unit :=
  BoundedFormula.alls
    ((Relations.boundedFormula (L := L.sum L) (Sum.inr r) fun i ↦ &i).iff
      (LHom.sumInl.onBoundedFormula (BoundedFormula.relabel Sum.swap (u.relUpdate r))))

/-- Function-update conjunct $\forall \vec{x}.\ f^\ell(\vec{x}) = t_f(\vec{x}, z)$ in
`HighLowUpdate.formula`. -/
def funUpdateFormula (u : HighLowUpdate L) {n : ℕ} (f : L.Functions n) :
    (L.sum L).Formula Unit :=
  BoundedFormula.alls
    (Term.bdEqual
      (Term.func (Sum.inr f : (L.sum L).Functions n) fun i ↦ &i)
      (LHom.sumInl.onTerm ((u.funUpdate f).relabel Sum.swap)))

/-- The first-order formula $\eta(z)$ over $\Sigma^h \uplus \Sigma^\ell$ associated with a
high-low update `u` (Definition 6, `def:mu-update`, `main.tex:718`). -/
noncomputable def formula [Finite L.Symbols] (u : HighLowUpdate L) : (L.sum L).Formula Unit :=
  have : Finite (Σ n, L.Relations n) := finite_sigma_relations L
  have : Finite (Σ n, L.Functions n) := finite_sigma_functions L
  LHom.sumInl.onFormula u.precond ⊓
    Formula.iInf (fun r : Σ n, L.Relations n ↦ u.relUpdateFormula r.2) ⊓
    Formula.iInf (fun f : Σ n, L.Functions n ↦ u.funUpdateFormula f.2)

/-- Semantic characterization of `u.formula` in a combined structure `(M, Ih ⊎ Il)`. -/
theorem realize_formula_iff [Finite L.Symbols] (u : HighLowUpdate L) {M : Type w}
    (Ih Il : L.Structure M) (d₀ : M) :
    @Formula.Realize (L.sum L) M (@Language.sumStructure L L M Ih Il) Unit
      u.formula (fun _ ↦ d₀) ↔
    (@Formula.Realize L M Ih Unit u.precond (fun _ ↦ d₀)) ∧
      (∀ {n : ℕ} (r : L.Relations n) (xs : Fin n → M),
        @Structure.RelMap L M Il n r xs ↔
          @Formula.Realize L M Ih (Fin n ⊕ Unit) (u.relUpdate r) (Sum.elim xs (fun _ ↦ d₀))) ∧
      (∀ {n : ℕ} (f : L.Functions n) (xs : Fin n → M),
        @Structure.funMap L M Il n f xs =
          @Term.realize L M Ih (Fin n ⊕ Unit) (Sum.elim xs (fun _ ↦ d₀)) (u.funUpdate f)) := by
  let _ : L.Structure M := Ih
  let _ : (L.sum L).Structure M := @Language.sumStructure L L M Ih Il
  have : Finite (Σ n, L.Relations n) := finite_sigma_relations L
  have : Finite (Σ n, L.Functions n) := finite_sigma_functions L
  have hsumInl : @LHom.IsExpansionOn L (L.sum L) LHom.sumInl M Ih
      (@Language.sumStructure L L M Ih Il) :=
    @LHom.IsExpansionOn.mk L (L.sum L) LHom.sumInl M Ih
      (@Language.sumStructure L L M Ih Il) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
  simp only [formula, Formula.realize_inf, realize_sumInl_onFormula Ih Il, Formula.realize_iInf,
    relUpdateFormula, funUpdateFormula, BoundedFormula.realize_alls, BoundedFormula.realize_iff,
    BoundedFormula.realize_bdEqual, LHom.realize_onBoundedFormula,
    BoundedFormula.realize_relabel, LHom.realize_onTerm, Term.realize_relabel,
    Function.comp_apply, Sigma.forall, and_assoc]
  refine and_congr Iff.rfl (and_congr ?_ ?_)
  · refine forall_congr' fun n ↦ forall_congr' fun r ↦ forall_congr' fun xs ↦ ?_
    refine iff_congr Iff.rfl ?_
    rw [Formula.Realize, iff_iff_eq]
    congr 1
    · funext y
      cases y with
      | inl i => simp [Fin.castAdd_zero]
      | inr _ => rfl
    · funext i
      exact i.elim0
  · refine forall_congr' fun n ↦ forall_congr' fun f ↦ forall_congr' fun xs ↦ ?_
    refine iff_of_eq (congrArg _ ?_)
    congr 1
    funext y
    cases y with
    | inl i => rfl
    | inr _ => rfl

/-- Lemma 5 (`lem:totality`, `main.tex:732-734`; `lem:totality_app`, `main.tex:1153-1163`):
if `u` is a high-low update with precondition $\theta(z)$ and $(\mathcal{D}, \mathcal{I}^h),
[z \mapsto d_0] \models \theta(z)$, then there exists an interpretation $\mathcal{I}^\ell$ such
that $(\mathcal{D}, \mathcal{I}^h \uplus \mathcal{I}^\ell), [z \mapsto d_0] \models \eta(z)$. -/
theorem exists_low_interp [Finite L.Symbols] (u : HighLowUpdate L) {M : Type w}
    (Ih : L.Structure M) (d₀ : M)
    (hpre : @Formula.Realize L M Ih Unit u.precond (fun _ ↦ d₀)) :
    ∃ Il : L.Structure M,
      @Formula.Realize (L.sum L) M (@Language.sumStructure L L M Ih Il) Unit
        u.formula (fun _ ↦ d₀) := by
  let Il : L.Structure M :=
    { funMap := fun {n} f xs ↦
        @Term.realize L M Ih (Fin n ⊕ Unit) (Sum.elim xs (fun _ ↦ d₀)) (u.funUpdate f)
      RelMap := fun {n} r xs ↦
        @Formula.Realize L M Ih (Fin n ⊕ Unit) (u.relUpdate r) (Sum.elim xs (fun _ ↦ d₀)) }
  refine ⟨Il, ?_⟩
  rw [u.realize_formula_iff Ih Il d₀]
  exact ⟨hpre, fun _ _ ↦ Iff.rfl, fun _ _ ↦ rfl⟩

/-- Remark 1 (`remark:invariants`, `main.tex:768-770`): conjoin a closed invariant formula $J$
over $\Sigma^h$ to the precondition $\theta(z)$ of a high-low update. -/
def conjoinInvariant (u : HighLowUpdate L) (J : L.Sentence) : HighLowUpdate L where
  precond := u.precond ⊓ liftSentence J
  relUpdate := u.relUpdate
  funUpdate := u.funUpdate

end HighLowUpdate

/-! ### The Seven Verification Conditions (Figure 1, `fig:verificationsconditions`,
`main.tex:675-705`) -/

/-- Verification Condition (1) [`item:vc-iota`, `main.tex:681`]:
$\Gamma^h \wedge \iota^h \wedge \eta(z) \to [\iota]_{\setminus z}^\ell$. -/
def vcIota (spec : FOSpec L) (η : (L.sum L).Formula Unit) : (L.sum L).Formula Unit :=
  (liftSentence (LHom.sumInl.onSentence spec.axiomFormula) ⊓
    liftSentence (LHom.sumInl.onSentence spec.initFormula) ⊓ η).imp
    (LHom.sumInr.onFormula (excludeSentence spec.initFormula))

/-- Verification Condition (2) [`item:vc-tau`, `main.tex:684`]:
$\Gamma^h \wedge \Gamma^{h'} \wedge \eta(z) \wedge \eta'(z) \wedge \tau^h \to
[\tau \vee \mathrm{id}_\Sigma]_{\setminus z}^\ell$. -/
noncomputable def vcTau [Finite L.Symbols] (spec : FOSpec L) (η : (L.sum L).Formula Unit) :
    (QuadLang L).Formula Unit :=
  (liftSentence ((inlH L).onSentence spec.axiomFormula) ⊓
    liftSentence ((inrH L).onSentence spec.axiomFormula) ⊓
    (preHL L).onFormula η ⊓ (postHL L).onFormula η ⊓
    liftSentence ((highTrans L).onSentence spec.transFormula)).imp
    ((lowTrans L).onFormula (excludeSentence (spec.transFormula ⊔ idSentence L)))

/-- Verification Condition (3) [`item:vc-safety`, `main.tex:687`]:
$\Gamma^h \wedge \neg \varphi^h \wedge \eta(z) \to [\neg \varphi]_{\setminus z}^\ell$. -/
def vcSafety (spec : FOSpec L) (φ : L.Sentence) (η : (L.sum L).Formula Unit) :
    (L.sum L).Formula Unit :=
  (liftSentence (LHom.sumInl.onSentence spec.axiomFormula) ⊓
    liftSentence (LHom.sumInl.onSentence φ.not) ⊓ η).imp
    (LHom.sumInr.onFormula (excludeSentence φ.not))

/-- Verification Condition (4) [`item:vc-project`, `main.tex:690`]:
$\Gamma^h \wedge \eta(z) \to \mathrm{closure}_\Sigma(z)^\ell$. -/
noncomputable def vcProject [Finite L.Symbols] (spec : FOSpec L) (η : (L.sum L).Formula Unit) :
    (L.sum L).Formula Unit :=
  (liftSentence (LHom.sumInl.onSentence spec.axiomFormula) ⊓ η).imp
    (LHom.sumInr.onFormula (closureFormula L))

/-- Verification Condition (5) [`item:vc-gamma`, `main.tex:693`]:
$\Gamma^h \wedge \eta(z) \to [\Gamma]_{\setminus z}^\ell$. -/
def vcGamma (spec : FOSpec L) (η : (L.sum L).Formula Unit) : (L.sum L).Formula Unit :=
  (liftSentence (LHom.sumInl.onSentence spec.axiomFormula) ⊓ η).imp
    (LHom.sumInr.onFormula (excludeSentence spec.axiomFormula))

/-- Verification Condition (6) [`item:vc-muinit`, `main.tex:697`]:
$\Gamma^h \wedge \iota^h \wedge \mathrm{size}_{> k} \to \exists z.\ \theta(z)$. -/
def vcMuInit (spec : FOSpec L) (k : ℕ) (θ : L.Formula Unit) : L.Sentence :=
  (spec.axiomFormula ⊓ spec.initFormula ⊓ Sentence.cardGe L (k + 1)).imp (exVar θ)

/-- Verification Condition (7) [`item:vc-muconsec`, `main.tex:699`]:
$\Gamma^h \wedge \Gamma^{h'} \wedge \theta(z) \wedge \tau^h \to \theta'(z)$. -/
def vcMuConsec (spec : FOSpec L) (θ : L.Formula Unit) : (L.sum L).Formula Unit :=
  (liftSentence (LHom.sumInl.onSentence spec.axiomFormula) ⊓
    liftSentence (LHom.sumInr.onSentence spec.axiomFormula) ⊓
    LHom.sumInl.onFormula θ ⊓
    liftSentence spec.transFormula).imp
    (LHom.sumInr.onFormula θ)

/-- Semantic characterization of VC (1) (`vcIota`). -/
theorem realize_vcIota_iff (spec : FOSpec L) (η : (L.sum L).Formula Unit)
    {M : Type w} (Ih Il : L.Structure M) (d₀ : M) :
    @Formula.Realize (L.sum L) M (@Language.sumStructure L L M Ih Il) Unit
      (vcIota spec η) (fun _ ↦ d₀) ↔
    (@Sentence.Realize L M Ih spec.axiomFormula ∧
      @Sentence.Realize L M Ih spec.initFormula ∧
      @Formula.Realize (L.sum L) M (@Language.sumStructure L L M Ih Il) Unit η (fun _ ↦ d₀) →
      @Formula.Realize L M Il Unit (excludeSentence spec.initFormula) (fun _ ↦ d₀)) := by
  let _ : (L.sum L).Structure M := @Language.sumStructure L L M Ih Il
  simp only [vcIota, Formula.realize_imp, Formula.realize_inf, realize_liftSentence_iff,
    realize_sumInl_onSentence Ih Il, realize_sumInr_onFormula Ih Il, and_assoc]

/-- Semantic characterization of VC (2) (`vcTau`). -/
theorem realize_vcTau_iff [Finite L.Symbols] (spec : FOSpec L) (η : (L.sum L).Formula Unit)
    {M : Type w} (Ih Il Ih' Il' : L.Structure M) (d₀ : M) :
    @Formula.Realize (QuadLang L) M (quadStructure Ih Il Ih' Il') Unit
      (vcTau spec η) (fun _ ↦ d₀) ↔
    (@Sentence.Realize L M Ih spec.axiomFormula ∧
      @Sentence.Realize L M Ih' spec.axiomFormula ∧
      @Formula.Realize (L.sum L) M (@Language.sumStructure L L M Ih Il) Unit η (fun _ ↦ d₀) ∧
      @Formula.Realize (L.sum L) M (@Language.sumStructure L L M Ih' Il') Unit η (fun _ ↦ d₀) ∧
      @Sentence.Realize (L.sum L) M (@Language.sumStructure L L M Ih Ih') spec.transFormula →
      @Formula.Realize (L.sum L) M (@Language.sumStructure L L M Il Il') Unit
        (excludeSentence (spec.transFormula ⊔ idSentence L)) (fun _ ↦ d₀)) := by
  let _ : (QuadLang L).Structure M := quadStructure Ih Il Ih' Il'
  simp only [vcTau, Formula.realize_imp, Formula.realize_inf, realize_liftSentence_iff,
    realize_inlH_onSentence Ih Il Ih' Il', realize_inrH_onSentence Ih Il Ih' Il',
    realize_preHL_onFormula Ih Il Ih' Il', realize_postHL_onFormula Ih Il Ih' Il',
    realize_highTrans_onSentence Ih Il Ih' Il', realize_lowTrans_onFormula Ih Il Ih' Il',
    and_assoc]

/-- Semantic characterization of VC (3) (`vcSafety`). -/
theorem realize_vcSafety_iff (spec : FOSpec L) (φ : L.Sentence) (η : (L.sum L).Formula Unit)
    {M : Type w} (Ih Il : L.Structure M) (d₀ : M) :
    @Formula.Realize (L.sum L) M (@Language.sumStructure L L M Ih Il) Unit
      (vcSafety spec φ η) (fun _ ↦ d₀) ↔
    (@Sentence.Realize L M Ih spec.axiomFormula ∧
      ¬ @Sentence.Realize L M Ih φ ∧
      @Formula.Realize (L.sum L) M (@Language.sumStructure L L M Ih Il) Unit η (fun _ ↦ d₀) →
      @Formula.Realize L M Il Unit (excludeSentence φ.not) (fun _ ↦ d₀)) := by
  let _ : (L.sum L).Structure M := @Language.sumStructure L L M Ih Il
  simp only [vcSafety, Formula.realize_imp, Formula.realize_inf, realize_liftSentence_iff,
    realize_sumInl_onSentence Ih Il, realize_sumInr_onFormula Ih Il, Sentence.realize_not,
    and_assoc]

/-- Semantic characterization of VC (4) (`vcProject`). -/
theorem realize_vcProject_iff [Finite L.Symbols] (spec : FOSpec L) (η : (L.sum L).Formula Unit)
    {M : Type w} (Ih Il : L.Structure M) (d₀ : M) :
    @Formula.Realize (L.sum L) M (@Language.sumStructure L L M Ih Il) Unit
      (vcProject spec η) (fun _ ↦ d₀) ↔
    (@Sentence.Realize L M Ih spec.axiomFormula ∧
      @Formula.Realize (L.sum L) M (@Language.sumStructure L L M Ih Il) Unit η (fun _ ↦ d₀) →
      @Formula.Realize L M Il Unit (closureFormula L) (fun _ ↦ d₀)) := by
  let _ : (L.sum L).Structure M := @Language.sumStructure L L M Ih Il
  simp only [vcProject, Formula.realize_imp, Formula.realize_inf, realize_liftSentence_iff,
    realize_sumInl_onSentence Ih Il, realize_sumInr_onFormula Ih Il]

/-- Semantic characterization of VC (5) (`vcGamma`). -/
theorem realize_vcGamma_iff (spec : FOSpec L) (η : (L.sum L).Formula Unit)
    {M : Type w} (Ih Il : L.Structure M) (d₀ : M) :
    @Formula.Realize (L.sum L) M (@Language.sumStructure L L M Ih Il) Unit
      (vcGamma spec η) (fun _ ↦ d₀) ↔
    (@Sentence.Realize L M Ih spec.axiomFormula ∧
      @Formula.Realize (L.sum L) M (@Language.sumStructure L L M Ih Il) Unit η (fun _ ↦ d₀) →
      @Formula.Realize L M Il Unit (excludeSentence spec.axiomFormula) (fun _ ↦ d₀)) := by
  let _ : (L.sum L).Structure M := @Language.sumStructure L L M Ih Il
  simp only [vcGamma, Formula.realize_imp, Formula.realize_inf, realize_liftSentence_iff,
    realize_sumInl_onSentence Ih Il, realize_sumInr_onFormula Ih Il]

/-- Semantic characterization of VC (6) (`vcMuInit`). -/
theorem realize_vcMuInit_iff (spec : FOSpec L) (k : ℕ) (θ : L.Formula Unit)
    {M : Type w} (I : L.Structure M) :
    @Sentence.Realize L M I (vcMuInit spec k θ) ↔
    (@Sentence.Realize L M I spec.axiomFormula ∧
      @Sentence.Realize L M I spec.initFormula ∧
      @Sentence.Realize L M I (Sentence.cardGe L (k + 1)) →
      ∃ d₀ : M, @Formula.Realize L M I Unit θ (fun _ ↦ d₀)) := by
  let _ : L.Structure M := I
  simp only [vcMuInit, Sentence.realize_imp, Sentence.realize_inf, realize_exVar_iff, and_assoc]

/-- Semantic characterization of VC (7) (`vcMuConsec`). -/
theorem realize_vcMuConsec_iff (spec : FOSpec L) (θ : L.Formula Unit)
    {M : Type w} (Ih Ih' : L.Structure M) (d₀ : M) :
    @Formula.Realize (L.sum L) M (@Language.sumStructure L L M Ih Ih') Unit
      (vcMuConsec spec θ) (fun _ ↦ d₀) ↔
    (@Sentence.Realize L M Ih spec.axiomFormula ∧
      @Sentence.Realize L M Ih' spec.axiomFormula ∧
      @Formula.Realize L M Ih Unit θ (fun _ ↦ d₀) ∧
      @Sentence.Realize (L.sum L) M (@Language.sumStructure L L M Ih Ih') spec.transFormula →
      @Formula.Realize L M Ih' Unit θ (fun _ ↦ d₀)) := by
  let _ : (L.sum L).Structure M := @Language.sumStructure L L M Ih Ih'
  simp only [vcMuConsec, Formula.realize_imp, Formula.realize_inf, realize_liftSentence_iff,
    realize_sumInl_onSentence Ih Ih', realize_sumInr_onSentence Ih Ih',
    realize_sumInl_onFormula Ih Ih', realize_sumInr_onFormula Ih Ih', and_assoc]

/-- Verification conditions (1)–(3) of Figure 1 (`fig:verificationsconditions`, `main.tex:680-687`),
required by Lemma 4 (`lem:vc_simulation`). -/
structure SimulationVCs.{u', v', w'} {L : FirstOrder.Language.{u', v'}} [Finite L.Symbols]
    (spec : FOSpec L) (φ : L.Sentence) (η : (L.sum L).Formula Unit) : Prop where
  /-- VC (1): $\iota$-preservation (`item:vc-iota`). -/
  vc_iota : IsValid.{u', v', w', 0} (vcIota spec η)
  /-- VC (2): $\tau$-preservation (`item:vc-tau`). -/
  vc_tau : IsValid.{u', v', w', 0} (vcTau spec η)
  /-- VC (3): $\neg \varphi$-preservation (`item:vc-safety`). -/
  vc_safety : IsValid.{u', v', w', 0} (vcSafety spec φ η)

/-- Verification conditions (4)–(7) of Figure 1 (`fig:verificationsconditions`, `main.tex:689-700`),
required by Lemma 6 (`lem:vc_inductive_totality`). -/
structure TotalityVCs.{u', v', w'} {L : FirstOrder.Language.{u', v'}} [Finite L.Symbols]
    (spec : FOSpec L) (k : ℕ) (u : HighLowUpdate L) : Prop where
  /-- VC (4): projectability (`item:vc-project`). -/
  vc_project : IsValid.{u', v', w', 0} (vcProject spec u.formula)
  /-- VC (5): $\Gamma$-preservation (`item:vc-gamma`). -/
  vc_gamma : IsValid.{u', v', w', 0} (vcGamma spec u.formula)
  /-- VC (6): $\theta$-initiation (`item:vc-muinit`). -/
  vc_muinit : IsValidSentence.{u', v', w'} (vcMuInit spec k u.precond)
  /-- VC (7): $\theta$-consecution (`item:vc-muconsec`). -/
  vc_muconsec : IsValid.{u', v', w', 0} (vcMuConsec spec u.precond)

/-- All seven verification conditions (1)–(7) of Figure 1 (`fig:verificationsconditions`,
`main.tex:675-705`), required by Theorem 2 (`theo:summary`). -/
structure AllVCs.{u', v', w'} {L : FirstOrder.Language.{u', v'}} [Finite L.Symbols]
    (spec : FOSpec L) (φ : L.Sentence) (k : ℕ) (u : HighLowUpdate L) : Prop where
  /-- VCs (1)–(3) establishing strong initiation, strong simulation, and fault preservation. -/
  sim : SimulationVCs.{u', v', w'} spec φ u.formula
  /-- VCs (4)–(7) establishing inductive totality. -/
  tot : TotalityVCs.{u', v', w'} spec k u

/-! ### Lemma 4: Validating Simulation (`lem:vc_simulation`, `main.tex:667-670, 1128-1151`) -/

/-- Strong initiation from VC (1) (`item:vc-iota`). -/
theorem vc_strong_initiation {spec : FOSpec L} {U : Type w} {η : (L.sum L).Formula Unit}
    (hvc : IsValid.{u, v, w, 0} (vcIota spec η))
    {sh sl : FOState L U} (hrel : finSizeReducingRel spec U η sh sl)
    (hinit : sh ∈ (spec.finTS U).init) : sl ∈ (spec.finTS U).init := by
  rw [finSizeReducingRel_iff, sizeReducingRel_iff, isEtaSubstructure_iff] at hrel
  rcases hrel with ⟨⟨d₀, Il, heta, hdom, hsub⟩, _, hslSt⟩
  rw [spec.mem_finTS_states_iff] at hslSt
  rw [spec.mem_finTS_init_iff] at hinit ⊢
  refine ⟨hslSt.1, hslSt.2, ?_⟩
  let _ : (L.sum L).Structure sh.dom := @Language.sumStructure L L sh.dom sh.interp Il
  have hvalid := (isValid_iff _).1 hvc sh.dom (fun _ : Unit ↦ d₀)
  simp only [vcIota, Formula.realize_imp, Formula.realize_inf, realize_liftSentence_iff,
    realize_sumInl_onSentence sh.interp Il, realize_sumInr_onFormula sh.interp Il] at hvalid
  have h1 : @Sentence.Realize L sh.dom sh.interp spec.axiomFormula :=
    (sh.satisfies_iff _).1 hinit.2.1
  have h2 : @Sentence.Realize L sh.dom sh.interp spec.initFormula :=
    (sh.satisfies_iff _).1 hinit.2.2
  have h3 : @Formula.Realize L sh.dom Il Unit (excludeSentence spec.initFormula) (fun _ ↦ d₀) :=
    hvalid ⟨⟨h1, h2⟩, heta⟩
  have h4 := realize_excludeSentence (s := ⟨sh.dom, sh.dom_nonempty, Il⟩) hsub d₀ hdom
    spec.initFormula
  exact h4.2 ((FOState.satisfiesFormula_iff _ _ _).2 h3)

/-- Fault preservation from VC (3) (`item:vc-safety`). -/
theorem vc_fault_preservation {spec : FOSpec L} {U : Type w} {φ : L.Sentence}
    {η : (L.sum L).Formula Unit} (hvc : IsValid.{u, v, w, 0} (vcSafety spec φ η))
    {sh sl : FOState L U} (hrel : finSizeReducingRel spec U η sh sl)
    (hnotP : sh ∉ spec.safetyProp U φ) : sl ∉ spec.safetyProp U φ := by
  rw [finSizeReducingRel_iff, sizeReducingRel_iff, isEtaSubstructure_iff] at hrel
  rcases hrel with ⟨⟨d₀, Il, heta, hdom, hsub⟩, hshSt, _⟩
  rw [spec.mem_finTS_states_iff] at hshSt
  have hnotφ : ¬ sh.Satisfies φ := fun hφ ↦
    hnotP (spec.mem_safetyProp_iff.2 ⟨hshSt.2, hφ⟩)
  let _ : (L.sum L).Structure sh.dom := @Language.sumStructure L L sh.dom sh.interp Il
  have hvalid := (isValid_iff _).1 hvc sh.dom (fun _ : Unit ↦ d₀)
  simp only [vcSafety, Formula.realize_imp, Formula.realize_inf, realize_liftSentence_iff,
    realize_sumInl_onSentence sh.interp Il, realize_sumInr_onFormula sh.interp Il,
    Sentence.realize_not] at hvalid
  have h1 : @Sentence.Realize L sh.dom sh.interp spec.axiomFormula :=
    (sh.satisfies_iff _).1 hshSt.2
  have h2 : ¬ @Sentence.Realize L sh.dom sh.interp φ := fun h ↦
    hnotφ ((sh.satisfies_iff _).2 h)
  have h3 : @Formula.Realize L sh.dom Il Unit (excludeSentence φ.not) (fun _ ↦ d₀) :=
    hvalid ⟨⟨h1, h2⟩, heta⟩
  have h4 := (realize_excludeSentence (s := ⟨sh.dom, sh.dom_nonempty, Il⟩) hsub d₀ hdom φ.not).2
    ((FOState.satisfiesFormula_iff _ _ _).2 h3)
  intro hslP
  rw [spec.mem_safetyProp_iff] at hslP
  exact (sl.satisfies_iff _).1 h4 ((sl.satisfies_iff _).1 hslP.2)

/-- Pairing two substructures on the same domain `D' ⊆ D` yields a substructure for `L.sum L`. -/
private theorem isSubstructure_sum {U : Type w} {D D' : Set U} (hD : D.Nonempty) (hD' : D'.Nonempty)
    {I₁ I₂ : L.Structure D} {I₁' I₂' : L.Structure D'}
    (h₁ : (FOState.mk D' hD' I₁').IsSubstructure ⟨D, hD, I₁⟩)
    (h₂ : (FOState.mk D' hD' I₂').IsSubstructure ⟨D, hD, I₂⟩) :
    (FOState.mk (L := L.sum L) D' hD' (@Language.sumStructure L L D' I₁' I₂')).IsSubstructure
      ⟨D, hD, @Language.sumStructure L L D I₁ I₂⟩ where
  dom_subset := h₁.dom_subset
  map_fun {n} f x := by
    cases f with
    | inl f => exact h₁.map_fun f x
    | inr f => exact h₂.map_fun f x
  map_rel {n} r x := by
    cases r with
    | inl r => exact h₁.map_rel r x
    | inr r => exact h₂.map_rel r x

/-- If `D \ {a} = D \ {b}` for `a ∈ D`, then `a = b`. -/
private theorem eq_of_sdiff_singleton_eq {U : Type w} {D : Set U} {a b : U}
    (ha : a ∈ D) (heq : D \ {a} = D \ {b}) : a = b := by
  by_contra hne
  have hmem : a ∈ D \ {b} := ⟨ha, hne⟩
  rw [← heq] at hmem
  exact hmem.2 rfl

/-- Strong simulation from VC (2) (`item:vc-tau`). -/
theorem vc_strong_simulation [Finite L.Symbols] {spec : FOSpec L} {U : Type w}
    {η : (L.sum L).Formula Unit} (hvc : IsValid.{u, v, w, 0} (vcTau spec η))
    {sh sl sh' sl' : FOState L U}
    (hrel : finSizeReducingRel spec U η sh sl)
    (hrel' : finSizeReducingRel spec U η sh' sl')
    (hstep : (spec.finTS U).step sh sh')
    (hdoml : sl.dom = sl'.dom) :
    (spec.finTS U).step sl sl' ∨ sl = sl' := by
  rw [finSizeReducingRel_iff, sizeReducingRel_iff, isEtaSubstructure_iff] at hrel hrel'
  rcases hrel with ⟨⟨d₀, Il, heta, hdom, hsub⟩, _, hslSt⟩
  rcases hrel' with ⟨⟨d₀', Il', heta', hdom', hsub'⟩, _, hsl'St⟩
  rw [spec.finTS_step_iff] at hstep
  rcases hstep with ⟨_, hshAx, hsh'Ax, htwo⟩
  rw [FOState.satisfiesTwo_iff] at htwo
  rcases htwo with ⟨hdomh, htrans⟩
  rcases sh with ⟨D, hD, Ih⟩
  rcases sh' with ⟨D', hD', Ih'⟩
  rcases sl with ⟨Dx, hDx, Ix⟩
  rcases sl' with ⟨Dx', hDx', Ix'⟩
  dsimp only at hdomh hdoml hdom hdom'
  subst hdomh
  subst hdoml
  have hdEq : d₀ = d₀' := Subtype.ext (eq_of_sdiff_singleton_eq d₀.2 (hdom.symm.trans hdom'))
  subst hdEq
  have : Nonempty D := hD.to_subtype
  let _ : (QuadLang L).Structure D := quadStructure Ih Il Ih' Il'
  have hvalid := (isValid_iff _).1 hvc D (fun _ : Unit ↦ d₀)
  simp only [vcTau, Formula.realize_imp, Formula.realize_inf, realize_liftSentence_iff] at hvalid
  have hG1 : @Sentence.Realize (QuadLang L) D (quadStructure Ih Il Ih' Il')
      ((inlH L).onSentence spec.axiomFormula) :=
    (@LHom.realize_onSentence L (QuadLang L) D Ih (quadStructure Ih Il Ih' Il') (inlH L)
      (isExpansionOn_inlH Ih Il Ih' Il') spec.axiomFormula).2 ((FOState.satisfies_iff _ _).1 hshAx)
  have hG2 : @Sentence.Realize (QuadLang L) D (quadStructure Ih Il Ih' Il')
      ((inrH L).onSentence spec.axiomFormula) :=
    (@LHom.realize_onSentence L (QuadLang L) D Ih' (quadStructure Ih Il Ih' Il') (inrH L)
      (isExpansionOn_inrH Ih Il Ih' Il') spec.axiomFormula).2 ((FOState.satisfies_iff _ _).1 hsh'Ax)
  have hE1 : @Formula.Realize (QuadLang L) D (quadStructure Ih Il Ih' Il') Unit
      ((preHL L).onFormula η) (fun _ ↦ d₀) :=
    (@LHom.realize_onFormula (L.sum L) (QuadLang L) D
      (@Language.sumStructure L L D Ih Il) Unit (quadStructure Ih Il Ih' Il') (preHL L)
      (isExpansionOn_preHL Ih Il Ih' Il') η (fun _ ↦ d₀)).2 heta
  have hE2 : @Formula.Realize (QuadLang L) D (quadStructure Ih Il Ih' Il') Unit
      ((postHL L).onFormula η) (fun _ ↦ d₀) :=
    (@LHom.realize_onFormula (L.sum L) (QuadLang L) D
      (@Language.sumStructure L L D Ih' Il') Unit (quadStructure Ih Il Ih' Il') (postHL L)
      (isExpansionOn_postHL Ih Il Ih' Il') η (fun _ ↦ d₀)).2 heta'
  have hT : @Sentence.Realize (QuadLang L) D (quadStructure Ih Il Ih' Il')
      ((highTrans L).onSentence spec.transFormula) :=
    (@LHom.realize_onSentence (L.sum L) (QuadLang L) D
      (@Language.sumStructure L L D Ih Ih') (quadStructure Ih Il Ih' Il') (highTrans L)
      (isExpansionOn_highTrans Ih Il Ih' Il') spec.transFormula).2 htrans
  have hlowQ := hvalid ⟨⟨⟨⟨hG1, hG2⟩, hE1⟩, hE2⟩, hT⟩
  have hlow : @Formula.Realize (L.sum L) D (@Language.sumStructure L L D Il Il') Unit
      (excludeSentence (spec.transFormula ⊔ idSentence L)) (fun _ ↦ d₀) :=
    (@LHom.realize_onFormula (L.sum L) (QuadLang L) D
      (@Language.sumStructure L L D Il Il') Unit (quadStructure Ih Il Ih' Il') (lowTrans L)
      (isExpansionOn_lowTrans Ih Il Ih' Il')
      (excludeSentence (spec.transFormula ⊔ idSentence L)) (fun _ ↦ d₀)).1 hlowQ
  have hsubSum := isSubstructure_sum hD hDx hsub hsub'
  have hlowSub := (realize_excludeSentence (L := L.sum L)
    (sSub := ⟨Dx, hDx, @Language.sumStructure L L Dx Ix Ix'⟩)
    (s := ⟨D, hD, @Language.sumStructure L L D Il Il'⟩)
    hsubSum d₀ hdom (spec.transFormula ⊔ idSentence L)).2
    ((FOState.satisfiesFormula_iff _ _ _).2 hlow)
  have hdisj : @Sentence.Realize (L.sum L) Dx (@Language.sumStructure L L Dx Ix Ix')
      spec.transFormula ∨
      @Sentence.Realize (L.sum L) Dx (@Language.sumStructure L L Dx Ix Ix')
        (idSentence L) := by
    have hraw := (FOState.satisfies_iff _ _).1 hlowSub
    exact (@Sentence.realize_sup (L.sum L) Dx (@Language.sumStructure L L Dx Ix Ix') _ _).1 hraw
  rcases hdisj with hlowStep | hlowId
  · left
    rw [spec.mem_finTS_states_iff] at hslSt hsl'St
    rw [spec.finTS_step_iff]
    exact ⟨hslSt.1, hslSt.2, hsl'St.2, (FOState.satisfiesTwo_mk_iff hDx Ix Ix' _).2 hlowStep⟩
  · right
    rw [realize_idSentence_iff] at hlowId
    exact (FOState.mk_eq_mk_iff hDx Ix Ix').2 hlowId

/-- Lemma 4 (`lem:vc_simulation`, `main.tex:667-670`; `lem:vc_simulation_app`,
`main.tex:1128-1151`): if verification conditions (1)–(3) of Figure 1 are valid, then
$H_\eta \cap (S_{\mathrm{fin}} \times S_{\mathrm{fin}})$ satisfies strong initiation, strong
simulation, and fault preservation (items 2, 3, and 4 of Definition 3). -/
theorem vc_simulation [Finite L.Symbols] {spec : FOSpec L} {U : Type w} {φ : L.Sentence}
    {η : (L.sum L).Formula Unit} (hvc : SimulationVCs.{u, v, w} spec φ η) :
    (∀ ⦃sh sl⦄, finSizeReducingRel spec U η sh sl →
      sh ∈ (spec.finTS U).init → sl ∈ (spec.finTS U).init) ∧
    (∀ ⦃sh sl sh' sl'⦄, finSizeReducingRel spec U η sh sl → finSizeReducingRel spec U η sh' sl' →
      (spec.finTS U).step sh sh' → sl.dom = sl'.dom →
      (spec.finTS U).step sl sl' ∨ sl = sl') ∧
    (∀ ⦃sh sl⦄, finSizeReducingRel spec U η sh sl →
      sh ∉ spec.safetyProp U φ → sl ∉ spec.safetyProp U φ) :=
  ⟨fun _ _ hrel hinit ↦ vc_strong_initiation hvc.vc_iota hrel hinit,
   fun _ _ _ _ hrel hrel' hstep hdoml ↦ vc_strong_simulation hvc.vc_tau hrel hrel' hstep hdoml,
   fun _ _ hrel hnotP ↦ vc_fault_preservation hvc.vc_safety hrel hnotP⟩

/-! ### Lemma 6 & Theorem 2: Inductive Totality and Soundness (`main.tex:761-784, 1166-1191`) -/

/-- Helper constructing the low state `sl ∈ S_fin` from a high state `sh ∈ S_fin`, a deleted
element `d₀ : sh.dom` satisfying `u.precond`, nonemptiness of `sh.dom \ {d₀}`, and VCs (4)–(5). -/
private theorem exists_low_state_of_precond [Finite L.Symbols] {spec : FOSpec L} {U : Type w}
    {u : HighLowUpdate L}
    (hproj : IsValid.{u, v, w, 0} (vcProject spec u.formula))
    (hgam : IsValid.{u, v, w, 0} (vcGamma spec u.formula))
    {sh : FOState L U} (hshSt : sh ∈ (spec.finTS U).states)
    (d₀ : sh.dom) (hpre : @Formula.Realize L sh.dom sh.interp Unit u.precond (fun _ ↦ d₀))
    (hne : (sh.dom \ {(d₀ : U)}).Nonempty) :
    ∃ sl ∈ (spec.finTS U).states,
      finSizeReducingRel spec U u.formula sh sl ∧ sl.dom = sh.dom \ {(d₀ : U)} := by
  have hshSt' := spec.mem_finTS_states_iff.1 hshSt
  obtain ⟨Il, heta⟩ := u.exists_low_interp sh.interp d₀ hpre
  let _ : (L.sum L).Structure sh.dom := @Language.sumStructure L L sh.dom sh.interp Il
  have hAx : @Sentence.Realize L sh.dom sh.interp spec.axiomFormula :=
    (sh.satisfies_iff _).1 hshSt'.2
  have hclosed_raw : @Formula.Realize L sh.dom Il Unit (closureFormula L) (fun _ ↦ d₀) := by
    have hv := (isValid_iff _).1 hproj sh.dom (fun _ : Unit ↦ d₀)
    simp only [vcProject, Formula.realize_imp, Formula.realize_inf, realize_liftSentence_iff,
      realize_sumInl_onSentence sh.interp Il, realize_sumInr_onFormula sh.interp Il] at hv
    exact hv ⟨hAx, heta⟩
  have hclosed : ∀ {n : ℕ} (f : L.Functions n),
      @ClosedUnder L sh.dom Il n f {x : sh.dom | (x : U) ∈ sh.dom \ {(d₀ : U)}} := by
    intro n f
    have hc := (@realize_closureFormula_iff L _ sh.dom Il d₀).1 hclosed_raw f
    intro x hx
    have hx' : ∀ i : Fin n, x i ∈ {y : sh.dom | y ≠ d₀} :=
      fun i heq ↦ (hx i).2 (congrArg Subtype.val heq)
    have hres : @Structure.funMap L sh.dom Il n f x ≠ d₀ := hc x hx'
    exact ⟨(@Structure.funMap L sh.dom Il n f x).2, fun heq ↦ hres (Subtype.ext heq)⟩
  let sFull : FOState L U := ⟨sh.dom, sh.dom_nonempty, Il⟩
  let sl : FOState L U := sFull.substructureOfClosed Set.sdiff_subset hne hclosed
  have hsub : sl.IsSubstructure sFull :=
    sFull.substructureOfClosed_isSubstructure Set.sdiff_subset hne hclosed
  have hdom : sl.dom = sh.dom \ {(d₀ : U)} :=
    sFull.substructureOfClosed_dom Set.sdiff_subset hne hclosed
  have hgam_raw : @Formula.Realize L sh.dom Il Unit (excludeSentence spec.axiomFormula)
      (fun _ ↦ d₀) := by
    have hv := (isValid_iff _).1 hgam sh.dom (fun _ : Unit ↦ d₀)
    simp only [vcGamma, Formula.realize_imp, Formula.realize_inf, realize_liftSentence_iff,
      realize_sumInl_onSentence sh.interp Il, realize_sumInr_onFormula sh.interp Il] at hv
    exact hv ⟨hAx, heta⟩
  have hslAx : sl.Satisfies spec.axiomFormula :=
    (realize_excludeSentence (s := sFull) hsub d₀ hdom spec.axiomFormula).2
      ((FOState.satisfiesFormula_iff _ _ _).2 hgam_raw)
  have hslFin : sl.dom.Finite := hdom ▸ hshSt'.1.subset Set.sdiff_subset
  have hslSt : sl ∈ (spec.finTS U).states := spec.mem_finTS_states_iff.2 ⟨hslFin, hslAx⟩
  refine ⟨sl, hslSt, ?_, hdom⟩
  rw [finSizeReducingRel_iff, sizeReducingRel_iff, isEtaSubstructure_iff]
  exact ⟨⟨d₀, Il, heta, hdom, hsub⟩, hshSt, hslSt⟩

/-- Transition part of Lemma 6 (`lem:vc_inductive_totality`, `main.tex:761-765, 1180`):
holds unconditionally for every `k : ℕ` (including `k = 0`) because `sl.dom` is already nonempty. -/
theorem vc_totality_step [Finite L.Symbols] {spec : FOSpec L} {U : Type w} {k : ℕ}
    {u : HighLowUpdate L} (hvc : TotalityVCs.{u, v, w} spec k u)
    {sh sh' sl : FOState L U} (hstep : (spec.finTS U).step sh sh')
    (hrel : finSizeReducingRel spec U u.formula sh sl) :
    ∃ sl' ∈ (spec.finTS U).states,
      finSizeReducingRel spec U u.formula sh' sl' ∧ sl.dom = sl'.dom := by
  rw [finSizeReducingRel_iff, sizeReducingRel_iff, isEtaSubstructure_iff] at hrel
  rcases hrel with ⟨⟨d₀, Il, heta, hdom, _⟩, _, _⟩
  have hpre : @Formula.Realize L sh.dom sh.interp Unit u.precond (fun _ ↦ d₀) :=
    ((u.realize_formula_iff sh.interp Il d₀).1 heta).1
  have hsh'St : sh' ∈ (spec.finTS U).states := (spec.finTS U).step_right hstep
  rw [spec.finTS_step_iff] at hstep
  rcases hstep with ⟨_, hshAx, hsh'Ax, htwo⟩
  rw [FOState.satisfiesTwo_iff] at htwo
  rcases htwo with ⟨hdomh, htrans⟩
  rcases sh with ⟨D, hD, Ih⟩
  rcases sh' with ⟨D', hD', Ih'⟩
  dsimp only at hdomh hdom hpre hshAx hsh'Ax htrans hsh'St
  subst hdomh
  have : Nonempty D := hD.to_subtype
  let _ : (L.sum L).Structure D := @Language.sumStructure L L D Ih Ih'
  have hconsec := (isValid_iff _).1 hvc.vc_muconsec D (fun _ : Unit ↦ d₀)
  simp only [vcMuConsec, Formula.realize_imp, Formula.realize_inf, realize_liftSentence_iff,
    realize_sumInl_onSentence Ih Ih', realize_sumInr_onSentence Ih Ih',
    realize_sumInl_onFormula Ih Ih', realize_sumInr_onFormula Ih Ih'] at hconsec
  have hpre' : @Formula.Realize L D Ih' Unit u.precond (fun _ ↦ d₀) :=
    hconsec ⟨⟨⟨(FOState.satisfies_iff _ _).1 hshAx,
      (FOState.satisfies_iff _ _).1 hsh'Ax⟩, hpre⟩, htrans⟩
  have hne : (D \ {(d₀ : U)}).Nonempty := hdom ▸ sl.dom_nonempty
  obtain ⟨sl', hsl'St, hrel', hdom'⟩ :=
    exists_low_state_of_precond hvc.vc_project hvc.vc_gamma hsh'St d₀ hpre' hne
  exact ⟨sl', hsl'St, hrel', hdom.trans hdom'.symm⟩

/-- Initial-state part of Lemma 6 (`lem:vc_inductive_totality`, `main.tex:761-765, 1174-1178`)
under the sharp nonemptiness side condition `1 ≤ k ∨ Nonempty L.Constants`. -/
theorem vc_totality_init_of_pos_or_constants [Finite L.Symbols] {spec : FOSpec L} {U : Type w}
    {k : ℕ} {u : HighLowUpdate L} (hvc : TotalityVCs.{u, v, w} spec k u)
    (hk : 1 ≤ k ∨ Nonempty L.Constants)
    {sh : FOState L U} (hinit : sh ∈ (spec.finTS U).init) (hgt : k < sh.dom.ncard) :
    ∃ sl ∈ (spec.finTS U).states, finSizeReducingRel spec U u.formula sh sl := by
  have hshSt : sh ∈ (spec.finTS U).states := (spec.finTS U).init_subset hinit
  have hinit' := spec.mem_finTS_init_iff.1 hinit
  let _ : L.Structure sh.dom := sh.interp
  have : Finite sh.dom := hinit'.1.to_subtype
  have hcardGt : @Sentence.Realize L sh.dom sh.interp (Sentence.cardGe L (k + 1)) := by
    rw [FOSpec.realize_sizeGt_iff k, Nat.card_coe_set_eq]
    exact hgt
  have hexθ : @Sentence.Realize L sh.dom sh.interp (exVar u.precond) := by
    have hv := (isValidSentence_iff _).1 hvc.vc_muinit sh.dom
    simp only [vcMuInit, Sentence.realize_imp, Sentence.realize_inf] at hv
    exact hv ⟨⟨(sh.satisfies_iff _).1 hinit'.2.1, (sh.satisfies_iff _).1 hinit'.2.2⟩, hcardGt⟩
  obtain ⟨d₀, hpre⟩ := (realize_exVar_iff u.precond).1 hexθ
  have hne : (sh.dom \ {(d₀ : U)}).Nonempty := by
    rcases hk with hkpos | hc
    · have hadd : (sh.dom \ {(d₀ : U)}).ncard + 1 = sh.dom.ncard :=
        Set.ncard_sdiff_singleton_add_one d₀.2 hinit'.1
      have hpos : 0 < (sh.dom \ {(d₀ : U)}).ncard := by omega
      exact (Set.ncard_pos (hinit'.1.subset Set.sdiff_subset)).1 hpos
    · obtain ⟨c⟩ := hc
      obtain ⟨Il, heta⟩ := u.exists_low_interp sh.interp d₀ hpre
      let _ : (L.sum L).Structure sh.dom := @Language.sumStructure L L sh.dom sh.interp Il
      have hv := (isValid_iff _).1 hvc.vc_project sh.dom (fun _ : Unit ↦ d₀)
      simp only [vcProject, Formula.realize_imp, Formula.realize_inf, realize_liftSentence_iff,
        realize_sumInl_onSentence sh.interp Il, realize_sumInr_onFormula sh.interp Il] at hv
      have hcl := (@realize_closureFormula_iff L _ sh.dom Il d₀).1
        (hv ⟨(sh.satisfies_iff _).1 hinit'.2.1, heta⟩) c finZeroElim (fun i ↦ i.elim0)
      let cval : sh.dom := @Structure.funMap L sh.dom Il 0 c finZeroElim
      exact ⟨(cval : U), cval.2, fun heq ↦ hcl (Subtype.ext heq)⟩
  obtain ⟨sl, hslSt, hrel, _⟩ :=
    exists_low_state_of_precond hvc.vc_project hvc.vc_gamma hshSt d₀ hpre hne
  exact ⟨sl, hslSt, hrel⟩

/-- Lemma 6 (`lem:vc_inductive_totality`, `main.tex:761-765`; `lem:vc_inductive_totality_app`,
`main.tex:1166-1181`), repaired with the sharp side condition `1 ≤ k` (see `README.md`
`## Formalization Notes` and `Examples.lean` for the $k = 0$ empty-substructure counterexample):
if VCs (4)–(7) are valid and $k \ge 1$, then $H_\eta \cap (S_{\mathrm{fin}} \times
S_{\mathrm{fin}})$ satisfies inductive totality (item 5 of Definition 3). -/
theorem vc_inductive_totality [Finite L.Symbols] {spec : FOSpec L} {U : Type w} {k : ℕ}
    {u : HighLowUpdate L} (hvc : TotalityVCs.{u, v, w} spec k u) (hk : 1 ≤ k) :
    (∀ ⦃sh⦄, sh ∈ (spec.finTS U).init → k < sh.dom.ncard →
      ∃ sl ∈ (spec.finTS U).states, finSizeReducingRel spec U u.formula sh sl) ∧
    (∀ ⦃sh sh' sl⦄, (spec.finTS U).step sh sh' → finSizeReducingRel spec U u.formula sh sl →
      ∃ sl' ∈ (spec.finTS U).states,
        finSizeReducingRel spec U u.formula sh' sl' ∧ sl.dom = sl'.dom) :=
  ⟨fun _ hinit hgt ↦ vc_totality_init_of_pos_or_constants hvc (Or.inl hk) hinit hgt,
   fun _ _ _ hstep hrel ↦ vc_totality_step hvc hstep hrel⟩

/-- Companion to Lemma 6 for vocabularies with at least one constant symbol
(`Nonempty L.Constants`), where inductive totality holds for every `k : ℕ` (including `k = 0`). -/
theorem vc_inductive_totality_of_constants [Finite L.Symbols] {spec : FOSpec L} {U : Type w}
    {k : ℕ} {u : HighLowUpdate L} (hvc : TotalityVCs.{u, v, w} spec k u)
    (hc : Nonempty L.Constants) :
    (∀ ⦃sh⦄, sh ∈ (spec.finTS U).init → k < sh.dom.ncard →
      ∃ sl ∈ (spec.finTS U).states, finSizeReducingRel spec U u.formula sh sl) ∧
    (∀ ⦃sh sh' sl⦄, (spec.finTS U).step sh sh' → finSizeReducingRel spec U u.formula sh sl →
      ∃ sl' ∈ (spec.finTS U).states,
        finSizeReducingRel spec U u.formula sh' sl' ∧ sl.dom = sl'.dom) :=
  ⟨fun _ hinit hgt ↦ vc_totality_init_of_pos_or_constants hvc (Or.inr hc) hinit hgt,
   fun _ _ _ hstep hrel ↦ vc_totality_step hvc hstep hrel⟩

/-- Theorem 2 (`theo:summary`, `main.tex:779-783`; `theo:summary_app`, `main.tex:1184-1191`),
strong simulation part, under the sharp condition `1 ≤ k ∨ Nonempty L.Constants`. -/
theorem summary_strong_simulation_of_pos_or_constants [Finite L.Symbols] {spec : FOSpec L}
    {U : Type w} {φ : L.Sentence} {k : ℕ} {u : HighLowUpdate L}
    (hvc : AllVCs.{u, v, w} spec φ k u) (hk : 1 ≤ k ∨ Nonempty L.Constants) :
    IsStrongSizeReducingSimulation spec U (spec.safetyProp U φ) k
      (finSizeReducingRel spec U u.formula) where
  mem_left _ _ h := (finSizeReducingRel_iff _ _ _ _ _).1 h |>.2.1
  mem_right _ _ h := (finSizeReducingRel_iff _ _ _ _ _).1 h |>.2.2
  size_reduction _ _ h :=
    have h' := (finSizeReducingRel_iff _ _ _ _ _).1 h
    card_lt_of_sizeReducingRel h'.1 (spec.mem_finTS_states_iff.1 h'.2.1).1
  strong_initiation _ _ hrel hinit := vc_strong_initiation hvc.sim.vc_iota hrel hinit
  strong_simulation _ _ _ _ hrel hrel' hstep hdoml :=
    vc_strong_simulation hvc.sim.vc_tau hrel hrel' hstep hdoml
  fault_preservation _ _ hrel hnotP := vc_fault_preservation hvc.sim.vc_safety hrel hnotP
  totality_init _ hinit hgt := vc_totality_init_of_pos_or_constants hvc.tot hk hinit hgt
  totality_step _ _ _ hstep hrel := vc_totality_step hvc.tot hstep hrel

/-- Theorem 2 (`theo:summary`, `main.tex:779-783`; `theo:summary_app`, `main.tex:1184-1191`),
repaired with the sharp side condition `1 ≤ k` (see `README.md` `## Formalization Notes` and
`Examples.lean` for the $k = 0$ counterexample): if all seven verification conditions of Figure 1
hold for a high-low update `u`, then $H_\eta \cap (S_{\mathrm{fin}} \times S_{\mathrm{fin}})$ is
a strong size-reducing simulation for $T_{\mathrm{fin}}$, $P$, and $k$, and consequently $k$ is a
cutoff for $T_{\mathrm{fin}}$ and $P$. -/
theorem summary [Finite L.Symbols] {spec : FOSpec L} {U : Type w} {φ : L.Sentence} {k : ℕ}
    {u : HighLowUpdate L} (hvc : AllVCs.{u, v, w} spec φ k u) (hk : 1 ≤ k) :
    IsStrongSizeReducingSimulation spec U (spec.safetyProp U φ) k
        (finSizeReducingRel spec U u.formula) ∧
      IsCutoff spec U (spec.safetyProp U φ) k :=
  have hsim := summary_strong_simulation_of_pos_or_constants hvc (Or.inl hk)
  ⟨hsim, isCutoff_of_isStrongSizeReducingSimulation hsim⟩

/-- Companion to Theorem 2 for vocabularies with at least one constant symbol
(`Nonempty L.Constants`), valid for every `k : ℕ` (including `k = 0`). -/
theorem summary_of_constants [Finite L.Symbols] {spec : FOSpec L} {U : Type w} {φ : L.Sentence}
    {k : ℕ} {u : HighLowUpdate L} (hvc : AllVCs.{u, v, w} spec φ k u)
    (hc : Nonempty L.Constants) :
    IsStrongSizeReducingSimulation spec U (spec.safetyProp U φ) k
        (finSizeReducingRel spec U u.formula) ∧
      IsCutoff spec U (spec.safetyProp U φ) k :=
  have hsim := summary_strong_simulation_of_pos_or_constants hvc (Or.inr hc)
  ⟨hsim, isCutoff_of_isStrongSizeReducingSimulation hsim⟩

/-! ### Remark 1 (Conjoining Invariants) & Section 5.1 Hint Soundness -/

/-- Remark 1 (`remark:invariants`, `main.tex:768-770`): if `u.conjoinInvariant J` satisfies VCs
(6)–(7) of Figure 1, then every initial state of size $> k$ satisfies `J` and every transition from
a state satisfying `u.precond` and `J` preserves `J`. -/
theorem conjoinInvariant_inductive {spec : FOSpec L} {U : Type w} {k : ℕ} {u : HighLowUpdate L}
    {J : L.Sentence}
    (hinitVC : IsValidSentence.{u, v, w} (vcMuInit spec k (u.conjoinInvariant J).precond))
    (hconsecVC : IsValid.{u, v, w, 0} (vcMuConsec spec (u.conjoinInvariant J).precond)) :
    (∀ ⦃s : FOState L U⦄, s ∈ (spec.finTS U).init → k < s.dom.ncard → s.Satisfies J) ∧
    (∀ ⦃s s' : FOState L U⦄, (spec.finTS U).step s s' →
      (∃ d₀ : s.dom, s.SatisfiesFormula u.precond (fun _ ↦ d₀)) →
      s.Satisfies J → s'.Satisfies J) := by
  constructor
  · intro s hinit hgt
    have hinit' := spec.mem_finTS_init_iff.1 hinit
    let _ : L.Structure s.dom := s.interp
    have : Finite s.dom := hinit'.1.to_subtype
    have hcardGt : @Sentence.Realize L s.dom s.interp (Sentence.cardGe L (k + 1)) := by
      rw [FOSpec.realize_sizeGt_iff k, Nat.card_coe_set_eq]
      exact hgt
    have hv := (isValidSentence_iff _).1 hinitVC s.dom
    simp only [vcMuInit, Sentence.realize_imp, Sentence.realize_inf] at hv
    obtain ⟨d₀, hpre⟩ := (realize_exVar_iff _).1
      (hv ⟨⟨(s.satisfies_iff _).1 hinit'.2.1, (s.satisfies_iff _).1 hinit'.2.2⟩, hcardGt⟩)
    simp only [HighLowUpdate.conjoinInvariant, Formula.realize_inf,
      realize_liftSentence_iff] at hpre
    exact (s.satisfies_iff _).2 hpre.2
  · intro s s' hstep ⟨d₀, hpre⟩ hsJ
    rw [spec.finTS_step_iff] at hstep
    rcases hstep with ⟨_, hsAx, hs'Ax, htwo⟩
    rw [FOState.satisfiesTwo_iff] at htwo
    rcases htwo with ⟨hdomEq, htrans⟩
    rcases s with ⟨D, hD, I⟩
    rcases s' with ⟨D', hD', I'⟩
    dsimp only at hdomEq hpre hsJ hsAx hs'Ax htrans
    subst hdomEq
    have : Nonempty D := hD.to_subtype
    let _ : (L.sum L).Structure D := @Language.sumStructure L L D I I'
    have hv := (isValid_iff _).1 hconsecVC D (fun _ : Unit ↦ d₀)
    simp only [vcMuConsec, HighLowUpdate.conjoinInvariant, Formula.realize_imp, Formula.realize_inf,
      realize_liftSentence_iff, realize_sumInl_onSentence I I', realize_sumInr_onSentence I I',
      realize_sumInl_onFormula I I', realize_sumInr_onFormula I I'] at hv
    have hres := hv ⟨⟨⟨(FOState.satisfies_iff _ _).1 hsAx, (FOState.satisfies_iff _ _).1 hs'Ax⟩,
      ⟨(FOState.satisfiesFormula_iff _ _ _).1 hpre, (FOState.satisfies_iff _ _).1 hsJ⟩⟩, htrans⟩
    exact (FOState.satisfies_iff _ _).2 hres.2

/-- Section 5.1 (`main.tex:865-872`): **hint soundness**. Given formulas $\alpha(\vec{x}_h, z)$,
$\beta(\vec{x}_\ell, z)$, and a hint $\gamma(\vec{x}_h, \vec{x}_\ell, z)$, validity of
*totality* ($\alpha(\vec{x}_h, z) \to \exists \vec{x}_\ell.\ \gamma(\vec{x}_h, \vec{x}_\ell, z)$)
and *sufficiency* ($\alpha(\vec{x}_h, z) \wedge \gamma(\vec{x}_h, \vec{x}_\ell, z) \to
\beta(\vec{x}_\ell, z)$) implies validity of
$(\exists \vec{x}_h.\ \alpha(\vec{x}_h, z)) \to (\exists \vec{x}_\ell.\ \beta(\vec{x}_\ell, z))$. -/
theorem hint_soundness {mh ml : ℕ}
    (α : L.Formula (Unit ⊕ Fin mh))
    (β : L.Formula (Unit ⊕ Fin ml))
    (γ : L.Formula ((Unit ⊕ Fin mh) ⊕ Fin ml))
    (htot : IsValid.{u, v, w, 0} (α.imp (Formula.iExs (Fin ml) γ)))
    (hsuff : IsValid.{u, v, w, 0}
      ((α.relabel Sum.inl ⊓ γ).imp
        (β.relabel (fun x ↦ x.elim (fun u ↦ Sum.inl (Sum.inl u)) Sum.inr)))) :
    IsValid.{u, v, w, 0} ((Formula.iExs (Fin mh) α).imp (Formula.iExs (Fin ml) β)) := by
  rw [isValid_iff] at htot hsuff ⊢
  intro M _ _ v
  simp only [Formula.realize_imp, Formula.realize_iExs]
  rintro ⟨xh, hα⟩
  have htot' := htot M (Sum.elim v xh)
  simp only [Formula.realize_imp, Formula.realize_iExs] at htot'
  obtain ⟨xl, hγ⟩ := htot' hα
  have hsuff' := hsuff M (Sum.elim (Sum.elim v xh) xl)
  simp only [Formula.realize_imp, Formula.realize_inf, Formula.realize_relabel] at hsuff'
  have hα' : α.Realize ((Sum.elim (Sum.elim v xh) xl) ∘ Sum.inl) := by
    simpa only [Sum.elim_comp_inl] using hα
  have hβ := hsuff' ⟨hα', hγ⟩
  refine ⟨xl, ?_⟩
  have hcomp : (Sum.elim (Sum.elim v xh) xl ∘
      fun x : Unit ⊕ Fin ml ↦ x.elim (fun u ↦ Sum.inl (Sum.inl u)) Sum.inr) = Sum.elim v xl := by
    funext x
    cases x <;> rfl
  rwa [hcomp] at hβ

end HighLowAndVCs

end Papers.arxiv_2408_10685
