module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomasz Penza, Anna B. Romanowska, "Mal'tsev
   products of varieties, II", arXiv:2404.08843, https://arxiv.org/abs/2404.08843, DOI:
   https://doi.org/10.1007/s00012-022-00777-2. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Algebra.Universal.Pixley
public import Papers.arxiv_2404_08843.MainTheorem

import TauCeti.ModelTheory.Term.Substitution

/-!
# Corollaries, Structural Applications, and Examples (Sections 2 and 5 of `arXiv:2404.08843`)

Formalizes all Section 2 and Section 5 consequences and examples of Theorem `T:newmain`
(`Maltsev_II.tex:143–167, 448–527`) in Penza and Romanowska, *"Mal'tsev products of varieties,
II"*: Corollary `C:1`, Corollary `C:2`, Theorem `T:main`, Example `Ex:SRe`, Example
`Ex:strregconst`, Theorem `T:BPR`, Corollary `C:3`, independent varieties (`IsIndependent`,
`varietyJoin`, product decomposition, `LZ ∘ RZ`), Corollary `C:Maltermidem`, Theorem `T:BM`, and
Example `G ∘ L`.
-/

public section

universe u v w w' u'

open CategoryTheory (Bundled)
open FirstOrder
open FirstOrder.Language
open PaperLib.FirstOrder.Language

namespace Papers.arxiv_2404_08843

/-! ### Private Term and Helper Lemmas -/

section PrivateHelpers

variable {L : Language.{u, v}}

private lemma relabel_02_subst (t : L.Term (Fin 2)) (σ : Fin 3 → L.Term ℕ)
    (h0 : σ 0 = Term.var 0) (h2 : σ 2 = Term.var 1) :
    (t.relabel ![0, 2]).subst σ = t.relabel (![0, 1] : Fin 2 → ℕ) := by
  rw [Term.relabel_eq_subst, Term.relabel_eq_subst, Term.subst_subst]
  congr 1; funext i; fin_cases i <;> [exact h0; exact h2]

private lemma binMulTerm_subst' {α β : Type*} (t₁ t₂ : binLanguage.Term α)
    (σ : α → binLanguage.Term β) :
    (binMulTerm t₁ t₂).subst σ = binMulTerm (t₁.subst σ) (t₂.subst σ) :=
  congrArg (Term.func binOp) (funext fun i ↦ by fin_cases i <;> rfl)

private lemma realize_binMulTerm {M : Type w} [binLanguage.Structure M]
    {α : Type*} (t₁ t₂ : binLanguage.Term α) (v : α → M) :
    (binMulTerm t₁ t₂).realize v = Structure.funMap binOp ![t₁.realize v, t₂.realize v] :=
  congrArg (Structure.funMap binOp) (funext fun i ↦ by fin_cases i <;> rfl)

private lemma isTermIdempotent_regularization [IsEmpty (L.Functions 0)] {W : L.Variety}
    {α : Type u'} {t : L.Term α} (ht : W.IsTermIdempotent t) :
    W.regularization.IsTermIdempotent t := by
  rw [Variety.isTermIdempotent_iff]; intro n f
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact isEmptyElim f
  · refine Variety.regularization_entails_iff.mpr ⟨(Variety.isTermIdempotent_iff.mp ht) f, ?_⟩
    rw [isRegularEquation_iff, Term.varSet_func]; ext x; simp only [Set.mem_iUnion]
    exact ⟨fun ⟨_, hx⟩ ↦ hx, fun hx ↦ ⟨⟨0, hn⟩, hx⟩⟩

private lemma entails_all_of_not_isNontrivial {V : L.Variety} (hnt : ¬ V.IsNontrivial)
    {α : Type u'} (p q : L.Term α) : V.Entails p q :=
  (by by_contra h; exact hnt (Variety.isNontrivial_iff.mpr h) :
    V.Entails (Term.var (0 : Fin 2)) (Term.var 1)).subst ![p, q]

private lemma isVarTerm_eq_false_of_mem_varSet_zero_one {t : L.Term (Fin 2)}
    (h0 : (0 : Fin 2) ∈ t.varSet) (h1 : (1 : Fin 2) ∈ t.varSet) : isVarTerm t = false := by
  cases t with
  | var _ =>
      rw [Term.varSet_var, Set.mem_singleton_iff] at h0 h1
      exact absurd (h0.trans h1.symm) (by decide)
  | func _ _ => rfl

private lemma isRegularEquation_relabel_swap {t : L.Term (Fin 2)}
    (h0 : (0 : Fin 2) ∈ t.varSet) (h1 : (1 : Fin 2) ∈ t.varSet) :
    IsRegularEquation t (t.relabel ![1, 0]) := by
  rw [isRegularEquation_iff]; ext x; rw [Term.varSet_relabel]
  fin_cases x <;> [exact iff_of_true h0 ⟨1, h1, rfl⟩; exact iff_of_true h1 ⟨0, h0, rfl⟩]

private lemma relabel_relabel_id_of' {α β : Type*} (t : L.Term α) {g : α → β} {h : β → α}
    (hinv : ∀ a ∈ t.varSet, h (g a) = a) : (t.relabel g).relabel h = t := by
  induction t with
  | var a => exact congrArg Term.var (hinv a (by rw [Term.varSet_var]; rfl))
  | func f ts ih => exact congrArg (Term.func f) (funext fun i ↦ ih i fun a ha ↦
      hinv a (by rw [Term.varSet_func]; exact Set.mem_iUnion.mpr ⟨i, ha⟩))

private lemma unpack_finEquation {n₁ n₂ : ℕ} {s₁ t₁ : L.Term (Fin n₁)}
    {s₂ t₂ : L.Term (Fin n₂)} (h : (⟨n₁, s₁, t₁⟩ : L.FinEquation) = ⟨n₂, s₂, t₂⟩) :
    n₁ = n₂ ∧ HEq s₁ s₂ ∧ HEq t₁ t₂ := by
  rw [Sigma.mk.inj_iff] at h; rcases h with ⟨rfl, hp⟩
  rw [heq_iff_eq, Prod.mk.injEq] at hp; exact ⟨rfl, heq_of_eq hp.1, heq_of_eq hp.2⟩

end PrivateHelpers

/-! ### Corollaries `C:1`, `C:2`, and Theorem `T:main` -/

section TermCorollaries

/-- **Corollary `C:1`** (`Maltsev_II.tex:450–458`): if `W` is an idempotent variety over an
algebraic language without nullary function symbols, and there exist ternary terms `f` and `g`
such that `V` entails `f(x, y, y) = x` and `g(x, x, y) = y`, and `W` entails
`f(x, x, y) = g(x, x, y)`, then the Mal'tsev product `V ∘ W` is an equational variety. -/
theorem maltsevProduct_isEquationalVariety_of_isIdempotent
    {L : Language.{u, v}} [L.IsAlgebraic] [IsEmpty (L.Functions 0)]
    {V W : L.Variety} (hWid : W.IsIdempotent) (f g : L.Term (Fin 3))
    (hfV : V.Entails (f.subst ![Term.var 0, Term.var 1, Term.var 1]) (Term.var 0))
    (hgV : V.Entails (g.subst ![Term.var 0, Term.var 0, Term.var 1]) (Term.var 1))
    (hfgW : W.Entails (f.subst ![Term.var 0, Term.var 0, Term.var 1])
      (g.subst ![Term.var 0, Term.var 0, Term.var 1])) :
    IsEquationalVariety (Variety.maltsevProduct.{u, v, max u w} V W) :=
  maltsevProduct_isEquationalVariety_of_terms (isTermIdempotentVariety_of_isIdempotent hWid)
    f g hfV hgV hfgW (hWid.isTermIdempotent _)

/-- **Corollary `C:2`** (`Maltsev_II.tex:462–473`): if `V` is nontrivial, `W` is term
idempotent, and there exist binary terms `f, g` such that `V` entails `f(x, y) = x` and
`g(x, y) = y` while `W` entails `f(x, y) = g(x, y)`, then `V ∘ W` is an equational variety.
(The redundant hypothesis `W.IsNontrivial` from the paper statement is omitted, strictly
generalizing `C:2`.) -/
theorem maltsevProduct_isEquationalVariety_of_binary_terms
    {L : Language.{u, v}} [L.IsAlgebraic] [IsEmpty (L.Functions 0)]
    {V W : L.Variety} (hVnt : V.IsNontrivial) (hW : IsTermIdempotentVariety W)
    (f g : L.Term (Fin 2))
    (hfV : V.Entails f (Term.var 0)) (hgV : V.Entails g (Term.var 1))
    (hfgW : W.Entails f g) :
    IsEquationalVariety (Variety.maltsevProduct.{u, v, max u w} V W) := by
  have hne : f ≠ g := fun heq ↦
    (Variety.isNontrivial_iff.mp hVnt) (hfV.symm.trans (heq ▸ hgV))
  have hfW : W.IsTermIdempotent f := ((isTermIdempotentVariety_iff.mp hW) f g hne hfgW).1
  exact maltsevProduct_isEquationalVariety_of_terms hW (f.relabel ![0, 2]) (g.relabel ![0, 2])
    (by rw [relabel_02_subst f _ rfl rfl]; exact hfV.relabel ![0, 1])
    (by rw [relabel_02_subst g _ rfl rfl]; exact hgV.relabel ![0, 1])
    (by rw [relabel_02_subst f _ rfl rfl, relabel_02_subst g _ rfl rfl]; exact hfgW.relabel ![0, 1])
    (by rw [relabel_02_subst f _ rfl rfl]; exact hfW.relabel ![0, 1])

/-- **Theorem `T:main`** (`Maltsev_II.tex:143–151, 495`, `PR21` Th. 3.3): if `W` is idempotent
and there exist binary terms `f, g` such that `V` entails `f(x, y) = x` and `g(x, y) = y` while
`W` entails `f(x, y) = g(x, y)`, then `V ∘ W` is an equational variety. -/
theorem maltsevProduct_isEquationalVariety_of_binary_terms_isIdempotent
    {L : Language.{u, v}} [L.IsAlgebraic] [IsEmpty (L.Functions 0)]
    {V W : L.Variety} (hWid : W.IsIdempotent) (f g : L.Term (Fin 2))
    (hfV : V.Entails f (Term.var 0)) (hgV : V.Entails g (Term.var 1))
    (hfgW : W.Entails f g) :
    IsEquationalVariety (Variety.maltsevProduct.{u, v, max u w} V W) :=
  maltsevProduct_isEquationalVariety_of_isIdempotent hWid (f.relabel ![0, 2]) (g.relabel ![0, 2])
    (by rw [relabel_02_subst f _ rfl rfl]; exact hfV.relabel ![0, 1])
    (by rw [relabel_02_subst g _ rfl rfl]; exact hgV.relabel ![0, 1])
    (by rw [relabel_02_subst f _ rfl rfl, relabel_02_subst g _ rfl rfl]; exact hfgW.relabel ![0, 1])

end TermCorollaries

/-! ### Example `Ex:SRe`: $\mathcal{SRe} \circ \mathcal{RS}$ -/

section ExampleSRe

private instance instIsEmptyBinLanguageZero : IsEmpty (binLanguage.Functions 0) :=
  ⟨fun f ↦ nomatch f⟩

/-- The binary variety $\mathcal{SRe}$ (`Ex:SRe`, `Maltsev_II.tex:475–485`), defined by
`(x * x) * y = y` and `y = y * (x * x)`. -/
def sreVariety : binLanguage.Variety :=
  ⟨{⟨2, binMulTerm (binMulTerm (Term.var 0) (Term.var 0)) (Term.var 1), Term.var 1⟩,
    ⟨2, Term.var 1, binMulTerm (Term.var 1) (binMulTerm (Term.var 0) (Term.var 0))⟩}⟩

/-- Definitional equality for `sreVariety`. -/
theorem sreVariety_def : sreVariety =
    ⟨{⟨2, binMulTerm (binMulTerm (Term.var 0) (Term.var 0)) (Term.var 1), Term.var 1⟩,
      ⟨2, Term.var 1, binMulTerm (Term.var 1) (binMulTerm (Term.var 0) (Term.var 0))⟩}⟩ := by rfl

/-- Membership characterization for the defining equations of `sreVariety`. -/
@[simp, grind =] theorem mem_sreVariety_equations_iff {e : binLanguage.FinEquation} :
    e ∈ sreVariety.equations ↔
      e = ⟨2, binMulTerm (binMulTerm (Term.var 0) (Term.var 0)) (Term.var 1), Term.var 1⟩ ∨
      e = ⟨2, Term.var 1, binMulTerm (Term.var 1) (binMulTerm (Term.var 0) (Term.var 0))⟩ := by
  rfl

/-- `sreVariety` is nontrivial, witnessed by `BoolXor`. -/
theorem sreVariety_isNontrivial : sreVariety.IsNontrivial := by
  refine Variety.isNontrivial_of_model (M := BoolXor) fun e he ↦ ?_
  rw [mem_sreVariety_equations_iff] at he
  rcases he with rfl | rfl <;> intro v <;>
  · dsimp only
    simp only [realize_binMulTerm, Term.realize_var, BoolXor.funMap_binOp,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    apply BoolXor.ext; cases (v 0).toBool <;> cases (v 1).toBool <;> rfl

/-- **Example `Ex:SRe`**: the Mal'tsev product `sreVariety ∘ rsVariety` is an equational
variety, proved via Corollary `C:2` with `f(x, y) = x * (y * y)` and `g(x, y) = (x * x) * y`. -/
theorem sreVariety_maltsevProduct_rsVariety_isEquationalVariety :
    IsEquationalVariety (Variety.maltsevProduct.{0, 0, w} sreVariety rsVariety) := by
  let f : binLanguage.Term (Fin 2) :=
    binMulTerm (Term.var 0) (binMulTerm (Term.var 1) (Term.var 1))
  have hfV : sreVariety.Entails f (Term.var 0) := by
    have h := (Variety.entails_of_mem (mem_sreVariety_equations_iff.mpr (Or.inr rfl))).symm.subst
      ![Term.var (1 : Fin 2), Term.var 0]
    dsimp only at h; rw [binMulTerm_subst', binMulTerm_subst'] at h; exact h
  exact maltsevProduct_isEquationalVariety_of_binary_terms sreVariety_isNontrivial
    rsVariety_isTermIdempotentVariety f _ hfV
    (Variety.entails_of_mem (mem_sreVariety_equations_iff.mpr (Or.inl rfl)))
    (rsVariety_entails_iff.mpr (Or.inr ⟨rfl, rfl, rfl, rfl⟩))

end ExampleSRe

/-! ### Example `Ex:strregconst` and Theorem `T:BPR` -/

section StronglyIrregularApplications

private lemma stronglyIrregular_constAlg_entails {L : Language.{u, v}}
    {t : L.Term (Fin 2)} (h0 : (0 : Fin 2) ∈ t.varSet) (h1 : (1 : Fin 2) ∈ t.varSet) :
    (constAlgVariety L).Entails t (t.relabel ![1, 0]) :=
  constAlgVariety_entails_iff.mpr <| Or.inr
    ⟨isVarTerm_eq_false_of_mem_varSet_zero_one h0 h1,
     isVarTerm_eq_false_of_mem_varSet_zero_one
       (by rw [Term.varSet_relabel]; exact ⟨1, h1, rfl⟩)
       (by rw [Term.varSet_relabel]; exact ⟨0, h0, rfl⟩)⟩

private lemma stronglyIrregular_maltsevProduct_aux {L : Language.{u, v}} [L.IsAlgebraic]
    (hL : IsPlural L) {V W : L.Variety} (hV : V.IsStronglyIrregular)
    (hW : IsTermIdempotentVariety W)
    (hW_ent : ∀ {t : L.Term (Fin 2)},
      (0 : Fin 2) ∈ t.varSet → (1 : Fin 2) ∈ t.varSet → W.Entails t (t.relabel ![1, 0]))
    (hW_func : ∀ {n : ℕ} (fn : L.Functions n),
      W.IsTermIdempotent (Term.func fn (fun _ ↦ Term.var (0 : ℕ)))) :
    IsEquationalVariety (Variety.maltsevProduct.{u, v, max u w} V W) := by
  have : IsEmpty (L.Functions 0) := hL.isEmpty_zero
  by_cases hVnt : V.IsNontrivial
  · obtain ⟨t, ht0, ht1, ht_ent⟩ := Variety.isStronglyIrregular_iff.mp hV
    exact maltsevProduct_isEquationalVariety_of_binary_terms hVnt hW t (t.relabel ![1, 0])
      ht_ent (ht_ent.relabel ![1, 0]) (hW_ent ht0 ht1)
  · obtain ⟨_, n, _, ⟨fn⟩⟩ := isPlural_iff.mp hL
    let f : L.Term (Fin 3) := Term.func fn (fun _ ↦ Term.var 0)
    exact maltsevProduct_isEquationalVariety_of_terms hW f f
      (entails_all_of_not_isNontrivial hVnt _ _) (entails_all_of_not_isNontrivial hVnt _ _)
      (Variety.Entails.refl _ _) (hW_func fn)

/-- **Example `Ex:strregconst`** (`Maltsev_II.tex:487–493`, part 1): for any plural algebraic
language `L` and strongly irregular variety `V`, the Mal'tsev product
`V ∘ constAlgVariety L` is an equational variety. -/
theorem stronglyIrregular_maltsevProduct_constAlgVariety_isEquationalVariety
    {L : Language.{u, v}} [L.IsAlgebraic] (hL : IsPlural L)
    {V : L.Variety} (hV : V.IsStronglyIrregular) :
    IsEquationalVariety (Variety.maltsevProduct.{u, v, max u w} V (constAlgVariety L)) :=
  stronglyIrregular_maltsevProduct_aux hL hV constAlgVariety_isTermIdempotentVariety
    stronglyIrregular_constAlg_entails fun _ ↦ constAlgVariety_isTermIdempotent_of_not_var rfl

/-- **Example `Ex:strregconst`** (`Maltsev_II.tex:487–493`, part 2): for any plural algebraic
language `L` and strongly irregular variety `V`, the Mal'tsev product
`V ∘ (constAlgVariety L).regularization` is an equational variety. -/
theorem stronglyIrregular_maltsevProduct_regularization_constAlgVariety_isEquationalVariety
    {L : Language.{u, v}} [L.IsAlgebraic] (hL : IsPlural L)
    {V : L.Variety} (hV : V.IsStronglyIrregular) :
    IsEquationalVariety
      (Variety.maltsevProduct.{u, v, max u w} V (constAlgVariety L).regularization) := by
  have : IsEmpty (L.Functions 0) := hL.isEmpty_zero
  exact stronglyIrregular_maltsevProduct_aux hL hV
    (isTermIdempotentVariety_regularization hL (constAlgVariety_isTermIdempotentVariety (L := L)))
    (fun h0 h1 ↦ Variety.regularization_entails_iff.mpr
      ⟨stronglyIrregular_constAlg_entails h0 h1, isRegularEquation_relabel_swap h0 h1⟩)
    fun _ ↦ isTermIdempotent_regularization (constAlgVariety_isTermIdempotent_of_not_var rfl)

/-- **Theorem `T:BPR`** (`Maltsev_II.tex:157–159`, `BPR20` Th. 6.3): for any plural algebraic
language `L` and strongly irregular variety `V`, the Mal'tsev product
`V ∘ Variety.tauSemilattice L` is an equational variety. -/
theorem stronglyIrregular_maltsevProduct_tauSemilattice_isEquationalVariety
    {L : Language.{u, v}} [L.IsAlgebraic] (hL : IsPlural L)
    {V : L.Variety} (hV : V.IsStronglyIrregular) :
    IsEquationalVariety
      (Variety.maltsevProduct.{u, v, max u w} V (Variety.tauSemilattice L)) := by
  have : IsEmpty (L.Functions 0) := hL.isEmpty_zero
  obtain ⟨t, ht0, ht1, ht_ent⟩ := Variety.isStronglyIrregular_iff.mp hV
  exact maltsevProduct_isEquationalVariety_of_binary_terms_isIdempotent
    Variety.tauSemilattice_isIdempotent t (t.relabel ![1, 0]) ht_ent (ht_ent.relabel ![1, 0])
    (Variety.tauSemilattice_entails_iff.mpr (isRegularEquation_relabel_swap ht0 ht1))

end StronglyIrregularApplications

/-! ### Corollary `C:3` and Independent Varieties -/

section IndependentVarieties

/-- Two varieties `V, W` of the same language are *independent* (`Maltsev_II.tex:497–500`) if
there is a binary term `f` such that `V` entails `f(x, y) = x` and `W` entails `f(x, y) = y`. -/
def IsIndependent {L : Language.{u, v}} (V W : L.Variety) : Prop :=
  ∃ f : L.Term (Fin 2), V.Entails f (Term.var 0) ∧ W.Entails f (Term.var 1)

/-- Definitional equality for `IsIndependent`. -/
theorem isIndependent_def {L : Language.{u, v}} (V W : L.Variety) :
    IsIndependent V W =
      ∃ f : L.Term (Fin 2), V.Entails f (Term.var 0) ∧ W.Entails f (Term.var 1) := by rfl

/-- Unfolding characterization of `IsIndependent`. -/
@[simp, grind =] theorem isIndependent_iff {L : Language.{u, v}} {V W : L.Variety} :
    IsIndependent V W ↔
      ∃ f : L.Term (Fin 2), V.Entails f (Term.var 0) ∧ W.Entails f (Term.var 1) := by rfl

/-- **Corollary `C:3`** (`Maltsev_II.tex:497–504`): if `V` is nontrivial, `W` is term
idempotent, and `V` and `W` are independent, then `V ∘ W` is an equational variety. (The
redundant hypothesis `W.IsNontrivial` from the paper statement is omitted, strictly
generalizing `C:3`.) -/
theorem maltsevProduct_isEquationalVariety_of_independent
    {L : Language.{u, v}} [L.IsAlgebraic] [IsEmpty (L.Functions 0)]
    {V W : L.Variety} (hVnt : V.IsNontrivial) (hW : IsTermIdempotentVariety W)
    (hInd : IsIndependent V W) :
    IsEquationalVariety (Variety.maltsevProduct.{u, v, max u w} V W) := by
  obtain ⟨f, hfV, hfW⟩ := hInd
  exact maltsevProduct_isEquationalVariety_of_binary_terms hVnt hW f (Term.var 1) hfV
    (Variety.Entails.refl V _) hfW

/-- The join `V ∨ W` of two varieties (`Maltsev_II.tex:506–511`), axiomatized by all finitary
identities entailed by both `V` and `W`. -/
def varietyJoin {L : Language.{u, v}} (V W : L.Variety) : L.Variety :=
  ⟨{e : L.FinEquation | V.Entails e.2.1 e.2.2 ∧ W.Entails e.2.1 e.2.2}⟩

/-- Definitional equality for `varietyJoin`. -/
theorem varietyJoin_def {L : Language.{u, v}} (V W : L.Variety) :
    varietyJoin V W =
      ⟨{e : L.FinEquation | V.Entails e.2.1 e.2.2 ∧ W.Entails e.2.1 e.2.2}⟩ := by rfl

/-- Membership characterization for the defining equations of `varietyJoin`. -/
@[simp, grind =] theorem mem_varietyJoin_equations_iff {L : Language.{u, v}}
    {V W : L.Variety} {e : L.FinEquation} :
    e ∈ (varietyJoin V W).equations ↔ V.Entails e.2.1 e.2.2 ∧ W.Entails e.2.1 e.2.2 := by rfl

private lemma varietyJoin_entails_of_relabel {L : Language.{u, v}} {V W : L.Variety}
    {α : Type u'} {t₁ t₂ : L.Term α} (n : ℕ) (g : α → Fin n) (h : Fin n → α)
    (h1 : (t₁.relabel g).relabel h = t₁) (h2 : (t₂.relabel g).relabel h = t₂)
    (hV : V.Entails t₁ t₂) (hW : W.Entails t₁ t₂) :
    (varietyJoin V W).Entails t₁ t₂ := by
  have hmem : (⟨n, t₁.relabel g, t₂.relabel g⟩ : L.FinEquation) ∈ (varietyJoin V W).equations :=
    mem_varietyJoin_equations_iff.mpr ⟨hV.relabel g, hW.relabel g⟩
  simpa only [h1, h2] using (Variety.entails_of_mem hmem).relabel h

/-- `varietyJoin V W` entails an identity `t₁ ≈ t₂` over an arbitrary variable type `α` iff
both `V` and `W` entail `t₁ ≈ t₂`. -/
theorem varietyJoin_entails_iff {L : Language.{u, v}} {V W : L.Variety}
    {α : Type u'} {t₁ t₂ : L.Term α} :
    (varietyJoin V W).Entails t₁ t₂ ↔ V.Entails t₁ t₂ ∧ W.Entails t₁ t₂ := by
  classical
  refine ⟨fun h ↦ ?_, fun ⟨hV, hW⟩ ↦ ?_⟩
  · rw [Variety.entails_iff] at h
    exact ⟨Variety.entails_iff.mpr (h.cut fun _ he ↦
        Variety.entails_iff.mp (mem_varietyJoin_equations_iff.mp he).1),
      Variety.entails_iff.mpr (h.cut fun _ he ↦
        Variety.entails_iff.mp (mem_varietyJoin_equations_iff.mp he).2)⟩
  · let S : Finset α := t₁.varFinset ∪ t₂.varFinset
    by_cases hS : S.Nonempty
    · let e : S ≃ Fin S.card := S.equivFin
      let g : α → Fin S.card :=
        fun a ↦ if ha : a ∈ S then e ⟨a, ha⟩ else ⟨0, Finset.card_pos.mpr hS⟩
      let h : Fin S.card → α := fun i ↦ (e.symm i).1
      have hinv {t : L.Term α} (ht : t.varFinset ⊆ S) : (t.relabel g).relabel h = t :=
        relabel_relabel_id_of' _ fun a ha ↦ by
          dsimp only [g, h]; split_ifs with ha'
          · exact congrArg Subtype.val (e.symm_apply_apply ⟨a, ha'⟩)
          · exact absurd (ht (Finset.mem_coe.mp (Term.coe_varFinset (t := t).symm ▸ ha))) ha'
      exact varietyJoin_entails_of_relabel S.card g h
        (hinv Finset.subset_union_left) (hinv Finset.subset_union_right) hV hW
    · rw [Finset.not_nonempty_iff_eq_empty, Finset.union_eq_empty] at hS
      have hvoid : ∀ {t : L.Term α}, t.varFinset = ∅ → ∀ a ∈ t.varSet, False := fun ht a ha ↦ by
        rw [← Term.coe_varFinset, ht, Finset.coe_empty] at ha; exact ha
      by_cases hne : Nonempty α
      · exact varietyJoin_entails_of_relabel 1 (fun _ ↦ 0) (fun _ ↦ Classical.arbitrary α)
          (relabel_relabel_id_of' t₁ fun a ha ↦ (hvoid hS.1 a ha).elim)
          (relabel_relabel_id_of' t₂ fun a ha ↦ (hvoid hS.2 a ha).elim) hV hW
      · rw [not_nonempty_iff] at hne
        exact varietyJoin_entails_of_relabel 0 isEmptyElim Fin.elim0
          (relabel_relabel_id_of' t₁ fun a _ ↦ isEmptyElim a)
          (relabel_relabel_id_of' t₂ fun a _ ↦ isEmptyElim a) hV hW

/-- The model class of `varietyJoin V W` is the variety generated by `V.modelClass ∪
W.modelClass`. -/
theorem varietyJoin_modelClass_eq_classHSP {L : Language.{u, v}} [L.IsAlgebraic]
    (V W : L.Variety) :
    (varietyJoin V W).modelClass.{u, v, max u w} =
      classHSP (Variety.modelClass.{u, v, max u w} V ∪
        Variety.modelClass.{u, v, max u w} W) := by
  have heq : (varietyJoin V W).equations =
      finEquationalTheory (Variety.modelClass.{u, v, max u w} V ∪
        Variety.modelClass.{u, v, max u w} W) := by
    ext ⟨n, s, t⟩
    rw [mem_varietyJoin_equations_iff, finEquationalTheory_union, Set.mem_inter_iff,
      mem_finEquationalTheory_iff, mem_finEquationalTheory_iff,
      Variety.entails_fin_iff_forall_models.{u, v, w},
      Variety.entails_fin_iff_forall_models.{u, v, w}]
    simp only [Variety.mem_modelClass_iff]
    exact ⟨fun ⟨hV, hW⟩ ↦ ⟨fun A h ↦ hV A h, fun A h ↦ hW A h⟩,
      fun ⟨hV, hW⟩ ↦ ⟨fun M _ h ↦ hV (Bundled.of M) h, fun M _ h ↦ hW (Bundled.of M) h⟩⟩
  rw [Variety.modelClass_def, heq, modelsFinEquations_finEquationalTheory_eq_classHSP]

/-- Any direct product `A × B` with `A ∈ V.modelClass` and `B ∈ W.modelClass` lies in the
Mal'tsev product `V ∘ W`. -/
theorem prod_mem_maltsevProduct {L : Language.{u, v}} {V W : L.Variety}
    {A B : Bundled.{w} L.Structure}
    (hA : A ∈ Variety.modelClass.{u, v, w} V) (hB : B ∈ Variety.modelClass.{u, v, w} W) :
    Bundled.of (c := L.Structure) (A × B) ∈ Variety.maltsevProduct.{u, v, w} V W := by
  rw [Variety.mem_maltsevProduct_iff_exists_congruence]
  let θ : L.Congruence (A × B) := Congruence.ker (Hom.snd L A B)
  refine ⟨θ, Variety.Models.of_injective (Congruence.kerLift (Hom.snd L A B))
      (Congruence.kerLift_injective _) (Variety.mem_modelClass_iff.mp hB), fun p hsub ↦ ?_⟩
  let φ : hsub.substructure →[L] A := (Hom.fst L A B).comp hsub.substructure.subtype.toHom
  have hmem : ∀ x : hsub.substructure, θ x.1 p := fun x ↦ Congruence.mem_equivClass_iff.mp
    (by simpa only [← SetLike.mem_coe, IsSubuniverse.coe_substructure] using x.2)
  exact Variety.Models.of_injective φ (fun x y hxy ↦ Subtype.ext (Prod.ext hxy
    (((Congruence.ker_rel _).mp (hmem x)).trans ((Congruence.ker_rel _).mp (hmem y)).symm)))
    (Variety.mem_modelClass_iff.mp hA)

private lemma indep_realize_pair {L : Language.{u, v}} {V W : L.Variety}
    {f : L.Term (Fin 2)} {C : Type w} [L.Structure C] (hC : (varietyJoin V W).Models C)
    {α : Type u'} (a b rhs : L.Term α) (v : α → C)
    (hV : V.Entails (f.subst ![a, b]) rhs) (hW : W.Entails (f.subst ![a, b]) rhs) :
    f.realize ![a.realize v, b.realize v] = rhs.realize v := by
  have hsat := satisfiesEquation_iff.mp
    ((varietyJoin_entails_iff.mpr ⟨hV, hW⟩).satisfiesEquation hC) v
  rw [Term.realize_subst] at hsat
  convert hsat using 2; funext i; fin_cases i <;> rfl

private lemma indep_realize_idem {L : Language.{u, v}} {V W : L.Variety}
    {f : L.Term (Fin 2)} (hfV : V.Entails f (Term.var 0)) (hfW : W.Entails f (Term.var 1))
    {C : Type w} [L.Structure C] (hC : (varietyJoin V W).Models C) (x : C) :
    f.realize ![x, x] = x :=
  indep_realize_pair hC (Term.var (0 : Fin 1)) (Term.var 0) (Term.var 0) (fun _ ↦ x)
    (hfV.subst ![Term.var 0, Term.var 0]) (hfW.subst ![Term.var 0, Term.var 0])

private lemma indep_realize_assoc_right {L : Language.{u, v}} {V W : L.Variety}
    {f : L.Term (Fin 2)} (hfV : V.Entails f (Term.var 0)) (hfW : W.Entails f (Term.var 1))
    {C : Type w} [L.Structure C] (hC : (varietyJoin V W).Models C) (x y z : C) :
    f.realize ![x, f.realize ![y, z] ] = f.realize ![x, z] := by
  let s : L.Term (Fin 3) := f.subst ![Term.var 1, Term.var 2]
  have hsat := indep_realize_pair hC (Term.var 0) s (f.subst ![Term.var 0, Term.var 2]) ![x, y, z]
    ((hfV.subst ![Term.var 0, s]).trans (hfV.subst ![Term.var 0, Term.var 2]).symm)
    (((hfW.subst ![Term.var 0, s]).trans (hfW.subst ![Term.var 1, Term.var 2])).trans
      (hfW.subst ![Term.var 0, Term.var 2]).symm)
  rw [Term.realize_subst, Term.realize_subst] at hsat
  refine Eq.trans ?_ (hsat.trans ?_)
  · exact congrArg (f.realize ·) (funext fun i ↦ by
      fin_cases i <;>
        [rfl; exact congrArg (f.realize ·) (funext fun j ↦ by fin_cases j <;> rfl)])
  · exact congrArg (f.realize ·) (funext fun i ↦ by fin_cases i <;> rfl)

private lemma indep_realize_assoc_left {L : Language.{u, v}} {V W : L.Variety}
    {f : L.Term (Fin 2)} (hfV : V.Entails f (Term.var 0)) (hfW : W.Entails f (Term.var 1))
    {C : Type w} [L.Structure C] (hC : (varietyJoin V W).Models C) (x y z : C) :
    f.realize ![f.realize ![x, y], z] = f.realize ![x, z] := by
  let s : L.Term (Fin 3) := f.subst ![Term.var 0, Term.var 1]
  have hsat := indep_realize_pair hC s (Term.var 2) (f.subst ![Term.var 0, Term.var 2]) ![x, y, z]
    (((hfV.subst ![s, Term.var 2]).trans (hfV.subst ![Term.var 0, Term.var 1])).trans
      (hfV.subst ![Term.var 0, Term.var 2]).symm)
    ((hfW.subst ![s, Term.var 2]).trans (hfW.subst ![Term.var 0, Term.var 2]).symm)
  rw [Term.realize_subst, Term.realize_subst] at hsat
  refine Eq.trans ?_ (hsat.trans ?_)
  · exact congrArg (f.realize ·) (funext fun i ↦ by
      fin_cases i <;>
        [exact congrArg (f.realize ·) (funext fun j ↦ by fin_cases j <;> rfl); rfl])
  · exact congrArg (f.realize ·) (funext fun i ↦ by fin_cases i <;> rfl)

private lemma indep_realize_funMap {L : Language.{u, v}} {V W : L.Variety}
    {f : L.Term (Fin 2)} (hfV : V.Entails f (Term.var 0)) (hfW : W.Entails f (Term.var 1))
    {C : Type w} [L.Structure C] (hC : (varietyJoin V W).Models C)
    {n : ℕ} (ω : L.Functions n) (x y : Fin n → C) :
    f.realize ![Structure.funMap ω x, Structure.funMap ω y] =
      Structure.funMap ω (fun i ↦ f.realize ![x i, y i]) := by
  let t₁ : L.Term (Fin n ⊕ Fin n) := Term.func ω fun i ↦ Term.var (Sum.inl i)
  let t₂ : L.Term (Fin n ⊕ Fin n) := Term.func ω fun i ↦ Term.var (Sum.inr i)
  let rhs : L.Term (Fin n ⊕ Fin n) :=
    Term.func ω fun i ↦ f.subst ![Term.var (Sum.inl i), Term.var (Sum.inr i)]
  have hsat := indep_realize_pair hC t₁ t₂ rhs (Sum.elim x y)
    ((hfV.subst ![t₁, t₂]).trans (Variety.Entails.func ω fun i ↦
      (hfV.subst ![Term.var (Sum.inl i), Term.var (Sum.inr i)]).symm))
    ((hfW.subst ![t₁, t₂]).trans (Variety.Entails.func ω fun i ↦
      (hfW.subst ![Term.var (Sum.inl i), Term.var (Sum.inr i)]).symm))
  dsimp only [t₁, t₂, rhs] at hsat
  rw [Term.realize_func, Term.realize_func, Term.realize_func] at hsat
  refine Eq.trans (congrArg (f.realize ·) (funext fun j ↦ by fin_cases j <;> rfl))
    (hsat.trans (congrArg (Structure.funMap ω) (funext fun i ↦ ?_)))
  rw [Term.realize_subst]; exact congrArg (f.realize ·) (funext fun j ↦ by fin_cases j <;> rfl)

private def indepCong {L : Language.{u, v}} {V W : L.Variety}
    {f : L.Term (Fin 2)} (hfV : V.Entails f (Term.var 0)) (hfW : W.Entails f (Term.var 1))
    {C : Type w} [L.Structure C] (hC : (varietyJoin V W).Models C) (k : Fin 2) :
    L.Congruence C where
  r x y := f.realize ![x, y] = ![x, y] k
  iseqv :=
    { refl := fun x ↦ by rw [indep_realize_idem hfV hfW hC]; fin_cases k <;> rfl
      symm := fun {x y} hxy ↦ by
        fin_cases k
        · change f.realize ![x, y] = x at hxy; change f.realize ![y, x] = y
          rw [← hxy, indep_realize_assoc_right hfV hfW hC, indep_realize_idem hfV hfW hC]
        · change f.realize ![x, y] = y at hxy; change f.realize ![y, x] = x
          rw [← hxy, indep_realize_assoc_left hfV hfW hC, indep_realize_idem hfV hfW hC]
      trans := fun {x y z} hxy hyz ↦ by
        fin_cases k
        · change f.realize ![x, y] = x at hxy; change f.realize ![y, z] = y at hyz
          change f.realize ![x, z] = x
          rw [← indep_realize_assoc_right hfV hfW hC x y z, hyz, hxy]
        · change f.realize ![x, y] = y at hxy; change f.realize ![y, z] = z at hyz
          change f.realize ![x, z] = z
          rw [← indep_realize_assoc_left hfV hfW hC x y z, hxy, hyz] }
  fun_equiv' := fun {n} ω {x y} hxy ↦ by
    rw [indep_realize_funMap hfV hfW hC]
    fin_cases k <;> exact congrArg (Structure.funMap ω) (funext fun i ↦ hxy i)

private lemma indepCong_models_pair {L : Language.{u, v}} {V W : L.Variety}
    {f : L.Term (Fin 2)} (hfV : V.Entails f (Term.var 0)) (hfW : W.Entails f (Term.var 1))
    {C : Type w} [L.Structure C] (hC : (varietyJoin V W).Models C) :
    V.Models (indepCong hfV hfW hC 1).Quotient ∧ W.Models (indepCong hfV hfW hC 0).Quotient := by
  have hmod (k : Fin 2) (U : L.Variety)
      (hU : ∀ {m : ℕ} (u v : L.Term (Fin m)), (⟨m, u, v⟩ : L.FinEquation) ∈ U.equations →
        V.Entails (f.subst ![u, v]) (![u, v] k) ∧ W.Entails (f.subst ![u, v]) (![u, v] k)) :
      U.Models (indepCong hfV hfW hC k).Quotient := by
    intro ⟨m, u, v⟩ he q; dsimp only
    let θ := indepCong hfV hfW hC k
    let val : Fin m → C := fun i ↦ Quotient.out (q i)
    rw [show q = θ.quotMk ∘ val from funext fun i ↦ (Quotient.out_eq (q i)).symm,
      HomClass.realize_term θ.quotMk, HomClass.realize_term θ.quotMk, θ.quotMk_eq_iff]
    have ⟨h1, h2⟩ := hU u v he
    have hreal := indep_realize_pair hC u v (![u, v] k) val h1 h2
    fin_cases k <;> exact hreal
  exact ⟨hmod 1 V fun u v he ↦
      ⟨(hfV.subst ![u, v]).trans (Variety.entails_of_mem he), hfW.subst ![u, v]⟩,
    hmod 0 W fun u v he ↦
      ⟨hfV.subst ![u, v], (hfW.subst ![u, v]).trans (Variety.entails_of_mem he).symm⟩⟩

/-- Every structure in `(varietyJoin V W).modelClass` for independent varieties `V, W` over an
algebraic language decomposes as a direct product `A × B` with `A ∈ V.modelClass` and
`B ∈ W.modelClass` (`Maltsev_II.tex:506–511`). (The paper's nullary-free assumption is not
needed here and is omitted, strictly generalizing the statement.) -/
theorem exists_equiv_prod_of_mem_varietyJoin {L : Language.{u, v}} [L.IsAlgebraic]
    {V W : L.Variety} (hInd : IsIndependent V W)
    {C : Bundled.{w} L.Structure} (hC : C ∈ (varietyJoin V W).modelClass.{u, v, w}) :
    ∃ (A : Bundled.{w} L.Structure), A ∈ Variety.modelClass.{u, v, w} V ∧
      ∃ (B : Bundled.{w} L.Structure), B ∈ Variety.modelClass.{u, v, w} W ∧
        Nonempty (C ≃[L] (A × B)) := by
  obtain ⟨f, hfV, hfW⟩ := hInd
  have hCm : (varietyJoin V W).Models C := Variety.mem_modelClass_iff.mp hC
  let θV := indepCong hfV hfW hCm 1
  let θW := indepCong hfV hfW hCm 0
  let A : Bundled.{w} L.Structure := Bundled.of (c := L.Structure) θV.Quotient
  let B : Bundled.{w} L.Structure := Bundled.of (c := L.Structure) θW.Quotient
  let φ : C →[L] A × B := θV.quotMk.prod θW.quotMk
  have hbij : Function.Bijective φ := by
    refine ⟨fun x y hxy ↦ ?_, fun ⟨q₁, q₂⟩ ↦ ?_⟩
    · have h1 : f.realize ![x, y] = y := θV.quotMk_eq_iff.mp (congrArg Prod.fst hxy)
      have h2 : f.realize ![x, y] = x := θW.quotMk_eq_iff.mp (congrArg Prod.snd hxy)
      exact h2.symm.trans h1
    · obtain ⟨a, rfl⟩ := θV.quotMk_surjective q₁
      obtain ⟨b, rfl⟩ := θW.quotMk_surjective q₂
      refine ⟨f.realize ![a, b], Prod.ext ?_ ?_⟩
      · dsimp only [φ, Hom.prod_apply]; rw [θV.quotMk_eq_iff]
        change f.realize ![f.realize ![a, b], a] = a
        rw [indep_realize_assoc_left hfV hfW hCm a b a, indep_realize_idem hfV hfW hCm a]
      · dsimp only [φ, Hom.prod_apply]; rw [θW.quotMk_eq_iff]
        exact indep_realize_assoc_left hfV hfW hCm a b b
  have ⟨hV, hW⟩ := indepCong_models_pair hfV hfW hCm
  exact ⟨A, Variety.mem_modelClass_iff.mpr hV, B, Variety.mem_modelClass_iff.mpr hW,
    ⟨⟨_root_.Equiv.ofBijective φ hbij, fun fn x ↦ φ.map_fun fn x, fun r _ ↦ isEmptyElim r⟩⟩⟩

/-- For independent varieties `V, W`, the join `(varietyJoin V W).modelClass` is contained in
the Mal'tsev product `V ∘ W` (`Maltsev_II.tex:506–511`). -/
theorem varietyJoin_modelClass_subset_maltsevProduct {L : Language.{u, v}}
    {V W : L.Variety} (hInd : IsIndependent V W) :
    (varietyJoin V W).modelClass.{u, v, w} ⊆ Variety.maltsevProduct.{u, v, w} V W := by
  intro C hC
  obtain ⟨f, hfV, hfW⟩ := hInd
  have hCm : (varietyJoin V W).Models C := Variety.mem_modelClass_iff.mp hC
  let θV := indepCong hfV hfW hCm 1
  let θW := indepCong hfV hfW hCm 0
  have ⟨hV, hW⟩ := indepCong_models_pair hfV hfW hCm
  rw [Variety.mem_maltsevProduct_iff_exists_congruence]
  refine ⟨θW, hW, fun c hsub ↦ ?_⟩
  let φ : hsub.substructure →[L] θV.Quotient := θV.quotMk.comp hsub.substructure.subtype.toHom
  have hmem : ∀ x : hsub.substructure, θW x.1 c := fun x ↦ Congruence.mem_equivClass_iff.mp
    (by simpa only [← SetLike.mem_coe, IsSubuniverse.coe_substructure] using x.2)
  exact Variety.Models.of_injective φ (fun x y hxy ↦ Subtype.ext <|
    (θW.trans (hmem x) (θW.symm (hmem y))).symm.trans (θV.quotMk_eq_iff.mp hxy)) hV

end IndependentVarieties

/-! ### Example `LZ ∘ RZ` and `LZ ∨ RZ` -/

section ExampleLZRZ

/-- The variety $\mathcal{LZ}$ of left-zero bands (`Maltsev_II.tex:509`), defined by `x * y = x`. -/
def lzVariety : binLanguage.Variety :=
  ⟨{⟨2, binMulTerm (Term.var 0) (Term.var 1), Term.var 0⟩}⟩

/-- Definitional equality for `lzVariety`. -/
theorem lzVariety_def :
    lzVariety = ⟨{⟨2, binMulTerm (Term.var 0) (Term.var 1), Term.var 0⟩}⟩ := by rfl

/-- Membership characterization for the defining equations of `lzVariety`. -/
@[simp, grind =] theorem mem_lzVariety_equations_iff {e : binLanguage.FinEquation} :
    e ∈ lzVariety.equations ↔ e = ⟨2, binMulTerm (Term.var 0) (Term.var 1), Term.var 0⟩ :=
  Iff.rfl

/-- The variety $\mathcal{RZ}$ of right-zero bands (`Maltsev_II.tex:509`), defined by
`x * y = y`. -/
def rzVariety : binLanguage.Variety :=
  ⟨{⟨2, binMulTerm (Term.var 0) (Term.var 1), Term.var 1⟩}⟩

/-- Definitional equality for `rzVariety`. -/
theorem rzVariety_def :
    rzVariety = ⟨{⟨2, binMulTerm (Term.var 0) (Term.var 1), Term.var 1⟩}⟩ := by rfl

/-- Membership characterization for the defining equations of `rzVariety`. -/
@[simp, grind =] theorem mem_rzVariety_equations_iff {e : binLanguage.FinEquation} :
    e ∈ rzVariety.equations ↔ e = ⟨2, binMulTerm (Term.var 0) (Term.var 1), Term.var 1⟩ :=
  Iff.rfl

private lemma projVariety_entails_var (V : binLanguage.Variety) (k : Fin 2)
    (leaf : ∀ {α : Type u'}, binLanguage.Term α → α)
    (hvar : ∀ {α : Type u'} (a : α), leaf (Term.var a) = a)
    (hbin : ∀ {α : Type u'} (t₀ t₁ : binLanguage.Term α),
      leaf (binMulTerm t₀ t₁) = leaf (![t₀, t₁] k))
    (hmem : (⟨2, binMulTerm (Term.var 0) (Term.var 1), Term.var k⟩ :
      binLanguage.FinEquation) ∈ V.equations)
    {α : Type u'} (t : binLanguage.Term α) : V.Entails t (Term.var (leaf t)) := by
  induction t with
  | var a => rw [hvar]; exact Variety.Entails.refl _ _
  | @func n f ts ih =>
      match n, f with
      | 2, PUnit.unit =>
          rw [show Term.func (PUnit.unit : binLanguage.Functions 2) ts =
              binMulTerm (ts 0) (ts 1) from
            congrArg (Term.func binOp) (funext fun i ↦ by fin_cases i <;> rfl), hbin]
          have hsub := (Variety.entails_of_mem hmem).subst ![ts 0, ts 1]
          rw [binMulTerm_subst'] at hsub
          fin_cases k <;> [exact hsub.trans (ih 0); exact hsub.trans (ih 1)]

private lemma projVariety_entails_iff (V : binLanguage.Variety) (k : Fin 2)
    (leaf : ∀ {α : Type u'}, binLanguage.Term α → α)
    (hvar : ∀ {α : Type u'} (a : α), leaf (Term.var a) = a)
    (hbin : ∀ {α : Type u'} (t₀ t₁ : binLanguage.Term α),
      leaf (binMulTerm t₀ t₁) = leaf (![t₀, t₁] k))
    (heqs : ∀ e : binLanguage.FinEquation,
      e ∈ V.equations ↔ e = ⟨2, binMulTerm (Term.var 0) (Term.var 1), Term.var k⟩)
    {α : Type u'} {p q : binLanguage.Term α} : V.Entails p q ↔ leaf p = leaf q := by
  refine ⟨fun h ↦ ?_, fun h ↦ (projVariety_entails_var V k leaf hvar hbin ((heqs _).mpr rfl)
      p).trans (h ▸ (projVariety_entails_var V k leaf hvar hbin ((heqs _).mpr rfl) q).symm)⟩
  rw [Variety.entails_iff] at h
  induction h with
  | of_mem he _ =>
      rw [heqs] at he; rcases unpack_finEquation he with ⟨rfl, hs, ht⟩
      cases eq_of_heq hs; cases eq_of_heq ht
      rw [binMulTerm_subst', hbin]; fin_cases k <;> rfl
  | refl _ => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2
  | @func n f ts₁ ts₂ _ ih =>
      rcases n with _ | _ | _ | _ <;> first | exact Empty.elim f | cases f
      have hf (ts : Fin 2 → binLanguage.Term α) :
          Term.func binOp ts = binMulTerm (ts 0) (ts 1) :=
        congrArg (Term.func binOp) (funext fun i ↦ by fin_cases i <;> rfl)
      change leaf (Term.func binOp ts₁) = leaf (Term.func binOp ts₂)
      rw [hf, hf, hbin, hbin]; fin_cases k <;> [exact ih 0; exact ih 1]

/-- Syntactic characterization of identities entailed by `lzVariety`: `p ≈ q` holds in
`lzVariety` iff `leftLeaf p = leftLeaf q`. -/
theorem lzVariety_entails_iff {α : Type u'} {p q : binLanguage.Term α} :
    lzVariety.Entails p q ↔ leftLeaf p = leftLeaf q :=
  projVariety_entails_iff lzVariety 0 (fun t ↦ leftLeaf t) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ ↦ mem_lzVariety_equations_iff)

/-- Syntactic characterization of identities entailed by `rzVariety`: `p ≈ q` holds in
`rzVariety` iff `rightLeaf p = rightLeaf q`. -/
theorem rzVariety_entails_iff {α : Type u'} {p q : binLanguage.Term α} :
    rzVariety.Entails p q ↔ rightLeaf p = rightLeaf q :=
  projVariety_entails_iff rzVariety 1 (fun t ↦ rightLeaf t) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ ↦ mem_rzVariety_equations_iff)

/-- Syntactic characterization of identities entailed by `varietyJoin lzVariety rzVariety`:
`p ≈ q` holds iff `leftLeaf p = leftLeaf q` and `rightLeaf p = rightLeaf q`. -/
theorem varietyJoin_lzVariety_rzVariety_entails_iff {α : Type u'} {p q : binLanguage.Term α} :
    (varietyJoin lzVariety rzVariety).Entails p q ↔
      leftLeaf p = leftLeaf q ∧ rightLeaf p = rightLeaf q := by
  rw [varietyJoin_entails_iff, lzVariety_entails_iff, rzVariety_entails_iff]

/-- `lzVariety` is nontrivial, witnessed by the 2-element left-zero semigroup on `Fin 2`. -/
theorem lzVariety_isNontrivial : lzVariety.IsNontrivial := by
  let _inst : binLanguage.Structure (Fin 2) :=
    { funMap := fun {n} f x ↦ match n, f with | 2, _ => x 0, RelMap := fun _ _ ↦ False }
  refine Variety.isNontrivial_of_model (M := Fin 2) fun e he ↦ ?_
  rw [mem_lzVariety_equations_iff] at he; rcases he with rfl; intro _; rfl

/-- `rzVariety` is an idempotent variety. -/
theorem rzVariety_isIdempotent : rzVariety.IsIdempotent := by
  rw [Variety.isIdempotent_iff]; intro n f
  rcases n with _ | _ | _ | _ <;> first | exact Empty.elim f | cases f
  exact rzVariety_entails_iff.mpr rfl

/-- `lzVariety` and `rzVariety` are independent, witnessed by `x * y`. -/
theorem isIndependent_lzVariety_rzVariety : IsIndependent lzVariety rzVariety :=
  ⟨binMulTerm (Term.var 0) (Term.var 1),
    lzVariety_entails_iff.mpr rfl, rzVariety_entails_iff.mpr rfl⟩

/-- The Mal'tsev product `lzVariety ∘ rzVariety` is an equational variety (`Maltsev_II.tex:509`). -/
theorem lzVariety_maltsevProduct_rzVariety_isEquationalVariety :
    IsEquationalVariety (Variety.maltsevProduct.{0, 0, w} lzVariety rzVariety) :=
  maltsevProduct_isEquationalVariety_of_independent lzVariety_isNontrivial
    (isTermIdempotentVariety_of_isIdempotent rzVariety_isIdempotent)
    isIndependent_lzVariety_rzVariety

/-- The join `lzVariety ∨ rzVariety` is contained in the Mal'tsev product
`lzVariety ∘ rzVariety` (`Maltsev_II.tex:507–511`). -/
theorem varietyJoin_lzVariety_rzVariety_modelClass_subset_maltsevProduct :
    (varietyJoin lzVariety rzVariety).modelClass.{0, 0, w} ⊆
      Variety.maltsevProduct.{0, 0, w} lzVariety rzVariety :=
  varietyJoin_modelClass_subset_maltsevProduct isIndependent_lzVariety_rzVariety

/-- Syntactic characterization of identities entailed by rectangular bands `rbVariety`: `p ≈ q`
holds in `rbVariety` iff `leftLeaf p = leftLeaf q` and `rightLeaf p = rightLeaf q`. -/
theorem rbVariety_entails_iff {α : Type u'} {p q : binLanguage.Term α} :
    rbVariety.Entails p q ↔ leftLeaf p = leftLeaf q ∧ rightLeaf p = rightLeaf q := by
  have hsub : rsVariety.equations ⊆ rbVariety.equations := fun _ he ↦
    mem_rbVariety_equations_iff.mpr (Or.inr he)
  have hIdem : rbVariety.Entails (binMulTerm (Term.var (0 : Fin 1)) (Term.var 0))
      (Term.var 0) :=
    Variety.entails_of_mem (mem_rbVariety_equations_iff.mpr (Or.inl rfl))
  refine ⟨fun h ↦ ?_, fun ⟨hl, hr⟩ ↦ ?_⟩
  · rw [Variety.entails_iff] at h
    induction h with
    | of_mem he σ =>
        rw [mem_rbVariety_equations_iff] at he
        rcases he with heq | hrs
        · rcases unpack_finEquation heq with ⟨rfl, hs, ht⟩
          cases eq_of_heq hs; cases eq_of_heq ht
          simp only [binMulTerm_subst', leftLeaf_binMul, rightLeaf_binMul, and_self]
        · have hrs' := rsVariety_entails_iff.mp ((Variety.entails_of_mem hrs).subst σ)
          rcases hrs' with hEq | ⟨_, _, hl, hr⟩
          · exact ⟨congrArg leftLeaf hEq, congrArg rightLeaf hEq⟩
          · exact ⟨hl, hr⟩
    | refl _ => exact ⟨rfl, rfl⟩
    | symm _ ih => exact ⟨ih.1.symm, ih.2.symm⟩
    | trans _ _ ih1 ih2 => exact ⟨ih1.1.trans ih2.1, ih1.2.trans ih2.2⟩
    | @func n f ts₁ ts₂ _ ih =>
        rcases n with _ | _ | _ | _ <;> first | exact Empty.elim f | cases f
        have hf (ts : Fin 2 → binLanguage.Term α) :
            Term.func binOp ts = binMulTerm (ts 0) (ts 1) :=
          congrArg (Term.func binOp) (funext fun i ↦ by fin_cases i <;> rfl)
        change leftLeaf (Term.func binOp ts₁) = leftLeaf (Term.func binOp ts₂) ∧
          rightLeaf (Term.func binOp ts₁) = rightLeaf (Term.func binOp ts₂)
        rw [hf, hf, leftLeaf_binMul, leftLeaf_binMul, rightLeaf_binMul, rightLeaf_binMul]
        exact ⟨(ih 0).1, (ih 1).2⟩
  · have hnorm : ∀ t : binLanguage.Term α,
        rbVariety.Entails t (binMulTerm (Term.var (leftLeaf t)) (Term.var (rightLeaf t))) := by
      intro t
      cases ht : isVarTerm t with
      | true =>
          cases t with
          | var a =>
              simpa [binMulTerm_subst', leftLeaf_var, rightLeaf_var] using
                (hIdem.symm.subst (fun _ : Fin 1 ↦ Term.var a))
          | func _ _ => simp at ht
      | false =>
          have hrt : rsVariety.Entails t
              (binMulTerm (Term.var (leftLeaf t)) (Term.var (rightLeaf t))) :=
            rsVariety_entails_iff.mpr (Or.inr ⟨ht, rfl, rfl, rfl⟩)
          exact Variety.entails_iff.mpr ((Variety.entails_iff.mp hrt).mono hsub)
    have h1 := hnorm p
    have h2 := hnorm q
    rw [hl, hr] at h1
    exact h1.trans h2.symm

/-- The join `lzVariety ∨ rzVariety` coincides with the variety `rbVariety` of rectangular bands
(`Maltsev_II.tex:510–511`). -/
theorem varietyJoin_lzVariety_rzVariety_modelClass_eq_rbVariety :
    (varietyJoin lzVariety rzVariety).modelClass.{0, 0, w} = rbVariety.modelClass.{0, 0, w} := by
  ext A
  rw [Variety.mem_modelClass_iff, Variety.mem_modelClass_iff]
  refine ⟨fun hJ e he ↦ ?_, fun hRB e he ↦ ?_⟩
  · have hent : (varietyJoin lzVariety rzVariety).Entails e.2.1 e.2.2 :=
      varietyJoin_lzVariety_rzVariety_entails_iff.mpr
        (rbVariety_entails_iff.mp (Variety.entails_of_mem he))
    exact hent.satisfiesEquation hJ
  · have hent : rbVariety.Entails e.2.1 e.2.2 :=
      rbVariety_entails_iff.mpr
        (varietyJoin_lzVariety_rzVariety_entails_iff.mp (Variety.entails_of_mem he))
    exact hent.satisfiesEquation hRB

/-- The variety `rbVariety` of rectangular bands is contained in `lzVariety ∘ rzVariety`
(`Maltsev_II.tex:509–511`). -/
theorem rbVariety_modelClass_subset_maltsevProduct :
    rbVariety.modelClass.{0, 0, w} ⊆
      Variety.maltsevProduct.{0, 0, w} lzVariety rzVariety := by
  rw [← varietyJoin_lzVariety_rzVariety_modelClass_eq_rbVariety]
  exact varietyJoin_lzVariety_rzVariety_modelClass_subset_maltsevProduct

end ExampleLZRZ

/-! ### Corollary `C:Maltermidem`, Theorem `T:BM`, and Example `G ∘ L` -/

section CongruencePermutableAndGroupLattice

/-- **Corollary `C:Maltermidem`** (`Maltsev_II.tex:515–518`): if `V` is congruence permutable
and `W` is idempotent over an algebraic language with no nullary function symbols, then `V ∘ W`
is an equational variety. -/
theorem maltsevProduct_isEquationalVariety_of_isCongruencePermutable
    {L : Language.{u, v}} [L.IsAlgebraic] [IsEmpty (L.Functions 0)]
    {V W : L.Variety}
    (hVperm : IsCongruencePermutableClass (Variety.modelClass.{u, v, max u w} V))
    (hWid : W.IsIdempotent) :
    IsEquationalVariety (Variety.maltsevProduct.{u, v, max u w} V W) := by
  obtain ⟨p, hp⟩ := (Variety.isEquationalVariety_modelClass.{u, v, max u w}
    V).isCongruencePermutableClass_iff.mp hVperm
  have hreal : ∀ {M : Type (max u w)} [L.Structure M], V.Models M →
      ∀ x y : M, p.realize ![x, x, y] = y ∧ p.realize ![x, y, y] = x := fun {M} _ hM ↦
    isMaltsevTermOn_iff.mp (isMaltsevTerm_iff.mp hp (Bundled.of (c := L.Structure) M)
      (Variety.mem_modelClass_iff.mpr hM))
  have hent (i j k r : ℕ)
      (h : ∀ {M : Type (max u w)} [L.Structure M], V.Models M →
        ∀ val : ℕ → M, p.realize ![val i, val j, val k] = val r) :
      V.Entails (p.subst ![Term.var i, Term.var j, Term.var k]) (Term.var r) := by
    rw [Variety.entails_iff_forall_models.{u, v, w, 0}]; intro M _ hM val
    rw [Term.realize_subst, show (fun t : Fin 3 ↦
        (![Term.var i, Term.var j, Term.var k] t).realize val) =
        ![val i, val j, val k] by funext t; fin_cases t <;> rfl]
    exact h hM val
  exact maltsevProduct_isEquationalVariety_of_isIdempotent hWid p p
    (hent 0 1 1 0 fun hM v ↦ (hreal hM (v 0) (v 1)).2)
    (hent 0 0 1 1 fun hM v ↦ (hreal hM (v 0) (v 1)).1) (Variety.Entails.refl W _)

/-- **Theorem `T:BM`** (`Maltsev_II.tex:165–167`, Bergman–McKenzie): if `V` is a subvariety of
a congruence-permutable variety `U` and `W` is idempotent over an algebraic language without
nullary function symbols, then `V ∘ W` is an equational variety. (The redundant hypotheses
`V.IsIdempotent` and `W.modelClass ⊆ U.modelClass` from the paper statement are omitted,
strictly generalizing `T:BM`.) -/
theorem maltsevProduct_isEquationalVariety_of_subvariety_permutable
    {L : Language.{u, v}} [L.IsAlgebraic] [IsEmpty (L.Functions 0)]
    {V U W : L.Variety}
    (hUperm : IsCongruencePermutableClass (Variety.modelClass.{u, v, max u w} U))
    (hVU : Variety.modelClass.{u, v, max u w} V ⊆ Variety.modelClass.{u, v, max u w} U)
    (hWid : W.IsIdempotent) :
    IsEquationalVariety (Variety.maltsevProduct.{u, v, max u w} V W) :=
  maltsevProduct_isEquationalVariety_of_isCongruencePermutable
    (isCongruencePermutableClass_iff.mpr fun A hA ↦
      (isCongruencePermutableClass_iff.mp hUperm) A (hVU hA)) hWid

/-- Arity-indexed signature `(⁻¹, +, *)` without nullary constants for groups and lattices
(`Maltsev_II.tex:524`). -/
inductive GrpLatOp : ℕ → Type
  | inv : GrpLatOp 1 | add : GrpLatOp 2 | mul : GrpLatOp 2

/-- Algebraic language `grpLatLanguage` with unary `inv` and binary `add`, `mul`. -/
@[expose] def grpLatLanguage : Language.{0, 0} := ⟨GrpLatOp, fun _ ↦ Empty⟩
/-- Definitional equality for `grpLatLanguage`. -/
theorem grpLatLanguage_def : grpLatLanguage = ⟨GrpLatOp, fun _ ↦ Empty⟩ := rfl
instance instIsAlgebraicGrpLatLanguage : grpLatLanguage.IsAlgebraic :=
  fun _ ↦ inferInstanceAs (IsEmpty Empty)
instance instIsEmptyGrpLatZero : IsEmpty (grpLatLanguage.Functions 0) := ⟨fun f ↦ nomatch f⟩

/-- Syntactic unary term `t⁻¹` in `grpLatLanguage`. -/
@[expose] def grpLatInvTerm {α : Type u'} (t : grpLatLanguage.Term α) : grpLatLanguage.Term α :=
  Term.func GrpLatOp.inv ![t]
/-- Syntactic binary term `t₁ + t₂` in `grpLatLanguage`. -/
@[expose] def grpLatAddTerm {α : Type u'} (t₁ t₂ : grpLatLanguage.Term α) :
    grpLatLanguage.Term α := Term.func GrpLatOp.add ![t₁, t₂]
/-- Syntactic binary term `t₁ * t₂` in `grpLatLanguage`. -/
@[expose] def grpLatMulTerm {α : Type u'} (t₁ t₂ : grpLatLanguage.Term α) :
    grpLatLanguage.Term α := Term.func GrpLatOp.mul ![t₁, t₂]
/-- Definitional equality for `grpLatInvTerm`. -/
theorem grpLatInvTerm_def {α : Type u'} (t : grpLatLanguage.Term α) :
    grpLatInvTerm t = Term.func GrpLatOp.inv ![t] := rfl
/-- Definitional equality for `grpLatAddTerm`. -/
theorem grpLatAddTerm_def {α : Type u'} (t₁ t₂ : grpLatLanguage.Term α) :
    grpLatAddTerm t₁ t₂ = Term.func GrpLatOp.add ![t₁, t₂] := rfl
/-- Definitional equality for `grpLatMulTerm`. -/
theorem grpLatMulTerm_def {α : Type u'} (t₁ t₂ : grpLatLanguage.Term α) :
    grpLatMulTerm t₁ t₂ = Term.func GrpLatOp.mul ![t₁, t₂] := rfl

private lemma realize_grpLatInvTerm {M : Type w} [grpLatLanguage.Structure M]
    {α : Type*} (t : grpLatLanguage.Term α) (v : α → M) :
    (grpLatInvTerm t).realize v =
      Structure.funMap (L := grpLatLanguage) GrpLatOp.inv ![t.realize v] :=
  congrArg (Structure.funMap (L := grpLatLanguage) GrpLatOp.inv)
    (funext fun i ↦ by fin_cases i; rfl)

private lemma realize_grpLatMulTerm {M : Type w} [grpLatLanguage.Structure M]
    {α : Type*} (t₁ t₂ : grpLatLanguage.Term α) (v : α → M) :
    (grpLatMulTerm t₁ t₂).realize v =
      Structure.funMap (L := grpLatLanguage) GrpLatOp.mul ![t₁.realize v, t₂.realize v] :=
  congrArg (Structure.funMap (L := grpLatLanguage) GrpLatOp.mul)
    (funext fun i ↦ by fin_cases i <;> rfl)

/-- The variety $\mathcal{G}$ of groups viewed in signature `(⁻¹, +, *)`
(`Maltsev_II.tex:524`), where `+` coincides with `*`. -/
def grpExtVariety : grpLatLanguage.Variety :=
  ⟨{⟨3, grpLatMulTerm (grpLatMulTerm (Term.var 0) (Term.var 1)) (Term.var 2),
      grpLatMulTerm (Term.var 0) (grpLatMulTerm (Term.var 1) (Term.var 2))⟩,
    ⟨2, grpLatMulTerm (Term.var 0) (grpLatInvTerm (Term.var 0)),
      grpLatMulTerm (Term.var 1) (grpLatInvTerm (Term.var 1))⟩,
    ⟨1, grpLatMulTerm (grpLatInvTerm (Term.var 0)) (Term.var 0),
      grpLatMulTerm (Term.var 0) (grpLatInvTerm (Term.var 0))⟩,
    ⟨2, grpLatMulTerm (grpLatMulTerm (Term.var 0) (grpLatInvTerm (Term.var 0))) (Term.var 1),
      Term.var 1⟩,
    ⟨2, grpLatMulTerm (Term.var 1) (grpLatMulTerm (Term.var 0) (grpLatInvTerm (Term.var 0))),
      Term.var 1⟩,
    ⟨2, grpLatAddTerm (Term.var 0) (Term.var 1), grpLatMulTerm (Term.var 0) (Term.var 1)⟩}⟩

/-- Definitional equality for `grpExtVariety`. -/
theorem grpExtVariety_def : grpExtVariety =
    ⟨{⟨3, grpLatMulTerm (grpLatMulTerm (Term.var 0) (Term.var 1)) (Term.var 2),
        grpLatMulTerm (Term.var 0) (grpLatMulTerm (Term.var 1) (Term.var 2))⟩,
      ⟨2, grpLatMulTerm (Term.var 0) (grpLatInvTerm (Term.var 0)),
        grpLatMulTerm (Term.var 1) (grpLatInvTerm (Term.var 1))⟩,
      ⟨1, grpLatMulTerm (grpLatInvTerm (Term.var 0)) (Term.var 0),
        grpLatMulTerm (Term.var 0) (grpLatInvTerm (Term.var 0))⟩,
      ⟨2, grpLatMulTerm (grpLatMulTerm (Term.var 0) (grpLatInvTerm (Term.var 0))) (Term.var 1),
        Term.var 1⟩,
      ⟨2, grpLatMulTerm (Term.var 1) (grpLatMulTerm (Term.var 0) (grpLatInvTerm (Term.var 0))),
        Term.var 1⟩,
      ⟨2, grpLatAddTerm (Term.var 0) (Term.var 1),
        grpLatMulTerm (Term.var 0) (Term.var 1)⟩}⟩ := by rfl

/-- Membership characterization for the defining equations of `grpExtVariety`. -/
@[simp, grind =] theorem mem_grpExtVariety_equations_iff {e : grpLatLanguage.FinEquation} :
    e ∈ grpExtVariety.equations ↔
      e = ⟨3, grpLatMulTerm (grpLatMulTerm (Term.var 0) (Term.var 1)) (Term.var 2),
        grpLatMulTerm (Term.var 0) (grpLatMulTerm (Term.var 1) (Term.var 2))⟩ ∨
      e = ⟨2, grpLatMulTerm (Term.var 0) (grpLatInvTerm (Term.var 0)),
        grpLatMulTerm (Term.var 1) (grpLatInvTerm (Term.var 1))⟩ ∨
      e = ⟨1, grpLatMulTerm (grpLatInvTerm (Term.var 0)) (Term.var 0),
        grpLatMulTerm (Term.var 0) (grpLatInvTerm (Term.var 0))⟩ ∨
      e = ⟨2, grpLatMulTerm (grpLatMulTerm (Term.var 0) (grpLatInvTerm (Term.var 0))) (Term.var 1),
        Term.var 1⟩ ∨
      e = ⟨2, grpLatMulTerm (Term.var 1) (grpLatMulTerm (Term.var 0) (grpLatInvTerm (Term.var 0))),
        Term.var 1⟩ ∨
      e = ⟨2, grpLatAddTerm (Term.var 0) (Term.var 1),
        grpLatMulTerm (Term.var 0) (Term.var 1)⟩ := by rfl

/-- The variety $\mathcal{L}$ of lattices viewed in signature `(⁻¹, +, *)`
(`Maltsev_II.tex:524`), where `x⁻¹ = x`. -/
def latExtVariety : grpLatLanguage.Variety :=
  ⟨{⟨2, grpLatAddTerm (Term.var 0) (Term.var 1), grpLatAddTerm (Term.var 1) (Term.var 0)⟩,
    ⟨2, grpLatMulTerm (Term.var 0) (Term.var 1), grpLatMulTerm (Term.var 1) (Term.var 0)⟩,
    ⟨3, grpLatAddTerm (grpLatAddTerm (Term.var 0) (Term.var 1)) (Term.var 2),
      grpLatAddTerm (Term.var 0) (grpLatAddTerm (Term.var 1) (Term.var 2))⟩,
    ⟨3, grpLatMulTerm (grpLatMulTerm (Term.var 0) (Term.var 1)) (Term.var 2),
      grpLatMulTerm (Term.var 0) (grpLatMulTerm (Term.var 1) (Term.var 2))⟩,
    ⟨1, grpLatAddTerm (Term.var 0) (Term.var 0), Term.var 0⟩,
    ⟨1, grpLatMulTerm (Term.var 0) (Term.var 0), Term.var 0⟩,
    ⟨2, grpLatAddTerm (Term.var 0) (grpLatMulTerm (Term.var 0) (Term.var 1)), Term.var 0⟩,
    ⟨2, grpLatMulTerm (Term.var 0) (grpLatAddTerm (Term.var 0) (Term.var 1)), Term.var 0⟩,
    ⟨1, grpLatInvTerm (Term.var 0), Term.var 0⟩}⟩

/-- Definitional equality for `latExtVariety`. -/
theorem latExtVariety_def : latExtVariety =
    ⟨{⟨2, grpLatAddTerm (Term.var 0) (Term.var 1), grpLatAddTerm (Term.var 1) (Term.var 0)⟩,
      ⟨2, grpLatMulTerm (Term.var 0) (Term.var 1), grpLatMulTerm (Term.var 1) (Term.var 0)⟩,
      ⟨3, grpLatAddTerm (grpLatAddTerm (Term.var 0) (Term.var 1)) (Term.var 2),
        grpLatAddTerm (Term.var 0) (grpLatAddTerm (Term.var 1) (Term.var 2))⟩,
      ⟨3, grpLatMulTerm (grpLatMulTerm (Term.var 0) (Term.var 1)) (Term.var 2),
        grpLatMulTerm (Term.var 0) (grpLatMulTerm (Term.var 1) (Term.var 2))⟩,
      ⟨1, grpLatAddTerm (Term.var 0) (Term.var 0), Term.var 0⟩,
      ⟨1, grpLatMulTerm (Term.var 0) (Term.var 0), Term.var 0⟩,
      ⟨2, grpLatAddTerm (Term.var 0) (grpLatMulTerm (Term.var 0) (Term.var 1)), Term.var 0⟩,
      ⟨2, grpLatMulTerm (Term.var 0) (grpLatAddTerm (Term.var 0) (Term.var 1)), Term.var 0⟩,
      ⟨1, grpLatInvTerm (Term.var 0), Term.var 0⟩}⟩ := by rfl

/-- Membership characterization for the defining equations of `latExtVariety`. -/
@[simp, grind =] theorem mem_latExtVariety_equations_iff {e : grpLatLanguage.FinEquation} :
    e ∈ latExtVariety.equations ↔
      e = ⟨2, grpLatAddTerm (Term.var 0) (Term.var 1), grpLatAddTerm (Term.var 1) (Term.var 0)⟩ ∨
      e = ⟨2, grpLatMulTerm (Term.var 0) (Term.var 1), grpLatMulTerm (Term.var 1) (Term.var 0)⟩ ∨
      e = ⟨3, grpLatAddTerm (grpLatAddTerm (Term.var 0) (Term.var 1)) (Term.var 2),
        grpLatAddTerm (Term.var 0) (grpLatAddTerm (Term.var 1) (Term.var 2))⟩ ∨
      e = ⟨3, grpLatMulTerm (grpLatMulTerm (Term.var 0) (Term.var 1)) (Term.var 2),
        grpLatMulTerm (Term.var 0) (grpLatMulTerm (Term.var 1) (Term.var 2))⟩ ∨
      e = ⟨1, grpLatAddTerm (Term.var 0) (Term.var 0), Term.var 0⟩ ∨
      e = ⟨1, grpLatMulTerm (Term.var 0) (Term.var 0), Term.var 0⟩ ∨
      e = ⟨2, grpLatAddTerm (Term.var 0) (grpLatMulTerm (Term.var 0) (Term.var 1)), Term.var 0⟩ ∨
      e = ⟨2, grpLatMulTerm (Term.var 0) (grpLatAddTerm (Term.var 0) (Term.var 1)), Term.var 0⟩ ∨
      e = ⟨1, grpLatInvTerm (Term.var 0), Term.var 0⟩ := by rfl

/-- `grpExtVariety` is nontrivial, witnessed by `ZMod 2`. -/
theorem grpExtVariety_isNontrivial : grpExtVariety.IsNontrivial := by
  let _inst : grpLatLanguage.Structure (ZMod 2) :=
    { funMap := fun f x ↦ match f with
        | GrpLatOp.inv => -(x 0) | GrpLatOp.add => x 0 + x 1 | GrpLatOp.mul => x 0 + x 1
      RelMap := fun _ _ ↦ False }
  refine Variety.isNontrivial_of_model (M := ZMod 2) fun e he ↦ ?_
  rw [mem_grpExtVariety_equations_iff] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> intro v
  · exact add_assoc _ _ _
  · change v 0 + -(v 0) = v 1 + -(v 1); rw [add_neg_cancel, add_neg_cancel]
  · change -(v 0) + v 0 = v 0 + -(v 0); ring
  · change (v 0 + -(v 0)) + v 1 = v 1; rw [add_neg_cancel, zero_add]
  · change v 1 + (v 0 + -(v 0)) = v 1; rw [add_neg_cancel, add_zero]
  · rfl

/-- `latExtVariety` is nontrivial, witnessed by the two-element Boolean lattice `Bool`. -/
theorem latExtVariety_isNontrivial : latExtVariety.IsNontrivial := by
  let _inst : grpLatLanguage.Structure Bool :=
    { funMap := fun f x ↦ match f with
        | GrpLatOp.inv => x 0 | GrpLatOp.add => x 0 || x 1 | GrpLatOp.mul => x 0 && x 1
      RelMap := fun _ _ ↦ False }
  have hb : (∀ a b : Bool, (a || b) = (b || a) ∧ (a && b) = (b && a) ∧
      (a || (a && b)) = a ∧ (a && (a || b)) = a) ∧
      (∀ a b c : Bool, ((a || b) || c) = (a || (b || c)) ∧ ((a && b) && c) = (a && (b && c))) ∧
      (∀ a : Bool, (a || a) = a ∧ (a && a) = a) := by decide
  refine Variety.isNontrivial_of_model (M := Bool) fun e he ↦ ?_
  rw [mem_latExtVariety_equations_iff] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> intro v <;>
    first | rfl | exact (hb.1 (v 0) (v 1)).1 | exact (hb.1 (v 0) (v 1)).2.1 |
      exact (hb.2.1 (v 0) (v 1) (v 2)).1 | exact (hb.2.1 (v 0) (v 1) (v 2)).2 |
      exact (hb.2.2 (v 0)).1 | exact (hb.2.2 (v 0)).2 |
      exact (hb.1 (v 0) (v 1)).2.2.1 | exact (hb.1 (v 0) (v 1)).2.2.2

/-- `grpExtVariety` is congruence permutable, witnessed by the Mal'tsev term `x * (y⁻¹ * z)`. -/
theorem grpExtVariety_isCongruencePermutableClass :
    IsCongruencePermutableClass (Variety.modelClass.{0, 0, w} grpExtVariety) := by
  rw [isCongruencePermutableClass_iff]; intro A hA
  have hmod : grpExtVariety.Models A := Variety.mem_modelClass_iff.mp hA
  let p : grpLatLanguage.Term (Fin 3) :=
    grpLatMulTerm (Term.var 0) (grpLatMulTerm (grpLatInvTerm (Term.var 1)) (Term.var 2))
  refine IsMaltsevTermOn.isCongruencePermutable (p := p) (isMaltsevTermOn_iff.mpr fun x y ↦ ?_)
  let mul : A → A → A := fun a b ↦ Structure.funMap (L := grpLatLanguage) GrpLatOp.mul ![a, b]
  let inv : A → A := fun a ↦ Structure.funMap (L := grpLatLanguage) GrpLatOp.inv ![a]
  have hsat {m : ℕ} {lhs rhs : grpLatLanguage.Term (Fin m)}
      (he : (⟨m, lhs, rhs⟩ : grpLatLanguage.FinEquation) ∈ grpExtVariety.equations)
      (v : Fin m → A) : lhs.realize v = rhs.realize v :=
    satisfiesEquation_iff.mp (hmod _ he) v
  have hassoc (a b c : A) : mul (mul a b) c = mul a (mul b c) := by
    have h := hsat (mem_grpExtVariety_equations_iff.mpr (Or.inl rfl)) ![a, b, c]
    simp only [realize_grpLatMulTerm] at h; exact h
  have hcomm (a : A) : mul (inv a) a = mul a (inv a) := by
    have h := hsat (mem_grpExtVariety_equations_iff.mpr (Or.inr (Or.inr (Or.inl rfl)))) ![a]
    simp only [realize_grpLatMulTerm, realize_grpLatInvTerm] at h; exact h
  have hidL (a b : A) : mul (mul a (inv a)) b = b := by
    have h := hsat (mem_grpExtVariety_equations_iff.mpr
      (Or.inr (Or.inr (Or.inr (Or.inl rfl))))) ![a, b]
    simp only [realize_grpLatMulTerm, realize_grpLatInvTerm] at h; exact h
  have hidR (a b : A) : mul b (mul a (inv a)) = b := by
    have h := hsat (mem_grpExtVariety_equations_iff.mpr
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))) ![a, b]
    simp only [realize_grpLatMulTerm, realize_grpLatInvTerm] at h; exact h
  have hreal (a b c : A) : p.realize ![a, b, c] = mul a (mul (inv b) c) := by
    dsimp only [p]; simp only [realize_grpLatMulTerm, realize_grpLatInvTerm]; rfl
  exact ⟨by rw [hreal, ← hassoc, hidL], by rw [hreal, hcomm, hidR]⟩

/-- `latExtVariety` is an idempotent variety. -/
theorem latExtVariety_isIdempotent : latExtVariety.IsIdempotent := by
  rw [Variety.isIdempotent_iff]; intro n f
  have hent {m : ℕ} {s t : grpLatLanguage.Term (Fin m)}
      (h : (⟨m, s, t⟩ : grpLatLanguage.FinEquation) ∈ latExtVariety.equations) :
      latExtVariety.Entails s t := Variety.entails_of_mem h
  cases f <;> [
    have he := hent (mem_latExtVariety_equations_iff.mpr
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))))));
    have he := hent (mem_latExtVariety_equations_iff.mpr
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))));
    have he := hent (mem_latExtVariety_equations_iff.mpr
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))] <;>
  · (try rw [grpLatInvTerm_def] at he); try rw [grpLatAddTerm_def] at he
    try rw [grpLatMulTerm_def] at he
    convert he using 2; funext i; fin_cases i <;> rfl

/-- **Example `G ∘ L`** (`Maltsev_II.tex:524–527`): the Mal'tsev product
`grpExtVariety ∘ latExtVariety` of groups and lattices in signature `(⁻¹, +, *)` is an
equational variety. -/
theorem grpExtVariety_maltsevProduct_latExtVariety_isEquationalVariety :
    IsEquationalVariety (Variety.maltsevProduct.{0, 0, w} grpExtVariety latExtVariety) :=
  maltsevProduct_isEquationalVariety_of_isCongruencePermutable
    grpExtVariety_isCongruencePermutableClass latExtVariety_isIdempotent

end CongruencePermutableAndGroupLattice

end Papers.arxiv_2404_08843
