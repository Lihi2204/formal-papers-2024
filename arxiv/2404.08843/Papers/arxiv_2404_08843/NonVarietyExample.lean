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

public import Papers.arxiv_2404_08843.TermIdempotent

/-!
# Section 5 Counterexample: $\mathcal{CS} \circ \mathcal{S}$ Is Not a Variety

This module formalizes the final counterexample of Section 5 of Penza and Romanowska,
*"Mal'tsev products of varieties, II"* (`arXiv:2404.08843`, `Maltsev_II.tex:529-562`),
showing that strong irregularity cannot be weakened to irregularity in Theorem `T:BPR`:

- `csVariety_not_isRegular` and `csVariety_not_isStronglyIrregular`: the variety $\mathcal{CS}$
  of constant semigroups is irregular, yet not strongly irregular.
- `CSNotVarElem` and `csNotVarElem_mem_maltsevProduct`: the four-element groupoid $A$ whose
  $\tau$-semilattice replica congruence has classes $\{a, e\}$ and $\{b, f\}$ (constant
  semigroups with values $e$ and $f$), so $A \in \mathcal{CS} \circ \mathcal{S}$.
- `CSQuotElem`, `csNotVarQuotHom`, `csQuotElem_mem_classH`, `replicaCong_csQuotElem_eq_top`,
  `not_csVariety_models_csQuotElem`, and `csQuotElem_not_mem_maltsevProduct`: the three-element
  quotient $A / \theta \in \mathsf{H}(\mathcal{CS} \circ \mathcal{S})$ has total semilattice
  replica congruence yet is not a constant semigroup, so
  $A / \theta \notin \mathcal{CS} \circ \mathcal{S}$.
- `not_classH_csVariety_maltsevProduct_tauSemilattice` and
  `not_isEquationalVariety_csVariety_maltsevProduct_tauSemilattice`: $\mathcal{CS} \circ
  \mathcal{S}$ is not closed under homomorphic images and is therefore not an equational variety.
-/

public section

universe u v w w'

open CategoryTheory (Bundled)
open FirstOrder
open FirstOrder.Language
open PaperLib.FirstOrder.Language
open PaperLib.FirstOrder.Language.Congruence (equivClass)

namespace Papers.arxiv_2404_08843

/-! ### Irregularity and Failure of Strong Irregularity for `csVariety` -/

section IrregularNotStronglyIrregular

/-- The variety `csVariety` of constant semigroups is not regular (`Maltsev_II.tex:532-537`),
witnessed by the non-regular identity `x₀ * x₀ ≈ x₁ * x₁`. -/
theorem csVariety_not_isRegular : ¬ csVariety.IsRegular := by
  intro hreg
  let t₁ : binLanguage.Term (Fin 2) := Term.func binOp ![Term.var 0, Term.var 0]
  let t₂ : binLanguage.Term (Fin 2) := Term.func binOp ![Term.var 1, Term.var 1]
  have hent : csVariety.Entails t₁ t₂ :=
    csVariety_entails_iff.mpr (Or.inr ⟨isVarTerm_func _ _, isVarTerm_func _ _⟩)
  have hEq : t₁.varSet = t₂.varSet :=
    isRegularEquation_iff.mp ((Variety.isRegular_iff.mp hreg) t₁ t₂ hent)
  have h0_t₁ : (0 : Fin 2) ∈ t₁.varSet := by
    rw [Term.varSet_func, Set.mem_iUnion]
    exact ⟨0, by simp [Term.varSet_var]⟩
  rw [hEq, Term.varSet_func, Set.mem_iUnion] at h0_t₁
  obtain ⟨i, hi⟩ := h0_t₁
  fin_cases i <;> simp [Term.varSet_var] at hi

/-- The variety `csVariety` of constant semigroups is not strongly irregular
(`Maltsev_II.tex:532-537`), since every identity `t ≈ x₀` entailed by `csVariety` forces
`t = x₀`. -/
theorem csVariety_not_isStronglyIrregular : ¬ csVariety.IsStronglyIrregular := by
  intro hstr
  obtain ⟨t, _, h1, ht⟩ := Variety.isStronglyIrregular_iff.mp hstr
  rcases csVariety_entails_iff.mp ht with rfl | ⟨_, hvar⟩
  · rw [Term.varSet_var, Set.mem_singleton_iff] at h1
    exact absurd h1 (by decide)
  · simp at hvar

end IrregularNotStronglyIrregular

/-! ### The Four-Element Groupoid `CSNotVarElem ∈ CS ∘ S` -/

section GroupoidA

/-- Four-element carrier `{a, e, b, f}` for the groupoid `A ∈ CS ∘ S`
(`Maltsev_II.tex:542-550`). -/
inductive CSNotVarElem : Type
  /-- Element `a`. -/
  | a
  /-- Constant value `e` of the class `{a, e}`. -/
  | e
  /-- Element `b`. -/
  | b
  /-- Constant value `f` of the class `{b, f}`. -/
  | f
  deriving DecidableEq

namespace CSNotVarElem

/-- Explicit four-element `Fintype` structure on `CSNotVarElem`. -/
instance instFintype : Fintype CSNotVarElem where
  elems := {.a, .e, .b, .f}
  complete x := by cases x <;> simp

/-- Binary multiplication table for the groupoid `A` (`Maltsev_II.tex:542-550`). -/
@[expose] def mul : CSNotVarElem → CSNotVarElem → CSNotVarElem
  | .a, .a => .e
  | .a, .e => .e
  | .a, .b => .b
  | .a, .f => .f
  | .e, .a => .e
  | .e, .e => .e
  | .e, .b => .f
  | .e, .f => .f
  | .b, .a => .b
  | .b, .e => .f
  | .b, .b => .f
  | .b, .f => .f
  | .f, _ => .f

/-- Canonical `binLanguage`-structure on `CSNotVarElem`. -/
instance instStructure : binLanguage.Structure CSNotVarElem where
  funMap {n} f x := match n, f with | 2, PUnit.unit => mul (x 0) (x 1)
  RelMap {_} r _ := Empty.elim r

/-- Evaluation of the binary operation symbol `binOp` on `CSNotVarElem`. -/
@[simp, grind =] theorem funMap_binOp (x : Fin 2 → CSNotVarElem) :
    Structure.funMap binOp x = mul (x 0) (x 1) := rfl

end CSNotVarElem

/-- Surjective `binLanguage`-homomorphism `CSNotVarElem →[binLanguage] BoolAnd` collapsing
`{a, e}` to `true` and `{b, f}` to `false`. -/
def csNotVarToBoolAnd : CSNotVarElem →[binLanguage] BoolAnd where
  toFun
    | .a | .e => ⟨true⟩
    | .b | .f => ⟨false⟩
  map_fun' {n} f x := match n, f with
    | 2, PUnit.unit => by
        have hbin : (PUnit.unit : binLanguage.Functions 2) = binOp := rfl
        rw [hbin, CSNotVarElem.funMap_binOp, BoolAnd.funMap_binOp]
        rcases hx0 : x 0 with _ | _ | _ | _ <;> rcases hx1 : x 1 with _ | _ | _ | _ <;>
          simp only [Function.comp_apply, hx0, hx1] <;> rfl
  map_rel' {_} r := Empty.elim r

/-- Pointwise evaluation of `csNotVarToBoolAnd`. -/
@[simp, grind =] theorem csNotVarToBoolAnd_apply (x : CSNotVarElem) :
    csNotVarToBoolAnd x =
      match x with
      | .a | .e => ⟨true⟩
      | .b | .f => ⟨false⟩ := by
  cases x <;> rfl

/-- `csNotVarToBoolAnd` is surjective onto `BoolAnd`. -/
theorem csNotVarToBoolAnd_surjective : Function.Surjective csNotVarToBoolAnd := by
  rintro ⟨_ | _⟩
  · exact ⟨.b, rfl⟩
  · exact ⟨.a, rfl⟩

private lemma tauSemilattice_binOp_idem :
    (Variety.tauSemilattice binLanguage).Entails
      (Term.func binOp ![Term.var (0 : Fin 1), Term.var 0]) (Term.var 0) := by
  rw [Variety.tauSemilattice_entails_iff, isRegularEquation_iff]
  ext x
  rw [Fin.eq_zero x, Term.varSet_func, Term.varSet_var, Set.mem_iUnion, Set.mem_singleton_iff]
  exact ⟨fun _ ↦ rfl, fun _ ↦ ⟨0, by simp [Term.varSet_var]⟩⟩

/-- The `tauSemilattice`-replica congruence of `CSNotVarElem` coincides with
`ker csNotVarToBoolAnd`, partitioning `CSNotVarElem` into `{a, e}` and `{b, f}`
(`Maltsev_II.tex:551`). -/
theorem replicaCong_csNotVarElem_eq_ker :
    (Variety.tauSemilattice binLanguage).replicaCong CSNotVarElem =
      Congruence.ker csNotVarToBoolAnd := by
  let ϱ := (Variety.tauSemilattice binLanguage).replicaCong CSNotVarElem
  refine le_antisymm (Variety.replicaCong_le_ker boolAnd_models_tauSemilattice) ?_
  have hae : ϱ .e .a := (replicaCong_iff_transGen_rhoZero _ _).mpr
    (Relation.TransGen.single (rhoZero_iff.mpr
      ⟨1, Term.func binOp ![Term.var 0, Term.var 0], Term.var 0,
        fun _ ↦ .a, tauSemilattice_binOp_idem, rfl, rfl⟩))
  have hbf : ϱ .f .b := (replicaCong_iff_transGen_rhoZero _ _).mpr
    (Relation.TransGen.single (rhoZero_iff.mpr
      ⟨1, Term.func binOp ![Term.var 0, Term.var 0], Term.var 0,
        fun _ ↦ .b, tauSemilattice_binOp_idem, rfl, rfl⟩))
  intro x y hxy
  rw [Congruence.ker_rel] at hxy
  cases x <;> cases y <;> simp only [csNotVarToBoolAnd_apply] at hxy
  all_goals first
    | exact ϱ.refl _
    | exact hae
    | exact ϱ.symm hae
    | exact hbf
    | exact ϱ.symm hbf
    | exact absurd hxy (by decide)

/-- The replica congruence class of `a` in `CSNotVarElem` is `{a, e}`. -/
theorem equivClass_replicaCong_csNotVarElem_a :
    equivClass ((Variety.tauSemilattice binLanguage).replicaCong CSNotVarElem) .a =
      {.a, .e} := by
  ext y
  rw [Congruence.mem_equivClass_iff, replicaCong_csNotVarElem_eq_ker, Congruence.ker_rel]
  cases y <;> simp

/-- The replica congruence class of `b` in `CSNotVarElem` is `{b, f}`. -/
theorem equivClass_replicaCong_csNotVarElem_b :
    equivClass ((Variety.tauSemilattice binLanguage).replicaCong CSNotVarElem) .b =
      {.b, .f} := by
  ext y
  rw [Congruence.mem_equivClass_iff, replicaCong_csNotVarElem_eq_ker, Congruence.ker_rel]
  cases y <;> simp

private lemma binLanguage_realize_eq_of_const {M : Type*} [binLanguage.Structure M]
    (c : M) (hc : ∀ x : Fin 2 → M, Structure.funMap binOp x = c)
    {α : Type*} (t : binLanguage.Term α) (ht : isVarTerm t = false) (v : α → M) :
    t.realize v = c := by
  cases t with
  | var _ => simp at ht
  | func f ts =>
      rename_i n
      match n, f with
      | 2, PUnit.unit =>
          have hbin : (PUnit.unit : binLanguage.Functions 2) = binOp := rfl
          rw [hbin, Term.realize_func]
          exact hc _

private lemma csVariety_models_of_const_mul {M : Type*} [binLanguage.Structure M]
    (c : M) (hc : ∀ x : Fin 2 → M, Structure.funMap binOp x = c) :
    csVariety.Models M := by
  intro e he
  rcases csVariety_entails_iff.mp (Variety.entails_of_mem he) with heq | ⟨h1, h2⟩
  · rw [heq]
    exact SatisfiesEquation.refl M _
  · rw [satisfiesEquation_iff]
    intro v
    rw [binLanguage_realize_eq_of_const c hc e.2.1 h1 v,
      binLanguage_realize_eq_of_const c hc e.2.2 h2 v]

private lemma csNotVar_equivClass_models (x : CSNotVarElem)
    (hsub : IsSubuniverse binLanguage CSNotVarElem
      (equivClass ((Variety.tauSemilattice binLanguage).replicaCong CSNotVarElem) x)) :
    csVariety.Models hsub.substructure := by
  let ϱ := (Variety.tauSemilattice binLanguage).replicaCong CSNotVarElem
  by_cases htrue : (csNotVarToBoolAnd x).toBool = true
  · have hxa : ϱ x .a := by
      rw [show ϱ = (Variety.tauSemilattice binLanguage).replicaCong CSNotVarElem from rfl,
        replicaCong_csNotVarElem_eq_ker, Congruence.ker_rel]
      exact BoolAnd.ext (by simpa using htrue)
    have hclass : equivClass ϱ x = {.a, .e} := by
      rw [Congruence.equivClass_eq_iff.mpr hxa]
      exact equivClass_replicaCong_csNotVarElem_a
    have he_mem : CSNotVarElem.e ∈ equivClass ϱ x := by
      rw [hclass]; simp
    let c : hsub.substructure := ⟨.e, by
      rw [← SetLike.mem_coe, IsSubuniverse.coe_substructure]
      exact he_mem⟩
    refine csVariety_models_of_const_mul c fun u ↦ Subtype.ext ?_
    change Structure.funMap binOp (fun i ↦ (u i).1) = CSNotVarElem.e
    have hmem : ∀ z : CSNotVarElem, z ∈ equivClass ϱ x → z = .a ∨ z = .e := by
      intro z hz
      rwa [hclass] at hz
    have hu0 := hmem (u 0).1 (by
      simpa only [← SetLike.mem_coe, IsSubuniverse.coe_substructure] using (u 0).2)
    have hu1 := hmem (u 1).1 (by
      simpa only [← SetLike.mem_coe, IsSubuniverse.coe_substructure] using (u 1).2)
    rcases hu0 with h0 | h0 <;> rcases hu1 with h1 | h1 <;>
      simp [CSNotVarElem.funMap_binOp, h0, h1, CSNotVarElem.mul]
  · have hfalse : (csNotVarToBoolAnd x).toBool = false :=
      Bool.eq_false_iff.mpr htrue
    have hxb : ϱ x .b := by
      rw [show ϱ = (Variety.tauSemilattice binLanguage).replicaCong CSNotVarElem from rfl,
        replicaCong_csNotVarElem_eq_ker, Congruence.ker_rel]
      exact BoolAnd.ext (by simpa using hfalse)
    have hclass : equivClass ϱ x = {.b, .f} := by
      rw [Congruence.equivClass_eq_iff.mpr hxb]
      exact equivClass_replicaCong_csNotVarElem_b
    have hf_mem : CSNotVarElem.f ∈ equivClass ϱ x := by
      rw [hclass]; simp
    let c : hsub.substructure := ⟨.f, by
      rw [← SetLike.mem_coe, IsSubuniverse.coe_substructure]
      exact hf_mem⟩
    refine csVariety_models_of_const_mul c fun u ↦ Subtype.ext ?_
    change Structure.funMap binOp (fun i ↦ (u i).1) = CSNotVarElem.f
    have hmem : ∀ z : CSNotVarElem, z ∈ equivClass ϱ x → z = .b ∨ z = .f := by
      intro z hz
      rwa [hclass] at hz
    have hu0 := hmem (u 0).1 (by
      simpa only [← SetLike.mem_coe, IsSubuniverse.coe_substructure] using (u 0).2)
    have hu1 := hmem (u 1).1 (by
      simpa only [← SetLike.mem_coe, IsSubuniverse.coe_substructure] using (u 1).2)
    rcases hu0 with h0 | h0 <;> rcases hu1 with h1 | h1 <;>
      simp [CSNotVarElem.funMap_binOp, h0, h1, CSNotVarElem.mul]

/-- The groupoid `CSNotVarElem` belongs to `csVariety.maltsevProduct (Variety.tauSemilattice
binLanguage)` (`Maltsev_II.tex:550-551`). -/
theorem csNotVarElem_mem_maltsevProduct :
    Bundled.of (c := binLanguage.Structure) CSNotVarElem ∈
      csVariety.maltsevProduct (Variety.tauSemilattice binLanguage) := by
  rw [Variety.mem_maltsevProduct_iff]
  exact csNotVar_equivClass_models

end GroupoidA

/-! ### The Three-Element Quotient `CSQuotElem ∈ H(CS ∘ S) \ (CS ∘ S)` -/

section QuotientGroupoid

/-- Three-element carrier `{qa, qb, qE}` for the quotient groupoid `A / θ`
(`Maltsev_II.tex:552-560`). -/
inductive CSQuotElem : Type
  /-- Singleton class `{a}`. -/
  | qa
  /-- Singleton class `{b}`. -/
  | qb
  /-- Two-element class `E = {e, f}`. -/
  | qE
  deriving DecidableEq

namespace CSQuotElem

/-- Explicit three-element `Fintype` structure on `CSQuotElem`. -/
instance instFintype : Fintype CSQuotElem where
  elems := {.qa, .qb, .qE}
  complete x := by cases x <;> simp

/-- Binary multiplication table for `A / θ` (`Maltsev_II.tex:553-559`). -/
@[expose] def mul : CSQuotElem → CSQuotElem → CSQuotElem
  | .qa, .qa => .qE
  | .qa, .qb => .qb
  | .qa, .qE => .qE
  | .qb, .qa => .qb
  | .qb, .qb => .qE
  | .qb, .qE => .qE
  | .qE, _ => .qE

/-- Canonical `binLanguage`-structure on `CSQuotElem`. -/
instance instStructure : binLanguage.Structure CSQuotElem where
  funMap {n} f x := match n, f with | 2, PUnit.unit => mul (x 0) (x 1)
  RelMap {_} r _ := Empty.elim r

/-- Evaluation of the binary operation symbol `binOp` on `CSQuotElem`. -/
@[simp, grind =] theorem funMap_binOp (x : Fin 2 → CSQuotElem) :
    Structure.funMap binOp x = mul (x 0) (x 1) := rfl

end CSQuotElem

/-- Canonical quotient homomorphism `CSNotVarElem →[binLanguage] CSQuotElem` sending `a ↦ qa`,
`b ↦ qb`, and `e, f ↦ qE`. -/
def csNotVarQuotHom : CSNotVarElem →[binLanguage] CSQuotElem where
  toFun
    | .a => .qa
    | .e => .qE
    | .b => .qb
    | .f => .qE
  map_fun' {n} f x := match n, f with
    | 2, PUnit.unit => by
        have hbin : (PUnit.unit : binLanguage.Functions 2) = binOp := rfl
        rw [hbin, CSNotVarElem.funMap_binOp, CSQuotElem.funMap_binOp]
        rcases hx0 : x 0 with _ | _ | _ | _ <;> rcases hx1 : x 1 with _ | _ | _ | _ <;>
          simp only [Function.comp_apply, hx0, hx1] <;> rfl
  map_rel' {_} r := Empty.elim r

/-- Pointwise evaluation of `csNotVarQuotHom`. -/
@[simp, grind =] theorem csNotVarQuotHom_apply (x : CSNotVarElem) :
    csNotVarQuotHom x =
      match x with
      | .a => .qa
      | .e => .qE
      | .b => .qb
      | .f => .qE := by
  cases x <;> rfl

/-- `csNotVarQuotHom` is surjective onto `CSQuotElem`. -/
theorem csNotVarQuotHom_surjective : Function.Surjective csNotVarQuotHom := by
  rintro (_ | _ | _)
  · exact ⟨.a, rfl⟩
  · exact ⟨.b, rfl⟩
  · exact ⟨.e, rfl⟩

/-- The quotient `CSQuotElem` lies in `classH (csVariety.maltsevProduct (Variety.tauSemilattice
binLanguage))`. -/
theorem csQuotElem_mem_classH :
    Bundled.of (c := binLanguage.Structure) CSQuotElem ∈
      classH (csVariety.maltsevProduct (Variety.tauSemilattice binLanguage)) :=
  mem_classH_of_surjective csNotVarElem_mem_maltsevProduct csNotVarQuotHom
    csNotVarQuotHom_surjective

/-- The `tauSemilattice`-replica congruence of `CSQuotElem` is the total relation `⊤`
(`Maltsev_II.tex:561`). -/
theorem replicaCong_csQuotElem_eq_top :
    (Variety.tauSemilattice binLanguage).replicaCong CSQuotElem = ⊤ := by
  let ϱ := (Variety.tauSemilattice binLanguage).replicaCong CSQuotElem
  have hEa : ϱ .qE .qa := (replicaCong_iff_transGen_rhoZero _ _).mpr
    (Relation.TransGen.single (rhoZero_iff.mpr
      ⟨1, Term.func binOp ![Term.var 0, Term.var 0], Term.var 0,
        fun _ ↦ .qa, tauSemilattice_binOp_idem, rfl, rfl⟩))
  have hEb : ϱ .qE .qb := (replicaCong_iff_transGen_rhoZero _ _).mpr
    (Relation.TransGen.single (rhoZero_iff.mpr
      ⟨1, Term.func binOp ![Term.var 0, Term.var 0], Term.var 0,
        fun _ ↦ .qb, tauSemilattice_binOp_idem, rfl, rfl⟩))
  refine eq_top_iff.mpr fun x y _ ↦ ?_
  cases x <;> cases y
  · exact ϱ.refl _
  · exact ϱ.trans (ϱ.symm hEa) hEb
  · exact ϱ.symm hEa
  · exact ϱ.trans (ϱ.symm hEb) hEa
  · exact ϱ.refl _
  · exact ϱ.symm hEb
  · exact hEa
  · exact hEb
  · exact ϱ.refl _

/-- `CSQuotElem` does not model `csVariety` (`qa * qb = qb ≠ qE = qa * qa`). -/
theorem not_csVariety_models_csQuotElem : ¬ csVariety.Models CSQuotElem := by
  intro hmod
  let t₁ : binLanguage.Term (Fin 2) := Term.func binOp ![Term.var 0, Term.var 1]
  let t₂ : binLanguage.Term (Fin 2) := Term.func binOp ![Term.var 0, Term.var 0]
  have hent : csVariety.Entails t₁ t₂ :=
    csVariety_entails_iff.mpr (Or.inr ⟨isVarTerm_func _ _, isVarTerm_func _ _⟩)
  have hsat := satisfiesEquation_iff.mp (hent.satisfiesEquation hmod) ![CSQuotElem.qa, .qb]
  change CSQuotElem.qb = CSQuotElem.qE at hsat
  exact absurd hsat (by decide)

/-- The quotient `CSQuotElem` does not belong to `csVariety.maltsevProduct
(Variety.tauSemilattice binLanguage)` (`Maltsev_II.tex:561`). -/
theorem csQuotElem_not_mem_maltsevProduct :
    Bundled.of (c := binLanguage.Structure) CSQuotElem ∉
      csVariety.maltsevProduct (Variety.tauSemilattice binLanguage) := by
  intro hmem
  let ϱ := (Variety.tauSemilattice binLanguage).replicaCong CSQuotElem
  have hclass : equivClass ϱ .qE = Set.univ := by
    rw [show ϱ = ⊤ from replicaCong_csQuotElem_eq_top, Congruence.equivClass_top]
  have hsub : IsSubuniverse binLanguage CSQuotElem (equivClass ϱ .qE) := by
    rw [hclass, isSubuniverse_iff]
    intro _ _ _ _
    exact Set.mem_univ _
  have hmodSub : csVariety.Models hsub.substructure :=
    (Variety.mem_maltsevProduct_iff.mp hmem) .qE hsub
  let eSub : CSQuotElem ≃[binLanguage] hsub.substructure :=
    { toFun := fun x ↦ ⟨x, by
        rw [← SetLike.mem_coe, IsSubuniverse.coe_substructure, hclass]
        exact Set.mem_univ x⟩
      invFun := fun x ↦ x.1
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl
      map_fun' := fun _ _ ↦ rfl
      map_rel' := fun _ _ ↦ Iff.rfl }
  exact not_csVariety_models_csQuotElem (hmodSub.of_equiv eSub.symm)

end QuotientGroupoid

/-! ### Failure of `classH`-Closure and Equational Varietyhood in Arbitrary Universe `w` -/

section NotVariety

private lemma mem_maltsevProduct_of_equiv {L : Language.{u, v}} {V W : L.Variety}
    {A : Type w'} {B : Type w} [L.Structure A] [L.Structure B]
    (hA : Bundled.of (c := L.Structure) A ∈ Variety.maltsevProduct.{u, v, w'} V W)
    (e : B ≃[L] A) :
    Bundled.of (c := L.Structure) B ∈ Variety.maltsevProduct.{u, v, w} V W := by
  let θ : L.Congruence B := (W.replicaCong A).comap e.toHom
  have hθW : W.Models θ.Quotient := by
    let ψ : B →[L] (W.replicaCong A).Quotient := (W.replicaCong A).quotMk.comp e.toHom
    have hker : θ = Congruence.ker ψ := by
      ext x y
      simp [ψ, θ]
    let liftMap : θ.Quotient →[L] (W.replicaCong A).Quotient := θ.lift ψ hker.le
    have hinj : Function.Injective liftMap := (Congruence.injective_lift_iff hker.le).mpr hker
    exact (W.replicaCong_models A).of_injective liftMap hinj
  refine Variety.mem_maltsevProduct_iff_exists_congruence.mpr ⟨θ, hθW, fun b hsub_b ↦ ?_⟩
  have hidem_b : Language.IsIdempotentElem L (θ.quotMk b) :=
    isSubuniverse_equivClass_iff_isIdempotentElem_quotMk.mp hsub_b
  have hidem_eb : Language.IsIdempotentElem L ((W.replicaCong A).quotMk (e b)) := by
    rw [Language.isIdempotentElem_iff]
    intro n f
    have h1 := (Language.isIdempotentElem_iff.mp hidem_b) f
    have h2 : (W.replicaCong A).quotMk (Structure.funMap f (fun _ ↦ e b)) =
        (W.replicaCong A).quotMk (e b) := by
      have hcomp0 : (fun _ : Fin n ↦ e b) = e.toHom ∘ (fun _ ↦ b) := rfl
      rw [hcomp0, ← e.toHom.map_fun]
      have hrel : θ (Structure.funMap f (fun _ ↦ b)) b := by
        rw [← θ.quotMk_eq_iff, θ.quotMk.map_fun]
        exact h1
      exact (W.replicaCong A).quotMk_eq_iff.mpr hrel
    have hcomp : (fun _ : Fin n ↦ (W.replicaCong A).quotMk (e b)) =
        (W.replicaCong A).quotMk ∘ (fun _ ↦ e b) := rfl
    rw [hcomp, ← (W.replicaCong A).quotMk.map_fun, h2]
  have hsub_eb : IsSubuniverse L A (equivClass (W.replicaCong A) (e b)) :=
    isSubuniverse_equivClass_iff_isIdempotentElem_quotMk.mpr hidem_eb
  let embSub : hsub_b.substructure →[L] hsub_eb.substructure :=
    { toFun := fun x ↦ ⟨e x.1, by
        rw [← SetLike.mem_coe, IsSubuniverse.coe_substructure, Congruence.mem_equivClass_iff]
        have hx : x.1 ∈ equivClass θ b := by
          simpa only [← SetLike.mem_coe, IsSubuniverse.coe_substructure] using x.2
        exact (Congruence.comap_rel e.toHom (W.replicaCong A)).mp
          (Congruence.mem_equivClass_iff.mp hx)⟩
      map_fun' := fun f x ↦ Subtype.ext (e.toHom.map_fun f (fun i ↦ (x i).1))
      map_rel' := fun r x h ↦ (e.map_rel' r (fun i ↦ (x i).1)).mpr h }
  have hinj : Function.Injective embSub := fun _ _ h ↦
    Subtype.ext (e.injective (congrArg (fun z : hsub_eb.substructure ↦ z.1) h))
  exact ((Variety.mem_maltsevProduct_iff.mp hA) (e b) hsub_eb).of_injective embSub hinj

/-- **Section 5 Counterexample** (`Maltsev_II.tex:539-562`):
`csVariety.maltsevProduct (Variety.tauSemilattice binLanguage)` is not closed under homomorphic
images (`classH`) in any universe `w`. -/
theorem not_classH_csVariety_maltsevProduct_tauSemilattice :
    ¬ classH (Variety.maltsevProduct.{0, 0, w} csVariety (Variety.tauSemilattice binLanguage)) ⊆
        Variety.maltsevProduct.{0, 0, w} csVariety (Variety.tauSemilattice binLanguage) := by
  intro hsub
  let eA : ULift.{w} CSNotVarElem ≃[binLanguage] CSNotVarElem :=
    FirstOrder.Language.Equiv.ulift binLanguage CSNotVarElem
  let eQ : ULift.{w} CSQuotElem ≃[binLanguage] CSQuotElem :=
    FirstOrder.Language.Equiv.ulift binLanguage CSQuotElem
  have hA_w : Bundled.of (c := binLanguage.Structure) (ULift.{w} CSNotVarElem) ∈
      Variety.maltsevProduct.{0, 0, w} csVariety (Variety.tauSemilattice binLanguage) :=
    mem_maltsevProduct_of_equiv csNotVarElem_mem_maltsevProduct eA
  let φ : ULift.{w} CSNotVarElem →[binLanguage] ULift.{w} CSQuotElem :=
    eQ.symm.toHom.comp (csNotVarQuotHom.comp eA.toHom)
  have hφ : Function.Surjective φ :=
    eQ.symm.surjective.comp (csNotVarQuotHom_surjective.comp eA.surjective)
  have hQ_H : Bundled.of (c := binLanguage.Structure) (ULift.{w} CSQuotElem) ∈
      classH (Variety.maltsevProduct.{0, 0, w} csVariety (Variety.tauSemilattice binLanguage)) :=
    mem_classH_of_surjective hA_w φ hφ
  exact csQuotElem_not_mem_maltsevProduct (mem_maltsevProduct_of_equiv (hsub hQ_H) eQ.symm)

/-- **Section 5 Counterexample (`CS ∘ S ∉ Var`)** (`Maltsev_II.tex:529-562`):
the Mal'tsev product `csVariety.maltsevProduct (Variety.tauSemilattice binLanguage)` is not an
equational variety in any universe `w`, showing that strong irregularity cannot be weakened to
irregularity in Theorem `T:BPR`. -/
theorem not_isEquationalVariety_csVariety_maltsevProduct_tauSemilattice :
    ¬ IsEquationalVariety
        (Variety.maltsevProduct.{0, 0, w} csVariety (Variety.tauSemilattice binLanguage)) := by
  rw [Variety.isEquationalVariety_maltsevProduct_iff_classH.{0, 0, w}]
  exact not_classH_csVariety_maltsevProduct_tauSemilattice

end NotVariety

end Papers.arxiv_2404_08843
