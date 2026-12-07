module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrea De Domenico, Ali Farjami, Krishna
   Manoorkar, Alessandra Palmigiano, Mattia Panettiere, Xiaolong Wang, "Obligations and
   permissions, algebraically", arXiv:2403.03148 (v2), https://arxiv.org/abs/2403.03148. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_03148.SelfextensionalLogic

/-!
# Selfextensional Logics with Disjunction (Appendix A)

This module formalizes Appendix A of *Obligations and permissions, algebraically*
(`arXiv:2403.03148v2`), adapting Jansana's theory of semilattice-based logics to disjunctive
and super-compact selfextensional logics.

## Main declarations

- `Papers.arxiv_2403_03148.IsDisjunctive`,
  `Papers.arxiv_2403_03148.prop_A_2_idem`,
  `Papers.arxiv_2403_03148.prop_A_2_comm`,
  `Papers.arxiv_2403_03148.prop_A_2_assoc`: disjunctive logics and semilattice laws modulo `≡`.
- `Papers.arxiv_2403_03148.IsJoinSLBasedClass`,
  `Papers.arxiv_2403_03148.IsJoinSLBasedLogic`,
  `Papers.arxiv_2403_03148.isJoinSLBasedLogic_classHSP`,
  `Papers.arxiv_2403_03148.prop_A_6_1`, `Papers.arxiv_2403_03148.prop_A_6_2`,
  `Papers.arxiv_2403_03148.prop_A_6_3`,
  `Papers.arxiv_2403_03148.classHSP_eq_of_isJoinSLBasedLogic`: join-semilattice-based classes
  and uniqueness of the associated variety `V(L)`.
- `Papers.arxiv_2403_03148.prop_A_9`,
  `Papers.arxiv_2403_03148.isJoinSLBasedLogic_intrinsicVariety`,
  `Papers.arxiv_2403_03148.prop_A_10`,
  `Papers.arxiv_2403_03148.IsSuperCompact`, `Papers.arxiv_2403_03148.prop_A_11_1`,
  `Papers.arxiv_2403_03148.prop_A_11_2`,
  `Papers.arxiv_2403_03148.classHSP_eq_algClass_of_isSuperCompact`,
  `Papers.arxiv_2403_03148.fregeRel_congr_of_isFontJansanaFull`: equivalence of
  selfextensionality + disjunction with join-semilattice semantics, `V(L) = K_L = Alg(L)` under
  super-compactness, and Font–Jansana reduction for full g-models.

## Source correspondence

- `manuscript.tex` (`arXiv:2403.03148v2`), Appendix A
  (`sec: selfextensional w disj`): Definition A.1 (`def: disjunction of logic`), Propositions
  A.2–A.11 (`prop:idempotence assoc comm of vee`..`prop:supercompact and logical filters`), and
  unlabelled Corollary A.12 (`manuscript.tex` lines 4062–4070).

## Formalization Notes

In unlabelled Corollary A.12 (`manuscript.tex` lines 4062–4070), Section 2.1 defines a g-model
`(A, G)` to be full solely by `⊢ = ⊨_G` (`IsFullGModel`), omitting Font–Jansana's
Tarski-reduction condition `G/Ω̃(G) = Fi_L(A/Ω̃(G))` (`IsFontJansanaFullGModel`); see
`README.md#formalization-notes` and
`Papers.arxiv_2403_03148.cor_A_12_literal_counterexample`.
-/

@[expose] public section

universe u v w

namespace Papers.arxiv_2403_03148

open FirstOrder FirstOrder.Language MatrixLogic
open CategoryTheory (Bundled)

private lemma hom_apply_eq_realize {L : Language.{u, v}} {P : Type w} {A : Type*}
    [L.Structure A] (k : L.Term P →[L] A) (t : L.Term P) :
    k t = t.realize (fun p ↦ k (Term.var p)) := by
  simpa only [Function.comp_def, Term.realize_var_id] using
    (HomClass.realize_term k (t := t) (v := Term.var)).symm

private lemma term_vars_finite {L : Language.{u, v}} {α : Type*} (t : L.Term α) :
    t.vars.Finite := by
  induction t with
  | var x => simp only [Term.vars_var, Set.finite_singleton]
  | func f ts ih =>
    simp only [Term.vars_func]
    exact Set.finite_iUnion ih

section DisjunctiveLogics

variable {L : Language.{u, v}} {P : Type w}

/-- Definition A.1: A term `orT` is a disjunction of `R` when
`φ ⊢ χ ∧ ψ ⊢ χ ↔ φ ∨ ψ ⊢ χ`. -/
def IsDisjunctive (R : SetFmlaRelation L P) (orT : L.Term (Fin 2)) : Prop :=
  ∀ φ ψ χ : L.Term P, (R {φ} χ ∧ R {ψ} χ) ↔ R {orT.applyBin φ ψ} χ

/-- `IsDisjunctive R orT` coincides with `(∨_P)` on any consequence relation. -/
theorem isDisjunctive_iff_hasDisjProp (R : SetFmlaRelation L P)
    (orT : L.Term (Fin 2)) : IsDisjunctive R orT ↔ HasDisjProp R orT := by
  refine ⟨fun h φ ψ ↦ ?_, fun h φ ψ χ ↦ ?_⟩
  · ext χ
    simp only [mem_cn_iff, Set.mem_inter_iff]
    exact (h φ ψ χ).symm
  · have hEq := h φ ψ
    simpa only [Set.ext_iff, mem_cn_iff, Set.mem_inter_iff] using (Set.ext_iff.mp hEq χ).symm

/-- Proposition A.2(1): Idempotence of disjunction modulo `≡`. -/
theorem prop_A_2_idem {R : SetFmlaRelation L P} [IsConsequenceRelation R]
    {orT : L.Term (Fin 2)} (hor : IsDisjunctive R orT) (φ : L.Term P) :
    LogicEquiv R φ (orT.applyBin φ φ) := by
  refine ⟨((hor φ φ (orT.applyBin φ φ)).mpr
      (IsConsequenceRelation.refl (Set.mem_singleton _))).1, ?_⟩
  exact (hor φ φ φ).mp ⟨IsConsequenceRelation.refl (Set.mem_singleton _),
    IsConsequenceRelation.refl (Set.mem_singleton _)⟩

/-- Proposition A.2(2): Commutativity of disjunction modulo `≡`. -/
theorem prop_A_2_comm {R : SetFmlaRelation L P} [IsConsequenceRelation R]
    {orT : L.Term (Fin 2)} (hor : IsDisjunctive R orT) (φ ψ : L.Term P) :
    LogicEquiv R (orT.applyBin φ ψ) (orT.applyBin ψ φ) := by
  have hp : R {φ} (orT.applyBin ψ φ) :=
    ((hor ψ φ (orT.applyBin ψ φ)).mpr (IsConsequenceRelation.refl (Set.mem_singleton _))).2
  have hq : R {ψ} (orT.applyBin ψ φ) :=
    ((hor ψ φ (orT.applyBin ψ φ)).mpr (IsConsequenceRelation.refl (Set.mem_singleton _))).1
  have hp' : R {φ} (orT.applyBin φ ψ) :=
    ((hor φ ψ (orT.applyBin φ ψ)).mpr (IsConsequenceRelation.refl (Set.mem_singleton _))).1
  have hq' : R {ψ} (orT.applyBin φ ψ) :=
    ((hor φ ψ (orT.applyBin φ ψ)).mpr (IsConsequenceRelation.refl (Set.mem_singleton _))).2
  exact ⟨(hor φ ψ _).mp ⟨hp, hq⟩, (hor ψ φ _).mp ⟨hq', hp'⟩⟩

/-- Proposition A.2(3): Associativity of disjunction modulo `≡`. -/
theorem prop_A_2_assoc {R : SetFmlaRelation L P} [IsConsequenceRelation R]
    {orT : L.Term (Fin 2)} (hor : IsDisjunctive R orT) (φ ψ χ : L.Term P) :
    LogicEquiv R (orT.applyBin φ (orT.applyBin ψ χ))
      (orT.applyBin (orT.applyBin φ ψ) χ) := by
  have h1 : ∀ a b : L.Term P, R {a} (orT.applyBin a b) := fun a b ↦
    ((hor a b _).mpr (IsConsequenceRelation.refl (Set.mem_singleton _))).1
  have h2 : ∀ a b : L.Term P, R {b} (orT.applyBin a b) := fun a b ↦
    ((hor a b _).mpr (IsConsequenceRelation.refl (Set.mem_singleton _))).2
  let lhs := orT.applyBin φ (orT.applyBin ψ χ)
  let rhs := orT.applyBin (orT.applyBin φ ψ) χ
  have hφR : R {φ} rhs := deriv_trans_singleton R (h1 φ ψ) (h1 (orT.applyBin φ ψ) χ)
  have hψR : R {ψ} rhs := deriv_trans_singleton R (h2 φ ψ) (h1 (orT.applyBin φ ψ) χ)
  have hχR : R {χ} rhs := h2 (orT.applyBin φ ψ) χ
  have hφL : R {φ} lhs := h1 φ (orT.applyBin ψ χ)
  have hψL : R {ψ} lhs := deriv_trans_singleton R (h1 ψ χ) (h2 φ (orT.applyBin ψ χ))
  have hχL : R {χ} lhs := deriv_trans_singleton R (h2 ψ χ) (h2 φ (orT.applyBin ψ χ))
  exact ⟨(hor _ _ _).mp ⟨hφR, (hor _ _ _).mp ⟨hψR, hχR⟩⟩,
    (hor _ _ _).mp ⟨(hor _ _ _).mp ⟨hφL, hψL⟩, hχL⟩⟩

/-- Definition A.3: An `L`-algebra `A` is join-semilattice based relative to `orT` when it
satisfies idempotence (L1), associativity (L2), and commutativity (L3) for `orT`. -/
def IsJoinSLAlg (orT : L.Term (Fin 2)) (A : Type*) [L.Structure A] : Prop :=
  (∀ x : A, orT.realize ![x, x] = x) ∧
  (∀ x y z : A,
    orT.realize ![x, (orT.realize ![y, z])] = orT.realize ![(orT.realize ![x, y]), z]) ∧
  (∀ x y : A, orT.realize ![x, y] = orT.realize ![y, x])

/-- A class `K` of `L`-algebras is `∨`-semilattice based relative to `orT` if every `A ∈ K`
satisfies `L1–L3`. -/
def IsJoinSLBasedClass (K : Set (Bundled.{max u w} L.Structure))
    (orT : L.Term (Fin 2)) : Prop :=
  ∀ A ∈ K, IsJoinSLAlg orT A

/-- The join-semilattice order `a ≤^A b ↔ a ∨^A b = b` induced by `orT`. -/
def slLe (orT : L.Term (Fin 2)) {A : Type*} [L.Structure A] (a b : A) : Prop :=
  orT.realize ![a, b] = b

/-- `slLe orT` is a partial order whenever `IsJoinSLAlg orT A` holds. -/
@[instance_reducible]
def slPartialOrder (orT : L.Term (Fin 2)) {A : Type*} [L.Structure A]
    (hA : IsJoinSLAlg orT A) : PartialOrder A where
  le := slLe orT
  le_refl x := hA.1 x
  le_trans x y z hxy hyz := by
    dsimp only [slLe] at hxy hyz ⊢
    calc orT.realize ![x, z]
        = orT.realize ![x, (orT.realize ![y, z])] := by rw [hyz]
      _ = orT.realize ![(orT.realize ![x, y]), z] := hA.2.1 x y z
      _ = orT.realize ![y, z] := by rw [hxy]
      _ = z := hyz
  le_antisymm x y hxy hyx := by
    dsimp only [slLe] at hxy hyx
    calc x = orT.realize ![y, x] := hyx.symm
      _ = orT.realize ![x, y] := hA.2.2 y x
      _ = y := hxy

/-- Definition A.4: A logic `R` is `∨`-semilattice based relative to `orT` and `K` when `K` is
join-semilattice based relative to `orT` and `φ ⊢ χ ∧ ψ ⊢ χ ↔ ∀ A ∈ K, ∀ h, h φ ∨ h ψ ≤^A h χ`. -/
def IsJoinSLBasedLogic (R : SetFmlaRelation L P)
    (K : Set (Bundled.{max u w} L.Structure)) (orT : L.Term (Fin 2)) : Prop :=
  IsJoinSLBasedClass K orT ∧
    ∀ φ ψ χ : L.Term P,
      (R {φ} χ ∧ R {ψ} χ) ↔
        ∀ A ∈ K, ∀ h : L.Term P →[L] A,
          slLe orT (orT.realize ![h φ, h ψ]) (h χ)

/-- Proposition A.5: If `R` is join-semilattice based relative to `orT` and `K`, then `R` is also
join-semilattice based relative to `orT` and `V(K) = HSP(K)`. -/
theorem isJoinSLBasedLogic_classHSP {R : SetFmlaRelation L P}
    {K : Set (Bundled.{max u w} L.Structure)} {orT : L.Term (Fin 2)}
    (hK : IsJoinSLBasedLogic R K orT) :
    IsJoinSLBasedLogic R (classHSP K) orT := by
  let e1 : L.FinEquation := ⟨1, orT.relabel (fun _ ↦ 0), Term.var 0⟩
  let e2 : L.FinEquation :=
    ⟨3, orT.applyBin (Term.var 0) (orT.applyBin (Term.var 1) (Term.var 2)),
        orT.applyBin (orT.applyBin (Term.var 0) (Term.var 1)) (Term.var 2)⟩
  let e3 : L.FinEquation := ⟨2, orT.applyBin (Term.var 0) (Term.var 1),
    orT.applyBin (Term.var 1) (Term.var 0)⟩
  have h123 : ∀ B ∈ classHSP K, IsJoinSLAlg orT B := by
    intro B hB
    have hmod := (classHSP_subset_modelsFinEquations_finEquationalTheory K) hB
    have hsat : ∀ e ∈ ({e1, e2, e3} : Set L.FinEquation),
        SatisfiesEquation B e.2.1 e.2.2 := by
      intro e he
      refine (mem_modelsFinEquations_iff.mp hmod) e (mem_finEquationalTheory_iff.mpr fun A hA ↦ ?_)
      have hA_sl := hK.1 A hA
      rw [satisfiesEquation_iff]; intro v
      rcases he with rfl | rfl | rfl
      · simp only [e1, Term.realize_relabel, Term.realize_var]
        have hfn : (v ∘ fun _ : Fin 2 ↦ (0 : Fin 1)) = ![v 0, v 0] :=
          funext fun i ↦ by fin_cases i <;> rfl
        rw [hfn]; exact hA_sl.1 (v 0)
      · simp only [e2, Term.realize_applyBin, Term.realize_var]
        exact hA_sl.2.1 (v 0) (v 1) (v 2)
      · simp only [e3, Term.realize_applyBin, Term.realize_var]
        exact hA_sl.2.2 (v 0) (v 1)
    refine ⟨fun x ↦ ?_, fun x y z ↦ ?_, fun x y ↦ ?_⟩
    · have h0 := (satisfiesEquation_iff.mp (hsat e1 (Set.mem_insert _ _))) (fun _ ↦ x)
      simp only [e1, Term.realize_relabel, Term.realize_var] at h0
      have hfn : ((fun _ : Fin 1 ↦ x) ∘ fun _ : Fin 2 ↦ (0 : Fin 1)) = ![x, x] :=
        funext fun i ↦ by fin_cases i <;> rfl
      simpa only [hfn] using h0
    · have h0 := (satisfiesEquation_iff.mp (hsat e2 (Set.mem_insert_of_mem _
        (Set.mem_insert _ _)))) ![x, y, z]
      simpa only [e2, Term.realize_applyBin, Term.realize_var,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] using h0
    · have h0 := (satisfiesEquation_iff.mp (hsat e3 (Set.mem_insert_of_mem _
        (Set.mem_insert_of_mem _ (Set.mem_singleton _))))) ![x, y]
      simpa only [e3, Term.realize_applyBin, Term.realize_var,
        Matrix.cons_val_zero, Matrix.cons_val_one] using h0
  refine ⟨h123, fun φ ψ χ ↦ ⟨fun h B hB k ↦ ?_, fun h ↦ ?_⟩⟩
  · have hKeq := (hK.2 φ ψ χ).mp h
    let eqTerm : L.Term P := orT.applyBin (orT.applyBin φ ψ) χ
    have hcongr : equationalCongruence K P eqTerm χ := by
      rw [equationalCongruence_rel]
      intro A hA
      rw [satisfiesEquation_iff]
      intro v
      have hk := hKeq A hA (Term.evalHom v)
      simpa only [eqTerm, Term.realize_applyBin, slLe, Term.evalHom_apply] using hk
    have hBmod := (classHSP_subset_modelsFinEquations_finEquationalTheory K) hB
    have hBsat := satisfiesEquation_of_finEquationalTheory
      (mem_modelsFinEquations_iff.mp hBmod) hcongr
    have hv := (satisfiesEquation_iff.mp hBsat) (fun p ↦ k (Term.var p))
    simpa only [eqTerm, Term.realize_applyBin, slLe, ← hom_apply_eq_realize k φ,
      ← hom_apply_eq_realize k ψ, ← hom_apply_eq_realize k χ] using hv
  · exact (hK.2 φ ψ χ).mpr fun A hA ↦ h A (subset_classHSP K hA)

/-- Proposition A.6(1): `φ ⊢ ψ ↔ ∀ A ∈ K, ∀ h, h φ ≤^A h ψ`. -/
theorem prop_A_6_1 {R : SetFmlaRelation L P} {K : Set (Bundled.{max u w} L.Structure)}
    {orT : L.Term (Fin 2)} (hK : IsJoinSLBasedLogic R K orT) (φ ψ : L.Term P) :
    R {φ} ψ ↔ ∀ A ∈ K, ∀ h : L.Term P →[L] A, slLe orT (h φ) (h ψ) := by
  have h2 := hK.2 φ φ ψ
  simp only [and_self] at h2
  refine h2.trans ⟨fun h A hA k ↦ ?_, fun h A hA k ↦ ?_⟩
  · have hk := h A hA k
    dsimp only [slLe] at hk ⊢
    rw [(hK.1 A hA).1 (k φ)] at hk
    exact hk
  · dsimp only [slLe]
    rw [(hK.1 A hA).1 (k φ)]
    exact h A hA k

/-- Proposition A.6(2): `φ ≡ ψ ↔ ∀ A ∈ K, SatisfiesEquation A φ ψ`. -/
theorem prop_A_6_2 {R : SetFmlaRelation L P} {K : Set (Bundled.{max u w} L.Structure)}
    {orT : L.Term (Fin 2)} (hK : IsJoinSLBasedLogic R K orT) (φ ψ : L.Term P) :
    LogicEquiv R φ ψ ↔ ∀ A ∈ K, SatisfiesEquation A φ ψ := by
  rw [logicEquiv_iff, prop_A_6_1 hK, prop_A_6_1 hK]
  constructor
  · rintro ⟨h1, h2⟩ A hA
    rw [satisfiesEquation_iff]
    intro v
    let po := slPartialOrder orT (hK.1 A hA)
    exact po.le_antisymm _ _ (h1 A hA (Term.evalHom v)) (h2 A hA (Term.evalHom v))
  · intro h
    refine ⟨fun A hA k ↦ ?_, fun A hA k ↦ ?_⟩
    · have hsat := (satisfiesEquation_iff.mp (h A hA)) (fun p ↦ k (Term.var p))
      rw [← hom_apply_eq_realize k φ, ← hom_apply_eq_realize k ψ] at hsat
      dsimp only [slLe]
      rw [hsat]; exact (hK.1 A hA).1 (k ψ)
    · have hsat := (satisfiesEquation_iff.mp (h A hA)) (fun p ↦ k (Term.var p))
      rw [← hom_apply_eq_realize k φ, ← hom_apply_eq_realize k ψ] at hsat
      dsimp only [slLe]
      rw [← hsat]; exact (hK.1 A hA).1 (k φ)

/-- Proposition A.6(3): Every `R`-filter on an `L`-algebra `A` is upward closed wrt `≤^A`
(without even needing `A ∈ K`, since `R` is `∨`-semilattice based relative to `K`). -/
theorem prop_A_6_3 [Nontrivial P] {R : SetFmlaRelation L P}
    {K : Set (Bundled.{max u w} L.Structure)} {orT : L.Term (Fin 2)}
    (hK : IsJoinSLBasedLogic R K orT) {A : Type*} [L.Structure A]
    {F : Set A} (hF : F ∈ lFilters R A) {a b : A} (hab : slLe orT a b) (ha : a ∈ F) : b ∈ F := by
  classical
  obtain ⟨p, q, hpq⟩ := exists_pair_ne P
  let v : P → A := fun x ↦ if x = p then a else b
  let h : L.Term P →[L] A := Term.evalHom v
  have hderiv : R {Term.var p} (orT.applyBin (Term.var p) (Term.var q)) := by
    refine (prop_A_6_1 hK _ _).mpr fun B hB k ↦ ?_
    have hreal : k (orT.applyBin (Term.var p) (Term.var q)) =
        orT.realize ![k (Term.var p), k (Term.var q)] := by
      rw [hom_apply_eq_realize k, Term.realize_applyBin]
      rfl
    rw [hreal]
    have hB_sl := hK.1 B hB
    exact (hB_sl.2.1 _ _ _).trans (by rw [hB_sl.1])
  have him : h '' {Term.var p} ⊆ F := by
    rintro _ ⟨x, hx, rfl⟩
    rcases Set.mem_singleton_iff.mp hx with rfl
    simpa only [h, Term.evalHom_apply, Term.realize_var, v, ite_true] using ha
  have hmem := hF h hderiv him
  have hval : h (orT.applyBin (Term.var p) (Term.var q)) = b := by
    simp only [h, Term.evalHom_apply, Term.realize_applyBin, Term.realize_var, v, ite_true,
      ite_eq_right_iff.mpr fun heq ↦ absurd heq hpq.symm]
    exact hab
  simpa only [hval] using hmem

/-- Corollary A.7: Uniqueness of the variety `V(K)` relative to which `R` is join-semilattice
based (for infinite variable type `P` over an algebraic language). -/
theorem classHSP_eq_of_isJoinSLBasedLogic [L.IsAlgebraic] [Infinite P]
    {R : SetFmlaRelation L P}
    {K₁ K₂ : Set (Bundled.{max u w} L.Structure)} {orT₁ orT₂ : L.Term (Fin 2)}
    (h1 : IsJoinSLBasedLogic R K₁ orT₁) (h2 : IsJoinSLBasedLogic R K₂ orT₂) :
    classHSP K₁ = classHSP K₂ := by
  rw [← modelsFinEquations_finEquationalTheory_eq_classHSP K₁,
    ← modelsFinEquations_finEquationalTheory_eq_classHSP K₂]
  have hid : finEquationalTheory K₁ = finEquationalTheory K₂ := by
    ext ⟨n, s₁, s₂⟩
    simp only [mem_finEquationalTheory_iff]
    obtain ⟨f, hfg⟩ := exists_embedding_fin_to_infinite n P
    have hrel : ∀ {K : Set (Bundled.{max u w} L.Structure)},
        (∀ A ∈ K, SatisfiesEquation A s₁ s₂) ↔
          ∀ A ∈ K, SatisfiesEquation A (s₁.relabel f) (s₂.relabel f) := by
      intro K
      refine ⟨fun h A hA ↦ ?_, fun h A hA ↦ ?_⟩
      · rw [satisfiesEquation_iff]; intro u
        simpa only [Term.realize_relabel] using (satisfiesEquation_iff.mp (h A hA)) (u ∘ f)
      · rw [satisfiesEquation_iff]; intro v
        rcases hfg with rfl | ⟨g, hgf⟩
        · have hu := (satisfiesEquation_iff.mp (h A hA)) (fun _ ↦ s₁.realize v)
          simpa only [Term.realize_relabel, show (fun _ : P ↦ s₁.realize v) ∘ f = v from
            funext fun i ↦ Fin.elim0 i] using hu
        · have hstep := (satisfiesEquation_iff.mp (h A hA)) (v ∘ g)
          simpa only [Term.realize_relabel, Function.comp_assoc,
            show g ∘ f = id from funext hgf, Function.comp_id] using hstep
    rw [hrel, hrel, ← prop_A_6_2 h1, ← prop_A_6_2 h2]
  rw [hid]

/-- Proposition A.8(1): Every join-semilattice-based logic is selfextensional. -/
theorem prop_A_8_1 {R : SetFmlaRelation L P}
    {K : Set (Bundled.{max u w} L.Structure)} {orT : L.Term (Fin 2)}
    (hK : IsJoinSLBasedLogic R K orT) : IsSelfextensional R := by
  intro n f x y hxy
  refine (prop_A_6_2 hK _ _).mpr fun A hA ↦ ?_
  rw [satisfiesEquation_iff]; intro v
  simp only [Term.realize_func]
  congr 1; ext i
  exact (satisfiesEquation_iff.mp ((prop_A_6_2 hK (x i) (y i)).mp (hxy i) A hA)) v

/-- Proposition A.8(2): In any `∨`-semilattice-based logic, `orT` is a disjunction of `R`. -/
theorem prop_A_8_2 {R : SetFmlaRelation L P} {K : Set (Bundled.{max u w} L.Structure)}
    {orT : L.Term (Fin 2)} (hK : IsJoinSLBasedLogic R K orT) :
    IsDisjunctive R orT := by
  intro φ ψ χ
  refine (hK.2 φ ψ χ).trans ?_
  have hrhs := prop_A_6_1 hK (orT.applyBin φ ψ) χ
  refine ⟨fun h ↦ hrhs.mpr fun A hA k ↦ ?_, fun h A hA k ↦ ?_⟩
  · have hstep := h A hA k
    have hk_app : k (orT.applyBin φ ψ) = orT.realize ![k φ, k ψ] := by
      rw [hom_apply_eq_realize k, Term.realize_applyBin,
        ← hom_apply_eq_realize k φ, ← hom_apply_eq_realize k ψ]
    simpa only [hk_app] using hstep
  · have hstep := hrhs.mp h A hA k
    have hk_app : k (orT.applyBin φ ψ) = orT.realize ![k φ, k ψ] := by
      rw [hom_apply_eq_realize k, Term.realize_applyBin,
        ← hom_apply_eq_realize k φ, ← hom_apply_eq_realize k ψ]
    simpa only [hk_app] using hstep

/-- Proposition A.8(3): Two disjunction terms relative to which `R` is `∨`-semilattice based
are interderivable (`φ ∨ ψ ≡ φ ∨' ψ`). -/
theorem prop_A_8_3 {R : SetFmlaRelation L P} [IsConsequenceRelation R]
    {K₁ K₂ : Set (Bundled.{max u w} L.Structure)} {orT₁ orT₂ : L.Term (Fin 2)}
    (h1 : IsJoinSLBasedLogic R K₁ orT₁) (h2 : IsJoinSLBasedLogic R K₂ orT₂)
    (φ ψ : L.Term P) : LogicEquiv R (orT₁.applyBin φ ψ) (orT₂.applyBin φ ψ) := by
  have hd1 := prop_A_8_2 h1
  have hd2 := prop_A_8_2 h2
  have h1self := ((hd1 φ ψ (orT₁.applyBin φ ψ)).mpr
    (IsConsequenceRelation.refl (Set.mem_singleton _)))
  have h2self := ((hd2 φ ψ (orT₂.applyBin φ ψ)).mpr
    (IsConsequenceRelation.refl (Set.mem_singleton _)))
  exact ⟨(hd1 φ ψ _).mp h2self, (hd2 φ ψ _).mp h1self⟩

private theorem isJoinSLBasedLogic_singleton_lt {R : SetFmlaRelation L P}
    [IsConsequenceRelation R] (hself : IsSelfextensional R) {orT : L.Term (Fin 2)}
    (hdisj : IsDisjunctive R orT) :
    IsJoinSLBasedLogic R
      {Bundled.of (c := L.Structure) (LindenbaumTarskiAlgebra R hself)} orT := by
  let Fm := LindenbaumTarskiAlgebra R hself
  have hor_mk : ∀ a b : L.Term P,
      orT.realize ![ltMk R hself a, ltMk R hself b] = ltMk R hself (orT.applyBin a b) := by
    intro a b
    have hcomp : ![ltMk R hself a, ltMk R hself b] =
        ⇑(ltCongruence R hself).quotMk ∘ ![a, b] := by
      ext i; fin_cases i <;> rfl
    rw [hcomp, HomClass.realize_term (ltCongruence R hself).quotMk, Term.realize_term_eq_subst]
    rfl
  have hFm_sl : IsJoinSLAlg orT Fm := by
    refine ⟨fun x ↦ ?_, fun x y z ↦ ?_, fun x y ↦ ?_⟩
    · induction x using Quotient.ind with | _ a =>
      change orT.realize ![ltMk R hself a, ltMk R hself a] = ltMk R hself a
      rw [hor_mk]; exact (Quotient.sound (prop_A_2_idem hdisj a)).symm
    · induction x using Quotient.ind with | _ a =>
      induction y using Quotient.ind with | _ b =>
      induction z using Quotient.ind with | _ c =>
      change orT.realize ![ltMk R hself a, (orT.realize ![ltMk R hself b, ltMk R hself c])] =
        orT.realize ![(orT.realize ![ltMk R hself a, ltMk R hself b]), ltMk R hself c]
      rw [hor_mk, hor_mk, hor_mk, hor_mk]
      exact Quotient.sound (prop_A_2_assoc hdisj a b c)
    · induction x using Quotient.ind with | _ a =>
      induction y using Quotient.ind with | _ b =>
      change orT.realize ![ltMk R hself a, ltMk R hself b] =
        orT.realize ![ltMk R hself b, ltMk R hself a]
      rw [hor_mk, hor_mk]
      exact Quotient.sound (prop_A_2_comm hdisj a b)
  refine ⟨fun A hA ↦ by rcases Set.mem_singleton_iff.mp hA with rfl; exact hFm_sl, ?_⟩
  intro φ ψ χ
  refine ⟨fun ⟨hφ, hψ⟩ A hA k ↦ ?_, fun h ↦ ?_⟩
  · rcases Set.mem_singleton_iff.mp hA with rfl
    choose σ hσ using fun p ↦ (ltCongruence R hself).quotMk_surjective (k (Term.var p))
    have hk : ∀ t : L.Term P, k t = ltMk R hself (t.subst σ) := fun t ↦ by
      have hv : (fun p ↦ k (Term.var p)) = ⇑(ltCongruence R hself).quotMk ∘ σ :=
        funext fun p ↦ (hσ p).symm
      rw [hom_apply_eq_realize k, hv, HomClass.realize_term (ltCongruence R hself).quotMk,
        Term.realize_term_eq_subst]
      rfl
    rw [hk φ, hk ψ, hk χ]
    change slLe orT (orT.realize ![ltMk R hself (φ.subst σ), ltMk R hself (ψ.subst σ)])
      (ltMk R hself (χ.subst σ))
    dsimp only [slLe]
    rw [hor_mk, hor_mk]
    have hdis := (hdisj (φ.subst σ) (ψ.subst σ) (χ.subst σ)).mp
      ⟨deriv_subst R σ hφ, deriv_subst R σ hψ⟩
    have h2 := ((hdisj (orT.applyBin (φ.subst σ) (ψ.subst σ)) (χ.subst σ)
        (orT.applyBin (orT.applyBin (φ.subst σ) (ψ.subst σ)) (χ.subst σ))).mpr
      (IsConsequenceRelation.refl (Set.mem_singleton _))).2
    have hle : R {orT.applyBin (orT.applyBin (φ.subst σ) (ψ.subst σ)) (χ.subst σ)}
        (χ.subst σ) := (hdisj _ _ _).mp ⟨hdis, IsConsequenceRelation.refl (Set.mem_singleton _)⟩
    exact Quotient.sound ⟨hle, h2⟩
  · let k₀ : L.Term P →[L] Fm := (ltCongruence R hself).quotMk
    have hk₀ := h (Bundled.of (c := L.Structure) Fm) (Set.mem_singleton _) k₀
    have hk₀_apply : ∀ t : L.Term P, k₀ t = ltMk R hself t := fun _ ↦ rfl
    rw [hk₀_apply, hk₀_apply, hk₀_apply] at hk₀
    change orT.realize ![(orT.realize ![ltMk R hself φ, ltMk R hself ψ]), ltMk R hself χ] =
      ltMk R hself χ at hk₀
    rw [hor_mk, hor_mk] at hk₀
    change R {φ} χ ∧ R {ψ} χ
    rw [hdisj φ ψ χ]
    have h2 := ((hdisj (orT.applyBin φ ψ) χ (orT.applyBin (orT.applyBin φ ψ) χ)).mpr
      (IsConsequenceRelation.refl (Set.mem_singleton _))).1
    exact deriv_trans_singleton R h2 (Quotient.exact hk₀).1

/-- Proposition A.9: A consequence relation `R` is selfextensional and disjunctive for `orT` iff
it is join-semilattice based relative to `orT` and some class `K` (specifically `{Fm}`). -/
theorem prop_A_9 {R : SetFmlaRelation L P} [IsConsequenceRelation R]
    (orT : L.Term (Fin 2)) :
    (IsSelfextensional R ∧ IsDisjunctive R orT) ↔
      ∃ K : Set (Bundled.{max u w} L.Structure), IsJoinSLBasedLogic R K orT :=
  ⟨fun ⟨hself, hdisj⟩ ↦ ⟨_, isJoinSLBasedLogic_singleton_lt hself hdisj⟩,
   fun ⟨_, hK⟩ ↦ ⟨prop_A_8_1 hK, prop_A_8_2 hK⟩⟩

/-- Any selfextensional disjunctive logic `R` is join-semilattice based relative to its intrinsic
variety `K_L`. -/
theorem isJoinSLBasedLogic_intrinsicVariety {R : SetFmlaRelation L P} [IsConsequenceRelation R]
    (hself : IsSelfextensional R) {orT : L.Term (Fin 2)} (hdisj : IsDisjunctive R orT) :
    IsJoinSLBasedLogic R (intrinsicVariety R hself) orT :=
  isJoinSLBasedLogic_classHSP (isJoinSLBasedLogic_singleton_lt hself hdisj)

/-- Proposition A.10: If `R` is join-semilattice based relative to `orT` and `K`, then the
associated variety `V(L) = HSP(K)` coincides with the intrinsic variety `K_L`. -/
theorem prop_A_10 [L.IsAlgebraic] [Infinite P] {R : SetFmlaRelation L P}
    [IsConsequenceRelation R] {K : Set (Bundled.{max u w} L.Structure)} {orT : L.Term (Fin 2)}
    (hK : IsJoinSLBasedLogic R K orT) :
    classHSP K = intrinsicVariety R (prop_A_8_1 hK) :=
  classHSP_eq_of_isJoinSLBasedLogic hK
    (isJoinSLBasedLogic_singleton_lt (prop_A_8_1 hK) (prop_A_8_2 hK))

/-- A consequence relation `R` is super-compact if `Γ ⊢ φ → ∃ γ ∈ Γ, γ ⊢ φ`. -/
def IsSuperCompact (R : SetFmlaRelation L P) : Prop :=
  ∀ ⦃Γ : Set (L.Term P)⦄ ⦃φ : L.Term P⦄, R Γ φ → ∃ γ ∈ Γ, R {γ} φ

/-- Proposition A.11(1): In a super-compact join-semilattice-based logic, every principal upset
`↑a` in `A ∈ K` is an `R`-filter. -/
theorem prop_A_11_1 {R : SetFmlaRelation L P} {K : Set (Bundled.{max u w} L.Structure)}
    {orT : L.Term (Fin 2)} (hsc : IsSuperCompact R) (hK : IsJoinSLBasedLogic R K orT)
    {A : Bundled.{max u w} L.Structure} (hA : A ∈ K) (a : A) :
    {b : A | slLe orT a b} ∈ lFilters R A := by
  intro Γ φ h hΓ hsub
  obtain ⟨γ, hγΓ, hγφ⟩ := hsc hΓ
  have haγ : slLe orT a (h γ) := hsub ⟨γ, hγΓ, rfl⟩
  have hγφ_le : slLe orT (h γ) (h φ) := (prop_A_6_1 hK γ φ).mp hγφ A hA h
  exact (slPartialOrder orT (hK.1 A hA)).le_trans _ _ _ haγ hγφ_le

/-- Proposition A.11(2): If `R` is super-compact, selfextensional, and disjunctive, then
`Alg(L) = K_L`. -/
theorem prop_A_11_2 [L.IsAlgebraic] [Infinite P] {R : SetFmlaRelation L P}
    [IsConsequenceRelation R] (hsc : IsSuperCompact R) (hself : IsSelfextensional R)
    {orT : L.Term (Fin 2)} (hdisj : IsDisjunctive R orT) :
    algClass R = intrinsicVariety R hself := by
  refine Set.Subset.antisymm (algClass_subset_intrinsicVariety R hself) fun A hA a b hab ↦ ?_
  have hK := isJoinSLBasedLogic_intrinsicVariety hself hdisj
  let po := slPartialOrder orT (hK.1 A hA)
  have h1 : slLe orT a b := (hab {x | slLe orT a x} (prop_A_11_1 hsc hK hA a)).mp (po.le_refl a)
  have h2 : slLe orT b a := (hab {x | slLe orT b x} (prop_A_11_1 hsc hK hA b)).mpr (po.le_refl b)
  exact po.le_antisymm _ _ h1 h2

/-- For any super-compact join-semilattice-based logic `R` relative to `K`,
`V(L) = HSP(K) = Alg(L)` (`manuscript.tex` line 4060). -/
theorem classHSP_eq_algClass_of_isSuperCompact [L.IsAlgebraic] [Infinite P]
    {R : SetFmlaRelation L P} [IsConsequenceRelation R] (hsc : IsSuperCompact R)
    {K : Set (Bundled.{max u w} L.Structure)} {orT : L.Term (Fin 2)}
    (hK : IsJoinSLBasedLogic R K orT) :
    classHSP K = algClass R :=
  (prop_A_10 hK).trans (prop_A_11_2 hsc (prop_A_8_1 hK) (prop_A_8_2 hK)).symm

/-- Corollary A.12 (repaired Font–Jansana reduction version): If `R` is selfextensional,
disjunctive, and super-compact, then the Frege relation `≡_G` of any Font–Jansana full g-model
`(A, G)` is an `L`-congruence on `A`. (Under §2.1's literal `⊢ = ⊨_G`, this fails; see
`ErrataCounterexamples.lean`.) -/
theorem fregeRel_congr_of_isFontJansanaFull [L.IsAlgebraic] [Infinite P]
    {R : SetFmlaRelation L P} [IsConsequenceRelation R] (hsc : IsSuperCompact R)
    (hself : IsSelfextensional R) {orT : L.Term (Fin 2)} (hdisj : IsDisjunctive R orT)
    {A : Type (max u w)} [L.Structure A] {G : Set (Set A)}
    (hFJ : IsFontJansanaFullGModel R A G) : IsCongruenceRel L (fregeRel G) := by
  let θ := tarskiCongruence L G
  let B := Bundled.of (c := L.Structure) θ.Quotient
  have hBK : B ∈ intrinsicVariety R hself := by
    refine (mem_intrinsicVariety_iff R hself).mpr fun φ ψ hEq ↦ ?_
    rw [satisfiesEquation_iff]; intro v
    choose v₀ hv₀ using fun p ↦ θ.quotMk_surjective (v p)
    let hA : L.Term P →[L] A := Term.evalHom v₀
    have hmap : ∀ t : L.Term P, θ.quotMk (hA t) = t.realize v := fun t ↦ by
      have hv_eq : v = ⇑θ.quotMk ∘ fun p ↦ hA (Term.var p) := funext fun p ↦ (hv₀ p).symm
      rw [hv_eq, HomClass.realize_term θ.quotMk]
      rfl
    rw [← hmap φ, ← hmap ψ]
    refine Quotient.sound ?_
    intro t c
    classical
    have : Infinite (Set.univ \ (φ.vars ∪ ψ.vars) : Set P) :=
      ((Set.infinite_univ_iff.mpr inferInstance).sdiff
        ((term_vars_finite φ).union (term_vars_finite ψ))).to_subtype
    let embNat := Infinite.natEmbedding (Set.univ \ (φ.vars ∪ ψ.vars) : Set P)
    let emb : ℕ → P := fun n ↦ (embNat n).1
    have hemb_inj : Function.Injective emb := Subtype.val_injective.comp embNat.injective
    have hemb_notMem : ∀ n, emb n ∉ φ.vars ∪ ψ.vars := fun n ↦ (embNat n).2.2
    let δ₁ : L.Term P := t.subst (fun o ↦ Option.elim o φ (fun j ↦ Term.var (emb j)))
    let δ₂ : L.Term P := t.subst (fun o ↦ Option.elim o ψ (fun j ↦ Term.var (emb j)))
    have hδ_eqv : LogicEquiv R δ₁ δ₂ := by
      dsimp only [δ₁, δ₂]
      induction t with
      | var opt =>
        cases opt with
        | none => exact hEq
        | some j => exact (logicEquiv_equivalence R).refl _
      | func f ts ih => exact hself f ih
    let v' : P → A := fun p ↦ if h : ∃ j : ℕ, emb j = p then c h.choose else v₀ p
    have hv'_emb : ∀ j : ℕ, v' (emb j) = c j := fun j ↦ by
      dsimp only [v']
      split_ifs with h
      · exact congrArg c (hemb_inj h.choose_spec)
      · exact absurd ⟨j, rfl⟩ h
    have hv'_φ : φ.realize v' = hA φ := Term.realize_congr_vars fun p hp ↦ by
      dsimp only [v']
      split_ifs with h
      · exfalso; obtain ⟨j, rfl⟩ := h; exact hemb_notMem j (Or.inl hp)
      · rfl
    have hv'_ψ : ψ.realize v' = hA ψ := Term.realize_congr_vars fun p hp ↦ by
      dsimp only [v']
      split_ifs with h
      · exfalso; obtain ⟨j, rfl⟩ := h; exact hemb_notMem j (Or.inr hp)
      · rfl
    have hreal_t : ∀ (u : L.Term P),
        (t.subst (fun o ↦ Option.elim o u (fun j ↦ Term.var (emb j)))).realize v' =
          t.realize (fun o ↦ Option.elim o (u.realize v') c) := fun u ↦ by
      rw [Term.realize_subst]
      congr 1; ext opt
      cases opt with
      | none => rfl
      | some j => exact hv'_emb j
    have ht₁ : δ₁.realize v' = t.realize (fun o ↦ Option.elim o (hA φ) c) := by
      rw [← hv'_φ]; exact hreal_t φ
    have ht₂ : δ₂.realize v' = t.realize (fun o ↦ Option.elim o (hA ψ) c) := by
      rw [← hv'_ψ]; exact hreal_t ψ
    intro F hFG
    have hFL := hFJ.1.1.2 hFG
    let hEv := Term.evalHom (L := L) (M := A) v'
    have h1 : hEv δ₁ ∈ F → hEv δ₂ ∈ F := fun hmem ↦ hFL hEv hδ_eqv.1 (by
      simpa only [Set.image_singleton, Set.singleton_subset_iff] using hmem)
    have h2 : hEv δ₂ ∈ F → hEv δ₁ ∈ F := fun hmem ↦ hFL hEv hδ_eqv.2 (by
      simpa only [Set.image_singleton, Set.singleton_subset_iff] using hmem)
    rw [← ht₁, ← ht₂]
    exact ⟨h1, h2⟩
  have hBalg : B ∈ algClass R := by
    rw [prop_A_11_2 hsc hself hdisj]; exact hBK
  have hconB : IsCongruenceRel L (fregeRel (lFilters R B)) := by
    refine ⟨fregeRel_equivalence _, fun f x y hxy ↦ ?_⟩
    have heq : x = y := funext fun i ↦ hBalg (x i) (y i) (hxy i)
    rw [heq]; exact (fregeRel_equivalence _).refl _
  exact (strictSurjHom_fregeRel_congr_iff θ.quotMk θ.quotMk_surjective G
    (lFilters R B) hFJ.2.symm).mpr hconB

end DisjunctiveLogics

end Papers.arxiv_2403_03148
