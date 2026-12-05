module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Krystyna Mruczek-Nasieniewska, Mateusz
   Klonowski, "Decomposition of P{\l}onka sums into direct systems", arXiv:2402.14681,
   https://arxiv.org/abs/2402.14681. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_14681.DecompositionTheorem

import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.ZMod.Basic

/-!
# Errata Counterexamples and Joint Non-Vacuity Witnesses

This module provides joint non-vacuity witnesses for the standing assumptions of
`IsolatedAlgebras`, `PlonkaHomomorphism`, and `DecompositionTheorem`, together with formal
counterexamples (under standard Lean axioms) for three source discrepancies in
Mruczek-Nasieniewska and Klonowski, *Decomposition of Płonka sums into direct systems*
(`arXiv:2402.14681`).

## Main declarations

- `finite_isoSub_of_finite`, `zmod2Add_hasArityGE2`, `standing_assumptions_joint_nonvacuity`:
  finiteness of `IsoSub` for finite carriers and joint non-vacuity witness via `BoolTwoPlonkaSum`.
- `zmod2Add_isoSub_subsingleton`, `zmod2Add_isolatedSystem_isEmpty`,
  `first_decomposition_thm_unrepaired_counterexample`,
  `not_first_decomposition_thm_unrepaired`,
  `wn_decomposition_1_unrepaired_counterexample`,
  `wn_decomposition_2_unrepaired_counterexample`: refutations on `(ZMod 2, +)`.
- `A3Counterexample`, `A3TrivialSum`, `a3TrivialSumFullFrame`,
  `fa_ds_eq_saf_part3_unrepaired_counterexample`: refutation on the 1-element direct system of `A₃`.
- `A2Raw`, `a2Raw_meet_not_comm`, `a2Raw_fails_plonkaSum_formula`,
  `a2Raw_not_equiv_directSystemSum`, `A2Repaired`, `a2RepairedEquivDirectSystemSum`:
  refutation and repair for the raw meet table of `A₂`.

## Source correspondence

- Fact 17.3 (`fa:DS=SAF` part 3, `main.tex:493`): `fa_ds_eq_saf_part3_unrepaired_counterexample`.
- Theorem 25 (`pierwsze twierdzenie o dekompozycji`, `main.tex:736`) and Corollaries 27–28
  (`wn:decomposition`, `main.tex:787–793`): `first_decomposition_thm_unrepaired_counterexample`,
  `not_first_decomposition_thm_unrepaired`, `wn_decomposition_1_unrepaired_counterexample`,
  `wn_decomposition_2_unrepaired_counterexample`.
- Example 30 (`Przyklad2`, Table `Def.oper.A2`, `main.tex:2007`): `A2Raw`, `a2Raw_meet_not_comm`,
  `a2Raw_fails_plonkaSum_formula`, `a2Raw_not_equiv_directSystemSum`, `A2Repaired`,
  `a2RepairedEquivDirectSystemSum`.

## Formalization notes

Documents and formally refutes items 1–3 of `README.md#formalization-notes` under all standing
assumptions and standard Lean axioms; the repaired theorems are proved in `IsolatedAlgebras`,
`DecompositionTheorem`, and `AppendixExamples`.
-/

public section

universe u v w

namespace Papers.arxiv_2402_14681

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure

section NonVacuity

/-- Any algebra with a finite carrier has only finitely many isolated subalgebras. -/
theorem finite_isoSub_of_finite {L : Language.{u, v}} {M : Type w} [L.Structure M] [Finite M] :
    Finite (IsoSub L M) :=
  Finite.of_injective (fun B : IsoSub L M ↦ (B : Set M)) SetLike.coe_injective

local instance instFiniteIsoSubOfFinite {L : Language.{u, v}} {M : Type w}
    [L.Structure M] [Finite M] : Finite (IsoSub L M) :=
  finite_isoSub_of_finite

/-- `zmod2AddLanguage` has a binary operation symbol, hence satisfies `HasArityGE2`. -/
theorem zmod2Add_hasArityGE2 : HasArityGE2 zmod2AddLanguage :=
  ⟨2, le_rfl, ⟨PUnit.unit⟩⟩

attribute [local instance] FirstOrder.Language.instZMod2AddStructure

/-- Two-component Płonka sum over `Fin 2` of two copies of `(ZMod 2, +)` with identity
transition homomorphisms. -/
abbrev BoolTwoPlonkaSum : Type :=
  PlonkaSum (L := zmod2AddLanguage) (ι := Fin 2)
    (fun _ ↦ ZMod 2) (fun _ _ _ ↦ Hom.id zmod2AddLanguage (ZMod 2))

/-- `BoolTwoPlonkaSum` admits a system of isolated algebras. -/
theorem boolTwoPlonkaSum_nonempty_isolatedSystem :
    Nonempty (IsolatedSystem zmod2Add_hasArityGE2 BoolTwoPlonkaSum) :=
  first_decomposition_thm_repaired zmod2Add_hasArityGE2 boolTwoPlonkaSum_isNontrivialPlonkaSum

/-- Joint non-vacuity witness for the standing assumptions of `IsolatedAlgebras`,
`PlonkaHomomorphism`, and `DecompositionTheorem`, realized on the 4-element algebra
`BoolTwoPlonkaSum`. -/
theorem standing_assumptions_joint_nonvacuity :
    ∃ (L : Language.{0, 0}) (_ : L.IsAlgebraic) (_ : IsEmpty L.Constants)
      (hAr : HasArityGE2 L) (M : Type) (_ : L.Structure M) (_ : Nonempty M)
      (_ : Finite (IsoSub L M)),
      IsNontrivialPlonkaSum L M ∧ Nonempty (IsolatedSystem hAr M) :=
  ⟨zmod2AddLanguage, inferInstance, inferInstance, zmod2Add_hasArityGE2,
    BoolTwoPlonkaSum, inferInstance, inferInstance, finite_isoSub_of_finite,
    boolTwoPlonkaSum_isNontrivialPlonkaSum, boolTwoPlonkaSum_nonempty_isolatedSystem⟩

end NonVacuity

section Erratum2ZMod2

local instance instFiniteIsoSubZMod2 {L : Language.{u, v}} {M : Type w}
    [L.Structure M] [Finite M] : Finite (IsoSub L M) :=
  finite_isoSub_of_finite

attribute [local instance] FirstOrder.Language.instZMod2AddStructure

/-- Every isolated subalgebra of `(ZMod 2, +)` equals `⊤`. -/
theorem zmod2Add_isoSub_eq_top (B : IsoSub zmod2AddLanguage (ZMod 2)) : B = ⊤ := by
  by_contra hne
  obtain ⟨x, hx⟩ := B.isIsolated.nonempty
  obtain ⟨y, hy⟩ : ∃ y : ZMod 2, y ∉ B := by
    by_contra hall
    push Not at hall
    exact hne (IsoSub.ext (by ext z; exact ⟨fun _ ↦ trivial, fun _ ↦ hall z⟩))
  have hxy : x ≠ y := fun h ↦ hy (h ▸ hx)
  have hcover : ∀ z : ZMod 2, z = x ∨ z = y := fun z ↦ by
    fin_cases x <;> fin_cases y <;> fin_cases z <;>
      first | exact absurd rfl hxy | exact Or.inl rfl | exact Or.inr rfl
  have hB_eq : ∀ z : ZMod 2, z ∈ B ↔ z = x := fun z ↦ by
    rcases hcover z with rfl | rfl
    · exact ⟨fun _ ↦ rfl, fun _ ↦ hx⟩
    · exact ⟨fun h ↦ (hy h).elim, fun h ↦ (hxy h.symm).elim⟩
  let F : IsolatedFrame zmod2AddLanguage (ZMod 2) :=
    { carrier := {B, ⊤}
      nontrivial := ⟨B, Or.inl rfl, ⊤, Or.inr rfl, hne⟩
      exists_sup := by
        intro a ha b hb
        rcases ha with ha | ha <;> rcases hb with hb | hb <;> rw [ha, hb]
        · exact ⟨B, Or.inl rfl, le_rfl, le_rfl, fun _ _ h _ ↦ h⟩
        · exact ⟨⊤, Or.inr rfl, le_top, le_rfl, fun _ _ _ h ↦ h⟩
        · exact ⟨⊤, Or.inr rfl, le_rfl, le_top, fun _ _ h _ ↦ h⟩
        · exact ⟨⊤, Or.inr rfl, le_rfl, le_rfl, fun _ _ h _ ↦ h⟩
      top_mem := Or.inr rfl
      iInf_mem := fun {m} f C hC ↦ by
        by_cases hBmem : ∃ r : Fin (m + 1), (f r).1 = B
        · obtain ⟨r₀, hr₀⟩ := hBmem
          refine Or.inl (SetLike.coe_injective (Set.ext fun z ↦ ?_))
          rw [hC, Set.mem_iInter]
          refine ⟨fun hz ↦ by have hz' := hz r₀; rwa [hr₀] at hz', fun hz r ↦ ?_⟩
          rcases (f r).2 with hEq | hEq
          · rwa [hEq]
          · rw [hEq]; trivial
        · push Not at hBmem
          refine Or.inr (SetLike.coe_injective (Set.ext fun z ↦ ?_))
          rw [hC, Set.mem_iInter]
          refine ⟨fun _ ↦ trivial, fun _ r ↦ ?_⟩
          rcases (f r).2 with hEq | hEq
          · exact (hBmem r hEq).elim
          · rw [hEq]; trivial }
  have hnotTopLeB : ¬((⊤ : IsoSub zmod2AddLanguage (ZMod 2)) ≤ B) := fun h ↦ hy (h trivial)
  have hcomp_B : ∀ i : F.Elem, i.1 = B →
      ∀ z : ZMod 2, z ∈ F.compSub zmod2Add_hasArityGE2 i ↔ z = x := by
    intro i hi z
    rw [F.mem_compSub_iff]
    refine ⟨fun hz ↦ (hB_eq z).mp (hi ▸ hz.1), ?_⟩
    rintro rfl
    refine ⟨hi ▸ hx, fun j hji _ ↦ ?_⟩
    rcases j.2 with hj | hj
    · exact (ne_of_lt hji) (Subtype.ext (hj.trans hi.symm))
    · have hle : j.1 ≤ i.1 := le_of_lt hji
      rw [hj, hi] at hle
      exact hnotTopLeB hle
  have hcomp_top : ∀ i : F.Elem, i.1 = ⊤ →
      ∀ z : ZMod 2, z ∈ F.compSub zmod2Add_hasArityGE2 i ↔ z = y := by
    intro i hi z
    rw [F.mem_compSub_iff]
    constructor
    · rintro ⟨_, hmin⟩
      rcases hcover z with rfl | rfl
      · let iB : F.Elem := ⟨B, Or.inl rfl⟩
        have hlt : iB < i := lt_of_le_of_ne (fun _ _ ↦ hi ▸ trivial)
          fun heq ↦ hne ((congrArg Subtype.val heq).trans hi)
        exact (hmin iB hlt hx).elim
      · rfl
    · rintro rfl
      refine ⟨hi ▸ trivial, fun j hji hjy ↦ ?_⟩
      rcases j.2 with hj | hj
      · exact hy (hj ▸ hjy)
      · exact (ne_of_lt hji) (Subtype.ext (hj.trans hi.symm))
  have hsub_comp : ∀ i : F.Elem, Subsingleton (F.compSub zmod2Add_hasArityGE2 i) := fun i ↦
    ⟨fun u v ↦ Subtype.ext (by
      rcases i.2 with hi | hi
      · rw [(hcomp_B i hi u.1).mp u.2, (hcomp_B i hi v.1).mp v.2]
      · rw [(hcomp_top i hi u.1).mp u.2, (hcomp_top i hi v.1).mp v.2])⟩
  let mkHom : ∀ ⦃i j : F.Elem⦄, i ≤ j →
      F.compSub zmod2Add_hasArityGE2 i →[zmod2AddLanguage] F.compSub zmod2Add_hasArityGE2 j :=
    fun _ j _ ↦
      let _ := hsub_comp j
      let yj : F.compSub zmod2Add_hasArityGE2 j :=
        ⟨(F.compSub_nonempty zmod2Add_hasArityGE2 j).choose,
          (F.compSub_nonempty zmod2Add_hasArityGE2 j).choose_spec⟩
      { toFun := fun _ ↦ yj
        map_fun' := fun _ _ ↦ Subsingleton.elim _ _
        map_rel' := fun r _ ↦ isEmptyElim r }
  have hds : DirectedSystem (fun i ↦ F.compSub zmod2Add_hasArityGE2 i) (fun _ _ h ↦ mkHom h) :=
    { map_self := fun i _ ↦ let _ := hsub_comp i; Subsingleton.elim _ _
      map_map := fun k _ _ _ _ _ ↦ let _ := hsub_comp k; Subsingleton.elim _ _ }
  have hph : ∀ {i j : F.Elem} (hij : i ≤ j),
      IsPHom (F.compSub zmod2Add_hasArityGE2) (mkHom hij) := by
    intro i j hij
    refine ⟨hij, ?_, ?_⟩
    · rintro rfl u
      let _ := hsub_comp i
      exact congrArg Subtype.val (Subsingleton.elim (mkHom hij u) u)
    intro hlt n fn a ⟨k, hjk, hak⟩
    have hiB : i.1 = B := i.2.resolve_right fun hi ↦ by
      rcases j.2 with hj | hj
      · have hle : i.1 ≤ j.1 := le_of_lt hlt
        rw [hi, hj] at hle
        exact hnotTopLeB hle
      · exact (ne_of_lt hlt) (Subtype.ext (hi.trans hj.symm))
    have hjtop : j.1 = ⊤ := j.2.resolve_left fun hj ↦
      (ne_of_lt hlt) (Subtype.ext (hiB.trans hj.symm))
    have hktop : k.1 = ⊤ := k.2.resolve_left fun hk ↦ by
      have hle : j.1 ≤ k.1 := hjk
      rw [hjtop, hk] at hle
      exact hnotTopLeB hle
    have hpiece_mem : ∀ r : Fin n,
        piecewiseFun (mkHom hij) (a r) ∈ F.compSub zmod2Add_hasArityGE2 j := fun r ↦ by
      by_cases hr : a r ∈ F.compSub zmod2Add_hasArityGE2 i
      · rw [piecewiseFun_of_mem _ hr]
        exact (mkHom hij ⟨a r, hr⟩).2
      · rw [piecewiseFun_of_not_mem _ hr]
        have har_y : a r = y := (hcover (a r)).resolve_left
          fun h ↦ hr ((hcomp_B i hiB (a r)).mpr h)
        exact (hcomp_top j hjtop (a r)).mpr har_y
    have hrhs_y : funMap fn (fun r ↦ piecewiseFun (mkHom hij) (a r)) = y :=
      (hcomp_top j hjtop _).mp ((F.compSub zmod2Add_hasArityGE2 j).fun_mem fn _ hpiece_mem)
    exact ((hcomp_top k hktop _).mp hak).trans hrhs_y.symm
  let S : IsolatedSystem zmod2Add_hasArityGE2 (ZMod 2) :=
    { frame := F
      hom := mkHom
      sound := isSoundPHomSet_of_directedSystem_isPHom zmod2Add_hasArityGE2 F mkHom hds hph }
  exact not_zmod2Add_isNontrivialPlonkaSum (decomposition_thm S).2.2

/-- `(ZMod 2, +)` has only one isolated subalgebra (`⊤`), hence `IsoSub` is a subsingleton. -/
theorem zmod2Add_isoSub_subsingleton : Subsingleton (IsoSub zmod2AddLanguage (ZMod 2)) :=
  ⟨fun A B ↦ (zmod2Add_isoSub_eq_top A).trans (zmod2Add_isoSub_eq_top B).symm⟩

/-- `(ZMod 2, +)` admits no system of isolated algebras. -/
theorem zmod2Add_isolatedSystem_isEmpty :
    IsEmpty (IsolatedSystem zmod2Add_hasArityGE2 (ZMod 2)) := by
  refine ⟨fun S ↦ ?_⟩
  obtain ⟨A, _, B, _, hne⟩ := S.frame.nontrivial
  exact hne (zmod2Add_isoSub_subsingleton.elim A B)

/-- Left projection `(a, b) ↦ a` is a (trivial) partition function on `(ZMod 2, +)`. -/
theorem zmod2Add_projLeft_isPartitionFunction :
    IsPartitionFunction zmod2AddLanguage (ZMod 2) (fun a _ ↦ a) where
  assoc _ _ _ := rfl
  idem _ := rfl
  comm_right _ _ _ := rfl
  map_fun_left _ _ _ := rfl
  map_fun_right _ _ _ := rfl
  absorb _ _ _ := rfl
  diag_right _ _ := rfl

/-- `(ZMod 2, +)` is a Płonka sum yet admits no `IsolatedSystem`, refuting the unrepaired
implication without non-triviality (see `README.md#formalization-notes`). -/
theorem first_decomposition_thm_unrepaired_counterexample :
    IsPlonkaSum zmod2AddLanguage (ZMod 2) ∧
      IsEmpty (IsolatedSystem zmod2Add_hasArityGE2 (ZMod 2)) :=
  ⟨zmod2Add_isPlonkaSum, zmod2Add_isolatedSystem_isEmpty⟩

/-- Negation of the unrepaired implication `IsPlonkaSum → Nonempty IsolatedSystem` on
`(ZMod 2, +)`. -/
theorem not_first_decomposition_thm_unrepaired :
    ¬(IsPlonkaSum zmod2AddLanguage (ZMod 2) →
      Nonempty (IsolatedSystem zmod2Add_hasArityGE2 (ZMod 2))) := fun h ↦
  zmod2Add_isolatedSystem_isEmpty.false (h zmod2Add_isPlonkaSum).some

/-- Refutation on `(ZMod 2, +)` of the unrepaired equivalence between being a Płonka sum and
admitting an `IsolatedSystem` (see `README.md#formalization-notes`). -/
theorem wn_decomposition_1_unrepaired_counterexample :
    ¬(IsPlonkaSum zmod2AddLanguage (ZMod 2) ↔
      Nonempty (IsolatedSystem zmod2Add_hasArityGE2 (ZMod 2))) := fun h ↦
  zmod2Add_isolatedSystem_isEmpty.false (h.mp zmod2Add_isPlonkaSum).some

/-- Refutation on `(ZMod 2, +)` of the unrepaired equivalence between admitting an `IsolatedSystem`
and admitting a partition function (see `README.md#formalization-notes`). -/
theorem wn_decomposition_2_unrepaired_counterexample :
    ¬(Nonempty (IsolatedSystem zmod2Add_hasArityGE2 (ZMod 2)) ↔
      ∃ f : ZMod 2 → ZMod 2 → ZMod 2, IsPartitionFunction zmod2AddLanguage (ZMod 2) f) := fun h ↦
  zmod2Add_isolatedSystem_isEmpty.false
    (h.mpr ⟨fun a _ ↦ a, zmod2Add_projLeft_isPartitionFunction⟩).some

end Erratum2ZMod2

section BoolOpLanguage

/-- Function symbols for the `(∨, ∧, ')` algebraic language. -/
inductive ErrataBoolFunc : ℕ → Type
  | meet : ErrataBoolFunc 2
  | join : ErrataBoolFunc 2
  | compl : ErrataBoolFunc 1
deriving DecidableEq

/-- First-order algebraic language with binary `∧`, `∨` and unary `'`. -/
@[expose] def errataBoolLang : Language.{0, 0} where
  Functions := ErrataBoolFunc
  Relations _ := Empty

instance : errataBoolLang.IsAlgebraic := fun _ ↦ inferInstanceAs (IsEmpty Empty)

instance : IsEmpty errataBoolLang.Constants := ⟨fun f ↦ nomatch f⟩

/-- Binary meet symbol `∧` typed as an `errataBoolLang` function symbol. -/
abbrev errataMeet : errataBoolLang.Functions 2 := ErrataBoolFunc.meet

/-- Binary join symbol `∨` typed as an `errataBoolLang` function symbol. -/
abbrev errataJoin : errataBoolLang.Functions 2 := ErrataBoolFunc.join

/-- Unary complement symbol `'` typed as an `errataBoolLang` function symbol. -/
abbrev errataCompl : errataBoolLang.Functions 1 := ErrataBoolFunc.compl

/-- `errataBoolLang` has binary operation symbols, hence satisfies `HasArityGE2`. -/
theorem errataBoolLang_hasArityGE2 : HasArityGE2 errataBoolLang :=
  ⟨2, le_rfl, ⟨errataMeet⟩⟩

end BoolOpLanguage

section Erratum1A3

local instance instFiniteIsoSubA3 {L : Language.{u, v}} {M : Type w}
    [L.Structure M] [Finite M] : Finite (IsoSub L M) :=
  finite_isoSub_of_finite

/-- Four-element carrier `{a, b, c, d}` for the Boolean-signature algebra `A₃`. -/
@[ext]
structure A3Counterexample where
  /-- Element index (`0 = a`, `1 = b`, `2 = c`, `3 = d`). -/
  val : Fin 4
deriving DecidableEq, Fintype

namespace A3Counterexample

/-- Element `a` (`0`) of `A₃`. -/
@[expose] def a : A3Counterexample := ⟨0⟩
/-- Element `b` (`1`) of `A₃`. -/
@[expose] def b : A3Counterexample := ⟨1⟩
/-- Element `c` (`2`) of `A₃`. -/
@[expose] def c : A3Counterexample := ⟨2⟩
/-- Element `d` (`3`) of `A₃`. -/
@[expose] def d : A3Counterexample := ⟨3⟩

instance : Nonempty A3Counterexample := ⟨a⟩

/-- Meet operation `∧` of `A3Counterexample`. -/
@[expose] def meetOp (x y : A3Counterexample) : A3Counterexample :=
  match x.val, y.val with
  | 0, 0 => a | 0, 1 => a | 1, 0 => a | 1, 1 => b | 3, 3 => d | _, _ => c

/-- Join operation `∨` of `A3Counterexample`. -/
@[expose] def joinOp (x y : A3Counterexample) : A3Counterexample :=
  match x.val, y.val with
  | 0, 0 => a | 0, 1 => b | 1, 0 => b | 1, 1 => b | 3, _ => d | _, 3 => d | _, _ => c

/-- Unary operation `'` of `A3Counterexample`. -/
@[expose] def complOp (x : A3Counterexample) : A3Counterexample :=
  match x.val with | 0 => b | 1 => a | 2 => d | 3 => c

/-- Algebraic operations on `A3Counterexample`. -/
instance instStructure : errataBoolLang.Structure A3Counterexample where
  funMap {_} fn x :=
    match fn with
    | .meet => meetOp (x 0) (x 1)
    | .join => joinOp (x 0) (x 1)
    | .compl => complOp (x 0)
  RelMap r _ := isEmptyElim r

private lemma meetOp_ab_iff (x y : A3Counterexample) :
    (meetOp x y = a ∨ meetOp x y = b) → (x = a ∨ x = b) ∧ (y = a ∨ y = b) := by
  rcases x with ⟨v0⟩; rcases y with ⟨v1⟩
  fin_cases v0 <;> fin_cases v1 <;> decide

private lemma joinOp_ab_iff (x y : A3Counterexample) :
    (joinOp x y = a ∨ joinOp x y = b) → (x = a ∨ x = b) ∧ (y = a ∨ y = b) := by
  rcases x with ⟨v0⟩; rcases y with ⟨v1⟩
  fin_cases v0 <;> fin_cases v1 <;> decide

private lemma complOp_ab_iff (x : A3Counterexample) :
    (complOp x = a ∨ complOp x = b) → (x = a ∨ x = b) := by
  rcases x with ⟨v0⟩
  fin_cases v0 <;> decide

/-- Subalgebra `{a, b}` of `A₃`. -/
def subAB : errataBoolLang.Substructure A3Counterexample where
  carrier := {x | x = a ∨ x = b}
  fun_mem {_} fn x hx := by
    cases fn with
    | meet =>
      rcases hx 0 with h0 | h0 <;> rcases hx 1 with h1 | h1 <;>
        simp [funMap, h0, h1, meetOp, a, b]
    | join =>
      rcases hx 0 with h0 | h0 <;> rcases hx 1 with h1 | h1 <;>
        simp [funMap, h0, h1, joinOp, a, b]
    | compl =>
      rcases hx 0 with h0 | h0 <;> simp [funMap, h0, complOp, a, b]

/-- `{a, b}` is an isolated subalgebra of `A₃`. -/
theorem subAB_isIsolated : IsIsolated errataBoolLang subAB := by
  refine isIsolated_of_mem_of_funMap_mem ⟨a, Or.inl rfl⟩ ?_
  intro n fn x hmem i
  cases fn with
  | meet =>
    have h := meetOp_ab_iff (x 0) (x 1) hmem
    match i with | 0 => exact h.1 | 1 => exact h.2
  | join =>
    have h := joinOp_ab_iff (x 0) (x 1) hmem
    match i with | 0 => exact h.1 | 1 => exact h.2
  | compl =>
    match i with | 0 => exact complOp_ab_iff (x 0) hmem

/-- Isolated subalgebra `{a, b}` packaged as `IsoSub`. -/
def isoSubAB : IsoSub errataBoolLang A3Counterexample :=
  ⟨subAB, subAB_isIsolated⟩

/-- Every isolated subalgebra of `A₃` is either `{a, b}` or `⊤`. -/
theorem isoSub_eq_subAB_or_top (B : IsoSub errataBoolLang A3Counterexample) :
    B = isoSubAB ∨ B = ⊤ := by
  have hcompl : ∀ x : A3Counterexample, x ∈ B → complOp x ∈ B := fun x hx ↦
    B.toSubstructure.fun_mem errataCompl ![x] (fun i ↦ by fin_cases i; exact hx)
  have hab : a ∈ B ↔ b ∈ B := ⟨fun h ↦ hcompl a h, fun h ↦ hcompl b h⟩
  have hcd : c ∈ B ↔ d ∈ B := ⟨fun h ↦ hcompl c h, fun h ↦ hcompl d h⟩
  by_cases hc : c ∈ B
  · right
    have hd : d ∈ B := hcd.mp hc
    have ha : a ∈ B := by
      have hmeet : funMap (L := errataBoolLang) errataMeet ![a, c] ∈ B := by
        simpa [funMap, meetOp, a, c] using hc
      exact B.isIsolated.mem_of_funMap_mem errataMeet ![a, c] hmeet 0
    have hb : b ∈ B := hab.mp ha
    refine IsoSub.ext (by
      ext ⟨v⟩
      fin_cases v
      · exact ⟨fun _ ↦ trivial, fun _ ↦ ha⟩
      · exact ⟨fun _ ↦ trivial, fun _ ↦ hb⟩
      · exact ⟨fun _ ↦ trivial, fun _ ↦ hc⟩
      · exact ⟨fun _ ↦ trivial, fun _ ↦ hd⟩)
  · left
    have hd : d ∉ B := fun h ↦ hc (hcd.mpr h)
    obtain ⟨⟨v⟩, hv⟩ := B.isIsolated.nonempty
    have ha : a ∈ B := by
      fin_cases v
      · exact hv
      · exact hab.mpr hv
      · exact (hc hv).elim
      · exact (hd hv).elim
    have hb : b ∈ B := hab.mp ha
    refine IsoSub.ext (by
      ext ⟨w⟩
      fin_cases w
      · exact ⟨fun _ ↦ Or.inl rfl, fun _ ↦ ha⟩
      · exact ⟨fun _ ↦ Or.inr rfl, fun _ ↦ hb⟩
      · exact ⟨fun h ↦ (hc h).elim, fun h ↦ by rcases h with h | h <;> cases h⟩
      · exact ⟨fun h ↦ (hd h).elim, fun h ↦ by rcases h with h | h <;> cases h⟩)

end A3Counterexample

/-- One-element direct system over `ι := Unit` with single component `A₃`. -/
abbrev A3TrivialSum : Type :=
  PlonkaSum (L := errataBoolLang) (ι := Unit)
    (fun _ ↦ A3Counterexample) (fun _ _ _ ↦ Hom.id errataBoolLang A3Counterexample)

/-- `A3TrivialSum` is `errataBoolLang`-isomorphic to `A₃`. -/
noncomputable def a3TrivialSumEquiv : A3TrivialSum ≃[errataBoolLang] A3Counterexample where
  toFun x := x.snd
  invFun y := PlonkaSum.mk' () y
  left_inv x := by rcases x with ⟨⟨⟨⟩, y⟩⟩; rfl
  right_inv _ := rfl
  map_fun' {n} fn x := by
    cases n with
    | zero => exact isEmptyElim fn
    | succ k => rfl
  map_rel' r _ := isEmptyElim r

/-- Isolated subalgebra of `A3TrivialSum` corresponding to `{a, b} ⊆ A₃`. -/
noncomputable def a3TrivialSumSubAB : IsoSub errataBoolLang A3TrivialSum where
  toSubstructure := A3Counterexample.subAB.comap a3TrivialSumEquiv.toHom
  isIsolated := isIsolated_of_mem_of_funMap_mem
    ⟨PlonkaSum.mk' () A3Counterexample.a, Or.inl rfl⟩
    fun {n} fn x hmem i ↦ by
      have hmap : funMap fn (fun r ↦ a3TrivialSumEquiv (x r)) ∈ A3Counterexample.subAB := by
        have h := a3TrivialSumEquiv.map_fun fn x
        exact h ▸ hmem
      exact A3Counterexample.subAB_isIsolated.mem_of_funMap_mem fn _ hmap i

/-- The full family `Set.univ` of all isolated subalgebras of `A3TrivialSum` forms an
`IsolatedFrame`, witnessing that the 1-element direct system over `A₃` admits an isolated frame. -/
noncomputable def a3TrivialSumFullFrame : IsolatedFrame errataBoolLang A3TrivialSum :=
  IsolatedFrame.mkOfFinite Set.univ
    (⟨a3TrivialSumSubAB, trivial, ⊤, trivial, fun h ↦ by
      have hc : PlonkaSum.mk' () A3Counterexample.c ∈ a3TrivialSumSubAB := h ▸ trivial
      rcases hc with hc | hc <;> exact absurd (congrArg A3Counterexample.val hc) (by decide)⟩)
    trivial
    (fun _ _ _ ↦ trivial)

/-- Counterexample showing that omitting index nontriviality breaks the cone-frame claim: for the
1-element direct system (`ι := Unit`) over `A₃`, the Płonka sum admits the isolated frame
`a3TrivialSumFullFrame`, yet `Set.range coneIsoSub` is subsingleton and cannot be the carrier of
any `IsolatedFrame`. -/
theorem fa_ds_eq_saf_part3_unrepaired_counterexample :
    Nonempty (IsolatedFrame errataBoolLang A3TrivialSum) ∧
      ¬(Set.range (coneIsoSub (L := errataBoolLang) (ι := Unit)
        (G := fun _ ↦ A3Counterexample)
        (f := fun _ _ _ ↦ Hom.id errataBoolLang A3Counterexample))).Nontrivial ∧
      ¬∃ F : IsolatedFrame errataBoolLang A3TrivialSum,
        F.carrier = Set.range (coneIsoSub (L := errataBoolLang) (ι := Unit)
          (G := fun _ ↦ A3Counterexample)
          (f := fun _ _ _ ↦ Hom.id errataBoolLang A3Counterexample)) := by
  have hnotnt : ¬(Set.range (coneIsoSub (L := errataBoolLang) (ι := Unit)
      (G := fun _ ↦ A3Counterexample)
      (f := fun _ _ _ ↦ Hom.id errataBoolLang A3Counterexample))).Nontrivial := by
    rintro ⟨_, ⟨i, rfl⟩, _, ⟨j, rfl⟩, hne⟩
    exact hne (congrArg _ (Subsingleton.elim i j))
  refine ⟨⟨a3TrivialSumFullFrame⟩, hnotnt, ?_⟩
  rintro ⟨F, hF⟩
  obtain ⟨X, hX, Y, hY, hXY⟩ := F.nontrivial
  rw [hF] at hX hY
  exact hnotnt ⟨X, hX, Y, hY, hXY⟩

end Erratum1A3

section Erratum3A2

/-- Two-element Boolean algebra `Bool` in `errataBoolLang` (`false` = bottom, `true` = top). -/
local instance instBoolErrataStructure : errataBoolLang.Structure Bool where
  funMap {_} fn x :=
    match fn with
    | .meet => x 0 && x 1
    | .join => x 0 || x 1
    | .compl => !(x 0)
  RelMap r _ := isEmptyElim r

/-- Płonka sum of three copies of `Bool` over the 3-element chain `0 ≤ 1 ≤ 2` with identity
transition homomorphisms. -/
abbrev A2DirectSystemSum : Type :=
  PlonkaSum (L := errataBoolLang) (ι := Fin 3)
    (fun _ ↦ Bool) (fun _ _ _ ↦ Hom.id errataBoolLang Bool)

private lemma a2DirectSystem_directed :
    DirectedSystem (fun _ : Fin 3 ↦ Bool)
      (fun (_ _ : Fin 3) (_ : _) ↦ Hom.id errataBoolLang Bool) :=
  ⟨fun _ _ ↦ rfl, fun _ _ _ _ _ _ ↦ rfl⟩

private lemma fin2_sup_fst (x y : A2DirectSystemSum) :
    Finset.sup' Finset.univ Finset.univ_nonempty (fun r : Fin 2 ↦ (![x, y] r).fst) =
      x.fst ⊔ y.fst := by
  apply le_antisymm
  · refine Finset.sup'_le _ _ fun r _ ↦ ?_
    fin_cases r
    · exact le_sup_left
    · exact le_sup_right
  · exact sup_le (Finset.le_sup' (fun r : Fin 2 ↦ (![x, y] r).fst) (Finset.mem_univ 0))
      (Finset.le_sup' (fun r : Fin 2 ↦ (![x, y] r).fst) (Finset.mem_univ 1))

private lemma a2DirectSystemSum_meet_eq (x y : A2DirectSystemSum) :
    funMap (L := errataBoolLang) errataMeet ![x, y] =
      PlonkaSum.mk' (x.fst ⊔ y.fst) (x.snd && y.snd) := by
  rw [PlonkaSum.funMap_eq]
  exact PlonkaSum.mk'_eq_mk' (fin2_sup_fst x y) rfl

private lemma a2DirectSystemSum_join_eq (x y : A2DirectSystemSum) :
    funMap (L := errataBoolLang) errataJoin ![x, y] =
      PlonkaSum.mk' (x.fst ⊔ y.fst) (x.snd || y.snd) := by
  rw [PlonkaSum.funMap_eq]
  exact PlonkaSum.mk'_eq_mk' (fin2_sup_fst x y) rfl

private lemma a2DirectSystemSum_compl_eq (x : A2DirectSystemSum) :
    funMap (L := errataBoolLang) errataCompl ![x] = PlonkaSum.mk' x.fst (!x.snd) := by
  rw [PlonkaSum.funMap_eq]
  have hsup : Finset.sup' Finset.univ Finset.univ_nonempty (fun r : Fin 1 ↦ (![x] r).fst) =
      x.fst := le_antisymm
    (Finset.sup'_le _ _ fun r _ ↦ by fin_cases r; exact le_rfl)
    (Finset.le_sup' (fun r : Fin 1 ↦ (![x] r).fst) (Finset.mem_univ 0))
  exact PlonkaSum.mk'_eq_mk' hsup rfl

/-- Encoding `Fin 6 → A2DirectSystemSum` sending `a..f` to `(0,F),(0,T),(1,F),(1,T),(2,F),(2,T)`. -/
@[expose] def fin6ToA2Sum (k : Fin 6) : A2DirectSystemSum :=
  match k with
  | 0 => PlonkaSum.mk' 0 false | 1 => PlonkaSum.mk' 0 true
  | 2 => PlonkaSum.mk' 1 false | 3 => PlonkaSum.mk' 1 true
  | 4 => PlonkaSum.mk' 2 false | 5 => PlonkaSum.mk' 2 true

/-- Decoding `A2DirectSystemSum → Fin 6` inverse to `fin6ToA2Sum`. -/
@[expose] def a2SumToFin6 (x : A2DirectSystemSum) : Fin 6 :=
  match x.fst, x.snd with
  | 0, false => 0 | 0, true => 1
  | 1, false => 2 | 1, true => 3
  | 2, false => 4 | 2, true => 5

private lemma a2SumToFin6_fin6ToA2Sum (k : Fin 6) : a2SumToFin6 (fin6ToA2Sum k) = k := by
  fin_cases k <;> rfl

private lemma fin6ToA2Sum_a2SumToFin6 (x : A2DirectSystemSum) :
    fin6ToA2Sum (a2SumToFin6 x) = x := by
  rcases x with ⟨⟨i, u⟩⟩; fin_cases i <;> cases u <;> rfl

/-- Repaired meet operation on `Fin 6` for `A₂` (`b ∧ d = d`). -/
@[expose] def a2Fin6MeetRepaired (x y : Fin 6) : Fin 6 :=
  a2SumToFin6 (PlonkaSum.mk' ((fin6ToA2Sum x).fst ⊔ (fin6ToA2Sum y).fst)
    ((fin6ToA2Sum x).snd && (fin6ToA2Sum y).snd))

/-- Join operation on `Fin 6` for `A₂`. -/
@[expose] def a2Fin6Join (x y : Fin 6) : Fin 6 :=
  a2SumToFin6 (PlonkaSum.mk' ((fin6ToA2Sum x).fst ⊔ (fin6ToA2Sum y).fst)
    ((fin6ToA2Sum x).snd || (fin6ToA2Sum y).snd))

/-- Unary complement operation on `Fin 6` for `A₂`. -/
@[expose] def a2Fin6Compl (x : Fin 6) : Fin 6 :=
  a2SumToFin6 (PlonkaSum.mk' (fin6ToA2Sum x).fst (!(fin6ToA2Sum x).snd))

/-- Raw meet operation on `Fin 6` with entry `b ∧ d = c`. -/
@[expose] def a2Fin6MeetRaw (x y : Fin 6) : Fin 6 :=
  if x = 1 ∧ y = 3 then 2 else a2Fin6MeetRepaired x y

/-- Raw 6-element structure on `{a, b, c, d, e, f}` (`Fin 6`) with `b ∧ d = c`. -/
@[ext]
structure A2Raw where
  /-- Element index (`0 = a`, `1 = b`, `2 = c`, `3 = d`, `4 = e`, `5 = f`). -/
  val : Fin 6
deriving DecidableEq, Fintype

namespace A2Raw

/-- Element `a` (`0`) of `A2Raw`. -/
@[expose] def a : A2Raw := ⟨0⟩
/-- Element `b` (`1`) of `A2Raw`. -/
@[expose] def b : A2Raw := ⟨1⟩
/-- Element `c` (`2`) of `A2Raw`. -/
@[expose] def c : A2Raw := ⟨2⟩
/-- Element `d` (`3`) of `A2Raw`. -/
@[expose] def d : A2Raw := ⟨3⟩
/-- Element `e` (`4`) of `A2Raw`. -/
@[expose] def e : A2Raw := ⟨4⟩
/-- Element `f` (`5`) of `A2Raw`. -/
@[expose] def f : A2Raw := ⟨5⟩

/-- Algebraic operations on `A2Raw` (with `b ∧ d = c`). -/
instance instStructure : errataBoolLang.Structure A2Raw where
  funMap {_} fn x :=
    match fn with
    | .meet => ⟨a2Fin6MeetRaw (x 0).val (x 1).val⟩
    | .join => ⟨a2Fin6Join (x 0).val (x 1).val⟩
    | .compl => ⟨a2Fin6Compl (x 0).val⟩
  RelMap r _ := isEmptyElim r

end A2Raw

/-- In `A2Raw`, `b ∧ d = c`. -/
theorem a2Raw_meet_b_d :
    funMap (L := errataBoolLang) errataMeet ![A2Raw.b, A2Raw.d] = A2Raw.c := rfl

/-- In `A2Raw`, `d ∧ b = d`. -/
theorem a2Raw_meet_d_b :
    funMap (L := errataBoolLang) errataMeet ![A2Raw.d, A2Raw.b] = A2Raw.d := rfl

/-- The meet operation of `A2Raw` violates commutativity on `(b, d)`, since
`b ∧ d = c ≠ d = d ∧ b`. -/
theorem a2Raw_meet_not_comm :
    funMap (L := errataBoolLang) errataMeet ![A2Raw.b, A2Raw.d] ≠
      funMap (L := errataBoolLang) errataMeet ![A2Raw.d, A2Raw.b] := by
  rw [a2Raw_meet_b_d, a2Raw_meet_d_b]
  decide

/-- Underlying set bijection `A2Raw ≃ A2DirectSystemSum` identifying `{a,b}`, `{c,d}`, `{e,f}`
with the three components `B₁, B₂, B₃`. -/
def a2RawToSum : A2Raw ≃ A2DirectSystemSum where
  toFun x := fin6ToA2Sum x.val
  invFun y := ⟨a2SumToFin6 y⟩
  left_inv x := A2Raw.ext (a2SumToFin6_fin6ToA2Sum x.val)
  right_inv y := fin6ToA2Sum_a2SumToFin6 y

/-- `A2Raw` fails the Płonka sum operation formula for `A2DirectSystemSum` at `(b, d)`, where
`φ_{1,2}(b) ∧ φ_{2,2}(d) = d ∧ d = d ≠ c`. -/
theorem a2Raw_fails_plonkaSum_formula :
    a2RawToSum (funMap (L := errataBoolLang) errataMeet ![A2Raw.b, A2Raw.d]) ≠
      funMap (L := errataBoolLang) errataMeet ![a2RawToSum A2Raw.b, a2RawToSum A2Raw.d] := by
  rw [a2Raw_meet_b_d, a2DirectSystemSum_meet_eq]
  intro h
  have h2 := congrArg PlonkaSum.snd h
  simp [a2RawToSum, fin6ToA2Sum, A2Raw.b, A2Raw.c, A2Raw.d] at h2

/-- Moreover, `A2Raw` is not `errataBoolLang`-isomorphic to `A2DirectSystemSum` via any bijection,
because `∧` is commutative in `A2DirectSystemSum` but not in `A2Raw`. -/
theorem a2Raw_not_equiv_directSystemSum :
    IsEmpty (A2Raw ≃[errataBoolLang] A2DirectSystemSum) := by
  refine ⟨fun e ↦ a2Raw_meet_not_comm (e.injective ?_)⟩
  have hL : e (funMap (L := errataBoolLang) errataMeet ![A2Raw.b, A2Raw.d]) =
      funMap (L := errataBoolLang) errataMeet ![e A2Raw.b, e A2Raw.d] := by
    have hm := e.map_fun errataMeet ![A2Raw.b, A2Raw.d]
    have hvec : (⇑e ∘ ![A2Raw.b, A2Raw.d]) = ![e A2Raw.b, e A2Raw.d] := by
      funext r; fin_cases r <;> rfl
    rwa [hvec] at hm
  have hR : e (funMap (L := errataBoolLang) errataMeet ![A2Raw.d, A2Raw.b]) =
      funMap (L := errataBoolLang) errataMeet ![e A2Raw.d, e A2Raw.b] := by
    have hm := e.map_fun errataMeet ![A2Raw.d, A2Raw.b]
    have hvec : (⇑e ∘ ![A2Raw.d, A2Raw.b]) = ![e A2Raw.d, e A2Raw.b] := by
      funext r; fin_cases r <;> rfl
    rwa [hvec] at hm
  rw [hL, hR, a2DirectSystemSum_meet_eq, a2DirectSystemSum_meet_eq]
  exact PlonkaSum.mk'_eq_mk' (sup_comm _ _) (Bool.and_comm _ _)

/-- Repaired 6-element structure on `{a, b, c, d, e, f}` (`Fin 6`) with `b ∧ d = d`. -/
@[ext]
structure A2Repaired where
  /-- Element index (`0 = a`, `1 = b`, `2 = c`, `3 = d`, `4 = e`, `5 = f`). -/
  val : Fin 6
deriving DecidableEq, Fintype

namespace A2Repaired

/-- Element `a` (`0`) of `A2Repaired`. -/
@[expose] def a : A2Repaired := ⟨0⟩
/-- Element `b` (`1`) of `A2Repaired`. -/
@[expose] def b : A2Repaired := ⟨1⟩
/-- Element `c` (`2`) of `A2Repaired`. -/
@[expose] def c : A2Repaired := ⟨2⟩
/-- Element `d` (`3`) of `A2Repaired`. -/
@[expose] def d : A2Repaired := ⟨3⟩
/-- Element `e` (`4`) of `A2Repaired`. -/
@[expose] def e : A2Repaired := ⟨4⟩
/-- Element `f` (`5`) of `A2Repaired`. -/
@[expose] def f : A2Repaired := ⟨5⟩

/-- Algebraic operations on `A2Repaired` (with `b ∧ d = d`). -/
instance instStructure : errataBoolLang.Structure A2Repaired where
  funMap {_} fn x :=
    match fn with
    | .meet => ⟨a2Fin6MeetRepaired (x 0).val (x 1).val⟩
    | .join => ⟨a2Fin6Join (x 0).val (x 1).val⟩
    | .compl => ⟨a2Fin6Compl (x 0).val⟩
  RelMap r _ := isEmptyElim r

end A2Repaired

/-- In `A2Repaired`, `b ∧ d = d`. -/
theorem a2Repaired_meet_b_d :
    funMap (L := errataBoolLang) errataMeet ![A2Repaired.b, A2Repaired.d] = A2Repaired.d := rfl

/-- `A2Repaired` is `errataBoolLang`-isomorphic to `A2DirectSystemSum`. -/
noncomputable def a2RepairedEquivDirectSystemSum :
    A2Repaired ≃[errataBoolLang] A2DirectSystemSum where
  toFun x := fin6ToA2Sum x.val
  invFun y := ⟨a2SumToFin6 y⟩
  left_inv x := A2Repaired.ext (a2SumToFin6_fin6ToA2Sum x.val)
  right_inv y := fin6ToA2Sum_a2SumToFin6 y
  map_fun' {_} fn x := by
    cases fn with
    | meet =>
      have hx : (fun r : Fin 2 ↦ fin6ToA2Sum (x r).val) =
          ![fin6ToA2Sum (x 0).val, fin6ToA2Sum (x 1).val] := by
        funext r; fin_cases r <;> rfl
      change fin6ToA2Sum (a2Fin6MeetRepaired (x 0).val (x 1).val) =
        funMap (L := errataBoolLang) errataMeet (fun r ↦ fin6ToA2Sum (x r).val)
      rw [hx, a2DirectSystemSum_meet_eq]
      exact fin6ToA2Sum_a2SumToFin6 _
    | join =>
      have hx : (fun r : Fin 2 ↦ fin6ToA2Sum (x r).val) =
          ![fin6ToA2Sum (x 0).val, fin6ToA2Sum (x 1).val] := by
        funext r; fin_cases r <;> rfl
      change fin6ToA2Sum (a2Fin6Join (x 0).val (x 1).val) =
        funMap (L := errataBoolLang) errataJoin (fun r ↦ fin6ToA2Sum (x r).val)
      rw [hx, a2DirectSystemSum_join_eq]
      exact fin6ToA2Sum_a2SumToFin6 _
    | compl =>
      have hx : (fun r : Fin 1 ↦ fin6ToA2Sum (x r).val) = ![fin6ToA2Sum (x 0).val] := by
        funext r; fin_cases r; rfl
      change fin6ToA2Sum (a2Fin6Compl (x 0).val) =
        funMap (L := errataBoolLang) errataCompl (fun r ↦ fin6ToA2Sum (x r).val)
      rw [hx, a2DirectSystemSum_compl_eq]
      exact fin6ToA2Sum_a2SumToFin6 _
  map_rel' r _ := isEmptyElim r

/-- Consequently, `A2Repaired` is a non-trivial Płonka sum. -/
theorem a2Repaired_isNontrivialPlonkaSum :
    IsNontrivialPlonkaSum errataBoolLang A2Repaired := by
  let _ := a2DirectSystem_directed
  exact isNontrivialPlonkaSum_of_equiv_plonkaSum a2RepairedEquivDirectSystemSum.symm

end Erratum3A2

end Papers.arxiv_2402_14681
