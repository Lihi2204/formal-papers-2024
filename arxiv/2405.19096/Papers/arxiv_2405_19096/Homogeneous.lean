module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefan Borgwardt, Filippo De Bortoli,
   Patrick Koopmann, "The Precise Complexity of Reasoning in $\mathcal{ALC}$ with
   $\omega$-Admissible Concrete Domains (Extended Version)", arXiv:2405.19096,
   https://arxiv.org/abs/2405.19096. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_19096.SingAssertionsPolyTime
public import CslibFrontier.Computability.Complexity.Classes.P

import CslibFrontier.Computability.Complexity.Classes.EXP.Padding
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sum
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.PolyTime
import Mathlib.ModelTheory.FinitelyGenerated

/-!
# Feature Assertions and Singleton Predicates over Homogeneous Concrete Domains

This module formalizes Theorem 4 (`thm:homogeneous`, `main.tex:719-753`) and its corollary
(`main.tex:755`) from Borgwardt, De Bortoli, and Koopmann, *The Precise Complexity of Reasoning
in $\mathcal{ALC}$ with $\omega$-Admissible Concrete Domains (Extended Version)*
(`arXiv:2405.19096`).

Given a homogeneous $\textsc{ExpTime}$-$\omega$-admissible concrete domain $\mathfrak{D}$, an
ontology `O` with feature assertions $f(a, c)$ is reduced to a predicate-assertion ontology
`featToPredOntology v D O` by emitting $P(f_1(a_1), \dots, f_k(a_k))$ for every $k$-tuple of
feature assertions $f_i(a_i, c_i)$ in `O` satisfying $(c_1, \dots, c_k) \in P^D$. Homogeneity
(`FirstOrder.Language.IsUltrahomogeneous`) extends the finite partial isomorphism
$f^{\mathcal{I}}(a^{\mathcal{I}}) \mapsto c$ to an automorphism of $\mathfrak{D}$, proving
equi-consistency (`featToPredOntology_equiv`).

Because `encD : D ↪ List Bool` is an arbitrary injection into bit strings, deciding atomic
membership $(c_1, \dots, c_k) \in P^D$ from `encD` is an explicit presentation hypothesis:
- Under polynomial-time relation membership, `featToPredOntology_polyTimeReducible` gives a
  polynomial-time reduction `ConsistentFeat D ≤_p ConsistentPred D` (`main.tex:723-729`).
- Under the sharp `EXP` relation-membership hypothesis (proved necessary in
  `consistentFeat_mem_EXP_imp_rel_mem_EXP`), `theorem_homogeneous` establishes `EXP`-completeness
  of `ConsistentFeat D`, and `corollary_singleton_exptime` combines this with Theorem 3
  (`theorem_feature_assertions`) to establish `EXP`-completeness of `ConsistentSing D`.

## Main definitions

* `finTuples`: enumeration of all `k`-tuples drawn from a list.
* `featToPredWith`, `featToPredOntology`: translation from feature-assertion ontologies to
  predicate-assertion ontologies (`main.tex:725-729`).
* `embedConcept`, `embedOntology`: canonical embedding of plain $\mathcal{ALC}(\mathfrak{D})$
  ontologies into singleton-predicate ontologies.

## Main results

* `featToPredOntology_equiv`: equi-consistency of `featToPredOntology v D O` and `O` for
  homogeneous patchwork concrete domains (`main.tex:731-753`).
* `featToPredOntology_polyTimeReducible`: polynomial-time reduction `ConsistentFeat D ≤_p
  ConsistentPred D` when concrete-domain relations are in `P`.
* `consistentFeat_mem_EXP_imp_rel_mem_EXP`: necessity of `EXP` relation decidability under `encD`.
* `theorem_homogeneous`: **Theorem 4 (`thm:homogeneous`, `main.tex:719-721`)**, `EXP`-completeness
  of `ConsistentFeat D`.
* `corollary_singleton_exptime`: **Corollary (`main.tex:755`)**, `EXP`-completeness of
  `ConsistentSing D`.
-/

open FirstOrder FirstOrder.Language Cslib.Logic Cslib.Complexity Turing Turing.MultiTapeTM
open Turing.MultiTapeTM.ComputableInPolyTime

public section

namespace Papers.arxiv_2405_19096

/-! ### Fixed-Arity Tuple Enumeration -/

/-- All `k`-tuples of elements drawn from `l`. -/
def finTuples {α : Type*} : (k : ℕ) → List α → List (Fin k → α)
  | 0, _ => [Fin.elim0]
  | k + 1, l => l.flatMap fun x => (finTuples k l).map (Fin.cons x)

/-- Membership characterization for `finTuples`. -/
theorem mem_finTuples_iff {α : Type*} {k : ℕ} {l : List α} {t : Fin k → α} :
    t ∈ finTuples k l ↔ ∀ i : Fin k, t i ∈ l := by
  induction k with
  | zero =>
    simp only [finTuples, List.mem_singleton]
    constructor
    · intro _ i; exact Fin.elim0 i
    · intro _; funext i; exact Fin.elim0 i
  | succ k ih =>
    simp only [finTuples, List.mem_flatMap, List.mem_map]
    constructor
    · rintro ⟨x, hx, f, hf, rfl⟩ i
      refine Fin.cases hx ?_ i
      intro j
      exact (ih.mp hf) j
    · intro ht
      refine ⟨t 0, ht 0, Fin.tail t, ih.mpr fun j => ht j.succ, ?_⟩
      exact Fin.cons_self_tail t

private theorem computableInPolyTime_finTuples {α : Type} (encA : α ↪ List Bool) (k : ℕ) :
    ComputableInPolyTime (finTuples k (α := α)) (encList encA) (encList (encTuple encA k)) := by
  induction k with
  | zero =>
    exact const (encIn := encList encA) (encOut := encList (encTuple encA 0)) [Fin.elim0]
  | succ k ih =>
    have hCons : ComputableInPolyTime
        (fun p : α × (Fin k → α) => Fin.cons p.1 p.2)
        (encPair encA (encTuple encA k)) (encTuple encA (k + 1)) := by
      have hOfFn : ComputableInPolyTime (List.ofFn (α := α) (n := k))
          (encTuple encA k) (encList encA) :=
        id'.of_enc_eq fun t => by rw [encTuple_apply]
      exact ((ComputableInPolyTime.cons encA).comp
        ((fst encA (encTuple encA k)).prod
          (hOfFn.comp (snd encA (encTuple encA k))))).of_enc_eq fun p => by
        rw [encTuple_apply, List.ofFn_succ]
        rfl
    refine flatMapWithInput id' ?_
    refine mapWithInput (ih.comp (fst (encList encA) encA)) ?_
    exact hCons.comp
      (((snd (encList encA) encA).comp (fst (encPair (encList encA) encA) (encTuple encA k))).prod
        (snd (encPair (encList encA) encA) (encTuple encA k)))

/-! ### Reduction from Feature Assertions to Predicate Assertions -/

/-- Translate a feature-assertion ontology to a predicate-assertion ontology using a Boolean
oracle `relDec` for the concrete domain's relations (`main.tex:725-729`). -/
def featToPredWith {L : Language.{0, 0}} (v : Vocabulary L) {D : Type*}
    (relDec : ∀ idx : Fin v.count, (Fin (v.arity idx) → D) → Bool)
    (O : FeatOntology L D) : PredOntology L :=
  { base := O.base
    preds := (List.finRange v.count).flatMap fun idx =>
      let k := v.arity idx
      let P := (v.symbol idx).2
      ((finTuples k O.feats).filter fun tup => relDec idx (fun i => (tup i).val)).map fun tup =>
        PredAssertion.mk k P (fun i => (tup i).feat) (fun i => (tup i).ind) }

/-- Canonical semantic reduction `featToPredOntology v D O` (`main.tex:725-729`), emitting
$P(f_1(a_1), \dots, f_k(a_k))$ for every tuple of feature assertions $f_i(a_i, c_i)$ in `O`
with $(c_1, \dots, c_k) \in P^D$. -/
noncomputable def featToPredOntology {L : Language.{0, 0}} (v : Vocabulary L) (D : Type*)
    [L.Structure D] (O : FeatOntology L D) : PredOntology L := by
  classical
  exact featToPredWith v (fun idx t => decide (Structure.RelMap (v.symbol idx).2 t)) O

private theorem evalPath_map_aut {L : Language.{0, 0}} {D : Type*} [L.Structure D]
    (I : Interpretation D) (g : D ≃[L] D) (p : FeaturePath) (d : I.Dom) :
    evalPath { I with interpFeat := fun f x => (I.interpFeat f x).map g } p d =
      g '' evalPath I p d := by
  ext c
  cases p with
  | feat f =>
    simp [mem_evalPath_feat, Option.map_eq_some_iff]
  | roleFeat r f =>
    simp only [mem_evalPath_roleFeat, Set.mem_image, Option.map_eq_some_iff]
    constructor
    · rintro ⟨e, hre, x, hx, rfl⟩; exact ⟨x, ⟨e, hre, hx⟩, rfl⟩
    · rintro ⟨x, ⟨e, hre, hx⟩, rfl⟩; exact ⟨e, hre, x, hx, rfl⟩

private theorem evalConcept_map_aut {L : Language.{0, 0}} {D : Type*} [L.Structure D]
    (I : Interpretation D) (g : D ≃[L] D) (C : Concept L) :
    evalConcept { I with interpFeat := fun f x => (I.interpFeat f x).map g } C =
      evalConcept I C := by
  induction C with
  | top => simp [evalConcept_top]
  | atom A => simp [evalConcept_atom]
  | neg C ih => simp [evalConcept_neg, ih]
  | and C₁ C₂ ih₁ ih₂ => simp [evalConcept_and, ih₁, ih₂]
  | or C₁ C₂ ih₁ ih₂ => simp [evalConcept_or, ih₁, ih₂]
  | existsRole r C ih =>
    ext d; simp [mem_evalConcept_existsRole, ih]
  | forallRole r C ih =>
    ext d; simp [mem_evalConcept_forallRole, ih]
  | existsCD k P ps =>
    ext d
    simp only [mem_evalConcept_existsCD, evalPath_map_aut I g]
    constructor
    · rintro ⟨cs, hcs, hrel⟩
      have hpre : ∀ i, ∃ x ∈ evalPath I (ps i) d, g x = cs i := fun i => hcs i
      choose xs hxs hgx using hpre
      refine ⟨xs, hxs, ?_⟩
      have heq : (g ∘ xs) = cs := funext hgx
      exact (g.toEmbedding.map_rel' P xs).mp (heq.symm ▸ hrel)
    · rintro ⟨xs, hxs, hrel⟩
      refine ⟨g ∘ xs, fun i => ⟨xs i, hxs i, rfl⟩, ?_⟩
      exact (g.toEmbedding.map_rel' P xs).mpr hrel
  | forallCD k P ps =>
    ext d
    simp only [mem_evalConcept_forallCD, evalPath_map_aut I g]
    constructor
    · intro h xs hxs
      have hrel := h (g ∘ xs) fun i => ⟨xs i, hxs i, rfl⟩
      exact (g.toEmbedding.map_rel' P xs).mp hrel
    · intro h cs hcs
      have hpre : ∀ i, ∃ x ∈ evalPath I (ps i) d, g x = cs i := fun i => hcs i
      choose xs hxs hgx using hpre
      have heq : (g ∘ xs) = cs := funext hgx
      rw [← heq]
      exact (g.toEmbedding.map_rel' P xs).mpr (h xs hxs)

private theorem mem_featToPredOntology_preds_iff {L : Language.{0, 0}} (v : Vocabulary L)
    (D : Type*) [L.Structure D] (O : FeatOntology L D) (p : PredAssertion L) :
    p ∈ (featToPredOntology v D O).preds ↔
      ∃ (tup : Fin p.arity → FeatAssertion D),
        (∀ i, tup i ∈ O.feats) ∧
        Structure.RelMap p.pred (fun i => (tup i).val) ∧
        p.feats = (fun i => (tup i).feat) ∧
        p.inds = (fun i => (tup i).ind) := by
  classical
  simp only [featToPredOntology, featToPredWith, List.mem_flatMap, List.mem_finRange, true_and,
    List.mem_map, List.mem_filter, decide_eq_true_eq, mem_finTuples_iff]
  constructor
  · rintro ⟨idx, tup, ⟨htup, hrel⟩, rfl⟩
    exact ⟨tup, htup, hrel, rfl, rfl⟩
  · rintro ⟨tup, htup, hrel, hfeats, hinds⟩
    cases p with
    | mk k P fs is =>
      dsimp only at tup htup hrel hfeats hinds
      subst hfeats; subst hinds
      let idx : Fin v.count := v.symbol.symm ⟨k, P⟩
      have hsym : v.symbol idx = ⟨k, P⟩ := v.symbol.apply_symm_apply ⟨k, P⟩
      refine ⟨idx, ?_⟩
      change ∃ tup' : Fin (v.symbol idx).1 → FeatAssertion D,
          ((∀ i, tup' i ∈ O.feats) ∧
            Structure.RelMap (v.symbol idx).2 (fun i => (tup' i).val)) ∧
          PredAssertion.mk (v.symbol idx).1 (v.symbol idx).2
            (fun i => (tup' i).feat) (fun i => (tup' i).ind) =
            PredAssertion.mk k P (fun i => (tup i).feat) (fun i => (tup i).ind)
      rw [hsym]
      exact ⟨tup, ⟨htup, hrel⟩, rfl⟩

/-- Equi-consistency of `featToPredOntology v D O` with `O` for every homogeneous patchwork
concrete domain (`main.tex:731-753`). -/
theorem featToPredOntology_equiv {L : Language.{0, 0}} (v : Vocabulary L) (D : Type*)
    [L.Structure D] (hsig : IsConcreteDomainSig L D) (hpatch : IsPatchwork L D)
    (hhomog : L.IsUltrahomogeneous D) (O : FeatOntology L D) :
    O ∈ ConsistentFeat D ↔ featToPredOntology v D O ∈ ConsistentPred D := by
  rw [mem_consistentFeat_iff, mem_consistentPred_iff]
  constructor
  · rintro ⟨I, hBase, hFeats⟩
    refine ⟨I, hBase, ?_⟩
    intro p hp
    rw [mem_featToPredOntology_preds_iff] at hp
    rcases hp with ⟨tup, htup, hrel, hfeats, hinds⟩
    rw [modelsPredAssertion_iff]
    refine ⟨fun i => (tup i).val, fun i => ?_, hrel⟩
    rw [hfeats, hinds]
    exact modelsFeatAssertion_iff.mp (hFeats (tup i) (htup i))
  · rintro ⟨I, hBase, hPreds⟩
    obtain ⟨k₀, P₀⟩ := hsig.nonemptySig.some
    have hk₀ : 1 ≤ k₀ := by
      by_contra hlt
      have hk0 : k₀ = 0 := by omega
      subst hk0
      exact hsig.noNullary.false P₀
    have hValEx : ∀ fa : {x // x ∈ O.feats},
        ∃ c : D, I.interpFeat fa.1.feat (I.interpInd fa.1.ind) = some c := by
      intro fa
      rcases (isJEPD_iff.mp hpatch.jepd) k₀ hk₀ with hempty | hpart
      · exact False.elim (hempty.false P₀)
      · obtain ⟨P, hP, _⟩ := hpart (fun _ => fa.1.val)
        have hmem : PredAssertion.mk k₀ P (fun _ => fa.1.feat) (fun _ => fa.1.ind) ∈
            (featToPredOntology v D O).preds :=
          (mem_featToPredOntology_preds_iff v D O _).mpr
            ⟨fun _ => fa.1, fun _ => fa.2, hP, rfl, rfl⟩
        obtain ⟨cs, hcs, _⟩ := modelsPredAssertion_iff.mp (hPreds _ hmem)
        exact ⟨cs ⟨0, hk₀⟩, hcs ⟨0, hk₀⟩⟩
    choose valI hvalI using hValEx
    have hRelIff : ∀ (k : ℕ) (P : L.Relations k) (fas : Fin k → {x // x ∈ O.feats}),
        Structure.RelMap P (fun i => valI (fas i)) ↔
          Structure.RelMap P (fun i => (fas i).1.val) := by
      intro k P fas
      constructor
      · intro hI
        have hk : 1 ≤ k := by
          by_contra hlt
          have hk0 : k = 0 := by omega
          subst hk0
          exact hsig.noNullary.false P
        rcases (isJEPD_iff.mp hpatch.jepd) k hk with hempty | hpart
        · exact False.elim (hempty.false P)
        · obtain ⟨Q, hQ, _⟩ := hpart (fun i => (fas i).1.val)
          have hmem : PredAssertion.mk k Q (fun i => (fas i).1.feat) (fun i => (fas i).1.ind) ∈
              (featToPredOntology v D O).preds :=
            (mem_featToPredOntology_preds_iff v D O _).mpr
              ⟨fun i => (fas i).1, fun i => (fas i).2, hQ, rfl, rfl⟩
          obtain ⟨cs, hcs, hQcs⟩ := modelsPredAssertion_iff.mp (hPreds _ hmem)
          have hcsEq : cs = fun i => valI (fas i) := by
            funext i
            have h1 := hcs i
            have h2 := hvalI (fas i)
            rw [h2] at h1
            exact Option.some.inj h1.symm
          rw [hcsEq] at hQcs
          obtain ⟨R, _, hRuniq⟩ := hpart (fun i => valI (fas i))
          have hPQ : P = Q := (hRuniq P hI).trans (hRuniq Q hQcs).symm
          exact hPQ ▸ hQ
      · intro hD
        have hmem : PredAssertion.mk k P (fun i => (fas i).1.feat) (fun i => (fas i).1.ind) ∈
            (featToPredOntology v D O).preds :=
          (mem_featToPredOntology_preds_iff v D O _).mpr
            ⟨fun i => (fas i).1, fun i => (fas i).2, hD, rfl, rfl⟩
        obtain ⟨cs, hcs, hPcs⟩ := modelsPredAssertion_iff.mp (hPreds _ hmem)
        have hcsEq : cs = fun i => valI (fas i) := by
          funext i
          have h1 := hcs i
          have h2 := hvalI (fas i)
          rw [h2] at h1
          exact Option.some.inj h1.symm
        exact hcsEq ▸ hPcs
    obtain ⟨dnf, hdnf⟩ := exists_posDNF_eq v hsig hpatch.jepd hpatch.jd
    have hEqIff : ∀ fa₁ fa₂ : {x // x ∈ O.feats},
        valI fa₁ = valI fa₂ ↔ fa₁.1.val = fa₂.1.val := by
      intro fa₁ fa₂
      rw [← hdnf (valI fa₁) (valI fa₂), ← hdnf fa₁.1.val fa₂.1.val,
        evalPosDNF_iff, evalPosDNF_iff]
      refine exists_congr fun cl => and_congr Iff.rfl (forall_congr' fun a => imp_congr Iff.rfl ?_)
      rw [PosAtom2.eval_iff, PosAtom2.eval_iff]
      have := hRelIff a.arity a.pred (fun i => if a.vars i = 0 then fa₁ else fa₂)
      simpa only [apply_ite] using this
    let S : L.Substructure D :=
      { carrier := Set.range valI
        fun_mem := fun f _ _ => ((hsig.isRelational _).false f).elim }
    have hFinIdx : Finite {x // x ∈ O.feats} := O.feats.finite_toSet.to_subtype
    have hFinS : Finite S := Set.finite_range valI
    have hSFG : S.FG := Substructure.FG.of_finite
    let fFun : S → D := fun y => (Classical.choose y.2).1.val
    have hfFun : ∀ fa : {x // x ∈ O.feats}, fFun ⟨valI fa, ⟨fa, rfl⟩⟩ = fa.1.val := by
      intro fa
      dsimp only [fFun]
      have hspec := Classical.choose_spec (⟨fa, rfl⟩ : valI fa ∈ S.carrier)
      exact (hEqIff _ fa).mp hspec
    let fEmb : S ↪[L] D :=
      { toFun := fFun
        inj' := fun y₁ y₂ heq => by
          apply Subtype.ext
          have h1 := Classical.choose_spec y₁.2
          have h2 := Classical.choose_spec y₂.2
          rw [← h1, ← h2]
          exact (hEqIff _ _).mpr heq
        map_fun' := fun f _ => ((hsig.isRelational _).false f).elim
        map_rel' := fun {k} P ys => by
          have heqY : (fun i => (ys i).1) = (fun i => valI (Classical.choose (ys i).2)) :=
            funext fun i => (Classical.choose_spec (ys i).2).symm
          change Structure.RelMap P (fun i => (Classical.choose (ys i).2).1.val) ↔
            Structure.RelMap P (fun i => (ys i).1)
          rw [heqY]
          exact (hRelIff k P (fun i => Classical.choose (ys i).2)).symm }
    obtain ⟨g, hg⟩ := hhomog S hSFG fEmb
    have hgVal : ∀ fa : {x // x ∈ O.feats}, g (valI fa) = fa.1.val := by
      intro fa
      have h1 := congrArg (fun (e : S ↪[L] D) => e ⟨valI fa, ⟨fa, rfl⟩⟩) hg
      have h2 : g (valI fa) = fFun ⟨valI fa, ⟨fa, rfl⟩⟩ := h1.symm
      exact h2.trans (hfFun fa)
    let I' : Interpretation D := { I with interpFeat := fun f d => (I.interpFeat f d).map g }
    refine ⟨I', ⟨?_, ?_⟩, ?_⟩
    · intro α hα
      have hsat := hBase.1 α hα
      cases α with
      | concept C a =>
        rw [modelsABoxAssertion_concept] at hsat ⊢
        simpa only [I', evalConcept_map_aut I g C] using hsat
      | role r a b =>
        simpa only [modelsABoxAssertion_role, I'] using hsat
    · intro gci hgci
      have hsat := modelsGCI_iff.mp (hBase.2 gci hgci)
      rw [modelsGCI_iff]
      simpa only [I', evalConcept_map_aut I g] using hsat
    · intro fa hfa
      rw [modelsFeatAssertion_iff]
      change (I.interpFeat fa.feat (I.interpInd fa.ind)).map g = some fa.val
      rw [hvalI ⟨fa, hfa⟩, Option.map_some, hgVal ⟨fa, hfa⟩]

/-! ### Polynomial-Time Reduction when Concrete-Domain Relations are in `P` -/

private theorem computableInPolyTime_featToPredWith {L : Language.{0, 0}} (v : Vocabulary L)
    {D : Type} (encD : D ↪ List Bool)
    (relDec : ∀ idx : Fin v.count, (Fin (v.arity idx) → D) → Bool)
    (hdec : ∀ idx : Fin v.count,
      ComputableInPolyTime (relDec idx) (encTuple encD (v.arity idx)) encBool) :
    ComputableInPolyTime (featToPredWith v relDec)
      (encFeatOntology v encD) (encPredOntology v) := by
  have hPair : ComputableInPolyTime
      (fun O : FeatOntology L D => (O.base, O.feats))
      (encFeatOntology v encD) (encPair (encOntology v) (encList (encFeatAssertion encD))) :=
    id'.of_enc_eq fun O => by rw [encFeatOntology_apply]
  have hBase := (fst (encOntology v) (encList (encFeatAssertion encD))).comp hPair
  have hFeats := (snd (encOntology v) (encList (encFeatAssertion encD))).comp hPair
  have hFAToPair : ComputableInPolyTime
      (fun fa : FeatAssertion D => (fa.feat, (fa.ind, fa.val)))
      (encFeatAssertion encD) (encPair encNat (encPair encNat encD)) :=
    id'.of_enc_eq fun fa => by rw [encFeatAssertion_apply]
  have hFAFeat := (fst encNat (encPair encNat encD)).comp hFAToPair
  have hFAInd := (fst encNat encD).comp ((snd encNat (encPair encNat encD)).comp hFAToPair)
  have hFAVal := (snd encNat encD).comp ((snd encNat (encPair encNat encD)).comp hFAToPair)
  have hPreds : ComputableInPolyTime
      (fun O : FeatOntology L D => (featToPredWith v relDec O).preds)
      (encFeatOntology v encD) (encList (encPredAssertion v)) := by
    refine flatMapConst (List.finRange v.count) fun idx _ => ?_
    let k := v.arity idx
    let P := (v.symbol idx).2
    have hTups := (computableInPolyTime_finTuples (encFeatAssertion encD) k).comp hFeats
    have hVals : ComputableInPolyTime
        (fun tup : Fin k → FeatAssertion D => fun i => (tup i).val)
        (encTuple (encFeatAssertion encD) k) (encTuple encD k) := by
      have hOfFn : ComputableInPolyTime (List.ofFn (α := FeatAssertion D) (n := k))
          (encTuple (encFeatAssertion encD) k) (encList (encFeatAssertion encD)) :=
        id'.of_enc_eq fun tup => by rw [encTuple_apply]
      exact ((map hFAVal).comp hOfFn).of_enc_eq fun tup => by
        rw [encTuple_apply]
        dsimp only [Function.comp_def]
        rw [List.map_ofFn]
        rfl
    have hTest : ComputableInPolyTime
        (fun tup : Fin k → FeatAssertion D => relDec idx (fun i => (tup i).val))
        (encTuple (encFeatAssertion encD) k) encBool :=
      (hdec idx).comp hVals
    have hFilt : ComputableInPolyTime
        (fun O : FeatOntology L D =>
          (finTuples k O.feats).filter fun tup => relDec idx (fun i => (tup i).val))
        (encFeatOntology v encD) (encList (encTuple (encFeatAssertion encD) k)) :=
      (ComputableInPolyTime.filter hTest).comp hTups
    have hMkPA : ComputableInPolyTime
        (fun tup : Fin k → FeatAssertion D =>
          PredAssertion.mk k P (fun i => (tup i).feat) (fun i => (tup i).ind))
        (encTuple (encFeatAssertion encD) k) (encPredAssertion v) := by
      have hOfFn : ComputableInPolyTime (List.ofFn (α := FeatAssertion D) (n := k))
          (encTuple (encFeatAssertion encD) k) (encList (encFeatAssertion encD)) :=
        id'.of_enc_eq fun tup => by rw [encTuple_apply]
      have hFs : ComputableInPolyTime
          (fun tup : Fin k → FeatAssertion D => List.ofFn fun i => (tup i).feat)
          (encTuple (encFeatAssertion encD) k) (encList encNat) :=
        ((map hFAFeat).comp hOfFn).of_enc_eq fun tup => by
          dsimp only [Function.comp_def]; rw [List.map_ofFn]; rfl
      have hIs : ComputableInPolyTime
          (fun tup : Fin k → FeatAssertion D => List.ofFn fun i => (tup i).ind)
          (encTuple (encFeatAssertion encD) k) (encList encNat) :=
        ((map hFAInd).comp hOfFn).of_enc_eq fun tup => by
          dsimp only [Function.comp_def]; rw [List.map_ofFn]; rfl
      exact ((const (v.index ⟨k, P⟩)).prod (hFs.prod hIs)).of_enc_eq fun tup => by
        rw [encPredAssertion_apply]
    exact (map hMkPA).comp hFilt
  exact (computableInPolyTime_predOntology_mk v).comp (hBase.prod hPreds)

/-- When every relation of a homogeneous patchwork concrete domain $\mathfrak{D}$ is decidable in
polynomial time under `encD`, ontology consistency with feature assertions reduces in polynomial
time to ontology consistency with predicate assertions (`main.tex:723-729`). -/
theorem featToPredOntology_polyTimeReducible {L : Language.{0, 0}} (v : Vocabulary L) {D : Type}
    [L.Structure D] (encD : D ↪ List Bool) (hsig : IsConcreteDomainSig L D)
    (hpatch : IsPatchwork L D) (hhomog : L.IsUltrahomogeneous D)
    (hrelP : ∀ k (R : L.Relations k),
      {t : Fin k → D | Structure.RelMap R t} ∈ P (encTuple encD k)) :
    PolyTimeReducible (encFeatOntology v encD) (encPredOntology v)
      (ConsistentFeat D) (ConsistentPred D) := by
  have hex : ∀ idx : Fin v.count,
      ∃ f : (Fin (v.arity idx) → D) → Bool,
        ComputableInPolyTime f (encTuple encD (v.arity idx)) encBool ∧
        ∀ t, Structure.RelMap (v.symbol idx).2 t ↔ f t = true := fun idx =>
    mem_P.mp (hrelP (v.arity idx) (v.symbol idx).2)
  choose dec hdec hspec using hex
  refine ⟨featToPredWith v dec, computableInPolyTime_featToPredWith v encD dec hdec, fun O => ?_⟩
  have heq : featToPredWith v dec O = featToPredOntology v D O := by
    classical
    simp only [featToPredOntology, featToPredWith]
    congr 1
    apply List.flatMap_congr
    intro idx _
    congr 1
    apply List.filter_congr
    intro tup _
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq]
    exact (hspec idx _).symm
  rw [heq]
  exact featToPredOntology_equiv v D hsig hpatch hhomog O

/-! ### Universal-Machine `EXP` Upper Bound under Sharp `EXP` Relation Decidability -/

private def univOracle {α : Type} (enc : α ↪ List Bool) (d : Universal.Desc)
    (pad : ℕ) (x : α) : Bool :=
  Universal.universal (d, (enc x).map Universal.eBit, pad) == ([Universal.eBit true], true)

private theorem computableInPolyTime_univOracle {α : Type} (enc : α ↪ List Bool)
    (d : Universal.Desc) :
    ComputableInPolyTime (fun p : ℕ × α => univOracle enc d p.1 p.2)
      (encPair encUnary enc) encBool := by
  unfold univOracle
  have hpad := fst encUnary enc
  have hbits : ComputableInPolyTime (fun p : ℕ × α => enc p.2) (encPair encUnary enc) encBits :=
    (of_eq (fun _ => rfl)).comp (snd encUnary enc)
  have hsyms : ComputableInPolyTime (fun p : ℕ × α => (enc p.2).map Universal.eBit)
      (encPair encUnary enc) (encList encUnary) :=
    Universal.computableInPolyTime_map_eBit.comp hbits
  have hin : ComputableInPolyTime
      (fun p : ℕ × α => (d, (enc p.2).map Universal.eBit, p.1))
      (encPair encUnary enc) Universal.eInUnary :=
    (const (encOut := Universal.eDesc) d).prod (hsyms.prod hpad)
  have hrun := Universal.computableInPolyTime_universal.comp hin
  exact ComputableInPolyTime.beq hrun
    (const (encOut := Universal.eOut) ([Universal.eBit true], true))

private theorem univOracle_eq_true_iff {α : Type} {enc : α ↪ List Bool} {A : Set α}
    {k_exp c₁ c₂ : ℕ} {s : α → ℕ} {k : ℕ} {State : Type} [Fintype State]
    (tm : MultiTapeTM k Bool State)
    (htm : ∀ a, tm.ComputesInTimeAndSpace (enc a) [MultiTapeTM.indicator A a]
      (c₁ * 2 ^ (enc a).length ^ k_exp + c₂) (s a))
    (eS : State ↪ ℕ) (a : α) (pad : ℕ)
    (hpad : c₁ * 2 ^ (enc a).length ^ k_exp + c₂ ≤ pad) :
    univOracle enc (Universal.desc eS Universal.eBit tm) pad a = true ↔ a ∈ A := by
  have hcomp := htm a
  obtain ⟨p, hhead, hhalt, hout, hplen, _⟩ :=
    (MultiTapeTM.computesInTimeAndSpace_iff_exists_runPath (tm := tm)).mp hcomp
  have hrunP : tm.runFrom (tm.initCfg (enc a)) p.length = p.last := by
    rw [← hhead, MultiTapeTM.runPath_last_eq_runFrom]
  have hhaltP : (tm.runFrom (tm.initCfg (enc a)) p.length).Halted := hrunP ▸ hhalt
  have hrunPad : tm.runFrom (tm.initCfg (enc a)) pad = p.last := by
    rw [MultiTapeTM.runFrom_eq_of_halt tm _ (hplen.trans hpad) hhaltP, hrunP]
  have huniv :
      Universal.universal (Universal.desc eS Universal.eBit tm, (enc a).map Universal.eBit, pad) =
        ([Universal.eBit (MultiTapeTM.indicator A a)], true) := by
    rw [Universal.universal_desc eS Universal.eBit tm (enc a) pad, hrunPad, hout]
    simp only [Cfg.Halted] at hhalt ⊢
    simp [hhalt]
  unfold univOracle
  rw [huniv]
  simp only [beq_iff_eq, Prod.mk.injEq, List.cons.injEq, and_true, Universal.eBit.injective.eq_iff]
  classical
  simp only [MultiTapeTM.indicator]
  by_cases ha : a ∈ A <;> simp [ha]

private theorem length_encList_le_of_sublist {α : Type*} (enc : α ↪ List Bool)
    {l₁ l₂ : List α} (hsub : List.Sublist l₁ l₂) :
    (encList enc l₁).length ≤ (encList enc l₂).length := by
  rw [length_encList, length_encList]
  induction hsub with
  | slnil => exact le_rfl
  | cons a _ ih => simp only [List.map_cons, List.sum_cons]; omega
  | cons_cons a _ ih => simp only [List.map_cons, List.sum_cons]; omega

private theorem length_le_length_encList_of_mem {α : Type*} (enc : α ↪ List Bool)
    {l : List α} {x : α} (hx : x ∈ l) :
    (enc x).length ≤ (encList enc l).length := by
  rw [length_encList]
  induction l with
  | nil => simp at hx
  | cons a rest ih =>
    simp only [List.mem_cons] at hx
    simp only [List.map_cons, List.sum_cons]
    rcases hx with rfl | hmem
    · omega
    · have := ih hmem; omega

private theorem computableInPolyTime_featPredsOfIdx {L : Language.{0, 0}} (v : Vocabulary L)
    {D : Type} (encD : D ↪ List Bool) (dRel : Fin v.count → Universal.Desc)
    (idx : Fin v.count) :
    ComputableInPolyTime
      (fun q : FeatOntology L D × ℕ =>
        let k := v.arity idx
        let P := (v.symbol idx).2
        ((finTuples k q.1.feats).filter fun tup =>
          univOracle (encTuple encD k) (dRel idx) q.2 (fun i => (tup i).val)).map fun tup =>
          PredAssertion.mk k P (fun i => (tup i).feat) (fun i => (tup i).ind))
      (encPair (encFeatOntology v encD) encUnary) (encList (encPredAssertion v)) := by
  let k := v.arity idx
  let P := (v.symbol idx).2
  have hPair : ComputableInPolyTime
      (fun O : FeatOntology L D => (O.base, O.feats))
      (encFeatOntology v encD) (encPair (encOntology v) (encList (encFeatAssertion encD))) :=
    id'.of_enc_eq fun O => by rw [encFeatOntology_apply]
  have hFeats : ComputableInPolyTime (fun q : FeatOntology L D × ℕ => q.1.feats)
      (encPair (encFeatOntology v encD) encUnary) (encList (encFeatAssertion encD)) :=
    ((snd (encOntology v) (encList (encFeatAssertion encD))).comp hPair).comp
      (fst (encFeatOntology v encD) encUnary)
  have hFAToPair : ComputableInPolyTime
      (fun fa : FeatAssertion D => (fa.feat, (fa.ind, fa.val)))
      (encFeatAssertion encD) (encPair encNat (encPair encNat encD)) :=
    id'.of_enc_eq fun fa => by rw [encFeatAssertion_apply]
  have hFAFeat : ComputableInPolyTime (fun fa : FeatAssertion D => fa.feat)
      (encFeatAssertion encD) encNat :=
    (fst encNat (encPair encNat encD)).comp hFAToPair
  have hFAInd : ComputableInPolyTime (fun fa : FeatAssertion D => fa.ind)
      (encFeatAssertion encD) encNat :=
    (fst encNat encD).comp ((snd encNat (encPair encNat encD)).comp hFAToPair)
  have hFAVal : ComputableInPolyTime (fun fa : FeatAssertion D => fa.val)
      (encFeatAssertion encD) encD :=
    (snd encNat encD).comp ((snd encNat (encPair encNat encD)).comp hFAToPair)
  have hTups : ComputableInPolyTime (fun q : FeatOntology L D × ℕ => finTuples k q.1.feats)
      (encPair (encFeatOntology v encD) encUnary) (encList (encTuple (encFeatAssertion encD) k)) :=
    (computableInPolyTime_finTuples (encFeatAssertion encD) k).comp hFeats
  have hOfFn : ComputableInPolyTime (List.ofFn (α := FeatAssertion D) (n := k))
      (encTuple (encFeatAssertion encD) k) (encList (encFeatAssertion encD)) :=
    id'.of_enc_eq fun tup => by rw [encTuple_apply]
  have hVals : ComputableInPolyTime
      (fun tup : Fin k → FeatAssertion D => fun i => (tup i).val)
      (encTuple (encFeatAssertion encD) k) (encTuple encD k) :=
    ((map hFAVal).comp hOfFn).of_enc_eq fun tup => by
      rw [encTuple_apply]; dsimp only [Function.comp_def]; rw [List.map_ofFn]; rfl
  have hTest : ComputableInPolyTime
      (fun z : (FeatOntology L D × ℕ) × (Fin k → FeatAssertion D) =>
        univOracle (encTuple encD k) (dRel idx) z.1.2 (fun i => (z.2 i).val))
      (encPair (encPair (encFeatOntology v encD) encUnary)
        (encTuple (encFeatAssertion encD) k)) encBool := by
    have h := (computableInPolyTime_univOracle (encTuple encD k) (dRel idx)).comp
      (((snd (encFeatOntology v encD) encUnary).comp
          (fst (encPair (encFeatOntology v encD) encUnary)
            (encTuple (encFeatAssertion encD) k))).prod
        (hVals.comp (snd (encPair (encFeatOntology v encD) encUnary)
          (encTuple (encFeatAssertion encD) k))))
    exact h.of_enc_eq fun _ => rfl
  have hFilt : ComputableInPolyTime
      (fun q : FeatOntology L D × ℕ =>
        (finTuples k q.1.feats).filter fun tup =>
          univOracle (encTuple encD k) (dRel idx) q.2 (fun i => (tup i).val))
      (encPair (encFeatOntology v encD) encUnary)
      (encList (encTuple (encFeatAssertion encD) k)) :=
    (filterWithInput hTups hTest).of_enc_eq fun _ => rfl
  have hFs : ComputableInPolyTime
      (fun tup : Fin k → FeatAssertion D => List.ofFn fun i => (tup i).feat)
      (encTuple (encFeatAssertion encD) k) (encList encNat) :=
    ((map hFAFeat).comp hOfFn).of_enc_eq fun tup => by
      dsimp only [Function.comp_def]; rw [List.map_ofFn]; rfl
  have hIs : ComputableInPolyTime
      (fun tup : Fin k → FeatAssertion D => List.ofFn fun i => (tup i).ind)
      (encTuple (encFeatAssertion encD) k) (encList encNat) :=
    ((map hFAInd).comp hOfFn).of_enc_eq fun tup => by
      dsimp only [Function.comp_def]; rw [List.map_ofFn]; rfl
  have hMkPA : ComputableInPolyTime
      (fun tup : Fin k → FeatAssertion D =>
        PredAssertion.mk k P (fun i => (tup i).feat) (fun i => (tup i).ind))
      (encTuple (encFeatAssertion encD) k) (encPredAssertion v) :=
    ((const (v.index ⟨k, P⟩)).prod (hFs.prod hIs)).of_enc_eq fun tup => by
      rw [encPredAssertion_apply]
  exact ((map hMkPA).comp hFilt).of_enc_eq fun _ => rfl

private theorem computableInPolyTime_featDecPadded {L : Language.{0, 0}} (v : Vocabulary L)
    {D : Type} (encD : D ↪ List Bool) (dPred : Universal.Desc)
    (dRel : Fin v.count → Universal.Desc) :
    ComputableInPolyTime
      (fun q : FeatOntology L D × ℕ =>
        univOracle (encPredOntology v) dPred q.2
          (featToPredWith v (fun idx t =>
            univOracle (encTuple encD (v.arity idx)) (dRel idx) q.2 t) q.1))
      (encPair (encFeatOntology v encD) encUnary) encBool := by
  have hPad : ComputableInPolyTime (fun q : FeatOntology L D × ℕ => q.2)
      (encPair (encFeatOntology v encD) encUnary) encUnary :=
    snd (encFeatOntology v encD) encUnary
  have hPair : ComputableInPolyTime
      (fun O : FeatOntology L D => (O.base, O.feats))
      (encFeatOntology v encD) (encPair (encOntology v) (encList (encFeatAssertion encD))) :=
    id'.of_enc_eq fun O => by rw [encFeatOntology_apply]
  have hBase : ComputableInPolyTime (fun q : FeatOntology L D × ℕ => q.1.base)
      (encPair (encFeatOntology v encD) encUnary) (encOntology v) :=
    ((fst (encOntology v) (encList (encFeatAssertion encD))).comp hPair).comp
      (fst (encFeatOntology v encD) encUnary)
  have hPreds : ComputableInPolyTime
      (fun q : FeatOntology L D × ℕ =>
        (List.finRange v.count).flatMap fun idx =>
          let k := v.arity idx
          let P := (v.symbol idx).2
          ((finTuples k q.1.feats).filter fun tup =>
            univOracle (encTuple encD k) (dRel idx) q.2 (fun i => (tup i).val)).map fun tup =>
            PredAssertion.mk k P (fun i => (tup i).feat) (fun i => (tup i).ind))
      (encPair (encFeatOntology v encD) encUnary) (encList (encPredAssertion v)) :=
    flatMapConst (List.finRange v.count) fun idx _ =>
      computableInPolyTime_featPredsOfIdx v encD dRel idx
  have hPO : ComputableInPolyTime
      (fun q : FeatOntology L D × ℕ =>
        featToPredWith v (fun idx t =>
          univOracle (encTuple encD (v.arity idx)) (dRel idx) q.2 t) q.1)
      (encPair (encFeatOntology v encD) encUnary) (encPredOntology v) :=
    ((computableInPolyTime_predOntology_mk v).comp (hBase.prod hPreds)).of_enc_eq fun _ => rfl
  exact ((computableInPolyTime_univOracle (encPredOntology v) dPred).comp
    (hPad.prod hPO)).of_enc_eq fun _ => rfl

private theorem exp_bound_le_two_pow {c₁ c₂ k_exp n B : ℕ} (hn : n ≤ B) :
    c₁ * 2 ^ n ^ k_exp + c₂ ≤ 2 ^ (c₁ + c₂ + B ^ k_exp + 1) := by
  let M := c₁ + c₂ + B ^ k_exp
  have h1 : c₁ ≤ 2 ^ c₁ := Nat.lt_two_pow_self.le
  have h2 : c₂ ≤ 2 ^ c₂ := Nat.lt_two_pow_self.le
  have hpow : n ^ k_exp ≤ B ^ k_exp := Nat.pow_le_pow_left hn k_exp
  have hA : c₁ * 2 ^ n ^ k_exp ≤ 2 ^ M := by
    calc c₁ * 2 ^ n ^ k_exp
        ≤ 2 ^ c₁ * 2 ^ B ^ k_exp :=
          Nat.mul_le_mul h1 (Nat.pow_le_pow_right (by norm_num) hpow)
      _ = 2 ^ (c₁ + B ^ k_exp) := (Nat.pow_add 2 c₁ _).symm
      _ ≤ 2 ^ M := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hB : c₂ ≤ 2 ^ M :=
    h2.trans (Nat.pow_le_pow_right (by norm_num) (by omega))
  calc c₁ * 2 ^ n ^ k_exp + c₂
      ≤ 2 ^ M + 2 ^ M := Nat.add_le_add hA hB
    _ = 2 ^ (M + 1) := by rw [← two_mul, pow_succ']

/-- `EXP` upper bound for `ConsistentFeat D` under homogeneity and `EXP`-decidable concrete-domain
relations (`thm:homogeneous`, upper bound, `main.tex:719-753`). -/
theorem consistentFeat_mem_EXP {L : Language.{0, 0}} (v : Vocabulary L) {D : Type}
    [L.Structure D] (encD : D ↪ List Bool) (hdom : IsExpTimeOmegaAdmissible v D)
    (hhomog : L.IsUltrahomogeneous D)
    (hrel : ∀ k (P : L.Relations k),
      {t : Fin k → D | Structure.RelMap P t} ∈ EXP (encTuple encD k)) :
    ConsistentFeat D ∈ EXP (encFeatOntology v encD) := by
  have hPredExp : ConsistentPred D ∈ EXP (encPredOntology v) :=
    (theorem_cd_assertions v D hdom).1
  obtain ⟨k_pred, c1_pred, c2_pred, s_pred, m_pred, StPred, hFinPred, tmPred, htmPred⟩ :=
    mem_EXP_iff.mp hPredExp
  have : Fintype StPred := Fintype.ofFinite StPred
  let eSPred : StPred ↪ ℕ := (Fintype.equivFin StPred).toEmbedding.trans Fin.valEmbedding
  let dPred : Universal.Desc := Universal.desc eSPred Universal.eBit tmPred
  have hRelEx : ∀ idx : Fin v.count,
      ∃ (k_r c1_r c2_r : ℕ) (d_r : Universal.Desc),
        ∀ (t : Fin (v.arity idx) → D) (pad : ℕ),
          c1_r * 2 ^ (encTuple encD (v.arity idx) t).length ^ k_r + c2_r ≤ pad →
          (univOracle (encTuple encD (v.arity idx)) d_r pad t = true ↔
            Structure.RelMap (v.symbol idx).2 t) := by
    intro idx
    obtain ⟨k_r, c1_r, c2_r, s_r, m_r, StR, hFinR, tmR, htmR⟩ :=
      mem_EXP_iff.mp (hrel (v.arity idx) (v.symbol idx).2)
    have : Fintype StR := Fintype.ofFinite StR
    let eSR : StR ↪ ℕ := (Fintype.equivFin StR).toEmbedding.trans Fin.valEmbedding
    refine ⟨k_r, c1_r, c2_r, Universal.desc eSR Universal.eBit tmR, fun t pad hpad => ?_⟩
    exact univOracle_eq_true_iff tmR htmR eSR t pad hpad
  choose kRel c1Rel c2Rel dRel hRelSpec using hRelEx
  let maxFin : (Fin v.count → ℕ) → ℕ := fun f =>
    (List.finRange v.count).foldl (fun acc i => max acc (f i)) 0
  have hmaxFin : ∀ (f : Fin v.count → ℕ) (idx : Fin v.count), f idx ≤ maxFin f := by
    intro f idx
    have haux : ∀ (l : List (Fin v.count)) (a : ℕ),
        a ≤ l.foldl (fun acc i => max acc (f i)) a ∧
        ∀ i ∈ l, f i ≤ l.foldl (fun acc i => max acc (f i)) a := by
      intro l
      induction l with
      | nil => intro a; simp
      | cons j js ih =>
        intro a
        simp only [List.foldl_cons, List.mem_cons]
        obtain ⟨h1, h2⟩ := ih (max a (f j))
        refine ⟨(le_max_left _ _).trans h1, ?_⟩
        rintro i (rfl | hi)
        · exact (le_max_right _ _).trans h1
        · exact h2 i hi
    exact (haux (List.finRange v.count) 0).2 idx (List.mem_finRange idx)
  let kRMax := maxFin kRel
  let c1RMax := maxFin c1Rel
  let c2RMax := maxFin c2Rel
  let aMax := maxFin v.arity
  let allPred : FeatOntology L D → PredOntology L := featToPredWith v (fun _ _ => true)
  have hAllPred : ComputableInPolyTime allPred (encFeatOntology v encD) (encPredOntology v) :=
    computableInPolyTime_featToPredWith v encD (fun _ _ => true) (fun _ => const true)
  let Lpad : FeatOntology L D → ℕ := fun O =>
    let lP := (encPredOntology v (allPred O)).length
    let lI := (encFeatOntology v encD O).length
    let lT := aMax * (2 * lI + 1) + 1
    (c1_pred + c2_pred + lP ^ k_pred + 1) + (c1RMax + c2RMax + lT ^ kRMax + 1)
  have hLpad : ComputableInPolyTime Lpad (encFeatOntology v encD) encUnary := by
    unfold Lpad
    have hlP : ComputableInPolyTime (fun O => (encPredOntology v (allPred O)).length)
        (encFeatOntology v encD) encUnary :=
      length_bits_comp (encoding_comp hAllPred)
    have hlI : ComputableInPolyTime (fun O => (encFeatOntology v encD O).length)
        (encFeatOntology v encD) encUnary :=
      encoding_length (encFeatOntology v encD)
    have hlT : ComputableInPolyTime
        (fun O => aMax * (2 * (encFeatOntology v encD O).length + 1) + 1)
        (encFeatOntology v encD) encUnary :=
      unary_add' (unary_mul' (const aMax) (unary_add' (unary_mul' (const 2) hlI) (const 1)))
        (const 1)
    exact unary_add'
      (unary_add' (unary_add' (const (c1_pred + c2_pred)) ((unary_pow k_pred).comp hlP)) (const 1))
      (unary_add' (unary_add' (const (c1RMax + c2RMax)) ((unary_pow kRMax).comp hlT)) (const 1))
  let Ψ : FeatOntology L D × ℕ → Bool := fun q =>
    univOracle (encPredOntology v) dPred q.2
      (featToPredWith v (fun idx t =>
        univOracle (encTuple encD (v.arity idx)) (dRel idx) q.2 t) q.1)
  have hMemPad : {O | Ψ (O, 2 ^ Lpad O) = true} ∈ EXP (encFeatOntology v encD) :=
    setOf_mem_EXP_of_computableInPolyTime_pad
      (computableInPolyTime_featDecPadded v encD dPred dRel) hLpad
  have hEqSet : ConsistentFeat D = {O | Ψ (O, 2 ^ Lpad O) = true} := by
    ext O
    dsimp only [Set.mem_ofPred_eq]
    let pad := 2 ^ Lpad O
    have hTupLen : ∀ (idx : Fin v.count) (tup : Fin (v.arity idx) → FeatAssertion D),
        (∀ i, tup i ∈ O.feats) →
        (encTuple encD (v.arity idx) (fun i => (tup i).val)).length ≤
          aMax * (2 * (encFeatOntology v encD O).length + 1) + 1 := by
      intro idx tup htup
      rw [encTuple_apply]
      have hvalLe : ∀ x ∈ List.ofFn (fun i => (tup i).val),
          (encD x).length ≤ (encFeatOntology v encD O).length := by
        intro x hx
        rw [List.mem_ofFn] at hx
        rcases hx with ⟨i, rfl⟩
        have h1 : (encD (tup i).val).length ≤ (encFeatAssertion encD (tup i)).length := by
          rw [encFeatAssertion_apply, length_encPair, length_encPair]
          dsimp only
          omega
        have h2 : (encFeatAssertion encD (tup i)).length ≤
            (encList (encFeatAssertion encD) O.feats).length :=
          length_le_length_encList_of_mem (encFeatAssertion encD) (htup i)
        have h3 : (encList (encFeatAssertion encD) O.feats).length ≤
            (encFeatOntology v encD O).length := by
          rw [encFeatOntology_apply, length_encPair]
          dsimp only
          omega
        exact h1.trans (h2.trans h3)
      have hL := length_encList_le encD (List.ofFn (fun i => (tup i).val)) hvalLe
      rw [List.length_ofFn] at hL
      have har : v.arity idx ≤ aMax := hmaxFin v.arity idx
      exact hL.trans ((Nat.mul_le_mul_right _ har).trans (Nat.le_succ _))
    have hReduceEq :
        featToPredWith v (fun idx t =>
          univOracle (encTuple encD (v.arity idx)) (dRel idx) pad t) O =
        featToPredOntology v D O := by
      classical
      simp only [featToPredOntology, featToPredWith]
      congr 1
      apply List.flatMap_congr
      intro idx _
      congr 1
      apply List.filter_congr
      intro tup htup
      have htupMem := mem_finTuples_iff.mp htup
      have hlen := hTupLen idx tup htupMem
      let lT := aMax * (2 * (encFeatOntology v encD O).length + 1) + 1
      have hpowLe : (encTuple encD (v.arity idx) (fun i => (tup i).val)).length ^ kRel idx ≤
          lT ^ kRMax := by
        have h1 : (encTuple encD (v.arity idx) (fun i => (tup i).val)).length ^ kRel idx ≤
            lT ^ kRel idx := Nat.pow_le_pow_left hlen (kRel idx)
        have h2 : lT ^ kRel idx ≤ lT ^ kRMax :=
          Nat.pow_le_pow_right (by dsimp only [lT]; omega) (hmaxFin kRel idx)
        exact h1.trans h2
      have hpadRel :
          c1Rel idx * 2 ^ (encTuple encD (v.arity idx) (fun i => (tup i).val)).length ^ kRel idx +
            c2Rel idx ≤ pad := by
        have hstep1 :
            c1Rel idx * 2 ^ (encTuple encD (v.arity idx) (fun i => (tup i).val)).length ^ kRel idx +
              c2Rel idx ≤ c1RMax * 2 ^ lT ^ kRMax + c2RMax := by
          apply Nat.add_le_add _ (hmaxFin c2Rel idx)
          exact Nat.mul_le_mul (hmaxFin c1Rel idx) (Nat.pow_le_pow_right (by norm_num) hpowLe)
        have hstep2 : c1RMax * 2 ^ lT ^ kRMax + c2RMax ≤
            2 ^ (c1RMax + c2RMax + lT ^ kRMax + 1) :=
          exp_bound_le_two_pow le_rfl
        have hstep3 : 2 ^ (c1RMax + c2RMax + lT ^ kRMax + 1) ≤ pad :=
          Nat.pow_le_pow_right (by norm_num) (by dsimp only [Lpad, lT]; omega)
        exact hstep1.trans (hstep2.trans hstep3)
      have hiff := hRelSpec idx (fun i => (tup i).val) pad hpadRel
      apply Bool.eq_iff_iff.mpr
      rw [decide_eq_true_eq]
      exact hiff
    have hSubPreds : List.Sublist (featToPredOntology v D O).preds (allPred O).preds := by
      classical
      simp only [featToPredOntology, allPred, featToPredWith]
      have hflat : ∀ (l : List (Fin v.count)),
          List.Sublist
            (l.flatMap fun idx =>
              ((finTuples (v.arity idx) O.feats).filter fun tup =>
                decide (Structure.RelMap (v.symbol idx).2 (fun i => (tup i).val))).map fun tup =>
                PredAssertion.mk (v.arity idx) (v.symbol idx).2
                  (fun i => (tup i).feat) (fun i => (tup i).ind))
            (l.flatMap fun idx =>
              ((finTuples (v.arity idx) O.feats).filter fun _ => true).map fun tup =>
                PredAssertion.mk (v.arity idx) (v.symbol idx).2
                  (fun i => (tup i).feat) (fun i => (tup i).ind)) := by
        intro l
        induction l with
        | nil => simp
        | cons idx rest ih =>
          simp only [List.flatMap_cons]
          have h1 : List.Sublist
              ((finTuples (v.arity idx) O.feats).filter fun tup =>
                decide (Structure.RelMap (v.symbol idx).2 (fun i => (tup i).val)))
              ((finTuples (v.arity idx) O.feats).filter fun _ => true) := by
            rw [List.filter_true]
            exact List.filter_sublist
          exact (h1.map _).append ih
      exact hflat (List.finRange v.count)
    have hPredLenLe :
        (encPredOntology v (featToPredOntology v D O)).length ≤
          (encPredOntology v (allPred O)).length := by
      rw [encPredOntology_apply, encPredOntology_apply, length_encPair, length_encPair]
      dsimp only
      have hbaseEq : (featToPredOntology v D O).base = (allPred O).base := rfl
      rw [hbaseEq]
      have hlistLe := length_encList_le_of_sublist (encPredAssertion v) hSubPreds
      omega
    have hpadPred :
        c1_pred * 2 ^ (encPredOntology v (featToPredOntology v D O)).length ^ k_pred + c2_pred ≤
          pad := by
      have h1 := exp_bound_le_two_pow (c₁ := c1_pred) (c₂ := c2_pred) (k_exp := k_pred) hPredLenLe
      have h2 : 2 ^ (c1_pred + c2_pred + (encPredOntology v (allPred O)).length ^ k_pred + 1) ≤
          pad :=
        Nat.pow_le_pow_right (by norm_num) (by dsimp only [Lpad]; omega)
      exact h1.trans h2
    have hPredIff := univOracle_eq_true_iff tmPred htmPred eSPred (featToPredOntology v D O)
      pad hpadPred
    change O ∈ ConsistentFeat D ↔ Ψ (O, pad) = true
    dsimp only [Ψ]
    rw [hReduceEq, hPredIff]
    exact featToPredOntology_equiv v D hdom.sig hdom.patchwork hhomog O
  rw [hEqSet]
  exact hMemPad

/-! ### Sharpness of the Relation-Decidability Hypothesis -/

/-- Necessity of the relation-decidability hypothesis: if `ConsistentFeat D` is in `EXP` under
`encFeatOntology v encD`, then every relation $P^D$ of `L` must be in `EXP` under
`encTuple encD k`. -/
theorem consistentFeat_mem_EXP_imp_rel_mem_EXP {L : Language.{0, 0}} (v : Vocabulary L) {D : Type}
    [L.Structure D] (encD : D ↪ List Bool)
    (hmem : ConsistentFeat D ∈ EXP (encFeatOntology v encD)) (k : ℕ) (P : L.Relations k) :
    {t : Fin k → D | Structure.RelMap P t} ∈ EXP (encTuple encD k) := by
  let f : (Fin k → D) → FeatOntology L D := fun t =>
    { base :=
        { abox := [ABoxAssertion.concept (Concept.existsCD k P (fun i => .feat i.val)) 0]
          tbox := [] }
      feats := (List.ofFn t).zipIdx.map fun p => FeatAssertion.mk p.2 0 p.1 }
  have hf : ComputableInPolyTime f (encTuple encD k) (encFeatOntology v encD) := by
    have hOfFn : ComputableInPolyTime (List.ofFn (α := D) (n := k)) (encTuple encD k)
        (encList encD) :=
      id'.of_enc_eq fun t => by rw [encTuple_apply]
    have hFeats : ComputableInPolyTime
        (fun t : Fin k → D => (List.ofFn t).zipIdx.map fun p => FeatAssertion.mk p.2 0 p.1)
        (encTuple encD k) (encList (encFeatAssertion encD)) := by
      have hMk : ComputableInPolyTime
          (fun p : D × ℕ => FeatAssertion.mk p.2 0 p.1)
          (encPair encD encUnary) (encFeatAssertion encD) :=
        (computableInPolyTime_featAssertion_mk encD).comp
          ((unary_to_binary.comp (snd encD encUnary)).prod
            ((const 0).prod (fst encD encUnary)))
      exact (map hMk).comp ((zipIdx encD).comp hOfFn)
    exact (computableInPolyTime_featOntology_mk v encD).comp
      ((const ({ abox := [ABoxAssertion.concept (.existsCD k P (fun i => .feat i.val)) 0]
                 tbox := [] } : Ontology L)).prod hFeats)
  have hred : PolyTimeReducible (encTuple encD k) (encFeatOntology v encD)
      {t : Fin k → D | Structure.RelMap P t} (ConsistentFeat D) := by
    refine ⟨f, hf, fun t => ?_⟩
    rw [Set.mem_ofPred_eq, mem_consistentFeat_iff]
    constructor
    · intro hrel
      let I : Interpretation D :=
        { Dom := Unit
          nonemptyDom := ⟨()⟩
          interpInd := fun _ => ()
          interpConcept := fun _ => ∅
          interpRole := fun _ _ _ => False
          interpFeat := fun j _ => if h : j < k then some (t ⟨j, h⟩) else none }
      refine ⟨I, ⟨?_, ?_⟩, ?_⟩
      · intro α hα
        simp only [f, List.mem_singleton] at hα
        subst hα
        rw [modelsABoxAssertion_concept, mem_evalConcept_existsCD]
        refine ⟨t, fun i => ?_, hrel⟩
        rw [mem_evalPath_feat]
        simp [I, i.isLt]
      · intro g hg; simp [f] at hg
      · intro fa hfa
        simp only [f, List.mem_map] at hfa
        rcases hfa with ⟨⟨c, idx⟩, hmemZ, rfl⟩
        have hget := List.mem_zipIdx_iff_getElem?.mp hmemZ
        have hlt : idx < k := by
          by_contra hge
          have hnone : (List.ofFn t)[idx]? = none := by
            rw [List.getElem?_eq_none]; simp; omega
          rw [hnone] at hget
          cases hget
        rw [List.getElem?_ofFn, dite_eq_left hlt, Option.some.injEq] at hget
        rw [modelsFeatAssertion_iff]
        simp [I, hlt, hget]
    · rintro ⟨I, ⟨hABox, _⟩, hFeats⟩
      have hsat := hABox _ (by simp [f] :
        ABoxAssertion.concept (.existsCD k P (fun i => .feat i.val)) 0 ∈ (f t).base.abox)
      rw [modelsABoxAssertion_concept, mem_evalConcept_existsCD] at hsat
      rcases hsat with ⟨cs, hcs, hrel⟩
      have hcsEq : cs = t := by
        funext i
        have h1 := (mem_evalPath_feat I i.val (I.interpInd 0) (cs i)).mp (hcs i)
        have hzi : (t i, i.val) ∈ (List.ofFn t).zipIdx := by
          rw [List.mem_zipIdx_iff_getElem?]
          simp [i.isLt]
        have hfa : FeatAssertion.mk i.val 0 (t i) ∈ (f t).feats :=
          List.mem_map.mpr ⟨(t i, i.val), hzi, rfl⟩
        have h2 := modelsFeatAssertion_iff.mp (hFeats _ hfa)
        rw [h2] at h1
        exact Option.some.inj h1.symm
      exact hcsEq ▸ hrel
  exact hred.mem_EXP hmem

/-! ### Theorem 4 (`thm:homogeneous`) and Singleton-Predicate Corollary -/

/-- **Theorem 4 (`thm:homogeneous`, `main.tex:719-721`)**: for every homogeneous
$\textsc{ExpTime}$-$\omega$-admissible concrete domain $\mathfrak{D}$ whose relations are
decidable in `EXP` under `encD`, ontology consistency in $\mathcal{ALC}(\mathfrak{D})$ with
feature assertions is `EXP`-complete. -/
theorem theorem_homogeneous {L : Language.{0, 0}} (v : Vocabulary L) {D : Type}
    [L.Structure D] (encD : D ↪ List Bool) (hdom : IsExpTimeOmegaAdmissible v D)
    (hhomog : L.IsUltrahomogeneous D)
    (hrel : ∀ k (R : L.Relations k),
      {t : Fin k → D | Structure.RelMap R t} ∈ EXP (encTuple encD k)) :
    PolyTimeComplete @EXP (encFeatOntology v encD) (ConsistentFeat D) := by
  refine ⟨consistentFeat_mem_EXP v encD hdom hhomog hrel, ?_⟩
  intro α encA A hA
  have hred : PolyTimeReducible (encOntology v) (encFeatOntology v encD)
      (Consistent D) (ConsistentFeat D) := by
    refine ⟨fun O => ⟨O, []⟩,
      (computableInPolyTime_featOntology_mk v encD).comp (id'.prod (const [])),
      fun O => ?_⟩
    rw [mem_consistent_iff, mem_consistentFeat_iff]
    constructor
    · rintro ⟨I, hI⟩; exact ⟨I, hI, by simp⟩
    · rintro ⟨I, hI, _⟩; exact ⟨I, hI⟩
  exact (consistent_polyTimeHard_EXP v D encA A hA).trans hred

/-- Canonical embedding of a plain `Concept L` into a singleton-predicate `SingConcept L D`. -/
def embedConcept {L : Language.{0, 0}} {D : Type*} : Concept L → SingConcept L D
  | .top => .top
  | .atom A => .atom A
  | .neg C => .neg (embedConcept C)
  | .and C₁ C₂ => .and (embedConcept C₁) (embedConcept C₂)
  | .or C₁ C₂ => .or (embedConcept C₁) (embedConcept C₂)
  | .existsRole r C => .existsRole r (embedConcept C)
  | .forallRole r C => .forallRole r (embedConcept C)
  | .existsCD k P ps => .existsCD k P ps
  | .forallCD k P ps => .forallCD k P ps

private theorem toRPN_embedConcept {L : Language.{0, 0}} (v : Vocabulary L) {D : Type*}
    (C : Concept L) :
    (embedConcept (D := D) C).toRPN v = (C.toRPN v).map Sum.inl := by
  induction C with
  | top | atom _ | existsCD _ _ _ | forallCD _ _ _ => simp [embedConcept]
  | neg C ih => simp [embedConcept, ih]
  | and C₁ C₂ ih₁ ih₂ => simp [embedConcept, ih₁, ih₂]
  | or C₁ C₂ ih₁ ih₂ => simp [embedConcept, ih₁, ih₂]
  | existsRole r C ih => simp [embedConcept, ih]
  | forallRole r C ih => simp [embedConcept, ih]

private theorem evalSingConcept_embedConcept {L : Language.{0, 0}} {D : Type*} [L.Structure D]
    (I : Interpretation D) (C : Concept L) :
    evalSingConcept I (embedConcept C) = evalConcept I C := by
  induction C with
  | top => simp [embedConcept, evalSingConcept_top, evalConcept_top]
  | atom A => simp [embedConcept, evalSingConcept_atom, evalConcept_atom]
  | neg C ih => simp [embedConcept, evalSingConcept_neg, evalConcept_neg, ih]
  | and C₁ C₂ ih₁ ih₂ => simp [embedConcept, evalSingConcept_and, evalConcept_and, ih₁, ih₂]
  | or C₁ C₂ ih₁ ih₂ => simp [embedConcept, evalSingConcept_or, evalConcept_or, ih₁, ih₂]
  | existsRole r C ih =>
    ext d; simp [embedConcept, mem_evalSingConcept_existsRole, mem_evalConcept_existsRole, ih]
  | forallRole r C ih =>
    ext d; simp [embedConcept, mem_evalSingConcept_forallRole, mem_evalConcept_forallRole, ih]
  | existsCD k P ps =>
    ext d; simp [embedConcept, mem_evalSingConcept_existsCD, mem_evalConcept_existsCD]
  | forallCD k P ps =>
    ext d; simp [embedConcept, mem_evalSingConcept_forallCD, mem_evalConcept_forallCD]

/-- Canonical embedding of a plain `Ontology L` into a singleton-predicate `SingOntology L D`. -/
def embedOntology {L : Language.{0, 0}} {D : Type*} (O : Ontology L) : SingOntology L D :=
  { abox := O.abox.map fun
      | .concept C a => .concept (embedConcept C) a
      | .role r a b => .role r a b
    tbox := O.tbox.map fun g => ⟨embedConcept g.lhs, embedConcept g.rhs⟩ }

private theorem computableInPolyTime_embedOntology {L : Language.{0, 0}} (v : Vocabulary L)
    {D : Type} (encD : D ↪ List Bool) :
    ComputableInPolyTime (embedOntology (L := L) (D := D))
      (encOntology v) (encSingOntology v encD) := by
  have hEmbC : ComputableInPolyTime (embedConcept (L := L) (D := D))
      (encConcept v) (encSingConcept v encD) := by
    have hInl : ComputableInPolyTime (Sum.inl : ConceptToken → SingConceptToken D)
        encConceptToken (encSingConceptToken encD) :=
      (sumInl encConceptToken (encPair encBool (encPair encFeaturePath encD))).of_enc_eq
        fun tok => by rw [encSingConceptToken_apply]
    exact ((map hInl).comp (computableInPolyTime_conceptToRPN v)).of_enc_eq fun C => by
      rw [encSingConcept_apply, toRPN_embedConcept]; rfl
  have hPair : ComputableInPolyTime (fun O : Ontology L => (O.abox, O.tbox))
      (encOntology v) (encPair (encList (encABoxAssertion v)) (encList (encGCI v))) :=
    computableInPolyTime_ontologyToPair v
  have hABoxSum : ComputableInPolyTime
      (fun α : ABoxAssertion L => match α with
        | .concept C a => Sum.inl (C, a)
        | .role r a b => Sum.inr (r, (a, b)))
      (encABoxAssertion v)
      (encSum (encPair (encConcept v) encNat) (encPair encNat (encPair encNat encNat))) :=
    id'.of_enc_eq fun α => by
      cases α with
      | concept C a => rw [encABoxAssertion_concept]
      | role r a b => rw [encABoxAssertion_role]
  have hEmbA : ComputableInPolyTime
      (fun α : ABoxAssertion L => match α with
        | .concept C a => SingABoxAssertion.concept (embedConcept (D := D) C) a
        | .role r a b => SingABoxAssertion.role r a b)
      (encABoxAssertion v) (encSingABoxAssertion v encD) := by
    have hL : ComputableInPolyTime
        (fun p : Concept L × ℕ => SingABoxAssertion.concept (embedConcept (D := D) p.1) p.2)
        (encPair (encConcept v) encNat) (encSingABoxAssertion v encD) :=
      ((sumInl (encPair (encSingConcept v encD) encNat)
        (encPair encNat (encPair encNat encNat))).comp
        ((hEmbC.comp (fst (encConcept v) encNat)).prod (snd (encConcept v) encNat))).of_enc_eq
        fun p => by rw [encSingABoxAssertion_concept]; rfl
    have hR : ComputableInPolyTime
        (fun p : ℕ × ℕ × ℕ => SingABoxAssertion.role (L := L) (D := D) p.1 p.2.1 p.2.2)
        (encPair encNat (encPair encNat encNat)) (encSingABoxAssertion v encD) :=
      (sumInr (encPair (encSingConcept v encD) encNat)
        (encPair encNat (encPair encNat encNat))).of_enc_eq
        fun p => by rw [encSingABoxAssertion_role]
    exact ((sumElim hL hR).comp hABoxSum).of_enc_eq fun α => by cases α <;> rfl
  have hEmbG : ComputableInPolyTime
      (fun g : GCI L => SingGCI.mk (embedConcept (D := D) g.lhs) (embedConcept (D := D) g.rhs))
      (encGCI v) (encSingGCI v encD) := by
    have hGP : ComputableInPolyTime (fun g : GCI L => (g.lhs, g.rhs))
        (encGCI v) (encPair (encConcept v) (encConcept v)) :=
      id'.of_enc_eq fun g => by rw [encGCI_apply]
    exact ((hEmbC.comp ((fst _ _).comp hGP)).prod
      (hEmbC.comp ((snd _ _).comp hGP))).of_enc_eq fun g => by rw [encSingGCI_apply]; rfl
  have hABox' := (map hEmbA).comp ((fst _ _).comp hPair)
  have hTBox' := (map hEmbG).comp ((snd _ _).comp hPair)
  exact (hABox'.prod hTBox').of_enc_eq fun O => by rw [encSingOntology_apply]; rfl

/-- **Corollary (`main.tex:755`)**: combining Theorem 3 (`theorem_feature_assertions`) and
Theorem 4 (`theorem_homogeneous`), ontology consistency in $\mathcal{ALC}(\mathfrak{D})$ with
additional singleton predicates $=_c$ is `EXP`-complete for every homogeneous
$\textsc{ExpTime}$-$\omega$-admissible concrete domain $\mathfrak{D}$ whose relations are
decidable in `EXP` under `encD`. -/
theorem corollary_singleton_exptime {L : Language.{0, 0}} (v : Vocabulary L) {D : Type}
    [L.Structure D] (encD : D ↪ List Bool) (hdom : IsExpTimeOmegaAdmissible v D)
    (hhomog : L.IsUltrahomogeneous D)
    (hrel : ∀ k (R : L.Relations k),
      {t : Fin k → D | Structure.RelMap R t} ∈ EXP (encTuple encD k)) :
    PolyTimeComplete @EXP (encSingOntology v encD) (ConsistentSing D) := by
  refine ⟨?_, ?_⟩
  · exact (theorem_feature_assertions v encD hdom.toIsOmegaAdmissible).mem_EXP
      (theorem_homogeneous v encD hdom hhomog hrel).1
  · intro α encA A hA
    have hred : PolyTimeReducible (encOntology v) (encSingOntology v encD)
        (Consistent D) (ConsistentSing D) := by
      refine ⟨embedOntology, computableInPolyTime_embedOntology v encD, fun O => ?_⟩
      rw [mem_consistent_iff, mem_consistentSing_iff]
      constructor
      · rintro ⟨I, hABox, hTBox⟩
        refine ⟨I, ?_, ?_⟩
        · intro α hα
          simp only [embedOntology, List.mem_map] at hα
          rcases hα with ⟨α₀, hα₀, rfl⟩
          have hsat := hABox α₀ hα₀
          cases α₀ with
          | concept C a =>
            rw [modelsABoxAssertion_concept] at hsat
            simpa only [evalSingConcept_embedConcept] using hsat
          | role r a b =>
            exact (modelsABoxAssertion_role I r a b).mp hsat
        · intro g hg
          simp only [embedOntology, List.mem_map] at hg
          rcases hg with ⟨g₀, hg₀, rfl⟩
          have hsat := modelsGCI_iff.mp (hTBox g₀ hg₀)
          simpa only [evalSingConcept_embedConcept] using hsat
      · rintro ⟨I, hABox, hTBox⟩
        refine ⟨I, ?_, ?_⟩
        · intro α₀ hα₀
          cases α₀ with
          | concept C a =>
            have hsat := hABox (.concept (embedConcept C) a) (by
              simp only [embedOntology, List.mem_map]; exact ⟨.concept C a, hα₀, rfl⟩)
            rw [modelsABoxAssertion_concept]
            simpa only [evalSingConcept_embedConcept] using hsat
          | role r a b =>
            have hsat := hABox (.role r a b) (by
              simp only [embedOntology, List.mem_map]; exact ⟨.role r a b, hα₀, rfl⟩)
            exact (modelsABoxAssertion_role I r a b).mpr hsat
        · intro g₀ hg₀
          have hsat := hTBox ⟨embedConcept g₀.lhs, embedConcept g₀.rhs⟩ (by
            simp only [embedOntology, List.mem_map]; exact ⟨g₀, hg₀, rfl⟩)
          rw [modelsGCI_iff]
          simpa only [evalSingConcept_embedConcept] using hsat
    exact (consistent_polyTimeHard_EXP v D encA A hA).trans hred

end Papers.arxiv_2405_19096
