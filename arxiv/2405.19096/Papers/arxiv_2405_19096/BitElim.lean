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

public import Papers.arxiv_2405_19096.BitCodec

import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith

/-!
# Bit-Vector Validators for Augmented Types and Patching

This module defines executable Boolean validators on bit-vector encodings of augmented types,
merged local constraint systems, pairwise patching, and set-level patching, and proves their
exact semantic equivalence with `IsAugmentedType`, `IsLocallyRealizable`, `Patches`, and
`SetPatches`.

## Main definitions

* `matchLocalPathVar`, `checkAugLocalBits`: local realizability and augmented-type validator.
* `mergeRightIdx`, `mergeCSList`, `checkPatchesBits`, `checkSetPatchedBits`: merged local
  constraint system construction and patching validators.

## Main results

* `checkAugLocalBits_eq_true_iff`, `mergeCSList_sat_iff`, `checkPatchesBits_eq_true_iff`,
  `checkSetPatchedBits_eq_true_iff`: exact semantic equivalences with `TypeElimDefs`.
-/

open FirstOrder FirstOrder.Language Cslib.Logic Turing.MultiTapeTM

public section

namespace Papers.arxiv_2405_19096

/-! ### Bit-Vector Validators for Augmented Types, Patching, and ABox Types -/

/-- Check whether local variable `u < V_loc` matches path spec `(isRole, rIdx, fIdx)` under the
successor bits of `bs`. -/
@[expose]
def matchLocalPathVar (T : OntTable) (bs : List Bool) (spec : Bool × ℕ × ℕ) (u : ℕ) : Bool :=
  if spec.1 then
    let rIdx := spec.2.1
    let fIdx := spec.2.2
    (List.range T.n).any fun j =>
      bs.getD ((T.n + 1) * T.m + rIdx * T.n + j) false &&
      (u == fIdx * (T.n + 1) + (j + 1))
  else
    let fIdx := spec.2.2
    u == fIdx * (T.n + 1)

theorem matchLocalPathVar_eq (T : OntTable) (bs : List Bool) (spec : Bool × ℕ × ℕ) (u : ℕ) :
    matchLocalPathVar T bs spec u =
      (if spec.1 then
        (List.range T.n).any fun j =>
          bs.getD ((T.n + 1) * T.m + spec.2.1 * T.n + j) false &&
          (u == spec.2.2 * (T.n + 1) + (j + 1))
      else u == spec.2.2 * (T.n + 1)) :=
  rfl

/-- Check whether `bs` encodes a well-formed augmented type (`IsAugmentedType`) that is also
locally realizable (`IsLocallyRealizable`), using `cspCheck` for `CSP(D)` queries. -/
@[expose]
def checkAugLocalBits {L : Language.{0, 0}} (v : Vocabulary L) (T : OntTable)
    (cspCheck : FinConstraintSystem L → Bool) (bs : List Bool) : Bool :=
  let V := localVarCount T
  let csB := augCSBits T bs
  (List.range (T.n + 1)).all (fun j => checkTypeBits T bs (j * T.m)) &&
  checkCSComplete v V csB &&
  (List.finRange v.count).all (fun p =>
    let off := predOffset v V p
    let k := v.arity p
    T.cdIdxs.all fun e =>
      if e.2.1 == p.val then
        bs.getD e.1 false ==
          (List.range (V ^ k)).any (fun idx =>
            csB.getD (off + idx) false &&
            ((decodeTuple V k idx).zip e.2.2).all fun us => matchLocalPathVar T bs us.2 us.1)
      else true) &&
  cspCheck (csListOfBits v V csB) &&
  T.exIdxs.all (fun e =>
    bs.getD e.1 false ==
      (List.range T.n).any fun j =>
        bs.getD ((T.n + 1) * T.m + e.2.1 * T.n + j) false &&
        bs.getD ((j + 1) * T.m + e.2.2) false)

theorem checkAugLocalBits_eq {L : Language.{0, 0}} (v : Vocabulary L) (T : OntTable)
    (cspCheck : FinConstraintSystem L → Bool) (bs : List Bool) :
    checkAugLocalBits v T cspCheck bs =
      (let V := localVarCount T
      let csB := augCSBits T bs
      (List.range (T.n + 1)).all (fun j => checkTypeBits T bs (j * T.m)) &&
      checkCSComplete v V csB &&
      (List.finRange v.count).all (fun p =>
        let off := predOffset v V p
        let k := v.arity p
        T.cdIdxs.all fun e =>
          if e.2.1 == p.val then
            bs.getD e.1 false ==
              (List.range (V ^ k)).any (fun idx =>
                csB.getD (off + idx) false &&
                ((decodeTuple V k idx).zip e.2.2).all fun us => matchLocalPathVar T bs us.2 us.1)
          else true) &&
      cspCheck (csListOfBits v V csB) &&
      T.exIdxs.all (fun e =>
        bs.getD e.1 false ==
          (List.range T.n).any fun j =>
            bs.getD ((T.n + 1) * T.m + e.2.1 * T.n + j) false &&
            bs.getD ((j + 1) * T.m + e.2.2) false)) :=
  rfl

private theorem heq_fun_apply {α : Type*} {k₁ k₂ : ℕ} {f : Fin k₁ → α} {g : Fin k₂ → α}
    (hk : k₁ = k₂) (hfg : HEq f g) (m : Fin k₂) : f (Fin.cast hk.symm m) = g m := by
  subst hk
  exact congrFun (eq_of_heq hfg) m

private theorem constraint_mk_eq {L : Language.{0, 0}} {V : Type*}
    {k₁ k₂ : ℕ} {P₁ : L.Relations k₁} {P₂ : L.Relations k₂}
    {a₁ : Fin k₁ → V} {a₂ : Fin k₂ → V}
    (hk : k₁ = k₂) (hP : HEq P₁ P₂) (hA : ∀ j : Fin k₁, a₁ j = a₂ (Fin.cast hk j)) :
    (⟨k₁, P₁, a₁⟩ : Constraint L V) = ⟨k₂, P₂, a₂⟩ := by
  subst hk
  simp only [heq_eq_eq] at hP
  subst hP
  congr 1
  funext j
  exact hA j

private theorem matchLocalPathVar_iff {L : Language.{0, 0}} (v : Vocabulary L) (O : Ontology L)
    (bs : List Bool) (fp : FeaturePath)
    (hf : fp.featName ∈ O.feats) (hr : ∀ r, r ∈ fp.roles → r ∈ O.roles)
    {u : ℕ} (hu : u < localVarCount (mkOntTable v O)) :
    let T := mkOntTable v O
    let spec := match fp with
      | .feat f => (false, 0, idxOfByEq (ontFeats v O) f)
      | .roleFeat r f => (true, idxOfByEq (ontRoles v O) r, idxOfByEq (ontFeats v O) f)
    matchLocalPathVar T bs spec u = true ↔
      match fp with
      | .feat f => decodeLocalVar v O u = (f, 0)
      | .roleFeat r f => ∃ j : Fin (O.nO v), j ∈ (decodeAug v O bs).succ r ∧
          decodeLocalVar v O u = (f, j.succ) := by
  intro T spec
  cases fp with
  | feat f =>
    rw [FeaturePath.featName_feat] at hf
    simp only [matchLocalPathVar, spec, Bool.false_eq_true, ↓reduceIte, beq_iff_eq]
    constructor
    · intro h
      have hEq : u = encodeLocalVar v O (f, 0) := by
        simpa [encodeLocalVar_eq, T, mkOntTable_n] using h
      rw [hEq, decodeLocalVar_encodeLocalVar v O hf]
    · intro h
      have := congrArg (encodeLocalVar v O) h
      rw [encodeLocalVar_decodeLocalVar v O hu] at this
      simpa [encodeLocalVar_eq, T, mkOntTable_n] using this
  | roleFeat r f =>
    rw [FeaturePath.featName_roleFeat] at hf
    have hrM : r ∈ O.roles := hr r (by simp)
    simp only [matchLocalPathVar, spec, ↓reduceIte, List.any_eq_true, List.mem_range,
      Bool.and_eq_true, beq_iff_eq, decodeAug_succ, Set.mem_ofPred_eq, hrM, true_and]
    constructor
    · rintro ⟨j, hj, hbit, huEq⟩
      have hj' : j < O.nO v := by simpa [T, mkOntTable_n] using hj
      refine ⟨⟨j, hj'⟩, hbit, ?_⟩
      have hEq : u = encodeLocalVar v O (f, (⟨j, hj'⟩ : Fin (O.nO v)).succ) := by
        simpa [encodeLocalVar_eq, T, mkOntTable_n] using huEq
      rw [hEq, decodeLocalVar_encodeLocalVar v O hf]
    · rintro ⟨j, hbit, hdec⟩
      refine ⟨j.val, by simp [T, mkOntTable_n], hbit, ?_⟩
      have := congrArg (encodeLocalVar v O) hdec
      rw [encodeLocalVar_decodeLocalVar v O hu] at this
      simpa [encodeLocalVar_eq, T, mkOntTable_n] using this

theorem checkAugLocalBits_eq_true_iff {L : Language.{0, 0}} (v : Vocabulary L)
    {D : Type*} [L.Structure D] [Nonempty D] (O : Ontology L)
    (hno : IsEmpty (L.Relations 0))
    (cspCheck : FinConstraintSystem L → Bool) (bs : List Bool)
    (hOracle : ∀ cs,
      cs = csListOfBits v (localVarCount (mkOntTable v O)) (augCSBits (mkOntTable v O) bs) →
      (cspCheck cs = true ↔ cs.toSet.Satisfiable D)) :
    checkAugLocalBits v (mkOntTable v O) cspCheck bs = true ↔
      IsAugmentedType O (O.nO v) (decodeAug v O bs) ∧
      IsLocallyRealizable O D (decodeAug v O bs) := by
  classical
  let T := mkOntTable v O
  let V := localVarCount T
  let csB := augCSBits T bs
  have hsat_iff : (csListOfBits v V csB).toSet.Satisfiable D ↔
      (decodeAug v O bs).cs.Satisfiable D := by
    simp only [ConstraintSystem.satisfiable_iff, ConstraintSystem.isSolution_iff, decodeAug_cs]
    constructor
    · rintro ⟨h, hh⟩
      let d₀ : D := Classical.arbitrary D
      refine ⟨fun lv => if lv.1 ∈ O.feats then h (encodeLocalVar v O lv) else d₀, ?_⟩
      intro c hc
      rw [ConstraintSystem.mem_mapVars_iff] at hc
      rcases hc with ⟨c', hc', rfl⟩
      have hcomp : (fun lv : LocalVar (O.nO v) =>
          if lv.1 ∈ O.feats then h (encodeLocalVar v O lv) else d₀) ∘
          (decodeLocalVar v O ∘ c'.args) = h ∘ c'.args := by
        funext j
        have hu : c'.args j < V :=
          var_lt_of_mem_csListOfBits v V csB (ConstraintSystem.mem_vars_iff.mpr ⟨c', hc', j, rfl⟩)
        have hpos : 0 < O.nO v + 1 := Nat.succ_pos _
        have hdiv : c'.args j / (O.nO v + 1) < (ontFeats v O).length := by
          simp only [V, localVarCount_eq, T, mkOntTable_nF, mkOntTable_n] at hu
          exact (Nat.div_lt_iff_lt_mul hpos).mpr hu
        have hf : (decodeLocalVar v O (c'.args j)).1 ∈ O.feats := by
          rw [← mem_ontFeats_iff v]
          simp only [decodeLocalVar_eq, List.getD_eq_getElem?_getD,
            List.getElem?_eq_getElem hdiv, Option.getD_some]
          exact List.getElem_mem hdiv
        simp only [Function.comp_apply, hf, ↓reduceIte, encodeLocalVar_decodeLocalVar v O hu]
      simpa only [hcomp] using hh c' hc'
    · rintro ⟨h, hh⟩
      refine ⟨h ∘ decodeLocalVar v O, fun c hc => ?_⟩
      exact hh ⟨c.arity, c.pred, decodeLocalVar v O ∘ c.args⟩
        (ConstraintSystem.mem_mapVars_iff.mpr ⟨c, hc, rfl⟩)
  have hcomp_iff : (csListOfBits v V csB).toSet.IsComplete ↔ (decodeAug v O bs).cs.IsComplete := by
    simp only [ConstraintSystem.isComplete_iff, decodeAug_cs]
    constructor
    · intro h k
      rcases h k with hemp | huniq
      · exact Or.inl hemp
      · right
        intro args hvars
        have hEx : ∀ j, ∃ u < V, u ∈ (csListOfBits v V csB).toSet.vars ∧
            decodeLocalVar v O u = args j := by
          intro j
          rw [ConstraintSystem.vars_mapVars] at hvars
          rcases hvars j with ⟨u, hu, hEq⟩
          exact ⟨u, var_lt_of_mem_csListOfBits v V csB hu, hu, hEq⟩
        let uArgs : Fin k → ℕ := fun j => (hEx j).choose
        have huVars : ∀ j, uArgs j ∈ (csListOfBits v V csB).toSet.vars :=
          fun j => (hEx j).choose_spec.2.1
        have huDec : decodeLocalVar v O ∘ uArgs = args := by
          funext j; exact (hEx j).choose_spec.2.2
        obtain ⟨P, hP, hPuniq⟩ := huniq uArgs huVars
        refine ⟨P, ConstraintSystem.mem_mapVars_iff.mpr ⟨⟨k, P, uArgs⟩, hP, by rw [huDec]⟩,
          fun P' hP' => ?_⟩
        dsimp only at hP'
        rw [ConstraintSystem.mem_mapVars_iff] at hP'
        rcases hP' with ⟨c', hc', hEq⟩
        cases c' with | mk k' P'' args' =>
        rcases Constraint.mk.inj hEq with ⟨rfl, hPe, hAe⟩
        cases eq_of_heq hPe
        have hargsEq : args' = uArgs := by
          funext j
          have h1 : args' j < V :=
            var_lt_of_mem_csListOfBits v V csB (ConstraintSystem.mem_vars_iff.mpr ⟨_, hc', j, rfl⟩)
          have h2 : uArgs j < V := (hEx j).choose_spec.1
          apply decodeLocalVar_injOn v O h1 h2
          exact (congrFun (eq_of_heq hAe) j).trans (congrFun huDec j).symm
        exact hPuniq P'' (hargsEq ▸ hc')
    · intro h k
      rcases h k with hemp | huniq
      · exact Or.inl hemp
      · right
        intro args hvars
        have hvars' : ∀ j, decodeLocalVar v O (args j) ∈
            ((csListOfBits v V csB).toSet.mapVars (decodeLocalVar v O)).vars := by
          intro j
          rw [ConstraintSystem.vars_mapVars]
          exact ⟨args j, hvars j, rfl⟩
        obtain ⟨P, hP, hPuniq⟩ := huniq (decodeLocalVar v O ∘ args) hvars'
        rw [ConstraintSystem.mem_mapVars_iff] at hP
        rcases hP with ⟨c, hc, hEq⟩
        cases c with | mk k' P' args' =>
        rcases Constraint.mk.inj hEq with ⟨rfl, hPe, hAe⟩
        cases eq_of_heq hPe
        have hargsEq : args' = args := by
          funext j
          have h1 : args' j < V :=
            var_lt_of_mem_csListOfBits v V csB (ConstraintSystem.mem_vars_iff.mpr ⟨_, hc, j, rfl⟩)
          have h2 : args j < V := var_lt_of_mem_csListOfBits v V csB (hvars j)
          exact decodeLocalVar_injOn v O h1 h2 (congrFun (eq_of_heq hAe) j)
        subst hargsEq
        refine ⟨P', hc, fun P'' hP'' =>
          hPuniq P'' (ConstraintSystem.mem_mapVars_iff.mpr ⟨_, hP'', rfl⟩)⟩
  have hmatch_gen : ∀ (k : ℕ) (P : L.Relations k) (ps : Fin k → FeaturePath)
      (hcl : .existsCD k P ps ∈ O.closureM) (p : Fin v.count) (hpsym : v.symbol p = ⟨k, P⟩)
      (idx : ℕ), idx < V ^ v.arity p →
      let specs := (List.ofFn ps).map fun fp => match fp with
        | .feat f => (false, 0, idxOfByEq (ontFeats v O) f)
        | .roleFeat r f => (true, idxOfByEq (ontRoles v O) r, idxOfByEq (ontFeats v O) f)
      (((decodeTuple V (v.arity p) idx).zip specs).all
          fun us => matchLocalPathVar T bs us.2 us.1) = true ↔
        ∀ m : Fin k, match ps m with
          | .feat f => decodeLocalVar v O ((decodeTuple V (v.arity p) idx).getD m.val 0) = (f, 0)
          | .roleFeat r f => ∃ j : Fin (O.nO v), j ∈ (decodeAug v O bs).succ r ∧
              decodeLocalVar v O ((decodeTuple V (v.arity p) idx).getD m.val 0) =
                (f, j.succ) := by
    intro k P ps hcl p hpsym idx hidx specs
    have hpk : v.arity p = k := congrArg Sigma.fst hpsym
    have hlen1 : (decodeTuple V (v.arity p) idx).length = k := by
      rw [length_decodeTuple, hpk]
    have hlen2 : specs.length = k := by simp [specs]
    have hVpos : 0 < V := pos_of_lt_pow_arity v hno p hidx
    rw [List.all_eq_true]
    constructor
    · intro hall m
      have hm1 : m.val < (decodeTuple V (v.arity p) idx).length := by omega
      have hm2 : m.val < specs.length := by omega
      have hmemZ : ((decodeTuple V (v.arity p) idx)[m.val], specs[m.val]) ∈
          (decodeTuple V (v.arity p) idx).zip specs := by
        rw [List.mem_iff_getElem]
        exact ⟨m.val, by simp [hm1, hm2], by simp⟩
      have hmv := hall _ hmemZ
      dsimp only at hmv
      have hu : (decodeTuple V (v.arity p) idx)[m.val] < V :=
        mem_decodeTuple_lt hVpos (List.getElem_mem hm1)
      have hspecm : specs[m.val] = match ps m with
          | .feat f => (false, 0, idxOfByEq (ontFeats v O) f)
          | .roleFeat r f => (true, idxOfByEq (ontRoles v O) r, idxOfByEq (ontFeats v O) f) := by
        simp [specs]
      rw [hspecm] at hmv
      have hget : (decodeTuple V (v.arity p) idx).getD m.val 0 =
          (decodeTuple V (v.arity p) idx)[m.val] := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hm1, Option.getD_some]
      rw [hget]
      cases hpm : ps m with
      | feat f =>
        have hf : (FeaturePath.feat f).featName ∈ O.feats := hpm ▸ O.feat_mem_of_existsCD hcl m
        have hiff := matchLocalPathVar_iff v O bs (.feat f) hf (fun _ h => by simp at h) hu
        dsimp only at hiff
        rw [hpm] at hmv
        exact hiff.mp hmv
      | roleFeat r f =>
        have hf : (FeaturePath.roleFeat r f).featName ∈ O.feats :=
          hpm ▸ O.feat_mem_of_existsCD hcl m
        have hr : ∀ r', r' ∈ (FeaturePath.roleFeat r f).roles → r' ∈ O.roles := by
          intro r' hr'
          simp only [FeaturePath.roles_roleFeat, List.mem_singleton] at hr'
          subst hr'
          exact O.role_mem_of_existsCD hcl hpm
        have hiff := matchLocalPathVar_iff v O bs (.roleFeat r f) hf hr hu
        dsimp only at hiff
        rw [hpm] at hmv
        exact hiff.mp hmv
    · intro hall us hus
      rw [List.mem_iff_getElem] at hus
      rcases hus with ⟨m, hm, rfl⟩
      simp only [List.length_zip, hlen1, hlen2, min_self] at hm
      have hm1 : m < (decodeTuple V (v.arity p) idx).length := by omega
      simp only [List.getElem_zip]
      have hu : (decodeTuple V (v.arity p) idx)[m] < V :=
        mem_decodeTuple_lt hVpos (List.getElem_mem hm1)
      have hspecm : specs[m]'(by omega) = match ps ⟨m, hm⟩ with
          | .feat f => (false, 0, idxOfByEq (ontFeats v O) f)
          | .roleFeat r f => (true, idxOfByEq (ontRoles v O) r, idxOfByEq (ontFeats v O) f) := by
        simp [specs]
      rw [hspecm]
      have hget : (decodeTuple V (v.arity p) idx).getD m 0 =
          (decodeTuple V (v.arity p) idx)[m] := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hm1, Option.getD_some]
      have hmHall := hall ⟨m, hm⟩
      rw [hget] at hmHall
      cases hpm : ps ⟨m, hm⟩ with
      | feat f =>
        have hf : (FeaturePath.feat f).featName ∈ O.feats :=
          hpm ▸ O.feat_mem_of_existsCD hcl ⟨m, hm⟩
        have hiff := matchLocalPathVar_iff v O bs (.feat f) hf (fun _ h => by simp at h) hu
        dsimp only at hiff
        rw [hpm] at hmHall
        exact hiff.mpr hmHall
      | roleFeat r f =>
        have hf : (FeaturePath.roleFeat r f).featName ∈ O.feats :=
          hpm ▸ O.feat_mem_of_existsCD hcl ⟨m, hm⟩
        have hr : ∀ r', r' ∈ (FeaturePath.roleFeat r f).roles → r' ∈ O.roles := by
          intro r' hr'
          simp only [FeaturePath.roles_roleFeat, List.mem_singleton] at hr'
          subst hr'
          exact O.role_mem_of_existsCD hcl hpm
        have hiff := matchLocalPathVar_iff v O bs (.roleFeat r f) hf hr hu
        dsimp only at hiff
        rw [hpm] at hmHall
        exact hiff.mpr hmHall
  unfold checkAugLocalBits
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, List.mem_finRange, true_imp_iff]
  constructor
  · rintro ⟨⟨⟨⟨htypes, hcomp⟩, hcd⟩, hsat⟩, hex⟩
    have hroot : IsType O (decodeAug v O bs).root := by
      have := htypes 0 (Nat.succ_pos _)
      simpa only [decodeAug_root, Nat.zero_mul, checkTypeBits_eq_true_iff] using this
    have hsucc : ∀ i : Fin (O.nO v), IsType O ((decodeAug v O bs).succTypes i) := by
      intro i
      have := htypes (i.val + 1) (by simp only [mkOntTable_n]; omega)
      simpa only [decodeAug_succTypes, checkTypeBits_eq_true_iff] using this
    have hfeats : ∀ lv ∈ (decodeAug v O bs).cs.vars, lv.1 ∈ O.feats := by
      intro lv hlv
      rw [decodeAug_cs, ConstraintSystem.vars_mapVars] at hlv
      rcases hlv with ⟨u, hu, rfl⟩
      have hult := var_lt_of_mem_csListOfBits v V csB hu
      have hpos : 0 < O.nO v + 1 := Nat.succ_pos _
      have hdiv : u / (O.nO v + 1) < (ontFeats v O).length := by
        simp only [V, localVarCount_eq, T, mkOntTable_nF, mkOntTable_n] at hult
        exact (Nat.div_lt_iff_lt_mul hpos).mpr hult
      rw [← mem_ontFeats_iff v]
      simp only [decodeLocalVar_eq, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem hdiv, Option.getD_some]
      exact List.getElem_mem hdiv
    have hcdIff : ∀ (k : ℕ) (P : L.Relations k) (ps : Fin k → FeaturePath),
        .existsCD k P ps ∈ O.closureM →
        (.existsCD k P ps ∈ (decodeAug v O bs).root ↔
          ∃ vs : Fin k → LocalVar (O.nO v),
            ⟨k, P, vs⟩ ∈ (decodeAug v O bs).cs ∧
            ∀ m : Fin k, match ps m with
              | .feat f => vs m = (f, 0)
              | .roleFeat r f => ∃ j : Fin (O.nO v), j ∈ (decodeAug v O bs).succ r ∧
                  vs m = (f, j.succ)) := by
      intro k P ps hcl
      let p : Fin v.count := v.symbol.symm ⟨k, P⟩
      have hpsym : v.symbol p = ⟨k, P⟩ := v.symbol.apply_symm_apply ⟨k, P⟩
      have hpk : v.arity p = k := congrArg Sigma.fst hpsym
      have hentry : ((Concept.existsCD k P ps).toRPN v, v.index ⟨k, P⟩, List.ofFn ps) ∈
          ontCDEntries v O := (mem_ontCDEntries_iff v).mpr ⟨k, P, ps, hcl, rfl⟩
      let specs := (List.ofFn ps).map fun fp => match fp with
        | .feat f => (false, 0, idxOfByEq (ontFeats v O) f)
        | .roleFeat r f => (true, idxOfByEq (ontRoles v O) r, idxOfByEq (ontFeats v O) f)
      have heMem : (idxOfByEq (ontClosureRPN v O) ((Concept.existsCD k P ps).toRPN v),
          p.val, specs) ∈ T.cdIdxs := by
        rw [show T.cdIdxs = (mkOntTable v O).cdIdxs from rfl, mkOntTable_cdIdxs]
        refine List.mem_map.mpr ⟨_, hentry, ?_⟩
        have hpIdx : idxOfByEq ((List.finRange v.count).map Fin.val) (v.index ⟨k, P⟩) = p.val := by
          rw [idxOfByEq_predVals v (v.index_lt ⟨k, P⟩)]
          rfl
        dsimp only [specs]
        rw [hpIdx]
        rfl
      have hcdP := hcd p _ heMem
      simp only [beq_self_eq_true, ↓reduceIte, beq_iff_eq] at hcdP
      simp only [decodeAug_root, decodeAug_cs, mem_decodeType_iff, hcl, true_and, Nat.zero_add]
      rw [hcdP, List.any_eq_true]
      constructor
      · rintro ⟨idx, hidxR, hbitAnd⟩
        rw [List.mem_range] at hidxR
        rw [Bool.and_eq_true] at hbitAnd
        obtain ⟨hbit, hall⟩ := hbitAnd
        refine ⟨fun m => decodeLocalVar v O ((decodeTuple V (v.arity p) idx).getD m.val 0), ?_,
          (hmatch_gen k P ps hcl p hpsym idx hidxR).mp hall⟩
        refine ConstraintSystem.mem_mapVars_iff.mpr
          ⟨⟨k, P, fun m => (decodeTuple V (v.arity p) idx).getD m.val 0⟩, ?_, rfl⟩
        rw [FinConstraintSystem.mem_toSet, mem_csListOfBits_iff]
        refine ⟨p, idx, hidxR, hbit, ?_⟩
        exact constraint_mk_eq hpk.symm (Sigma.ext_iff.mp hpsym).2.symm fun _ => rfl
      · rintro ⟨vs, hvsMem, hvsMatch⟩
        rw [ConstraintSystem.mem_mapVars_iff] at hvsMem
        rcases hvsMem with ⟨c, hc, hEq⟩
        rw [FinConstraintSystem.mem_toSet, mem_csListOfBits_iff] at hc
        rcases hc with ⟨q, idx, hidx, hbit, rfl⟩
        rcases Constraint.mk.inj hEq with ⟨hqk, hPe, hAe⟩
        have hpq : q = p := by
          apply v.symbol.injective
          rw [hpsym]
          exact Sigma.ext hqk hPe
        subst q
        refine ⟨idx, List.mem_range.mpr hidx, ?_⟩
        rw [Bool.and_eq_true]
        refine ⟨hbit, (hmatch_gen k P ps hcl p hpsym idx hidx).mpr fun m => ?_⟩
        have hvs_eq :
            vs m = decodeLocalVar v O ((decodeTuple V (v.arity p) idx).getD m.val 0) :=
          (heq_fun_apply hqk hAe m).symm
        have hm := hvsMatch m
        rw [hvs_eq] at hm
        exact hm
    refine ⟨⟨hroot, hsucc, ⟨hcomp_iff.mp ((checkCSComplete_eq_true_iff v V csB).mp hcomp),
      hfeats, fun r hr => by
        ext i; simp only [decodeAug_succ, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        exact fun h => hr h.1, hcdIff⟩⟩,
      ⟨hsat_iff.mp ((hOracle _ rfl).mp hsat), fun r C hcl => ?_⟩⟩
    have hrM : r ∈ O.roles := O.role_mem_of_existsRole hcl
    have hCM : C ∈ O.closureM := O.mem_closureM_of_existsRole hcl
    have htr : ((Concept.existsRole r C).toRPN v, r, C.toRPN v) ∈ ontExTriples v O :=
      (mem_ontExTriples_iff v).mpr ⟨r, C, hcl, rfl⟩
    have hexE := hex _ (List.mem_map.mpr ⟨_, htr, rfl⟩)
    rw [beq_iff_eq] at hexE
    simp only [decodeAug_root, decodeAug_succ, decodeAug_succTypes, mem_decodeType_iff, hcl, hCM,
      true_and, Nat.zero_add, Set.mem_ofPred_eq, hrM]
    rw [hexE, List.any_eq_true]
    simp only [List.mem_range, Bool.and_eq_true]
    constructor
    · rintro ⟨j, hj, hbit1, hbit2⟩
      exact ⟨⟨j, by simpa [T, mkOntTable_n] using hj⟩, hbit1, hbit2⟩
    · rintro ⟨j, hbit1, hbit2⟩
      exact ⟨j.val, by simp [mkOntTable_n], hbit1, hbit2⟩
  · rintro ⟨hAug, hLoc⟩
    refine ⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩
    · intro j hj
      rw [checkTypeBits_eq_true_iff]
      cases j with
      | zero => simpa only [decodeAug_root, Nat.zero_mul] using hAug.root_isType
      | succ j' =>
        have hj' : j' < O.nO v := by simp only [mkOntTable_n] at hj; omega
        exact hAug.succ_isType ⟨j', hj'⟩
    · exact (checkCSComplete_eq_true_iff v V csB).mpr (hcomp_iff.mpr hAug.localSystem.complete)
    · intro p e he
      split_ifs with hpEq
      · rw [beq_iff_eq] at hpEq
        rcases List.mem_map.mp he with ⟨⟨cRPN, pIdx, psL⟩, hentry, rfl⟩
        obtain ⟨k, P, ps, hcl, hEq⟩ := (mem_ontCDEntries_iff v).mp hentry
        simp only [Prod.mk.injEq] at hEq
        rcases hEq with ⟨rfl, rfl, rfl⟩
        have hpEq' : v.index ⟨k, P⟩ = p.val := by
          dsimp only at hpEq
          rwa [idxOfByEq_predVals v (v.index_lt ⟨k, P⟩)] at hpEq
        have hpsym : v.symbol p = ⟨k, P⟩ := by
          have : p = v.symbol.symm ⟨k, P⟩ := Fin.ext hpEq'.symm
          rw [this, v.symbol.apply_symm_apply]
        have hpk : v.arity p = k := congrArg Sigma.fst hpsym
        have hcd := hAug.localSystem.cd_iff k P ps hcl
        simp only [decodeAug_root, decodeAug_cs, mem_decodeType_iff, hcl, true_and,
          Nat.zero_add] at hcd
        rw [beq_iff_eq]
        apply Bool.eq_iff_iff.mpr
        rw [List.any_eq_true, hcd]
        constructor
        · rintro ⟨vs, hvsMem, hvsMatch⟩
          rw [ConstraintSystem.mem_mapVars_iff] at hvsMem
          rcases hvsMem with ⟨c, hc, hEq⟩
          rw [FinConstraintSystem.mem_toSet, mem_csListOfBits_iff] at hc
          rcases hc with ⟨q, idx, hidx, hbit, rfl⟩
          rcases Constraint.mk.inj hEq with ⟨hqk, hPe, hAe⟩
          have hpq : q = p := by
            apply v.symbol.injective
            rw [hpsym]
            exact Sigma.ext hqk hPe
          subst q
          refine ⟨idx, List.mem_range.mpr hidx, ?_⟩
          rw [Bool.and_eq_true]
          refine ⟨hbit, (hmatch_gen k P ps hcl p hpsym idx hidx).mpr fun m => ?_⟩
          have hvs_eq :
              vs m = decodeLocalVar v O ((decodeTuple V (v.arity p) idx).getD m.val 0) :=
            (heq_fun_apply hqk hAe m).symm
          have hm := hvsMatch m
          rw [hvs_eq] at hm
          exact hm
        · rintro ⟨idx, hidxR, hbitAnd⟩
          rw [List.mem_range] at hidxR
          rw [Bool.and_eq_true] at hbitAnd
          obtain ⟨hbit, hall⟩ := hbitAnd
          refine ⟨fun m => decodeLocalVar v O ((decodeTuple V (v.arity p) idx).getD m.val 0), ?_,
            (hmatch_gen k P ps hcl p hpsym idx hidxR).mp hall⟩
          refine ConstraintSystem.mem_mapVars_iff.mpr
            ⟨⟨k, P, fun m => (decodeTuple V (v.arity p) idx).getD m.val 0⟩, ?_, rfl⟩
          rw [FinConstraintSystem.mem_toSet, mem_csListOfBits_iff]
          refine ⟨p, idx, hidxR, hbit, ?_⟩
          exact constraint_mk_eq hpk.symm (Sigma.ext_iff.mp hpsym).2.symm fun _ => rfl
      · rfl
    · exact (hOracle _ rfl).mpr (hsat_iff.mpr hLoc.cs_sat)
    · intro e he
      rcases List.mem_map.mp he with ⟨tr, htr, rfl⟩
      obtain ⟨r, C, hcl, rfl⟩ := (mem_ontExTriples_iff v).mp htr
      have hrM := O.role_mem_of_existsRole hcl
      have hCM := O.mem_closureM_of_existsRole hcl
      have hiff := hLoc.existsRole_iff r C hcl
      simp only [decodeAug_root, decodeAug_succ, decodeAug_succTypes, mem_decodeType_iff, hcl,
        hCM, true_and, Nat.zero_add, Set.mem_ofPred_eq, hrM] at hiff
      rw [beq_iff_eq]
      apply Bool.eq_iff_iff.mpr
      rw [hiff, List.any_eq_true]
      constructor
      · rintro ⟨j, h1, h2⟩
        exact ⟨j.val, List.mem_range.mpr (by simp [mkOntTable_n]),
          by rw [Bool.and_eq_true]; exact ⟨h1, h2⟩⟩
      · rintro ⟨j, hj, h12⟩
        rw [List.mem_range] at hj
        rw [Bool.and_eq_true] at h12
        exact ⟨⟨j, by simpa [T, mkOntTable_n] using hj⟩, h12.1, h12.2⟩

/-! ### Merged Local Constraint System and Patching Check -/

/-- Variable renaming for the right operand of `mergeLocal` on indices `< V_loc`. -/
@[expose]
def mergeRightIdx (T : OntTable) (i u : ℕ) : ℕ :=
  if u % (T.n + 1) == 0 then
    (u / (T.n + 1)) * (T.n + 1) + (i + 1)
  else
    localVarCount T + u

theorem mergeRightIdx_eq (T : OntTable) (i u : ℕ) :
    mergeRightIdx T i u =
      (if u % (T.n + 1) == 0 then (u / (T.n + 1)) * (T.n + 1) + (i + 1)
      else localVarCount T + u) :=
  rfl

/-- Finite constraint system encoding `mergeLocal (decodeAug bs₁).cs (decodeAug bs₂).cs i`. -/
@[expose]
def mergeCSList {L : Language.{0, 0}} (v : Vocabulary L) (T : OntTable) (i : ℕ)
    (bs₁ bs₂ : List Bool) : FinConstraintSystem L :=
  let V := localVarCount T
  csListOfBits v V bs₁ ++
    (csListOfBits v V bs₂).map fun c => ⟨c.arity, c.pred, mergeRightIdx T i ∘ c.args⟩

theorem mergeCSList_eq {L : Language.{0, 0}} (v : Vocabulary L) (T : OntTable) (i : ℕ)
    (bs₁ bs₂ : List Bool) :
    mergeCSList v T i bs₁ bs₂ =
      csListOfBits v (localVarCount T) bs₁ ++
        (csListOfBits v (localVarCount T) bs₂).map
          fun c => ⟨c.arity, c.pred, mergeRightIdx T i ∘ c.args⟩ :=
  rfl

theorem length_mergeCSList_le {L : Language.{0, 0}} (v : Vocabulary L) (T : OntTable) (i : ℕ)
    (bs₁ bs₂ : List Bool) :
    (mergeCSList v T i bs₁ bs₂).length ≤ 2 * csBitLen v (localVarCount T) := by
  unfold mergeCSList
  rw [List.length_append, List.length_map]
  have h1 := length_csListOfBits_le v (localVarCount T) bs₁
  have h2 := length_csListOfBits_le v (localVarCount T) bs₂
  omega

theorem var_le_of_mem_mergeCSList {L : Language.{0, 0}} (v : Vocabulary L) (T : OntTable)
    {i : ℕ} (hi : i < T.n) (bs₁ bs₂ : List Bool) {c : Constraint L ℕ}
    (hc : c ∈ mergeCSList v T i bs₁ bs₂) (j : Fin c.arity) :
    c.args j ≤ 2 * localVarCount T + T.n + 1 := by
  simp only [mergeCSList, List.mem_append, List.mem_map] at hc
  rcases hc with hc₁ | ⟨c₂, hc₂, rfl⟩
  · have hv := var_lt_of_mem_csListOfBits v (localVarCount T) bs₁
      (ConstraintSystem.mem_vars_iff.mpr ⟨c, FinConstraintSystem.mem_toSet.mpr hc₁, j, rfl⟩)
    omega
  · have hv := var_lt_of_mem_csListOfBits v (localVarCount T) bs₂
      (ConstraintSystem.mem_vars_iff.mpr ⟨c₂, FinConstraintSystem.mem_toSet.mpr hc₂, j, rfl⟩)
    dsimp only [Function.comp_apply, mergeRightIdx]
    split_ifs
    · have hdm := Nat.div_mul_le_self (c₂.args j) (T.n + 1)
      omega
    · omega

theorem mergeCSList_sat_iff {L : Language.{0, 0}} (v : Vocabulary L)
    {D : Type*} [L.Structure D] [Nonempty D] (O : Ontology L)
    (i : Fin (O.nO v)) (bs₁ bs₂ : List Bool) :
    (mergeCSList v (mkOntTable v O) i.val (augCSBits (mkOntTable v O) bs₁)
        (augCSBits (mkOntTable v O) bs₂)).toSet.Satisfiable D ↔
      (mergeLocal (decodeAug v O bs₁).cs (decodeAug v O bs₂).cs i).Satisfiable D := by
  classical
  let T := mkOntTable v O
  let V := localVarCount T
  let cs₁ := csListOfBits v V (augCSBits T bs₁)
  let cs₂ := csListOfBits v V (augCSBits T bs₂)
  have hpos : 0 < O.nO v + 1 := Nat.succ_pos _
  have hmerge_mem : ∀ c, c ∈ (mergeCSList v T i.val (augCSBits T bs₁) (augCSBits T bs₂)).toSet ↔
      c ∈ cs₁.toSet ∨ c ∈ cs₂.toSet.mapVars (mergeRightIdx T i.val) := by
    intro c
    simp only [mergeCSList, FinConstraintSystem.mem_toSet, List.mem_append, List.mem_map,
      ConstraintSystem.mem_mapVars_iff]
    rfl
  simp only [ConstraintSystem.satisfiable_iff, ConstraintSystem.isSolution_iff]
  constructor
  · rintro ⟨h, hh⟩
    let d₀ : D := Classical.arbitrary D
    let g : LocalVar (O.nO v) ⊕ LocalVar (O.nO v) → D := fun
      | .inl lv => if lv.1 ∈ O.feats then h (encodeLocalVar v O lv) else d₀
      | .inr lv => if lv.1 ∈ O.feats then h (V + encodeLocalVar v O lv) else d₀
    refine ⟨g, fun c hc => ?_⟩
    rw [mergeLocal_eq, Set.mem_union] at hc
    rcases hc with hc | hc
    · rw [ConstraintSystem.mem_mapVars_iff] at hc
      rcases hc with ⟨_, hc1, rfl⟩
      rw [decodeAug_cs, ConstraintSystem.mem_mapVars_iff] at hc1
      rcases hc1 with ⟨c₁, hc₁, rfl⟩
      have hcomp : g ∘ (Sum.inl ∘ (decodeLocalVar v O ∘ c₁.args)) = h ∘ c₁.args := by
        funext j
        have hu : c₁.args j < V :=
          var_lt_of_mem_csListOfBits v V _ (ConstraintSystem.mem_vars_iff.mpr ⟨c₁, hc₁, j, rfl⟩)
        have hdiv : c₁.args j / (O.nO v + 1) < (ontFeats v O).length := by
          simp only [V, localVarCount_eq, T, mkOntTable_nF, mkOntTable_n] at hu
          exact (Nat.div_lt_iff_lt_mul hpos).mpr hu
        have hf : (decodeLocalVar v O (c₁.args j)).1 ∈ O.feats := by
          rw [← mem_ontFeats_iff v]
          simp only [decodeLocalVar_eq, List.getD_eq_getElem?_getD,
            List.getElem?_eq_getElem hdiv, Option.getD_some]
          exact List.getElem_mem hdiv
        simp only [Function.comp_apply, g, hf, ↓reduceIte, encodeLocalVar_decodeLocalVar v O hu]
      simpa only [hcomp] using hh c₁ ((hmerge_mem c₁).mpr (Or.inl hc₁))
    · rw [ConstraintSystem.mem_mapVars_iff] at hc
      rcases hc with ⟨_, hc2, rfl⟩
      rw [decodeAug_cs, ConstraintSystem.mem_mapVars_iff] at hc2
      rcases hc2 with ⟨c₂, hc₂, rfl⟩
      have hcomp : g ∘ (mergeRightMap i ∘ (decodeLocalVar v O ∘ c₂.args)) =
          h ∘ (mergeRightIdx T i.val ∘ c₂.args) := by
        funext j
        have hu : c₂.args j < V :=
          var_lt_of_mem_csListOfBits v V _ (ConstraintSystem.mem_vars_iff.mpr ⟨c₂, hc₂, j, rfl⟩)
        have hdiv : c₂.args j / (O.nO v + 1) < (ontFeats v O).length := by
          simp only [V, localVarCount_eq, T, mkOntTable_nF, mkOntTable_n] at hu
          exact (Nat.div_lt_iff_lt_mul hpos).mpr hu
        have hf : (decodeLocalVar v O (c₂.args j)).1 ∈ O.feats := by
          rw [← mem_ontFeats_iff v]
          simp only [decodeLocalVar_eq, List.getD_eq_getElem?_getD,
            List.getElem?_eq_getElem hdiv, Option.getD_some]
          exact List.getElem_mem hdiv
        have hnd : (ontFeats v O).Nodup := nodup_ontFeats v O
        have hidxF : idxOfByEq (ontFeats v O) (decodeLocalVar v O (c₂.args j)).1 =
            c₂.args j / (O.nO v + 1) := by
          simp only [decodeLocalVar_eq, List.getD_eq_getElem?_getD,
            List.getElem?_eq_getElem hdiv, Option.getD_some]
          exact idxOfByEq_getElem_of_nodup hnd hdiv
        simp only [Function.comp_apply, mergeRightIdx, T, mkOntTable_n]
        rcases hlv : decodeLocalVar v O (c₂.args j) with ⟨f, pos⟩
        have hfEq : (decodeLocalVar v O (c₂.args j)).1 = f := congrArg Prod.fst hlv
        have hf' : f ∈ O.feats := hfEq ▸ hf
        cases pos using Fin.cases with
        | zero =>
          have hm : c₂.args j % (O.nO v + 1) = 0 := by
            have := congrArg (fun x : LocalVar (O.nO v) => x.2.val) hlv
            simpa [decodeLocalVar_eq] using this
          have hidxF' : idxOfByEq (ontFeats v O) f = c₂.args j / (O.nO v + 1) := hfEq ▸ hidxF
          rw [mergeRightMap_zero]
          simp only [hm, beq_self_eq_true, ↓reduceIte, g, hf', encodeLocalVar_eq, Fin.val_succ,
            hidxF']
        | succ k =>
          have hm : c₂.args j % (O.nO v + 1) ≠ 0 := by
            have := congrArg (fun x : LocalVar (O.nO v) => x.2.val) hlv
            simp only [decodeLocalVar_eq, Fin.val_succ] at this
            omega
          have henc : encodeLocalVar v O (f, k.succ) = c₂.args j := by
            rw [← hlv, encodeLocalVar_decodeLocalVar v O hu]
          rw [mergeRightMap_succ]
          simp only [beq_eq_false_iff_ne.mpr hm, Bool.false_eq_true, ↓reduceIte, g, hf', henc]
          rfl
      have hmem : ⟨c₂.arity, c₂.pred, mergeRightIdx T i.val ∘ c₂.args⟩ ∈
          (mergeCSList v T i.val (augCSBits T bs₁) (augCSBits T bs₂)).toSet :=
        (hmerge_mem _).mpr (Or.inr (ConstraintSystem.mem_mapVars_iff.mpr ⟨c₂, hc₂, rfl⟩))
      simpa only [hcomp] using hh _ hmem
  · rintro ⟨g, hg⟩
    let h : ℕ → D := fun u =>
      if u < V then g (.inl (decodeLocalVar v O u))
      else g (.inr (decodeLocalVar v O (u - V)))
    refine ⟨h, fun c hc => ?_⟩
    rcases (hmerge_mem c).mp hc with hc₁ | hc₂
    · have hcomp : h ∘ c.args = g ∘ (Sum.inl ∘ (decodeLocalVar v O ∘ c.args)) := by
        funext j
        have hu : c.args j < V :=
          var_lt_of_mem_csListOfBits v V _ (ConstraintSystem.mem_vars_iff.mpr ⟨c, hc₁, j, rfl⟩)
        simp only [Function.comp_apply, h, hu, ↓reduceIte]
      rw [hcomp]
      exact hg ⟨c.arity, c.pred, Sum.inl ∘ (decodeLocalVar v O ∘ c.args)⟩ (by
        rw [mergeLocal_eq, Set.mem_union]
        exact Or.inl (ConstraintSystem.mem_mapVars_iff.mpr
          ⟨_, ConstraintSystem.mem_mapVars_iff.mpr ⟨c, hc₁, rfl⟩, rfl⟩))
    · rw [ConstraintSystem.mem_mapVars_iff] at hc₂
      rcases hc₂ with ⟨c₂, hc₂, rfl⟩
      have hcomp : h ∘ (mergeRightIdx T i.val ∘ c₂.args) =
          g ∘ (mergeRightMap i ∘ (decodeLocalVar v O ∘ c₂.args)) := by
        funext j
        have hu : c₂.args j < V :=
          var_lt_of_mem_csListOfBits v V _ (ConstraintSystem.mem_vars_iff.mpr ⟨c₂, hc₂, j, rfl⟩)
        have hdiv : c₂.args j / (O.nO v + 1) < (ontFeats v O).length := by
          simp only [V, localVarCount_eq, T, mkOntTable_nF, mkOntTable_n] at hu
          exact (Nat.div_lt_iff_lt_mul hpos).mpr hu
        simp only [Function.comp_apply, mergeRightIdx, T, mkOntTable_n]
        rcases hlv : decodeLocalVar v O (c₂.args j) with ⟨f, pos⟩
        cases pos using Fin.cases with
        | zero =>
          have hm : c₂.args j % (O.nO v + 1) = 0 := by
            have := congrArg (fun x : LocalVar (O.nO v) => x.2.val) hlv
            simpa [decodeLocalVar_eq] using this
          have hlt' : c₂.args j / (O.nO v + 1) * (O.nO v + 1) + (i.val + 1) < V := by
            simp only [V, localVarCount_eq, T, mkOntTable_nF, mkOntTable_n]
            have h1 : c₂.args j / (O.nO v + 1) + 1 ≤ (ontFeats v O).length := hdiv
            have := Nat.mul_le_mul_right (O.nO v + 1) h1
            have hi : i.val + 1 < O.nO v + 1 := Nat.succ_lt_succ i.isLt
            nlinarith
          have hdec' : decodeLocalVar v O
              (c₂.args j / (O.nO v + 1) * (O.nO v + 1) + (i.val + 1)) = (f, i.succ) := by
            have hfEq : (decodeLocalVar v O (c₂.args j)).1 = f := congrArg Prod.fst hlv
            ext
            · rw [← hfEq]
              simp only [decodeLocalVar_eq]
              rw [Nat.mul_comm _ (O.nO v + 1), Nat.mul_add_div hpos,
                Nat.div_eq_of_lt (Nat.succ_lt_succ i.isLt), Nat.add_zero]
            · simp only [decodeLocalVar_eq, Fin.val_succ]
              rw [Nat.mul_comm _ (O.nO v + 1), Nat.mul_add_mod,
                Nat.mod_eq_of_lt (Nat.succ_lt_succ i.isLt)]
          rw [mergeRightMap_zero]
          simp only [hm, beq_self_eq_true, ↓reduceIte, h, hlt', hdec']
        | succ k =>
          have hm : c₂.args j % (O.nO v + 1) ≠ 0 := by
            have := congrArg (fun x : LocalVar (O.nO v) => x.2.val) hlv
            simp only [decodeLocalVar_eq, Fin.val_succ] at this
            omega
          have hge : ¬(V + c₂.args j < V) := by omega
          rw [mergeRightMap_succ]
          dsimp only [h, V, T]
          have hge' : ¬(localVarCount (mkOntTable v O) + c₂.args j <
              localVarCount (mkOntTable v O)) := by omega
          simp only [beq_eq_false_iff_ne.mpr hm, Bool.false_eq_true, ↓reduceIte, hge',
            Nat.add_sub_cancel_left, hlv]
      rw [hcomp]
      exact hg ⟨c₂.arity, c₂.pred, mergeRightMap i ∘ (decodeLocalVar v O ∘ c₂.args)⟩ (by
        rw [mergeLocal_eq, Set.mem_union]
        exact Or.inr (ConstraintSystem.mem_mapVars_iff.mpr
          ⟨_, ConstraintSystem.mem_mapVars_iff.mpr ⟨c₂, hc₂, rfl⟩, rfl⟩))

/-- Check `Patches D (decodeAug bs₁) (decodeAug bs₂) i` on bit vectors using `cspCheck`. -/
@[expose]
def checkPatchesBits {L : Language.{0, 0}} (v : Vocabulary L) (T : OntTable)
    (cspCheck : FinConstraintSystem L → Bool) (i : ℕ) (bs₁ bs₂ : List Bool) : Bool :=
  let V := localVarCount T
  let csB₁ := augCSBits T bs₁
  let csB₂ := augCSBits T bs₂
  (List.range T.m).all (fun c => bs₂.getD c false == bs₁.getD ((i + 1) * T.m + c) false) &&
  cspCheck (mergeCSList v T i csB₁ csB₂) &&
  (List.range T.nF).all fun fIdx =>
    varInCSBits v V csB₁ (fIdx * (T.n + 1) + (i + 1)) ==
      varInCSBits v V csB₂ (fIdx * (T.n + 1))

theorem checkPatchesBits_eq {L : Language.{0, 0}} (v : Vocabulary L) (T : OntTable)
    (cspCheck : FinConstraintSystem L → Bool) (i : ℕ) (bs₁ bs₂ : List Bool) :
    checkPatchesBits v T cspCheck i bs₁ bs₂ =
      (let V := localVarCount T
      let csB₁ := augCSBits T bs₁
      let csB₂ := augCSBits T bs₂
      (List.range T.m).all (fun c => bs₂.getD c false == bs₁.getD ((i + 1) * T.m + c) false) &&
      cspCheck (mergeCSList v T i csB₁ csB₂) &&
      (List.range T.nF).all fun fIdx =>
        varInCSBits v V csB₁ (fIdx * (T.n + 1) + (i + 1)) ==
          varInCSBits v V csB₂ (fIdx * (T.n + 1))) :=
  rfl

theorem checkPatchesBits_eq_true_iff {L : Language.{0, 0}} (v : Vocabulary L)
    {D : Type*} [L.Structure D] [Nonempty D] (O : Ontology L)
    (cspCheck : FinConstraintSystem L → Bool)
    (i : Fin (O.nO v)) (bs₁ bs₂ : List Bool)
    (hOracle : cspCheck (mergeCSList v (mkOntTable v O) i.val
        (augCSBits (mkOntTable v O) bs₁) (augCSBits (mkOntTable v O) bs₂)) = true ↔
      (mergeCSList v (mkOntTable v O) i.val
        (augCSBits (mkOntTable v O) bs₁) (augCSBits (mkOntTable v O) bs₂)).toSet.Satisfiable D) :
    checkPatchesBits v (mkOntTable v O) cspCheck i.val bs₁ bs₂ = true ↔
      Patches D (decodeAug v O bs₁) (decodeAug v O bs₂) i := by
  let T := mkOntTable v O
  let V := localVarCount T
  let csB₁ := augCSBits T bs₁
  let csB₂ := augCSBits T bs₂
  have hcl_nd : (ontClosureRPN v O).Nodup := nodup_ontClosureRPN v O
  have hft_nd : (ontFeats v O).Nodup := nodup_ontFeats v O
  unfold checkPatchesBits
  rw [patches_iff]
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, beq_iff_eq]
  have hroot_iff :
      (∀ c < T.m, bs₂.getD c false = bs₁.getD ((i.val + 1) * T.m + c) false) ↔
      (decodeAug v O bs₂).root = (decodeAug v O bs₁).succTypes i := by
    constructor
    · intro h
      ext C
      simp only [decodeAug_root, decodeAug_succTypes, mem_decodeType_iff, Nat.zero_add]
      constructor <;> rintro ⟨hCM, hbit⟩
      · have hlt := idxOfByEq_lt_of_mem ((mem_ontClosureRPN_iff v).mpr ⟨C, hCM, rfl⟩)
        exact ⟨hCM, (h _ hlt).symm.trans hbit⟩
      · have hlt := idxOfByEq_lt_of_mem ((mem_ontClosureRPN_iff v).mpr ⟨C, hCM, rfl⟩)
        exact ⟨hCM, (h _ hlt).trans hbit⟩
    · intro hEq c hc
      have hc' : c < (ontClosureRPN v O).length := by simpa [T, mkOntTable_m] using hc
      obtain ⟨C, hCM, hCRPN⟩ := (mem_ontClosureRPN_iff v).mp (List.getElem_mem hc')
      have hidx : idxOfByEq (ontClosureRPN v O) (C.toRPN v) = c := by
        rw [hCRPN]
        exact idxOfByEq_getElem_of_nodup hcl_nd hc'
      have hmem := Set.ext_iff.mp hEq C
      simp only [decodeAug_root, decodeAug_succTypes, mem_decodeType_iff, hCM, true_and,
        Nat.zero_add, hidx] at hmem
      exact Bool.eq_iff_iff.mpr hmem
  have hvar_in_aug : ∀ (bs : List Bool) (f : ℕ) (j : Fin (O.nO v + 1)),
      (f, j) ∈ (decodeAug v O bs).cs.vars ↔
        f ∈ O.feats ∧ varInCSBits v V (augCSBits T bs) (encodeLocalVar v O (f, j)) = true := by
    intro bs f j
    rw [decodeAug_cs, ConstraintSystem.vars_mapVars, varInCSBits_eq_true_iff]
    constructor
    · rintro ⟨u, hu, hdec⟩
      have hult := var_lt_of_mem_csListOfBits v V _ hu
      have hpos : 0 < O.nO v + 1 := Nat.succ_pos _
      have hdiv : u / (O.nO v + 1) < (ontFeats v O).length := by
        simp only [V, localVarCount_eq, T, mkOntTable_nF, mkOntTable_n] at hult
        exact (Nat.div_lt_iff_lt_mul hpos).mpr hult
      have hf : f ∈ O.feats := by
        have hfEq : (decodeLocalVar v O u).1 = f := congrArg Prod.fst hdec
        rw [← mem_ontFeats_iff v, ← hfEq]
        simp only [decodeLocalVar_eq, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem hdiv, Option.getD_some]
        exact List.getElem_mem hdiv
      have huEq : encodeLocalVar v O (f, j) = u := by
        rw [← hdec, encodeLocalVar_decodeLocalVar v O hult]
      exact ⟨hf, huEq ▸ hu⟩
    · rintro ⟨hf, hu⟩
      exact ⟨encodeLocalVar v O (f, j), hu, decodeLocalVar_encodeLocalVar v O hf⟩
  have hvars_iff :
      (∀ fIdx < T.nF,
        varInCSBits v V csB₁ (fIdx * (T.n + 1) + (i.val + 1)) =
          varInCSBits v V csB₂ (fIdx * (T.n + 1))) ↔
      (∀ f : ℕ, (f, i.succ) ∈ (decodeAug v O bs₁).cs.vars ↔
        (f, 0) ∈ (decodeAug v O bs₂).cs.vars) := by
    constructor
    · intro h f
      rw [hvar_in_aug, hvar_in_aug]
      constructor <;> rintro ⟨hf, hv⟩
      · have hlt := idxOfByEq_lt_of_mem ((mem_ontFeats_iff v).mpr hf)
        have hEq := h _ hlt
        refine ⟨hf, ?_⟩
        simpa [encodeLocalVar_eq, T, mkOntTable_n] using
          hEq.symm.trans (by simpa [encodeLocalVar_eq, T, mkOntTable_n] using hv)
      · have hlt := idxOfByEq_lt_of_mem ((mem_ontFeats_iff v).mpr hf)
        have hEq := h _ hlt
        refine ⟨hf, ?_⟩
        simpa [encodeLocalVar_eq, T, mkOntTable_n] using
          hEq.trans (by simpa [encodeLocalVar_eq, T, mkOntTable_n] using hv)
    · intro h fIdx hfIdx
      have hfIdx' : fIdx < (ontFeats v O).length := by simpa [T, mkOntTable_nF] using hfIdx
      let f := (ontFeats v O)[fIdx]'hfIdx'
      have hfM : f ∈ O.feats := (mem_ontFeats_iff v).mp (List.getElem_mem hfIdx')
      have hidx : idxOfByEq (ontFeats v O) f = fIdx := idxOfByEq_getElem_of_nodup hft_nd hfIdx'
      have hiff := h f
      rw [hvar_in_aug, hvar_in_aug] at hiff
      simp only [hfM, true_and, encodeLocalVar_eq, hidx, Fin.val_succ, Fin.val_zero,
        Nat.add_zero] at hiff
      have hiff' : varInCSBits v V csB₁ (fIdx * (T.n + 1) + (i.val + 1)) = true ↔
          varInCSBits v V csB₂ (fIdx * (T.n + 1)) = true := by
        simpa only [T, mkOntTable_n] using hiff
      exact Bool.eq_iff_iff.mpr hiff'
  rw [hroot_iff, hOracle, mergeCSList_sat_iff v O i bs₁ bs₂, hvars_iff]
  tauto

/-- Check `SetPatches` of `bs` against the subset of `validAugs` marked `true` in `alive`. -/
@[expose]
def checkSetPatchedBits {L : Language.{0, 0}} (v : Vocabulary L) (T : OntTable)
    (validAugs : List (List Bool)) (alive : List Bool)
    (cspCheck : FinConstraintSystem L → Bool) (bs : List Bool) : Bool :=
  (List.range T.nR).all fun rIdx =>
    (List.range T.n).all fun i =>
      if bs.getD ((T.n + 1) * T.m + rIdx * T.n + i) false then
        (validAugs.zip alive).any fun p =>
          p.2 && checkPatchesBits v T cspCheck i bs p.1
      else true

theorem checkSetPatchedBits_eq {L : Language.{0, 0}} (v : Vocabulary L) (T : OntTable)
    (validAugs : List (List Bool)) (alive : List Bool)
    (cspCheck : FinConstraintSystem L → Bool) (bs : List Bool) :
    checkSetPatchedBits v T validAugs alive cspCheck bs =
      ((List.range T.nR).all fun rIdx =>
        (List.range T.n).all fun i =>
          if bs.getD ((T.n + 1) * T.m + rIdx * T.n + i) false then
            (validAugs.zip alive).any fun p =>
              p.2 && checkPatchesBits v T cspCheck i bs p.1
          else true) :=
  rfl

theorem checkSetPatchedBits_eq_true_iff {L : Language.{0, 0}} (v : Vocabulary L)
    {D : Type*} [L.Structure D] [Nonempty D] (O : Ontology L)
    (validAugs : List (List Bool)) (alive : List Bool)
    (cspCheck : FinConstraintSystem L → Bool) (bs : List Bool)
    (hOracle : ∀ i : Fin (O.nO v), ∀ bs' ∈ validAugs,
      cspCheck (mergeCSList v (mkOntTable v O) i.val
          (augCSBits (mkOntTable v O) bs) (augCSBits (mkOntTable v O) bs')) = true ↔
        (mergeCSList v (mkOntTable v O) i.val
          (augCSBits (mkOntTable v O) bs) (augCSBits (mkOntTable v O) bs')).toSet.Satisfiable D) :
    checkSetPatchedBits v (mkOntTable v O) validAugs alive cspCheck bs = true ↔
      SetPatches D O {t | ∃ bs', (bs', true) ∈ validAugs.zip alive ∧ decodeAug v O bs' = t}
        (decodeAug v O bs) := by
  let T := mkOntTable v O
  have hr_nd : (ontRoles v O).Nodup := nodup_ontRoles v O
  unfold checkSetPatchedBits
  rw [setPatches_iff]
  simp only [List.all_eq_true, List.mem_range]
  constructor
  · intro h r hr i hi
    have hrmem := (mem_ontRoles_iff v).mpr hr
    have hrlt := idxOfByEq_lt_of_mem hrmem
    have hbit : bs.getD
        ((T.n + 1) * T.m + idxOfByEq (ontRoles v O) r * T.n + i.val) false = true := hi.2
    have hchk :=
      h (idxOfByEq (ontRoles v O) r) hrlt i.val (by simp [mkOntTable_n])
    dsimp only [T] at hbit
    simp only [hbit, ↓reduceIte, List.any_eq_true] at hchk
    rcases hchk with ⟨⟨bs', b⟩, hmemZ, hbAnd⟩
    rw [Bool.and_eq_true] at hbAnd
    rcases hbAnd with ⟨rfl, hpchk⟩
    have hbs' : bs' ∈ validAugs := (List.of_mem_zip hmemZ).1
    exact ⟨decodeAug v O bs', ⟨bs', hmemZ, rfl⟩,
      (checkPatchesBits_eq_true_iff v O cspCheck i bs bs' (hOracle i bs' hbs')).mp hpchk⟩
  · intro h rIdx hrIdx i hi
    split_ifs with hbit
    · have hrIdx' : rIdx < (ontRoles v O).length := by simpa [T, mkOntTable_nR] using hrIdx
      let r := (ontRoles v O)[rIdx]'hrIdx'
      have hrM : r ∈ O.roles := (mem_ontRoles_iff v).mp (List.getElem_mem hrIdx')
      have hrIdxEq : idxOfByEq (ontRoles v O) r = rIdx := idxOfByEq_getElem_of_nodup hr_nd hrIdx'
      let iFin : Fin (O.nO v) := ⟨i, by simpa [T, mkOntTable_n] using hi⟩
      have hiSucc : iFin ∈ (decodeAug v O bs).succ r := ⟨hrM, by simpa [hrIdxEq] using hbit⟩
      obtain ⟨t', ⟨bs', hmemZ, rfl⟩, hpatch⟩ := h r hrM iFin hiSucc
      have hbs' : bs' ∈ validAugs := (List.of_mem_zip hmemZ).1
      rw [List.any_eq_true]
      refine ⟨(bs', true), hmemZ, ?_⟩
      rw [Bool.and_eq_true]
      exact ⟨rfl,
        (checkPatchesBits_eq_true_iff v O cspCheck iFin bs bs' (hOracle iFin bs' hbs')).mpr hpatch⟩
    · rfl


end Papers.arxiv_2405_19096
