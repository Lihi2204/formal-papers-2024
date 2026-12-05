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
# Bit-Vector Codec and Validator for ABox Types

This module defines the bit-vector codec (`decodeABox`, `encodeABox`) and executable Boolean
validator (`checkABoxBits`) for ABox types in the type-elimination procedure of `arXiv:2405.19096`,
and proves exact semantic equivalence with `IsABoxType`.

## Main definitions

* `aboxAugSlice`, `aboxCSBits`, `decodeABoxVar`, `encodeABoxVar`, `decodeABox`, `encodeABox`:
  bit-vector codec for ABox types.
* `matchABoxPathVar`, `checkABoxBits`: executable Boolean validator for ABox types.

## Main results

* `decodeABox_encodeABox_agree`, `checkABoxBits_eq_true_iff`: round-trip agreement and exact
  semantic equivalence with `IsABoxType`.
-/

open FirstOrder FirstOrder.Language Cslib.Logic Turing.MultiTapeTM

public section

namespace Papers.arxiv_2405_19096

/-! ### Bit-Vector Codec and Validator for ABox Types -/

/-- Slice the `aIdx`-th individual's augmented-type bit vector out of an ABox bit vector `ab`. -/
@[expose]
def aboxAugSlice {L : Language.{0, 0}} (v : Vocabulary L) (T : OntTable)
    (ab : List Bool) (aIdx : ℕ) : List Bool :=
  (ab.drop (aIdx * augBitLen v T)).take (augBitLen v T)

theorem aboxAugSlice_eq {L : Language.{0, 0}} (v : Vocabulary L) (T : OntTable)
    (ab : List Bool) (aIdx : ℕ) :
    aboxAugSlice v T ab aIdx = (ab.drop (aIdx * augBitLen v T)).take (augBitLen v T) :=
  rfl

/-- Extract the ABox constraint-system bit slice of an ABox bit vector `ab`. -/
@[expose]
def aboxCSBits {L : Language.{0, 0}} (v : Vocabulary L) (T : OntTable) (ab : List Bool) :
    List Bool :=
  ab.drop (T.nI * augBitLen v T + T.nR * (T.nI * T.nI))

theorem aboxCSBits_eq {L : Language.{0, 0}} (v : Vocabulary L) (T : OntTable) (ab : List Bool) :
    aboxCSBits v T ab = ab.drop (T.nI * augBitLen v T + T.nR * (T.nI * T.nI)) :=
  rfl

/-- Decode an ABox concrete variable `u < V_abox` to `ABoxVar (O.nO v)`. -/
def decodeABoxVar {L : Language.{0, 0}} (v : Vocabulary L) (O : Ontology L) (u : ℕ) :
    ABoxVar (O.nO v) :=
  let V := localVarCount (mkOntTable v O)
  let a := (ontInds O).getD (u / V) 0
  let lv := decodeLocalVar v O (u % V)
  (a, lv.1, lv.2)

/-- Encode an `ABoxVar (O.nO v)` to an index `< V_abox`. -/
def encodeABoxVar {L : Language.{0, 0}} (v : Vocabulary L) (O : Ontology L)
    (av : ABoxVar (O.nO v)) : ℕ :=
  idxOfByEq (ontInds O) av.1 * localVarCount (mkOntTable v O) + encodeLocalVar v O (av.2.1, av.2.2)

theorem encodeABoxVar_lt {L : Language.{0, 0}} (v : Vocabulary L) (O : Ontology L)
    {av : ABoxVar (O.nO v)} (ha : av.1 ∈ O.aboxInds) (hf : av.2.1 ∈ O.feats) :
    encodeABoxVar v O av < aboxVarCount (mkOntTable v O) := by
  have hIa := idxOfByEq_lt_of_mem (mem_ontInds_iff.mpr ha)
  have hlv := encodeLocalVar_lt v O hf
  simp only [encodeABoxVar, aboxVarCount_eq, mkOntTable_nI]
  have h1 : idxOfByEq (ontInds O) av.1 + 1 ≤ (ontInds O).length := hIa
  have := Nat.mul_le_mul_right (localVarCount (mkOntTable v O)) h1
  nlinarith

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

theorem decodeABoxVar_encodeABoxVar {L : Language.{0, 0}} (v : Vocabulary L) (O : Ontology L)
    {av : ABoxVar (O.nO v)} (ha : av.1 ∈ O.aboxInds) (hf : av.2.1 ∈ O.feats) :
    decodeABoxVar v O (encodeABoxVar v O av) = av := by
  have hamem := mem_ontInds_iff.mpr ha
  obtain ⟨halt, haget⟩ := idxOfByEq_spec hamem
  have hlv := encodeLocalVar_lt v O hf
  have hVpos : 0 < localVarCount (mkOntTable v O) := Nat.zero_lt_of_lt hlv
  rcases av with ⟨a, f, j⟩
  have hdiv : (idxOfByEq (ontInds O) a * localVarCount (mkOntTable v O) +
      encodeLocalVar v O (f, j)) / localVarCount (mkOntTable v O) =
      idxOfByEq (ontInds O) a := by
    rw [Nat.mul_comm _ (localVarCount (mkOntTable v O)), Nat.mul_add_div hVpos,
      Nat.div_eq_of_lt hlv, Nat.add_zero]
  have hmod : (idxOfByEq (ontInds O) a * localVarCount (mkOntTable v O) +
      encodeLocalVar v O (f, j)) % localVarCount (mkOntTable v O) =
      encodeLocalVar v O (f, j) := by
    rw [Nat.mul_comm _ (localVarCount (mkOntTable v O)), Nat.mul_add_mod, Nat.mod_eq_of_lt hlv]
  simp only [decodeABoxVar, encodeABoxVar, hdiv, hmod, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem halt, Option.getD_some, haget, decodeLocalVar_encodeLocalVar v O hf]

theorem encodeABoxVar_decodeABoxVar {L : Language.{0, 0}} (v : Vocabulary L) (O : Ontology L)
    {u : ℕ} (hu : u < aboxVarCount (mkOntTable v O)) :
    encodeABoxVar v O (decodeABoxVar v O u) = u := by
  have hnd : (ontInds O).Nodup := nodup_ontInds O
  simp only [aboxVarCount_eq, mkOntTable_nI] at hu
  have hVpos : 0 < localVarCount (mkOntTable v O) := by
    by_contra h0
    have hv0 : localVarCount (mkOntTable v O) = 0 := by omega
    simp [hv0] at hu
  have hdiv : u / localVarCount (mkOntTable v O) < (ontInds O).length :=
    (Nat.div_lt_iff_lt_mul hVpos).mpr hu
  have hmod : u % localVarCount (mkOntTable v O) < localVarCount (mkOntTable v O) :=
    Nat.mod_lt _ hVpos
  simp only [encodeABoxVar, decodeABoxVar, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem hdiv, Option.getD_some, idxOfByEq_getElem_of_nodup hnd hdiv]
  have hlv := encodeLocalVar_decodeLocalVar v O hmod
  simp only [encodeLocalVar_eq] at hlv ⊢
  rw [hlv]
  have hdm := Nat.div_add_mod u (localVarCount (mkOntTable v O))
  nlinarith

theorem decodeABoxVar_injOn {L : Language.{0, 0}} (v : Vocabulary L) (O : Ontology L)
    {u₁ u₂ : ℕ} (h₁ : u₁ < aboxVarCount (mkOntTable v O))
    (h₂ : u₂ < aboxVarCount (mkOntTable v O))
    (hEq : decodeABoxVar v O u₁ = decodeABoxVar v O u₂) : u₁ = u₂ := by
  rw [← encodeABoxVar_decodeABoxVar v O h₁, ← encodeABoxVar_decodeABoxVar v O h₂, hEq]

/-- Decode an ABox bit vector `ab` to an `ABoxType L (O.nO v)`. -/
def decodeABox {L : Language.{0, 0}} (v : Vocabulary L) (O : Ontology L) (ab : List Bool) :
    ABoxType L (O.nO v) :=
  let T := mkOntTable v O
  { aug := fun a => decodeAug v O (aboxAugSlice v T ab (idxOfByEq (ontInds O) a))
    roleAssertions := {t | t.1 ∈ O.roles ∧ t.2.1 ∈ O.aboxInds ∧ t.2.2 ∈ O.aboxInds ∧
      ab.getD (T.nI * augBitLen v T +
        idxOfByEq (ontRoles v O) t.1 * (T.nI * T.nI) +
        idxOfByEq (ontInds O) t.2.1 * T.nI +
        idxOfByEq (ontInds O) t.2.2) false = true}
    cs := (csListOfBits v (aboxVarCount T) (aboxCSBits v T ab)).toSet.mapVars (decodeABoxVar v O) }

/-- Canonical bit-vector encoding of an `ABoxType L (O.nO v)`. -/
noncomputable def encodeABox {L : Language.{0, 0}} (v : Vocabulary L) (O : Ontology L)
    (tA : ABoxType L (O.nO v)) : List Bool :=
  let T := mkOntTable v O
  let augBits := (ontInds O).flatMap fun a => encodeAug v O (tA.aug a)
  let roleBits := (ontRoles v O).flatMap fun r =>
    (ontInds O).flatMap fun a =>
      (ontInds O).map fun b => @decide ((r, a, b) ∈ tA.roleAssertions) (Classical.propDecidable _)
  let csBits := csBitsOfSet v (aboxVarCount T) (tA.cs.mapVars (encodeABoxVar v O))
  augBits ++ roleBits ++ csBits

theorem length_encodeABox {L : Language.{0, 0}} (v : Vocabulary L) (O : Ontology L)
    (tA : ABoxType L (O.nO v)) :
    (encodeABox v O tA).length = aboxBitLen v (mkOntTable v O) := by
  simp [encodeABox, aboxBitLen_eq, List.length_flatMap, length_encodeAug, length_csBitsOfSet,
    mkOntTable_nI, mkOntTable_nR]
  ring

/-- Check whether ABox variable `u < V_abox` matches path spec `(isRole, rIdx, fIdx)` for
individual `aIdx` under `ab`. -/
@[expose]
def matchABoxPathVar {L : Language.{0, 0}} (v : Vocabulary L) (T : OntTable)
    (ab : List Bool) (aIdx : ℕ) (spec : Bool × ℕ × ℕ) (u : ℕ) : Bool :=
  let V := localVarCount T
  let augA := aboxAugSlice v T ab aIdx
  if spec.1 then
    let rIdx := spec.2.1
    let fIdx := spec.2.2
    (List.range T.nI).any (fun bIdx =>
      ab.getD (T.nI * augBitLen v T + rIdx * (T.nI * T.nI) + aIdx * T.nI + bIdx) false &&
      (u == bIdx * V + fIdx * (T.n + 1))) ||
    (List.range T.n).any (fun j =>
      augA.getD ((T.n + 1) * T.m + rIdx * T.n + j) false &&
      (u == aIdx * V + fIdx * (T.n + 1) + (j + 1)))
  else
    let fIdx := spec.2.2
    u == aIdx * V + fIdx * (T.n + 1)

theorem matchABoxPathVar_eq {L : Language.{0, 0}} (v : Vocabulary L) (T : OntTable)
    (ab : List Bool) (aIdx : ℕ) (spec : Bool × ℕ × ℕ) (u : ℕ) :
    matchABoxPathVar v T ab aIdx spec u =
      (let V := localVarCount T
      let augA := aboxAugSlice v T ab aIdx
      if spec.1 then
        (List.range T.nI).any (fun bIdx =>
          ab.getD (T.nI * augBitLen v T + spec.2.1 * (T.nI * T.nI) + aIdx * T.nI + bIdx) false &&
          (u == bIdx * V + spec.2.2 * (T.n + 1))) ||
        (List.range T.n).any (fun j =>
          augA.getD ((T.n + 1) * T.m + spec.2.1 * T.n + j) false &&
          (u == aIdx * V + spec.2.2 * (T.n + 1) + (j + 1)))
      else
        u == aIdx * V + spec.2.2 * (T.n + 1)) :=
  rfl

/-- Check `IsABoxType` and membership of each individual's augmented type in `survivors`. -/
@[expose]
def checkABoxBits {L : Language.{0, 0}} (v : Vocabulary L) (T : OntTable)
    (survivors : List (List Bool)) (cspCheck : FinConstraintSystem L → Bool)
    (ab : List Bool) : Bool :=
  let V := localVarCount T
  let Va := aboxVarCount T
  let csA := aboxCSBits v T ab
  let rOff := T.nI * augBitLen v T
  (List.range T.nI).all (fun aIdx => survivors.any (· == aboxAugSlice v T ab aIdx)) &&
  checkCSComplete v Va csA &&
  cspCheck (csListOfBits v Va csA) &&
  T.aboxConceptIdxs.all (fun ca => (aboxAugSlice v T ab ca.2).getD ca.1 false) &&
  T.aboxRoleIdxs.all (fun rab =>
    ab.getD (rOff + rab.1 * (T.nI * T.nI) + rab.2.1 * T.nI + rab.2.2) false) &&
  (List.range T.nI).all (fun aIdx =>
    let augA := aboxAugSlice v T ab aIdx
    (List.range T.nI).all fun bIdx =>
      let augB := aboxAugSlice v T ab bIdx
      T.exIdxs.all fun e =>
        if !augA.getD e.1 false &&
            ab.getD (rOff + e.2.1 * (T.nI * T.nI) + aIdx * T.nI + bIdx) false
        then !augB.getD e.2.2 false
        else true) &&
  (List.range T.nI).all (fun aIdx =>
    let csLoc := augCSBits T (aboxAugSlice v T ab aIdx)
    (List.finRange v.count).all fun p =>
      let offL := predOffset v V p
      let offA := predOffset v Va p
      let k := v.arity p
      (List.range (V ^ k)).all fun idx =>
        if csLoc.getD (offL + idx) false then
          csA.getD (offA + encodeTuple Va ((decodeTuple V k idx).map (aIdx * V + ·))) false
        else true) &&
  (List.range T.nI).all (fun aIdx =>
    let augA := aboxAugSlice v T ab aIdx
    (List.finRange v.count).all fun p =>
      let offA := predOffset v Va p
      let k := v.arity p
      T.cdIdxs.all fun e =>
        if e.2.1 == p.val && !augA.getD e.1 false then
          (List.range (Va ^ k)).all fun idx =>
            if csA.getD (offA + idx) false then
              !((decodeTuple Va k idx).zip e.2.2).all fun us =>
                matchABoxPathVar v T ab aIdx us.2 us.1
            else true
        else true) &&
  (List.range T.nI).all fun aIdx =>
    let csLoc := augCSBits T (aboxAugSlice v T ab aIdx)
    (List.range V).all fun w =>
      varInCSBits v Va csA (aIdx * V + w) == varInCSBits v V csLoc w

theorem checkABoxBits_eq {L : Language.{0, 0}} (v : Vocabulary L) (T : OntTable)
    (survivors : List (List Bool)) (cspCheck : FinConstraintSystem L → Bool)
    (ab : List Bool) :
    checkABoxBits v T survivors cspCheck ab =
      (let V := localVarCount T
      let Va := aboxVarCount T
      let csA := aboxCSBits v T ab
      let rOff := T.nI * augBitLen v T
      (List.range T.nI).all (fun aIdx => survivors.any (· == aboxAugSlice v T ab aIdx)) &&
      checkCSComplete v Va csA &&
      cspCheck (csListOfBits v Va csA) &&
      T.aboxConceptIdxs.all (fun ca => (aboxAugSlice v T ab ca.2).getD ca.1 false) &&
      T.aboxRoleIdxs.all (fun rab =>
        ab.getD (rOff + rab.1 * (T.nI * T.nI) + rab.2.1 * T.nI + rab.2.2) false) &&
      (List.range T.nI).all (fun aIdx =>
        let augA := aboxAugSlice v T ab aIdx
        (List.range T.nI).all fun bIdx =>
          let augB := aboxAugSlice v T ab bIdx
          T.exIdxs.all fun e =>
            if !augA.getD e.1 false &&
                ab.getD (rOff + e.2.1 * (T.nI * T.nI) + aIdx * T.nI + bIdx) false
            then !augB.getD e.2.2 false
            else true) &&
      (List.range T.nI).all (fun aIdx =>
        let csLoc := augCSBits T (aboxAugSlice v T ab aIdx)
        (List.finRange v.count).all fun p =>
          let offL := predOffset v V p
          let offA := predOffset v Va p
          let k := v.arity p
          (List.range (V ^ k)).all fun idx =>
            if csLoc.getD (offL + idx) false then
              csA.getD (offA + encodeTuple Va ((decodeTuple V k idx).map (aIdx * V + ·))) false
            else true) &&
      (List.range T.nI).all (fun aIdx =>
        let augA := aboxAugSlice v T ab aIdx
        (List.finRange v.count).all fun p =>
          let offA := predOffset v Va p
          let k := v.arity p
          T.cdIdxs.all fun e =>
            if e.2.1 == p.val && !augA.getD e.1 false then
              (List.range (Va ^ k)).all fun idx =>
                if csA.getD (offA + idx) false then
                  !((decodeTuple Va k idx).zip e.2.2).all fun us =>
                    matchABoxPathVar v T ab aIdx us.2 us.1
                else true
            else true) &&
      (List.range T.nI).all fun aIdx =>
        let csLoc := augCSBits T (aboxAugSlice v T ab aIdx)
        (List.range V).all fun w =>
          varInCSBits v Va csA (aIdx * V + w) == varInCSBits v V csLoc w) :=
  rfl

private theorem aboxAugSlice_encodeABox {L : Language.{0, 0}} (v : Vocabulary L) (O : Ontology L)
    (tA : ABoxType L (O.nO v)) {a : ℕ} (ha : a ∈ O.aboxInds) :
    aboxAugSlice v (mkOntTable v O) (encodeABox v O tA) (idxOfByEq (ontInds O) a) =
      encodeAug v O (tA.aug a) := by
  let T := mkOntTable v O
  let B := augBitLen v T
  have hamem := mem_ontInds_iff.mpr ha
  obtain ⟨halt, haget⟩ := idxOfByEq_spec hamem
  set aIdx := idxOfByEq (ontInds O) a
  let g : ℕ → List Bool := fun b => encodeAug v O (tA.aug b)
  have hsplit : ontInds O =
      (ontInds O).take aIdx ++ a :: (ontInds O).drop (aIdx + 1) := by
    conv_lhs => rw [← List.take_append_drop aIdx (ontInds O)]
    congr 1
    rw [List.drop_eq_getElem_cons halt, haget]
  have hpref : (((ontInds O).take aIdx).flatMap g).length = aIdx * B := by
    simp [g, B, T, List.length_flatMap, length_encodeAug, Nat.min_eq_left halt.le]
  unfold aboxAugSlice encodeABox
  change ((((ontInds O).flatMap g) ++ _ ++ _).drop (aIdx * B)).take B = g a
  conv_lhs => rw [hsplit]
  simp only [List.flatMap_append, List.flatMap_cons, List.append_assoc]
  rw [← hpref, List.drop_left,
    List.take_append_of_le_length (by simp [g, B, T, length_encodeAug])]
  exact List.take_of_length_le (by simp [g, B, T, length_encodeAug])

theorem decodeABox_encodeABox_agree {L : Language.{0, 0}} (v : Vocabulary L) (O : Ontology L)
    {D : Type*} [L.Structure D] {tA : ABoxType L (O.nO v)} (hA : IsABoxType O D (O.nO v) tA) :
    (∀ a ∈ O.aboxInds, (decodeABox v O (encodeABox v O tA)).aug a = tA.aug a) ∧
    (decodeABox v O (encodeABox v O tA)).roleAssertions = tA.roleAssertions ∧
    (decodeABox v O (encodeABox v O tA)).cs = tA.cs := by
  classical
  let T := mkOntTable v O
  let B := augBitLen v T
  let augBits := (ontInds O).flatMap fun a => encodeAug v O (tA.aug a)
  let roleBits := (ontRoles v O).flatMap fun r =>
    (ontInds O).flatMap fun a =>
      (ontInds O).map fun b => @decide ((r, a, b) ∈ tA.roleAssertions) (Classical.propDecidable _)
  let csBits := csBitsOfSet v (aboxVarCount T) (tA.cs.mapVars (encodeABoxVar v O))
  have hlenAug : augBits.length = T.nI * B := by
    simp [augBits, B, T, List.length_flatMap, length_encodeAug, mkOntTable_nI]
  have hlenRole : roleBits.length = T.nR * (T.nI * T.nI) := by
    simp [roleBits, T, List.length_flatMap, mkOntTable_nI, mkOntTable_nR]
  refine ⟨fun a ha => ?_, ?_, ?_⟩
  · simp only [decodeABox, aboxAugSlice_encodeABox v O tA ha]
    exact decodeAug_encodeAug v O (hA.aug_valid a ha)
  · ext ⟨r, a, b⟩
    simp only [decodeABox, Set.mem_ofPred_eq]
    by_cases hsig : r ∈ O.roles ∧ a ∈ O.aboxInds ∧ b ∈ O.aboxInds
    · rcases hsig with ⟨hr, ha, hb⟩
      have hrM := (mem_ontRoles_iff v).mpr hr
      have haM := mem_ontInds_iff.mpr ha
      have hbM := mem_ontInds_iff.mpr hb
      obtain ⟨hrlt, hrget⟩ := idxOfByEq_spec hrM
      obtain ⟨halt, haget⟩ := idxOfByEq_spec haM
      obtain ⟨hblt, hbget⟩ := idxOfByEq_spec hbM
      set rIdx := idxOfByEq (ontRoles v O) r
      set aIdx := idxOfByEq (ontInds O) a
      set bIdx := idxOfByEq (ontInds O) b
      have hidx_lt : rIdx * (T.nI * T.nI) + aIdx * T.nI + bIdx < roleBits.length := by
        rw [hlenRole]
        have halt' : aIdx < T.nI := by simpa [T, mkOntTable_nI] using halt
        have hblt' : bIdx < T.nI := by simpa [T, mkOntTable_nI] using hblt
        have hrlt' : rIdx < T.nR := by simpa [T, mkOntTable_nR] using hrlt
        have h1 : aIdx * T.nI + bIdx < T.nI * T.nI := by
          have : aIdx + 1 ≤ T.nI := halt'
          have := Nat.mul_le_mul_right T.nI this
          nlinarith
        have h2 : rIdx + 1 ≤ T.nR := hrlt'
        have := Nat.mul_le_mul_right (T.nI * T.nI) h2
        nlinarith
      have hbit : (encodeABox v O tA).getD
          (T.nI * B + rIdx * (T.nI * T.nI) + aIdx * T.nI + bIdx) false =
          roleBits.getD (rIdx * (T.nI * T.nI) + aIdx * T.nI + bIdx) false := by
        change (augBits ++ roleBits ++ csBits).getD _ false = _
        simp only [List.getD_eq_getElem?_getD, List.append_assoc]
        have hassoc : T.nI * B + rIdx * (T.nI * T.nI) + aIdx * T.nI + bIdx =
            augBits.length + (rIdx * (T.nI * T.nI) + aIdx * T.nI + bIdx) := by
          rw [hlenAug]; omega
        rw [hassoc, List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left,
          List.getElem?_append_left hidx_lt]
      have hrole_get : roleBits.getD (rIdx * (T.nI * T.nI) + aIdx * T.nI + bIdx) false =
          @decide ((r, a, b) ∈ tA.roleAssertions) (Classical.propDecidable _) := by
        let fR : ℕ → List Bool := fun r' =>
          (ontInds O).flatMap fun a' =>
            (ontInds O).map fun b' =>
              @decide ((r', a', b') ∈ tA.roleAssertions) (Classical.propDecidable _)
        let fA : ℕ → List Bool := fun a' =>
          (ontInds O).map fun b' =>
            @decide ((r, a', b') ∈ tA.roleAssertions) (Classical.propDecidable _)
        have hsplitR : ontRoles v O =
            (ontRoles v O).take rIdx ++ r :: (ontRoles v O).drop (rIdx + 1) := by
          conv_lhs => rw [← List.take_append_drop rIdx (ontRoles v O)]
          congr 1; rw [List.drop_eq_getElem_cons hrlt, hrget]
        have hprefR : (((ontRoles v O).take rIdx).flatMap fR).length = rIdx * (T.nI * T.nI) := by
          simp [fR, T, List.length_flatMap, mkOntTable_nI, Nat.min_eq_left hrlt.le]
        have hsplitA : ontInds O =
            (ontInds O).take aIdx ++ a :: (ontInds O).drop (aIdx + 1) := by
          conv_lhs => rw [← List.take_append_drop aIdx (ontInds O)]
          congr 1; rw [List.drop_eq_getElem_cons halt, haget]
        have hprefA : (((ontInds O).take aIdx).flatMap fA).length = aIdx * T.nI := by
          simp [fA, T, List.length_flatMap, mkOntTable_nI, Nat.min_eq_left halt.le]
        have hsubA : aIdx * T.nI + bIdx < (fR r).length := by
          have hlenfR : (fR r).length = T.nI * T.nI := by
            simp [fR, T, List.length_flatMap, mkOntTable_nI]
          rw [hlenfR]
          have halt' : aIdx < T.nI := by simpa [T, mkOntTable_nI] using halt
          have hblt' : bIdx < T.nI := by simpa [T, mkOntTable_nI] using hblt
          have : aIdx + 1 ≤ T.nI := halt'
          have := Nat.mul_le_mul_right T.nI this
          nlinarith
        change ((ontRoles v O).flatMap fR).getD
          (rIdx * (T.nI * T.nI) + aIdx * T.nI + bIdx) false = _
        rw [List.getD_eq_getElem?_getD]
        conv_lhs => rw [hsplitR]
        simp only [List.flatMap_append, List.flatMap_cons]
        rw [Nat.add_assoc, ← hprefR, List.getElem?_append_right (Nat.le_add_right _ _),
          Nat.add_sub_cancel_left, List.getElem?_append_left hsubA]
        change ((ontInds O).flatMap fA)[aIdx * T.nI + bIdx]?.getD false = _
        conv_lhs => rw [hsplitA]
        simp only [List.flatMap_append, List.flatMap_cons]
        rw [← hprefA, List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
        have hlenB : bIdx < (fA a).length := by simpa [fA] using hblt
        rw [List.getElem?_append_left hlenB, List.getElem?_eq_getElem hlenB]
        simp only [fA, List.getElem_map, Option.getD_some]
        rw [show (ontInds O)[bIdx]'hblt = b from hbget]
      rw [hbit, hrole_get]
      simp [hr, ha, hb]
    · constructor
      · rintro ⟨hr, ha, hb, _⟩; exact False.elim (hsig ⟨hr, ha, hb⟩)
      · intro hmem; exact False.elim (hsig (hA.roleAssertions_sig r a b hmem))
  · simp only [decodeABox]
    have hdrop : aboxCSBits v T (encodeABox v O tA) = csBits := by
      change (augBits ++ roleBits ++ csBits).drop (T.nI * augBitLen v T + T.nR * (T.nI * T.nI)) =
        csBits
      rw [← hlenAug, ← hlenRole, ← List.length_append, List.drop_left]
    rw [hdrop]
    have hbound : ∀ c ∈ tA.cs.mapVars (encodeABoxVar v O), ∀ j, c.args j < aboxVarCount T := by
      intro c hc j
      rw [ConstraintSystem.mem_mapVars_iff] at hc
      rcases hc with ⟨c', hc', rfl⟩
      have hv : c'.args j ∈ tA.cs.vars := ConstraintSystem.mem_vars_iff.mpr ⟨c', hc', j, rfl⟩
      have ha : (c'.args j).1 ∈ O.aboxInds := hA.vars_inds _ hv
      have hloc : ((c'.args j).2.1, (c'.args j).2.2) ∈ (tA.aug (c'.args j).1).cs.vars :=
        (hA.vars_agree _ ha _ _).mp hv
      have hf : (c'.args j).2.1 ∈ O.feats := (hA.aug_valid _ ha).localSystem.feats_subset _ hloc
      exact encodeABoxVar_lt v O ha hf
    rw [csListOfBits_csBitsOfSet v (aboxVarCount T) _ hbound]
    ext c
    simp only [ConstraintSystem.mem_mapVars_iff]
    constructor
    · rintro ⟨_, ⟨c', hc', rfl⟩, rfl⟩
      convert hc' using 1
      cases c' with | mk k P args =>
      simp only [Constraint.mk.injEq, heq_eq_eq, true_and]
      funext j
      have hv : args j ∈ tA.cs.vars := ConstraintSystem.mem_vars_iff.mpr ⟨_, hc', j, rfl⟩
      have ha := hA.vars_inds _ hv
      have hf := (hA.aug_valid _ ha).localSystem.feats_subset _ ((hA.vars_agree _ ha _ _).mp hv)
      exact decodeABoxVar_encodeABoxVar v O ha hf
    · intro hc
      refine ⟨⟨c.arity, c.pred, encodeABoxVar v O ∘ c.args⟩, ⟨c, hc, rfl⟩, ?_⟩
      cases c with | mk k P args =>
      simp only [Constraint.mk.injEq, heq_eq_eq, true_and]
      funext j
      have hv : args j ∈ tA.cs.vars := ConstraintSystem.mem_vars_iff.mpr ⟨_, hc, j, rfl⟩
      have ha := hA.vars_inds _ hv
      have hf := (hA.aug_valid _ ha).localSystem.feats_subset _ ((hA.vars_agree _ ha _ _).mp hv)
      exact decodeABoxVar_encodeABoxVar v O ha hf

theorem checkABoxBits_eq_true_iff {L : Language.{0, 0}} (v : Vocabulary L)
    {D : Type*} [L.Structure D] [Nonempty D] (O : Ontology L)
    (hno : IsEmpty (L.Relations 0))
    (survivors : List (List Bool))
    (hSurvLen : ∀ bs ∈ survivors, bs.length = augBitLen v (mkOntTable v O))
    (hSurvValid : ∀ bs ∈ survivors, IsAugmentedType O (O.nO v) (decodeAug v O bs))
    (cspCheck : FinConstraintSystem L → Bool) (ab : List Bool)
    (habLen : ab.length = aboxBitLen v (mkOntTable v O))
    (hOracle : cspCheck (csListOfBits v (aboxVarCount (mkOntTable v O))
        (aboxCSBits v (mkOntTable v O) ab)) = true ↔
      (csListOfBits v (aboxVarCount (mkOntTable v O))
        (aboxCSBits v (mkOntTable v O) ab)).toSet.Satisfiable D) :
    checkABoxBits v (mkOntTable v O) survivors cspCheck ab = true ↔
      IsABoxType O D (O.nO v) (decodeABox v O ab) ∧
      ∀ a ∈ O.aboxInds, (decodeABox v O ab).aug a ∈ decodeAug v O '' {bs | bs ∈ survivors} := by
  classical
  let T := mkOntTable v O
  let V := localVarCount T
  let Va := aboxVarCount T
  let csA := aboxCSBits v T ab
  let tA := decodeABox v O ab
  have hind_nd : (ontInds O).Nodup := nodup_ontInds O
  have hrole_nd : (ontRoles v O).Nodup := nodup_ontRoles v O
  have hfeat_nd : (ontFeats v O).Nodup := nodup_ontFeats v O
  have hcl_nd : (ontClosureRPN v O).Nodup := nodup_ontClosureRPN v O
  have hVpos_of_lt : ∀ {u : ℕ}, u < Va → 0 < V := by
    intro u hu
    by_contra h0
    have hv0 : V = 0 := by omega
    have hu' : u < T.nI * V := hu
    rw [hv0, Nat.mul_zero] at hu'
    omega
  have hsat_iff : (csListOfBits v Va csA).toSet.Satisfiable D ↔ tA.cs.Satisfiable D := by
    simp only [ConstraintSystem.satisfiable_iff, ConstraintSystem.isSolution_iff, tA, decodeABox]
    constructor
    · rintro ⟨h, hh⟩
      let d₀ : D := Classical.arbitrary D
      refine ⟨fun av => if av.1 ∈ O.aboxInds ∧ av.2.1 ∈ O.feats then h (encodeABoxVar v O av)
        else d₀, ?_⟩
      intro c hc
      rw [ConstraintSystem.mem_mapVars_iff] at hc
      rcases hc with ⟨c', hc', rfl⟩
      have hcomp : (fun av : ABoxVar (O.nO v) =>
          if av.1 ∈ O.aboxInds ∧ av.2.1 ∈ O.feats then h (encodeABoxVar v O av) else d₀) ∘
          (decodeABoxVar v O ∘ c'.args) = h ∘ c'.args := by
        funext j
        have hu : c'.args j < Va :=
          var_lt_of_mem_csListOfBits v Va csA (ConstraintSystem.mem_vars_iff.mpr ⟨c', hc', j, rfl⟩)
        have hVp := hVpos_of_lt hu
        have hdiv : c'.args j / V < (ontInds O).length := by
          simp only [Va, aboxVarCount_eq, T, mkOntTable_nI] at hu
          exact (Nat.div_lt_iff_lt_mul hVp).mpr hu
        have hmod : c'.args j % V < V := Nat.mod_lt _ hVp
        have ha : (decodeABoxVar v O (c'.args j)).1 ∈ O.aboxInds := by
          rw [← mem_ontInds_iff]
          simp only [decodeABoxVar, List.getD_eq_getElem?_getD]
          rw [List.getElem?_eq_getElem hdiv, Option.getD_some]
          exact List.getElem_mem hdiv
        have hpos : 0 < O.nO v + 1 := Nat.succ_pos _
        have hfdiv : (c'.args j % V) / (O.nO v + 1) < (ontFeats v O).length := by
          have hmod' : c'.args j % V < (ontFeats v O).length * (O.nO v + 1) := by
            have hVeq : V = (ontFeats v O).length * (O.nO v + 1) := by
              simp [V, localVarCount_eq, T, mkOntTable_nF, mkOntTable_n]
            exact hVeq ▸ hmod
          exact (Nat.div_lt_iff_lt_mul hpos).mpr hmod'
        have hf : (decodeABoxVar v O (c'.args j)).2.1 ∈ O.feats := by
          rw [← mem_ontFeats_iff v]
          simp only [decodeABoxVar, decodeLocalVar_eq, List.getD_eq_getElem?_getD]
          rw [List.getElem?_eq_getElem hfdiv, Option.getD_some]
          exact List.getElem_mem hfdiv
        simp only [Function.comp_apply, ha, hf, and_self, ↓reduceIte,
          encodeABoxVar_decodeABoxVar v O hu]
      simpa only [hcomp] using hh c' hc'
    · rintro ⟨h, hh⟩
      exact ⟨h ∘ decodeABoxVar v O, fun c hc => hh ⟨c.arity, c.pred, decodeABoxVar v O ∘ c.args⟩
        (ConstraintSystem.mem_mapVars_iff.mpr ⟨c, hc, rfl⟩)⟩
  have hcomp_iff : (csListOfBits v Va csA).toSet.IsComplete ↔ tA.cs.IsComplete := by
    simp only [ConstraintSystem.isComplete_iff, tA, decodeABox]
    constructor
    · intro h k
      rcases h k with hemp | huniq
      · exact Or.inl hemp
      · right
        intro args hvars
        have hEx : ∀ j, ∃ u < Va, u ∈ (csListOfBits v Va csA).toSet.vars ∧
            decodeABoxVar v O u = args j := by
          intro j
          rw [ConstraintSystem.vars_mapVars] at hvars
          rcases hvars j with ⟨u, hu, hEq⟩
          exact ⟨u, var_lt_of_mem_csListOfBits v Va csA hu, hu, hEq⟩
        let uArgs : Fin k → ℕ := fun j => (hEx j).choose
        have huDec : decodeABoxVar v O ∘ uArgs = args := by
          funext j; exact (hEx j).choose_spec.2.2
        obtain ⟨P, hP, hPuniq⟩ := huniq uArgs (fun j => (hEx j).choose_spec.2.1)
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
          apply decodeABoxVar_injOn v O
            (var_lt_of_mem_csListOfBits v Va csA
              (ConstraintSystem.mem_vars_iff.mpr ⟨_, hc', j, rfl⟩))
            (hEx j).choose_spec.1
          exact (congrFun (eq_of_heq hAe) j).trans (congrFun huDec j).symm
        exact hPuniq P'' (hargsEq ▸ hc')
    · intro h k
      rcases h k with hemp | huniq
      · exact Or.inl hemp
      · right
        intro args hvars
        have hvars' : ∀ j, decodeABoxVar v O (args j) ∈
            ((csListOfBits v Va csA).toSet.mapVars (decodeABoxVar v O)).vars := by
          intro j; rw [ConstraintSystem.vars_mapVars]; exact ⟨args j, hvars j, rfl⟩
        obtain ⟨P, hP, hPuniq⟩ := huniq (decodeABoxVar v O ∘ args) hvars'
        rw [ConstraintSystem.mem_mapVars_iff] at hP
        rcases hP with ⟨c, hc, hEq⟩
        cases c with | mk k' P' args' =>
        rcases Constraint.mk.inj hEq with ⟨rfl, hPe, hAe⟩
        cases eq_of_heq hPe
        have hargsEq : args' = args := by
          funext j
          exact decodeABoxVar_injOn v O
            (var_lt_of_mem_csListOfBits v Va csA
              (ConstraintSystem.mem_vars_iff.mpr ⟨_, hc, j, rfl⟩))
            (var_lt_of_mem_csListOfBits v Va csA (hvars j)) (congrFun (eq_of_heq hAe) j)
        subst hargsEq
        refine ⟨P', hc, fun P'' hP'' =>
          hPuniq P'' (ConstraintSystem.mem_mapVars_iff.mpr ⟨_, hP'', rfl⟩)⟩
  have hdecode_shift : ∀ {aIdx : ℕ} (ha : aIdx < (ontInds O).length) {w : ℕ} (hw : w < V),
      decodeABoxVar v O (aIdx * V + w) =
        ((ontInds O)[aIdx]'ha, (decodeLocalVar v O w).1, (decodeLocalVar v O w).2) := by
    intro aIdx ha w hw
    have hVp : 0 < V := Nat.zero_lt_of_lt hw
    have hdiv : (aIdx * V + w) / V = aIdx := by
      rw [Nat.mul_comm aIdx V, Nat.mul_add_div hVp, Nat.div_eq_of_lt hw, Nat.add_zero]
    have hmod : (aIdx * V + w) % V = w := by
      rw [Nat.mul_comm aIdx V, Nat.mul_add_mod, Nat.mod_eq_of_lt hw]
    simp only [decodeABoxVar]
    change ((ontInds O).getD ((aIdx * V + w) / V) 0,
        (decodeLocalVar v O ((aIdx * V + w) % V)).1,
        (decodeLocalVar v O ((aIdx * V + w) % V)).2) = _
    rw [hdiv, hmod, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ha, Option.getD_some]
  have hmatchABox_iff : ∀ {aIdx : ℕ} (ha : aIdx < (ontInds O).length) (fp : FeaturePath)
      (hf : fp.featName ∈ O.feats) (hr : ∀ r, r ∈ fp.roles → r ∈ O.roles)
      {u : ℕ} (hu : u < Va),
      let a := (ontInds O)[aIdx]'ha
      let spec := match fp with
        | .feat f => (false, 0, idxOfByEq (ontFeats v O) f)
        | .roleFeat r f => (true, idxOfByEq (ontRoles v O) r, idxOfByEq (ontFeats v O) f)
      matchABoxPathVar v T ab aIdx spec u = true ↔
        match fp with
        | .feat f => decodeABoxVar v O u = (a, f, 0)
        | .roleFeat r f =>
            (∃ b, (r, a, b) ∈ tA.roleAssertions ∧ decodeABoxVar v O u = (b, f, 0)) ∨
            (∃ j : Fin (O.nO v), j ∈ (tA.aug a).succ r ∧
              decodeABoxVar v O u = (a, f, j.succ)) := by
    intro aIdx ha fp hf hr u hu a spec
    have haM : a ∈ O.aboxInds := mem_ontInds_iff.mp (List.getElem_mem ha)
    have haIdx : idxOfByEq (ontInds O) a = aIdx := idxOfByEq_getElem_of_nodup hind_nd ha
    cases fp with
    | feat f =>
      rw [FeaturePath.featName_feat] at hf
      simp only [matchABoxPathVar, spec, Bool.false_eq_true, ↓reduceIte, beq_iff_eq]
      constructor
      · intro h
        have hEq : u = encodeABoxVar v O (a, f, 0) := by
          simpa [encodeABoxVar, encodeLocalVar_eq, haIdx, T, mkOntTable_n] using h
        rw [hEq, decodeABoxVar_encodeABoxVar v O haM hf]
      · intro h
        have := congrArg (encodeABoxVar v O) h
        rw [encodeABoxVar_decodeABoxVar v O hu] at this
        simpa [encodeABoxVar, encodeLocalVar_eq, haIdx, T, mkOntTable_n] using this
    | roleFeat r f =>
      rw [FeaturePath.featName_roleFeat] at hf
      have hrM : r ∈ O.roles := hr r (by simp)
      simp only [matchABoxPathVar, spec, ↓reduceIte, Bool.or_eq_true, List.any_eq_true,
        List.mem_range, Bool.and_eq_true, beq_iff_eq]
      constructor
      · rintro (⟨bIdx, hbIdx, hbit, huEq⟩ | ⟨j, hj, hbit, huEq⟩)
        · left
          have hbIdx' : bIdx < (ontInds O).length := by simpa [T, mkOntTable_nI] using hbIdx
          let b := (ontInds O)[bIdx]'hbIdx'
          have hbM : b ∈ O.aboxInds := mem_ontInds_iff.mp (List.getElem_mem hbIdx')
          have hbIdxEq : idxOfByEq (ontInds O) b = bIdx := idxOfByEq_getElem_of_nodup hind_nd hbIdx'
          refine ⟨b, ⟨hrM, haM, hbM, by simpa [haIdx, hbIdxEq] using hbit⟩, ?_⟩
          have hEq : u = encodeABoxVar v O (b, f, 0) := by
            simpa [encodeABoxVar, encodeLocalVar_eq, hbIdxEq, T, mkOntTable_n] using huEq
          rw [hEq, decodeABoxVar_encodeABoxVar v O hbM hf]
        · right
          have hj' : j < O.nO v := by simpa [T, mkOntTable_n] using hj
          refine ⟨⟨j, hj'⟩, ⟨hrM, by simpa [tA, decodeABox, decodeAug_succ, haIdx] using hbit⟩, ?_⟩
          have hEq : u = encodeABoxVar v O (a, f, (⟨j, hj'⟩ : Fin (O.nO v)).succ) := by
            have : encodeLocalVar v O (f, (⟨j, hj'⟩ : Fin (O.nO v)).succ) =
                idxOfByEq (ontFeats v O) f * (T.n + 1) + (j + 1) := by
              simp [encodeLocalVar_eq, T, mkOntTable_n]
            simp only [encodeABoxVar, haIdx, this]
            dsimp only [T] at huEq ⊢
            omega
          rw [hEq, decodeABoxVar_encodeABoxVar v O haM hf]
      · rintro (⟨b, ⟨_, _, hbM, hbit⟩, hdec⟩ | ⟨j, ⟨_, hbit⟩, hdec⟩)
        · left
          have hbIdx := idxOfByEq_lt_of_mem (mem_ontInds_iff.mpr hbM)
          refine ⟨idxOfByEq (ontInds O) b, hbIdx, by simpa [haIdx] using hbit, ?_⟩
          have := congrArg (encodeABoxVar v O) hdec
          rw [encodeABoxVar_decodeABoxVar v O hu] at this
          simpa [encodeABoxVar, encodeLocalVar_eq, T, mkOntTable_n] using this
        · right
          refine ⟨j.val, by simp [T, mkOntTable_n],
            by simpa [tA, decodeABox, decodeAug_succ, haIdx] using hbit, ?_⟩
          have := congrArg (encodeABoxVar v O) hdec
          rw [encodeABoxVar_decodeABoxVar v O hu] at this
          have hlv : encodeLocalVar v O (f, j.succ) =
              idxOfByEq (ontFeats v O) f * (T.n + 1) + (j.val + 1) := by
            simp [encodeLocalVar_eq, T, mkOntTable_n]
          simp only [encodeABoxVar, haIdx, hlv] at this
          dsimp only [T] at this ⊢
          omega
  unfold checkABoxBits
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, List.any_eq_true, beq_iff_eq,
    List.mem_finRange, true_imp_iff]
  constructor
  · rintro ⟨⟨⟨⟨⟨⟨⟨⟨hSurv, hComp⟩, hSat⟩, hCA⟩, hRA⟩, hNegEx⟩, hEmb⟩, hNegCD⟩, hVAgree⟩
    have hAugMem : ∀ a ∈ O.aboxInds, tA.aug a ∈ decodeAug v O '' {bs | bs ∈ survivors} := by
      intro a ha
      obtain ⟨bs, hbs, hEq⟩ := hSurv _ (idxOfByEq_lt_of_mem (mem_ontInds_iff.mpr ha))
      exact ⟨bs, hbs, by simp [tA, decodeABox, hEq]⟩
    have hAugValid : ∀ a ∈ O.aboxInds, IsAugmentedType O (O.nO v) (tA.aug a) := by
      intro a ha
      obtain ⟨bs, hbs, hEq⟩ := hAugMem a ha
      exact hEq ▸ hSurvValid bs hbs
    have hVarsInds : ∀ av ∈ tA.cs.vars, av.1 ∈ O.aboxInds := by
      intro av hav
      rw [show tA.cs.vars = decodeABoxVar v O '' (csListOfBits v Va csA).toSet.vars from
        ConstraintSystem.vars_mapVars] at hav
      rcases hav with ⟨u, hu, rfl⟩
      have hult := var_lt_of_mem_csListOfBits v Va csA hu
      have hVp := hVpos_of_lt hult
      have hdiv : u / V < (ontInds O).length := by
        simp only [Va, aboxVarCount_eq, T, mkOntTable_nI] at hult
        exact (Nat.div_lt_iff_lt_mul hVp).mpr hult
      rw [← mem_ontInds_iff]
      simp only [decodeABoxVar, List.getD_eq_getElem?_getD]
      change (ontInds O)[u / V]?.getD 0 ∈ ontInds O
      rw [List.getElem?_eq_getElem hdiv, Option.getD_some]
      exact List.getElem_mem hdiv
    refine ⟨⟨⟨hAugValid, fun r a b h => ⟨h.1, h.2.1, h.2.2.1⟩,
      hcomp_iff.mp ((checkCSComplete_eq_true_iff v Va csA).mp hComp),
      hsat_iff.mp (hOracle.mp hSat), ?_, ?_, ?_, ?_, ?_⟩, hVarsInds, ?_⟩, hAugMem⟩
    · intro C a hCa
      have hCM : C ∈ O.closureM :=
        Ontology.mem_closureM_iff.mpr (Or.inl (O.mem_subconcepts_of_abox hCa))
      have hmem : (idxOfByEq (ontClosureRPN v O) (C.toRPN v), idxOfByEq (ontInds O) a) ∈
          T.aboxConceptIdxs := by
        simp only [T, mkOntTable_aboxConceptIdxs, List.mem_flatMap]
        exact ⟨.concept C a, hCa, by simp⟩
      exact ⟨hCM, by simpa [tA, decodeABox, decodeAug_root] using hCA _ hmem⟩
    · intro r a b hrab
      have hmem : (idxOfByEq (ontRoles v O) r, idxOfByEq (ontInds O) a, idxOfByEq (ontInds O) b) ∈
          T.aboxRoleIdxs := by
        simp only [T, mkOntTable_aboxRoleIdxs, List.mem_flatMap]
        exact ⟨.role r a b, hrab, by simp⟩
      exact ⟨O.mem_roles_of_abox_role hrab, O.mem_aboxInds_of_role_left hrab,
        O.mem_aboxInds_of_role_right hrab, hRA _ hmem⟩
    · intro a ha r C b hneg hrole hCb
      have hnegM : .neg (.existsRole r C) ∈ O.closureM :=
        (hAugValid a ha).root_isType.subset_closure hneg
      have hexM : .existsRole r C ∈ O.closureM := O.mem_closureM_of_neg hnegM
      have hnotEx : .existsRole r C ∉ (tA.aug a).root :=
        fun h => ((hAugValid a ha).root_isType.neg_iff _ hnegM).mp h hneg
      have haIdx := idxOfByEq_lt_of_mem (mem_ontInds_iff.mpr ha)
      have hbIdx := idxOfByEq_lt_of_mem (mem_ontInds_iff.mpr hrole.2.2.1)
      have htr : ((Concept.existsRole r C).toRPN v, r, C.toRPN v) ∈ ontExTriples v O :=
        (mem_ontExTriples_iff v).mpr ⟨r, C, hexM, rfl⟩
      have hchk := hNegEx _ haIdx _ hbIdx _ (List.mem_map.mpr ⟨_, htr, rfl⟩)
      have hbit0 : (aboxAugSlice v T ab (idxOfByEq (ontInds O) a)).getD
          (idxOfByEq (ontClosureRPN v O) ((Concept.existsRole r C).toRPN v)) false = false := by
        cases h0 : (aboxAugSlice v T ab (idxOfByEq (ontInds O) a)).getD
            (idxOfByEq (ontClosureRPN v O) ((Concept.existsRole r C).toRPN v)) false with
        | false => rfl
        | true =>
          exact False.elim (hnotEx ⟨hexM, by simpa [tA, decodeABox, decodeAug_root] using h0⟩)
      have hrbit : ab.getD (T.nI * augBitLen v T + idxOfByEq (ontRoles v O) r * (T.nI * T.nI) +
          idxOfByEq (ontInds O) a * T.nI + idxOfByEq (ontInds O) b) false = true := hrole.2.2.2
      dsimp only [T] at hbit0 hrbit
      simp only [hbit0, Bool.not_false, hrbit, and_self, ↓reduceIte, Bool.not_eq_true'] at hchk
      have hCbit : (aboxAugSlice v T ab (idxOfByEq (ontInds O) b)).getD
          (idxOfByEq (ontClosureRPN v O) (C.toRPN v)) false = true := by
        simpa [tA, decodeABox, decodeAug_root] using hCb.2
      dsimp only [T] at hCbit
      rw [hchk] at hCbit
      exact Bool.false_ne_true hCbit
    · intro a ha k P vs hcs
      obtain ⟨haIdx, haget⟩ := idxOfByEq_spec (mem_ontInds_iff.mpr ha)
      rw [show (tA.aug a).cs = (csListOfBits v V
          (augCSBits T (aboxAugSlice v T ab (idxOfByEq (ontInds O) a)))).toSet.mapVars
          (decodeLocalVar v O) from rfl, ConstraintSystem.mem_mapVars_iff] at hcs
      rcases hcs with ⟨c, hc, hEq⟩
      rw [FinConstraintSystem.mem_toSet, mem_csListOfBits_iff] at hc
      rcases hc with ⟨p, idx, hidx, hbit, rfl⟩
      have hEmbBit := hEmb _ haIdx p idx hidx
      dsimp only [T, V] at hbit
      simp only [hbit, ↓reduceIte] at hEmbBit
      have hVpos : 0 < V := pos_of_lt_pow_arity v hno p hidx
      have hltShift : ∀ x ∈ (decodeTuple V (v.arity p) idx).map (idxOfByEq (ontInds O) a * V + ·),
          x < Va := by
        intro x hx
        rcases List.mem_map.mp hx with ⟨w, hw, rfl⟩
        have hwlt := mem_decodeTuple_lt hVpos hw
        have h1 : idxOfByEq (ontInds O) a + 1 ≤ T.nI := haIdx
        have := Nat.mul_le_mul_right V h1
        simp only [Va, aboxVarCount_eq]
        nlinarith
      let idxA := encodeTuple Va
        ((decodeTuple V (v.arity p) idx).map (idxOfByEq (ontInds O) a * V + ·))
      have hidxA : idxA < Va ^ v.arity p := by
        have hlen : ((decodeTuple V (v.arity p) idx).map
            (idxOfByEq (ontInds O) a * V + ·)).length = v.arity p := by
          simp [length_decodeTuple]
        simpa [hlen] using encodeTuple_lt _ hltShift
      have hdecA : decodeTuple Va (v.arity p) idxA =
          (decodeTuple V (v.arity p) idx).map (idxOfByEq (ontInds O) a * V + ·) := by
        have hlen : ((decodeTuple V (v.arity p) idx).map
            (idxOfByEq (ontInds O) a * V + ·)).length = v.arity p := by
          simp [length_decodeTuple]
        simpa [hlen] using decodeTuple_encodeTuple _ hltShift
      refine ConstraintSystem.mem_mapVars_iff.mpr
        ⟨⟨v.arity p, (v.symbol p).2, fun j => (decodeTuple Va (v.arity p) idxA).getD j.val 0⟩,
          ?_, ?_⟩
      · rw [FinConstraintSystem.mem_toSet, mem_csListOfBits_iff]
        exact ⟨p, idxA, hidxA, hEmbBit, rfl⟩
      · rcases Constraint.mk.inj hEq with ⟨hqk, hPe, hAe⟩
        refine constraint_mk_eq hqk hPe fun j => ?_
        have hj : j.val < (decodeTuple V (v.arity p) idx).length := by simp [length_decodeTuple]
        have hjA : j.val < (decodeTuple Va (v.arity p) idxA).length := by simp [length_decodeTuple]
        have hwlt : (decodeTuple V (v.arity p) idx)[j.val] < V :=
          mem_decodeTuple_lt hVpos (List.getElem_mem hj)
        have hgetA : (decodeTuple Va (v.arity p) idxA).getD j.val 0 =
            idxOfByEq (ontInds O) a * V + (decodeTuple V (v.arity p) idx)[j.val] := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjA, Option.getD_some]
          simp [hdecA]
        have hgetL : (decodeTuple V (v.arity p) idx).getD j.val 0 =
            (decodeTuple V (v.arity p) idx)[j.val] := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
        have hfun : decodeLocalVar v O ((decodeTuple V (v.arity p) idx).getD j.val 0) =
            vs (Fin.cast hqk j) := by
          have h' : HEq (decodeLocalVar v O ∘
              fun m : Fin (v.arity p) => (decodeTuple V (v.arity p) idx).getD m.val 0) vs := hAe
          subst hqk
          exact congrFun (eq_of_heq h') j
        dsimp only [Function.comp_apply]
        rw [hgetA, hdecode_shift haIdx hwlt, haget, ← hgetL, hfun]
    · intro a ha k P ps hneg vs hvs hMem
      have hnegM := (hAugValid a ha).root_isType.subset_closure hneg
      have hcdM : .existsCD k P ps ∈ O.closureM := O.mem_closureM_of_neg hnegM
      have hnotCD : .existsCD k P ps ∉ (tA.aug a).root :=
        fun h => ((hAugValid a ha).root_isType.neg_iff _ hnegM).mp h hneg
      obtain ⟨haIdx, haget⟩ := idxOfByEq_spec (mem_ontInds_iff.mpr ha)
      let p : Fin v.count := v.symbol.symm ⟨k, P⟩
      have hpsym : v.symbol p = ⟨k, P⟩ := v.symbol.apply_symm_apply ⟨k, P⟩
      have hpk : v.arity p = k := congrArg Sigma.fst hpsym
      let specs := (List.ofFn ps).map fun fp => match fp with
        | .feat f => (false, 0, idxOfByEq (ontFeats v O) f)
        | .roleFeat r f => (true, idxOfByEq (ontRoles v O) r, idxOfByEq (ontFeats v O) f)
      have hentry : ((Concept.existsCD k P ps).toRPN v, v.index ⟨k, P⟩, List.ofFn ps) ∈
          ontCDEntries v O := (mem_ontCDEntries_iff v).mpr ⟨k, P, ps, hcdM, rfl⟩
      have heMem : (idxOfByEq (ontClosureRPN v O) ((Concept.existsCD k P ps).toRPN v),
          p.val, specs) ∈ T.cdIdxs := by
        rw [show T.cdIdxs = (mkOntTable v O).cdIdxs from rfl, mkOntTable_cdIdxs]
        refine List.mem_map.mpr ⟨_, hentry, ?_⟩
        have hpIdx : idxOfByEq ((List.finRange v.count).map Fin.val) (v.index ⟨k, P⟩) = p.val := by
          rw [idxOfByEq_predVals v (v.index_lt ⟨k, P⟩)]; rfl
        dsimp only [specs]
        rw [hpIdx]
        rfl
      rw [show tA.cs = (csListOfBits v Va csA).toSet.mapVars (decodeABoxVar v O) from rfl,
        ConstraintSystem.mem_mapVars_iff] at hMem
      rcases hMem with ⟨c, hc, hEq⟩
      rw [FinConstraintSystem.mem_toSet, mem_csListOfBits_iff] at hc
      rcases hc with ⟨q, idx, hidx, hbit, rfl⟩
      rcases Constraint.mk.inj hEq with ⟨hqk, hPe, hAe⟩
      have hpq : q = p := by
        apply v.symbol.injective; rw [hpsym]; exact Sigma.ext hqk hPe
      subst q
      have hbit0 : (aboxAugSlice v T ab (idxOfByEq (ontInds O) a)).getD
          (idxOfByEq (ontClosureRPN v O) ((Concept.existsCD k P ps).toRPN v)) false = false := by
        cases h0 : (aboxAugSlice v T ab (idxOfByEq (ontInds O) a)).getD
            (idxOfByEq (ontClosureRPN v O) ((Concept.existsCD k P ps).toRPN v)) false with
        | false => rfl
        | true =>
          exact False.elim (hnotCD ⟨hcdM, by simpa [tA, decodeABox, decodeAug_root] using h0⟩)
      have hchk := hNegCD _ haIdx p _ heMem
      dsimp only [T] at hbit0
      simp only [hbit0, Bool.not_false, and_self, ↓reduceIte, List.all_eq_true,
        List.mem_range] at hchk
      have hchkIdx := hchk idx hidx
      dsimp only [T, Va, csA] at hbit
      simp only [hbit, ↓reduceIte, Bool.not_eq_true'] at hchkIdx
      have hall : (((decodeTuple Va (v.arity p) idx).zip specs).all
          fun us => matchABoxPathVar v T ab (idxOfByEq (ontInds O) a) us.2 us.1) = true := by
        rw [List.all_eq_true]
        intro us hus
        have hlen1 : (decodeTuple Va (v.arity p) idx).length = k := by
          rw [length_decodeTuple, hpk]
        have hlen2 : specs.length = k := by simp [specs]
        rw [List.mem_iff_getElem] at hus
        rcases hus with ⟨m, hm, rfl⟩
        simp only [List.length_zip, hlen1, hlen2, min_self] at hm
        have hm1 : m < (decodeTuple Va (v.arity p) idx).length := by omega
        simp only [List.getElem_zip]
        have hVap : 0 < Va := pos_of_lt_pow_arity v hno p hidx
        have hu : (decodeTuple Va (v.arity p) idx)[m] < Va :=
          mem_decodeTuple_lt hVap (List.getElem_mem hm1)
        have hspecm : specs[m]'(by omega) = match ps ⟨m, hm⟩ with
            | .feat f => (false, 0, idxOfByEq (ontFeats v O) f)
            | .roleFeat r f => (true, idxOfByEq (ontRoles v O) r, idxOfByEq (ontFeats v O) f) := by
          simp [specs]
        rw [hspecm]
        have hget : (decodeTuple Va (v.arity p) idx).getD m 0 =
            (decodeTuple Va (v.arity p) idx)[m] := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hm1, Option.getD_some]
        have hvsm : decodeABoxVar v O ((decodeTuple Va (v.arity p) idx)[m]) = vs ⟨m, hm⟩ := by
          have h := heq_fun_apply hqk hAe ⟨m, hm⟩
          dsimp only [Function.comp_apply, Fin.val_cast] at h
          rwa [hget] at h
        have hvsM := hvs ⟨m, hm⟩
        cases hpm : ps ⟨m, hm⟩ with
        | feat f =>
          have hf : (FeaturePath.feat f).featName ∈ O.feats :=
            hpm ▸ O.feat_mem_of_existsCD hcdM ⟨m, hm⟩
          have hiff := hmatchABox_iff haIdx (.feat f) hf (fun _ h => by simp at h) hu
          dsimp only at hiff
          rw [hpm] at hvsM
          exact hiff.mpr (by rw [hvsm, haget]; exact hvsM)
        | roleFeat r f =>
          have hf : (FeaturePath.roleFeat r f).featName ∈ O.feats :=
            hpm ▸ O.feat_mem_of_existsCD hcdM ⟨m, hm⟩
          have hr : ∀ r', r' ∈ (FeaturePath.roleFeat r f).roles → r' ∈ O.roles := by
            intro r' hr'
            simp only [FeaturePath.roles_roleFeat, List.mem_singleton] at hr'
            subst hr'; exact O.role_mem_of_existsCD hcdM hpm
          have hiff := hmatchABox_iff haIdx (.roleFeat r f) hf hr hu
          dsimp only at hiff
          rw [hpm] at hvsM
          exact hiff.mpr (by rw [hvsm, haget]; exact hvsM)
      dsimp only [T, Va] at hall
      rw [hall] at hchkIdx
      exact Bool.false_ne_true hchkIdx.symm
    · intro a ha f j
      have haIdx := idxOfByEq_lt_of_mem (mem_ontInds_iff.mpr ha)
      have hLHS : (a, f, j) ∈ tA.cs.vars ↔
          f ∈ O.feats ∧ varInCSBits v Va csA (encodeABoxVar v O (a, f, j)) = true := by
        rw [show tA.cs.vars = decodeABoxVar v O '' (csListOfBits v Va csA).toSet.vars from
          ConstraintSystem.vars_mapVars, varInCSBits_eq_true_iff]
        constructor
        · rintro ⟨u, hu, hdec⟩
          have hult := var_lt_of_mem_csListOfBits v Va csA hu
          have hVp := hVpos_of_lt hult
          have hmod : u % V < V := Nat.mod_lt _ hVp
          have hfdiv : (u % V) / (O.nO v + 1) < (ontFeats v O).length := by
            have hVeq : V = (ontFeats v O).length * (O.nO v + 1) := by
              simp [V, localVarCount_eq, T, mkOntTable_nF, mkOntTable_n]
            exact (Nat.div_lt_iff_lt_mul (Nat.succ_pos _)).mpr (hVeq ▸ hmod)
          have hf : f ∈ O.feats := by
            have hfEq : (decodeABoxVar v O u).2.1 = f := congrArg (fun x => x.2.1) hdec
            rw [← mem_ontFeats_iff v, ← hfEq]
            simp only [decodeABoxVar, decodeLocalVar_eq, List.getD_eq_getElem?_getD]
            rw [List.getElem?_eq_getElem hfdiv, Option.getD_some]
            exact List.getElem_mem hfdiv
          have huEq : encodeABoxVar v O (a, f, j) = u := by
            rw [← hdec, encodeABoxVar_decodeABoxVar v O hult]
          exact ⟨hf, huEq ▸ hu⟩
        · rintro ⟨hf, hu⟩
          exact ⟨encodeABoxVar v O (a, f, j), hu, decodeABoxVar_encodeABoxVar v O ha hf⟩
      have hRHS : (f, j) ∈ (tA.aug a).cs.vars ↔
          f ∈ O.feats ∧ varInCSBits v V
            (augCSBits T (aboxAugSlice v T ab (idxOfByEq (ontInds O) a)))
            (encodeLocalVar v O (f, j)) = true := by
        rw [show (tA.aug a).cs.vars =
          decodeLocalVar v O '' (csListOfBits v V
            (augCSBits T (aboxAugSlice v T ab (idxOfByEq (ontInds O) a)))).toSet.vars from
          ConstraintSystem.vars_mapVars, varInCSBits_eq_true_iff]
        constructor
        · rintro ⟨w, hw, hdec⟩
          have hwlt := var_lt_of_mem_csListOfBits v V _ hw
          have hfdiv : w / (O.nO v + 1) < (ontFeats v O).length := by
            simp only [V, localVarCount_eq, T, mkOntTable_nF, mkOntTable_n] at hwlt
            exact (Nat.div_lt_iff_lt_mul (Nat.succ_pos _)).mpr hwlt
          have hf : f ∈ O.feats := by
            have hfEq : (decodeLocalVar v O w).1 = f := congrArg Prod.fst hdec
            rw [← mem_ontFeats_iff v, ← hfEq]
            simp only [decodeLocalVar_eq, List.getD_eq_getElem?_getD]
            rw [List.getElem?_eq_getElem hfdiv, Option.getD_some]
            exact List.getElem_mem hfdiv
          have hwEq : encodeLocalVar v O (f, j) = w := by
            rw [← hdec, encodeLocalVar_decodeLocalVar v O hwlt]
          exact ⟨hf, hwEq ▸ hw⟩
        · rintro ⟨hf, hw⟩
          exact ⟨encodeLocalVar v O (f, j), hw, decodeLocalVar_encodeLocalVar v O hf⟩
      rw [hLHS, hRHS]
      constructor <;> rintro ⟨hf, hv⟩
      · have hwlt := encodeLocalVar_lt v O (lv := (f, j)) hf
        have hEq := hVAgree _ haIdx _ hwlt
        exact ⟨hf, by simpa [encodeABoxVar] using hEq.symm.trans hv⟩
      · have hwlt := encodeLocalVar_lt v O (lv := (f, j)) hf
        have hEq := hVAgree _ haIdx _ hwlt
        exact ⟨hf, by simpa [encodeABoxVar] using hEq.trans hv⟩
  · rintro ⟨hABox, hSurvMem⟩
    refine ⟨⟨⟨⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
    · intro aIdx haIdx
      have haIdx' : aIdx < (ontInds O).length := by simpa [T, mkOntTable_nI] using haIdx
      let a := (ontInds O)[aIdx]'haIdx'
      have haM : a ∈ O.aboxInds := mem_ontInds_iff.mp (List.getElem_mem haIdx')
      have haIdxEq : idxOfByEq (ontInds O) a = aIdx := idxOfByEq_getElem_of_nodup hind_nd haIdx'
      obtain ⟨bs, hbs, hEq⟩ := hSurvMem a haM
      refine ⟨bs, hbs, ?_⟩
      have hsliceLen : (aboxAugSlice v T ab aIdx).length = augBitLen v T := by
        unfold aboxAugSlice
        rw [List.length_take, List.length_drop, habLen]
        have h1 : aIdx + 1 ≤ T.nI := haIdx
        have h2 := Nat.mul_le_mul_right (augBitLen v T) h1
        have h3 : T.nI * augBitLen v T ≤ aboxBitLen v T := by
          simp only [aboxBitLen_eq]; omega
        have h4 : augBitLen v T ≤ aboxBitLen v T - aIdx * augBitLen v T := by
          have : aIdx * augBitLen v T + augBitLen v T ≤ T.nI * augBitLen v T := by nlinarith
          omega
        exact Nat.min_eq_left h4
      exact decodeAug_injective_on_len v O hno (hSurvLen bs hbs) hsliceLen
        (by simpa [tA, decodeABox, haIdxEq] using hEq)
    · exact (checkCSComplete_eq_true_iff v Va csA).mpr (hcomp_iff.mpr hABox.cs_complete)
    · exact hOracle.mpr (hsat_iff.mpr hABox.cs_sat)
    · intro ca hca
      simp only [mkOntTable_aboxConceptIdxs, List.mem_flatMap] at hca
      rcases hca with ⟨α, hα, hmem⟩
      cases α with
      | concept C a =>
        simp only [List.mem_singleton] at hmem; subst hmem
        simpa only [Nat.zero_add] using (hABox.concept_assertions C a hα).2
      | role _ _ _ => simp at hmem
    · intro rab hrab
      simp only [mkOntTable_aboxRoleIdxs, List.mem_flatMap] at hrab
      rcases hrab with ⟨α, hα, hmem⟩
      cases α with
      | concept _ _ => simp at hmem
      | role r a b =>
        simp only [List.mem_singleton] at hmem; subst hmem
        exact (hABox.role_assertions r a b hα).2.2.2
    · intro aIdx haIdx bIdx hbIdx e he
      split_ifs with hcond
      · rcases hcond with ⟨hbitA, hbitR⟩
        rw [Bool.not_eq_true'] at hbitA
        rcases List.mem_map.mp he with ⟨tr, htr, rfl⟩
        obtain ⟨r, C, hexM, rfl⟩ := (mem_ontExTriples_iff v).mp htr
        have haIdx' : aIdx < (ontInds O).length := by simpa [T, mkOntTable_nI] using haIdx
        have hbIdx' : bIdx < (ontInds O).length := by simpa [T, mkOntTable_nI] using hbIdx
        let a := (ontInds O)[aIdx]'haIdx'
        let b := (ontInds O)[bIdx]'hbIdx'
        have haM : a ∈ O.aboxInds := mem_ontInds_iff.mp (List.getElem_mem haIdx')
        have hbM : b ∈ O.aboxInds := mem_ontInds_iff.mp (List.getElem_mem hbIdx')
        have haIdxEq := idxOfByEq_getElem_of_nodup hind_nd haIdx'
        have hbIdxEq := idxOfByEq_getElem_of_nodup hind_nd hbIdx'
        have hnegM : .neg (.existsRole r C) ∈ O.closureM := O.neg_existsRole_mem_closureM hexM
        have hnotEx : .existsRole r C ∉ (tA.aug a).root := by
          intro h
          have h1 : (aboxAugSlice v T ab (idxOfByEq (ontInds O) a)).getD
              (0 + idxOfByEq (ontClosureRPN v O) ((Concept.existsRole r C).toRPN v)) false = true :=
            h.2
          rw [haIdxEq, Nat.zero_add] at h1
          dsimp only at hbitA
          rw [hbitA] at h1
          exact Bool.false_ne_true h1
        have hnegIn : .neg (.existsRole r C) ∈ (tA.aug a).root :=
          by_contra fun hn => hnotEx (((hABox.aug_valid a haM).root_isType.neg_iff _ hnegM).mpr hn)
        have hroleIn : (r, a, b) ∈ tA.roleAssertions := by
          refine ⟨O.role_mem_of_existsRole hexM, haM, hbM, ?_⟩
          rw [haIdxEq, hbIdxEq]
          exact hbitR
        have hnotC : C ∉ (tA.aug b).root := hABox.neg_existsRole a haM r C b hnegIn hroleIn
        have hCM := O.mem_closureM_of_existsRole hexM
        rw [Bool.not_eq_true']
        cases h0 : (aboxAugSlice v T ab bIdx).getD
            (idxOfByEq (ontClosureRPN v O) (C.toRPN v)) false with
        | false => rfl
        | true =>
          refine False.elim (hnotC ⟨hCM, ?_⟩)
          change (aboxAugSlice v T ab (idxOfByEq (ontInds O) b)).getD
            (0 + idxOfByEq (ontClosureRPN v O) (C.toRPN v)) false = true
          rw [hbIdxEq, Nat.zero_add]
          exact h0
      · rfl
    · intro aIdx haIdx p idx hidx
      split_ifs with hbit
      · have haIdx' : aIdx < (ontInds O).length := by simpa [T, mkOntTable_nI] using haIdx
        let a := (ontInds O)[aIdx]'haIdx'
        have haM : a ∈ O.aboxInds := mem_ontInds_iff.mp (List.getElem_mem haIdx')
        have haIdxEq := idxOfByEq_getElem_of_nodup hind_nd haIdx'
        have hVpos : 0 < V := pos_of_lt_pow_arity v hno p hidx
        have hloc : ⟨v.arity p, (v.symbol p).2,
            fun j => decodeLocalVar v O ((decodeTuple V (v.arity p) idx).getD j.val 0)⟩ ∈
            (tA.aug a).cs := by
          refine ConstraintSystem.mem_mapVars_iff.mpr
            ⟨⟨v.arity p, (v.symbol p).2,
              fun j => (decodeTuple V (v.arity p) idx).getD j.val 0⟩, ?_, rfl⟩
          rw [FinConstraintSystem.mem_toSet, mem_csListOfBits_iff]
          refine ⟨p, idx, hidx, ?_, rfl⟩
          rw [haIdxEq]
          exact hbit
        have hemb := hABox.embed_local a haM (v.arity p) (v.symbol p).2 _ hloc
        rw [show tA.cs = (csListOfBits v Va csA).toSet.mapVars (decodeABoxVar v O) from rfl,
          ConstraintSystem.mem_mapVars_iff] at hemb
        rcases hemb with ⟨c, hc, hEq⟩
        rw [FinConstraintSystem.mem_toSet, mem_csListOfBits_iff] at hc
        rcases hc with ⟨q, idxA, hidxA, hbitA, rfl⟩
        rcases Constraint.mk.inj hEq with ⟨hqk, hPe, hAe⟩
        have hpq : q = p := v.symbol.injective (Sigma.ext hqk hPe)
        subst hpq
        have hidxEq : idxA = encodeTuple Va
            ((decodeTuple V (v.arity q) idx).map (aIdx * V + ·)) := by
          have hlist : decodeTuple Va (v.arity q) idxA =
              (decodeTuple V (v.arity q) idx).map (aIdx * V + ·) := by
            apply List.ext_getElem
            · simp [length_decodeTuple]
            · intro m hm1 hm2
              have hm : m < v.arity q := by rwa [length_decodeTuple] at hm1
              have hml : m < (decodeTuple V (v.arity q) idx).length := by rwa [length_decodeTuple]
              have hwlt := mem_decodeTuple_lt hVpos (List.getElem_mem hml)
              have huA : (decodeTuple Va (v.arity q) idxA)[m] < Va := by
                have hVap : 0 < Va := by
                  have h1 : aIdx + 1 ≤ T.nI := haIdx
                  have := Nat.mul_le_mul_right V h1
                  simp only [Va, aboxVarCount_eq]
                  nlinarith
                exact mem_decodeTuple_lt hVap (List.getElem_mem hm1)
              have hsh : aIdx * V + (decodeTuple V (v.arity q) idx)[m] < Va := by
                have h1 : aIdx + 1 ≤ T.nI := haIdx
                have := Nat.mul_le_mul_right V h1
                simp only [Va, aboxVarCount_eq]
                nlinarith
              simp only [List.getElem_map]
              apply decodeABoxVar_injOn v O huA hsh
              have hgetA : (decodeTuple Va (v.arity q) idxA).getD m 0 =
                  (decodeTuple Va (v.arity q) idxA)[m] := by
                rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hm1, Option.getD_some]
              have hgetL : (decodeTuple V (v.arity q) idx).getD m 0 =
                  (decodeTuple V (v.arity q) idx)[m] := by
                rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hml, Option.getD_some]
              have hfun := congrFun (eq_of_heq hAe) ⟨m, hm⟩
              simp only [Function.comp_apply, hgetA, hgetL] at hfun
              rw [hfun, hdecode_shift haIdx' hwlt]
          rw [← hlist, encodeTuple_decodeTuple hidxA]
        rwa [← hidxEq]
      · rfl
    · intro aIdx haIdx p e he
      split_ifs with hcond
      · rcases hcond with ⟨hpEq, hbit0⟩
        rw [Bool.not_eq_true'] at hbit0
        rcases List.mem_map.mp he with ⟨⟨cRPN, pIdx, psL⟩, hentry, rfl⟩
        obtain ⟨k, P, ps, hcdM, hEq⟩ := (mem_ontCDEntries_iff v).mp hentry
        simp only [Prod.mk.injEq] at hEq
        rcases hEq with ⟨rfl, rfl, rfl⟩
        have hpEq' : v.index ⟨k, P⟩ = p.val := by
          dsimp only at hpEq
          rwa [idxOfByEq_predVals v (v.index_lt ⟨k, P⟩)] at hpEq
        have hpsym : v.symbol p = ⟨k, P⟩ := by
          have : p = v.symbol.symm ⟨k, P⟩ := Fin.ext hpEq'.symm
          rw [this, v.symbol.apply_symm_apply]
        have hpk : v.arity p = k := congrArg Sigma.fst hpsym
        have haIdx' : aIdx < (ontInds O).length := by simpa [T, mkOntTable_nI] using haIdx
        let a := (ontInds O)[aIdx]'haIdx'
        have haM : a ∈ O.aboxInds := mem_ontInds_iff.mp (List.getElem_mem haIdx')
        have haIdxEq := idxOfByEq_getElem_of_nodup hind_nd haIdx'
        have hnegM : .neg (.existsCD k P ps) ∈ O.closureM := O.neg_existsCD_mem_closureM hcdM
        have hnotCD : .existsCD k P ps ∉ (tA.aug a).root := by
          intro h
          have h1 : (aboxAugSlice v T ab (idxOfByEq (ontInds O) a)).getD
              (0 + idxOfByEq (ontClosureRPN v O) ((Concept.existsCD k P ps).toRPN v)) false =
              true :=
            h.2
          rw [haIdxEq, Nat.zero_add] at h1
          dsimp only at hbit0
          rw [hbit0] at h1
          exact Bool.false_ne_true h1
        have hnegIn : .neg (.existsCD k P ps) ∈ (tA.aug a).root :=
          by_contra fun hn => hnotCD (((hABox.aug_valid a haM).root_isType.neg_iff _ hnegM).mpr hn)
        rw [List.all_eq_true]
        intro idx hidxR
        rw [List.mem_range] at hidxR
        split_ifs with hbitA
        · rw [Bool.not_eq_true']
          by_contra hall
          have hallT : (((decodeTuple Va (v.arity p) idx).zip
              ((List.ofFn ps).map fun fp => match fp with
                | .feat f => (false, 0, idxOfByEq (ontFeats v O) f)
                | .roleFeat r f => (true, idxOfByEq (ontRoles v O) r,
                    idxOfByEq (ontFeats v O) f))).all
              fun us => matchABoxPathVar v T ab aIdx us.2 us.1) = true :=
            Bool.eq_true_of_not_eq_false hall
          rw [List.all_eq_true] at hallT
          let vs : Fin k → ABoxVar (O.nO v) :=
            fun m => decodeABoxVar v O ((decodeTuple Va (v.arity p) idx).getD m.val 0)
          have hmemA : ⟨k, P, vs⟩ ∈ tA.cs := by
            refine ConstraintSystem.mem_mapVars_iff.mpr
              ⟨⟨k, P, fun m => (decodeTuple Va (v.arity p) idx).getD m.val 0⟩, ?_, rfl⟩
            rw [FinConstraintSystem.mem_toSet, mem_csListOfBits_iff]
            exact ⟨p, idx, hidxR, hbitA,
              constraint_mk_eq hpk.symm (Sigma.ext_iff.mp hpsym).2.symm fun _ => rfl⟩
          apply hABox.neg_existsCD a haM k P ps hnegIn vs ?_ hmemA
          intro m
          have hVap : 0 < Va := pos_of_lt_pow_arity v hno p hidxR
          have hm1 : m.val < (decodeTuple Va (v.arity p) idx).length := by
            rw [length_decodeTuple, hpk]; exact m.isLt
          have hmemZ := hallT ((decodeTuple Va (v.arity p) idx)[m.val],
            ((List.ofFn ps).map fun fp => match fp with
              | .feat f => (false, 0, idxOfByEq (ontFeats v O) f)
              | .roleFeat r f => (true, idxOfByEq (ontRoles v O) r,
                  idxOfByEq (ontFeats v O) f))[m.val]'(by simp)) (by
            rw [List.mem_iff_getElem]
            exact ⟨m.val, by simp [hm1], by simp⟩)
          have hu : (decodeTuple Va (v.arity p) idx)[m.val] < Va :=
            mem_decodeTuple_lt hVap (List.getElem_mem hm1)
          have hget : (decodeTuple Va (v.arity p) idx).getD m.val 0 =
              (decodeTuple Va (v.arity p) idx)[m.val] := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hm1, Option.getD_some]
          dsimp only at hmemZ
          simp only [List.getElem_map, List.getElem_ofFn, Fin.eta] at hmemZ
          simp only [vs, hget]
          cases hpm : ps m with
          | feat f =>
            have hf : (FeaturePath.feat f).featName ∈ O.feats :=
              hpm ▸ O.feat_mem_of_existsCD hcdM m
            have hiff := hmatchABox_iff haIdx' (.feat f) hf (fun _ h => by simp at h) hu
            dsimp only at hiff
            rw [hpm] at hmemZ
            exact hiff.mp hmemZ
          | roleFeat r f =>
            have hf : (FeaturePath.roleFeat r f).featName ∈ O.feats :=
              hpm ▸ O.feat_mem_of_existsCD hcdM m
            have hr : ∀ r', r' ∈ (FeaturePath.roleFeat r f).roles → r' ∈ O.roles := by
              intro r' hr'
              simp only [FeaturePath.roles_roleFeat, List.mem_singleton] at hr'
              subst hr'; exact O.role_mem_of_existsCD hcdM hpm
            have hiff := hmatchABox_iff haIdx' (.roleFeat r f) hf hr hu
            dsimp only at hiff
            rw [hpm] at hmemZ
            exact hiff.mp hmemZ
        · rfl
      · rfl
    · intro aIdx haIdx w hw
      have haIdx' : aIdx < (ontInds O).length := by simpa [T, mkOntTable_nI] using haIdx
      let a := (ontInds O)[aIdx]'haIdx'
      have haM : a ∈ O.aboxInds := mem_ontInds_iff.mp (List.getElem_mem haIdx')
      have haIdxEq := idxOfByEq_getElem_of_nodup hind_nd haIdx'
      let lv := decodeLocalVar v O w
      have hagree := hABox.vars_agree a haM lv.1 lv.2
      have hLHS : (a, lv.1, lv.2) ∈ tA.cs.vars ↔ varInCSBits v Va csA (aIdx * V + w) = true := by
        rw [show tA.cs.vars = decodeABoxVar v O '' (csListOfBits v Va csA).toSet.vars from
          ConstraintSystem.vars_mapVars, varInCSBits_eq_true_iff]
        have hsh : aIdx * V + w < Va := by
          have : aIdx + 1 ≤ T.nI := haIdx
          have := Nat.mul_le_mul_right V this
          simp only [Va, aboxVarCount_eq]; nlinarith
        constructor
        · rintro ⟨u, hu, hdec⟩
          have huEq : u = aIdx * V + w := decodeABoxVar_injOn v O
            (var_lt_of_mem_csListOfBits v Va csA hu) hsh
            (hdec.trans (hdecode_shift haIdx' hw).symm)
          exact huEq ▸ hu
        · intro hu
          exact ⟨aIdx * V + w, hu, hdecode_shift haIdx' hw⟩
      have hRHS : (lv.1, lv.2) ∈ (tA.aug a).cs.vars ↔
          varInCSBits v V (augCSBits T (aboxAugSlice v T ab aIdx)) w = true := by
        have hvarsLoc : (tA.aug a).cs.vars = decodeLocalVar v O ''
            (csListOfBits v V (augCSBits T (aboxAugSlice v T ab aIdx))).toSet.vars := by
          simp only [tA, decodeABox, decodeAug_cs]
          rw [haIdxEq]
          exact ConstraintSystem.vars_mapVars
        rw [hvarsLoc, varInCSBits_eq_true_iff]
        constructor
        · rintro ⟨w', hw', hdec⟩
          have hwEq : w' = w := decodeLocalVar_injOn v O
            (var_lt_of_mem_csListOfBits v V _ hw') hw hdec
          exact hwEq ▸ hw'
        · intro hw'
          exact ⟨w, hw', rfl⟩
      rw [hLHS, hRHS] at hagree
      exact Bool.eq_iff_iff.mpr hagree


end Papers.arxiv_2405_19096
