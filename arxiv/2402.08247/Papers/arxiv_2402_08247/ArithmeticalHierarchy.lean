module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ang Li, "Introenumerability,
   Autoreducibility, and Randomness", arXiv:2402.08247 (v1), https://arxiv.org/abs/2402.08247v1,
   DOI: https://doi.org/10.1017/jsl.2023.95. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2402_08247.Defs
public import TauCeti.Computability.Hierarchy.Basic

import PaperLib.Computability.AlgorithmicRandomness.UniversalTest
import PaperLib.Computability.TuringDegree.Enumeration.Basic
import TauCeti.Computability.Hierarchy.Closure
import TauCeti.Computability.Hierarchy.One
import TauCeti.Computability.RE

/-!
# Lightface Arithmetical Classes in Cantor Space: Measurability and Closure

Borel measurability, countability, computable substitution, finite Boolean closure, hierarchy
monotonicity, embedding of arithmetical `TauCeti.ArithmeticalHierarchy.IsSigma` predicates, and
quantifier-alternation builders for `IsUniformLightfaceSigma0`, `IsUniformLightfacePi0`,
`IsLightfaceSigma0`, and `IsLightfacePi0` in Cantor space `ℕ → Bool`, for Ang Li,
*Introenumerability, Autoreducibility, and Randomness* (`arXiv:2402.08247v1`).

## Main declarations

- `IsUniformLightfaceSigma0.measurableSet`, `IsUniformLightfacePi0.measurableSet`,
  `IsLightfaceSigma0.measurableSet`, `IsLightfacePi0.measurableSet`,
  `countable_isUniformLightfaceSigma0`, `countable_isLightfacePi0`: Borel measurability and
  countability of lightface classes.
- `IsUniformLightfaceSigma0.of_eq`, `IsUniformLightfacePi0.of_eq`,
  `IsUniformLightfaceSigma0.preimage`, `IsUniformLightfacePi0.preimage`,
  `isUniformLightfaceSigma0_zero_of_computable`, `isUniformLightfacePi0_zero_iff`,
  `isUniformLightfaceSigma0_zero_bit`, `isUniformLightfacePi0_zero_bit`,
  `isUniformLightfaceSigma0_one_of_zero`: basic closure and level-0/1 bridges.
- `isLightfaceSigma0_one_of_rePred`, `isUniformLightfacePi0_one_of_rePred`,
  `IsUniformLightfacePi0.iUnion_nat`, `IsUniformLightfaceSigma0.iInter_nat`,
  `IsUniformLightfaceSigma0.iUnion_nat_one`, `IsUniformLightfaceSigma0.iUnion_nat_pos`,
  `IsUniformLightfacePi0.iInter_nat_pos`, `IsUniformLightfaceSigma0.pi_succ`,
  `IsUniformLightfacePi0.sigma_succ`, `IsUniformLightfaceSigma0.succ`,
  `IsUniformLightfacePi0.succ`, `IsUniformLightfaceSigma0.of_le`,
  `IsUniformLightfacePi0.of_le`, `IsUniformLightfaceSigma0.union`,
  `IsUniformLightfaceSigma0.inter`, `IsUniformLightfacePi0.union`,
  `IsUniformLightfacePi0.inter`, `IsLightfaceSigma0.union`, `IsLightfaceSigma0.inter`,
  `IsLightfacePi0.union`, `IsLightfacePi0.inter`: Boolean and quantifier closure.
- `isUniformLightfaceSigma0_of_isSigma_empty`, `isLightfacePi0_succ_iff`,
  `isUniformLightfacePi0_two_of_rePred`, `isLightfacePi0_two_of_rePred`,
  `isUniformLightfacePi0_three_of_rePred`, `isLightfacePi0_three_of_rePred`,
  `isLightfacePi0_three_of_rePred_exists`: arithmetical parameter embeddings and $\Pi^0_2$/$\Pi^0_3$
  quantifier-alternation builders.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2402.08247v1`), Section 3
(lines 220–306).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2402_08247

open Computability Encodable Denumerable TauCeti.ArithmeticalHierarchy
open PiNat (wordCylinder measurableSet_wordCylinder disjoint_wordCylinder_iff)

/-! ### Helper combinators and Borel measurability -/
section Helpers
variable {α β : Type*} [Primcodable α] [Primcodable β]
private abbrev pFst : Primrec (Prod.fst : α × β → α) := Primrec.fst
private abbrev pSnd : Primrec (Prod.snd : α × β → β) := Primrec.snd
private abbrev pEnc : Primrec (encode : α → ℕ) := Primrec.encode
private abbrev pDec : Primrec (decode : ℕ → Option α) := Primrec.decode
private abbrev pGetD : Primrec₂ (Option.getD : Option α → α → α) := Primrec.option_getD
private abbrev cFst : Computable (Prod.fst : α × β → α) := Computable.fst
private abbrev cSnd : Computable (Prod.snd : α × β → β) := Computable.snd
private abbrev cUnp : Computable Nat.unpair := Primrec.unpair.to_comp
private abbrev cEnc : Computable (encode : α → ℕ) := Computable.encode
private abbrev cDec : Computable (decode : ℕ → Option α) := pDec.to_comp
private abbrev cGetD : Computable (fun p : Option α × α ↦ p.1.getD p.2) := pGetD.to_comp
private abbrev cLen : Computable (List.length : List α → ℕ) := Primrec.list_length.to_comp
private abbrev cSucc : Computable Nat.succ := Primrec.succ.to_comp
private abbrev cAnd : Computable₂ (· && ·) := Primrec.and.to_comp
private abbrev cOr : Computable₂ (· || ·) := Primrec.or.to_comp
private abbrev cNot : Computable not := Primrec.not.to_comp
private abbrev cEq [DecidableEq α] : Computable₂ (fun a b : α ↦ decide (a = b)) :=
  Primrec.eq.decide.to_comp
private abbrev cIsSome : Computable (Option.isSome : Option α → Bool) :=
  Primrec.option_isSome.to_comp
end Helpers

section Measurability

/-- Every member of a uniform lightface $\Sigma^0_n$ family is Borel measurable in `ℕ → Bool`. -/
theorem IsUniformLightfaceSigma0.measurableSet {n : ℕ} {α : Type*} [Primcodable α]
    {F : α → Set (ℕ → Bool)} (hF : IsUniformLightfaceSigma0 n F) (a : α) : MeasurableSet (F a) := by
  induction n generalizing α F with
  | zero =>
    obtain ⟨len, R, _, _, hR⟩ := hF
    have hEq : F a = ⋃ (σ : List Bool) (_ : σ.length = len a ∧ R (a, σ) = true),
        wordCylinder σ := by
      ext X; simp only [Set.mem_iUnion, exists_prop, mem_wordCylinder_iff_prefixWord]
      exact ⟨fun h ↦ ⟨prefixWord X (len a), ⟨length_prefixWord X _, (hR a X).mp h⟩, by simp⟩,
        fun ⟨σ, ⟨hl, hr⟩, hp⟩ ↦ (hR a X).mpr (by rw [← hl, hp]; exact hr)⟩
    exact hEq ▸ MeasurableSet.biUnion (Set.to_countable _) fun σ _ ↦ measurableSet_wordCylinder σ
  | succ n ih => cases n with
    | zero => obtain ⟨W, _, hW⟩ := hF; rw [hW a]
              exact MeasurableSet.biUnion (Set.to_countable _) fun _ _ ↦ measurableSet_wordCylinder
                _
    | succ n => obtain ⟨G, hG, hEq⟩ := hF; rw [hEq a]
                exact MeasurableSet.iUnion fun k ↦ by simpa using (ih hG (a, k)).compl

/-- Every member of a uniform lightface $\Pi^0_n$ family is Borel measurable in `ℕ → Bool`. -/
theorem IsUniformLightfacePi0.measurableSet {n : ℕ} {α : Type*} [Primcodable α]
    {F : α → Set (ℕ → Bool)} (hF : IsUniformLightfacePi0 n F) (a : α) : MeasurableSet (F a) := by
  simpa using (IsUniformLightfaceSigma0.measurableSet hF a).compl

/-- Every lightface $\Sigma^0_n$ class in `ℕ → Bool` is Borel measurable. -/
theorem IsLightfaceSigma0.measurableSet {n : ℕ} {S : Set (ℕ → Bool)} (hS : IsLightfaceSigma0 n S) :
    MeasurableSet S := IsUniformLightfaceSigma0.measurableSet hS ()

/-- Every lightface $\Pi^0_n$ class in `ℕ → Bool` is Borel measurable. -/
theorem IsLightfacePi0.measurableSet {n : ℕ} {S : Set (ℕ → Bool)} (hS : IsLightfacePi0 n S) :
    MeasurableSet S := by simpa using (IsLightfaceSigma0.measurableSet hS).compl

private lemma countable_isUniformLightfaceSigma0_zero {α : Type*} [Primcodable α] :
    ({F : α → Set (ℕ → Bool) | IsUniformLightfaceSigma0 0 F}).Countable := by
  let decodeZero : Nat.Partrec.Code × Nat.Partrec.Code → α → Set (ℕ → Bool) := fun p a ↦
    {X : ℕ → Bool | ∃ l : ℕ, p.1.eval (encode a) = Part.some l ∧
      p.2.eval (encode (a, prefixWord X l)) = Part.some (encode true)}
  refine (Set.countable_range decodeZero).mono ?_
  rintro F hF
  obtain ⟨len, R, hlen, hR, hmem⟩ := isUniformLightfaceSigma0_zero_iff.mp hF
  obtain ⟨c₁, hc₁⟩ := Nat.Partrec.Code.exists_code.mp hlen
  obtain ⟨c₂, hc₂⟩ := Nat.Partrec.Code.exists_code.mp hR
  refine ⟨(c₁, c₂), funext fun a ↦ Set.ext fun X ↦ ?_⟩
  have h1 : c₁.eval (encode a) = Part.some (len a) := by
    have ha := congr_fun hc₁ (encode a)
    simp only [encodek, Part.coe_some, Part.bind_some] at ha
    exact ha
  have h2 : c₂.eval (encode (a, prefixWord X (len a))) =
      Part.some (encode (R (a, prefixWord X (len a)))) := by
    have hb := congr_fun hc₂ (encode (a, prefixWord X (len a)))
    simp only [encodek, Part.coe_some, Part.bind_some] at hb
    exact hb
  simp only [decodeZero, Set.mem_ofPred_eq, h1, Part.some_inj]
  constructor
  · rintro ⟨l, rfl, henc⟩
    rw [h2, Part.some_inj] at henc
    exact (hmem a X).mpr (encode_injective henc)
  · intro hXF
    refine ⟨len a, rfl, ?_⟩
    rw [h2, Part.some_inj]
    exact congrArg encode ((hmem a X).mp hXF)

private lemma countable_isUniformLightfaceSigma0_one {α : Type*} [Primcodable α] :
    ({F : α → Set (ℕ → Bool) | IsUniformLightfaceSigma0 1 F}).Countable := by
  let decodeOne : Nat.Partrec.Code → α → Set (ℕ → Bool) := fun c a ↦
    ⋃ σ ∈ {σ : List Bool | (c.eval (encode (a, σ))).Dom}, wordCylinder σ
  refine (Set.countable_range decodeOne).mono ?_
  rintro F hF
  obtain ⟨W, hW, hFEq⟩ := isUniformLightfaceSigma0_one_iff.mp hF
  obtain ⟨c, hc⟩ := Nat.Partrec.Code.exists_code.mp hW
  refine ⟨c, funext fun a ↦ ?_⟩
  have hdom : ∀ σ : List Bool, (c.eval (encode (a, σ))).Dom ↔ (a, σ) ∈ W := by
    intro σ
    have h0 := congr_fun hc (encode (a, σ))
    simp only [encodek, Part.coe_some, Part.bind_some] at h0
    rw [h0]
    simp [Part.assert]
  have hS : {σ : List Bool | (c.eval (encode (a, σ))).Dom} = {σ : List Bool | (a, σ) ∈ W} :=
    Set.ext hdom
  simp only [decodeOne, hS, hFEq a]

/-- For every `n : ℕ` and primitive-codable `α`, there are only countably many uniform
lightface $\Sigma^0_n$ families `α → Set (ℕ → Bool)`. -/
theorem countable_isUniformLightfaceSigma0 :
    ∀ (n : ℕ) {α : Type*} [Primcodable α],
      ({F : α → Set (ℕ → Bool) | IsUniformLightfaceSigma0 n F}).Countable
  | 0, α, _ => countable_isUniformLightfaceSigma0_zero
  | 1, α, _ => countable_isUniformLightfaceSigma0_one
  | n + 2, α, _ => by
    refine ((countable_isUniformLightfaceSigma0 (n + 1) (α := α × ℕ)).image
      (fun H a ↦ ⋃ k : ℕ, (H (a, k))ᶜ)).mono ?_
    rintro F hF
    obtain ⟨G, hG, hEq⟩ := isUniformLightfaceSigma0_succ_succ_iff.mp hF
    refine ⟨fun p ↦ (G p)ᶜ, hG, funext fun a ↦ ?_⟩
    simp [hEq a]

/-- For every `n : ℕ`, there are only countably many lightface $\Pi^0_n$ classes in Cantor space
`ℕ → Bool`. -/
theorem countable_isLightfacePi0 (n : ℕ) :
    ({S : Set (ℕ → Bool) | IsLightfacePi0 n S}).Countable := by
  have h1 : ({F : Unit → Set (ℕ → Bool) | IsUniformLightfaceSigma0 n F}).Countable :=
    countable_isUniformLightfaceSigma0 n
  have h2 : {S : Set (ℕ → Bool) | IsLightfacePi0 n S} =
      (fun F : Unit → Set (ℕ → Bool) ↦ (F ())ᶜ) ''
        {F : Unit → Set (ℕ → Bool) | IsUniformLightfaceSigma0 n F} := by
    ext S
    simp only [Set.mem_ofPred_eq, Set.mem_image]
    constructor
    · intro hS
      exact ⟨fun _ ↦ Sᶜ, hS, by simp⟩
    · rintro ⟨F, hF, rfl⟩
      simpa [isLightfacePi0_iff, isLightfaceSigma0_def] using hF
  rw [h2]
  exact h1.image _

end Measurability

/-! ### Closure and quantifier-alternation builders for lightface classes -/

section ClosureAndBuilders

private lemma code_mem_iff_exists_evaln {α : Type*} [Primcodable α] {P : α → Prop}
    {c : Nat.Partrec.Code} (hc : c.eval = fun n ↦ (decode (α := α) n : Part α).bind fun a ↦
      Part.map encode (Part.assert (P a) fun _ ↦ Part.some ())) (x : α) :
    P x ↔ ∃ t : ℕ, (c.evaln t (encode x)).isSome = true := by
  have ha : (c.eval (encode x)).Dom ↔ P x := by
    have h0 := congr_fun hc (encode x)
    simp only [encodek, Part.coe_some, Part.bind_some] at h0; rw [h0]; simp [Part.assert]
  rw [← ha, Part.dom_iff_mem]
  exact ⟨fun ⟨y, hy⟩ ↦ let ⟨t, ht⟩ := Nat.Partrec.Code.evaln_complete.mp hy
      ⟨t, Option.isSome_iff_exists.mpr ⟨y, ht⟩⟩,
    fun ⟨t, ht⟩ ↦ let ⟨y, hy⟩ := Option.isSome_iff_exists.mp ht
      ⟨y, Nat.Partrec.Code.evaln_sound hy⟩⟩

private lemma rePred_exists {α β : Type*} [Primcodable α] [Primcodable β]
    {R : α × β → Prop} (hR : REPred R) : REPred (fun a : α ↦ ∃ b : β, R (a, b)) := by
  have hS : IsSigma ∅ 1 (fun q : α × ℕ ↦ ∃ b ∈ decode (α := β) q.2, R (q.1, b)) := by
    rw [isSigma_one_empty_iff_rePred]
    refine (Partrec.bind (cDec.comp cSnd).ofOption
      (hR.comp ((cFst.comp cFst).pair cSnd)).to₂).dom_re.of_eq fun q ↦ ?_
    cases decode (α := β) q.2 <;> simp [Part.assert]
  exact (isSigma_one_empty_iff_rePred.mp hS.exists_nat).of_eq fun a ↦
    ⟨fun ⟨_, b, _, hb⟩ ↦ ⟨b, hb⟩, fun ⟨b, hb⟩ ↦ ⟨encode b, b, encodek b, hb⟩⟩

private lemma rePred_and {α : Type*} [Primcodable α] {P Q : α → Prop}
    (hP : REPred P) (hQ : REPred Q) : REPred (fun a : α ↦ P a ∧ Q a) :=
  isSigma_one_empty_iff_rePred.mp
    ((isSigma_one_empty_iff_rePred.mpr hP).and (isSigma_one_empty_iff_rePred.mpr hQ))

private lemma rePred_of_computable {α : Type*} [Primcodable α] {p : α → Bool}
    (hp : Computable p) : REPred (fun a : α ↦ p a = true) :=
  (Computable.computablePred (hp.of_eq fun a ↦ by cases p a <;> rfl)).to_re

/-- Uniform lightface $\Sigma^0_n$ membership depends only on the pointwise extension of `F`. -/
theorem IsUniformLightfaceSigma0.of_eq {n : ℕ} {α : Type*} [Primcodable α]
    {F G : α → Set (ℕ → Bool)} (hF : IsUniformLightfaceSigma0 n F) (hEq : ∀ a : α, F a = G a) :
    IsUniformLightfaceSigma0 n G := (funext hEq : F = G) ▸ hF

/-- Uniform lightface $\Pi^0_n$ membership depends only on the pointwise extension of `F`. -/
theorem IsUniformLightfacePi0.of_eq {n : ℕ} {α : Type*} [Primcodable α]
    {F G : α → Set (ℕ → Bool)} (hF : IsUniformLightfacePi0 n F) (hEq : ∀ a : α, F a = G a) :
    IsUniformLightfacePi0 n G := IsUniformLightfaceSigma0.of_eq hF fun a ↦ congr_arg compl (hEq a)

/-- Uniform lightface $\Sigma^0_n$ families are closed under computable parameter substitution. -/
theorem IsUniformLightfaceSigma0.preimage {n : ℕ} {α β : Type*} [Primcodable α] [Primcodable β]
    {F : α → Set (ℕ → Bool)} (hF : IsUniformLightfaceSigma0 n F) {f : β → α}
    (hf : Computable f) : IsUniformLightfaceSigma0 n (fun b : β ↦ F (f b)) := by
  induction n generalizing α β F with
  | zero => obtain ⟨len, R, hlen, hR, hmem⟩ := hF
            exact ⟨_, _, hlen.comp hf, hR.comp ((hf.comp cFst).pair cSnd), fun b X ↦ hmem (f b) X⟩
  | succ n ih => cases n with
    | zero => obtain ⟨W, hW, hmem⟩ := hF
              exact ⟨{p | (f p.1, p.2) ∈ W}, hW.comp ((hf.comp cFst).pair cSnd), fun b ↦ hmem (f b)⟩
    | succ n => obtain ⟨G, hG, hmem⟩ := hF
                exact ⟨fun p ↦ G (f p.1, p.2), ih hG ((hf.comp cFst).pair cSnd), fun b ↦ hmem (f b)⟩

/-- Uniform lightface $\Pi^0_n$ families are closed under computable parameter substitution. -/
theorem IsUniformLightfacePi0.preimage {n : ℕ} {α β : Type*} [Primcodable α] [Primcodable β]
    {F : α → Set (ℕ → Bool)} (hF : IsUniformLightfacePi0 n F) {f : β → α}
    (hf : Computable f) : IsUniformLightfacePi0 n (fun b : β ↦ F (f b)) :=
  IsUniformLightfaceSigma0.preimage hF hf

/-- Computable clopen sets form a uniform lightface $\Sigma^0_0$ family. -/
theorem isUniformLightfaceSigma0_zero_of_computable {α : Type*} [Primcodable α]
    {len : α → ℕ} {R : α × List Bool → Bool} (hlen : Computable len) (hR : Computable R) :
    IsUniformLightfaceSigma0 0 (fun a : α ↦ {X : ℕ → Bool | R (a, prefixWord X (len a)) = true}) :=
  ⟨len, R, hlen, hR, fun _ _ ↦ Iff.rfl⟩

/-- At level `0`, uniform lightface $\Pi^0_0$ coincides with uniform lightface $\Sigma^0_0$. -/
@[simp] theorem isUniformLightfacePi0_zero_iff {α : Type*} [Primcodable α]
    {F : α → Set (ℕ → Bool)} : IsUniformLightfacePi0 0 F ↔ IsUniformLightfaceSigma0 0 F := by
  have hneg {G : α → Set (ℕ → Bool)} (hG : IsUniformLightfaceSigma0 0 G) :
      IsUniformLightfaceSigma0 0 (fun a ↦ (G a)ᶜ) := by
    obtain ⟨len, R, hlen, hR, hmem⟩ := hG
    exact ⟨len, fun p ↦ !R p, hlen, cNot.comp hR, fun a X ↦ by simp [hmem a X]⟩
  exact ⟨fun h ↦ (hneg h).of_eq fun a ↦ compl_compl (F a), hneg⟩

/-- Single-coordinate bit tests `{X | X (f a) = b a}` are uniform lightface $\Sigma^0_0$. -/
theorem isUniformLightfaceSigma0_zero_bit {α : Type*} [Primcodable α]
    {f : α → ℕ} {b : α → Bool} (hf : Computable f) (hb : Computable b) :
    IsUniformLightfaceSigma0 0 (fun a : α ↦ {X : ℕ → Bool | X (f a) = b a}) :=
  ⟨fun a ↦ f a + 1, fun p ↦ decide (p.2[f p.1]? = some (b p.1)), cSucc.comp hf,
    cEq.comp (Primrec.list_getElem?.to_comp.comp cSnd (hf.comp cFst))
      (Primrec.option_some.to_comp.comp (hb.comp cFst)), fun a X ↦ by simp [getElem_prefixWord]⟩

/-- Single-coordinate bit tests `{X | X (f a) = b a}` are uniform lightface $\Pi^0_0$. -/
theorem isUniformLightfacePi0_zero_bit {α : Type*} [Primcodable α]
    {f : α → ℕ} {b : α → Bool} (hf : Computable f) (hb : Computable b) :
    IsUniformLightfacePi0 0 (fun a : α ↦ {X : ℕ → Bool | X (f a) = b a}) :=
  isUniformLightfacePi0_zero_iff.mpr (isUniformLightfaceSigma0_zero_bit hf hb)

/-- Uniform lightface $\Sigma^0_1$ builder from a c.e. prefix predicate `R : α × List Bool → Prop`.
-/
theorem isLightfaceSigma0_one_of_rePred {α : Type*} [Primcodable α]
    {R : α × List Bool → Prop} (hR : REPred R) :
    IsUniformLightfaceSigma0 1 (fun a : α ↦ {X : ℕ → Bool | ∃ m : ℕ, R (a, prefixWord X m)}) := by
  refine ⟨{p : α × List Bool | R p}, hR, fun a ↦ ?_⟩
  ext X; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop, mem_wordCylinder_iff_prefixWord]
  exact ⟨fun ⟨m, hm⟩ ↦ ⟨prefixWord X m, hm, by simp⟩, fun ⟨σ, hσ, hp⟩ ↦ ⟨σ.length, hp.symm ▸ hσ⟩⟩

/-- Uniform lightface $\Pi^0_1$ builder from the negation of a c.e. prefix predicate. -/
theorem isUniformLightfacePi0_one_of_rePred {α : Type*} [Primcodable α]
    {R : α × List Bool → Prop} (hR : REPred R) :
    IsUniformLightfacePi0 1 (fun a : α ↦ {X : ℕ → Bool | ∀ m : ℕ, ¬ R (a, prefixWord X m)}) :=
  (isLightfaceSigma0_one_of_rePred hR).of_eq fun _ ↦ by ext X; simp

/-- Countable union of a uniform lightface $\Pi^0_{n+1}$ family is uniform $\Sigma^0_{n+2}$. -/
theorem IsUniformLightfacePi0.iUnion_nat {n : ℕ} {α : Type*} [Primcodable α]
    {F : α × ℕ → Set (ℕ → Bool)} (hF : IsUniformLightfacePi0 (n + 1) F) :
    IsUniformLightfaceSigma0 (n + 2) (fun a : α ↦ ⋃ k : ℕ, F (a, k)) := ⟨F, hF, fun _ ↦ rfl⟩

/-- Countable intersection of a uniform lightface $\Sigma^0_{n+1}$ family is uniform $\Pi^0_{n+2}$.
-/
theorem IsUniformLightfaceSigma0.iInter_nat {n : ℕ} {α : Type*} [Primcodable α]
    {F : α × ℕ → Set (ℕ → Bool)} (hF : IsUniformLightfaceSigma0 (n + 1) F) :
    IsUniformLightfacePi0 (n + 2) (fun a : α ↦ ⋂ k : ℕ, F (a, k)) :=
  ⟨fun p ↦ (F p)ᶜ, hF.of_eq fun p ↦ (compl_compl (F p)).symm, fun _ ↦ by ext X; simp⟩

/-- Countable union of a uniform lightface $\Sigma^0_1$ family remains uniform $\Sigma^0_1$. -/
theorem IsUniformLightfaceSigma0.iUnion_nat_one {α : Type*} [Primcodable α]
    {F : α × ℕ → Set (ℕ → Bool)} (hF : IsUniformLightfaceSigma0 1 F) :
    IsUniformLightfaceSigma0 1 (fun a : α ↦ ⋃ k : ℕ, F (a, k)) := by
  obtain ⟨W, hW, hEq⟩ := hF
  refine ⟨{p : α × List Bool | ∃ k : ℕ, ((p.1, k), p.2) ∈ W},
    rePred_exists (hW.comp (((cFst.comp cFst).pair cSnd).pair (cSnd.comp cFst))), fun a ↦ ?_⟩
  ext X; simp only [Set.mem_iUnion, hEq, Set.mem_ofPred_eq, exists_prop]
  exact ⟨fun ⟨k, σ, hkσ, hXσ⟩ ↦ ⟨σ, ⟨k, hkσ⟩, hXσ⟩, fun ⟨σ, ⟨k, hkσ⟩, hXσ⟩ ↦ ⟨k, σ, hkσ, hXσ⟩⟩

/-- Countable union of a uniform lightface $\Sigma^0_{n+1}$ family remains uniform $\Sigma^0_{n+1}$.
-/
theorem IsUniformLightfaceSigma0.iUnion_nat_pos {n : ℕ} {α : Type*} [Primcodable α]
    {F : α × ℕ → Set (ℕ → Bool)} (hF : IsUniformLightfaceSigma0 (n + 1) F) :
    IsUniformLightfaceSigma0 (n + 1) (fun a : α ↦ ⋃ k : ℕ, F (a, k)) := by
  cases n with
  | zero => exact hF.iUnion_nat_one
  | succ n =>
    obtain ⟨G, hG, hEq⟩ := hF
    refine ⟨_, hG.preimage ((cFst.pair (cFst.comp (cUnp.comp cSnd))).pair
      (cSnd.comp (cUnp.comp cSnd))), fun a ↦ ?_⟩
    ext X; simp only [Set.mem_iUnion, hEq]
    exact ⟨fun ⟨k, j, hkj⟩ ↦ ⟨Nat.pair k j, by simpa using hkj⟩,
      fun ⟨m, hm⟩ ↦ ⟨(Nat.unpair m).1, (Nat.unpair m).2, hm⟩⟩

/-- Countable intersection of a uniform lightface $\Pi^0_{n+1}$ family remains uniform
$\Pi^0_{n+1}$. -/
theorem IsUniformLightfacePi0.iInter_nat_pos {n : ℕ} {α : Type*} [Primcodable α]
    {F : α × ℕ → Set (ℕ → Bool)} (hF : IsUniformLightfacePi0 (n + 1) F) :
    IsUniformLightfacePi0 (n + 1) (fun a : α ↦ ⋂ k : ℕ, F (a, k)) :=
  (IsUniformLightfaceSigma0.iUnion_nat_pos hF).of_eq fun _ ↦ by ext X; simp

/-- Every uniform lightface $\Sigma^0_{n+1}$ family is uniform lightface $\Pi^0_{n+2}$. -/
theorem IsUniformLightfaceSigma0.pi_succ {n : ℕ} {α : Type*} [Primcodable α]
    {F : α → Set (ℕ → Bool)} (hF : IsUniformLightfaceSigma0 (n + 1) F) :
    IsUniformLightfacePi0 (n + 2) F :=
  ⟨fun p : α × ℕ ↦ (F p.1)ᶜ, (hF.preimage cFst).of_eq fun p ↦ (compl_compl (F p.1)).symm,
    fun _ ↦ by ext X; simp⟩

/-- Every uniform lightface $\Pi^0_{n+1}$ family is uniform lightface $\Sigma^0_{n+2}$. -/
theorem IsUniformLightfacePi0.sigma_succ {n : ℕ} {α : Type*} [Primcodable α]
    {F : α → Set (ℕ → Bool)} (hF : IsUniformLightfacePi0 (n + 1) F) :
    IsUniformLightfaceSigma0 (n + 2) F :=
  ⟨fun p : α × ℕ ↦ F p.1, hF.preimage cFst, fun _ ↦ by ext X; simp⟩

/-- Every uniform lightface $\Sigma^0_0$ family is uniform lightface $\Sigma^0_1$. -/
theorem isUniformLightfaceSigma0_one_of_zero {α : Type*} [Primcodable α]
    {F : α → Set (ℕ → Bool)} (hF : IsUniformLightfaceSigma0 0 F) :
    IsUniformLightfaceSigma0 1 F := by
  obtain ⟨len, R, hlen, hR, hmem⟩ := hF
  refine ⟨{p : α × List Bool | p.2.length = len p.1 ∧ R p = true},
    (rePred_of_computable (cAnd.comp (cEq.comp (cLen.comp cSnd) (hlen.comp cFst))
      (cEq.comp hR (Computable.const true)))).of_eq fun _ ↦ by simp, fun a ↦ ?_⟩
  ext X; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop, mem_wordCylinder_iff_prefixWord]
  exact ⟨fun hX ↦ ⟨prefixWord X (len a), ⟨length_prefixWord X _, (hmem a X).mp hX⟩, by simp⟩,
    fun ⟨σ, ⟨hl, hr⟩, hp⟩ ↦ (hmem a X).mpr (by rw [← hl, hp]; exact hr)⟩

private def codeCyl {α : Type*} [Primcodable α] (c : Nat.Partrec.Code) (p : α × ℕ) :
    Set (ℕ → Bool) :=
  match decode (α := List Bool) (Nat.unpair p.2).1 with
  | some σ => if (c.evaln (Nat.unpair p.2).2 (encode (p.1, σ))).isSome then wordCylinder σ else ∅
  | none => ∅

private lemma isUniformLightfaceSigma0_zero_codeCyl {α : Type*} [Primcodable α]
    (c : Nat.Partrec.Code) : IsUniformLightfaceSigma0 0 (codeCyl (α := α) c) := by
  have hd1 :=
    (cDec (α := List Bool)).comp ((cFst (α := ℕ) (β := ℕ)).comp (cUnp.comp (cSnd (α := α))))
  have hd := hd1.comp (cFst (α := α × ℕ) (β := List Bool))
  have hs :=
    (cSnd (α := ℕ) (β := ℕ)).comp (cUnp.comp ((cSnd (α := α)).comp (cFst (β := List Bool))))
  have hσ := cGetD.comp (hd.pair (Computable.const ([] : List Bool)))
  have hev := cIsSome.comp (Nat.Partrec.Code.primrec_evaln.to_comp.comp
    ((hs.pair (Computable.const c)).pair (cEnc.comp ((cFst.comp cFst).pair hσ))))
  refine ⟨_, _, cLen.comp (cGetD.comp (hd1.pair (Computable.const ([] : List Bool)))),
    cAnd.comp (cIsSome.comp hd)
      (cAnd.comp hev (List.primrecRel_isPrefix.decide.to_comp.comp hσ cSnd)), fun p X ↦ ?_⟩
  dsimp only [codeCyl]; cases decode (α := List Bool) (Nat.unpair p.2).1 <;> simp
  split_ifs with he <;> simp [he, mem_wordCylinder_iff_isPrefix_prefixWord]

private lemma isUniformLightfaceSigma0_two_of_one {α : Type*} [Primcodable α]
    {F : α → Set (ℕ → Bool)} (hF : IsUniformLightfaceSigma0 1 F) :
    IsUniformLightfaceSigma0 2 F := by
  obtain ⟨W, hW, hEq⟩ := hF; obtain ⟨c, hc⟩ := Nat.Partrec.Code.exists_code.mp hW
  refine ⟨_, isUniformLightfaceSigma0_one_of_zero
    (isUniformLightfacePi0_zero_iff.mpr (isUniformLightfaceSigma0_zero_codeCyl c)), fun a ↦ ?_⟩
  ext X; simp only [hEq a, Set.mem_iUnion, exists_prop, code_mem_iff_exists_evaln hc, codeCyl]
  refine ⟨fun ⟨σ, ⟨t, ht⟩, hX⟩ ↦ ⟨Nat.pair (encode σ) t, ?_⟩, fun ⟨m, hm⟩ ↦ ?_⟩
  · simp only [Nat.unpair_pair, encodek, ht, ↓reduceIte]; exact hX
  · cases hd : decode (α := List Bool) (Nat.unpair m).1 with
    | none => simp [hd] at hm
    | some σ =>
      rw [hd] at hm; simp only [encode_prod_val] at hm
      by_cases he : (c.evaln (Nat.unpair m).2 (Nat.pair (encode a) (encode σ))).isSome = true
      · simp only [he, ↓reduceIte] at hm; exact ⟨σ, ⟨(Nat.unpair m).2, he⟩, hm⟩
      · simp only [he, Bool.false_eq_true, ↓reduceIte, Set.mem_empty_iff_false] at hm

/-- Uniform lightface $\Sigma^0_n$ classes are upward closed in the hierarchy level `n`. -/
theorem IsUniformLightfaceSigma0.succ {n : ℕ} {α : Type*} [Primcodable α]
    {F : α → Set (ℕ → Bool)} (hF : IsUniformLightfaceSigma0 n F) :
    IsUniformLightfaceSigma0 (n + 1) F := by
  induction n generalizing α F with
  | zero => exact isUniformLightfaceSigma0_one_of_zero hF
  | succ n ih => cases n with
    | zero => exact isUniformLightfaceSigma0_two_of_one hF
    | succ n => obtain ⟨G, hG, hEq⟩ := hF; exact ⟨G, ih hG, hEq⟩

/-- Uniform lightface $\Pi^0_n$ classes are upward closed in the hierarchy level `n`. -/
theorem IsUniformLightfacePi0.succ {n : ℕ} {α : Type*} [Primcodable α]
    {F : α → Set (ℕ → Bool)} (hF : IsUniformLightfacePi0 n F) :
    IsUniformLightfacePi0 (n + 1) F := IsUniformLightfaceSigma0.succ hF

/-- Monotonicity of uniform lightface $\Sigma^0_n$ in the level `n`. -/
theorem IsUniformLightfaceSigma0.of_le {m n : ℕ} (hmn : m ≤ n) {α : Type*} [Primcodable α]
    {F : α → Set (ℕ → Bool)} (hF : IsUniformLightfaceSigma0 m F) :
    IsUniformLightfaceSigma0 n F := by
  induction hmn with | refl => exact hF | step _ ih => exact ih.succ

/-- Monotonicity of uniform lightface $\Pi^0_n$ in the level `n`. -/
theorem IsUniformLightfacePi0.of_le {m n : ℕ} (hmn : m ≤ n) {α : Type*} [Primcodable α]
    {F : α → Set (ℕ → Bool)} (hF : IsUniformLightfacePi0 m F) :
    IsUniformLightfacePi0 n F := IsUniformLightfaceSigma0.of_le hmn hF

private theorem sigma_union_inter {n : ℕ} {α : Type*} [Primcodable α] {F G : α → Set (ℕ → Bool)}
    (hF : IsUniformLightfaceSigma0 n F) (hG : IsUniformLightfaceSigma0 n G) :
    IsUniformLightfaceSigma0 n (fun a ↦ F a ∪ G a) ∧
      IsUniformLightfaceSigma0 n (fun a ↦ F a ∩ G a) := by
  induction n generalizing α F G with
  | zero =>
    obtain ⟨l₁, R₁, hl₁, hR₁, hm₁⟩ := hF; obtain ⟨l₂, R₂, hl₂, hR₂, hm₂⟩ := hG
    have t₁ := hR₁.comp (cFst.pair (Primrec.list_take.to_comp.comp (hl₁.comp cFst) cSnd))
    have t₂ := hR₂.comp (cFst.pair (Primrec.list_take.to_comp.comp (hl₂.comp cFst) cSnd))
    have hl := Primrec.nat_max.to_comp.comp hl₁ hl₂
    refine ⟨⟨_, _, hl, cOr.comp t₁ t₂, fun a X ↦ ?_⟩, ⟨_, _, hl, cAnd.comp t₁ t₂, fun a X ↦ ?_⟩⟩
    · simp only [take_prefixWord X (le_max_left _ _), take_prefixWord X (le_max_right _ _),
        Set.mem_union, Bool.or_eq_true, hm₁, hm₂]
    · simp only [take_prefixWord X (le_max_left _ _), take_prefixWord X (le_max_right _ _),
        Set.mem_inter_iff, Bool.and_eq_true, hm₁, hm₂]
  | succ n ih => cases n with
    | zero =>
      obtain ⟨W₁, hW₁, hEq₁⟩ := hF; obtain ⟨W₂, hW₂, hEq₂⟩ := hG
      refine ⟨⟨W₁ ∪ W₂, hW₁.or hW₂, fun a ↦ ?_⟩, ?_⟩
      · ext X; simp only [hEq₁ a, hEq₂ a, Set.mem_union, Set.mem_iUnion, Set.mem_ofPred_eq,
          exists_prop]
        exact ⟨by rintro (⟨i, h1, hX⟩ | ⟨i, h2, hX⟩) <;> exact ⟨i, by tauto, hX⟩,
          fun ⟨i, h12, hX⟩ ↦ h12.elim (fun h1 ↦ Or.inl ⟨i, h1, hX⟩) (fun h2 ↦ Or.inr ⟨i, h2, hX⟩)⟩
      · let chk : (α × List Bool) × (List Bool × List Bool) → Bool := fun q ↦
          (decide (q.1.2 = q.2.1) && decide (q.2.2 <+: q.2.1)) ||
            (decide (q.1.2 = q.2.2) && decide (q.2.1 <+: q.2.2))
        have hchk_c : Computable chk := cOr.comp
          (cAnd.comp (cEq.comp (cSnd.comp cFst) (cFst.comp cSnd))
            (List.primrecRel_isPrefix.decide.to_comp.comp (cSnd.comp cSnd) (cFst.comp cSnd)))
          (cAnd.comp (cEq.comp (cSnd.comp cFst) (cSnd.comp cSnd))
            (List.primrecRel_isPrefix.decide.to_comp.comp (cFst.comp cSnd) (cSnd.comp cSnd)))
        have hP : REPred (fun q : (α × List Bool) × (List Bool × List Bool) ↦
            (q.1.1, q.2.1) ∈ W₁ ∧ (q.1.1, q.2.2) ∈ W₂ ∧ chk q = true) :=
          (rePred_and (rePred_and (hW₁.comp ((cFst.comp cFst).pair (cFst.comp cSnd)))
            (hW₂.comp ((cFst.comp cFst).pair (cSnd.comp cSnd))))
            (rePred_of_computable hchk_c)).of_eq fun _ ↦ and_assoc
        refine ⟨{p : α × List Bool | ∃ st : List Bool × List Bool,
            (p.1, st.1) ∈ W₁ ∧ (p.1, st.2) ∈ W₂ ∧ chk (p, st) = true}, rePred_exists hP, fun a ↦ ?_⟩
        ext X; simp only [hEq₁ a, hEq₂ a, Set.mem_inter_iff, Set.mem_iUnion, Set.mem_ofPred_eq,
          exists_prop, chk, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
        refine ⟨?_, ?_⟩
        · rintro ⟨⟨σ, h1, hXσ⟩, ⟨τ, h2, hXτ⟩⟩
          have hnd : ¬ Disjoint (wordCylinder σ) (wordCylinder τ) :=
            Set.not_disjoint_iff.mpr ⟨X, hXσ, hXτ⟩
          rw [disjoint_wordCylinder_iff] at hnd; push Not at hnd; rcases hnd with hστ | hτσ
          exacts [⟨τ, ⟨⟨σ, τ⟩, h1, h2, Or.inr ⟨rfl, hστ⟩⟩, hXτ⟩,
            ⟨σ, ⟨⟨σ, τ⟩, h1, h2, Or.inl ⟨rfl, hτσ⟩⟩, hXσ⟩]
        · rintro ⟨ρ, ⟨⟨σ, τ⟩, h1, h2, ⟨rfl, hτσ⟩ | ⟨rfl, hστ⟩⟩, hXρ⟩
          exacts [⟨⟨ρ, h1, hXρ⟩, ⟨τ, h2, hτσ.wordCylinder_subset hXρ⟩⟩,
            ⟨⟨σ, h1, hστ.wordCylinder_subset hXρ⟩, ⟨ρ, h2, hXρ⟩⟩]
    | succ n =>
      obtain ⟨G₁, hG₁, hEq₁⟩ := hF; obtain ⟨G₂, hG₂, hEq₂⟩ := hG
      obtain ⟨hunK, _⟩ :=
        ih (hG₁.preimage (cFst.pair ((cFst (α := ℕ) (β := ℕ)).comp (cUnp.comp cSnd))))
          (hG₂.preimage (cFst.pair ((cSnd (α := ℕ) (β := ℕ)).comp (cUnp.comp cSnd))))
      refine ⟨⟨fun p ↦ G₁ p ∪ G₂ p, (ih hG₁ hG₂).2.of_eq fun _ ↦ (Set.compl_union _ _).symm,
          fun a ↦ by ext X; simp only [hEq₁ a, hEq₂ a, Set.mem_union, Set.mem_iUnion, exists_or]⟩,
        ⟨fun p ↦ G₁ (p.1, (Nat.unpair p.2).1) ∩ G₂ (p.1, (Nat.unpair p.2).2),
          hunK.of_eq fun _ ↦ (Set.compl_inter _ _).symm, fun a ↦ ?_⟩⟩
      ext X; simp only [hEq₁ a, hEq₂ a, Set.mem_inter_iff, Set.mem_iUnion]
      exact ⟨fun ⟨⟨k, hk⟩, ⟨j, hj⟩⟩ ↦ ⟨Nat.pair k j, by simpa using And.intro hk hj⟩,
        fun ⟨m, hm1, hm2⟩ ↦ ⟨⟨(Nat.unpair m).1, hm1⟩, ⟨(Nat.unpair m).2, hm2⟩⟩⟩

/-- Uniform lightface $\Sigma^0_n$ families are closed under finite union. -/
theorem IsUniformLightfaceSigma0.union {n : ℕ} {α : Type*} [Primcodable α]
    {F G : α → Set (ℕ → Bool)} (hF : IsUniformLightfaceSigma0 n F)
    (hG : IsUniformLightfaceSigma0 n G) : IsUniformLightfaceSigma0 n (fun a ↦ F a ∪ G a) :=
  (sigma_union_inter hF hG).1

/-- Uniform lightface $\Sigma^0_n$ families are closed under finite intersection. -/
theorem IsUniformLightfaceSigma0.inter {n : ℕ} {α : Type*} [Primcodable α]
    {F G : α → Set (ℕ → Bool)} (hF : IsUniformLightfaceSigma0 n F)
    (hG : IsUniformLightfaceSigma0 n G) : IsUniformLightfaceSigma0 n (fun a ↦ F a ∩ G a) :=
  (sigma_union_inter hF hG).2

/-- Uniform lightface $\Pi^0_n$ families are closed under finite union. -/
theorem IsUniformLightfacePi0.union {n : ℕ} {α : Type*} [Primcodable α]
    {F G : α → Set (ℕ → Bool)} (hF : IsUniformLightfacePi0 n F)
    (hG : IsUniformLightfacePi0 n G) : IsUniformLightfacePi0 n (fun a ↦ F a ∪ G a) :=
  (IsUniformLightfaceSigma0.inter hF hG).of_eq fun _ ↦ (Set.compl_union _ _).symm

/-- Uniform lightface $\Pi^0_n$ families are closed under finite intersection. -/
theorem IsUniformLightfacePi0.inter {n : ℕ} {α : Type*} [Primcodable α]
    {F G : α → Set (ℕ → Bool)} (hF : IsUniformLightfacePi0 n F)
    (hG : IsUniformLightfacePi0 n G) : IsUniformLightfacePi0 n (fun a ↦ F a ∩ G a) :=
  (IsUniformLightfaceSigma0.union hF hG).of_eq fun _ ↦ (Set.compl_inter _ _).symm

/-- Lightface $\Sigma^0_n$ classes are closed under finite union. -/
theorem IsLightfaceSigma0.union {n : ℕ} {A B : Set (ℕ → Bool)}
    (hA : IsLightfaceSigma0 n A) (hB : IsLightfaceSigma0 n B) : IsLightfaceSigma0 n (A ∪ B) :=
  IsUniformLightfaceSigma0.union hA hB

/-- Lightface $\Sigma^0_n$ classes are closed under finite intersection. -/
theorem IsLightfaceSigma0.inter {n : ℕ} {A B : Set (ℕ → Bool)}
    (hA : IsLightfaceSigma0 n A) (hB : IsLightfaceSigma0 n B) : IsLightfaceSigma0 n (A ∩ B) :=
  IsUniformLightfaceSigma0.inter hA hB

/-- Lightface $\Pi^0_n$ classes are closed under finite union. -/
theorem IsLightfacePi0.union {n : ℕ} {A B : Set (ℕ → Bool)}
    (hA : IsLightfacePi0 n A) (hB : IsLightfacePi0 n B) : IsLightfacePi0 n (A ∪ B) :=
  IsUniformLightfacePi0.union hA hB

/-- Lightface $\Pi^0_n$ classes are closed under finite intersection. -/
theorem IsLightfacePi0.inter {n : ℕ} {A B : Set (ℕ → Bool)}
    (hA : IsLightfacePi0 n A) (hB : IsLightfacePi0 n B) : IsLightfacePi0 n (A ∩ B) :=
  IsUniformLightfacePi0.inter hA hB

/-- Any arithmetical $\Sigma^0_{n+1}$ parameter predicate `P : α → Prop` induces a uniform
lightface $\Sigma^0_{n+1}$ family of constant Cantor sets `{X | P a}`. -/
theorem isUniformLightfaceSigma0_of_isSigma_empty {n : ℕ} {α : Type*} [Primcodable α]
    {P : α → Prop} (hP : IsSigma ∅ (n + 1) P) :
    IsUniformLightfaceSigma0 (n + 1) (fun a : α ↦ {_X : ℕ → Bool | P a}) := by
  induction n generalizing α P with
  | zero =>
    refine ⟨{p : α × List Bool | P p.1}, (isSigma_one_empty_iff_rePred.mp hP).comp cFst, fun a ↦ ?_⟩
    ext _X; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop]
    exact ⟨fun h ↦ ⟨[], h, by simp⟩, fun ⟨_, h, _⟩ ↦ h⟩
  | succ n ih =>
    obtain ⟨Q, hQ, hEq⟩ := isSigma_succ_iff.mp hP; exact ⟨fun p : α × ℕ ↦ {X : ℕ → Bool | Q p},
      (ih (isPi_not_iff.mp (hQ.of_eq fun _ ↦ not_not.symm))).of_eq fun _ ↦ by ext _X; simp,
      fun a ↦ by ext _X; simp [hEq a]⟩

/-- A lightface $\Pi^0_{n+1}$ class in `ℕ → Bool` is a countable intersection of a uniform
lightface $\Sigma^0_n$ family. -/
theorem isLightfacePi0_succ_iff {n : ℕ} {S : Set (ℕ → Bool)} :
    IsLightfacePi0 (n + 1) S ↔
      ∃ V : ℕ → Set (ℕ → Bool), IsUniformLightfaceSigma0 n V ∧ S = ⋂ k : ℕ, V k := by
  refine ⟨fun hS ↦ ?_, ?_⟩
  · cases n with
    | zero =>
      obtain ⟨W, hW, hEq⟩ := hS; obtain ⟨c, hc⟩ := Nat.Partrec.Code.exists_code.mp hW
      refine ⟨fun k ↦ (codeCyl (α := Unit) c ((), k))ᶜ, isUniformLightfacePi0_zero_iff.mpr
        ((isUniformLightfaceSigma0_zero_codeCyl (α := Unit) c).preimage
          ((Computable.const ()).pair Computable.id)), ?_⟩
      ext X; have h1 := Set.ext_iff.mp (hEq ()) X
      simp only [Set.mem_compl_iff, Set.mem_iUnion, Set.mem_iInter, exists_prop,
        code_mem_iff_exists_evaln hc, codeCyl] at h1 ⊢
      refine ⟨fun hXS k hXk ↦ ?_, fun hall ↦ by_contra fun hnotS ↦ ?_⟩
      · cases hd : decode (α := List Bool) (Nat.unpair k).1 with
        | none => simp [hd] at hXk
        | some σ =>
          rw [hd] at hXk; dsimp only at hXk
          by_cases his : (c.evaln (Nat.unpair k).2 (encode ((), σ))).isSome = true
          · simp only [his, ↓reduceIte] at hXk; exact h1.mpr ⟨σ, ⟨_, his⟩, hXk⟩ hXS
          · simp only [his, Bool.false_eq_true, ↓reduceIte, Set.mem_empty_iff_false] at hXk
      · rcases h1.mp hnotS with ⟨σ, ⟨t, ht⟩, hXσ⟩
        exact hall (Nat.pair (encode σ) t)
          (by simp only [Nat.unpair_pair, encodek, ht, ↓reduceIte]; exact hXσ)
    | succ m =>
      obtain ⟨G, hG, hEq⟩ := hS
      refine ⟨fun k ↦ (G ((), k))ᶜ, hG.preimage ((Computable.const ()).pair Computable.id), ?_⟩
      ext X; have h1 := Set.ext_iff.mp (hEq ()) X; dsimp only at h1
      simp only [Set.mem_compl_iff, Set.mem_iUnion, Set.mem_iInter] at h1 ⊢; tauto
  · rintro ⟨V, hV, rfl⟩; cases n with
    | zero => exact (isUniformLightfaceSigma0_one_of_zero (isUniformLightfacePi0_zero_iff.mpr
        (hV.preimage (cSnd (α := Unit))))).iUnion_nat_one.of_eq fun _ ↦ by ext X; simp
    | succ m => exact ⟨fun p : Unit × ℕ ↦ (V p.2)ᶜ,
        (hV.preimage cSnd).of_eq fun p ↦ (compl_compl (V p.2)).symm, fun _ ↦ by ext X; simp⟩

/-- Uniform lightface $\Pi^0_2$ builder for `∀ n, ∃ m, R ((a, n), prefixWord X m)` with `REPred R`.
-/
theorem isUniformLightfacePi0_two_of_rePred {α : Type*} [Primcodable α]
    {R : (α × ℕ) × List Bool → Prop} (hR : REPred R) : IsUniformLightfacePi0 2
      (fun a : α ↦ {X : ℕ → Bool | ∀ n : ℕ, ∃ m : ℕ, R ((a, n), prefixWord X m)}) :=
  ((isLightfaceSigma0_one_of_rePred hR).iInter_nat).of_eq fun _ ↦ by ext X; simp

/-- Lightface $\Pi^0_2$ builder for `{X | ∀ n, ∃ m, R (n, prefixWord X m)}` with `REPred R`. -/
theorem isLightfacePi0_two_of_rePred {R : ℕ × List Bool → Prop} (hR : REPred R) :
    IsLightfacePi0 2 {X : ℕ → Bool | ∀ n : ℕ, ∃ m : ℕ, R (n, prefixWord X m)} :=
  (isUniformLightfacePi0_two_of_rePred (hR.comp ((cSnd.comp cFst).pair cSnd) :
      REPred (fun q : (Unit × ℕ) × List Bool ↦ R (q.1.2, q.2)))).of_eq fun _ ↦ by ext X; simp

/-- Uniform lightface $\Pi^0_3$ builder for `∀ a, ∃ b, ∀ c, ¬ R (((p, a), b), prefixWord X c)` with
`REPred R`. -/
theorem isUniformLightfacePi0_three_of_rePred {α : Type*} [Primcodable α]
    {R : ((α × ℕ) × ℕ) × List Bool → Prop} (hR : REPred R) : IsUniformLightfacePi0 3
      (fun p : α ↦ {X : ℕ → Bool |
        ∀ a : ℕ, ∃ b : ℕ, ∀ c : ℕ, ¬ R (((p, a), b), prefixWord X c)}) :=
  (((isUniformLightfacePi0_one_of_rePred hR).iUnion_nat).iInter_nat).of_eq fun _ ↦ by ext X; simp

/-- Lightface $\Pi^0_3$ builder for `{X | ∀ a, ∃ b, ∀ c, ¬ R ((a, b), prefixWord X c)}` with
`REPred R`. -/
theorem isLightfacePi0_three_of_rePred {R : (ℕ × ℕ) × List Bool → Prop} (hR : REPred R) :
    IsLightfacePi0 3 {X : ℕ → Bool | ∀ a : ℕ, ∃ b : ℕ, ∀ c : ℕ, ¬ R ((a, b), prefixWord X c)} :=
  (isUniformLightfacePi0_three_of_rePred
    (hR.comp (((cSnd.comp (cFst.comp cFst)).pair (cSnd.comp cFst)).pair cSnd) :
      REPred (fun q : ((Unit × ℕ) × ℕ) × List Bool ↦ R ((q.1.1.2, q.1.2), q.2)))).of_eq
    fun _ ↦ by ext X; simp

/-- Dual lightface $\Pi^0_3$ builder for `{X | ∀ a, ∃ b, ∃ m, R ((a, b), prefixWord X m)}` with
`REPred R`. -/
theorem isLightfacePi0_three_of_rePred_exists {R : (ℕ × ℕ) × List Bool → Prop} (hR : REPred R) :
    IsLightfacePi0 3 {X : ℕ → Bool | ∀ a : ℕ, ∃ b : ℕ, ∃ m : ℕ, R ((a, b), prefixWord X m)} := by
  have hR' : REPred (fun q : ((Unit × ℕ) × ℕ) × List Bool ↦ R ((q.1.1.2, q.1.2), q.2)) :=
    hR.comp (((cSnd.comp (cFst.comp cFst)).pair (cSnd.comp cFst)).pair cSnd)
  refine (((isLightfaceSigma0_one_of_rePred hR').iUnion_nat_one.succ).iInter_nat).of_eq fun _ ↦ ?_
  ext X; simp

end ClosureAndBuilders

end Papers.arxiv_2402_08247
