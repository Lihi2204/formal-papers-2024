module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arthur Azevedo de Amorim, Cheng Zhang,
   Marco Gaboardi, "Kleene algebra with commutativity conditions is undecidable",
   arXiv:2411.15979 (v1), https://arxiv.org/abs/2411.15979v1. Original paper copyright (c) 2024
   Arthur Azevedo de Amorim, Cheng Zhang, and Marco Gaboardi, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by or affiliation with the
   original authors is implied. See README.md.
-/

public import Mathlib.Computability.Primrec.List
public import Papers.arxiv_2411_15979.AntimirovBound
public import Papers.arxiv_2411_15979.TwoCounterMachine

/-!
# Empty-Alphabet Initiality, Regular-Expression Coding, and Binary Prefix Encoding

This module develops three ingredients needed for the binary undecidability and
`\Sigma^0_1`-completeness reductions of `arXiv:2411.15979v1` under standard Lean axioms:

* **Empty-alphabet initiality (`main.tex:332–336`)**: for any empty commutable set `X`,
  `RegLang X ≃ₚₖ Bool` and `FreeKA X ≃ₚₖ Bool`, showing `RegLang (CommSet.discrete PEmpty)` and
  `FreeKA (CommSet.discrete PEmpty)` are initial objects in `KACat` and `StarContKACat` (and not
  in `PreKACat`, witnessed by `KozenPreKA`).
* **Primitive-recursive regular expressions (`RegTok`, `regExprEquivRPN`)**: an exact reverse-Polish
  coding equivalence `RegularExpression α ≃ {l : List (RegTok α) // rpnValid l = true}` giving
  `Primcodable (RegularExpression α)` together with primitive-recursive constructors and syntactic
  substitution `regSubst`.
* **Binary prefix-free encoding (`main.tex:903–915`)**: discrete binary alphabet
  `binaryCommSet := CommSet.discrete Bool`, prefix-free codewords `0^idx 1`, the induced morphisms
  `encodeDoubleHom : FreePreKA _ →ₚₖ FreePreKA binaryCommSet.double`, `encodeDoubleKAHom`, and
  the injective monoid homomorphism `encodeDoubleTraceHom : TraceMonoid _ →* TraceMonoid _`,
  witnessing order reflection `L₁ ≤ L₂ ↔ RegMonoidLang.map encodeDoubleTraceHom L₁ ≤ ... L₂`.

## Main declarations

* `Papers.arxiv_2411_15979.regLangEmptyEquivBool`,
  `Papers.arxiv_2411_15979.freeKAEmptyEquivBool`,
  `Papers.arxiv_2411_15979.regLangEmptyIsInitialKA`,
  `Papers.arxiv_2411_15979.regLangEmptyIsInitialStarContKA`,
  `Papers.arxiv_2411_15979.freeKAEmptyIsInitialKA`: empty-alphabet equivalences and initiality.
* `Papers.arxiv_2411_15979.RegTok`, `Papers.arxiv_2411_15979.regExprEquivRPN`,
  `Papers.arxiv_2411_15979.instPrimcodableRegularExpression`,
  `Papers.arxiv_2411_15979.regSubst`: primitive-recursive coding of `RegularExpression`.
* `Papers.arxiv_2411_15979.binaryCommSet`, `Papers.arxiv_2411_15979.symCode`,
  `Papers.arxiv_2411_15979.encodeDoubleRegExpr`, `Papers.arxiv_2411_15979.encodeDoubleHom`,
  `Papers.arxiv_2411_15979.encodeDoubleKAHom`,
  `Papers.arxiv_2411_15979.encodeDoubleTraceHom`: prefix-free binary alphabet embeddings.

## Source correspondence

* `arXiv:2411.15979v1`, Section 2 (`main.tex:332–336`): empty-alphabet initiality.
* `arXiv:2411.15979v1`, Section 3 (`\label{thm:undecidability}`, `main.tex:903–915`): binary
  prefix-free embedding diagram `𝒯Σ̈_M ↪ 𝒯Σ̈ → ℒΣ̈` and `ℒΣ̈_M ↪ ℒΣ̈`.
-/

public section

namespace Papers.arxiv_2411_15979

open CategoryTheory Encodable
open scoped Computability

universe u v

/-! ### Empty-Alphabet Regular Languages and Initiality (`main.tex:332–336`) -/

section EmptyAlphabet

/-- Over an empty commutable set `X`, every trace in `TraceMonoid X` equals `1`. -/
theorem traceMonoid_eq_one_of_isEmpty {X : CommSet.{u}} (hX : IsEmpty X) (s : TraceMonoid X) :
    s = 1 := by
  by_contra hs1
  obtain ⟨x, _, _⟩ := TraceMonoid.exists_of_mul_of_ne_one hs1
  exact hX.false x

/-- For any empty commutable set `X`, `RegLang X` is isomorphic as a pre-Kleene algebra to `Bool`.
-/
noncomputable def regLangEquivBoolOfIsEmpty {X : CommSet.{u}} (hX : IsEmpty X) :
    RegLang X ≃ₚₖ Bool := by
  classical
  refine
    { toFun := fun L ↦ decide ((1 : TraceMonoid X) ∈ L)
      invFun := fun b ↦ if b then 1 else 0
      left_inv := fun L ↦ ?_
      right_inv := fun b ↦ by cases b <;> simp
      map_mul' := fun A B ↦ ?_
      map_add' := fun A B ↦ ?_
      map_kstar' := fun A ↦ ?_ }
  · by_cases h1 : (1 : TraceMonoid X) ∈ L
    · simp only [h1, decide_true, ↓reduceIte]
      ext s
      rw [traceMonoid_eq_one_of_isEmpty hX s]
      exact ⟨fun _ ↦ h1, fun _ ↦ (RegMonoidLang.mem_one (m := (1 : TraceMonoid X))).mpr rfl⟩
    · simp only [h1, decide_false, Bool.false_eq_true, ↓reduceIte]
      ext s
      rw [traceMonoid_eq_one_of_isEmpty hX s]
      exact ⟨fun h ↦ (RegMonoidLang.notMem_zero (1 : TraceMonoid X) h).elim, fun h ↦ (h1 h).elim⟩
  · have hmul : (1 : TraceMonoid X) ∈ A * B ↔ (1 : TraceMonoid X) ∈ A ∧
        (1 : TraceMonoid X) ∈ B := by
      rw [RegMonoidLang.mem_mul]
      refine ⟨?_, fun ⟨hA, hB⟩ ↦ ⟨1, hA, 1, hB, mul_one 1⟩⟩
      rintro ⟨a, ha, b, hb, _⟩
      rw [traceMonoid_eq_one_of_isEmpty hX a] at ha
      rw [traceMonoid_eq_one_of_isEmpty hX b] at hb
      exact ⟨ha, hb⟩
    change decide ((1 : TraceMonoid X) ∈ A * B) =
      (decide ((1 : TraceMonoid X) ∈ A) && decide ((1 : TraceMonoid X) ∈ B))
    by_cases ha : (1 : TraceMonoid X) ∈ A <;> by_cases hb : (1 : TraceMonoid X) ∈ B <;>
      simp [hmul, ha, hb]
  · change decide ((1 : TraceMonoid X) ∈ A + B) =
      (decide ((1 : TraceMonoid X) ∈ A) || decide ((1 : TraceMonoid X) ∈ B))
    rw [RegMonoidLang.mem_add]
    by_cases ha : (1 : TraceMonoid X) ∈ A <;> by_cases hb : (1 : TraceMonoid X) ∈ B <;>
      simp [ha, hb]
  · have hk : (1 : TraceMonoid X) ∈ A∗ :=
      RegMonoidLang.mem_kstar.mpr ⟨0, RegMonoidLang.mem_one.mpr rfl⟩
    rw [decide_eq_true hk, bool_kstar_apply]

/-- Canonical isomorphism `RegLang (CommSet.discrete PEmpty) ≃ₚₖ Bool` (`main.tex:332–333`). -/
noncomputable def regLangEmptyEquivBool : RegLang (CommSet.discrete PEmpty.{u + 1}) ≃ₚₖ Bool :=
  regLangEquivBoolOfIsEmpty (⟨PEmpty.elim⟩ : IsEmpty (CommSet.discrete PEmpty.{u + 1}))

/-- For an empty commutable set `X`, `FreeKA X` is isomorphic to `Bool`. -/
noncomputable def freeKAEquivBoolOfIsEmpty {X : CommSet.{u}} (hX : IsEmpty X) :
    FreeKA X ≃ₚₖ Bool := by
  let eL := regLangEquivBoolOfIsEmpty hX
  let fwd : FreeKA X →ₚₖ Bool := eL.toPreKleeneHom.comp freeKAToRegLang
  let bwd : Bool →ₚₖ FreeKA X := boolPreKleeneHom (FreeKA X)
  have hfg : bwd.comp fwd = PreKleeneHom.id (FreeKA X) := by
    refine FreeKA.hom_ext fun x ↦ hX.elim x
  have hgf : fwd.comp bwd = PreKleeneHom.id Bool := Subsingleton.elim _ _
  exact PreKleeneEquiv.ofHomInv fwd bwd hfg hgf

/-- Canonical isomorphism `FreeKA (CommSet.discrete PEmpty) ≃ₚₖ Bool`. -/
noncomputable def freeKAEmptyEquivBool : FreeKA (CommSet.discrete PEmpty.{u + 1}) ≃ₚₖ Bool :=
  freeKAEquivBoolOfIsEmpty (⟨PEmpty.elim⟩ : IsEmpty (CommSet.discrete PEmpty.{u + 1}))

/-- Unique pre-Kleene morphism out of `RegLang X` into any Kleene algebra `Y` when `X` is empty.
-/
@[instance_reducible]
noncomputable def regLangEmptyUniqueHom {X : CommSet.{u}} (hX : IsEmpty X)
    (Y : Type v) [KleeneAlgebra Y] : Unique (RegLang X →ₚₖ Y) :=
  let e := regLangEquivBoolOfIsEmpty hX
  { default := (boolPreKleeneHom Y).comp e.toPreKleeneHom
    uniq := fun f ↦ DFunLike.ext f _ fun L ↦ by
      have hsub : f.comp e.symm.toPreKleeneHom = boolPreKleeneHom Y := Subsingleton.elim _ _
      have hval := DFunLike.congr_fun hsub (e L)
      rw [PreKleeneHom.comp_apply, PreKleeneEquiv.toPreKleeneHom_apply,
        PreKleeneEquiv.symm_apply] at hval
      rw [PreKleeneHom.comp_apply, PreKleeneEquiv.toPreKleeneHom_apply]
      exact hval }

/-- `KACat.of (RegLang (CommSet.discrete PEmpty))` is an initial object in `KACat.{u}`
(`main.tex:335–336`). -/
noncomputable def regLangEmptyIsInitialKA :
    Limits.IsInitial (KACat.of (RegLang (CommSet.discrete PEmpty.{u + 1}))) :=
  Limits.IsInitial.ofUniqueHom
    (fun Y ↦ (regLangEmptyUniqueHom (⟨PEmpty.elim⟩ : IsEmpty _) Y).default)
    (fun Y m ↦ (regLangEmptyUniqueHom (⟨PEmpty.elim⟩ : IsEmpty _) Y).uniq m)

/-- `StarContKACat.of (RegLang (CommSet.discrete PEmpty))` is an initial object in
`StarContKACat.{u}` (`main.tex:335–336`). -/
noncomputable def regLangEmptyIsInitialStarContKA :
    Limits.IsInitial (StarContKACat.of (RegLang (CommSet.discrete PEmpty.{u + 1}))) :=
  Limits.IsInitial.ofUniqueHom
    (fun Y ↦ (@regLangEmptyUniqueHom (CommSet.discrete PEmpty.{u + 1})
      (⟨PEmpty.elim⟩ : IsEmpty _) Y
      (@kleeneAlgebraOfIsStarContinuous Y Y.instPreKA Y.instStarCont)).default)
    (fun Y m ↦ (@regLangEmptyUniqueHom (CommSet.discrete PEmpty.{u + 1})
      (⟨PEmpty.elim⟩ : IsEmpty _) Y
      (@kleeneAlgebraOfIsStarContinuous Y Y.instPreKA Y.instStarCont)).uniq m)

/-- `KACat.of (FreeKA (CommSet.discrete PEmpty))` is an initial object in `KACat.{u}`. -/
noncomputable def freeKAEmptyIsInitialKA :
    Limits.IsInitial (KACat.of (FreeKA (CommSet.discrete PEmpty.{u + 1}))) :=
  Limits.IsInitial.ofUniqueHom
    (fun _ ↦ FreeKA.lift ⟨PEmpty.elim, fun {x} ↦ PEmpty.elim x⟩)
    (fun _ _ ↦ FreeKA.hom_ext fun x ↦ PEmpty.elim x)

/-- `RegLang (CommSet.discrete PEmpty)` admits no pre-Kleene morphism into `KozenPreKA`, hence is
not initial in `PreKACat` (refining `main.tex:335–336`). -/
theorem isEmpty_regLangEmpty_to_kozenPreKA :
    IsEmpty (RegLang (CommSet.discrete PEmpty.{u + 1}) →ₚₖ KozenPreKA) :=
  ⟨fun f ↦ isEmpty_bool_to_kozenPreKA.false
    (f.comp (regLangEmptyEquivBool.{u}).symm.toPreKleeneHom)⟩

/-- `PreKACat.of (RegLang (CommSet.discrete PEmpty))` is not initial in `PreKACat.{0}`. -/
theorem isEmpty_isInitial_regLangEmpty_preKACat :
    IsEmpty (Limits.IsInitial (PreKACat.of (RegLang (CommSet.discrete PEmpty.{1})))) :=
  ⟨fun hinit ↦ isEmpty_regLangEmpty_to_kozenPreKA.{0}.false
    (hinit.to (PreKACat.of KozenPreKA))⟩

end EmptyAlphabet

/-! ### Primitive-Recursive Coding of `RegularExpression` via RPN -/

section RegExprPrimcodable

/-- Reverse-Polish token alphabet for regular expressions over `α`. -/
inductive RegTok (α : Type*) : Type _
  /-- Token for `0`. -/
  | zero : RegTok α
  /-- Token for `1`. -/
  | epsilon : RegTok α
  /-- Character token `.char a`. -/
  | char (a : α) : RegTok α
  /-- Binary union token `+`. -/
  | plus : RegTok α
  /-- Binary concatenation token `*`. -/
  | comp : RegTok α
  /-- Unary Kleene-star token `∗`. -/
  | star : RegTok α
  deriving DecidableEq

/-- Equivalence between `RegTok α` and nested sums over `α` and `Unit`. -/
def regTokEquiv (α : Type*) : RegTok α ≃ Unit ⊕ Unit ⊕ α ⊕ Unit ⊕ Unit ⊕ Unit where
  toFun
    | .zero => .inl ()
    | .epsilon => .inr (.inl ())
    | .char a => .inr (.inr (.inl a))
    | .plus => .inr (.inr (.inr (.inl ())))
    | .comp => .inr (.inr (.inr (.inr (.inl ()))))
    | .star => .inr (.inr (.inr (.inr (.inr ()))))
  invFun
    | .inl () => .zero
    | .inr (.inl ()) => .epsilon
    | .inr (.inr (.inl a)) => .char a
    | .inr (.inr (.inr (.inl ()))) => .plus
    | .inr (.inr (.inr (.inr (.inl ())))) => .comp
    | .inr (.inr (.inr (.inr (.inr ())))) => .star
  left_inv t := by cases t <;> rfl
  right_inv v := by
    rcases v with ⟨⟩ | ⟨⟩ | a | ⟨⟩ | ⟨⟩ | ⟨⟩ <;> rfl

/-- Scoped `Primcodable` instance on `RegTok α`. -/
scoped instance instPrimcodableRegTok {α : Type*} [Primcodable α] : Primcodable (RegTok α) :=
  Primcodable.ofEquiv _ (regTokEquiv α)

/-- Encode a `RegularExpression α` into reverse-Polish token list. -/
def RegTok.toRPN {α : Type*} : RegularExpression α → List (RegTok α)
  | 0 => [.zero]
  | 1 => [.epsilon]
  | .char a => [.char a]
  | p + q => RegTok.toRPN p ++ RegTok.toRPN q ++ [.plus]
  | p * q => RegTok.toRPN p ++ RegTok.toRPN q ++ [.comp]
  | .star p => RegTok.toRPN p ++ [.star]

/-- Single stack machine step evaluating a `RegTok α` onto a `RegularExpression α` stack. -/
def RegTok.rpnStep {α : Type*} (st : List (RegularExpression α)) :
    RegTok α → Option (List (RegularExpression α))
  | .zero => some (0 :: st)
  | .epsilon => some (1 :: st)
  | .char a => some (.char a :: st)
  | .plus => match st with | q :: p :: tail => some ((p + q) :: tail) | _ => none
  | .comp => match st with | q :: p :: tail => some ((p * q) :: tail) | _ => none
  | .star => match st with | p :: tail => some (p.star :: tail) | _ => none

/-- Abstract stack-depth transition matching `RegTok.rpnStep` on stack heights. -/
def RegTok.rpnDepthStepSome {α : Type*} (d : ℕ) : RegTok α → Option ℕ
  | .zero => some (d + 1)
  | .epsilon => some (d + 1)
  | .char _ => some (d + 1)
  | .plus => match d with | d' + 2 => some (d' + 1) | _ => none
  | .comp => match d with | d' + 2 => some (d' + 1) | _ => none
  | .star => match d with | d' + 1 => some (d' + 1) | _ => none

/-- Option-lifted depth step on `Option ℕ`. -/
def RegTok.rpnDepthStep {α : Type*} (od : Option ℕ) (t : RegTok α) : Option ℕ :=
  od.bind fun d ↦ RegTok.rpnDepthStepSome d t

/-- Decidable RPN validity check on `List (RegTok α)`. -/
def RegTok.rpnValid {α : Type*} (l : List (RegTok α)) : Bool :=
  decide (l.foldl RegTok.rpnDepthStep (some 0) = some 1)

private def RegTok.stackTokens {α : Type*} (st : List (RegularExpression α)) : List (RegTok α) :=
  st.reverse.flatMap RegTok.toRPN

private theorem foldlM_rpnStep_toRPN {α : Type*} (r : RegularExpression α)
    (st : List (RegularExpression α)) :
    (RegTok.toRPN r).foldlM RegTok.rpnStep st = some (r :: st) := by
  induction r generalizing st with
  | zero => rfl
  | epsilon => rfl
  | char a => rfl
  | plus p q ihp ihq =>
      simp only [RegularExpression.plus_def, RegTok.toRPN, List.foldlM_append, ihp, ihq]
      rfl
  | comp p q ihp ihq =>
      simp only [RegularExpression.comp_def, RegTok.toRPN, List.foldlM_append, ihp, ihq]
      rfl
  | star p ihp =>
      simp only [RegTok.toRPN, List.foldlM_append, ihp]
      rfl

private theorem foldl_rpnDepthStep_none {α : Type*} (l : List (RegTok α)) :
    l.foldl RegTok.rpnDepthStep none = none := by
  induction l with
  | nil => rfl
  | cons t l ih => simpa [List.foldl, RegTok.rpnDepthStep] using ih

private theorem foldl_rpnDepthStep_eq_map_length {α : Type*} (l : List (RegTok α))
    (st : List (RegularExpression α)) :
    l.foldl RegTok.rpnDepthStep (some st.length) =
      (l.foldlM RegTok.rpnStep st).map List.length := by
  induction l generalizing st with
  | nil => rfl
  | cons t l ih =>
      simp only [List.foldl_cons, List.foldlM_cons]
      have hstep : RegTok.rpnDepthStep (some st.length) t =
          (RegTok.rpnStep st t).map List.length := by
        cases t with
        | zero | epsilon | char => rfl
        | plus | comp => rcases st with _ | ⟨q, _ | ⟨p, tail⟩⟩ <;> rfl
        | star => rcases st with _ | ⟨p, tail⟩ <;> rfl
      rw [hstep]
      cases hst : RegTok.rpnStep st t with
      | none => simp [Option.bind_none, foldl_rpnDepthStep_none]
      | some st' => simpa [Option.bind_some] using ih st'

private theorem stackTokens_foldlM_rpnStep {α : Type*} (l : List (RegTok α))
    (st st' : List (RegularExpression α)) (h : l.foldlM RegTok.rpnStep st = some st') :
    RegTok.stackTokens st' = RegTok.stackTokens st ++ l := by
  induction l generalizing st with
  | nil =>
      simp only [List.foldlM_nil, pure, Option.some.injEq] at h
      subst h; simp
  | cons t l ih =>
      simp only [List.foldlM_cons] at h
      cases hst : RegTok.rpnStep st t with
      | none => simp [hst] at h
      | some mid =>
          rw [hst] at h
          change List.foldlM RegTok.rpnStep mid l = some st' at h
          have hstep : RegTok.stackTokens mid = RegTok.stackTokens st ++ [t] := by
            cases t with
            | zero =>
                cases hst
                simp [RegTok.stackTokens, List.reverse_cons, List.flatMap_append, RegTok.toRPN]
            | epsilon =>
                cases hst
                simp [RegTok.stackTokens, List.reverse_cons, List.flatMap_append, RegTok.toRPN]
            | char a =>
                cases hst
                simp [RegTok.stackTokens, List.reverse_cons, List.flatMap_append, RegTok.toRPN]
            | plus =>
                rcases st with _ | ⟨q, _ | ⟨p, tail⟩⟩
                · cases hst
                · cases hst
                · simp only [RegTok.rpnStep, Option.some.injEq] at hst
                  subst hst
                  simp [RegTok.stackTokens, List.reverse_cons, List.flatMap_append, RegTok.toRPN,
                    List.append_assoc]
            | comp =>
                rcases st with _ | ⟨q, _ | ⟨p, tail⟩⟩
                · cases hst
                · cases hst
                · simp only [RegTok.rpnStep, Option.some.injEq] at hst
                  subst hst
                  simp [RegTok.stackTokens, List.reverse_cons, List.flatMap_append, RegTok.toRPN,
                    List.append_assoc]
            | star =>
                rcases st with _ | ⟨p, tail⟩
                · cases hst
                · simp only [RegTok.rpnStep, Option.some.injEq] at hst
                  subst hst
                  simp [RegTok.stackTokens, List.reverse_cons, List.flatMap_append, RegTok.toRPN,
                    List.append_assoc]
          have hrest := ih mid h
          rw [hrest, hstep, List.append_assoc, List.singleton_append]

private def evalRPNValid {α : Type*} (l : List (RegTok α)) (hl : RegTok.rpnValid l = true) :
    RegularExpression α :=
  have hlen : (l.foldlM RegTok.rpnStep []).map List.length = some 1 := by
    simpa [RegTok.rpnValid, decide_eq_true_eq] using
      (foldl_rpnDepthStep_eq_map_length l []).symm.trans (of_decide_eq_true hl)
  match hres : l.foldlM RegTok.rpnStep [] with
  | some [r] => r
  | none => False.elim (by simp [hres] at hlen)
  | some [] => False.elim (by simp [hres] at hlen)
  | some (_ :: _ :: _) => False.elim (by simp [hres] at hlen)

/-- Coding equivalence identifying `RegularExpression α` with RPN-valid `List (RegTok α)`. -/
def regExprEquivRPN (α : Type*) :
    RegularExpression α ≃ {l : List (RegTok α) // RegTok.rpnValid l = true} where
  toFun r :=
    ⟨RegTok.toRPN r, by
      rw [RegTok.rpnValid, decide_eq_true_eq]
      change (RegTok.toRPN r).foldl RegTok.rpnDepthStep
          (some ([] : List (RegularExpression α)).length) = some 1
      rw [foldl_rpnDepthStep_eq_map_length, foldlM_rpnStep_toRPN]
      rfl⟩
  invFun s := evalRPNValid s.1 s.2
  left_inv r := by
    change evalRPNValid (RegTok.toRPN r) _ = r
    unfold evalRPNValid
    split
    next h =>
      have h' := (foldlM_rpnStep_toRPN r []).symm.trans h
      simp only [Option.some.injEq, List.cons.injEq, and_true] at h'
      exact h'.symm
    next h => cases (foldlM_rpnStep_toRPN r []).symm.trans h
    next h => cases (foldlM_rpnStep_toRPN r []).symm.trans h
    next h => cases (foldlM_rpnStep_toRPN r []).symm.trans h
  right_inv s := by
    refine Subtype.ext ?_
    change RegTok.toRPN (evalRPNValid s.1 s.2) = s.1
    unfold evalRPNValid
    split
    next r h =>
      have hst := stackTokens_foldlM_rpnStep s.1 [] [r] h
      simpa [RegTok.stackTokens] using hst
    next h =>
      have hlen : (s.1.foldlM RegTok.rpnStep []).map List.length = some 1 :=
        (foldl_rpnDepthStep_eq_map_length s.1 []).symm.trans (of_decide_eq_true s.2)
      simp [h] at hlen
    next h =>
      have hlen : (s.1.foldlM RegTok.rpnStep []).map List.length = some 1 :=
        (foldl_rpnDepthStep_eq_map_length s.1 []).symm.trans (of_decide_eq_true s.2)
      simp [h] at hlen
    next h =>
      have hlen : (s.1.foldlM RegTok.rpnStep []).map List.length = some 1 :=
        (foldl_rpnDepthStep_eq_map_length s.1 []).symm.trans (of_decide_eq_true s.2)
      simp [h] at hlen

private def RegTok.kindCode {α : Type*} : RegTok α → ℕ
  | .zero | .epsilon | .char _ => 0
  | .plus | .comp => 1
  | .star => 2

private theorem primrec_regTokKindCode {α : Type*} [Primcodable α] :
    Primrec (@RegTok.kindCode α) := by
  have hk4 : Primrec fun x : Unit ⊕ Unit ↦
      Sum.casesOn (motive := fun _ ↦ ℕ) x (fun _ ↦ (1 : ℕ)) (fun _ ↦ (2 : ℕ)) :=
    Primrec.sumCasesOn Primrec.id
      (Primrec₂.mk <| Primrec.const (1 : ℕ))
      (Primrec₂.mk <| Primrec.const (2 : ℕ))
  have hk3 : Primrec fun x : Unit ⊕ Unit ⊕ Unit ↦
      Sum.casesOn (motive := fun _ ↦ ℕ) x (fun _ ↦ (1 : ℕ))
        (fun y ↦ Sum.casesOn (motive := fun _ ↦ ℕ) y (fun _ ↦ 1) (fun _ ↦ 2)) :=
    Primrec.sumCasesOn Primrec.id
      (Primrec₂.mk <| Primrec.const (1 : ℕ))
      (Primrec₂.mk <| hk4.comp Primrec.snd)
  have hk2 : Primrec fun x : α ⊕ Unit ⊕ Unit ⊕ Unit ↦
      Sum.casesOn (motive := fun _ ↦ ℕ) x (fun _ ↦ (0 : ℕ))
        (fun y ↦ Sum.casesOn (motive := fun _ ↦ ℕ) y (fun _ ↦ 1)
          (fun z ↦ Sum.casesOn (motive := fun _ ↦ ℕ) z (fun _ ↦ 1) (fun _ ↦ 2))) :=
    Primrec.sumCasesOn Primrec.id
      (Primrec₂.mk <| Primrec.const (0 : ℕ))
      (Primrec₂.mk <| hk3.comp Primrec.snd)
  have hk1 : Primrec fun x : Unit ⊕ α ⊕ Unit ⊕ Unit ⊕ Unit ↦
      Sum.casesOn (motive := fun _ ↦ ℕ) x (fun _ ↦ (0 : ℕ)) (fun y ↦
        Sum.casesOn (motive := fun _ ↦ ℕ) y (fun _ ↦ 0) (fun z ↦
          Sum.casesOn (motive := fun _ ↦ ℕ) z (fun _ ↦ 1)
            (fun w ↦ Sum.casesOn (motive := fun _ ↦ ℕ) w (fun _ ↦ 1) (fun _ ↦ 2)))) :=
    Primrec.sumCasesOn Primrec.id
      (Primrec₂.mk <| Primrec.const (0 : ℕ))
      (Primrec₂.mk <| hk2.comp Primrec.snd)
  have hk0 : Primrec fun x : Unit ⊕ Unit ⊕ α ⊕ Unit ⊕ Unit ⊕ Unit ↦
      Sum.casesOn (motive := fun _ ↦ ℕ) x (fun _ ↦ (0 : ℕ)) (fun y ↦
        Sum.casesOn (motive := fun _ ↦ ℕ) y (fun _ ↦ 0) (fun y' ↦
          Sum.casesOn (motive := fun _ ↦ ℕ) y' (fun _ ↦ 0) (fun z ↦
            Sum.casesOn (motive := fun _ ↦ ℕ) z (fun _ ↦ 1)
              (fun w ↦ Sum.casesOn (motive := fun _ ↦ ℕ) w (fun _ ↦ 1) (fun _ ↦ 2))))) :=
    Primrec.sumCasesOn Primrec.id
      (Primrec₂.mk <| Primrec.const (0 : ℕ))
      (Primrec₂.mk <| hk1.comp Primrec.snd)
  refine (hk0.comp (Primrec.of_equiv (β := RegTok α))).of_eq fun t ↦ ?_
  cases t <;> rfl

private theorem primrec₂_rpnDepthStep {α : Type*} [Primcodable α] :
    Primrec₂ (@RegTok.rpnDepthStep α) := by
  let hbinFn : ℕ → Option ℕ := fun d ↦
    Nat.casesOn d none (fun d' ↦ Nat.casesOn d' none fun k ↦ some (k + 1))
  let hstarFn : ℕ → Option ℕ := fun d ↦ Nat.casesOn d none fun k ↦ some (k + 1)
  have hplus : Primrec hbinFn :=
    Primrec.nat_casesOn Primrec.id (Primrec.const none)
      (Primrec₂.mk <| Primrec.nat_casesOn Primrec.snd (Primrec.const none)
        (Primrec₂.mk <| Primrec.option_some.comp (Primrec.succ.comp Primrec.snd)))
  have hstar : Primrec hstarFn :=
    Primrec.nat_casesOn Primrec.id (Primrec.const none)
      (Primrec₂.mk <| Primrec.option_some.comp (Primrec.succ.comp Primrec.snd))
  have hsome : Primrec₂ (@RegTok.rpnDepthStepSome α) := by
    have hinner : Primrec₂ fun (p : ℕ × RegTok α) (k : ℕ) ↦
        Nat.casesOn (motive := fun _ ↦ Option ℕ) k (hbinFn p.1) (fun _ ↦ hstarFn p.1) :=
      Primrec₂.mk <| Primrec.nat_casesOn (Primrec.snd : Primrec fun q : (ℕ × RegTok α) × ℕ ↦ q.2)
        (hplus.comp (Primrec.fst.comp Primrec.fst))
        (Primrec₂.mk <| hstar.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)))
    have hkind : Primrec fun p : ℕ × RegTok α ↦
        Nat.casesOn (motive := fun _ ↦ Option ℕ) (RegTok.kindCode p.2) (some (p.1 + 1))
          (fun k ↦ Nat.casesOn (motive := fun _ ↦ Option ℕ) k (hbinFn p.1)
            (fun _ ↦ hstarFn p.1)) :=
      Primrec.nat_casesOn (primrec_regTokKindCode.comp Primrec.snd)
        (Primrec.option_some.comp (Primrec.succ.comp Primrec.fst)) hinner
    refine Primrec₂.mk (hkind.of_eq fun ⟨d, t⟩ ↦ ?_)
    cases t <;> cases d with
    | zero => rfl
    | succ d => cases d <;> rfl
  refine Primrec₂.mk ?_
  have hoptBody : Primrec₂ fun (q : Option ℕ × RegTok α) (d : ℕ) ↦
      RegTok.rpnDepthStepSome d q.2 :=
    Primrec₂.mk <| hsome.comp Primrec.snd (Primrec.snd.comp Primrec.fst)
  have hopt : Primrec fun q : Option ℕ × RegTok α ↦
      Option.casesOn (motive := fun _ ↦ Option ℕ) q.1 none
        (fun d ↦ RegTok.rpnDepthStepSome d q.2) :=
    Primrec.option_casesOn Primrec.fst (Primrec.const none) hoptBody
  refine hopt.of_eq fun ⟨od, t⟩ ↦ ?_
  cases od <;> rfl

theorem primrecPred_rpnValid {α : Type*} [Primcodable α] :
    PrimrecPred fun l : List (RegTok α) ↦ RegTok.rpnValid l = true := by
  have hstep : Primrec₂ fun (_ : List (RegTok α)) (p : Option ℕ × RegTok α) ↦
      RegTok.rpnDepthStep p.1 p.2 :=
    Primrec₂.mk <|
      primrec₂_rpnDepthStep.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)
  have hfold : Primrec fun l : List (RegTok α) ↦ l.foldl RegTok.rpnDepthStep (some 0) :=
    (Primrec.list_foldl Primrec.id (Primrec.const (some 0)) hstep).of_eq fun _ ↦ rfl
  exact (PrimrecRel.comp Primrec.eq hfold (Primrec.const (some 1))).of_eq fun l ↦ by
    simp [RegTok.rpnValid]

/-- Scoped `Primcodable` instance on valid RPN token lists. -/
scoped instance instPrimcodableRPNSub {α : Type*} [Primcodable α] :
    Primcodable {l : List (RegTok α) // RegTok.rpnValid l = true} :=
  Primcodable.subtype primrecPred_rpnValid

/-- Scoped `Primcodable` instance on `RegularExpression α` via RPN coding. -/
scoped instance instPrimcodableRegularExpression {α : Type*} [Primcodable α] :
    Primcodable (RegularExpression α) :=
  Primcodable.ofEquiv _ (regExprEquivRPN α)

private theorem primrec_regExprEquivRPN {α : Type*} [Primcodable α] :
    Primrec fun r : RegularExpression α ↦ (regExprEquivRPN α r).1 :=
  (Primrec.subtype_val (hp := primrecPred_rpnValid)).comp
    (Primrec.of_equiv (β := RegularExpression α))

private theorem primrec_ofRPN {α : Type*} [Primcodable α] {β : Type*} [Primcodable β]
    {f : β → List (RegTok α)} (hf : Primrec f) (hvalid : ∀ b, RegTok.rpnValid (f b) = true) :
    Primrec fun b ↦ (regExprEquivRPN α).symm ⟨f b, hvalid b⟩ :=
  (Primrec.of_equiv_symm (β := RegularExpression α)).comp
    ((Primrec.subtype_val_iff (hp := primrecPred_rpnValid)).mp (hf.of_eq fun _ ↦ rfl))

/-- `RegularExpression.char` is primitive recursive. -/
theorem primrec_regExpr_char {α : Type*} [Primcodable α] :
    Primrec (@RegularExpression.char α) := by
  let f : α → List (RegTok α) := fun a ↦ [RegTok.char a]
  have hf : Primrec f :=
    Primrec.list_cons.comp
      ((Primrec.of_equiv_symm (β := RegTok α)).comp
        (Primrec.sumInr.comp (Primrec.sumInr.comp Primrec.sumInl)))
      (Primrec.const [])
  have hvalid : ∀ a, RegTok.rpnValid (f a) = true := fun a ↦ rfl
  refine (primrec_ofRPN hf hvalid).of_eq fun a ↦ ?_
  change (regExprEquivRPN α).symm (regExprEquivRPN α (.char a)) = .char a
  exact (regExprEquivRPN α).left_inv (.char a)

/-- `RegularExpression.plus` (`· + ·`) is primitive recursive. -/
theorem primrec₂_regExpr_plus {α : Type*} [Primcodable α] :
    Primrec₂ ((· + ·) : RegularExpression α → RegularExpression α → RegularExpression α) := by
  refine Primrec₂.mk ?_
  let g : RegularExpression α × RegularExpression α → List (RegTok α) := fun p ↦
    (regExprEquivRPN α p.1).1 ++ (regExprEquivRPN α p.2).1 ++ [.plus]
  have hg : Primrec g :=
    Primrec.list_append.comp
      (Primrec.list_append.comp
        (primrec_regExprEquivRPN.comp Primrec.fst)
        (primrec_regExprEquivRPN.comp Primrec.snd))
      (Primrec.const [RegTok.plus])
  have hvalid : ∀ p : RegularExpression α × RegularExpression α,
      RegTok.rpnValid (g p) = true := fun ⟨p, q⟩ ↦ (regExprEquivRPN α (p + q)).2
  refine (primrec_ofRPN hg hvalid).of_eq fun ⟨p, q⟩ ↦ ?_
  change (regExprEquivRPN α).symm (regExprEquivRPN α (p + q)) = p + q
  exact (regExprEquivRPN α).left_inv (p + q)

/-- `RegularExpression.comp` (`· * ·`) is primitive recursive. -/
theorem primrec₂_regExpr_comp {α : Type*} [Primcodable α] :
    Primrec₂ ((· * ·) : RegularExpression α → RegularExpression α → RegularExpression α) := by
  refine Primrec₂.mk ?_
  let g : RegularExpression α × RegularExpression α → List (RegTok α) := fun p ↦
    (regExprEquivRPN α p.1).1 ++ (regExprEquivRPN α p.2).1 ++ [.comp]
  have hg : Primrec g :=
    Primrec.list_append.comp
      (Primrec.list_append.comp
        (primrec_regExprEquivRPN.comp Primrec.fst)
        (primrec_regExprEquivRPN.comp Primrec.snd))
      (Primrec.const [RegTok.comp])
  have hvalid : ∀ p : RegularExpression α × RegularExpression α,
      RegTok.rpnValid (g p) = true := fun ⟨p, q⟩ ↦ (regExprEquivRPN α (p * q)).2
  refine (primrec_ofRPN hg hvalid).of_eq fun ⟨p, q⟩ ↦ ?_
  change (regExprEquivRPN α).symm (regExprEquivRPN α (p * q)) = p * q
  exact (regExprEquivRPN α).left_inv (p * q)

/-- `RegularExpression.star` is primitive recursive. -/
theorem primrec_regExpr_star {α : Type*} [Primcodable α] :
    Primrec (@RegularExpression.star α) := by
  let g : RegularExpression α → List (RegTok α) := fun p ↦ (regExprEquivRPN α p).1 ++ [.star]
  have hg : Primrec g :=
    Primrec.list_append.comp primrec_regExprEquivRPN (Primrec.const [RegTok.star])
  have hvalid : ∀ p : RegularExpression α, RegTok.rpnValid (g p) = true :=
    fun p ↦ (regExprEquivRPN α p.star).2
  refine (primrec_ofRPN hg hvalid).of_eq fun p ↦ ?_
  change (regExprEquivRPN α).symm (regExprEquivRPN α p.star) = p.star
  exact (regExprEquivRPN α).left_inv p.star

/-- Syntactic character substitution `α → RegularExpression β` lifted to `RegularExpression α`. -/
def regSubst {α β : Type*} (f : α → RegularExpression β) :
    RegularExpression α → RegularExpression β
  | 0 => 0
  | 1 => 1
  | .char a => f a
  | p + q => regSubst f p + regSubst f q
  | p * q => regSubst f p * regSubst f q
  | .star p => (regSubst f p).star

@[simp] theorem regSubst_zero {α β : Type*} (f : α → RegularExpression β) :
    regSubst f 0 = 0 := by rfl
@[simp] theorem regSubst_one {α β : Type*} (f : α → RegularExpression β) :
    regSubst f 1 = 1 := by rfl
@[simp] theorem regSubst_char {α β : Type*} (f : α → RegularExpression β) (a : α) :
    regSubst f (.char a) = f a := by rfl
@[simp] theorem regSubst_add {α β : Type*} (f : α → RegularExpression β)
    (p q : RegularExpression α) : regSubst f (p + q) = regSubst f p + regSubst f q := by rfl
@[simp] theorem regSubst_mul {α β : Type*} (f : α → RegularExpression β)
    (p q : RegularExpression α) : regSubst f (p * q) = regSubst f p * regSubst f q := by rfl
@[simp] theorem regSubst_star {α β : Type*} (f : α → RegularExpression β)
    (p : RegularExpression α) : regSubst f p.star = (regSubst f p).star := by rfl

private theorem toRPN_regSubst {α β : Type*} (f : α → RegularExpression β)
    (r : RegularExpression α) :
    RegTok.toRPN (regSubst f r) =
      (RegTok.toRPN r).flatMap fun
        | .zero => [.zero]
        | .epsilon => [.epsilon]
        | .char a => RegTok.toRPN (f a)
        | .plus => [.plus]
        | .comp => [.comp]
        | .star => [.star] := by
  induction r with
  | zero | epsilon | char => simp [regSubst, RegTok.toRPN]
  | plus p q ihp ihq =>
      simp only [RegularExpression.plus_def, regSubst_add, RegTok.toRPN, List.flatMap_append,
        ihp, ihq, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  | comp p q ihp ihq =>
      simp only [RegularExpression.comp_def, regSubst_mul, RegTok.toRPN, List.flatMap_append,
        ihp, ihq, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  | star p ihp =>
      simp only [regSubst_star, RegTok.toRPN, List.flatMap_append, ihp, List.flatMap_cons,
        List.flatMap_nil, List.append_nil]

private def flatSum3 {β : Type*} : Unit ⊕ Unit → List (RegTok β)
  | .inl () => [.comp]
  | .inr () => [.star]

private def flatSum2 {β : Type*} : Unit ⊕ Unit ⊕ Unit → List (RegTok β)
  | .inl () => [.plus]
  | .inr v => flatSum3 v

private def flatSum1 {γ α β : Type*} (f : γ → α → RegularExpression β) (c : γ) :
    α ⊕ Unit ⊕ Unit ⊕ Unit → List (RegTok β)
  | .inl a => RegTok.toRPN (f c a)
  | .inr v => flatSum2 v

private def flatSum0 {γ α β : Type*} (f : γ → α → RegularExpression β) (c : γ) :
    Unit ⊕ α ⊕ Unit ⊕ Unit ⊕ Unit → List (RegTok β)
  | .inl () => [.epsilon]
  | .inr v => flatSum1 f c v

private theorem primrec_regTok_flatStep {γ α β : Type*} [Primcodable γ] [Primcodable α]
    [Primcodable β] {f : γ → α → RegularExpression β} (hf : Primrec₂ f) :
    Primrec₂ fun (c : γ) (t : RegTok α) ↦
      (match t with
      | .zero => [.zero]
      | .epsilon => [.epsilon]
      | .char a => RegTok.toRPN (f c a)
      | .plus => [.plus]
      | .comp => [.comp]
      | .star => [.star] : List (RegTok β)) := by
  refine Primrec₂.mk ?_
  have hrpn : Primrec fun q : γ × α ↦ RegTok.toRPN (f q.1 q.2) :=
    (primrec_regExprEquivRPN.comp (hf.comp Primrec.fst Primrec.snd)).of_eq fun _ ↦ rfl
  have h3a : Primrec₂ fun (_ : Unit ⊕ Unit) (_ : Unit) ↦ ([RegTok.comp] : List (RegTok β)) :=
    Primrec₂.mk <| Primrec.const (α := (Unit ⊕ Unit) × Unit) [RegTok.comp]
  have h3b : Primrec₂ fun (_ : Unit ⊕ Unit) (_ : Unit) ↦ ([RegTok.star] : List (RegTok β)) :=
    Primrec₂.mk <| Primrec.const (α := (Unit ⊕ Unit) × Unit) [RegTok.star]
  have h3 : Primrec (@flatSum3 β) :=
    (Primrec.sumCasesOn Primrec.id h3a h3b).of_eq fun v ↦ by
      rcases v with ⟨⟩ | ⟨⟩ <;> rfl
  have h2a : Primrec₂ fun (_ : Unit ⊕ Unit ⊕ Unit) (_ : Unit) ↦
      ([RegTok.plus] : List (RegTok β)) :=
    Primrec₂.mk <| Primrec.const (α := (Unit ⊕ Unit ⊕ Unit) × Unit) [RegTok.plus]
  have h2b : Primrec₂ fun (_ : Unit ⊕ Unit ⊕ Unit) (v : Unit ⊕ Unit) ↦ flatSum3 (β := β) v :=
    Primrec₂.mk <| h3.comp Primrec.snd
  have h2 : Primrec (@flatSum2 β) :=
    (Primrec.sumCasesOn Primrec.id h2a h2b).of_eq fun v ↦ by
      rcases v with ⟨⟩ | v <;> rfl
  have h1a : Primrec₂ fun (q : γ × (α ⊕ Unit ⊕ Unit ⊕ Unit)) (a : α) ↦
      RegTok.toRPN (f q.1 a) :=
    Primrec₂.mk <| hrpn.comp ((Primrec.fst.comp Primrec.fst).pair Primrec.snd)
  have h1b : Primrec₂ fun (_ : γ × (α ⊕ Unit ⊕ Unit ⊕ Unit)) (v : Unit ⊕ Unit ⊕ Unit) ↦
      flatSum2 (β := β) v :=
    Primrec₂.mk <| h2.comp Primrec.snd
  have h1 : Primrec fun q : γ × (α ⊕ Unit ⊕ Unit ⊕ Unit) ↦ flatSum1 f q.1 q.2 :=
    (Primrec.sumCasesOn Primrec.snd h1a h1b).of_eq fun ⟨c, v⟩ ↦ by cases v <;> rfl
  have h0a : Primrec₂ fun (_ : γ × (Unit ⊕ α ⊕ Unit ⊕ Unit ⊕ Unit)) (_ : Unit) ↦
      ([RegTok.epsilon] : List (RegTok β)) :=
    Primrec₂.mk <| Primrec.const (α := (γ × (Unit ⊕ α ⊕ Unit ⊕ Unit ⊕ Unit)) × Unit)
      [RegTok.epsilon]
  have h0b : Primrec₂ fun (q : γ × (Unit ⊕ α ⊕ Unit ⊕ Unit ⊕ Unit))
      (v : α ⊕ Unit ⊕ Unit ⊕ Unit) ↦ flatSum1 f q.1 v :=
    Primrec₂.mk <| h1.comp ((Primrec.fst.comp Primrec.fst).pair Primrec.snd)
  have h0 : Primrec fun q : γ × (Unit ⊕ α ⊕ Unit ⊕ Unit ⊕ Unit) ↦ flatSum0 f q.1 q.2 :=
    (Primrec.sumCasesOn Primrec.snd h0a h0b).of_eq fun ⟨c, v⟩ ↦ by rcases v with ⟨⟩ | v <;> rfl
  have halla : Primrec₂ fun (_ : γ × RegTok α) (_ : Unit) ↦
      ([RegTok.zero] : List (RegTok β)) :=
    Primrec₂.mk <| Primrec.const (α := (γ × RegTok α) × Unit) [RegTok.zero]
  have hallb : Primrec₂ fun (q : γ × RegTok α) (v : Unit ⊕ α ⊕ Unit ⊕ Unit ⊕ Unit) ↦
      flatSum0 f q.1 v :=
    Primrec₂.mk <| h0.comp ((Primrec.fst.comp Primrec.fst).pair Primrec.snd)
  have hall := Primrec.sumCasesOn
    ((Primrec.of_equiv (β := RegTok α)).comp (Primrec.snd : Primrec fun q : γ × RegTok α ↦ q.2))
    halla hallb
  refine hall.of_eq fun ⟨c, t⟩ ↦ ?_
  cases t <;> rfl

/-- Syntactic substitution `regSubst` preserves primitive recursiveness. -/
theorem primrec_regSubst {γ α β : Type*} [Primcodable γ] [Primcodable α] [Primcodable β]
    {f : γ → α → RegularExpression β} (hf : Primrec₂ f) :
    Primrec₂ fun (c : γ) (r : RegularExpression α) ↦ regSubst (f c) r := by
  refine Primrec₂.mk ?_
  have hflat : Primrec fun p : γ × RegularExpression α ↦
      RegTok.toRPN (regSubst (f p.1) p.2) :=
    (Primrec.list_flatMap (primrec_regExprEquivRPN.comp Primrec.snd)
      ((primrec_regTok_flatStep hf).comp (Primrec.fst.comp Primrec.fst) Primrec.snd).to₂).of_eq
      fun p ↦ (toRPN_regSubst (f p.1) p.2).symm
  refine (primrec_ofRPN hflat (fun p ↦ (regExprEquivRPN β (regSubst (f p.1) p.2)).2)).of_eq
    fun p ↦ ?_
  change (regExprEquivRPN β).symm (regExprEquivRPN β (regSubst (f p.1) p.2)) = _
  exact (regExprEquivRPN β).left_inv _

/-- `sumRegExpr` is primitive recursive. -/
theorem primrec_sumRegExpr {α : Type*} [Primcodable α] : Primrec (@sumRegExpr α) := by
  have hfold : Primrec fun l : List (RegularExpression α) ↦ l.foldr (· + ·) 0 :=
    Primrec.list_foldr Primrec.id (Primrec.const 0)
      (primrec₂_regExpr_plus.comp (Primrec.fst.comp Primrec.snd)
        (Primrec.snd.comp Primrec.snd)).to₂
  refine hfold.of_eq fun l ↦ ?_
  induction l with
  | nil => exact sumRegExpr_nil.symm
  | cons r rs ih => simp only [List.foldr_cons, ih, sumRegExpr_cons]

end RegExprPrimcodable

/-! ### Prefix-Free Binary Alphabet Encoding (`main.tex:903–915`) -/

section BinaryEncoding

/-- Discrete binary commutable set `Σ := {false, true}` (`{0, 1}`). -/
abbrev binaryCommSet : CommSet.{0} := CommSet.discrete Bool

/-- Prefix-free regular expression `0^idx 1` (`false^idx * true`) over `Bool`. -/
def encodeNatRegExpr : ℕ → RegularExpression Bool
  | 0 => .char true
  | idx + 1 => .char false * encodeNatRegExpr idx

theorem encodeNatRegExpr_zero : encodeNatRegExpr 0 = .char true := by rfl

theorem encodeNatRegExpr_succ (idx : ℕ) :
    encodeNatRegExpr (idx + 1) = .char false * encodeNatRegExpr idx := by rfl

/-- `encodeNatRegExpr` is primitive recursive. -/
theorem primrec_encodeNatRegExpr : Primrec encodeNatRegExpr := by
  have hiter : Primrec fun idx : ℕ ↦
      ((fun acc : RegularExpression Bool ↦ (.char false : RegularExpression Bool) * acc)^[idx])
        (.char true) :=
    Primrec.nat_iterate Primrec.id (Primrec.const (.char true : RegularExpression Bool))
      (primrec₂_regExpr_comp.comp
        (Primrec.const (.char false : RegularExpression Bool)) Primrec.snd).to₂
  refine hiter.of_eq fun idx ↦ ?_
  induction idx with
  | zero => rfl
  | succ idx ih => rw [Function.iterate_succ_apply', encodeNatRegExpr_succ, ih]

/-- Trace `0^idx 1` (`of false ^ idx * of true`) in `TraceMonoid binaryCommSet`. -/
def encodeNatTrace (idx : ℕ) : TraceMonoid binaryCommSet :=
  (TraceMonoid.of (X := binaryCommSet) false) ^ idx * TraceMonoid.of (X := binaryCommSet) true

@[simp] theorem mk_encodeNatRegExpr (idx : ℕ) :
    FreePreKA.mk (X := binaryCommSet) (encodeNatRegExpr idx) =
      FreePreKA.ofS (X := binaryCommSet) (encodeNatTrace idx) := by
  induction idx with
  | zero =>
      rw [encodeNatRegExpr_zero, encodeNatTrace, pow_zero, one_mul]
      exact (FreePreKA.mk_char (X := binaryCommSet) true).trans
        (FreePreKA.ofS_of (X := binaryCommSet) true).symm
  | succ idx ih =>
      rw [encodeNatRegExpr_succ, encodeNatTrace, pow_succ', mul_assoc]
      refine (FreePreKA.mk_mul (X := binaryCommSet) _ _).trans ?_
      refine (congrArg₂ (· * ·) (FreePreKA.mk_char (X := binaryCommSet) false) ih).trans ?_
      rw [← FreePreKA.ofS_of (X := binaryCommSet) false, ← map_mul]
      rfl

/-- Transport a `MachineSym` along a state map `f : Q → Q'`. -/
def MachineSym.map {Q Q' : Type*} (f : Q → Q') : MachineSym Q → MachineSym Q'
  | .state q => .state (f q)
  | .symA => .symA
  | .symB => .symB
  | .haltSym x => .haltSym x

@[simp] theorem MachineSym.map_state {Q Q' : Type*} (f : Q → Q') (q : Q) :
    (MachineSym.state q).map f = .state (f q) := by rfl

@[simp] theorem MachineSym.map_symA {Q Q' : Type*} (f : Q → Q') :
    (MachineSym.symA : MachineSym Q).map f = .symA := by rfl

@[simp] theorem MachineSym.map_symB {Q Q' : Type*} (f : Q → Q') :
    (MachineSym.symB : MachineSym Q).map f = .symB := by rfl

@[simp] theorem MachineSym.map_haltSym {Q Q' : Type*} (f : Q → Q') (x : Bool) :
    (MachineSym.haltSym x : MachineSym Q).map f = .haltSym x := by rfl

/-- Canonical injective integer coding of `MachineSym ℕ`. -/
def symCodeNat : MachineSym ℕ → ℕ
  | .symA => 0
  | .symB => 1
  | .haltSym false => 2
  | .haltSym true => 3
  | .state q => q + 4

/-- `symCodeNat` is injective. -/
theorem symCodeNat_injective : Function.Injective symCodeNat := by
  intro s₁ s₂ h
  cases s₁ with
  | state q₁ =>
      cases s₂ with
      | state q₂ =>
          simp only [symCodeNat, Nat.add_right_cancel_iff] at h
          rw [h]
      | symA | symB => simp [symCodeNat] at h
      | haltSym x => cases x <;> simp [symCodeNat] at h
  | symA =>
      cases s₂ with
      | symA => rfl
      | state | symB => simp [symCodeNat] at h
      | haltSym x => cases x <;> simp [symCodeNat] at h
  | symB =>
      cases s₂ with
      | symB => rfl
      | state | symA => simp [symCodeNat] at h
      | haltSym x => cases x <;> simp [symCodeNat] at h
  | haltSym x₁ =>
      cases x₁ <;> cases s₂ with
      | haltSym x₂ =>
          cases x₂ <;> first | rfl | simp [symCodeNat] at h
      | state | symA | symB => simp [symCodeNat] at h

/-- Canonical injective coding `MachineSym (Fin (k + 1)) → ℕ`. -/
def symCode {k : ℕ} (s : MachineSym (Fin (k + 1))) : ℕ :=
  symCodeNat (s.map Fin.val)

/-- `symCode` is injective for every `k`. -/
theorem symCode_injective {k : ℕ} : Function.Injective (symCode (k := k)) := by
  intro s₁ s₂ h
  have hm : s₁.map Fin.val = s₂.map Fin.val := symCodeNat_injective h
  cases s₁ with
  | state q₁ =>
      cases s₂ with
      | state q₂ =>
          simp only [MachineSym.map_state, MachineSym.state.injEq] at hm
          rw [Fin.ext hm]
      | symA | symB | haltSym => simp at hm
  | symA =>
      cases s₂ with
      | symA => rfl
      | state | symB | haltSym => simp at hm
  | symB =>
      cases s₂ with
      | symB => rfl
      | state | symA | haltSym => simp at hm
  | haltSym x₁ =>
      cases s₂ with
      | haltSym x₂ =>
          simp only [MachineSym.map_haltSym, MachineSym.haltSym.injEq] at hm
          rw [hm]
      | state | symA | symB => simp at hm

/-- Encode a symbol of `(machineCommSet (Fin (k + 1))).double` as a `RegularExpression` over
`binaryCommSet.double`. -/
def encodeDoubleSymExpr {k : ℕ} :
    (machineCommSet (Fin (k + 1))).double.carrier →
      RegularExpression binaryCommSet.double.carrier
  | .inl s => (encodeNatRegExpr (symCode s)).map Sum.inl
  | .inr s => (encodeNatRegExpr (symCode s)).map Sum.inr

/-- Syntactic translation of `RegularExpression (machineCommSet (Fin (k + 1))).double` into
`RegularExpression binaryCommSet.double`. -/
def encodeDoubleRegExpr {k : ℕ} :
    RegularExpression (machineCommSet (Fin (k + 1))).double.carrier →
      RegularExpression binaryCommSet.double.carrier :=
  regSubst encodeDoubleSymExpr

/-- Generator map `MachineSym (Fin (k + 1)) → TraceMonoid binaryCommSet` sending `s ↦ 0^{code(s)}1`.
-/
def encodeSymCommHom {k : ℕ} :
    CommHom (machineCommSet (Fin (k + 1))) (monoidToCommSet (TraceMonoid binaryCommSet)) where
  toFun s := encodeNatTrace (symCode s)
  map_comm' {x y} h := by
    have hxy : x = y := CommSet.discrete_comm_iff.mp h
    subst hxy
    exact (monoidToCommSet _).comm_refl _

/-- Trace monoid homomorphism `TraceMonoid (machineCommSet (Fin (k + 1))) →* TraceMonoid
binaryCommSet`. -/
def encodeSymTraceHom {k : ℕ} :
    TraceMonoid (machineCommSet (Fin (k + 1))) →* TraceMonoid binaryCommSet :=
  TraceMonoid.lift encodeSymCommHom

@[simp] theorem encodeSymTraceHom_of {k : ℕ} (s : MachineSym (Fin (k + 1))) :
    encodeSymTraceHom (TraceMonoid.of (X := machineCommSet (Fin (k + 1))) s) =
      encodeNatTrace (symCode s) :=
  TraceMonoid.lift_of encodeSymCommHom s

private def splitBinaryCodeword : List Bool → Option (ℕ × List Bool)
  | [] => none
  | true :: rest => some (0, rest)
  | false :: rest => (splitBinaryCodeword rest).map fun p ↦ (p.1 + 1, p.2)

private theorem splitBinaryCodeword_code (idx : ℕ) (ys : List Bool) :
    splitBinaryCodeword (List.replicate idx false ++ true :: ys) = some (idx, ys) := by
  induction idx with
  | zero => rfl
  | succ idx ih =>
      simp only [List.replicate_succ, List.cons_append, splitBinaryCodeword, ih, Option.map_some]

private def codeNatListToBoolList : List ℕ → List Bool
  | [] => []
  | idx :: rest => List.replicate idx false ++ true :: codeNatListToBoolList rest

private theorem codeNatListToBoolList_injective : Function.Injective codeNatListToBoolList := by
  intro l₁
  induction l₁ with
  | nil =>
      intro l₂ h
      cases l₂ with
      | nil => rfl
      | cons b _ =>
          have hn := congrArg List.length h
          simp [codeNatListToBoolList] at hn
  | cons a l₁ ih =>
      intro l₂ h
      cases l₂ with
      | nil =>
          have hn := congrArg List.length h
          simp [codeNatListToBoolList] at hn
      | cons b l₂ =>
          have hs := congrArg splitBinaryCodeword h
          simp only [codeNatListToBoolList, splitBinaryCodeword_code, Option.some.injEq,
            Prod.mk.injEq] at hs
          rcases hs with ⟨hab, htl⟩
          subst hab
          congr 1
          exact ih htl

private def discreteToFree {X : CommSet.{u}} (hX : X.IsDiscrete) :
    TraceMonoid X →* FreeMonoid X.carrier :=
  TraceMonoid.lift ⟨FreeMonoid.of, fun {x y} hxy ↦ by
    have heq : x = y := (CommSet.isDiscrete_iff.mp hX x y).mp hxy
    subst heq
    exact (monoidToCommSet _).comm_refl _⟩

private theorem discreteToFree_of {X : CommSet.{u}} (hX : X.IsDiscrete) (x : X.carrier) :
    discreteToFree hX (TraceMonoid.of x) = FreeMonoid.of x :=
  TraceMonoid.lift_of _ x

private theorem discreteToFree_injective {X : CommSet.{u}} (hX : X.IsDiscrete) :
    Function.Injective (discreteToFree hX) := by
  let g : FreeMonoid X.carrier →* TraceMonoid X := FreeMonoid.lift TraceMonoid.of
  have hinv : g.comp (discreteToFree hX) = MonoidHom.id (TraceMonoid X) := by
    refine TraceMonoid.hom_ext fun x ↦ ?_
    rw [MonoidHom.comp_apply, discreteToFree_of hX x]
    exact FreeMonoid.lift_eval_of TraceMonoid.of x
  intro s₁ s₂ hs
  have h1 := DFunLike.congr_fun hinv s₁
  have h2 := DFunLike.congr_fun hinv s₂
  rw [MonoidHom.comp_apply, MonoidHom.id_apply] at h1 h2
  rw [← h1, ← h2, hs]

private theorem discreteToFree_encodeNatTrace (idx : ℕ) :
    FreeMonoid.toList
        (discreteToFree (CommSet.isDiscrete_discrete Bool) (encodeNatTrace idx)) =
      List.replicate idx false ++ [true] := by
  let e := discreteToFree (CommSet.isDiscrete_discrete Bool)
  have hof : ∀ b : Bool, e (TraceMonoid.of (X := binaryCommSet) b) = FreeMonoid.of b :=
    fun b ↦ discreteToFree_of (CommSet.isDiscrete_discrete Bool) b
  rw [encodeNatTrace, map_mul, map_pow, FreeMonoid.toList_mul, hof true, FreeMonoid.toList_of]
  congr 1
  induction idx with
  | zero =>
      rw [pow_zero]
      exact FreeMonoid.toList_one
  | succ idx ih =>
      rw [pow_succ, FreeMonoid.toList_mul, ih, hof false, FreeMonoid.toList_of,
        List.replicate_succ']
      rfl

private theorem discreteToFree_encodeSymTraceHom_list {k : ℕ}
    (s : TraceMonoid (machineCommSet (Fin (k + 1)))) :
    FreeMonoid.toList
        (discreteToFree (CommSet.isDiscrete_discrete Bool) (encodeSymTraceHom s)) =
      codeNatListToBoolList
        ((FreeMonoid.toList
            (discreteToFree (machineCommSet_isDiscrete (Fin (k + 1))) s)).map
          symCode) := by
  induction s using TraceMonoid.induction_on with | h w =>
  induction w using FreeMonoid.inductionOn' with
  | one =>
      rw [map_one, map_one, map_one, map_one, FreeMonoid.toList_one, FreeMonoid.toList_one]
      rfl
  | of_mul x w ih =>
      have hx : encodeSymTraceHom (TraceMonoid.of x) = encodeNatTrace (symCode x) :=
        encodeSymTraceHom_of x
      rw [map_mul, TraceMonoid.mk_of, map_mul encodeSymTraceHom, hx,
        map_mul (discreteToFree (CommSet.isDiscrete_discrete Bool)),
        FreeMonoid.toList_mul, discreteToFree_encodeNatTrace, ih]
      rw [map_mul, discreteToFree_of (machineCommSet_isDiscrete (Fin (k + 1))) x,
        FreeMonoid.toList_mul, FreeMonoid.toList_of, List.singleton_append]
      let rest := (FreeMonoid.toList (discreteToFree (machineCommSet_isDiscrete (Fin (k + 1)))
        (TraceMonoid.mk (machineCommSet (Fin (k + 1))) w))).map symCode
      change List.replicate (symCode x) false ++ [true] ++ codeNatListToBoolList rest =
        codeNatListToBoolList (symCode x :: rest)
      rw [codeNatListToBoolList, List.append_assoc, List.singleton_append]

/-- `encodeSymTraceHom` is injective (`main.tex:903–905`). -/
theorem encodeSymTraceHom_injective {k : ℕ} :
    Function.Injective (encodeSymTraceHom (k := k)) := by
  intro s₁ s₂ hs
  have hl := congrArg (fun t ↦ FreeMonoid.toList
    (discreteToFree (CommSet.isDiscrete_discrete Bool) t)) hs
  rw [discreteToFree_encodeSymTraceHom_list, discreteToFree_encodeSymTraceHom_list] at hl
  have hm := codeNatListToBoolList_injective hl
  have hmap := List.map_injective_iff.mpr (symCode_injective (k := k)) hm
  refine discreteToFree_injective (machineCommSet_isDiscrete (Fin (k + 1))) ?_
  rw [← FreeMonoid.ofList_toList (discreteToFree _ s₁),
    ← FreeMonoid.ofList_toList (discreteToFree _ s₂), hmap]

/-- Generator map embedding `(machineCommSet (Fin (k + 1))).double` into
`TraceMonoid binaryCommSet.double`. -/
def encodeDoubleTraceCommHom {k : ℕ} :
    CommHom (machineCommSet (Fin (k + 1))).double
      (monoidToCommSet (TraceMonoid binaryCommSet.double)) where
  toFun
    | .inl s => inlS (encodeNatTrace (symCode s))
    | .inr s => inrS (encodeNatTrace (symCode s))
  map_comm' {a b} h := by
    cases a with
    | inl sa =>
        cases b with
        | inl sb =>
            have hxy : sa = sb := CommSet.discrete_comm_iff.mp (CommSet.oplus_comm_inl_inl.mp h)
            subst hxy; exact (monoidToCommSet _).comm_refl _
        | inr sb => exact monoidToCommSet_comm_iff.mpr (inlS_mul_inrS_comm _ _)
    | inr sa =>
        cases b with
        | inl sb => exact monoidToCommSet_comm_iff.mpr (inlS_mul_inrS_comm _ _).symm
        | inr sb =>
            have hxy : sa = sb := CommSet.discrete_comm_iff.mp (CommSet.oplus_comm_inr_inr.mp h)
            subst hxy; exact (monoidToCommSet _).comm_refl _

/-- Injective trace-monoid homomorphism
`TraceMonoid (machineCommSet (Fin (k + 1))).double →* TraceMonoid binaryCommSet.double`. -/
def encodeDoubleTraceHom {k : ℕ} :
    TraceMonoid (machineCommSet (Fin (k + 1))).double →* TraceMonoid binaryCommSet.double :=
  TraceMonoid.lift encodeDoubleTraceCommHom

@[simp] theorem encodeDoubleTraceHom_inlS {k : ℕ}
    (s : TraceMonoid (machineCommSet (Fin (k + 1)))) :
    encodeDoubleTraceHom (inlS s) = inlS (encodeSymTraceHom s) := by
  have h : (encodeDoubleTraceHom (k := k)).comp inlS = inlS.comp encodeSymTraceHom := by
    ext x
    rw [MonoidHom.comp_apply, MonoidHom.comp_apply, inlS_of, encodeDoubleTraceHom,
      TraceMonoid.lift_of encodeDoubleTraceCommHom (.inl x),
      encodeSymTraceHom, TraceMonoid.lift_of encodeSymCommHom x]
    rfl
  exact DFunLike.congr_fun h s

@[simp] theorem encodeDoubleTraceHom_inrS {k : ℕ}
    (s : TraceMonoid (machineCommSet (Fin (k + 1)))) :
    encodeDoubleTraceHom (inrS s) = inrS (encodeSymTraceHom s) := by
  have h : (encodeDoubleTraceHom (k := k)).comp inrS = inrS.comp encodeSymTraceHom := by
    ext x
    rw [MonoidHom.comp_apply, MonoidHom.comp_apply, inrS_of, encodeDoubleTraceHom,
      TraceMonoid.lift_of encodeDoubleTraceCommHom (.inr x),
      encodeSymTraceHom, TraceMonoid.lift_of encodeSymCommHom x]
    rfl
  exact DFunLike.congr_fun h s

/-- `encodeDoubleTraceHom` is injective (`main.tex:908`). -/
theorem encodeDoubleTraceHom_injective {k : ℕ} :
    Function.Injective (encodeDoubleTraceHom (k := k)) := by
  intro t₁ t₂ ht
  have hL : projLeftS (encodeDoubleTraceHom t₁) = projLeftS (encodeDoubleTraceHom t₂) :=
    congrArg projLeftS ht
  have hR : projRightS (encodeDoubleTraceHom t₁) = projRightS (encodeDoubleTraceHom t₂) :=
    congrArg projRightS ht
  have hprojL (t : TraceMonoid (machineCommSet (Fin (k + 1))).double) :
      projLeftS (encodeDoubleTraceHom t) = encodeSymTraceHom (projLeftS t) := by
    conv_lhs => rw [← inlS_projLeftS_mul_inrS_projRightS t]
    rw [map_mul, encodeDoubleTraceHom_inlS, encodeDoubleTraceHom_inrS, map_mul, projLeftS_inlS,
      projLeftS_inrS, mul_one]
  have hprojR (t : TraceMonoid (machineCommSet (Fin (k + 1))).double) :
      projRightS (encodeDoubleTraceHom t) = encodeSymTraceHom (projRightS t) := by
    conv_lhs => rw [← inlS_projLeftS_mul_inrS_projRightS t]
    rw [map_mul, encodeDoubleTraceHom_inlS, encodeDoubleTraceHom_inrS, map_mul, projRightS_inlS,
      projRightS_inrS, one_mul]
  rw [hprojL, hprojL] at hL
  rw [hprojR, hprojR] at hR
  have htl := encodeSymTraceHom_injective hL
  have htr := encodeSymTraceHom_injective hR
  rw [← inlS_projLeftS_mul_inrS_projRightS t₁, ← inlS_projLeftS_mul_inrS_projRightS t₂, htl, htr]

/-- Language pushforward `RegMonoidLang.map encodeDoubleTraceHom` reflects order (`main.tex:908`).
-/
theorem regMonoidLang_map_encodeDoubleTraceHom_le_iff {k : ℕ}
    {L₁ L₂ : RegLang (machineCommSet (Fin (k + 1))).double} :
    RegMonoidLang.map encodeDoubleTraceHom L₁ ≤ RegMonoidLang.map encodeDoubleTraceHom L₂ ↔
      L₁ ≤ L₂ := by
  constructor
  · intro hle
    rw [RegMonoidLang.le_iff_subset] at hle ⊢
    intro s hs
    have him : encodeDoubleTraceHom s ∈ (RegMonoidLang.map encodeDoubleTraceHom L₁ : Set _) :=
      ⟨s, hs, rfl⟩
    obtain ⟨t, ht, hteq⟩ := hle him
    exact encodeDoubleTraceHom_injective hteq ▸ ht
  · intro hle
    exact (RegMonoidLang.map encodeDoubleTraceHom).mono hle

/-- Language pushforward `RegMonoidLang.map encodeDoubleTraceHom` is injective. -/
theorem regMonoidLang_map_encodeDoubleTraceHom_injective {k : ℕ} :
    Function.Injective (RegMonoidLang.map (encodeDoubleTraceHom (k := k))) := by
  intro L₁ L₂ h
  exact le_antisymm
    (regMonoidLang_map_encodeDoubleTraceHom_le_iff.mp h.le)
    (regMonoidLang_map_encodeDoubleTraceHom_le_iff.mp h.symm.le)

/-- Generator map embedding `(machineCommSet (Fin (k + 1))).double` into
`FreePreKA binaryCommSet.double`. -/
def encodeDoublePreKACommHom {k : ℕ} :
    CommHom (machineCommSet (Fin (k + 1))).double
      (monoidToCommSet (FreePreKA binaryCommSet.double)) where
  toFun
    | .inl s => inlT (FreePreKA.ofS (encodeNatTrace (symCode s)))
    | .inr s => inrT (FreePreKA.ofS (encodeNatTrace (symCode s)))
  map_comm' {a b} h := by
    cases a with
    | inl sa =>
        cases b with
        | inl sb =>
            have hxy : sa = sb := CommSet.discrete_comm_iff.mp (CommSet.oplus_comm_inl_inl.mp h)
            subst hxy; exact (monoidToCommSet _).comm_refl _
        | inr sb => exact monoidToCommSet_comm_iff.mpr (inlT_ofS_mul_inrT_ofS_comm _ _)
    | inr sa =>
        cases b with
        | inl sb => exact monoidToCommSet_comm_iff.mpr (inlT_ofS_mul_inrT_ofS_comm _ _).symm
        | inr sb =>
            have hxy : sa = sb := CommSet.discrete_comm_iff.mp (CommSet.oplus_comm_inr_inr.mp h)
            subst hxy; exact (monoidToCommSet _).comm_refl _

/-- Pre-Kleene algebra embedding
`FreePreKA (machineCommSet (Fin (k + 1))).double →ₚₖ FreePreKA binaryCommSet.double`
(`main.tex:907`). -/
def encodeDoubleHom {k : ℕ} :
    FreePreKA (machineCommSet (Fin (k + 1))).double →ₚₖ FreePreKA binaryCommSet.double :=
  FreePreKA.lift encodeDoublePreKACommHom

/-- Kleene algebra embedding
`FreeKA (machineCommSet (Fin (k + 1))).double →ₚₖ FreeKA binaryCommSet.double`. -/
def encodeDoubleKAHom {k : ℕ} :
    FreeKA (machineCommSet (Fin (k + 1))).double →ₚₖ FreeKA binaryCommSet.double :=
  FreeKA.lift ⟨fun x ↦ FreePreKA.toFreeKA (encodeDoublePreKACommHom x),
    fun {x y} h ↦ by
      have hc := congrArg FreePreKA.toFreeKA
        (monoidToCommSet_comm_iff.mp (encodeDoublePreKACommHom.map_comm h))
      let a : FreePreKA binaryCommSet.double := encodeDoublePreKACommHom x
      let b : FreePreKA binaryCommSet.double := encodeDoublePreKACommHom y
      have hx : FreePreKA.toFreeKA (a * b) =
          FreePreKA.toFreeKA a * FreePreKA.toFreeKA b := map_mul FreePreKA.toFreeKA a b
      have hy : FreePreKA.toFreeKA (b * a) =
          FreePreKA.toFreeKA b * FreePreKA.toFreeKA a := map_mul FreePreKA.toFreeKA b a
      exact monoidToCommSet_comm_iff.mpr (hx.symm.trans (hc.trans hy))⟩

private theorem mk_regExpr_map_inl {X Y : CommSet.{u}} (r : RegularExpression X) :
    FreePreKA.mk (X := X.oplus Y) (r.map Sum.inl) = inlT (FreePreKA.mk r) := by
  induction r with
  | zero =>
      simp only [RegularExpression.map]
      change FreePreKA.mk (X := X.oplus Y) 0 = inlT (FreePreKA.mk (0 : RegularExpression X))
      rw [FreePreKA.mk_zero, FreePreKA.mk_zero, map_zero]
  | epsilon =>
      simp only [RegularExpression.map]
      change FreePreKA.mk (X := X.oplus Y) 1 = inlT (FreePreKA.mk (1 : RegularExpression X))
      rw [FreePreKA.mk_one, FreePreKA.mk_one, map_one]
  | char x =>
      simp only [RegularExpression.map]
      exact (FreePreKA.mk_char (X := X.oplus Y) (Sum.inl x)).trans
        ((inlT_of (X := X) (Y := Y) x).symm.trans
          (congrArg inlT (FreePreKA.mk_char (X := X) x).symm))
  | plus p q ihp ihq =>
      simp only [RegularExpression.map]
      refine (FreePreKA.mk_add (X := X.oplus Y) (p.map Sum.inl) (q.map Sum.inl)).trans ?_
      rw [ihp, ihq, ← map_add, ← FreePreKA.mk_add (X := X)]
      rfl
  | comp p q ihp ihq =>
      simp only [RegularExpression.map]
      refine (FreePreKA.mk_mul (X := X.oplus Y) (p.map Sum.inl) (q.map Sum.inl)).trans ?_
      rw [ihp, ihq, ← map_mul, ← FreePreKA.mk_mul (X := X)]
      rfl
  | star p ihp =>
      simp only [RegularExpression.map]
      rw [FreePreKA.mk_star, FreePreKA.mk_star, PreKleeneHom.map_kstar, ihp]

private theorem mk_regExpr_map_inr {X Y : CommSet.{u}} (r : RegularExpression Y) :
    FreePreKA.mk (X := X.oplus Y) (r.map Sum.inr) = inrT (FreePreKA.mk r) := by
  induction r with
  | zero =>
      simp only [RegularExpression.map]
      change FreePreKA.mk (X := X.oplus Y) 0 = inrT (FreePreKA.mk (0 : RegularExpression Y))
      rw [FreePreKA.mk_zero, FreePreKA.mk_zero, map_zero]
  | epsilon =>
      simp only [RegularExpression.map]
      change FreePreKA.mk (X := X.oplus Y) 1 = inrT (FreePreKA.mk (1 : RegularExpression Y))
      rw [FreePreKA.mk_one, FreePreKA.mk_one, map_one]
  | char y =>
      simp only [RegularExpression.map]
      exact (FreePreKA.mk_char (X := X.oplus Y) (Sum.inr y)).trans
        ((inrT_of (X := X) (Y := Y) y).symm.trans
          (congrArg inrT (FreePreKA.mk_char (X := Y) y).symm))
  | plus p q ihp ihq =>
      simp only [RegularExpression.map]
      refine (FreePreKA.mk_add (X := X.oplus Y) (p.map Sum.inr) (q.map Sum.inr)).trans ?_
      rw [ihp, ihq, ← map_add, ← FreePreKA.mk_add (X := Y)]
      rfl
  | comp p q ihp ihq =>
      simp only [RegularExpression.map]
      refine (FreePreKA.mk_mul (X := X.oplus Y) (p.map Sum.inr) (q.map Sum.inr)).trans ?_
      rw [ihp, ihq, ← map_mul, ← FreePreKA.mk_mul (X := Y)]
      rfl
  | star p ihp =>
      simp only [RegularExpression.map]
      rw [FreePreKA.mk_star, FreePreKA.mk_star, PreKleeneHom.map_kstar, ihp]

/-- `encodeDoubleRegExpr` represents `encodeDoubleHom` syntactically on `RegularExpression`. -/
@[simp] theorem mk_encodeDoubleRegExpr {k : ℕ}
    (r : RegularExpression (machineCommSet (Fin (k + 1))).double.carrier) :
    FreePreKA.mk (encodeDoubleRegExpr r) = encodeDoubleHom (FreePreKA.mk r) := by
  induction r with
  | zero =>
      change FreePreKA.mk (encodeDoubleRegExpr (0 : RegularExpression _)) =
        encodeDoubleHom (FreePreKA.mk (0 : RegularExpression _))
      rw [encodeDoubleRegExpr, regSubst_zero, FreePreKA.mk_zero, FreePreKA.mk_zero, map_zero]
  | epsilon =>
      change FreePreKA.mk (encodeDoubleRegExpr (1 : RegularExpression _)) =
        encodeDoubleHom (FreePreKA.mk (1 : RegularExpression _))
      rw [encodeDoubleRegExpr, regSubst_one, FreePreKA.mk_one, FreePreKA.mk_one, map_one]
  | char x =>
      rw [encodeDoubleRegExpr, regSubst_char, FreePreKA.mk_char, encodeDoubleHom, FreePreKA.lift_of]
      cases x with
      | inl s =>
          have hL : encodeDoubleSymExpr (.inl s) = (encodeNatRegExpr (symCode s)).map Sum.inl := rfl
          have hR : encodeDoublePreKACommHom (k := k) (.inl s) =
              inlT (FreePreKA.ofS (encodeNatTrace (symCode s))) := rfl
          rw [hL, hR]
          refine (mk_regExpr_map_inl (X := binaryCommSet) (Y := binaryCommSet)
            (encodeNatRegExpr (symCode s))).trans ?_
          rw [mk_encodeNatRegExpr]
      | inr s =>
          have hL : encodeDoubleSymExpr (.inr s) = (encodeNatRegExpr (symCode s)).map Sum.inr := rfl
          have hR : encodeDoublePreKACommHom (k := k) (.inr s) =
              inrT (FreePreKA.ofS (encodeNatTrace (symCode s))) := rfl
          rw [hL, hR]
          refine (mk_regExpr_map_inr (X := binaryCommSet) (Y := binaryCommSet)
            (encodeNatRegExpr (symCode s))).trans ?_
          rw [mk_encodeNatRegExpr]
  | plus p q ihp ihq =>
      rw [RegularExpression.plus_def]
      change FreePreKA.mk (encodeDoubleRegExpr p + encodeDoubleRegExpr q) =
        encodeDoubleHom (FreePreKA.mk (p + q))
      rw [FreePreKA.mk_add, FreePreKA.mk_add, map_add, ihp, ihq]
  | comp p q ihp ihq =>
      rw [RegularExpression.comp_def]
      change FreePreKA.mk (encodeDoubleRegExpr p * encodeDoubleRegExpr q) =
        encodeDoubleHom (FreePreKA.mk (p * q))
      rw [FreePreKA.mk_mul, FreePreKA.mk_mul, map_mul, ihp, ihq]
  | star p ihp =>
      change FreePreKA.mk (encodeDoubleRegExpr p).star = encodeDoubleHom (FreePreKA.mk p.star)
      rw [FreePreKA.mk_star, FreePreKA.mk_star, encodeDoubleHom.map_kstar, ihp]

/-- Diagram compatibility (`main.tex:905–912`): `langHom ∘ encodeDoubleHom = map
encodeDoubleTraceHom ∘ langHom`. -/
@[simp] theorem langHom_encodeDoubleHom {k : ℕ}
    (e : FreePreKA (machineCommSet (Fin (k + 1))).double) :
    langHom (encodeDoubleHom e) = RegMonoidLang.map encodeDoubleTraceHom (langHom e) := by
  have h : langHom.comp (encodeDoubleHom (k := k)) =
      (RegMonoidLang.map encodeDoubleTraceHom).comp langHom := by
    refine FreePreKA.hom_ext fun x ↦ ?_
    rw [PreKleeneHom.comp_apply, PreKleeneHom.comp_apply, langHom_of, encodeDoubleHom,
      FreePreKA.lift_of]
    change langHom (encodeDoublePreKACommHom x) =
      RegMonoidLang.map encodeDoubleTraceHom (RegMonoidLang.ofMonoid (TraceMonoid.of x))
    rw [RegMonoidLang.map_ofMonoid]
    cases x with
    | inl s =>
        have hL : encodeDoublePreKACommHom (k := k) (.inl s) =
            inlT (FreePreKA.ofS (encodeNatTrace (symCode s))) := rfl
        have hR : encodeDoubleTraceHom (TraceMonoid.of (.inl s :
              (machineCommSet (Fin (k + 1))).double.carrier)) =
            inlS (encodeNatTrace (symCode s)) :=
          TraceMonoid.lift_of encodeDoubleTraceCommHom (.inl s)
        rw [hL, hR, langHom_inlT, langHom_ofS, inlL_ofS]
        rfl
    | inr s =>
        have hL : encodeDoublePreKACommHom (k := k) (.inr s) =
            inrT (FreePreKA.ofS (encodeNatTrace (symCode s))) := rfl
        have hR : encodeDoubleTraceHom (TraceMonoid.of (.inr s :
              (machineCommSet (Fin (k + 1))).double.carrier)) =
            inrS (encodeNatTrace (symCode s)) :=
          TraceMonoid.lift_of encodeDoubleTraceCommHom (.inr s)
        rw [hL, hR, langHom_inrT, langHom_ofS, inrL_ofS]
        rfl
  simpa [PreKleeneHom.comp_apply] using DFunLike.congr_fun h e

end BinaryEncoding

end Papers.arxiv_2411_15979
