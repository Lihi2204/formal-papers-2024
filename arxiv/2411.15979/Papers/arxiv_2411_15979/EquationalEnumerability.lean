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

public import Mathlib.Computability.RE
public import Papers.arxiv_2411_15979.BinaryEncoding
import TauCeti.Computability.RE

/-!
# Computable Enumerability of Free (Pre-)Kleene Algebra Equational Theories

This module establishes computable enumerability (`REPred`) of the equational congruences
`GenKACong useInd (CommSwapRel X)` and hence of equality in `FreePreKA X` (`𝒯X`) and `FreeKA X`
(`𝒦X`) whenever `X.comm` is primitive recursive, under standard Lean axioms. In particular, it
proves that the equational theories of `FreePreKA binaryCommSet.double` (`𝒯Σ̈`) and
`FreeKA binaryCommSet.double` (`𝒦Σ̈`) are computably enumerable, providing the upper bound needed
for the `\Sigma^0_1`-completeness theorem.

## Main declarations

* `Papers.arxiv_2411_15979.rePred_genKACong_commSwapRel`: computable enumerability of
  `GenKACong useInd (CommSwapRel X)` for any primitive-recursively presented commutable set `X`.
* `Papers.arxiv_2411_15979.rePred_freePreKA_eq`,
  `Papers.arxiv_2411_15979.rePred_freeKA_eq`: computable enumerability of equality in
  `FreePreKA X` and `FreeKA X`.
* `Papers.arxiv_2411_15979.primrecRel_binaryDouble_comm`: primitive recursiveness of the
  commuting relation on `binaryCommSet.double`.
* `Papers.arxiv_2411_15979.rePred_freePreKA_binaryDouble_eq`,
  `Papers.arxiv_2411_15979.rePred_freeKA_binaryDouble_eq`: computable enumerability of
  equality in `FreePreKA binaryCommSet.double` and `FreeKA binaryCommSet.double`.

## Source correspondence

* `arXiv:2411.15979v1`, Section 3 (Theorem "Complexity", `main.tex:954–959`): recursive
  enumerability of the equational theories of `𝒯Σ̈` and `𝒦Σ̈`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2411_15979

/-! ### Flat Derivation Steps and Primitive-Recursive Evaluation -/

private abbrev RegPair (α : Type) := RegularExpression α × RegularExpression α

private structure RawStep (α : Type) where
  tag : ℕ
  x : Option α
  y : Option α
  a : RegularExpression α
  b : RegularExpression α
  c : RegularExpression α
  d : RegularExpression α

private def rawStepEquiv (α : Type) :
    RawStep α ≃
      ℕ × Option α × Option α × RegularExpression α × RegularExpression α ×
        RegularExpression α × RegularExpression α where
  toFun st := (st.tag, st.x, st.y, st.a, st.b, st.c, st.d)
  invFun p := ⟨p.1, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2.1, p.2.2.2.2.2.1, p.2.2.2.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private local instance instPrimcodableRawStep {α : Type} [Primcodable α] :
    Primcodable (RawStep α) :=
  Primcodable.ofEquiv _ (rawStepEquiv α)

private def optCommSwap {α : Type} (commB : α → α → Bool) (ox oy : Option α) :
    Option (RegPair α) :=
  Option.casesOn ox none fun x ↦
    Option.casesOn oy none fun y ↦
      if commB x y then some (.char x * .char y, .char y * .char x) else none

private def stepList {α : Type} [DecidableEq (RegularExpression α)] (useInd : Bool)
    (commB : α → α → Bool) (prev : List (RegPair α)) (st : RawStep α) :
    List (Option (RegPair α)) :=
  [ optCommSwap commB st.x st.y
  , some (st.a, st.a)
  , if decide ((st.b, st.a) ∈ prev) then some (st.a, st.b) else none
  , if decide ((st.a, st.b) ∈ prev) && decide ((st.b, st.c) ∈ prev) then
      some (st.a, st.c) else none
  , if decide ((st.a, st.b) ∈ prev) && decide ((st.c, st.d) ∈ prev) then
      some (st.a + st.c, st.b + st.d) else none
  , if decide ((st.a, st.b) ∈ prev) && decide ((st.c, st.d) ∈ prev) then
      some (st.a * st.c, st.b * st.d) else none
  , if decide ((st.a, st.b) ∈ prev) then some (st.a.star, st.b.star) else none
  , some (st.a + st.b + st.c, st.a + (st.b + st.c))
  , some (0 + st.a, st.a)
  , some (st.a + 0, st.a)
  , some (st.a + st.b, st.b + st.a)
  , some (st.a + st.a, st.a)
  , some (st.a * st.b * st.c, st.a * (st.b * st.c))
  , some (1 * st.a, st.a)
  , some (st.a * 1, st.a)
  , some (0 * st.a, 0)
  , some (st.a * 0, 0)
  , some (st.a * (st.b + st.c), st.a * st.b + st.a * st.c)
  , some ((st.a + st.b) * st.c, st.a * st.c + st.b * st.c)
  , some (1 + st.a * st.a.star, st.a.star)
  , if useInd && decide ((st.a * st.b + st.b, st.b) ∈ prev) then
      some (st.a.star * st.b + st.b, st.b) else none
  , if useInd && decide ((st.b * st.a + st.b, st.b) ∈ prev) then
      some (st.b * st.a.star + st.b, st.b) else none ]

private def stepPair {α : Type} [DecidableEq (RegularExpression α)] (useInd : Bool)
    (commB : α → α → Bool) (prev : List (RegPair α)) (st : RawStep α) :
    Option (RegPair α) :=
  (stepList useInd commB prev st).getD st.tag none

private def evalStep {α : Type} [DecidableEq (RegularExpression α)] (useInd : Bool)
    (commB : α → α → Bool) (prev : List (RegPair α)) (st : RawStep α) :
    List (RegPair α) :=
  Option.casesOn (stepPair useInd commB prev st) prev (· :: prev)

private def evalSteps {α : Type} [DecidableEq (RegularExpression α)] (useInd : Bool)
    (commB : α → α → Bool) (steps : List (RawStep α)) : List (RegPair α) :=
  steps.foldl (evalStep useInd commB) []

/-! ### Monotonicity of Step Evaluation -/

private theorem subset_evalStep {α : Type} [DecidableEq (RegularExpression α)]
    (useInd : Bool) (commB : α → α → Bool) (prev : List (RegPair α)) (st : RawStep α) :
    prev ⊆ evalStep useInd commB prev st := by
  unfold evalStep
  cases stepPair useInd commB prev st with
  | none => exact List.Subset.refl _
  | some p => exact List.subset_cons_self _ _

private theorem if_some_mono {β : Type} {c₁ c₂ : Bool} {x p : β}
    (hc : c₁ = true → c₂ = true) (h : (if c₁ then some x else none) = some p) :
    (if c₂ then some x else none) = some p := by
  cases hc₁ : c₁
  · simp [hc₁] at h
  · rw [hc₁] at h; rw [hc hc₁]; exact h

private theorem stepPair_mono {α : Type} [DecidableEq (RegularExpression α)]
    (useInd : Bool) (commB : α → α → Bool) {l₁ l₂ : List (RegPair α)} (h : l₁ ⊆ l₂)
    (st : RawStep α) {p : RegPair α} (hp : stepPair useInd commB l₁ st = some p) :
    stepPair useInd commB l₂ st = some p := by
  rcases st with ⟨tag, ox, oy, a, b, c, d⟩
  match tag with
  | 0 | 1 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 | 19 | _ + 22 => exact hp
  | 2 | 6 =>
      exact if_some_mono (fun hm ↦ decide_eq_true (h (of_decide_eq_true hm))) hp
  | 3 | 4 | 5 =>
      refine if_some_mono (fun hm ↦ ?_) hp
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hm ⊢
      exact ⟨h hm.1, h hm.2⟩
  | 20 | 21 =>
      refine if_some_mono (fun hm ↦ ?_) hp
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hm ⊢
      exact ⟨hm.1, h hm.2⟩

private theorem evalStep_mono {α : Type} [DecidableEq (RegularExpression α)]
    (useInd : Bool) (commB : α → α → Bool) {l₁ l₂ : List (RegPair α)} (h : l₁ ⊆ l₂)
    (st : RawStep α) :
    evalStep useInd commB l₁ st ⊆ evalStep useInd commB l₂ st := by
  unfold evalStep
  cases h₁ : stepPair useInd commB l₁ st with
  | none => exact List.Subset.trans h (subset_evalStep useInd commB l₂ st)
  | some p =>
      rw [stepPair_mono useInd commB h st h₁]
      exact List.cons_subset_cons _ h

private theorem subset_foldl_evalStep {α : Type} [DecidableEq (RegularExpression α)]
    (useInd : Bool) (commB : α → α → Bool) (steps : List (RawStep α))
    (prev : List (RegPair α)) :
    prev ⊆ steps.foldl (evalStep useInd commB) prev := by
  induction steps generalizing prev with
  | nil => exact List.Subset.refl _
  | cons st rest ih => exact List.Subset.trans (subset_evalStep useInd commB prev st) (ih _)

private theorem foldl_evalStep_mono {α : Type} [DecidableEq (RegularExpression α)]
    (useInd : Bool) (commB : α → α → Bool) (steps : List (RawStep α))
    {l₁ l₂ : List (RegPair α)} (h : l₁ ⊆ l₂) :
    steps.foldl (evalStep useInd commB) l₁ ⊆ steps.foldl (evalStep useInd commB) l₂ := by
  induction steps generalizing l₁ l₂ with
  | nil => exact h
  | cons st rest ih => exact ih (evalStep_mono useInd commB h st)

private theorem evalSteps_subset_append_left {α : Type} [DecidableEq (RegularExpression α)]
    (useInd : Bool) (commB : α → α → Bool) (s₁ s₂ : List (RawStep α)) :
    evalSteps useInd commB s₁ ⊆ evalSteps useInd commB (s₁ ++ s₂) := by
  simp only [evalSteps, List.foldl_append]
  exact subset_foldl_evalStep useInd commB s₂ _

private theorem evalSteps_subset_append_right {α : Type} [DecidableEq (RegularExpression α)]
    (useInd : Bool) (commB : α → α → Bool) (s₁ s₂ : List (RawStep α)) :
    evalSteps useInd commB s₂ ⊆ evalSteps useInd commB (s₁ ++ s₂) := by
  simp only [evalSteps, List.foldl_append]
  exact foldl_evalStep_mono useInd commB s₂ (List.nil_subset _)

/-! ### Primitive Recursiveness of Step Evaluation -/

private theorem primrec₂_memB {β : Type} [Primcodable β] [DecidableEq β] :
    Primrec₂ fun (l : List β) (x : β) ↦ decide (x ∈ l) := by
  have hrel : PrimrecRel fun (l : List β) (x : β) ↦ x ∈ l :=
    (PrimrecRel.exists_mem_list Primrec.eq).of_eq fun l x ↦ by simp
  exact PrimrecRel.decide hrel

private theorem primrec_condSome {γ δ : Type} [Primcodable γ] [Primcodable δ]
    {c : γ → Bool} {x : γ → δ} (hc : Primrec c) (hx : Primrec x) :
    Primrec fun s ↦ if c s then some (x s) else none :=
  Primrec.ite (PrimrecRel.comp Primrec.eq hc (Primrec.const true))
    (Primrec.option_some.comp hx) (Primrec.const none)

private theorem primrec_optCommSwap {α : Type} [Primcodable α] {commB : α → α → Bool}
    (hcomm : Primrec₂ commB) :
    Primrec fun s : List (RegPair α) × RawStep α ↦
      optCommSwap commB s.2.x s.2.y := by
  have hx0 : Primrec fun st : RawStep α ↦ st.x :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.of_equiv (β := RawStep α)))
  have hy0 : Primrec fun st : RawStep α ↦ st.y :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.of_equiv (β := RawStep α))))
  have hinner : Primrec₂ fun (p : (List (RegPair α) × RawStep α) × α) (y : α) ↦
      if commB p.2 y then
        some (RegularExpression.char p.2 * RegularExpression.char y,
          RegularExpression.char y * RegularExpression.char p.2)
      else none := by
    refine Primrec₂.mk ?_
    have hx : Primrec fun q : ((List (RegPair α) × RawStep α) × α) × α ↦ q.1.2 :=
      Primrec.snd.comp Primrec.fst
    have hy : Primrec fun q : ((List (RegPair α) × RawStep α) × α) × α ↦ q.2 := Primrec.snd
    have hcx := primrec_regExpr_char.comp hx
    have hcy := primrec_regExpr_char.comp hy
    exact primrec_condSome (hcomm.comp hx hy)
      ((primrec₂_regExpr_comp.comp hcx hcy).pair (primrec₂_regExpr_comp.comp hcy hcx))
  have houter : Primrec₂ fun (s : List (RegPair α) × RawStep α) (x : α) ↦
      Option.casesOn (motive := fun _ ↦ Option (RegPair α)) s.2.y none fun y ↦
        if commB x y then
          some (RegularExpression.char x * RegularExpression.char y,
            RegularExpression.char y * RegularExpression.char x)
        else none := by
    refine Primrec₂.mk ?_
    exact Primrec.option_casesOn (hy0.comp (Primrec.snd.comp Primrec.fst))
      (Primrec.const none) hinner
  exact Primrec.option_casesOn (hx0.comp Primrec.snd) (Primrec.const none) houter

private theorem primrec₂_stepList {α : Type} [Primcodable α] [DecidableEq (RegularExpression α)]
    (useInd : Bool) {commB : α → α → Bool} (hcomm : Primrec₂ commB) :
    Primrec₂ (stepList useInd commB) := by
  refine Primrec₂.mk ?_
  have hprev : Primrec fun s : List (RegPair α) × RawStep α ↦ s.1 := Primrec.fst
  have heq : Primrec fun s : List (RegPair α) × RawStep α ↦ rawStepEquiv α s.2 :=
    (Primrec.of_equiv (β := RawStep α)).comp Primrec.snd
  have ht1 := Primrec.snd.comp heq
  have ht2 := Primrec.snd.comp ht1
  have ht3 := Primrec.snd.comp ht2
  have ha : Primrec fun s : List (RegPair α) × RawStep α ↦ s.2.a := Primrec.fst.comp ht3
  have ht4 := Primrec.snd.comp ht3
  have hb : Primrec fun s : List (RegPair α) × RawStep α ↦ s.2.b := Primrec.fst.comp ht4
  have ht5 := Primrec.snd.comp ht4
  have hc : Primrec fun s : List (RegPair α) × RawStep α ↦ s.2.c := Primrec.fst.comp ht5
  have hd : Primrec fun s : List (RegPair α) × RawStep α ↦ s.2.d := Primrec.snd.comp ht5
  have h0 : Primrec fun _ : List (RegPair α) × RawStep α ↦ (0 : RegularExpression α) :=
    Primrec.const 0
  have h1 : Primrec fun _ : List (RegPair α) × RawStep α ↦ (1 : RegularExpression α) :=
    Primrec.const 1
  have hadd := fun {f g : List (RegPair α) × RawStep α → RegularExpression α}
      (hf : Primrec f) (hg : Primrec g) ↦ primrec₂_regExpr_plus.comp hf hg
  have hmul := fun {f g : List (RegPair α) × RawStep α → RegularExpression α}
      (hf : Primrec f) (hg : Primrec g) ↦ primrec₂_regExpr_comp.comp hf hg
  have hstar := fun {f : List (RegPair α) × RawStep α → RegularExpression α}
      (hf : Primrec f) ↦ primrec_regExpr_star.comp hf
  have hmem := fun {f g : List (RegPair α) × RawStep α → RegularExpression α}
      (hf : Primrec f) (hg : Primrec g) ↦ primrec₂_memB.comp hprev (hf.pair hg)
  have hand := fun {c₁ c₂ : List (RegPair α) × RawStep α → Bool}
      (hc₁ : Primrec c₁) (hc₂ : Primrec c₂) ↦ Primrec.and.comp hc₁ hc₂
  have hsome := fun {f g : List (RegPair α) × RawStep α → RegularExpression α}
      (hf : Primrec f) (hg : Primrec g) ↦ Primrec.option_some.comp (hf.pair hg)
  have hcons := fun {x : List (RegPair α) × RawStep α → Option (RegPair α)}
      {l : List (RegPair α) × RawStep α → List (Option (RegPair α))}
      (hx : Primrec x) (hl : Primrec l) ↦ Primrec.list_cons.comp hx hl
  refine hcons (primrec_optCommSwap hcomm) <|
    hcons (hsome ha ha) <|
    hcons (primrec_condSome (hmem hb ha) (ha.pair hb)) <|
    hcons (primrec_condSome (hand (hmem ha hb) (hmem hb hc)) (ha.pair hc)) <|
    hcons (primrec_condSome (hand (hmem ha hb) (hmem hc hd)) ((hadd ha hc).pair (hadd hb hd))) <|
    hcons (primrec_condSome (hand (hmem ha hb) (hmem hc hd)) ((hmul ha hc).pair (hmul hb hd))) <|
    hcons (primrec_condSome (hmem ha hb) ((hstar ha).pair (hstar hb))) <|
    hcons (hsome (hadd (hadd ha hb) hc) (hadd ha (hadd hb hc))) <|
    hcons (hsome (hadd h0 ha) ha) <|
    hcons (hsome (hadd ha h0) ha) <|
    hcons (hsome (hadd ha hb) (hadd hb ha)) <|
    hcons (hsome (hadd ha ha) ha) <|
    hcons (hsome (hmul (hmul ha hb) hc) (hmul ha (hmul hb hc))) <|
    hcons (hsome (hmul h1 ha) ha) <|
    hcons (hsome (hmul ha h1) ha) <|
    hcons (hsome (hmul h0 ha) h0) <|
    hcons (hsome (hmul ha h0) h0) <|
    hcons (hsome (hmul ha (hadd hb hc)) (hadd (hmul ha hb) (hmul ha hc))) <|
    hcons (hsome (hmul (hadd ha hb) hc) (hadd (hmul ha hc) (hmul hb hc))) <|
    hcons (hsome (hadd h1 (hmul ha (hstar ha))) (hstar ha)) <|
    hcons (primrec_condSome (hand (Primrec.const useInd) (hmem (hadd (hmul ha hb) hb) hb))
      ((hadd (hmul (hstar ha) hb) hb).pair hb)) <|
    hcons (primrec_condSome (hand (Primrec.const useInd) (hmem (hadd (hmul hb ha) hb) hb))
      ((hadd (hmul hb (hstar ha)) hb).pair hb)) <|
    Primrec.const []

private theorem primrec₂_evalStep {α : Type} [Primcodable α] [DecidableEq (RegularExpression α)]
    (useInd : Bool) {commB : α → α → Bool} (hcomm : Primrec₂ commB) :
    Primrec₂ (evalStep useInd commB) := by
  refine Primrec₂.mk ?_
  have htag : Primrec fun s : List (RegPair α) × RawStep α ↦ s.2.tag :=
    Primrec.fst.comp ((Primrec.of_equiv (β := RawStep α)).comp Primrec.snd)
  have hpair : Primrec fun s : List (RegPair α) × RawStep α ↦
      stepPair useInd commB s.1 s.2 :=
    (Primrec.list_getD none).comp (primrec₂_stepList useInd hcomm) htag
  exact Primrec.option_casesOn hpair Primrec.fst
    (Primrec₂.mk <| Primrec.list_cons.comp Primrec.snd (Primrec.fst.comp Primrec.fst))

private theorem primrec_evalSteps {α : Type} [Primcodable α] [DecidableEq (RegularExpression α)]
    (useInd : Bool) {commB : α → α → Bool} (hcomm : Primrec₂ commB) :
    Primrec (evalSteps useInd commB) := by
  have hstep : Primrec₂ fun (_ : List (RawStep α))
      (p : List (RegPair α) × RawStep α) ↦ evalStep useInd commB p.1 p.2 :=
    Primrec₂.mk <| (primrec₂_evalStep useInd hcomm).comp
      (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)
  exact (Primrec.list_foldl Primrec.id (Primrec.const []) hstep).of_eq fun _ ↦ rfl

/-! ### Soundness and Completeness of Step Evaluation -/

private theorem stepPair_sound {X : CommSet.{0}} [DecidableEq (RegularExpression X.carrier)]
    {useInd : Bool} {commB : X.carrier → X.carrier → Bool}
    (hcomm : ∀ x y, commB x y = true ↔ X.comm x y)
    {prev : List (RegPair X.carrier)}
    (hprev : ∀ p ∈ prev, GenKACong useInd (CommSwapRel X) p.1 p.2)
    (st : RawStep X.carrier) {p : RegPair X.carrier}
    (hp : stepPair useInd commB prev st = some p) :
    GenKACong useInd (CommSwapRel X) p.1 p.2 := by
  rcases st with ⟨tag, ox, oy, a, b, c, d⟩
  match tag with
  | 0 =>
      cases ox with
      | none => simp [stepPair, stepList, optCommSwap] at hp
      | some x =>
        cases oy with
        | none => simp [stepPair, stepList, optCommSwap] at hp
        | some y =>
          simp only [stepPair, stepList, List.getD_cons_zero, optCommSwap] at hp
          split_ifs at hp with hxy
          · cases hp
            exact GenKACong.of_rel (CommSwapRel.swap ((hcomm x y).mp hxy))
  | 1 => cases hp; exact GenKACong.refl _
  | 2 =>
      simp only [stepPair, stepList, List.getD_cons_succ, List.getD_cons_zero] at hp
      split_ifs at hp with hc
      · cases hp; exact GenKACong.symm (hprev (b, a) (of_decide_eq_true hc))
  | 3 =>
      simp only [stepPair, stepList, List.getD_cons_succ, List.getD_cons_zero] at hp
      split_ifs at hp with hc
      · cases hp
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
        exact GenKACong.trans (hprev (a, b) hc.1) (hprev (b, c) hc.2)
  | 4 =>
      simp only [stepPair, stepList, List.getD_cons_succ, List.getD_cons_zero] at hp
      split_ifs at hp with hc
      · cases hp
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
        exact GenKACong.add_congr (hprev (a, b) hc.1) (hprev (c, d) hc.2)
  | 5 =>
      simp only [stepPair, stepList, List.getD_cons_succ, List.getD_cons_zero] at hp
      split_ifs at hp with hc
      · cases hp
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
        exact GenKACong.mul_congr (hprev (a, b) hc.1) (hprev (c, d) hc.2)
  | 6 =>
      simp only [stepPair, stepList, List.getD_cons_succ, List.getD_cons_zero] at hp
      split_ifs at hp with hc
      · cases hp; exact GenKACong.star_congr (hprev (a, b) (of_decide_eq_true hc))
  | 7 => cases hp; exact GenKACong.add_assoc _ _ _
  | 8 => cases hp; exact GenKACong.zero_add _
  | 9 => cases hp; exact GenKACong.add_zero _
  | 10 => cases hp; exact GenKACong.add_comm _ _
  | 11 => cases hp; exact GenKACong.add_idem _
  | 12 => cases hp; exact GenKACong.mul_assoc _ _ _
  | 13 => cases hp; exact GenKACong.one_mul _
  | 14 => cases hp; exact GenKACong.mul_one _
  | 15 => cases hp; exact GenKACong.zero_mul _
  | 16 => cases hp; exact GenKACong.mul_zero _
  | 17 => cases hp; exact GenKACong.left_distrib _ _ _
  | 18 => cases hp; exact GenKACong.right_distrib _ _ _
  | 19 => cases hp; exact GenKACong.one_add_mul_star _
  | 20 =>
      simp only [stepPair, stepList, List.getD_cons_succ, List.getD_cons_zero] at hp
      split_ifs at hp with hc
      · cases hp
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
        exact GenKACong.left_ind hc.1 (hprev (a * b + b, b) hc.2)
  | 21 =>
      simp only [stepPair, stepList, List.getD_cons_succ, List.getD_cons_zero] at hp
      split_ifs at hp with hc
      · cases hp
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
        exact GenKACong.right_ind hc.1 (hprev (b * a + b, b) hc.2)
  | _ + 22 => cases hp

private theorem evalStep_sound {X : CommSet.{0}} [DecidableEq (RegularExpression X.carrier)]
    {useInd : Bool} {commB : X.carrier → X.carrier → Bool}
    (hcomm : ∀ x y, commB x y = true ↔ X.comm x y)
    {prev : List (RegPair X.carrier)}
    (hprev : ∀ p ∈ prev, GenKACong useInd (CommSwapRel X) p.1 p.2)
    (st : RawStep X.carrier) :
    ∀ p ∈ evalStep useInd commB prev st, GenKACong useInd (CommSwapRel X) p.1 p.2 := by
  intro p hp
  unfold evalStep at hp
  cases hpair : stepPair useInd commB prev st with
  | none => rw [hpair] at hp; exact hprev p hp
  | some q =>
      rw [hpair] at hp
      rcases List.mem_cons.mp hp with rfl | hmem
      · exact stepPair_sound hcomm hprev st hpair
      · exact hprev p hmem

private theorem evalSteps_sound {X : CommSet.{0}} [DecidableEq (RegularExpression X.carrier)]
    {useInd : Bool} {commB : X.carrier → X.carrier → Bool}
    (hcomm : ∀ x y, commB x y = true ↔ X.comm x y)
    (steps : List (RawStep X.carrier)) :
    ∀ p ∈ evalSteps useInd commB steps, GenKACong useInd (CommSwapRel X) p.1 p.2 := by
  have hfold : ∀ (prev : List (RegPair X.carrier)),
      (∀ p ∈ prev, GenKACong useInd (CommSwapRel X) p.1 p.2) →
      ∀ p ∈ steps.foldl (evalStep useInd commB) prev,
        GenKACong useInd (CommSwapRel X) p.1 p.2 := by
    induction steps with
    | nil => intro prev hprev; exact hprev
    | cons st rest ih => intro prev hprev; exact ih _ (evalStep_sound hcomm hprev st)
  exact hfold [] fun _ h ↦ (List.not_mem_nil h).elim

private theorem evalSteps_complete {X : CommSet.{0}} [DecidableEq (RegularExpression X.carrier)]
    {useInd : Bool} {commB : X.carrier → X.carrier → Bool}
    (hcomm : ∀ x y, commB x y = true ↔ X.comm x y)
    {p q : RegularExpression X.carrier} (hpq : GenKACong useInd (CommSwapRel X) p q) :
    ∃ steps : List (RawStep X.carrier), (p, q) ∈ evalSteps useInd commB steps := by
  let mkAx (t : ℕ) (a b c : RegularExpression X.carrier) : RawStep X.carrier :=
    ⟨t, none, none, a, b, c, 0⟩
  have hsingle : ∀ (st : RawStep X.carrier) (r : RegPair X.carrier),
      stepPair useInd commB [] st = some r → r ∈ evalSteps useInd commB [st] := fun st r h ↦ by
    simp [evalSteps, evalStep, h]
  induction hpq with
  | of_rel h =>
      cases h with
      | @swap x y hxy =>
          refine ⟨[⟨0, some x, some y, 0, 0, 0, 0⟩], hsingle _ _ ?_⟩
          simp [stepPair, stepList, optCommSwap, (hcomm x y).mpr hxy]
  | refl a => exact ⟨[mkAx 1 a 0 0], hsingle _ _ rfl⟩
  | @symm a b _ ih =>
      rcases ih with ⟨s, hs⟩
      refine ⟨s ++ [mkAx 2 b a 0], ?_⟩
      simp [evalSteps, List.foldl_append, evalStep, stepPair, stepList, mkAx,
        show (a, b) ∈ s.foldl _ [] from hs]
  | @trans a b c _ _ ih₁ ih₂ =>
      rcases ih₁ with ⟨s₁, hs₁⟩; rcases ih₂ with ⟨s₂, hs₂⟩
      have h₁ := evalSteps_subset_append_left useInd commB s₁ s₂ hs₁
      have h₂ := evalSteps_subset_append_right useInd commB s₁ s₂ hs₂
      simp only [evalSteps, List.foldl_append] at h₁ h₂
      refine ⟨(s₁ ++ s₂) ++ [mkAx 3 a b c], ?_⟩
      simp [evalSteps, List.foldl_append, evalStep, stepPair, stepList, mkAx, h₁, h₂]
  | @add_congr a₁ a₂ b₁ b₂ _ _ ih₁ ih₂ =>
      rcases ih₁ with ⟨s₁, hs₁⟩; rcases ih₂ with ⟨s₂, hs₂⟩
      have h₁ := evalSteps_subset_append_left useInd commB s₁ s₂ hs₁
      have h₂ := evalSteps_subset_append_right useInd commB s₁ s₂ hs₂
      simp only [evalSteps, List.foldl_append] at h₁ h₂
      refine ⟨(s₁ ++ s₂) ++ [⟨4, none, none, a₁, a₂, b₁, b₂⟩], ?_⟩
      simp [evalSteps, List.foldl_append, evalStep, stepPair, stepList, h₁, h₂]
  | @mul_congr a₁ a₂ b₁ b₂ _ _ ih₁ ih₂ =>
      rcases ih₁ with ⟨s₁, hs₁⟩; rcases ih₂ with ⟨s₂, hs₂⟩
      have h₁ := evalSteps_subset_append_left useInd commB s₁ s₂ hs₁
      have h₂ := evalSteps_subset_append_right useInd commB s₁ s₂ hs₂
      simp only [evalSteps, List.foldl_append] at h₁ h₂
      refine ⟨(s₁ ++ s₂) ++ [⟨5, none, none, a₁, a₂, b₁, b₂⟩], ?_⟩
      simp [evalSteps, List.foldl_append, evalStep, stepPair, stepList, h₁, h₂]
  | @star_congr a₁ a₂ _ ih =>
      rcases ih with ⟨s, hs⟩
      refine ⟨s ++ [mkAx 6 a₁ a₂ 0], ?_⟩
      simp [evalSteps, List.foldl_append, evalStep, stepPair, stepList, mkAx,
        show (a₁, a₂) ∈ s.foldl _ [] from hs]
  | add_assoc a b c => exact ⟨[mkAx 7 a b c], hsingle _ _ rfl⟩
  | zero_add a => exact ⟨[mkAx 8 a 0 0], hsingle _ _ rfl⟩
  | add_zero a => exact ⟨[mkAx 9 a 0 0], hsingle _ _ rfl⟩
  | add_comm a b => exact ⟨[mkAx 10 a b 0], hsingle _ _ rfl⟩
  | add_idem a => exact ⟨[mkAx 11 a 0 0], hsingle _ _ rfl⟩
  | mul_assoc a b c => exact ⟨[mkAx 12 a b c], hsingle _ _ rfl⟩
  | one_mul a => exact ⟨[mkAx 13 a 0 0], hsingle _ _ rfl⟩
  | mul_one a => exact ⟨[mkAx 14 a 0 0], hsingle _ _ rfl⟩
  | zero_mul a => exact ⟨[mkAx 15 a 0 0], hsingle _ _ rfl⟩
  | mul_zero a => exact ⟨[mkAx 16 a 0 0], hsingle _ _ rfl⟩
  | left_distrib a b c => exact ⟨[mkAx 17 a b c], hsingle _ _ rfl⟩
  | right_distrib a b c => exact ⟨[mkAx 18 a b c], hsingle _ _ rfl⟩
  | one_add_mul_star a => exact ⟨[mkAx 19 a 0 0], hsingle _ _ rfl⟩
  | @left_ind a b htrue _ ih =>
      subst htrue; rcases ih with ⟨s, hs⟩
      refine ⟨s ++ [mkAx 20 a b 0], ?_⟩
      simp [evalSteps, List.foldl_append, evalStep, stepPair, stepList, mkAx,
        show (a * b + b, b) ∈ s.foldl _ [] from hs]
  | @right_ind a b htrue _ ih =>
      subst htrue; rcases ih with ⟨s, hs⟩
      refine ⟨s ++ [mkAx 21 a b 0], ?_⟩
      simp [evalSteps, List.foldl_append, evalStep, stepPair, stepList, mkAx,
        show (b * a + b, b) ∈ s.foldl _ [] from hs]

private theorem rePred_exists_of_primrecRel {α β : Type} [Primcodable α] [Primcodable β]
    {R : α → β → Prop} (hR : PrimrecRel R) :
    REPred fun a ↦ ∃ b : β, R a b := by
  have hR2 : PrimrecPred fun p : (α × ℕ) × β ↦ R p.1.1 p.2 :=
    hR.comp (Primrec.fst.comp Primrec.fst) Primrec.snd
  have hdec : Computable fun p : α × ℕ ↦ Encodable.decode (α := β) p.2 :=
    (Primrec.decode.comp Primrec.snd).to_comp
  have hex : ComputablePred fun p : α × ℕ ↦
      ∃ b : β, Encodable.decode (α := β) p.2 = some b ∧ R p.1 b :=
    ComputablePred.exists_eq_some_and hdec hR2.computablePred
  refine (ComputablePred.rePred_exists
    (p := fun a n ↦ ∃ b : β, Encodable.decode (α := β) n = some b ∧ R a b) hex).of_eq fun a ↦ ?_
  exact ⟨fun ⟨_, b, _, h⟩ ↦ ⟨b, h⟩, fun ⟨b, h⟩ ↦ ⟨Encodable.encode b, b, Encodable.encodek b, h⟩⟩

/-! ### Computable Enumerability of `FreePreKA` and `FreeKA` Equational Theories -/

/-- For any commutable set `X` with primitive-recursive commuting relation, the congruence
`GenKACong useInd (CommSwapRel X)` on `RegularExpression X.carrier` is computably enumerable. -/
theorem rePred_genKACong_commSwapRel {X : CommSet.{0}} [Primcodable X.carrier]
    (hcomm : PrimrecRel X.comm) (useInd : Bool) :
    REPred fun p : RegularExpression X.carrier × RegularExpression X.carrier ↦
      GenKACong useInd (CommSwapRel X) p.1 p.2 := by
  classical
  let commB : X.carrier → X.carrier → Bool := fun x y ↦ decide (X.comm x y)
  have hcommB : Primrec₂ commB := PrimrecRel.decide hcomm
  have hcommIff : ∀ x y, commB x y = true ↔ X.comm x y := fun x y ↦ decide_eq_true_iff
  have hmemRel : PrimrecRel fun (p : RegPair X.carrier) (steps : List (RawStep X.carrier)) ↦
      p ∈ evalSteps useInd commB steps :=
    ((PrimrecRel.exists_mem_list Primrec.eq).comp
      ((primrec_evalSteps useInd hcommB).comp Primrec.snd) Primrec.fst).of_eq fun ⟨p, steps⟩ ↦ by
      simp
  refine (rePred_exists_of_primrecRel hmemRel).of_eq fun ⟨p, q⟩ ↦ ?_
  exact ⟨fun ⟨s, hm⟩ ↦ evalSteps_sound hcommIff s (p, q) hm, evalSteps_complete hcommIff⟩

/-- For any commutable set `X` with primitive-recursive commuting relation, equality in
`FreePreKA X` on `RegularExpression X.carrier` pairs is computably enumerable. -/
theorem rePred_freePreKA_eq {X : CommSet.{0}} [Primcodable X.carrier]
    (hcomm : PrimrecRel X.comm) :
    REPred fun p : RegularExpression X.carrier × RegularExpression X.carrier ↦
      FreePreKA.mk p.1 = FreePreKA.mk p.2 :=
  (rePred_genKACong_commSwapRel hcomm false).of_eq fun _ ↦ FreePreKA.mk_eq_mk_iff.symm

/-- For any commutable set `X` with primitive-recursive commuting relation, equality in
`FreeKA X` on `RegularExpression X.carrier` pairs is computably enumerable. -/
theorem rePred_freeKA_eq {X : CommSet.{0}} [Primcodable X.carrier]
    (hcomm : PrimrecRel X.comm) :
    REPred fun p : RegularExpression X.carrier × RegularExpression X.carrier ↦
      FreeKA.mk p.1 = FreeKA.mk p.2 :=
  (rePred_genKACong_commSwapRel hcomm true).of_eq fun _ ↦ FreeKA.mk_eq_mk_iff.symm

/-- Local `Primcodable` instance on `binaryCommSet.double.carrier` (`Bool ⊕ Bool`),
definitionally equal to `Primcodable.sum`. -/
local instance instPrimcodableBinaryDoubleCarrier :
    Primcodable binaryCommSet.double.carrier :=
  inferInstanceAs (Primcodable (Bool ⊕ Bool))

/-- The commuting relation on `binaryCommSet.double` (`Bool ⊕ Bool`) is primitive recursive. -/
theorem primrecRel_binaryDouble_comm : PrimrecRel binaryCommSet.double.comm := by
  have ht : Primrec₂ fun (_ : Bool ⊕ Bool) (_ : Bool) ↦ true := Primrec.const true
  have hf : Primrec₂ fun (_ : Bool ⊕ Bool) (_ : Bool) ↦ false := Primrec.const false
  have hisLeft : Primrec (Sum.isLeft : Bool ⊕ Bool → Bool) :=
    (Primrec.sumCasesOn Primrec.id ht hf).of_eq fun x ↦ by cases x <;> rfl
  have hne : PrimrecRel fun x y : Bool ⊕ Bool ↦ x.isLeft ≠ y.isLeft :=
    PrimrecPred.not (Primrec.eq.comp (hisLeft.comp Primrec.fst) (hisLeft.comp Primrec.snd))
  refine (PrimrecPred.or hne Primrec.eq).of_eq fun ⟨x, y⟩ ↦ ?_
  cases x <;> cases y
  · exact Iff.trans
      ⟨fun h ↦ h.elim (fun h ↦ (h rfl).elim) Sum.inl.inj, fun h ↦ Or.inr (congrArg Sum.inl h)⟩
      (CommSet.oplus_comm_inl_inl.trans CommSet.discrete_comm_iff).symm
  · exact ⟨fun _ ↦ CommSet.oplus_comm_inl_inr _ _, fun _ ↦ Or.inl Bool.noConfusion⟩
  · exact ⟨fun _ ↦ CommSet.oplus_comm_inr_inl _ _, fun _ ↦ Or.inl Bool.noConfusion⟩
  · exact Iff.trans
      ⟨fun h ↦ h.elim (fun h ↦ (h rfl).elim) Sum.inr.inj, fun h ↦ Or.inr (congrArg Sum.inr h)⟩
      (CommSet.oplus_comm_inr_inr.trans CommSet.discrete_comm_iff).symm

/-- Equality in `FreePreKA binaryCommSet.double` (`𝒯Σ̈`) is computably enumerable. -/
theorem rePred_freePreKA_binaryDouble_eq :
    REPred fun p : RegularExpression binaryCommSet.double.carrier ×
        RegularExpression binaryCommSet.double.carrier ↦
      FreePreKA.mk p.1 = FreePreKA.mk p.2 :=
  rePred_freePreKA_eq primrecRel_binaryDouble_comm

/-- Equality in `FreeKA binaryCommSet.double` (`𝒦Σ̈`) is computably enumerable. -/
theorem rePred_freeKA_binaryDouble_eq :
    REPred fun p : RegularExpression binaryCommSet.double.carrier ×
        RegularExpression binaryCommSet.double.carrier ↦
      FreeKA.mk p.1 = FreeKA.mk p.2 :=
  rePred_freeKA_eq primrecRel_binaryDouble_comm

end Papers.arxiv_2411_15979
