module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniil Kozhemiachenko and Liubov
   Vashentseva, "Non-contingecy in a paraconsistent setting", arXiv:2402.11249 (v1),
   https://arxiv.org/abs/2402.11249 (DOI: https://doi.org/10.1093/jigpal/jzac081). Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_11249.Defs
public import Papers.arxiv_2402_11249.Semantics
public import Papers.arxiv_2402_11249.Soundness
import Mathlib.Data.Nat.Pairing

/-!
# Completeness and Contraposition for $\mathbb{S}(\mathbf{K}^\blacktriangle_\mathbf{FDE})$

Formalization of completeness for the analytic cut calculus
$\mathbb{S}(\mathbf{K}^\blacktriangle_\mathbf{FDE})$, together with the cut-calculus
contraposition equivalence relating $\{\varphi; \mathfrak{t}, \chi; \overline{\mathfrak{t}}\}$ and
$\{\varphi; \overline{\mathfrak{f}}, \chi; \mathfrak{f}\}$ (Section 3.2 of
`main.tex`).

## Main declarations

- `ParaconsistentModal.not_provable_exists_completeOpenBranch`: every nonempty finite unprovable
  branch extends to a complete open branch via countable fair rule saturation over its subformulas.
- `ParaconsistentModal.not_provable_exists_model`,
  `ParaconsistentModal.not_provable_exists_model_univ`: every nonempty finite unprovable branch
  is realisable in a nonempty Kripke model (in `Type`, and lifted to any `Type w`).
- `ParaconsistentModal.afde_completeness`, `ParaconsistentModal.afde_completeness_at`,
  `ParaconsistentModal.provableSequent_iff_validSequent`,
  `ParaconsistentModal.provable_pair_iff_validSequent`: completeness and soundness-completeness
  equivalence for $\mathbb{S}(\mathbf{K}^\blacktriangle_\mathbf{FDE})$.
- `ParaconsistentModal.ke_contraposition`,
  `ParaconsistentModal.provableSequent_contraposition_iff`,
  `ParaconsistentModal.provable_pair_contraposition_iff`: closure equivalence between
  $\{w : \varphi; \mathfrak{t}, w : \chi; \overline{\mathfrak{t}}\}$ and
  $\{w : \varphi; \overline{\mathfrak{f}}, w : \chi; \mathfrak{f}\}$ and syntactic contraposition.
- `ParaconsistentModal.nonvacuity_provable_completeness_contraposition`: joint intended-domain
  witness tying completeness, soundness, contraposition, subformula property, and infinite models.

## Source correspondence

- `main.tex` (`\label{AFDEcompleteness}`):
  `not_provable_exists_completeOpenBranch`, `not_provable_exists_model`,
  `not_provable_exists_model_univ`, `afde_completeness`, `afde_completeness_at`,
  `provableSequent_iff_validSequent`, `provable_pair_iff_validSequent`.
- `main.tex` (`\label{KEtheorem:AFDEcontraposition}`):
  `ke_contraposition`, `provableSequent_contraposition_iff`, `provable_pair_contraposition_iff`.

-/

@[expose] public section

namespace Papers.arxiv_2402_11249

namespace ParaconsistentModal

section Saturation
universe u
variable {α : Type u}

private def branchSubformulaList (B₀ : List (BranchEntry α)) : List (TriFormula α) :=
  B₀.flatMap fun
    | .form _ ψ _ => ψ.subformulaList
    | .rel _ _ => []

private lemma mem_branchSubformulaList_of_mem {B₀ : List (BranchEntry α)} {w : ℕ}
    {ψ : TriFormula α} {v : ValLabel} (h : .form w ψ v ∈ B₀) :
    ψ ∈ branchSubformulaList B₀ :=
  List.mem_flatMap.mpr
    ⟨.form w ψ v, h, TriFormula.mem_subformulaList_iff.mpr (TriFormula.Subformula.refl ψ)⟩

private lemma branchSubformulaList_subformula_closed {B₀ : List (BranchEntry α)}
    {θ ψ : TriFormula α} (hψ : ψ ∈ branchSubformulaList B₀) (hθ : θ.Subformula ψ) :
    θ ∈ branchSubformulaList B₀ := by
  obtain ⟨e, he, hmem⟩ := List.mem_flatMap.mp hψ
  cases e with
  | rel _ _ => simp at hmem
  | form _ ψ₀ _ =>
    exact List.mem_flatMap.mpr ⟨_, he, TriFormula.mem_subformulaList_iff.mpr
      (TriFormula.Subformula.trans hθ (TriFormula.mem_subformulaList_iff.mp hmem))⟩

private def entryMaxWorld : BranchEntry α → ℕ
  | .form w _ _ => w
  | .rel w₁ w₂ => max w₁ w₂

private def listMaxWorld : List (BranchEntry α) → ℕ
  | [] => 0
  | e :: B => max (entryMaxWorld e) (listMaxWorld B)

private lemma le_listMaxWorld {B : List (BranchEntry α)} {e : BranchEntry α} {w : ℕ}
    (he : e ∈ B) (hm : e.mentions w) : w ≤ listMaxWorld B := by
  induction B with
  | nil => cases he
  | cons e' B' ih =>
    rcases List.mem_cons.mp he with rfl | hmem
    · cases e with
      | form _ _ _ =>
        exact le_trans (le_of_eq (BranchEntry.mentions_form_iff.mp hm)) (le_max_left _ _)
      | rel _ _ =>
        rcases BranchEntry.mentions_rel_iff.mp hm with rfl | rfl
        · exact le_trans (le_max_left _ _) (le_max_left _ _)
        · exact le_trans (le_max_right _ _) (le_max_left _ _)
    · exact le_trans (ih hmem) (le_max_right _ _)

private lemma freshIn_of_listMaxWorld_lt {B : List (BranchEntry α)} {k : ℕ}
    (hk : listMaxWorld B < k) : FreshIn B k := by
  intro ho
  obtain ⟨e, he, hm⟩ := occursIn_iff.mp ho
  exact absurd (le_listMaxWorld he hm) (not_le_of_gt hk)

private inductive SaturationOp : Type
  | negT | negF | negTBar | negFBar
  | andT | andFLeft | andFRight | andTBarLeft | andTBarRight | andFBar
  | orTLeft | orTRight | orF | orTBar | orFBarLeft | orFBarRight
  | triT | triT' | triB | triBPlus | triN | triNPlus | triF | analyticCut

private def opCode : SaturationOp → ℕ
  | .negT => 0 | .negF => 1 | .negTBar => 2 | .negFBar => 3
  | .andT => 4 | .andFLeft => 5 | .andFRight => 6 | .andTBarLeft => 7
  | .andTBarRight => 8 | .andFBar => 9
  | .orTLeft => 10 | .orTRight => 11 | .orF => 12 | .orTBar => 13
  | .orFBarLeft => 14 | .orFBarRight => 15
  | .triT => 16 | .triT' => 17 | .triB => 18 | .triBPlus => 19
  | .triN => 20 | .triNPlus => 21 | .triF => 22 | .analyticCut => 23

private def decodeOp : ℕ → SaturationOp
  | 0 => .negT | 1 => .negF | 2 => .negTBar | 3 => .negFBar
  | 4 => .andT | 5 => .andFLeft | 6 => .andFRight | 7 => .andTBarLeft
  | 8 => .andTBarRight | 9 => .andFBar
  | 10 => .orTLeft | 11 => .orTRight | 12 => .orF | 13 => .orTBar
  | 14 => .orFBarLeft | 15 => .orFBarRight
  | 16 => .triT | 17 => .triT' | 18 => .triB | 19 => .triBPlus
  | 20 => .triN | 21 => .triNPlus | 22 => .triF | _ => .analyticCut

private lemma decodeOp_opCode (op : SaturationOp) : decodeOp (opCode op) = op := by
  cases op <;> rfl

private structure SaturationTask where
  round : ℕ
  op : SaturationOp
  w₁ : ℕ
  w₂ : ℕ
  w₃ : ℕ
  idx : ℕ
  val : ValLabel

private def decodeVal : ℕ → ValLabel
  | 0 => .t
  | 1 => .f
  | 2 => .tBar
  | _ => .fBar

private def valCode : ValLabel → ℕ
  | .t => 0
  | .f => 1
  | .tBar => 2
  | .fBar => 3

private lemma decodeVal_valCode (v : ValLabel) : decodeVal (valCode v) = v := by
  cases v <;> rfl

private def encodeTask (t : SaturationTask) : ℕ :=
  Nat.pair t.round <| Nat.pair (opCode t.op) <| Nat.pair t.w₁ <| Nat.pair t.w₂ <|
    Nat.pair t.w₃ <| Nat.pair t.idx (valCode t.val)

private def decodeTask (n : ℕ) : SaturationTask :=
  let (round, r0) := Nat.unpair n
  let (oc, r1) := Nat.unpair r0
  let (w₁, r2) := Nat.unpair r1
  let (w₂, r3) := Nat.unpair r2
  let (w₃, r4) := Nat.unpair r3
  let (idx, vc) := Nat.unpair r4
  ⟨round, decodeOp oc, w₁, w₂, w₃, idx, decodeVal vc⟩

private lemma decodeTask_encodeTask (t : SaturationTask) : decodeTask (encodeTask t) = t := by
  cases t
  simp [encodeTask, decodeTask, Nat.unpair_pair, decodeOp_opCode, decodeVal_valCode]

private lemma round_le_encodeTask (t : SaturationTask) : t.round ≤ encodeTask t :=
  Nat.left_le_pair _ _

private inductive StepMove (B : List (BranchEntry α)) : Type u
  | stay : StepMove B
  | lin {Δ : List (BranchEntry α)} (hr : LinearRule B Δ) : StepMove B
  | branch {Δ₁ Δ₂ : List (BranchEntry α)} (hr : BranchRule B Δ₁ Δ₂) : StepMove B

private noncomputable def StepMove.apply {B : List (BranchEntry α)} :
    StepMove B → List (BranchEntry α)
  | .stay => B
  | .lin (Δ := Δ) _ => B ++ Δ
  | .branch (Δ₁ := Δ₁) (Δ₂ := Δ₂) _ =>
    @ite _ (Provable (B ++ Δ₁)) (Classical.propDecidable _) (B ++ Δ₂) (B ++ Δ₁)

private lemma StepMove.subset {B : List (BranchEntry α)} (m : StepMove B) {e : BranchEntry α}
    (he : e ∈ B) : e ∈ m.apply := by
  cases m with
  | stay => exact he
  | lin _ => exact List.mem_append_left _ he
  | branch _ =>
    dsimp only [StepMove.apply]
    split_ifs <;> exact List.mem_append_left _ he

private lemma StepMove.not_provable {B : List (BranchEntry α)} (m : StepMove B)
    (hnp : ¬ Provable B) : ¬ Provable m.apply := by
  classical
  cases m with
  | stay => exact hnp
  | lin hr =>
    intro h
    obtain ⟨t, ht⟩ := provable_iff.mp h
    exact hnp (provable_iff.mpr ⟨.step1 hr t, ht⟩)
  | branch hr =>
    dsimp only [StepMove.apply]
    split_ifs with h₁
    · intro h₂
      obtain ⟨t₁, ht₁⟩ := provable_iff.mp h₁
      obtain ⟨t₂, ht₂⟩ := provable_iff.mp h₂
      exact hnp (provable_iff.mpr ⟨.step2 hr t₁ t₂, CutTree.isClosed_step2.mpr ⟨ht₁, ht₂⟩⟩)
    · exact h₁

private lemma StepMove.subformula {L : List (TriFormula α)}
    (hL : ∀ {θ ψ : TriFormula α}, ψ ∈ L → θ.Subformula ψ → θ ∈ L)
    {B : List (BranchEntry α)} (hB : ∀ w ψ v, .form w ψ v ∈ B → ψ ∈ L)
    (m : StepMove B) : ∀ w ψ v, .form w ψ v ∈ m.apply → ψ ∈ L := by
  cases m with
  | stay => exact hB
  | lin hr => exact linearRule_subformula hL hB hr
  | branch hr =>
    dsimp only [StepMove.apply]
    split_ifs
    · exact (branchRule_subformula hL hB hr).2
    · exact (branchRule_subformula hL hB hr).1

private noncomputable def linIf {B Δ : List (BranchEntry α)} {P : Prop}
    (hr : P → LinearRule B Δ) : StepMove B :=
  @dite _ P (Classical.propDecidable P) (fun h ↦ .lin (hr h)) (fun _ ↦ .stay)

private lemma linIf_apply_of {B Δ : List (BranchEntry α)} {P : Prop}
    (hr : P → LinearRule B Δ) (hp : P) : (linIf hr).apply = B ++ Δ := by
  simp [linIf, hp, StepMove.apply]

private noncomputable def branchIf {B Δ₁ Δ₂ : List (BranchEntry α)} {P : Prop}
    (hr : P → BranchRule B Δ₁ Δ₂) : StepMove B :=
  @dite _ P (Classical.propDecidable P) (fun h ↦ .branch (hr h)) (fun _ ↦ .stay)

private lemma branchIf_apply_of {B Δ₁ Δ₂ : List (BranchEntry α)} {P : Prop}
    (hr : P → BranchRule B Δ₁ Δ₂) (hp : P) :
    (branchIf hr).apply = B ++ Δ₁ ∨ (branchIf hr).apply = B ++ Δ₂ := by
  simp only [branchIf, StepMove.apply, hp, ↓reduceDIte]
  split_ifs
  · exact .inr rfl
  · exact .inl rfl

private noncomputable def selectMove (L : List (TriFormula α)) (B : List (BranchEntry α))
    (t : SaturationTask) : StepMove B :=
  match t.op with
  | .negT => match L[t.idx]? with
    | some (.neg φ) => linIf (fun h : .form t.w₁ (.neg φ) .t ∈ B ↦ .negT h)
    | _ => .stay
  | .negF => match L[t.idx]? with
    | some (.neg φ) => linIf (fun h : .form t.w₁ (.neg φ) .f ∈ B ↦ .negF h)
    | _ => .stay
  | .negTBar => match L[t.idx]? with
    | some (.neg φ) => linIf (fun h : .form t.w₁ (.neg φ) .tBar ∈ B ↦ .negTBar h)
    | _ => .stay
  | .negFBar => match L[t.idx]? with
    | some (.neg φ) => linIf (fun h : .form t.w₁ (.neg φ) .fBar ∈ B ↦ .negFBar h)
    | _ => .stay
  | .andT => match L[t.idx]? with
    | some (.and φ₁ φ₂) => linIf (fun h : .form t.w₁ (.and φ₁ φ₂) .t ∈ B ↦ .andT h)
    | _ => .stay
  | .andFLeft => match L[t.idx]? with
    | some (.and φ₁ φ₂) =>
      linIf (fun h : .form t.w₁ (.and φ₁ φ₂) .f ∈ B ∧ .form t.w₁ φ₁ .fBar ∈ B ↦
        .andFLeft h.1 h.2)
    | _ => .stay
  | .andFRight => match L[t.idx]? with
    | some (.and φ₁ φ₂) =>
      linIf (fun h : .form t.w₁ (.and φ₁ φ₂) .f ∈ B ∧ .form t.w₁ φ₂ .fBar ∈ B ↦
        .andFRight h.1 h.2)
    | _ => .stay
  | .andTBarLeft => match L[t.idx]? with
    | some (.and φ₁ φ₂) =>
      linIf (fun h : .form t.w₁ (.and φ₁ φ₂) .tBar ∈ B ∧ .form t.w₁ φ₁ .t ∈ B ↦
        .andTBarLeft h.1 h.2)
    | _ => .stay
  | .andTBarRight => match L[t.idx]? with
    | some (.and φ₁ φ₂) =>
      linIf (fun h : .form t.w₁ (.and φ₁ φ₂) .tBar ∈ B ∧ .form t.w₁ φ₂ .t ∈ B ↦
        .andTBarRight h.1 h.2)
    | _ => .stay
  | .andFBar => match L[t.idx]? with
    | some (.and φ₁ φ₂) => linIf (fun h : .form t.w₁ (.and φ₁ φ₂) .fBar ∈ B ↦ .andFBar h)
    | _ => .stay
  | .orTLeft => match L[t.idx]? with
    | some (.or φ₁ φ₂) =>
      linIf (fun h : .form t.w₁ (.or φ₁ φ₂) .t ∈ B ∧ .form t.w₁ φ₁ .tBar ∈ B ↦
        .orTLeft h.1 h.2)
    | _ => .stay
  | .orTRight => match L[t.idx]? with
    | some (.or φ₁ φ₂) =>
      linIf (fun h : .form t.w₁ (.or φ₁ φ₂) .t ∈ B ∧ .form t.w₁ φ₂ .tBar ∈ B ↦
        .orTRight h.1 h.2)
    | _ => .stay
  | .orF => match L[t.idx]? with
    | some (.or φ₁ φ₂) => linIf (fun h : .form t.w₁ (.or φ₁ φ₂) .f ∈ B ↦ .orF h)
    | _ => .stay
  | .orTBar => match L[t.idx]? with
    | some (.or φ₁ φ₂) => linIf (fun h : .form t.w₁ (.or φ₁ φ₂) .tBar ∈ B ↦ .orTBar h)
    | _ => .stay
  | .orFBarLeft => match L[t.idx]? with
    | some (.or φ₁ φ₂) =>
      linIf (fun h : .form t.w₁ (.or φ₁ φ₂) .fBar ∈ B ∧ .form t.w₁ φ₁ .f ∈ B ↦
        .orFBarLeft h.1 h.2)
    | _ => .stay
  | .orFBarRight => match L[t.idx]? with
    | some (.or φ₁ φ₂) =>
      linIf (fun h : .form t.w₁ (.or φ₁ φ₂) .fBar ∈ B ∧ .form t.w₁ φ₂ .f ∈ B ↦
        .orFBarRight h.1 h.2)
    | _ => .stay
  | .triT => match L[t.idx]? with
    | some (.tri φ) =>
      linIf (fun h : .form t.w₁ (.tri φ) .t ∈ B ∧ .form t.w₁ (.tri φ) .fBar ∈ B ∧
          .rel t.w₁ t.w₂ ∈ B ∧ .form t.w₂ φ t.val ∈ B ↦
        .triT h.1 h.2.1 h.2.2.1 h.2.2.2)
    | _ => .stay
  | .triT' => match L[t.idx]? with
    | some (.tri φ) =>
      linIf (fun h : .form t.w₁ (.tri φ) .t ∈ B ∧ .form t.w₁ (.tri φ) .fBar ∈ B ∧
          .rel t.w₁ t.w₂ ∈ B ∧ .rel t.w₁ t.w₃ ∈ B ∧ .form t.w₂ φ t.val ∈ B ∧
          .form t.w₂ φ t.val.conj.inv ∈ B ↦
        .triT' h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2)
    | _ => .stay
  | .triB => match L[t.idx]? with
    | some (.tri φ) =>
      linIf (fun h : .form t.w₁ (.tri φ) .t ∈ B ∧ .form t.w₁ (.tri φ) .f ∈ B ∧
          .rel t.w₁ t.w₂ ∈ B ↦
        .triB h.1 h.2.1 h.2.2)
    | _ => .stay
  | .triBPlus => match L[t.idx]? with
    | some (.tri φ) =>
      linIf (fun h : .form t.w₁ (.tri φ) .t ∈ B ∧ .form t.w₁ (.tri φ) .f ∈ B ↦
        .triBPlus h.1 h.2 (freshIn_of_listMaxWorld_lt (Nat.lt_succ_self _)))
    | _ => .stay
  | .triN => match L[t.idx]? with
    | some (.tri φ) =>
      linIf (fun h : .form t.w₁ (.tri φ) .tBar ∈ B ∧ .form t.w₁ (.tri φ) .fBar ∈ B ∧
          .rel t.w₁ t.w₂ ∈ B ↦
        .triN h.1 h.2.1 h.2.2)
    | _ => .stay
  | .triNPlus => match L[t.idx]? with
    | some (.tri φ) =>
      linIf (fun h : .form t.w₁ (.tri φ) .tBar ∈ B ∧ .form t.w₁ (.tri φ) .fBar ∈ B ↦
        .triNPlus h.1 h.2 (freshIn_of_listMaxWorld_lt (Nat.lt_succ_self _)))
    | _ => .stay
  | .triF => match L[t.idx]? with
    | some (.tri φ) =>
      branchIf (fun h : .form t.w₁ (.tri φ) .f ∈ B ∧ .form t.w₁ (.tri φ) .tBar ∈ B ↦
        .triF h.1 h.2
          (freshIn_of_listMaxWorld_lt (Nat.lt_succ_self _))
          (freshIn_of_listMaxWorld_lt (Nat.lt_succ_of_lt (Nat.lt_succ_self _)))
          (by omega))
    | _ => .stay
  | .analyticCut => match L[t.idx]? with
    | some φ =>
      branchIf (fun h : (∃ w' ψ v', .form w' ψ v' ∈ B ∧ φ.Subformula ψ) ∧ OccursIn B t.w₁ ↦
        .analyticCut (v := t.val) h.1 h.2)
    | _ => .stay

private noncomputable def satChain (B₀ : List (BranchEntry α)) : ℕ → List (BranchEntry α)
  | 0 => B₀
  | n + 1 => (selectMove (branchSubformulaList B₀) (satChain B₀ n) (decodeTask n)).apply

private def satLimit (B₀ : List (BranchEntry α)) : Set (BranchEntry α) :=
  {e | ∃ n : ℕ, e ∈ satChain B₀ n}

private lemma satChain_monotone {B₀ : List (BranchEntry α)} {m n : ℕ} (hmn : m ≤ n) :
    ∀ {e : BranchEntry α}, e ∈ satChain B₀ m → e ∈ satChain B₀ n := by
  induction n with
  | zero =>
    obtain rfl : m = 0 := Nat.le_zero.mp hmn
    intro _ he; exact he
  | succ k ih =>
    intro e he
    rcases Nat.le_succ_iff.mp hmn with hm | rfl
    · exact StepMove.subset _ (ih hm he)
    · exact he

private lemma satChain_not_provable {B₀ : List (BranchEntry α)} (hnp : ¬ Provable B₀) :
    ∀ n : ℕ, ¬ Provable (satChain B₀ n)
  | 0 => hnp
  | n + 1 => StepMove.not_provable _ (satChain_not_provable hnp n)

private lemma satChain_subformula {B₀ : List (BranchEntry α)} :
    ∀ (n : ℕ) (w : ℕ) (ψ : TriFormula α) (v : ValLabel),
      .form w ψ v ∈ satChain B₀ n → ψ ∈ branchSubformulaList B₀
  | 0, _, _, _, h => mem_branchSubformulaList_of_mem h
  | n + 1, w, ψ, v, h =>
    StepMove.subformula branchSubformulaList_subformula_closed (satChain_subformula n) _ w ψ v h

private lemma mem_satLimit_subformulaList {B₀ : List (BranchEntry α)} {w : ℕ}
    {ψ : TriFormula α} {v : ValLabel} (h : .form w ψ v ∈ satLimit B₀) :
    ∃ idx : ℕ, (branchSubformulaList B₀)[idx]? = some ψ := by
  obtain ⟨n, hn⟩ := h
  exact List.mem_iff_getElem?.mp (satChain_subformula n w ψ v hn)

private lemma mem_satLimit_of_apply {B₀ : List (BranchEntry α)} {t : SaturationTask}
    {e : BranchEntry α}
    (h : e ∈ (selectMove (branchSubformulaList B₀) (satChain B₀ (encodeTask t)) t).apply) :
    e ∈ satLimit B₀ :=
  ⟨encodeTask t + 1, by
    change e ∈ (selectMove (branchSubformulaList B₀) (satChain B₀ (encodeTask t))
      (decodeTask (encodeTask t))).apply
    rw [decodeTask_encodeTask]
    exact h⟩

private lemma subset_satLimit_of_apply {B₀ : List (BranchEntry α)} {t : SaturationTask}
    {Δ : List (BranchEntry α)}
    (h : (selectMove (branchSubformulaList B₀) (satChain B₀ (encodeTask t)) t).apply =
      satChain B₀ (encodeTask t) ++ Δ) :
    ∀ e ∈ Δ, e ∈ satLimit B₀ :=
  fun _ he ↦ mem_satLimit_of_apply (h ▸ List.mem_append_right _ he)

private lemma pair_stages {B₀ : List (BranchEntry α)} {e₁ e₂ : BranchEntry α}
    (h₁ : e₁ ∈ satLimit B₀) (h₂ : e₂ ∈ satLimit B₀) :
    ∃ N : ℕ, e₁ ∈ satChain B₀ N ∧ e₂ ∈ satChain B₀ N := by
  obtain ⟨n₁, hn₁⟩ := h₁
  obtain ⟨n₂, hn₂⟩ := h₂
  exact ⟨max n₁ n₂, satChain_monotone (le_max_left _ _) hn₁,
    satChain_monotone (le_max_right _ _) hn₂⟩

private lemma triple_stages {B₀ : List (BranchEntry α)} {e₁ e₂ e₃ : BranchEntry α}
    (h₁ : e₁ ∈ satLimit B₀) (h₂ : e₂ ∈ satLimit B₀) (h₃ : e₃ ∈ satLimit B₀) :
    ∃ N : ℕ, e₁ ∈ satChain B₀ N ∧ e₂ ∈ satChain B₀ N ∧ e₃ ∈ satChain B₀ N := by
  obtain ⟨n₁₂, h1, h2⟩ := pair_stages h₁ h₂
  obtain ⟨n₃, hn₃⟩ := h₃
  exact ⟨max n₁₂ n₃, satChain_monotone (le_max_left _ _) h1,
    satChain_monotone (le_max_left _ _) h2, satChain_monotone (le_max_right _ _) hn₃⟩

private lemma quad_stages {B₀ : List (BranchEntry α)} {e₁ e₂ e₃ e₄ : BranchEntry α}
    (h₁ : e₁ ∈ satLimit B₀) (h₂ : e₂ ∈ satLimit B₀)
    (h₃ : e₃ ∈ satLimit B₀) (h₄ : e₄ ∈ satLimit B₀) :
    ∃ N : ℕ, e₁ ∈ satChain B₀ N ∧ e₂ ∈ satChain B₀ N ∧
      e₃ ∈ satChain B₀ N ∧ e₄ ∈ satChain B₀ N := by
  obtain ⟨n₁, h1, h2, h3⟩ := triple_stages h₁ h₂ h₃
  obtain ⟨n₄, hn₄⟩ := h₄
  exact ⟨max n₁ n₄, satChain_monotone (le_max_left _ _) h1,
    satChain_monotone (le_max_left _ _) h2, satChain_monotone (le_max_left _ _) h3,
    satChain_monotone (le_max_right _ _) hn₄⟩

private lemma six_stages {B₀ : List (BranchEntry α)} {e₁ e₂ e₃ e₄ e₅ e₆ : BranchEntry α}
    (h₁ : e₁ ∈ satLimit B₀) (h₂ : e₂ ∈ satLimit B₀) (h₃ : e₃ ∈ satLimit B₀)
    (h₄ : e₄ ∈ satLimit B₀) (h₅ : e₅ ∈ satLimit B₀) (h₆ : e₆ ∈ satLimit B₀) :
    ∃ N : ℕ, e₁ ∈ satChain B₀ N ∧ e₂ ∈ satChain B₀ N ∧ e₃ ∈ satChain B₀ N ∧
      e₄ ∈ satChain B₀ N ∧ e₅ ∈ satChain B₀ N ∧ e₆ ∈ satChain B₀ N := by
  obtain ⟨n₁, h1, h2, h3, h4⟩ := quad_stages h₁ h₂ h₃ h₄
  obtain ⟨n₂, h5, h6⟩ := pair_stages h₅ h₆
  exact ⟨max n₁ n₂, satChain_monotone (le_max_left _ _) h1,
    satChain_monotone (le_max_left _ _) h2, satChain_monotone (le_max_left _ _) h3,
    satChain_monotone (le_max_left _ _) h4, satChain_monotone (le_max_right _ _) h5,
    satChain_monotone (le_max_right _ _) h6⟩

private lemma stage1_lin {B₀ : List (BranchEntry α)} {w : ℕ} {φ : TriFormula α} {v : ValLabel}
    (h1 : .form w φ v ∈ satLimit B₀) (make : ℕ → ℕ → SaturationTask)
    (hround : ∀ N idx, (make N idx).round = N) {Δ : List (BranchEntry α)}
    (hstep : ∀ N idx, (branchSubformulaList B₀)[idx]? = some φ →
      .form w φ v ∈ satChain B₀ (encodeTask (make N idx)) →
      (selectMove (branchSubformulaList B₀)
        (satChain B₀ (encodeTask (make N idx))) (make N idx)).apply =
          satChain B₀ (encodeTask (make N idx)) ++ Δ) :
    ∀ e ∈ Δ, e ∈ satLimit B₀ := by
  obtain ⟨idx, hidx⟩ := mem_satLimit_subformulaList h1
  obtain ⟨N, hN⟩ := h1
  have hr : N ≤ encodeTask (make N idx) := by
    simpa [hround N idx] using round_le_encodeTask (make N idx)
  exact subset_satLimit_of_apply (hstep N idx hidx (satChain_monotone hr hN))

private lemma stage2_lin {B₀ : List (BranchEntry α)} {w : ℕ} {φ : TriFormula α} {v : ValLabel}
    {e₂ : BranchEntry α} (h1 : .form w φ v ∈ satLimit B₀) (h2 : e₂ ∈ satLimit B₀)
    (make : ℕ → ℕ → SaturationTask) (hround : ∀ N idx, (make N idx).round = N)
    {Δ : List (BranchEntry α)}
    (hstep : ∀ N idx, (branchSubformulaList B₀)[idx]? = some φ →
      .form w φ v ∈ satChain B₀ (encodeTask (make N idx)) →
      e₂ ∈ satChain B₀ (encodeTask (make N idx)) →
      (selectMove (branchSubformulaList B₀)
        (satChain B₀ (encodeTask (make N idx))) (make N idx)).apply =
          satChain B₀ (encodeTask (make N idx)) ++ Δ) :
    ∀ e ∈ Δ, e ∈ satLimit B₀ := by
  obtain ⟨idx, hidx⟩ := mem_satLimit_subformulaList h1
  obtain ⟨N, hn1, hn2⟩ := pair_stages h1 h2
  have hr : N ≤ encodeTask (make N idx) := by
    simpa [hround N idx] using round_le_encodeTask (make N idx)
  exact subset_satLimit_of_apply
    (hstep N idx hidx (satChain_monotone hr hn1) (satChain_monotone hr hn2))

private lemma stage3_lin {B₀ : List (BranchEntry α)} {w : ℕ} {φ : TriFormula α} {v : ValLabel}
    {e₂ e₃ : BranchEntry α} (h1 : .form w φ v ∈ satLimit B₀) (h2 : e₂ ∈ satLimit B₀)
    (h3 : e₃ ∈ satLimit B₀) (make : ℕ → ℕ → SaturationTask)
    (hround : ∀ N idx, (make N idx).round = N) {Δ : List (BranchEntry α)}
    (hstep : ∀ N idx, (branchSubformulaList B₀)[idx]? = some φ →
      .form w φ v ∈ satChain B₀ (encodeTask (make N idx)) →
      e₂ ∈ satChain B₀ (encodeTask (make N idx)) →
      e₃ ∈ satChain B₀ (encodeTask (make N idx)) →
      (selectMove (branchSubformulaList B₀)
        (satChain B₀ (encodeTask (make N idx))) (make N idx)).apply =
          satChain B₀ (encodeTask (make N idx)) ++ Δ) :
    ∀ e ∈ Δ, e ∈ satLimit B₀ := by
  obtain ⟨idx, hidx⟩ := mem_satLimit_subformulaList h1
  obtain ⟨N, hn1, hn2, hn3⟩ := triple_stages h1 h2 h3
  have hr : N ≤ encodeTask (make N idx) := by
    simpa [hround N idx] using round_le_encodeTask (make N idx)
  exact subset_satLimit_of_apply (hstep N idx hidx
    (satChain_monotone hr hn1) (satChain_monotone hr hn2) (satChain_monotone hr hn3))

private lemma satLimit_completeOpenBranch {B₀ : List (BranchEntry α)}
    (hne : B₀ ≠ []) (hnp : ¬ Provable B₀) : CompleteOpenBranch (satLimit B₀) := by
  refine
    { nonempty := ?_
      not_closed := ?_
      negT := ?_
      negF := ?_
      negTBar := ?_
      negFBar := ?_
      andT := ?_
      andFLeft := ?_
      andFRight := ?_
      andTBarLeft := ?_
      andTBarRight := ?_
      andFBar := ?_
      orTLeft := ?_
      orTRight := ?_
      orF := ?_
      orTBar := ?_
      orFBarLeft := ?_
      orFBarRight := ?_
      triT := ?_
      triT' := ?_
      triB := ?_
      triBPlus := ?_
      triN := ?_
      triNPlus := ?_
      triF := ?_
      analyticCut := ?_ }
  · obtain ⟨e, he⟩ := List.exists_mem_of_ne_nil B₀ hne
    exact ⟨e, 0, he⟩
  · intro hc
    obtain ⟨w, φ, v, h1, h2⟩ := branchClosedSet_iff.mp hc
    obtain ⟨N, hn1, hn2⟩ := pair_stages h1 h2
    exact satChain_not_provable hnp N
      (provable_iff.mpr ⟨.leaf, branchClosed_iff.mpr ⟨w, φ, v, hn1, hn2⟩⟩)
  · intro w φ h1
    exact stage1_lin h1 (fun N idx ↦ ⟨N, .negT, w, 0, 0, idx, .t⟩) (fun _ _ ↦ rfl)
      (fun _ _ hidx hs ↦ by dsimp only [selectMove]; rw [hidx]; exact linIf_apply_of _ hs)
      _ (by simp)
  · intro w φ h1
    exact stage1_lin h1 (fun N idx ↦ ⟨N, .negF, w, 0, 0, idx, .t⟩) (fun _ _ ↦ rfl)
      (fun _ _ hidx hs ↦ by dsimp only [selectMove]; rw [hidx]; exact linIf_apply_of _ hs)
      _ (by simp)
  · intro w φ h1
    exact stage1_lin h1 (fun N idx ↦ ⟨N, .negTBar, w, 0, 0, idx, .t⟩) (fun _ _ ↦ rfl)
      (fun _ _ hidx hs ↦ by dsimp only [selectMove]; rw [hidx]; exact linIf_apply_of _ hs)
      _ (by simp)
  · intro w φ h1
    exact stage1_lin h1 (fun N idx ↦ ⟨N, .negFBar, w, 0, 0, idx, .t⟩) (fun _ _ ↦ rfl)
      (fun _ _ hidx hs ↦ by dsimp only [selectMove]; rw [hidx]; exact linIf_apply_of _ hs)
      _ (by simp)
  · intro w φ₁ φ₂ h1
    have hΔ := stage1_lin h1 (fun N idx ↦ ⟨N, .andT, w, 0, 0, idx, .t⟩) (fun _ _ ↦ rfl)
      (fun _ _ hidx hs ↦ by dsimp only [selectMove]; rw [hidx]; exact linIf_apply_of _ hs)
    exact ⟨hΔ _ (by simp), hΔ _ (by simp)⟩
  · intro w φ₁ φ₂ h1 h2
    exact stage2_lin h1 h2 (fun N idx ↦ ⟨N, .andFLeft, w, 0, 0, idx, .t⟩) (fun _ _ ↦ rfl)
      (fun _ _ hidx hs1 hs2 ↦ by
        dsimp only [selectMove]; rw [hidx]; exact linIf_apply_of _ ⟨hs1, hs2⟩) _ (by simp)
  · intro w φ₁ φ₂ h1 h2
    exact stage2_lin h1 h2 (fun N idx ↦ ⟨N, .andFRight, w, 0, 0, idx, .t⟩) (fun _ _ ↦ rfl)
      (fun _ _ hidx hs1 hs2 ↦ by
        dsimp only [selectMove]; rw [hidx]; exact linIf_apply_of _ ⟨hs1, hs2⟩) _ (by simp)
  · intro w φ₁ φ₂ h1 h2
    exact stage2_lin h1 h2 (fun N idx ↦ ⟨N, .andTBarLeft, w, 0, 0, idx, .t⟩) (fun _ _ ↦ rfl)
      (fun _ _ hidx hs1 hs2 ↦ by
        dsimp only [selectMove]; rw [hidx]; exact linIf_apply_of _ ⟨hs1, hs2⟩) _ (by simp)
  · intro w φ₁ φ₂ h1 h2
    exact stage2_lin h1 h2 (fun N idx ↦ ⟨N, .andTBarRight, w, 0, 0, idx, .t⟩) (fun _ _ ↦ rfl)
      (fun _ _ hidx hs1 hs2 ↦ by
        dsimp only [selectMove]; rw [hidx]; exact linIf_apply_of _ ⟨hs1, hs2⟩) _ (by simp)
  · intro w φ₁ φ₂ h1
    have hΔ := stage1_lin h1 (fun N idx ↦ ⟨N, .andFBar, w, 0, 0, idx, .t⟩) (fun _ _ ↦ rfl)
      (fun _ _ hidx hs ↦ by dsimp only [selectMove]; rw [hidx]; exact linIf_apply_of _ hs)
    exact ⟨hΔ _ (by simp), hΔ _ (by simp)⟩
  · intro w φ₁ φ₂ h1 h2
    exact stage2_lin h1 h2 (fun N idx ↦ ⟨N, .orTLeft, w, 0, 0, idx, .t⟩) (fun _ _ ↦ rfl)
      (fun _ _ hidx hs1 hs2 ↦ by
        dsimp only [selectMove]; rw [hidx]; exact linIf_apply_of _ ⟨hs1, hs2⟩) _ (by simp)
  · intro w φ₁ φ₂ h1 h2
    exact stage2_lin h1 h2 (fun N idx ↦ ⟨N, .orTRight, w, 0, 0, idx, .t⟩) (fun _ _ ↦ rfl)
      (fun _ _ hidx hs1 hs2 ↦ by
        dsimp only [selectMove]; rw [hidx]; exact linIf_apply_of _ ⟨hs1, hs2⟩) _ (by simp)
  · intro w φ₁ φ₂ h1
    have hΔ := stage1_lin h1 (fun N idx ↦ ⟨N, .orF, w, 0, 0, idx, .t⟩) (fun _ _ ↦ rfl)
      (fun _ _ hidx hs ↦ by dsimp only [selectMove]; rw [hidx]; exact linIf_apply_of _ hs)
    exact ⟨hΔ _ (by simp), hΔ _ (by simp)⟩
  · intro w φ₁ φ₂ h1
    have hΔ := stage1_lin h1 (fun N idx ↦ ⟨N, .orTBar, w, 0, 0, idx, .t⟩) (fun _ _ ↦ rfl)
      (fun _ _ hidx hs ↦ by dsimp only [selectMove]; rw [hidx]; exact linIf_apply_of _ hs)
    exact ⟨hΔ _ (by simp), hΔ _ (by simp)⟩
  · intro w φ₁ φ₂ h1 h2
    exact stage2_lin h1 h2 (fun N idx ↦ ⟨N, .orFBarLeft, w, 0, 0, idx, .t⟩) (fun _ _ ↦ rfl)
      (fun _ _ hidx hs1 hs2 ↦ by
        dsimp only [selectMove]; rw [hidx]; exact linIf_apply_of _ ⟨hs1, hs2⟩) _ (by simp)
  · intro w φ₁ φ₂ h1 h2
    exact stage2_lin h1 h2 (fun N idx ↦ ⟨N, .orFBarRight, w, 0, 0, idx, .t⟩) (fun _ _ ↦ rfl)
      (fun _ _ hidx hs1 hs2 ↦ by
        dsimp only [selectMove]; rw [hidx]; exact linIf_apply_of _ ⟨hs1, hs2⟩) _ (by simp)
  · intro wᵢ wⱼ φ v h1 h2 hrel hv
    obtain ⟨idx, hidx⟩ := mem_satLimit_subformulaList h1
    obtain ⟨N, hn1, hn2, hn3, hn4⟩ := quad_stages h1 h2 hrel hv
    let t : SaturationTask := ⟨N, .triT, wᵢ, wⱼ, 0, idx, v⟩
    have hr := round_le_encodeTask t
    have hΔ := subset_satLimit_of_apply (t := t) (by
      dsimp only [selectMove, t]; rw [hidx]
      exact linIf_apply_of _ ⟨satChain_monotone hr hn1, satChain_monotone hr hn2,
        satChain_monotone hr hn3, satChain_monotone hr hn4⟩)
    exact hΔ _ (by simp)
  · intro wᵢ w₁ w₂ φ v h1 h2 hr1 hr2 hv1 hv2
    obtain ⟨idx, hidx⟩ := mem_satLimit_subformulaList h1
    obtain ⟨N, hn1, hn2, hn3, hn4, hn5, hn6⟩ := six_stages h1 h2 hr1 hr2 hv1 hv2
    let t : SaturationTask := ⟨N, .triT', wᵢ, w₁, w₂, idx, v⟩
    have hr := round_le_encodeTask t
    have hΔ := subset_satLimit_of_apply (t := t) (by
      dsimp only [selectMove, t]; rw [hidx]
      exact linIf_apply_of _ ⟨satChain_monotone hr hn1, satChain_monotone hr hn2,
        satChain_monotone hr hn3, satChain_monotone hr hn4,
        satChain_monotone hr hn5, satChain_monotone hr hn6⟩)
    exact ⟨hΔ _ (by simp), hΔ _ (by simp)⟩
  · intro wᵢ wⱼ φ h1 h2 hrel
    have hΔ := stage3_lin h1 h2 hrel (fun N idx ↦ ⟨N, .triB, wᵢ, wⱼ, 0, idx, .t⟩) (fun _ _ ↦ rfl)
      (fun _ _ hidx hs1 hs2 hs3 ↦ by
        dsimp only [selectMove]; rw [hidx]; exact linIf_apply_of _ ⟨hs1, hs2, hs3⟩)
    exact ⟨hΔ _ (by simp), hΔ _ (by simp)⟩
  · intro wᵢ φ h1 h2
    obtain ⟨idx, hidx⟩ := mem_satLimit_subformulaList h1
    obtain ⟨N, hn1, hn2⟩ := pair_stages h1 h2
    let t : SaturationTask := ⟨N, .triBPlus, wᵢ, 0, 0, idx, .t⟩
    have hr := round_le_encodeTask t
    have hΔ := subset_satLimit_of_apply (t := t) (by
      dsimp only [selectMove, t]; rw [hidx]
      exact linIf_apply_of _ ⟨satChain_monotone hr hn1, satChain_monotone hr hn2⟩)
    exact ⟨_, hΔ _ List.mem_cons_self,
      hΔ _ (List.mem_cons_of_mem _ List.mem_cons_self),
      hΔ _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))⟩
  · intro wᵢ wⱼ φ h1 h2 hrel
    have hΔ := stage3_lin h1 h2 hrel (fun N idx ↦ ⟨N, .triN, wᵢ, wⱼ, 0, idx, .t⟩) (fun _ _ ↦ rfl)
      (fun _ _ hidx hs1 hs2 hs3 ↦ by
        dsimp only [selectMove]; rw [hidx]; exact linIf_apply_of _ ⟨hs1, hs2, hs3⟩)
    exact ⟨hΔ _ (by simp), hΔ _ (by simp)⟩
  · intro wᵢ φ h1 h2
    obtain ⟨idx, hidx⟩ := mem_satLimit_subformulaList h1
    obtain ⟨N, hn1, hn2⟩ := pair_stages h1 h2
    let t : SaturationTask := ⟨N, .triNPlus, wᵢ, 0, 0, idx, .t⟩
    have hr := round_le_encodeTask t
    have hΔ := subset_satLimit_of_apply (t := t) (by
      dsimp only [selectMove, t]; rw [hidx]
      exact linIf_apply_of _ ⟨satChain_monotone hr hn1, satChain_monotone hr hn2⟩)
    exact ⟨_, hΔ _ List.mem_cons_self,
      hΔ _ (List.mem_cons_of_mem _ List.mem_cons_self),
      hΔ _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))⟩
  · intro wᵢ φ h1 h2
    obtain ⟨idx, hidx⟩ := mem_satLimit_subformulaList h1
    obtain ⟨N, hn1, hn2⟩ := pair_stages h1 h2
    let t : SaturationTask := ⟨N, .triF, wᵢ, 0, 0, idx, .t⟩
    let s := encodeTask t
    let k₁ := listMaxWorld (satChain B₀ s) + 1
    let k₂ := listMaxWorld (satChain B₀ s) + 2
    have hr := round_le_encodeTask t
    have hbr : (selectMove (branchSubformulaList B₀) (satChain B₀ s) t).apply =
          satChain B₀ s ++ [.rel wᵢ k₁, .rel wᵢ k₂, .form k₁ φ .t, .form k₂ φ .tBar] ∨
        (selectMove (branchSubformulaList B₀) (satChain B₀ s) t).apply =
          satChain B₀ s ++ [.rel wᵢ k₁, .rel wᵢ k₂, .form k₁ φ .f, .form k₂ φ .fBar] := by
      dsimp only [selectMove, t]; rw [hidx]
      exact branchIf_apply_of _ ⟨satChain_monotone hr hn1, satChain_monotone hr hn2⟩
    rcases hbr with heq | heq
    · have hΔ := subset_satLimit_of_apply (t := t) heq
      exact ⟨k₁, k₂, by omega, hΔ _ (by simp), hΔ _ (by simp),
        .inl ⟨hΔ _ (by simp), hΔ _ (by simp)⟩⟩
    · have hΔ := subset_satLimit_of_apply (t := t) heq
      exact ⟨k₁, k₂, by omega, hΔ _ (by simp), hΔ _ (by simp),
        .inr ⟨hΔ _ (by simp), hΔ _ (by simp)⟩⟩
  · intro w w' φ ψ v' v ho hmem hsub
    obtain ⟨e, heB, hm⟩ := occursInSet_iff.mp ho
    obtain ⟨n₁, hn1⟩ := heB
    obtain ⟨n₂, hn2⟩ := hmem
    obtain ⟨idx, hidx⟩ := List.mem_iff_getElem?.mp
      (branchSubformulaList_subformula_closed (satChain_subformula n₂ w' ψ v' hn2) hsub)
    let t : SaturationTask := ⟨max n₁ n₂, .analyticCut, w, 0, 0, idx, v⟩
    have hbr : (selectMove (branchSubformulaList B₀) (satChain B₀ (encodeTask t)) t).apply =
          satChain B₀ (encodeTask t) ++ [.form w φ v] ∨
        (selectMove (branchSubformulaList B₀) (satChain B₀ (encodeTask t)) t).apply =
          satChain B₀ (encodeTask t) ++ [.form w φ v.conj] := by
      dsimp only [selectMove, t]; rw [hidx]
      exact branchIf_apply_of _
        ⟨⟨w', ψ, v', satChain_monotone (le_trans (le_max_right _ _) (round_le_encodeTask t)) hn2,
            hsub⟩,
          occursIn_iff.mpr ⟨e,
            satChain_monotone (le_trans (le_max_left _ _) (round_le_encodeTask t)) hn1, hm⟩⟩
    rcases hbr with heq | heq
    · exact .inl (subset_satLimit_of_apply (t := t) heq _ (by simp))
    · exact .inr (subset_satLimit_of_apply (t := t) heq _ (by simp))

end Saturation

section CompletenessAndContraposition
universe u w
variable {α : Type u}

/-- Every nonempty finite unprovable branch in $\mathbb{S}(\mathbf{K}^\blacktriangle_\mathbf{FDE})$
extends to a complete open branch. -/
theorem not_provable_exists_completeOpenBranch {B₀ : List (BranchEntry α)}
    (hne : B₀ ≠ []) (hnp : ¬ Provable B₀) :
    ∃ B : Set (BranchEntry α), CompleteOpenBranch B ∧ ∀ e ∈ B₀, e ∈ B :=
  ⟨satLimit B₀, satLimit_completeOpenBranch hne hnp, fun _ he ↦ ⟨0, he⟩⟩

/-- Every nonempty finite unprovable branch in $\mathbb{S}(\mathbf{K}^\blacktriangle_\mathbf{FDE})$
is realisable in a nonempty Kripke model over `Type`. -/
theorem not_provable_exists_model {B₀ : List (BranchEntry α)}
    (hne : B₀ ≠ []) (hnp : ¬ Provable B₀) :
    ∃ (W : Type) (_ : Nonempty W) (R : SetRel W W) (vPlus vMinus : α → Set W) (I : ℕ → W),
      Realises R vPlus vMinus I B₀ := by
  obtain ⟨B, hB, hsub⟩ := not_provable_exists_completeOpenBranch hne hnp
  refine ⟨branchWorlds B, hB.nonempty_branchWorlds, branchRel B, branchValPlus B,
    branchValMinus B, hB.branchAssignment, ?_⟩
  rw [realises_iff]
  exact fun e he ↦ realisesSet_iff.mp hB.realisesSet_branchModel e (hsub e he)

/-- Every nonempty finite unprovable branch in $\mathbb{S}(\mathbf{K}^\blacktriangle_\mathbf{FDE})$
is realisable in a nonempty Kripke model in any universe `Type w`. -/
theorem not_provable_exists_model_univ {B₀ : List (BranchEntry α)}
    (hne : B₀ ≠ []) (hnp : ¬ Provable B₀) :
    ∃ (W : Type w) (_ : Nonempty W) (R : SetRel W W) (vPlus vMinus : α → Set W) (I : ℕ → W),
      Realises R vPlus vMinus I B₀ := by
  obtain ⟨W, inst, R, vPlus, vMinus, I, hR⟩ := not_provable_exists_model hne hnp
  let _ := inst
  refine ⟨ULift.{w} W, ⟨ULift.up (Classical.arbitrary W)⟩,
    Prod.map ULift.down.{w} ULift.down.{w} ⁻¹' R,
    fun a ↦ ULift.down.{w} ⁻¹' vPlus a, fun a ↦ ULift.down.{w} ⁻¹' vMinus a,
    fun n ↦ ULift.up.{w} (I n), ?_⟩
  rw [realises_iff] at hR ⊢
  intro e he
  have hs := hR e he
  cases e with
  | form k φ v =>
    cases v
    · exact (TriFormula.sat_ulift_iff.{u, 0, w} R vPlus vMinus (I k) φ).mpr hs
    · exact (TriFormula.fals_ulift_iff.{u, 0, w} R vPlus vMinus (I k) φ).mpr hs
    · exact mt (TriFormula.sat_ulift_iff.{u, 0, w} R vPlus vMinus (I k) φ).mp hs
    · exact mt (TriFormula.fals_ulift_iff.{u, 0, w} R vPlus vMinus (I k) φ).mp hs
  | rel k₁ k₂ => exact hs

/-- Completeness of $\mathbb{S}(\mathbf{K}^\blacktriangle_\mathbf{FDE})$: every
$\mathbf{K}^\blacktriangle_\mathbf{FDE}$-valid sequent $\varphi \vdash \chi$ has a closed
proof tree rooted at $\{0 : \varphi; \mathfrak{t}, 0 : \chi; \overline{\mathfrak{t}}\}$. -/
theorem afde_completeness {φ χ : TriFormula α}
    (h : TriFormula.ValidSequent.{u, w} φ χ) : ProvableSequent φ χ := by
  by_contra hnp
  obtain ⟨W, inst, R, vPlus, vMinus, I, hR⟩ :=
    not_provable_exists_model (α := α) (by simp : [.form 0 φ .t, .form 0 χ .tBar] ≠ [])
      (fun h' ↦ hnp (provableSequent_iff.mpr h'))
  let _ := inst
  rw [realises_iff] at hR
  have hφ : φ.Sat R vPlus vMinus (I 0) := BranchEntry.satOn_form_t.mp (hR _ (by simp))
  have hχ : ¬ χ.Sat R vPlus vMinus (I 0) := BranchEntry.satOn_form_tBar.mp (hR _ (by simp))
  exact hχ (TriFormula.validSequent_iff_type0.{u, w}.mp h W R vPlus vMinus (I 0) hφ)

/-- Completeness at an arbitrary initial state label `w₀ : ℕ`: every valid sequent
$\varphi \vdash \chi$ has a closed proof tree rooted at
$\{w_0 : \varphi; \mathfrak{t}, w_0 : \chi; \overline{\mathfrak{t}}\}$. -/
theorem afde_completeness_at (w₀ : ℕ) {φ χ : TriFormula α}
    (h : TriFormula.ValidSequent.{u, w} φ χ) :
    Provable [.form w₀ φ .t, .form w₀ χ .tBar] :=
  (provable_pair_iff_provableSequent w₀ φ χ).mpr (afde_completeness h)

/-- Soundness and completeness of $\mathbb{S}(\mathbf{K}^\blacktriangle_\mathbf{FDE})$:
provability of $\varphi \vdash \chi$ is equivalent to semantic validity in `Type w`. -/
theorem provableSequent_iff_validSequent (φ χ : TriFormula α) :
    ProvableSequent φ χ ↔ TriFormula.ValidSequent.{u, w} φ χ :=
  ⟨afde_soundness, afde_completeness⟩

/-- Soundness and completeness at an arbitrary initial state label `w₀ : ℕ`. -/
theorem provable_pair_iff_validSequent (w₀ : ℕ) (φ χ : TriFormula α) :
    Provable [.form w₀ φ .t, .form w₀ χ .tBar] ↔ TriFormula.ValidSequent.{u, w} φ χ :=
  (provable_pair_iff_provableSequent w₀ φ χ).trans (provableSequent_iff_validSequent φ χ)

/-- Contraposition corollary for $\mathbb{S}(\mathbf{K}^\blacktriangle_\mathbf{FDE})$:
a proof tree rooted at $\{w : \varphi; \mathfrak{t}, w : \chi; \overline{\mathfrak{t}}\}$ closes
iff a proof tree rooted at $\{w : \varphi; \overline{\mathfrak{f}}, w : \chi; \mathfrak{f}\}$
closes. -/
theorem ke_contraposition (w : ℕ) (φ χ : TriFormula α) :
    Provable [.form w φ .t, .form w χ .tBar] ↔
      Provable [.form w φ .fBar, .form w χ .f] := by
  constructor
  · intro hprov
    have hval := TriFormula.validSequent_iff_type0.{u, 0}.mp
      ((provable_pair_iff_validSequent.{u, 0} w φ χ).mp hprov)
    by_contra hnp
    obtain ⟨W, inst, R, vPlus, vMinus, I, hR⟩ :=
      not_provable_exists_model (α := α) (by simp) hnp
    let _ := inst
    rw [realises_iff] at hR
    have hφ : ¬ φ.Fals R vPlus vMinus (I w) := BranchEntry.satOn_form_fBar.mp (hR _ (by simp))
    have hχ : χ.Fals R vPlus vMinus (I w) := BranchEntry.satOn_form_f.mp (hR _ (by simp))
    exact (TriFormula.validSequentOnFrame_iff_nonFals.mp (hval W R) vPlus vMinus (I w) hφ) hχ
  · intro hprov
    apply afde_completeness_at.{u, 0} w
    intro W inst R
    let _ := inst
    apply TriFormula.validSequentOnFrame_iff_nonFals.mpr
    intro vPlus vMinus u hφ hχ
    apply provable_not_realisable.{u, 0} hprov
    refine ⟨W, inst, R, vPlus, vMinus, fun _ ↦ u, ?_⟩
    simp only [realises_iff, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq, BranchEntry.satOn_form_fBar, BranchEntry.satOn_form_f]
    exact ⟨hφ, hχ⟩

/-- Syntactic contraposition equivalence in $\mathbb{S}(\mathbf{K}^\blacktriangle_\mathbf{FDE})$:
$\varphi \vdash \chi$ is provable iff $\neg \chi \vdash \neg \varphi$ is provable. -/
theorem provableSequent_contraposition_iff (φ χ : TriFormula α) :
    ProvableSequent φ χ ↔ ProvableSequent χ.neg φ.neg :=
  (provableSequent_iff_validSequent.{u, 0} φ χ).trans
    (TriFormula.validSequent_contraposition_iff.{u, 0}.trans
      (provableSequent_iff_validSequent.{u, 0} χ.neg φ.neg).symm)

/-- Root-label-indexed syntactic contraposition equivalence for
$\mathbb{S}(\mathbf{K}^\blacktriangle_\mathbf{FDE})$. -/
theorem provable_pair_contraposition_iff (w : ℕ) (φ χ : TriFormula α) :
    Provable [.form w φ .t, .form w χ .tBar] ↔
      Provable [.form w χ.neg .t, .form w φ.neg .tBar] := by
  simp only [provable_pair_iff_provableSequent]
  exact provableSequent_contraposition_iff φ χ

end CompletenessAndContraposition

section NonVacuity

/-- Intended-domain non-vacuity witness for completeness, soundness, contraposition, and the
subformula property on non-trivial modal sequents over the infinite non-partial-functional frame
$(\mathbb{Z}, \le)$: exhibits explicit and completeness-derived closed derivations (including
contraposition and subformula-bounded proof trees) while separating valid sequents from invalid
ones with realising infinite-model countermodels. -/
theorem nonvacuity_provable_completeness_contraposition (w : ℕ) :
    let R : SetRel ℤ ℤ := {q | q.1 ≤ q.2}
    let p : TriFormula ℕ := .var 0
    let q : TriFormula ℕ := .var 1
    Infinite ℤ ∧
      ¬ IsPartialFunctional R ∧
      ProvableSequent p.tri p.neg.tri ∧
      Provable [.form w p.tri .fBar, .form w p.neg.tri .f] ∧
      ProvableSequent (p.tri.and q.tri) (p.and q).tri ∧
      ProvableSequent (p.and q).tri.neg (p.tri.and q.tri).neg ∧
      (∃ t : CutTree ℕ [.form 0 (p.tri.and q.tri) .t, .form 0 (p.and q).tri .tBar],
        t.IsClosed ∧ ∀ u ψ v, t.EntryAppears (.form u ψ v) →
          ψ.Subformula (p.tri.and q.tri) ∨ ψ.Subformula (p.and q).tri) ∧
      ¬ ProvableSequent p (q.or q.neg).tri ∧
      ¬ ProvableSequent p.tri p ∧
      (∃ (I : ℕ → ℤ) (vPlus vMinus : ℕ → Set ℤ),
        Realises R vPlus vMinus I [.form 0 p.tri .t, .form 0 p .tBar]) := by
  intro R p q
  have hprov1 : ProvableSequent p.tri p.neg.tri := example_goodProof 0
  have hprov2 : ProvableSequent (p.tri.and q.tri) (p.and q).tri :=
    afde_completeness.{0, 0} (TriFormula.validSequent_tri_and.{0, 0} p q)
  refine ⟨inferInstance, fun hpf ↦ ?_, hprov1,
    (ke_contraposition w p.tri p.neg.tri).mp ((provable_pair_iff_provableSequent w _ _).mpr hprov1),
    hprov2, (provableSequent_contraposition_iff _ _).mp hprov2,
    afde_closed_subformula_property hprov2, example_badProof_not_provableSequent 0 1,
    fun hbad ↦ ?_, ?_⟩
  · have h01 : (0 : ℤ) = 1 :=
      hpf (show ((0 : ℤ), (0 : ℤ)) ∈ R by simp [R]) (show ((0 : ℤ), (1 : ℤ)) ∈ R by simp [R])
    omega
  · have hval := afde_soundness.{0, 0} hbad ℤ R (fun _ ↦ ∅) (fun _ ↦ Set.univ) 0
    have hsat : p.tri.Sat R (fun _ ↦ ∅) (fun _ ↦ Set.univ) 0 := by
      simp only [TriFormula.sat_tri, t1_iff, t2_iff, p, TriFormula.sat_var, TriFormula.fals_var]
      exact ⟨fun _ _ _ _ ↦ ⟨False.elim, fun _ ↦ trivial⟩, fun _ _ ↦ .inr trivial⟩
    exact hval hsat
  · refine ⟨fun _ ↦ 0, fun _ ↦ ∅, fun _ ↦ Set.univ, ?_⟩
    simp only [realises_iff, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq, BranchEntry.satOn_form_t, BranchEntry.satOn_form_tBar]
    refine ⟨?_, by simp [p]⟩
    simp only [TriFormula.sat_tri, t1_iff, t2_iff, p, TriFormula.sat_var, TriFormula.fals_var]
    exact ⟨fun _ _ _ _ ↦ ⟨False.elim, fun _ ↦ trivial⟩, fun _ _ ↦ .inr trivial⟩

end NonVacuity

end ParaconsistentModal

end Papers.arxiv_2402_11249

end
