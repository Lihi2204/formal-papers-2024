module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emre Yolcu, "Lower bounds for set-blocked
   clauses proofs", arXiv:2401.11266, https://arxiv.org/abs/2401.11266. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_11266.Restrictions
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.TakeDrop

/-!
# Clean Normalization of Extended Resolution Proofs

This module proves `er_normalize`: every `ER` proof `(Λ, pf)` of a nontautological formula `Γ`
normalizes without increasing size to a clean `ER` proof whose extension steps have distinct
variable pairs in prior variables (`|Λ'| = 3 * t`, `main.tex:857-865`) and whose resolution part
introduces no extraneous variables.
-/

public section

namespace Papers.arxiv_2401_11266

open Cslib.Logic.PL Finset

/-! ### Clean `ER` Normalization (`main.tex:852-865`) -/

section ERNormalization

variable {V : Type*} [DecidableEq V]

/-- A clean extension sequence over `Γ`: every step `(x, p, q)` has `p.1 ≠ q.1` (so its 3 clauses
are distinct and nontautological) and uses only variables already in `Γ` or previous extension
steps (`main.tex:857-865`). -/
inductive IsCleanExtensionSeq :
    ClauseSet V → List (V × Literal V × Literal V) → ClauseSet V → Prop
  | nil (Γ : ClauseSet V) : IsCleanExtensionSeq Γ [] ∅
  | cons {Γ Λ : ClauseSet V} {steps : List (V × Literal V × Literal V)}
      {x : V} {p q : Literal V} :
      IsCleanExtensionSeq Γ steps Λ →
      x ∉ varsFormula (Γ ∪ Λ) →
      p.1 ∈ varsFormula (Γ ∪ Λ) →
      q.1 ∈ varsFormula (Γ ∪ Λ) →
      p.1 ≠ q.1 →
      IsCleanExtensionSeq Γ ((x, p, q) :: steps) (Λ ∪ extensionClauses x p q)

lemma IsCleanExtensionSeq.to_isExtensionSeq {Γ Λ : ClauseSet V}
    {steps : List (V × Literal V × Literal V)} (h : IsCleanExtensionSeq Γ steps Λ) :
    IsExtensionSeq Γ steps Λ := by
  induction h with
  | nil => exact .nil Γ
  | @cons Λ steps x p q _ hfresh hp hq hpq ih =>
    have hxp : x ≠ p.1 := fun heq => hfresh (heq ▸ hp)
    have hxq : x ≠ q.1 := fun heq => hfresh (heq ▸ hq)
    have hpqn : p ≠ q.negate := fun heq =>
      hpq (by simpa [Std.Sat.Literal.negate] using congrArg Prod.fst heq)
    exact .cons ih hfresh hxp hxq hpqn

lemma extensionClauses_card_eq_three {x : V} {p q : Literal V}
    (hxp : x ≠ p.1) (hxq : x ≠ q.1) (hpq : p ≠ q) :
    (extensionClauses x p q).card = 3 := by
  have heq : extensionClauses x p q =
      {{(x, false), p}, {(x, false), q}, {(x, true), p.negate, q.negate}} := by
    ext C; simp [mem_extensionClauses]
  rw [heq]
  have h12 : ({(x, false), p} : Finset (Literal V)) ≠ {(x, false), q} := by
    intro heq
    have hp_mem : p ∈ ({(x, false), q} : Finset (Literal V)) := heq ▸ by simp
    simp only [mem_insert, mem_singleton] at hp_mem
    rcases hp_mem with rfl | rfl
    · exact hxp rfl
    · exact hpq rfl
  have h13 : ({(x, false), p} : Finset (Literal V)) ≠ {(x, true), p.negate, q.negate} := by
    intro heq
    have hx_mem : (x, false) ∈ ({(x, true), p.negate, q.negate} : Finset (Literal V)) :=
      heq ▸ by simp
    simp only [mem_insert, mem_singleton] at hx_mem
    rcases hx_mem with h | h | h
    · simp at h
    · exact hxp (by simpa [Std.Sat.Literal.negate] using congrArg Prod.fst h)
    · exact hxq (by simpa [Std.Sat.Literal.negate] using congrArg Prod.fst h)
  have h23 : ({(x, false), q} : Finset (Literal V)) ≠ {(x, true), p.negate, q.negate} := by
    intro heq
    have hx_mem : (x, false) ∈ ({(x, true), p.negate, q.negate} : Finset (Literal V)) :=
      heq ▸ by simp
    simp only [mem_insert, mem_singleton] at hx_mem
    rcases hx_mem with h | h | h
    · simp at h
    · exact hxp (by simpa [Std.Sat.Literal.negate] using congrArg Prod.fst h)
    · exact hxq (by simpa [Std.Sat.Literal.negate] using congrArg Prod.fst h)
  rw [card_insert_of_notMem, card_insert_of_notMem, card_singleton]
  · simpa using h23
  · simp [h12, h13]

lemma disjoint_extensionClauses_of_fresh {Γ Λ : ClauseSet V} {x : V} {p q : Literal V}
    (hfresh : x ∉ varsFormula (Γ ∪ Λ)) : Disjoint Λ (extensionClauses x p q) := by
  rw [Finset.disjoint_left]
  intro C hCΛ hCext
  have hxC : x ∈ varsClause C := by
    rw [mem_extensionClauses] at hCext
    rcases hCext with rfl | rfl | rfl
    · exact mem_varsClause.mpr ⟨false, by simp⟩
    · exact mem_varsClause.mpr ⟨false, by simp⟩
    · exact mem_varsClause.mpr ⟨true, by simp⟩
  exact hfresh (mem_varsFormula.mpr ⟨C, mem_union_right _ hCΛ, hxC⟩)

lemma isNontautFormula_extensionClauses {x : V} {p q : Literal V}
    (hxp : x ≠ p.1) (hxq : x ≠ q.1) (hpq : p ≠ q.negate) :
    IsNontautFormula (extensionClauses x p q) := by
  rw [isNontautFormula_iff]
  intro C hC
  rw [mem_extensionClauses] at hC
  rcases hC with rfl | rfl | rfl
  · refine isNontaut_insert_fresh (isNontaut_singleton p) fun h => ?_
    obtain ⟨b, hb⟩ := mem_varsClause.mp h
    exact hxp (congrArg Prod.fst (mem_singleton.mp hb))
  · refine isNontaut_insert_fresh (isNontaut_singleton q) fun h => ?_
    obtain ⟨b, hb⟩ := mem_varsClause.mp h
    exact hxq (congrArg Prod.fst (mem_singleton.mp hb))
  · have hntpq : IsNontaut ({p.negate, q.negate} : Finset (Literal V)) := by
      rw [isNontaut_iff]
      intro l hl hln
      simp only [mem_insert, mem_singleton] at hl hln
      rcases hl with rfl | rfl <;> rcases hln with h | h
      · cases p with | mk v b => simp [Std.Sat.Literal.negate] at h
      · exact hpq (by simpa [negate_negate] using h)
      · have := congrArg Std.Sat.Literal.negate h.symm
        exact hpq (by simpa [negate_negate] using this)
      · cases q with | mk v b => simp [Std.Sat.Literal.negate] at h
    exact isNontaut_insert_fresh hntpq (by
      simp [mem_varsClause, Std.Sat.Literal.negate, hxp, hxq])

lemma IsCleanExtensionSeq.card_eq {Γ Λ : ClauseSet V}
    {steps : List (V × Literal V × Literal V)} (h : IsCleanExtensionSeq Γ steps Λ) :
    Λ.card = 3 * steps.length := by
  induction h with
  | nil => simp
  | @cons Λ steps x p q hprev hfresh hp hq hpq ih =>
    have hxp : x ≠ p.1 := fun heq => hfresh (heq ▸ hp)
    have hxq : x ≠ q.1 := fun heq => hfresh (heq ▸ hq)
    have hpq' : p ≠ q := fun heq => hpq (congrArg Prod.fst heq)
    rw [card_union_of_disjoint (disjoint_extensionClauses_of_fresh hfresh),
      extensionClauses_card_eq_three hxp hxq hpq', ih]
    simp; omega

lemma IsCleanExtensionSeq.vars_eq {Γ Λ : ClauseSet V}
    {steps : List (V × Literal V × Literal V)} (h : IsCleanExtensionSeq Γ steps Λ) :
    varsFormula (Γ ∪ Λ) = varsFormula Γ ∪ (steps.map Prod.fst).toFinset := by
  induction h with
  | nil => simp
  | @cons Λ steps x p q hprev hfresh hp hq hpq ih =>
    rw [← union_assoc, varsFormula_union]
    have hext_vars : varsFormula (extensionClauses x p q) = {x, p.1, q.1} := by
      ext v
      simp only [mem_varsFormula, mem_extensionClauses, mem_varsClause]
      constructor
      · rintro ⟨C, rfl | rfl | rfl, b, hb⟩
        · simp only [mem_insert, mem_singleton] at hb ⊢
          rcases hb with h | h
          · exact Or.inl (congrArg Prod.fst h)
          · exact Or.inr (Or.inl (congrArg Prod.fst h))
        · simp only [mem_insert, mem_singleton] at hb ⊢
          rcases hb with h | h
          · exact Or.inl (congrArg Prod.fst h)
          · exact Or.inr (Or.inr (congrArg Prod.fst h))
        · simp only [mem_insert, mem_singleton] at hb ⊢
          rcases hb with h | h | h
          · exact Or.inl (congrArg Prod.fst h)
          · exact Or.inr (Or.inl (by simpa [Std.Sat.Literal.negate] using congrArg Prod.fst h))
          · exact Or.inr (Or.inr (by simpa [Std.Sat.Literal.negate] using congrArg Prod.fst h))
      · intro hv
        simp only [mem_insert, mem_singleton] at hv
        rcases hv with hvx | hvp | hvq
        · rw [hvx]; exact ⟨{(x, false), p}, Or.inl rfl, false, by simp⟩
        · rw [hvp]; exact ⟨{(x, false), p}, Or.inl rfl, p.2, by simp⟩
        · rw [hvq]; exact ⟨{(x, false), q}, Or.inr (Or.inl rfl), q.2, by simp⟩
    rw [hext_vars]
    ext v
    simp only [mem_union, mem_insert, mem_singleton, List.map_cons, List.toFinset_cons]
    constructor
    · rintro (hv | rfl | rfl | rfl)
      · rw [ih] at hv
        rcases mem_union.mp hv with h | h
        · exact Or.inl h
        · exact Or.inr (Or.inr h)
      · exact Or.inr (Or.inl rfl)
      · rw [ih] at hp
        rcases mem_union.mp hp with h | h
        · exact Or.inl h
        · exact Or.inr (Or.inr h)
      · rw [ih] at hq
        rcases mem_union.mp hq with h | h
        · exact Or.inl h
        · exact Or.inr (Or.inr h)
    · rintro (h | rfl | h)
      · exact Or.inl (ih ▸ mem_union_left _ h)
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl (ih ▸ mem_union_right _ h)

lemma IsCleanExtensionSeq.nodup_vars {Γ Λ : ClauseSet V}
    {steps : List (V × Literal V × Literal V)} (h : IsCleanExtensionSeq Γ steps Λ) :
    (steps.map Prod.fst).Nodup ∧ Disjoint (varsFormula Γ) (steps.map Prod.fst).toFinset := by
  induction h with
  | nil => simp
  | @cons Λ steps x p q hprev hfresh _ _ _ ih =>
    rw [hprev.vars_eq] at hfresh
    have hxΓ : x ∉ varsFormula Γ := fun h => hfresh (mem_union_left _ h)
    have hxs : x ∉ steps.map Prod.fst := fun h =>
      hfresh (mem_union_right _ (List.mem_toFinset.mpr h))
    refine ⟨List.nodup_cons.mpr ⟨hxs, ih.1⟩, ?_⟩
    rw [List.map_cons, List.toFinset_cons, Finset.disjoint_insert_right]
    exact ⟨hxΓ, ih.2⟩

/-- Symbolic literal value under a literal/constant substitution. -/
private abbrev SymLit (V : Type*) := Bool ⊕ Literal V

private def negSym {V : Type*} : SymLit V → SymLit V
  | .inl b => .inl (!b)
  | .inr l => .inr l.negate

private def evalLitSym {V : Type*} (σ : V → SymLit V) (l : Literal V) : SymLit V :=
  if l.2 then σ l.1 else negSym (σ l.1)

private lemma evalLitSym_negate {V : Type*} (σ : V → SymLit V) (l : Literal V) :
    evalLitSym σ l.negate = negSym (evalLitSym σ l) := by
  rcases l with ⟨v, b⟩
  cases b
  · simp only [Std.Sat.Literal.negate, Bool.not_false, evalLitSym, ↓reduceIte, Bool.false_eq_true]
    cases σ v with
    | inl b' => simp [negSym]
    | inr m => simp [negSym, negate_negate]
  · simp [Std.Sat.Literal.negate, evalLitSym]

private def substClause (σ : V → SymLit V) (C : Finset (Literal V)) : Finset (Literal V) :=
  C.biUnion fun l =>
    match evalLitSym σ l with
    | .inl _ => ∅
    | .inr m => {m}

private def SymTrivial (σ : V → SymLit V) (C : Finset (Literal V)) : Prop :=
  (∃ l ∈ C, evalLitSym σ l = .inl true) ∨ IsTautology (substClause σ C)

private lemma mem_substClause {σ : V → SymLit V} {C : Finset (Literal V)} {m : Literal V} :
    m ∈ substClause σ C ↔ ∃ l ∈ C, evalLitSym σ l = .inr m := by
  simp only [substClause, mem_biUnion]
  constructor
  · rintro ⟨l, hl, hm⟩
    cases h : evalLitSym σ l with
    | inl b => simp [h] at hm
    | inr m' =>
      simp only [h, mem_singleton] at hm
      exact ⟨l, hl, by rw [h, hm]⟩
  · rintro ⟨l, hl, heq⟩
    exact ⟨l, hl, by simp [heq]⟩

private lemma substClause_mono {σ : V → SymLit V} {C D : Finset (Literal V)} (h : C ⊆ D) :
    substClause σ C ⊆ substClause σ D := by
  intro m hm
  obtain ⟨l, hl, heq⟩ := mem_substClause.mp hm
  exact mem_substClause.mpr ⟨l, h hl, heq⟩

private lemma symTrivial_mono {σ : V → SymLit V} {C D : Finset (Literal V)} (h : C ⊆ D)
    (hC : SymTrivial σ C) : SymTrivial σ D := by
  rcases hC with ⟨l, hl, heq⟩ | ht
  · exact Or.inl ⟨l, h hl, heq⟩
  · obtain ⟨m, hm, hmn⟩ := isTautology_iff.mp ht
    exact Or.inr (isTautology_iff.mpr ⟨m, substClause_mono h hm, substClause_mono h hmn⟩)

private lemma isNontaut_substClause_of_not_trivial {σ : V → SymLit V} {C : Finset (Literal V)}
    (h : ¬ SymTrivial σ C) : IsNontaut (substClause σ C) := by
  rw [isNontaut_iff]
  intro l hl hln
  exact h (Or.inr (isTautology_iff.mpr ⟨l, hl, hln⟩))

private lemma substClause_update_of_not_mem {σ : V → SymLit V} {x : V} {s : SymLit V}
    {C : Finset (Literal V)} (hx : x ∉ varsClause C) :
    substClause (Function.update σ x s) C = substClause σ C := by
  ext m
  simp only [mem_substClause]
  constructor <;> rintro ⟨l, hl, heq⟩ <;> refine ⟨l, hl, ?_⟩
  · have hne : l.1 ≠ x := fun h => hx (mem_varsClause.mpr ⟨l.2, h ▸ hl⟩)
    simpa [evalLitSym, Function.update_of_ne hne] using heq
  · have hne : l.1 ≠ x := fun h => hx (mem_varsClause.mpr ⟨l.2, h ▸ hl⟩)
    simpa [evalLitSym, Function.update_of_ne hne] using heq

private lemma symTrivial_update_of_not_mem {σ : V → SymLit V} {x : V} {s : SymLit V}
    {C : Finset (Literal V)} (hx : x ∉ varsClause C) :
    SymTrivial (Function.update σ x s) C ↔ SymTrivial σ C := by
  have heq : ∀ l ∈ C, evalLitSym (Function.update σ x s) l = evalLitSym σ l := by
    intro l hl
    have hne : l.1 ≠ x := fun h => hx (mem_varsClause.mpr ⟨l.2, h ▸ hl⟩)
    simp [evalLitSym, Function.update_of_ne hne]
  simp only [SymTrivial, substClause_update_of_not_mem hx]
  constructor <;> rintro (⟨l, hl, h⟩ | h)
  · exact Or.inl ⟨l, hl, by rwa [← heq l hl]⟩
  · exact Or.inr h
  · exact Or.inl ⟨l, hl, by rwa [heq l hl]⟩
  · exact Or.inr h

private lemma res_proof_subst {Φ Ψ : ClauseSet V} {σ : V → SymLit V} {pf : List (ClauseSet V)}
    (hpf : IsResProof Φ pf)
    (hmap : ∀ C ∈ Φ, SymTrivial σ C ∨ substClause σ C ∈ Ψ) :
    ∃ pf', IsResProof Ψ pf' ∧ pf'.length ≤ pf.length := by
  obtain ⟨cs, rfl, -, hderiv, hbot⟩ := (isResProof_iff.mp hpf).exists_trace
  have hbuild : ∀ k (hk : k ≤ cs.length),
      ∃ ds : List (Finset (Literal V)),
        ds.length ≤ k ∧
        IsClauseDerivation IsResStep Ψ ds ∧
        ∀ C ∈ Φ ∪ (cs.take k).toFinset, SymTrivial σ C ∨ substClause σ C ∈ Ψ ∪ ds.toFinset := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨[], le_rfl, IsClauseDerivation.nil _ _, ?_⟩
      intro C hC
      simp only [List.take_zero, List.toFinset_nil, union_empty] at hC ⊢
      exact hmap C hC
    | succ k ih =>
      intro hk
      have hlt : k < cs.length := Nat.lt_of_succ_le hk
      obtain ⟨ds, hdslen, hdderiv, hinv⟩ := ih (Nat.le_of_lt hlt)
      set Φk := Φ ∪ (cs.take k).toFinset
      have hstepk := isClauseDerivation_iff.mp hderiv k hlt
      by_cases htriv : SymTrivial σ cs[k]
      · refine ⟨ds, hdslen.trans (Nat.le_succ k), hdderiv, fun C hC => ?_⟩
        rw [union_toFinset_take_succ Φ cs hlt] at hC
        rcases mem_insert.mp hC with rfl | hCold
        · exact Or.inl htriv
        · exact hinv C hCold
      · have hntR : IsNontaut (substClause σ cs[k]) :=
          isNontaut_substClause_of_not_trivial htriv
        have hstep_new : IsResStep (Ψ ∪ ds.toFinset) (substClause σ cs[k]) := by
          rcases isResStep_iff.mp hstepk with ⟨D₁, hD₁, D₂, hD₂, x, hRes⟩ | ⟨E, hE, hW⟩
          · obtain ⟨hx₁, hx₂, -, hReq⟩ := isResolvent_iff.mp hRes
            have hsub₁ : substClause σ (D₁.erase (x, true)) ⊆ substClause σ cs[k] :=
              substClause_mono (hReq ▸ subset_union_left)
            have hsub₂ : substClause σ (D₂.erase (x, false)) ⊆ substClause σ cs[k] :=
              substClause_mono (hReq ▸ subset_union_right)
            have hnt₁ : ¬ SymTrivial σ (D₁.erase (x, true)) :=
              fun h => htriv (symTrivial_mono (hReq ▸ subset_union_left) h)
            have hnt₂ : ¬ SymTrivial σ (D₂.erase (x, false)) :=
              fun h => htriv (symTrivial_mono (hReq ▸ subset_union_right) h)
            cases hσx : σ x with
            | inl b =>
              cases b
              · have hD₁_nt : ¬ SymTrivial σ D₁ := by
                  rintro (⟨l, hl, hlt'⟩ | ht)
                  · by_cases hlx : l = (x, true)
                    · subst hlx; simp [evalLitSym, hσx] at hlt'
                    · exact hnt₁ (Or.inl ⟨l, mem_erase.mpr ⟨hlx, hl⟩, hlt'⟩)
                  · obtain ⟨m, hm, hmn⟩ := isTautology_iff.mp ht
                    obtain ⟨l₁, hl₁, heq₁⟩ := mem_substClause.mp hm
                    obtain ⟨l₂, hl₂, heq₂⟩ := mem_substClause.mp hmn
                    have h1 : l₁ ≠ (x, true) := by rintro rfl; simp [evalLitSym, hσx] at heq₁
                    have h2 : l₂ ≠ (x, true) := by rintro rfl; simp [evalLitSym, hσx] at heq₂
                    exact hnt₁ (Or.inr (isTautology_iff.mpr ⟨m,
                      mem_substClause.mpr ⟨l₁, mem_erase.mpr ⟨h1, hl₁⟩, heq₁⟩,
                      mem_substClause.mpr ⟨l₂, mem_erase.mpr ⟨h2, hl₂⟩, heq₂⟩⟩))
                have hD₁in : substClause σ D₁ ∈ Ψ ∪ ds.toFinset :=
                  (hinv D₁ hD₁).resolve_left hD₁_nt
                have hD₁sub : substClause σ D₁ ⊆ substClause σ cs[k] := by
                  intro m hm
                  obtain ⟨l, hl, heq⟩ := mem_substClause.mp hm
                  have hne : l ≠ (x, true) := by rintro rfl; simp [evalLitSym, hσx] at heq
                  exact hsub₁ (mem_substClause.mpr ⟨l, mem_erase.mpr ⟨hne, hl⟩, heq⟩)
                exact isResStep_iff.mpr (Or.inr ⟨substClause σ D₁, hD₁in,
                  isWeakening_iff.mpr ⟨hD₁sub, hntR⟩⟩)
              · have hD₂_nt : ¬ SymTrivial σ D₂ := by
                  rintro (⟨l, hl, hlt'⟩ | ht)
                  · by_cases hlx : l = (x, false)
                    · subst hlx; simp [evalLitSym, negSym, hσx] at hlt'
                    · exact hnt₂ (Or.inl ⟨l, mem_erase.mpr ⟨hlx, hl⟩, hlt'⟩)
                  · obtain ⟨m, hm, hmn⟩ := isTautology_iff.mp ht
                    obtain ⟨l₁, hl₁, heq₁⟩ := mem_substClause.mp hm
                    obtain ⟨l₂, hl₂, heq₂⟩ := mem_substClause.mp hmn
                    have h1 : l₁ ≠ (x, false) := by
                      rintro rfl; simp [evalLitSym, negSym, hσx] at heq₁
                    have h2 : l₂ ≠ (x, false) := by
                      rintro rfl; simp [evalLitSym, negSym, hσx] at heq₂
                    exact hnt₂ (Or.inr (isTautology_iff.mpr ⟨m,
                      mem_substClause.mpr ⟨l₁, mem_erase.mpr ⟨h1, hl₁⟩, heq₁⟩,
                      mem_substClause.mpr ⟨l₂, mem_erase.mpr ⟨h2, hl₂⟩, heq₂⟩⟩))
                have hD₂in : substClause σ D₂ ∈ Ψ ∪ ds.toFinset :=
                  (hinv D₂ hD₂).resolve_left hD₂_nt
                have hD₂sub : substClause σ D₂ ⊆ substClause σ cs[k] := by
                  intro m hm
                  obtain ⟨l, hl, heq⟩ := mem_substClause.mp hm
                  have hne : l ≠ (x, false) := by
                    rintro rfl; simp [evalLitSym, negSym, hσx] at heq
                  exact hsub₂ (mem_substClause.mpr ⟨l, mem_erase.mpr ⟨hne, hl⟩, heq⟩)
                exact isResStep_iff.mpr (Or.inr ⟨substClause σ D₂, hD₂in,
                  isWeakening_iff.mpr ⟨hD₂sub, hntR⟩⟩)
            | inr u =>
              by_cases hu₁ : u ∈ substClause σ (D₁.erase (x, true))
              · have hD₁_eq : substClause σ D₁ = substClause σ (D₁.erase (x, true)) := by
                  ext m
                  simp only [mem_substClause]
                  constructor
                  · rintro ⟨l, hl, heq⟩
                    by_cases hlx : l = (x, true)
                    · subst hlx
                      simp only [evalLitSym, ↓reduceIte, hσx, Sum.inr.injEq] at heq
                      subst heq
                      exact mem_substClause.mp hu₁
                    · exact ⟨l, mem_erase.mpr ⟨hlx, hl⟩, heq⟩
                  · rintro ⟨l, hl, heq⟩
                    exact ⟨l, mem_of_mem_erase hl, heq⟩
                have hD₁_nt : ¬ SymTrivial σ D₁ := by
                  rintro (⟨l, hl, hlt'⟩ | ht)
                  · have hne : l ≠ (x, true) := by rintro rfl; simp [evalLitSym, hσx] at hlt'
                    exact hnt₁ (Or.inl ⟨l, mem_erase.mpr ⟨hne, hl⟩, hlt'⟩)
                  · rw [hD₁_eq] at ht; exact hnt₁ (Or.inr ht)
                have hD₁in := (hinv D₁ hD₁).resolve_left hD₁_nt
                exact isResStep_iff.mpr (Or.inr ⟨substClause σ D₁, hD₁in,
                  isWeakening_iff.mpr ⟨hD₁_eq ▸ hsub₁, hntR⟩⟩)
              · by_cases hu₂ : u.negate ∈ substClause σ (D₂.erase (x, false))
                · have hD₂_eq : substClause σ D₂ = substClause σ (D₂.erase (x, false)) := by
                    ext m
                    simp only [mem_substClause]
                    constructor
                    · rintro ⟨l, hl, heq⟩
                      by_cases hlx : l = (x, false)
                      · subst hlx
                        simp only [evalLitSym, Bool.false_eq_true, ↓reduceIte, hσx, negSym,
                          Sum.inr.injEq] at heq
                        subst heq
                        exact mem_substClause.mp hu₂
                      · exact ⟨l, mem_erase.mpr ⟨hlx, hl⟩, heq⟩
                    · rintro ⟨l, hl, heq⟩
                      exact ⟨l, mem_of_mem_erase hl, heq⟩
                  have hD₂_nt : ¬ SymTrivial σ D₂ := by
                    rintro (⟨l, hl, hlt'⟩ | ht)
                    · have hne : l ≠ (x, false) := by
                        rintro rfl; simp [evalLitSym, negSym, hσx] at hlt'
                      exact hnt₂ (Or.inl ⟨l, mem_erase.mpr ⟨hne, hl⟩, hlt'⟩)
                    · rw [hD₂_eq] at ht; exact hnt₂ (Or.inr ht)
                  have hD₂in := (hinv D₂ hD₂).resolve_left hD₂_nt
                  exact isResStep_iff.mpr (Or.inr ⟨substClause σ D₂, hD₂in,
                    isWeakening_iff.mpr ⟨hD₂_eq ▸ hsub₂, hntR⟩⟩)
                · by_cases hun₁ : u.negate ∈ substClause σ (D₁.erase (x, true))
                  · have huD₂ : u ∉ substClause σ (D₂.erase (x, false)) := fun h =>
                      isNontaut_iff.mp hntR u (hsub₂ h) (hsub₁ hun₁)
                    have hD₂_eq : substClause σ D₂ =
                        insert u.negate (substClause σ (D₂.erase (x, false))) := by
                      ext m
                      simp only [mem_insert, mem_substClause]
                      constructor
                      · rintro ⟨l, hl, heq⟩
                        by_cases hlx : l = (x, false)
                        · subst hlx
                          simp only [evalLitSym, Bool.false_eq_true, ↓reduceIte, hσx, negSym,
                            Sum.inr.injEq] at heq
                          exact Or.inl heq.symm
                        · exact Or.inr ⟨l, mem_erase.mpr ⟨hlx, hl⟩, heq⟩
                      · rintro (rfl | ⟨l, hl, heq⟩)
                        · exact ⟨(x, false), hx₂, by simp [evalLitSym, negSym, hσx]⟩
                        · exact ⟨l, mem_of_mem_erase hl, heq⟩
                    have hD₂_nt : ¬ SymTrivial σ D₂ := by
                      rintro (⟨l, hl, hlt'⟩ | ht)
                      · have hne : l ≠ (x, false) := by
                          rintro rfl; simp [evalLitSym, negSym, hσx] at hlt'
                        exact hnt₂ (Or.inl ⟨l, mem_erase.mpr ⟨hne, hl⟩, hlt'⟩)
                      · obtain ⟨m, hm, hmn⟩ := isTautology_iff.mp ht
                        rw [hD₂_eq] at hm hmn
                        rcases mem_insert.mp hm with rfl | hm' <;>
                          rcases mem_insert.mp hmn with hmn' | hmn'
                        · rcases u with ⟨vu, bu⟩; simp [Std.Sat.Literal.negate] at hmn'
                        · exact huD₂ (by simpa [negate_negate] using hmn')
                        · have hm_eq : m = u := by
                            have := congrArg Std.Sat.Literal.negate hmn'
                            simpa [negate_negate] using this
                          exact huD₂ (hm_eq ▸ hm')
                        · exact hnt₂ (Or.inr (isTautology_iff.mpr ⟨m, hm', hmn'⟩))
                    have hD₂in := (hinv D₂ hD₂).resolve_left hD₂_nt
                    have hD₂sub : substClause σ D₂ ⊆ substClause σ cs[k] := by
                      rw [hD₂_eq]
                      exact insert_subset (hsub₁ hun₁) hsub₂
                    exact isResStep_iff.mpr (Or.inr ⟨substClause σ D₂, hD₂in,
                      isWeakening_iff.mpr ⟨hD₂sub, hntR⟩⟩)
                  · by_cases hun₂ : u ∈ substClause σ (D₂.erase (x, false))
                    · have hunD₁ : u.negate ∉ substClause σ (D₁.erase (x, true)) := hun₁
                      have hD₁_eq : substClause σ D₁ =
                          insert u (substClause σ (D₁.erase (x, true))) := by
                        ext m
                        simp only [mem_insert, mem_substClause]
                        constructor
                        · rintro ⟨l, hl, heq⟩
                          by_cases hlx : l = (x, true)
                          · subst hlx
                            simp only [evalLitSym, ↓reduceIte, hσx, Sum.inr.injEq] at heq
                            exact Or.inl heq.symm
                          · exact Or.inr ⟨l, mem_erase.mpr ⟨hlx, hl⟩, heq⟩
                        · rintro (rfl | ⟨l, hl, heq⟩)
                          · exact ⟨(x, true), hx₁, by simp [evalLitSym, hσx]⟩
                          · exact ⟨l, mem_of_mem_erase hl, heq⟩
                      have hD₁_nt : ¬ SymTrivial σ D₁ := by
                        rintro (⟨l, hl, hlt'⟩ | ht)
                        · have hne : l ≠ (x, true) := by rintro rfl; simp [evalLitSym, hσx] at hlt'
                          exact hnt₁ (Or.inl ⟨l, mem_erase.mpr ⟨hne, hl⟩, hlt'⟩)
                        · obtain ⟨m, hm, hmn⟩ := isTautology_iff.mp ht
                          rw [hD₁_eq] at hm hmn
                          rcases mem_insert.mp hm with rfl | hm' <;>
                            rcases mem_insert.mp hmn with hmn' | hmn'
                          · rcases m with ⟨vm, bm⟩; simp [Std.Sat.Literal.negate] at hmn'
                          · exact hunD₁ hmn'
                          · have hm_eq : m = u.negate := by
                              have := congrArg Std.Sat.Literal.negate hmn'
                              simpa [negate_negate] using this
                            exact hunD₁ (hm_eq ▸ hm')
                          · exact hnt₁ (Or.inr (isTautology_iff.mpr ⟨m, hm', hmn'⟩))
                      have hD₁in := (hinv D₁ hD₁).resolve_left hD₁_nt
                      have hD₁sub : substClause σ D₁ ⊆ substClause σ cs[k] := by
                        rw [hD₁_eq]
                        exact insert_subset (hsub₂ hun₂) hsub₁
                      exact isResStep_iff.mpr (Or.inr ⟨substClause σ D₁, hD₁in,
                        isWeakening_iff.mpr ⟨hD₁sub, hntR⟩⟩)
                    · -- Genuine resolution on `u.1`!
                      have hD₁_eq : substClause σ D₁ =
                          insert u (substClause σ (D₁.erase (x, true))) := by
                        ext m
                        simp only [mem_insert, mem_substClause]
                        constructor
                        · rintro ⟨l, hl, heq⟩
                          by_cases hlx : l = (x, true)
                          · subst hlx
                            simp only [evalLitSym, ↓reduceIte, hσx, Sum.inr.injEq] at heq
                            exact Or.inl heq.symm
                          · exact Or.inr ⟨l, mem_erase.mpr ⟨hlx, hl⟩, heq⟩
                        · rintro (rfl | ⟨l, hl, heq⟩)
                          · exact ⟨(x, true), hx₁, by simp [evalLitSym, hσx]⟩
                          · exact ⟨l, mem_of_mem_erase hl, heq⟩
                      have hD₂_eq : substClause σ D₂ =
                          insert u.negate (substClause σ (D₂.erase (x, false))) := by
                        ext m
                        simp only [mem_insert, mem_substClause]
                        constructor
                        · rintro ⟨l, hl, heq⟩
                          by_cases hlx : l = (x, false)
                          · subst hlx
                            simp only [evalLitSym, Bool.false_eq_true, ↓reduceIte, hσx, negSym,
                              Sum.inr.injEq] at heq
                            exact Or.inl heq.symm
                          · exact Or.inr ⟨l, mem_erase.mpr ⟨hlx, hl⟩, heq⟩
                        · rintro (rfl | ⟨l, hl, heq⟩)
                          · exact ⟨(x, false), hx₂, by simp [evalLitSym, negSym, hσx]⟩
                          · exact ⟨l, mem_of_mem_erase hl, heq⟩
                      have hD₁_nt : ¬ SymTrivial σ D₁ := by
                        rintro (⟨l, hl, hlt'⟩ | ht)
                        · have hne : l ≠ (x, true) := by rintro rfl; simp [evalLitSym, hσx] at hlt'
                          exact hnt₁ (Or.inl ⟨l, mem_erase.mpr ⟨hne, hl⟩, hlt'⟩)
                        · obtain ⟨m, hm, hmn⟩ := isTautology_iff.mp ht
                          rw [hD₁_eq] at hm hmn
                          rcases mem_insert.mp hm with rfl | hm' <;>
                            rcases mem_insert.mp hmn with hmn' | hmn'
                          · rcases m with ⟨vm, bm⟩; simp [Std.Sat.Literal.negate] at hmn'
                          · exact hun₁ hmn'
                          · have hm_eq : m = u.negate := by
                              have := congrArg Std.Sat.Literal.negate hmn'
                              simpa [negate_negate] using this
                            exact hun₁ (hm_eq ▸ hm')
                          · exact hnt₁ (Or.inr (isTautology_iff.mpr ⟨m, hm', hmn'⟩))
                      have hD₂_nt : ¬ SymTrivial σ D₂ := by
                        rintro (⟨l, hl, hlt'⟩ | ht)
                        · have hne : l ≠ (x, false) := by
                            rintro rfl; simp [evalLitSym, negSym, hσx] at hlt'
                          exact hnt₂ (Or.inl ⟨l, mem_erase.mpr ⟨hne, hl⟩, hlt'⟩)
                        · obtain ⟨m, hm, hmn⟩ := isTautology_iff.mp ht
                          rw [hD₂_eq] at hm hmn
                          rcases mem_insert.mp hm with rfl | hm' <;>
                            rcases mem_insert.mp hmn with hmn' | hmn'
                          · rcases u with ⟨vu, bu⟩; simp [Std.Sat.Literal.negate] at hmn'
                          · exact hun₂ (by simpa [negate_negate] using hmn')
                          · have hm_eq : m = u := by
                              have := congrArg Std.Sat.Literal.negate hmn'
                              simpa [negate_negate] using this
                            exact hun₂ (hm_eq ▸ hm')
                          · exact hnt₂ (Or.inr (isTautology_iff.mpr ⟨m, hm', hmn'⟩))
                      have hD₁in := (hinv D₁ hD₁).resolve_left hD₁_nt
                      have hD₂in := (hinv D₂ hD₂).resolve_left hD₂_nt
                      have hReq_subst : substClause σ cs[k] =
                          substClause σ (D₁.erase (x, true)) ∪
                            substClause σ (D₂.erase (x, false)) := by
                        rw [hReq]
                        ext m
                        simp [mem_substClause, or_and_right, exists_or]
                      rcases u with ⟨vu, bu⟩
                      cases bu
                      · -- `u = (vu, false)`, `u.negate = (vu, true)`
                        have he₁ : (substClause σ D₂).erase (vu, true) =
                            substClause σ (D₂.erase (x, false)) := by
                          rw [hD₂_eq]
                          exact Finset.erase_insert hu₂
                        have he₂ : (substClause σ D₁).erase (vu, false) =
                            substClause σ (D₁.erase (x, true)) := by
                          rw [hD₁_eq]
                          exact Finset.erase_insert hu₁
                        have hEq : substClause σ cs[k] =
                            (substClause σ D₂).erase (vu, true) ∪
                              (substClause σ D₁).erase (vu, false) := by
                          rw [he₁, he₂, union_comm, hReq_subst]
                        exact isResStep_iff.mpr (Or.inl ⟨substClause σ D₂, hD₂in,
                          substClause σ D₁, hD₁in, vu, isResolvent_iff.mpr
                            ⟨hD₂_eq ▸ mem_insert_self _ _, hD₁_eq ▸ mem_insert_self _ _,
                              hEq ▸ hntR, hEq⟩⟩)
                      · -- `u = (vu, true)`, `u.negate = (vu, false)`
                        have he₁ : (substClause σ D₁).erase (vu, true) =
                            substClause σ (D₁.erase (x, true)) := by
                          rw [hD₁_eq]
                          exact Finset.erase_insert hu₁
                        have he₂ : (substClause σ D₂).erase (vu, false) =
                            substClause σ (D₂.erase (x, false)) := by
                          rw [hD₂_eq]
                          exact Finset.erase_insert hu₂
                        have hEq : substClause σ cs[k] =
                            (substClause σ D₁).erase (vu, true) ∪
                              (substClause σ D₂).erase (vu, false) := by
                          rw [he₁, he₂, hReq_subst]
                        exact isResStep_iff.mpr (Or.inl ⟨substClause σ D₁, hD₁in,
                          substClause σ D₂, hD₂in, vu, isResolvent_iff.mpr
                            ⟨hD₁_eq ▸ mem_insert_self _ _, hD₂_eq ▸ mem_insert_self _ _,
                              hEq ▸ hntR, hEq⟩⟩)
          · obtain ⟨hEsub, -⟩ := isWeakening_iff.mp hW
            have hEnt : ¬ SymTrivial σ E := fun h => htriv (symTrivial_mono hEsub h)
            have hEin := (hinv E hE).resolve_left hEnt
            exact isResStep_iff.mpr (Or.inr ⟨substClause σ E, hEin,
              isWeakening_iff.mpr ⟨substClause_mono hEsub, hntR⟩⟩)
        refine ⟨ds ++ [substClause σ cs[k]], by simp; omega,
          hdderiv.append (IsClauseDerivation.singleton hstep_new), fun C hC => ?_⟩
        rw [union_toFinset_take_succ Φ cs hlt] at hC
        rcases mem_insert.mp hC with rfl | hCold
        · exact Or.inr (by simp)
        · rcases hinv C hCold with h | h
          · exact Or.inl h
          · exact Or.inr (by
              simp only [List.toFinset_append, List.toFinset_cons, List.toFinset_nil,
                insert_empty_eq, ← union_assoc]
              exact mem_union_left _ h)
  obtain ⟨ds, hdslen, hdderiv, hinv⟩ := hbuild cs.length le_rfl
  rw [List.take_length] at hinv
  have hbot_nt : ¬ SymTrivial σ (∅ : Finset (Literal V)) := by
    rintro (⟨l, hl, -⟩ | ht)
    · simp at hl
    · obtain ⟨m, hm, -⟩ := isTautology_iff.mp ht
      simp [substClause] at hm
  have hbot_in : (∅ : Finset (Literal V)) ∈ Ψ ∪ ds.toFinset := by
    have h := (hinv ∅ hbot).resolve_left hbot_nt
    have he : substClause σ (∅ : Finset (Literal V)) = ∅ := by simp [substClause]
    rwa [he] at h
  exact ⟨traceOfClauses Ψ ds, isResProof_iff.mpr (isClauseProof_traceOfClauses hdderiv hbot_in),
    by simp; omega⟩

/-- Normalization of extended resolution proofs (`main.tex:857-865`): every `ER` proof `(Λ, pf)`
of `Γ` yields a clean `ER` proof `(Λ', pf')` with `|Λ'| + |pf'| ≤ |Λ| + |pf|`, clean extension
sequence `steps'` (distinct variables `p.1 ≠ q.1` in prior vars, so `|Λ'| = 3 * steps'.length`),
and `ProofNoNewVars (Γ ∪ Λ') pf'`. -/
theorem er_normalize {Γ Λ : ClauseSet V} {pf : List (ClauseSet V)}
    (hER : IsERProof Γ Λ pf) :
    ∃ steps' Λ' pf',
      IsCleanExtensionSeq Γ steps' Λ' ∧
      IsResProof (Γ ∪ Λ') pf' ∧
      ProofNoNewVars (Γ ∪ Λ') pf' ∧
      Λ'.card + pf'.length ≤ Λ.card + pf.length := by
  obtain ⟨hext_ex, hres⟩ := isERProof_iff.mp hER
  obtain ⟨steps, hext⟩ := isExtension_iff.mp hext_ex
  have hstep_norm : ∀ {steps Λ}, IsExtensionSeq Γ steps Λ →
      ∃ (σ : V → SymLit V) (steps' : List (V × Literal V × Literal V)) (Λ' : ClauseSet V),
        IsCleanExtensionSeq Γ steps' Λ' ∧
        Λ'.card ≤ Λ.card ∧
        varsFormula (Γ ∪ Λ') ⊆ varsFormula (Γ ∪ Λ) ∧
        (∀ v ∈ varsFormula Γ, σ v = .inr (v, true)) ∧
        (∀ v m, σ v = .inr m → m.1 ∈ varsFormula (Γ ∪ Λ')) ∧
        (∀ C ∈ Γ ∪ Λ, SymTrivial σ C ∨ substClause σ C ∈ Γ ∪ Λ') := by
    intro steps Λ hext
    induction hext with
    | nil =>
      let σ₀ : V → SymLit V := fun v => if v ∈ varsFormula Γ then .inr (v, true) else .inl false
      refine ⟨σ₀, [], ∅, .nil Γ, le_rfl, Subset.rfl, ?_, ?_, ?_⟩
      · intro v hv; simp only [σ₀, hv, ↓reduceIte]
      · intro v m hm
        by_cases hv : v ∈ varsFormula Γ
        · simp only [σ₀, hv, ↓reduceIte, Sum.inr.injEq] at hm
          subst hm; simpa using hv
        · simp only [σ₀, hv, ↓reduceIte] at hm
          cases hm
      · intro C hC
        simp only [union_empty] at hC ⊢
        right
        have hCeq : substClause σ₀ C = C := by
          ext m
          rw [mem_substClause]
          constructor
          · rintro ⟨l, hl, heq⟩
            have hvl : l.1 ∈ varsFormula Γ :=
              mem_varsFormula.mpr ⟨C, hC, mem_varsClause.mpr ⟨l.2, hl⟩⟩
            rcases l with ⟨v, b⟩
            dsimp at hvl
            have hσv : σ₀ v = .inr (v, true) := by simp only [σ₀, hvl, ↓reduceIte]
            cases b
            · simp only [evalLitSym, Bool.false_eq_true, ↓reduceIte, hσv, negSym,
                Std.Sat.Literal.negate, Bool.not_true, Sum.inr.injEq] at heq
              subst heq; exact hl
            · simp only [evalLitSym, ↓reduceIte, hσv, Sum.inr.injEq] at heq
              subst heq; exact hl
          · intro hm
            have hvm : m.1 ∈ varsFormula Γ :=
              mem_varsFormula.mpr ⟨C, hC, mem_varsClause.mpr ⟨m.2, hm⟩⟩
            refine ⟨m, hm, ?_⟩
            rcases m with ⟨v, b⟩
            dsimp at hvm
            have hσv : σ₀ v = .inr (v, true) := by simp only [σ₀, hvm, ↓reduceIte]
            cases b <;> simp [evalLitSym, negSym, hσv, Std.Sat.Literal.negate]
        rwa [hCeq]
    | @cons Λ steps x p q hprev hfresh hxp hxq hpq ih =>
      obtain ⟨σ, steps', Λ', hclean, hcard, hvars_sub, hσΓ, hσimg, hmap⟩ := ih
      have hx_not_Λ' : x ∉ varsFormula (Γ ∪ Λ') := fun h => hfresh (hvars_sub h)
      have hx_not_Γ : x ∉ varsFormula Γ := fun h =>
        hfresh (by rw [varsFormula_union]; exact mem_union_left _ h)
      have hupd_old : ∀ (s : SymLit V) (C : Finset (Literal V)), C ∈ Γ ∪ Λ →
          (SymTrivial (Function.update σ x s) C ∨
            substClause (Function.update σ x s) C ∈ Γ ∪ Λ') := by
        intro s C hC
        have hxC : x ∉ varsClause C := fun h => hfresh (mem_varsFormula.mpr ⟨C, hC, h⟩)
        rw [symTrivial_update_of_not_mem hxC, substClause_update_of_not_mem hxC]
        exact hmap C hC
      have hupd_p : ∀ s, evalLitSym (Function.update σ x s) p = evalLitSym σ p := by
        intro s; simp [evalLitSym, Function.update_of_ne hxp.symm]
      have hupd_q : ∀ s, evalLitSym (Function.update σ x s) q = evalLitSym σ q := by
        intro s; simp [evalLitSym, Function.update_of_ne hxq.symm]
      have hupd_np : ∀ s,
          evalLitSym (Function.update σ x s) p.negate = negSym (evalLitSym σ p) := by
        intro s; rw [evalLitSym_negate, hupd_p]
      have hupd_nq : ∀ s,
          evalLitSym (Function.update σ x s) q.negate = negSym (evalLitSym σ q) := by
        intro s; rw [evalLitSym_negate, hupd_q]
      have hcard_le_next : Λ'.card ≤ (Λ ∪ extensionClauses x p q).card :=
        hcard.trans (card_le_card subset_union_left)
      have hvars_sub_next :
          varsFormula (Γ ∪ Λ') ⊆ varsFormula (Γ ∪ (Λ ∪ extensionClauses x p q)) :=
        hvars_sub.trans (varsFormula_mono (union_subset_union_right subset_union_left))
      have hdrop : ∀ s : SymLit V,
          (∀ m, s = .inr m → m.1 ∈ varsFormula (Γ ∪ Λ')) →
          (∀ C ∈ extensionClauses x p q, SymTrivial (Function.update σ x s) C) →
          ∃ (σ' : V → SymLit V) (steps'' : List (V × Literal V × Literal V)) (Λ'' : ClauseSet V),
            IsCleanExtensionSeq Γ steps'' Λ'' ∧
            Λ''.card ≤ (Λ ∪ extensionClauses x p q).card ∧
            varsFormula (Γ ∪ Λ'') ⊆ varsFormula (Γ ∪ (Λ ∪ extensionClauses x p q)) ∧
            (∀ v ∈ varsFormula Γ, σ' v = .inr (v, true)) ∧
            (∀ v m, σ' v = .inr m → m.1 ∈ varsFormula (Γ ∪ Λ'')) ∧
            (∀ C ∈ Γ ∪ (Λ ∪ extensionClauses x p q),
              SymTrivial σ' C ∨ substClause σ' C ∈ Γ ∪ Λ'') := by
        intro s hsimg htriv_ext
        refine ⟨Function.update σ x s, steps', Λ', hclean, hcard_le_next, hvars_sub_next,
          fun v hv => by
            have hne : v ≠ x := fun h => hx_not_Γ (h ▸ hv)
            rw [Function.update_of_ne hne]; exact hσΓ v hv,
          fun v m hm => by
            by_cases hvx : v = x
            · subst hvx; simp only [Function.update_self] at hm; exact hsimg m hm
            · rw [Function.update_of_ne hvx] at hm; exact hσimg v m hm,
          fun C hC => ?_⟩
        rw [← union_assoc] at hC
        rcases mem_union.mp hC with hCold | hCext
        · exact hupd_old s C hCold
        · exact Or.inl (htriv_ext C hCext)
      have himg_eval : ∀ (l : Literal V) (m : Literal V),
          evalLitSym σ l = .inr m → m.1 ∈ varsFormula (Γ ∪ Λ') := by
        intro l m heq
        rcases l with ⟨v, b⟩
        cases b
        · simp only [evalLitSym, Bool.false_eq_true, ↓reduceIte] at heq
          cases hσv : σ v with
          | inl b' => simp [hσv, negSym] at heq
          | inr m' =>
            simp only [hσv, negSym, Sum.inr.injEq] at heq
            have h1 := hσimg v m' hσv
            subst heq
            simpa [Std.Sat.Literal.negate] using h1
        · simp only [evalLitSym, ↓reduceIte] at heq
          exact hσimg v m heq
      cases hsp : evalLitSym σ p with
      | inl bp =>
        cases bp
        · -- `sp = false`: set `x := false`
          refine hdrop (.inl false) (by simp) fun C hC => ?_
          rw [mem_extensionClauses] at hC
          rcases hC with rfl | rfl | rfl
          · exact Or.inl ⟨(x, false), by simp, by simp [evalLitSym, negSym]⟩
          · exact Or.inl ⟨(x, false), by simp, by simp [evalLitSym, negSym]⟩
          · exact Or.inl ⟨p.negate, by simp, by rw [hupd_np, hsp]; rfl⟩
        · -- `sp = true`: inspect `sq`
          cases hsq : evalLitSym σ q with
          | inl bq =>
            cases bq
            · refine hdrop (.inl false) (by simp) fun C hC => ?_
              rw [mem_extensionClauses] at hC
              rcases hC with rfl | rfl | rfl
              · exact Or.inl ⟨(x, false), by simp, by simp [evalLitSym, negSym]⟩
              · exact Or.inl ⟨(x, false), by simp, by simp [evalLitSym, negSym]⟩
              · exact Or.inl ⟨q.negate, by simp, by rw [hupd_nq, hsq]; rfl⟩
            · refine hdrop (.inl true) (by simp) fun C hC => ?_
              rw [mem_extensionClauses] at hC
              rcases hC with rfl | rfl | rfl
              · exact Or.inl ⟨p, by simp, by rw [hupd_p, hsp]⟩
              · exact Or.inl ⟨q, by simp, by rw [hupd_q, hsq]⟩
              · exact Or.inl ⟨(x, true), by simp, by simp [evalLitSym]⟩
          | inr l₂ =>
            refine hdrop (.inr l₂) (fun m hm => by
              cases hm; exact himg_eval q l₂ hsq) fun C hC => ?_
            rw [mem_extensionClauses] at hC
            rcases hC with rfl | rfl | rfl
            · exact Or.inl ⟨p, by simp, by rw [hupd_p, hsp]⟩
            · exact Or.inr (isTautology_iff.mpr ⟨l₂,
                mem_substClause.mpr ⟨q, by simp, by rw [hupd_q, hsq]⟩,
                mem_substClause.mpr ⟨(x, false), by simp, by simp [evalLitSym, negSym]⟩⟩)
            · exact Or.inr (isTautology_iff.mpr ⟨l₂,
                mem_substClause.mpr ⟨(x, true), by simp, by simp [evalLitSym]⟩,
                mem_substClause.mpr ⟨q.negate, by simp, by rw [hupd_nq, hsq]; rfl⟩⟩)
      | inr l₁ =>
        cases hsq : evalLitSym σ q with
        | inl bq =>
          cases bq
          · refine hdrop (.inl false) (by simp) fun C hC => ?_
            rw [mem_extensionClauses] at hC
            rcases hC with rfl | rfl | rfl
            · exact Or.inl ⟨(x, false), by simp, by simp [evalLitSym, negSym]⟩
            · exact Or.inl ⟨(x, false), by simp, by simp [evalLitSym, negSym]⟩
            · exact Or.inl ⟨q.negate, by simp, by rw [hupd_nq, hsq]; rfl⟩
          · refine hdrop (.inr l₁) (fun m hm => by
              cases hm; exact himg_eval p l₁ hsp) fun C hC => ?_
            rw [mem_extensionClauses] at hC
            rcases hC with rfl | rfl | rfl
            · exact Or.inr (isTautology_iff.mpr ⟨l₁,
                mem_substClause.mpr ⟨p, by simp, by rw [hupd_p, hsp]⟩,
                mem_substClause.mpr ⟨(x, false), by simp, by simp [evalLitSym, negSym]⟩⟩)
            · exact Or.inl ⟨q, by simp, by rw [hupd_q, hsq]⟩
            · exact Or.inr (isTautology_iff.mpr ⟨l₁,
                mem_substClause.mpr ⟨(x, true), by simp, by simp [evalLitSym]⟩,
                mem_substClause.mpr ⟨p.negate, by simp, by rw [hupd_np, hsp]; rfl⟩⟩)
        | inr l₂ =>
          by_cases hsame : l₁.1 = l₂.1
          · rcases l₁ with ⟨v₁, b₁⟩
            rcases l₂ with ⟨v₂, b₂⟩
            dsimp at hsame
            subst hsame
            by_cases hb : b₁ = b₂
            · subst hb
              refine hdrop (.inr (v₁, b₁)) (fun m hm => by
                cases hm; exact himg_eval p (v₁, b₁) hsp) fun C hC => ?_
              rw [mem_extensionClauses] at hC
              rcases hC with rfl | rfl | rfl
              · exact Or.inr (isTautology_iff.mpr ⟨(v₁, b₁),
                  mem_substClause.mpr ⟨p, by simp, by rw [hupd_p, hsp]⟩,
                  mem_substClause.mpr ⟨(x, false), by simp, by simp [evalLitSym, negSym]⟩⟩)
              · exact Or.inr (isTautology_iff.mpr ⟨(v₁, b₁),
                  mem_substClause.mpr ⟨q, by simp, by rw [hupd_q, hsq]⟩,
                  mem_substClause.mpr ⟨(x, false), by simp, by simp [evalLitSym, negSym]⟩⟩)
              · exact Or.inr (isTautology_iff.mpr ⟨(v₁, b₁),
                  mem_substClause.mpr ⟨(x, true), by simp, by simp [evalLitSym]⟩,
                  mem_substClause.mpr ⟨p.negate, by simp, by rw [hupd_np, hsp]; rfl⟩⟩)
            · have hneg12 : (v₁, b₂) = Std.Sat.Literal.negate (v₁, b₁) := by
                cases b₁ <;> cases b₂
                · exact absurd rfl hb
                · rfl
                · rfl
                · exact absurd rfl hb
              refine hdrop (.inl false) (by simp) fun C hC => ?_
              rw [mem_extensionClauses] at hC
              rcases hC with rfl | rfl | rfl
              · exact Or.inl ⟨(x, false), by simp, by simp [evalLitSym, negSym]⟩
              · exact Or.inl ⟨(x, false), by simp, by simp [evalLitSym, negSym]⟩
              · refine Or.inr (isTautology_iff.mpr ⟨Std.Sat.Literal.negate (v₁, b₁),
                  mem_substClause.mpr ⟨p.negate, by simp, by rw [hupd_np, hsp]; rfl⟩,
                  mem_substClause.mpr ⟨q.negate, by simp, by
                    rw [hupd_nq, hsq, hneg12]; simp [negSym, negate_negate]⟩⟩)
          · -- Keep `x` with clean literals `l₁`, `l₂` (`l₁.1 ≠ l₂.1`)!
            have hl₁mem : l₁.1 ∈ varsFormula (Γ ∪ Λ') := himg_eval p l₁ hsp
            have hl₂mem : l₂.1 ∈ varsFormula (Γ ∪ Λ') := himg_eval q l₂ hsq
            have hclean' : IsCleanExtensionSeq Γ ((x, l₁, l₂) :: steps')
                (Λ' ∪ extensionClauses x l₁ l₂) :=
              .cons hclean hx_not_Λ' hl₁mem hl₂mem hsame
            have hp_ne_q : p ≠ q := by
              intro hpq_eq
              subst hpq_eq
              rw [hsp] at hsq
              cases hsq
              exact hsame rfl
            have hxl₁ : x ≠ l₁.1 := fun h => hx_not_Λ' (h ▸ hl₁mem)
            have hxl₂ : x ≠ l₂.1 := fun h => hx_not_Λ' (h ▸ hl₂mem)
            have hcard' : (Λ' ∪ extensionClauses x l₁ l₂).card ≤
                (Λ ∪ extensionClauses x p q).card := by
              rw [card_union_of_disjoint (disjoint_extensionClauses_of_fresh hx_not_Λ'),
                card_union_of_disjoint (disjoint_extensionClauses_of_fresh hfresh),
                extensionClauses_card_eq_three hxl₁ hxl₂ (fun h => hsame (congrArg Prod.fst h)),
                extensionClauses_card_eq_three hxp hxq hp_ne_q]
              omega
            have hvars' : varsFormula (Γ ∪ (Λ' ∪ extensionClauses x l₁ l₂)) ⊆
                varsFormula (Γ ∪ (Λ ∪ extensionClauses x p q)) := by
              rw [hclean'.vars_eq]
              intro v hv
              simp only [List.map_cons, List.toFinset_cons, mem_union, mem_insert] at hv
              rcases hv with hvΓ | hvx | hvs
              · exact mem_varsFormula.mpr (by
                  obtain ⟨C, hC, hvC⟩ := mem_varsFormula.mp hvΓ
                  exact ⟨C, mem_union_left _ hC, hvC⟩)
              · rw [hvx]
                exact mem_varsFormula.mpr ⟨{(x, false), p},
                  mem_union_right _ (mem_union_right _ (mem_extensionClauses.mpr (Or.inl rfl))),
                  mem_varsClause.mpr ⟨false, by simp⟩⟩
              · exact hvars_sub_next (hclean.vars_eq ▸ mem_union_right _ hvs)
            let σ' := Function.update σ x (.inr (x, true))
            refine ⟨σ', (x, l₁, l₂) :: steps', Λ' ∪ extensionClauses x l₁ l₂,
              hclean', hcard', hvars', ?_, ?_, ?_⟩
            · intro v hv
              have hne : v ≠ x := fun h => hx_not_Γ (h ▸ hv)
              dsimp only [σ']
              rw [Function.update_of_ne hne]; exact hσΓ v hv
            · intro v m hm
              by_cases hvx : v = x
              · subst hvx
                simp only [σ', Function.update_self, Sum.inr.injEq] at hm
                subst hm
                rw [hclean'.vars_eq]; simp
              · dsimp only [σ'] at hm
                rw [Function.update_of_ne hvx] at hm
                exact (varsFormula_mono (union_subset_union_right subset_union_left))
                  (hσimg v m hm)
            · intro C hC
              rw [← union_assoc] at hC
              rcases mem_union.mp hC with hCold | hCext
              · rcases hupd_old (.inr (x, true)) C hCold with ht | hin
                · exact Or.inl ht
                · exact Or.inr (by rw [← union_assoc]; exact mem_union_left _ hin)
              · right
                rw [← union_assoc]
                apply mem_union_right
                rw [mem_extensionClauses] at hCext ⊢
                rcases hCext with rfl | rfl | rfl
                · left
                  ext m
                  simp only [mem_substClause, mem_insert, mem_singleton]
                  constructor
                  · rintro ⟨l, rfl | rfl, heq⟩
                    · simp only [σ', evalLitSym, Bool.false_eq_true, ↓reduceIte,
                        Function.update_self, negSym, Std.Sat.Literal.negate, Bool.not_true,
                        Sum.inr.injEq] at heq
                      exact Or.inl heq.symm
                    · rw [hupd_p, hsp] at heq
                      exact Or.inr (Sum.inr.inj heq).symm
                  · rintro (rfl | rfl)
                    · exact ⟨(x, false), Or.inl rfl, by
                        simp [σ', evalLitSym, negSym, Std.Sat.Literal.negate]⟩
                    · exact ⟨p, Or.inr rfl, by rw [hupd_p, hsp]⟩
                · right; left
                  ext m
                  simp only [mem_substClause, mem_insert, mem_singleton]
                  constructor
                  · rintro ⟨l, rfl | rfl, heq⟩
                    · simp only [σ', evalLitSym, Bool.false_eq_true, ↓reduceIte,
                        Function.update_self, negSym, Std.Sat.Literal.negate, Bool.not_true,
                        Sum.inr.injEq] at heq
                      exact Or.inl heq.symm
                    · rw [hupd_q, hsq] at heq
                      exact Or.inr (Sum.inr.inj heq).symm
                  · rintro (rfl | rfl)
                    · exact ⟨(x, false), Or.inl rfl, by
                        simp [σ', evalLitSym, negSym, Std.Sat.Literal.negate]⟩
                    · exact ⟨q, Or.inr rfl, by rw [hupd_q, hsq]⟩
                · right; right
                  ext m
                  simp only [mem_substClause, mem_insert, mem_singleton]
                  constructor
                  · rintro ⟨l, rfl | rfl | rfl, heq⟩
                    · simp only [σ', evalLitSym, ↓reduceIte, Function.update_self,
                        Sum.inr.injEq] at heq
                      exact Or.inl heq.symm
                    · rw [hupd_np, hsp] at heq
                      exact Or.inr (Or.inl (Sum.inr.inj heq).symm)
                    · rw [hupd_nq, hsq] at heq
                      exact Or.inr (Or.inr (Sum.inr.inj heq).symm)
                  · rintro (rfl | rfl | rfl)
                    · exact ⟨(x, true), Or.inl rfl, by simp [σ', evalLitSym]⟩
                    · exact ⟨p.negate, Or.inr (Or.inl rfl), by rw [hupd_np, hsp]; rfl⟩
                    · exact ⟨q.negate, Or.inr (Or.inr rfl), by rw [hupd_nq, hsq]; rfl⟩
  obtain ⟨σ, steps', Λ', hclean, hcard, -, -, -, hmap⟩ := hstep_norm hext
  obtain ⟨pf₁, hpf₁, hlen₁⟩ := res_proof_subst hres hmap
  obtain ⟨pf₂, hpf₂, hlen₂, hvars₂⟩ := hpf₁.restrict_to_vars
  exact ⟨steps', Λ', pf₂, hclean, hpf₂, hvars₂, by omega⟩

end ERNormalization


end Papers.arxiv_2401_11266
