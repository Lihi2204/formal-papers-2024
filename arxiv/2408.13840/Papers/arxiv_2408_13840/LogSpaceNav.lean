module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manuel Bodirsky, Marcin Kozik, Florent
   Madelaine, Barnaby Martin, Michal Wrona, "Model-checking positive equality free logic on a
   fixed structure (direttissima)", arXiv:2408.13840, https://arxiv.org/abs/2408.13840. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2408_13840.LogSpaceSubroutines

/-!
# Zipper Tree Contexts and Ancestor/Parent Loops for `logMachine`

Zipper tree contexts (`TreeCtx`), subformula-interval characterization, and reachability
proofs for the parent-search (`parLoop`) and ancestor-binding (`ancLoop`) loops supporting
the logspace evaluator in `LogSpace.lean`.
-/

public section

namespace Papers.arxiv_2408_13840

open FirstOrder FirstOrder.Language Cslib.Logic Cslib.Complexity Turing Turing.MultiTapeTM

section LogSpaceNav

/-! ### Zipper tree contexts for ancestor / parent / DFS verification -/

/-- Zipper context locating a subformula inside a root formula. -/
inductive TreeCtx (L : Language.{0, 0}) : Type where
  | root
  | andL (ctx : TreeCtx L) (right : PEFFormula L)
  | andR (ctx : TreeCtx L) (left : PEFFormula L)
  | orL (ctx : TreeCtx L) (right : PEFFormula L)
  | orR (ctx : TreeCtx L) (left : PEFFormula L)
  | allC (ctx : TreeCtx L) (x : ℕ)
  | exC (ctx : TreeCtx L) (x : ℕ)

/-- Internal helper `TreeCtx.plug` for the logspace evaluator. -/
@[expose] def TreeCtx.plug {L : Language.{0, 0}} : TreeCtx L → PEFFormula L → PEFFormula L
  | .root, φ => φ
  | .andL ctx r, φ => ctx.plug (φ.and r)
  | .andR ctx l, φ => ctx.plug (l.and φ)
  | .orL ctx r, φ => ctx.plug (φ.or r)
  | .orR ctx l, φ => ctx.plug (l.or φ)
  | .allC ctx x, φ => ctx.plug (φ.all x)
  | .exC ctx x, φ => ctx.plug (φ.ex x)

/-- Internal helper `TreeCtx.preTokens` for the logspace evaluator. -/
@[expose] def TreeCtx.preTokens {L : Language.{0, 0}} (v : Vocabulary L) :
    TreeCtx L → List PEFToken
  | .root => []
  | .andL ctx _ => ctx.preTokens v ++ [(.and, 0, [])]
  | .andR ctx l => ctx.preTokens v ++ [(.and, 0, [])] ++ l.tokens v
  | .orL ctx _ => ctx.preTokens v ++ [(.or, 0, [])]
  | .orR ctx l => ctx.preTokens v ++ [(.or, 0, [])] ++ l.tokens v
  | .allC ctx x => ctx.preTokens v ++ [(.all, x, [])]
  | .exC ctx x => ctx.preTokens v ++ [(.ex, x, [])]

/-- `TreeCtx.preTokens` on `.andL`. -/
@[simp] theorem TreeCtx.preTokens_andL {L : Language.{0, 0}} (v : Vocabulary L) (ctx : TreeCtx L)
    (r : PEFFormula L) : (ctx.andL r).preTokens v = ctx.preTokens v ++ [(.and, 0, [])] := rfl
/-- `TreeCtx.preTokens` on `.andR`. -/
@[simp] theorem TreeCtx.preTokens_andR {L : Language.{0, 0}} (v : Vocabulary L) (ctx : TreeCtx L)
    (l : PEFFormula L) :
    (ctx.andR l).preTokens v = ctx.preTokens v ++ [(.and, 0, [])] ++ l.tokens v := rfl
/-- `TreeCtx.preTokens` on `.orL`. -/
@[simp] theorem TreeCtx.preTokens_orL {L : Language.{0, 0}} (v : Vocabulary L) (ctx : TreeCtx L)
    (r : PEFFormula L) : (ctx.orL r).preTokens v = ctx.preTokens v ++ [(.or, 0, [])] := rfl
/-- `TreeCtx.preTokens` on `.orR`. -/
@[simp] theorem TreeCtx.preTokens_orR {L : Language.{0, 0}} (v : Vocabulary L) (ctx : TreeCtx L)
    (l : PEFFormula L) :
    (ctx.orR l).preTokens v = ctx.preTokens v ++ [(.or, 0, [])] ++ l.tokens v := rfl
/-- `TreeCtx.preTokens` on `.allC`. -/
@[simp] theorem TreeCtx.preTokens_allC {L : Language.{0, 0}} (v : Vocabulary L) (ctx : TreeCtx L)
    (x : ℕ) : (ctx.allC x).preTokens v = ctx.preTokens v ++ [(.all, x, [])] := rfl
/-- `TreeCtx.preTokens` on `.exC`. -/
@[simp] theorem TreeCtx.preTokens_exC {L : Language.{0, 0}} (v : Vocabulary L) (ctx : TreeCtx L)
    (x : ℕ) : (ctx.exC x).preTokens v = ctx.preTokens v ++ [(.ex, x, [])] := rfl

/-- Internal helper `TreeCtx.postTokens` for the logspace evaluator. -/
@[expose] def TreeCtx.postTokens {L : Language.{0, 0}} (v : Vocabulary L) :
    TreeCtx L → List PEFToken
  | .root => []
  | .andL ctx r => r.tokens v ++ ctx.postTokens v
  | .andR ctx _ => ctx.postTokens v
  | .orL ctx r => r.tokens v ++ ctx.postTokens v
  | .orR ctx _ => ctx.postTokens v
  | .allC ctx _ => ctx.postTokens v
  | .exC ctx _ => ctx.postTokens v

/-- Internal helper `TreeCtx.tokens_plug` for the logspace evaluator. -/
theorem TreeCtx.tokens_plug {L : Language.{0, 0}} (v : Vocabulary L) :
    ∀ (ctx : TreeCtx L) (φ : PEFFormula L),
      (ctx.plug φ).tokens v = ctx.preTokens v ++ φ.tokens v ++ ctx.postTokens v
  | .root, _ => by simp [TreeCtx.plug, TreeCtx.preTokens, TreeCtx.postTokens]
  | .andL ctx _, _ | .andR ctx _, _ | .orL ctx _, _ | .orR ctx _, _ => by
    simp [TreeCtx.plug, TreeCtx.postTokens, TreeCtx.tokens_plug v ctx, List.append_assoc]
  | .allC ctx _, _ | .exC ctx _, _ => by
    simp [TreeCtx.plug, TreeCtx.postTokens, TreeCtx.tokens_plug v ctx, List.append_assoc]

/-- Internal helper `TreeCtx.qPrefix` for the logspace evaluator. -/
@[expose] def TreeCtx.qPrefix {L : Language.{0, 0}} : TreeCtx L → List (QKind × ℕ)
  | .root => []
  | .andL ctx _ => ctx.qPrefix
  | .andR ctx _ => ctx.qPrefix
  | .orL ctx _ => ctx.qPrefix
  | .orR ctx _ => ctx.qPrefix
  | .allC ctx x => ctx.qPrefix ++ [(.all, x)]
  | .exC ctx x => ctx.qPrefix ++ [(.ex, x)]

/-- `TreeCtx.qPrefix` on `.andL`. -/
@[simp] theorem TreeCtx.qPrefix_andL {L : Language.{0, 0}} (ctx : TreeCtx L) (r : PEFFormula L) :
    (ctx.andL r).qPrefix = ctx.qPrefix := rfl
/-- `TreeCtx.qPrefix` on `.andR`. -/
@[simp] theorem TreeCtx.qPrefix_andR {L : Language.{0, 0}} (ctx : TreeCtx L) (l : PEFFormula L) :
    (ctx.andR l).qPrefix = ctx.qPrefix := rfl
/-- `TreeCtx.qPrefix` on `.orL`. -/
@[simp] theorem TreeCtx.qPrefix_orL {L : Language.{0, 0}} (ctx : TreeCtx L) (r : PEFFormula L) :
    (ctx.orL r).qPrefix = ctx.qPrefix := rfl
/-- `TreeCtx.qPrefix` on `.orR`. -/
@[simp] theorem TreeCtx.qPrefix_orR {L : Language.{0, 0}} (ctx : TreeCtx L) (l : PEFFormula L) :
    (ctx.orR l).qPrefix = ctx.qPrefix := rfl
/-- `TreeCtx.qPrefix` on `.allC`. -/
@[simp] theorem TreeCtx.qPrefix_allC {L : Language.{0, 0}} (ctx : TreeCtx L) (x : ℕ) :
    (ctx.allC x).qPrefix = ctx.qPrefix ++ [(.all, x)] := rfl
/-- `TreeCtx.qPrefix` on `.exC`. -/
@[simp] theorem TreeCtx.qPrefix_exC {L : Language.{0, 0}} (ctx : TreeCtx L) (x : ℕ) :
    (ctx.exC x).qPrefix = ctx.qPrefix ++ [(.ex, x)] := rfl

/-- Internal helper `TreeCtx.qIndices` for the logspace evaluator. -/
@[expose] def TreeCtx.qIndices {L : Language.{0, 0}} (v : Vocabulary L) : TreeCtx L → List ℕ
  | .root => []
  | .andL ctx _ => ctx.qIndices v
  | .andR ctx _ => ctx.qIndices v
  | .orL ctx _ => ctx.qIndices v
  | .orR ctx _ => ctx.qIndices v
  | .allC ctx _ => ctx.qIndices v ++ [(ctx.preTokens v).length]
  | .exC ctx _ => ctx.qIndices v ++ [(ctx.preTokens v).length]

private def TreeCtx.comp {L : Language.{0, 0}} (outer : TreeCtx L) : TreeCtx L → TreeCtx L
  | .root => outer
  | .andL c r => .andL (outer.comp c) r
  | .andR c l => .andR (outer.comp c) l
  | .orL c r => .orL (outer.comp c) r
  | .orR c l => .orR (outer.comp c) l
  | .allC c x => .allC (outer.comp c) x
  | .exC c x => .exC (outer.comp c) x

private theorem TreeCtx.plug_comp {L : Language.{0, 0}} (outer : TreeCtx L) :
    ∀ (inner : TreeCtx L) (ψ : PEFFormula L),
      (outer.comp inner).plug ψ = outer.plug (inner.plug ψ)
  | .root, _ => rfl
  | .andL c r, ψ => TreeCtx.plug_comp outer c (ψ.and r)
  | .andR c l, ψ => TreeCtx.plug_comp outer c (l.and ψ)
  | .orL c r, ψ => TreeCtx.plug_comp outer c (ψ.or r)
  | .orR c l, ψ => TreeCtx.plug_comp outer c (l.or ψ)
  | .allC c x, ψ => TreeCtx.plug_comp outer c (ψ.all x)
  | .exC c x, ψ => TreeCtx.plug_comp outer c (ψ.ex x)

private theorem TreeCtx.preTokens_comp {L : Language.{0, 0}} (v : Vocabulary L)
    (outer : TreeCtx L) :
    ∀ (inner : TreeCtx L),
      (outer.comp inner).preTokens v = outer.preTokens v ++ inner.preTokens v
  | .root => by simp [TreeCtx.comp, TreeCtx.preTokens]
  | .andL c _ | .andR c _ | .orL c _ | .orR c _ => by
    simp [TreeCtx.comp, TreeCtx.preTokens, TreeCtx.preTokens_comp v outer c, List.append_assoc]
  | .allC c _ | .exC c _ => by
    simp [TreeCtx.comp, TreeCtx.preTokens, TreeCtx.preTokens_comp v outer c, List.append_assoc]

/-- Every token index `j < φ.size` in `φ.tokens v` begins a well-formed subformula `ψ` whose
token slice lies inside `φ.tokens v` (`j + ψ.size ≤ φ.size`). -/
theorem exists_subformula_at {L : Language.{0, 0}} (v : Vocabulary L) :
    ∀ (φ : PEFFormula L) (j : ℕ), j < φ.size →
      ∃ (ψ : PEFFormula L) (ctx : TreeCtx L),
        ctx.plug ψ = φ ∧ (ctx.preTokens v).length = j := by
  intro φ
  induction φ with
  | rel r args =>
    intro j hj
    have hj0 : j = 0 := by simp at hj; omega
    subst hj0
    exact ⟨.rel r args, .root, rfl, rfl⟩
  | and φ₁ φ₂ ih₁ ih₂ =>
    intro j hj
    cases j with
    | zero => exact ⟨φ₁.and φ₂, .root, rfl, rfl⟩
    | succ j =>
      by_cases h1 : j < φ₁.size
      · obtain ⟨ψ, ctx, hplug, hlen⟩ := ih₁ j h1
        refine ⟨ψ, (TreeCtx.andL .root φ₂).comp ctx, ?_, ?_⟩
        · rw [TreeCtx.plug_comp, hplug]; rfl
        · rw [TreeCtx.preTokens_comp, List.length_append, hlen]
          simp [TreeCtx.preTokens]; omega
      · obtain ⟨ψ, ctx, hplug, hlen⟩ := ih₂ (j - φ₁.size) (by simp at hj; omega)
        refine ⟨ψ, (TreeCtx.andR .root φ₁).comp ctx, ?_, ?_⟩
        · rw [TreeCtx.plug_comp, hplug]; rfl
        · rw [TreeCtx.preTokens_comp, List.length_append, hlen]
          simp [TreeCtx.preTokens, PEFFormula.length_tokens]; omega
  | or φ₁ φ₂ ih₁ ih₂ =>
    intro j hj
    cases j with
    | zero => exact ⟨φ₁.or φ₂, .root, rfl, rfl⟩
    | succ j =>
      by_cases h1 : j < φ₁.size
      · obtain ⟨ψ, ctx, hplug, hlen⟩ := ih₁ j h1
        refine ⟨ψ, (TreeCtx.orL .root φ₂).comp ctx, ?_, ?_⟩
        · rw [TreeCtx.plug_comp, hplug]; rfl
        · rw [TreeCtx.preTokens_comp, List.length_append, hlen]
          simp [TreeCtx.preTokens]; omega
      · obtain ⟨ψ, ctx, hplug, hlen⟩ := ih₂ (j - φ₁.size) (by simp at hj; omega)
        refine ⟨ψ, (TreeCtx.orR .root φ₁).comp ctx, ?_, ?_⟩
        · rw [TreeCtx.plug_comp, hplug]; rfl
        · rw [TreeCtx.preTokens_comp, List.length_append, hlen]
          simp [TreeCtx.preTokens, PEFFormula.length_tokens]; omega
  | all x φ ih =>
    intro j hj
    cases j with
    | zero => exact ⟨φ.all x, .root, rfl, rfl⟩
    | succ j =>
      obtain ⟨ψ, ctx, hplug, hlen⟩ := ih j (by simp at hj; omega)
      refine ⟨ψ, (TreeCtx.allC .root x).comp ctx, ?_, ?_⟩
      · rw [TreeCtx.plug_comp, hplug]; rfl
      · rw [TreeCtx.preTokens_comp, List.length_append, hlen]
        simp [TreeCtx.preTokens]; omega
  | ex x φ ih =>
    intro j hj
    cases j with
    | zero => exact ⟨φ.ex x, .root, rfl, rfl⟩
    | succ j =>
      obtain ⟨ψ, ctx, hplug, hlen⟩ := ih j (by simp at hj; omega)
      refine ⟨ψ, (TreeCtx.exC .root x).comp ctx, ?_, ?_⟩
      · rw [TreeCtx.plug_comp, hplug]; rfl
      · rw [TreeCtx.preTokens_comp, List.length_append, hlen]
        simp [TreeCtx.preTokens]; omega

/-- Uniqueness of subformula length at any given prefix position in a valid token list. -/
theorem tokens_prefix_unique {L : Language.{0, 0}} (v : Vocabulary L) :
    ∀ {φ₁ φ₂ : PEFFormula L} {rest₁ rest₂ : List PEFToken},
      φ₁.tokens v ++ rest₁ = φ₂.tokens v ++ rest₂ → φ₁ = φ₂ ∧ rest₁ = rest₂ := by
  intro φ₁
  induction φ₁ with
  | rel r₁ args₁ =>
    intro φ₂ rest₁ rest₂ h
    cases φ₂ with
    | rel r₂ args₂ =>
      simp only [PEFFormula.tokens_rel, List.cons_append, List.nil_append, List.cons.injEq] at h
      have hidx : v.index ⟨_, r₁⟩ = v.index ⟨_, r₂⟩ := congrArg (fun t => t.2.1) h.1
      have hsym : (⟨_, r₁⟩ : Σ k, L.Relations k) = ⟨_, r₂⟩ := by
        have h1 := v.symbol.apply_symm_apply ⟨_, r₁⟩
        have h2 := v.symbol.apply_symm_apply ⟨_, r₂⟩
        have heq : (v.symbol.symm ⟨_, r₁⟩ : Fin v.count) = v.symbol.symm ⟨_, r₂⟩ :=
          Fin.ext hidx
        rw [← h1, ← h2, heq]
      cases hsym
      have hargs : List.ofFn args₁ = List.ofFn args₂ := congrArg (fun t => t.2.2) h.1
      have hfun : args₁ = args₂ := by
        funext i
        have := congrArg (fun l => l[i.1]?) hargs
        simpa using this
      subst hfun
      exact ⟨rfl, h.2⟩
    | and _ _ | or _ _ | all _ _ | ex _ _ => simp at h
  | and a₁ b₁ iha ihb =>
    intro φ₂ rest₁ rest₂ h
    cases φ₂ with
    | and a₂ b₂ =>
      simp only [PEFFormula.tokens_and, List.cons_append, List.append_assoc, List.cons.injEq,
        true_and] at h
      obtain ⟨rfl, h'⟩ := iha h
      obtain ⟨rfl, rfl⟩ := ihb h'
      exact ⟨rfl, rfl⟩
    | rel _ _ | or _ _ | all _ _ | ex _ _ => simp at h
  | or a₁ b₁ iha ihb =>
    intro φ₂ rest₁ rest₂ h
    cases φ₂ with
    | or a₂ b₂ =>
      simp only [PEFFormula.tokens_or, List.cons_append, List.append_assoc, List.cons.injEq,
        true_and] at h
      obtain ⟨rfl, h'⟩ := iha h
      obtain ⟨rfl, rfl⟩ := ihb h'
      exact ⟨rfl, rfl⟩
    | rel _ _ | and _ _ | all _ _ | ex _ _ => simp at h
  | all x₁ a₁ iha =>
    intro φ₂ rest₁ rest₂ h
    cases φ₂ with
    | all x₂ a₂ =>
      simp only [PEFFormula.tokens_all, List.cons_append, List.cons.injEq, Prod.mk.injEq,
        true_and, and_true] at h
      obtain ⟨rfl, h'⟩ := h
      obtain ⟨rfl, rfl⟩ := iha h'
      exact ⟨rfl, rfl⟩
    | rel _ _ | and _ _ | or _ _ | ex _ _ => simp at h
  | ex x₁ a₁ iha =>
    intro φ₂ rest₁ rest₂ h
    cases φ₂ with
    | ex x₂ a₂ =>
      simp only [PEFFormula.tokens_ex, List.cons_append, List.cons.injEq, Prod.mk.injEq,
        true_and, and_true] at h
      obtain ⟨rfl, h'⟩ := h
      obtain ⟨rfl, rfl⟩ := iha h'
      exact ⟨rfl, rfl⟩
    | rel _ _ | and _ _ | or _ _ | all _ _ => simp at h

/-- Strict ancestor characterization: given `ctx : TreeCtx L` and subformula `ψ` at index
`k = (ctx.preTokens v).length`, every token `j < k` has a unique subformula `χ` of size `χ.size`,
and `k < j + χ.size` iff `j` is one of the direct ancestor positions of `ctx`. Moreover, the
strictly largest such `j` (for `ctx ≠ .root`) is the immediate parent of `ψ`, and the quantifier
positions among them are exactly `ctx.qIndices v` matching `ctx.qPrefix`. -/
@[expose] def TreeCtx.ancIndices {L : Language.{0, 0}} (v : Vocabulary L) : TreeCtx L → List ℕ
  | .root => []
  | .andL ctx _ => ctx.ancIndices v ++ [(ctx.preTokens v).length]
  | .andR ctx _ => ctx.ancIndices v ++ [(ctx.preTokens v).length]
  | .orL ctx _ => ctx.ancIndices v ++ [(ctx.preTokens v).length]
  | .orR ctx _ => ctx.ancIndices v ++ [(ctx.preTokens v).length]
  | .allC ctx _ => ctx.ancIndices v ++ [(ctx.preTokens v).length]
  | .exC ctx _ => ctx.ancIndices v ++ [(ctx.preTokens v).length]

/-- `TreeCtx.ancIndices` on `.andL`. -/
@[simp] theorem TreeCtx.ancIndices_andL {L : Language.{0, 0}} (v : Vocabulary L) (ctx : TreeCtx L)
    (r : PEFFormula L) :
    (ctx.andL r).ancIndices v = ctx.ancIndices v ++ [(ctx.preTokens v).length] := rfl
/-- `TreeCtx.ancIndices` on `.andR`. -/
@[simp] theorem TreeCtx.ancIndices_andR {L : Language.{0, 0}} (v : Vocabulary L) (ctx : TreeCtx L)
    (l : PEFFormula L) :
    (ctx.andR l).ancIndices v = ctx.ancIndices v ++ [(ctx.preTokens v).length] := rfl
/-- `TreeCtx.ancIndices` on `.orL`. -/
@[simp] theorem TreeCtx.ancIndices_orL {L : Language.{0, 0}} (v : Vocabulary L) (ctx : TreeCtx L)
    (r : PEFFormula L) :
    (ctx.orL r).ancIndices v = ctx.ancIndices v ++ [(ctx.preTokens v).length] := rfl
/-- `TreeCtx.ancIndices` on `.orR`. -/
@[simp] theorem TreeCtx.ancIndices_orR {L : Language.{0, 0}} (v : Vocabulary L) (ctx : TreeCtx L)
    (l : PEFFormula L) :
    (ctx.orR l).ancIndices v = ctx.ancIndices v ++ [(ctx.preTokens v).length] := rfl
/-- `TreeCtx.ancIndices` on `.allC`. -/
@[simp] theorem TreeCtx.ancIndices_allC {L : Language.{0, 0}} (v : Vocabulary L) (ctx : TreeCtx L)
    (x : ℕ) : (ctx.allC x).ancIndices v = ctx.ancIndices v ++ [(ctx.preTokens v).length] := rfl
/-- `TreeCtx.ancIndices` on `.exC`. -/
@[simp] theorem TreeCtx.ancIndices_exC {L : Language.{0, 0}} (v : Vocabulary L) (ctx : TreeCtx L)
    (x : ℕ) : (ctx.exC x).ancIndices v = ctx.ancIndices v ++ [(ctx.preTokens v).length] := rfl

/-- Internal helper `TreeCtx.ancIndices_lt` for the logspace evaluator. -/
theorem TreeCtx.ancIndices_lt {L : Language.{0, 0}} (v : Vocabulary L) :
    ∀ (ctx : TreeCtx L) (j : ℕ), j ∈ ctx.ancIndices v → j < (ctx.preTokens v).length
  | .root, _, h => by simp [TreeCtx.ancIndices] at h
  | .andL ctx _, j, h | .andR ctx _, j, h | .orL ctx _, j, h | .orR ctx _, j, h
  | .allC ctx _, j, h | .exC ctx _, j, h => by
    simp only [TreeCtx.ancIndices, TreeCtx.preTokens, List.mem_append, List.mem_singleton,
      List.length_append, List.length_singleton] at h ⊢
    rcases h with h | rfl
    · have := ctx.ancIndices_lt v j h; omega
    · omega

/-- Internal helper `TreeCtx.subformula_covers_iff` for the logspace evaluator. -/
theorem TreeCtx.subformula_covers_iff {L : Language.{0, 0}} (v : Vocabulary L) :
    ∀ (ctx : TreeCtx L) (ψ : PEFFormula L) (j : ℕ) (χ : PEFFormula L) (pre post : List PEFToken),
      pre ++ χ.tokens v ++ post = (ctx.plug ψ).tokens v →
      pre.length = j →
      j < (ctx.preTokens v).length →
      ((ctx.preTokens v).length < j + χ.size ↔ j ∈ ctx.ancIndices v) := by
  intro ctx
  induction ctx with
  | root =>
    intro _ j _ _ _ _ _ hj
    simp [TreeCtx.preTokens] at hj
  | andL ctx r ih =>
    intro ψ j χ pre post hts hpre hj
    have hj' : j ≤ (ctx.preTokens v).length := by
      simp [TreeCtx.preTokens] at hj; omega
    rcases Nat.eq_or_lt_of_le hj' with rfl | hlt
    · -- `j = (ctx.preTokens v).length`, so `χ = ψ.and r`
      have hEq : (ctx.plug (ψ.and r)).tokens v =
          ctx.preTokens v ++ (ψ.and r).tokens v ++ ctx.postTokens v := ctx.tokens_plug v (ψ.and r)
      have hdrop : pre ++ (χ.tokens v ++ post) =
          ctx.preTokens v ++ ((ψ.and r).tokens v ++ ctx.postTokens v) := by
        simpa [List.append_assoc, TreeCtx.plug] using hts.trans hEq
      have htail : χ.tokens v ++ post = (ψ.and r).tokens v ++ ctx.postTokens v :=
        (List.append_inj hdrop hpre).2
      obtain ⟨rfl, _⟩ := tokens_prefix_unique v htail
      have hsz : 1 ≤ ψ.size := by cases ψ <;> simp <;> omega
      simp; omega
    · have hih := ih (ψ.and r) j χ pre post hts hpre hlt
      simp only [TreeCtx.preTokens, List.length_append, List.length_singleton, TreeCtx.ancIndices,
        List.mem_append, List.mem_singleton]
      have hne : j ≠ (ctx.preTokens v).length := Nat.ne_of_lt hlt
      simp only [hne, or_false]
      constructor
      · intro h; exact hih.mp (by omega)
      · intro h
        -- Any ancestor `χ` of `ψ.and r` contains the whole `ψ.and r`, so `j + χ.size ≥ k + 2`!
        have hlt2 := hih.mpr h
        -- In fact `(ctx.preTokens v).length < j + χ.size` implies `χ` contains `ψ.and r` strictly!
        have hEq := ctx.tokens_plug v (ψ.and r)
        have hdrop : (ctx.plug (ψ.and r)).tokens v = pre ++ χ.tokens v ++ post := hts.symm
        -- Note `χ.tokens v` starts at `j < k` and ends at `j + χ.size > k`; since it's a valid
        -- formula in the tree, `j + χ.size ≥ k + (ψ.and r).size ≥ k + 2`!
        have hge : (ctx.preTokens v).length + (ψ.and r).size ≤ j + χ.size := by
          -- Every token at `k` is `.and`, so a subtree crossing `k` must cover all of `ψ.and r`
          -- Prove cleanly by `exists_subformula_at` on `χ` at offset `k - j`!
          obtain ⟨ψ', ctx', hplug', hlen'⟩ :=
            exists_subformula_at v χ ((ctx.preTokens v).length - j) (by omega)
          have hχtok := ctx'.tokens_plug v ψ'
          rw [hplug'] at hχtok
          have h1 : (pre ++ ctx'.preTokens v) ++ (ψ'.tokens v ++ (ctx'.postTokens v ++ post)) =
              ctx.preTokens v ++ ((ψ.and r).tokens v ++ ctx.postTokens v) := by
            have := hts.trans hEq
            rw [hχtok] at this
            simpa [List.append_assoc] using this
          have hlenEq : (pre ++ ctx'.preTokens v).length = (ctx.preTokens v).length := by
            simp [hpre, hlen']; omega
          have htail := (List.append_inj h1 hlenEq).2
          obtain ⟨rfl, _⟩ := tokens_prefix_unique v htail
          have hχlen := congrArg List.length hχtok
          simp only [List.length_append, PEFFormula.length_tokens] at hχlen
          omega
        have hsz : 2 ≤ (ψ.and r).size := by
          simp; cases ψ <;> simp <;> omega
        omega
  | andR ctx l ih =>
    intro ψ j χ pre post hts hpre hj
    have hj' : j < (ctx.preTokens v).length ∨ j = (ctx.preTokens v).length ∨
        ((ctx.preTokens v).length < j ∧ j < (ctx.preTokens v).length + 1 + l.size) := by
      simp [TreeCtx.preTokens, PEFFormula.length_tokens] at hj; omega
    rcases hj' with hlt | rfl | ⟨hgt, hltL⟩
    · have hih := ih (l.and ψ) j χ pre post hts hpre hlt
      simp only [TreeCtx.preTokens, List.length_append, List.length_singleton,
        PEFFormula.length_tokens, TreeCtx.ancIndices, List.mem_append, List.mem_singleton]
      have hne : j ≠ (ctx.preTokens v).length := Nat.ne_of_lt hlt
      simp only [hne, or_false]
      constructor
      · intro h; exact hih.mp (by omega)
      · intro h
        have hlt2 := hih.mpr h
        have hEq := ctx.tokens_plug v (l.and ψ)
        obtain ⟨ψ', ctx', hplug', hlen'⟩ :=
          exists_subformula_at v χ ((ctx.preTokens v).length - j) (by omega)
        have hχtok := ctx'.tokens_plug v ψ'
        rw [hplug'] at hχtok
        have h1 : (pre ++ ctx'.preTokens v) ++ (ψ'.tokens v ++ (ctx'.postTokens v ++ post)) =
            ctx.preTokens v ++ ((l.and ψ).tokens v ++ ctx.postTokens v) := by
          have := hts.trans hEq
          rw [hχtok] at this
          simpa [List.append_assoc] using this
        have hlenEq : (pre ++ ctx'.preTokens v).length = (ctx.preTokens v).length := by
          simp [hpre, hlen']; omega
        obtain ⟨rfl, _⟩ := tokens_prefix_unique v (List.append_inj h1 hlenEq).2
        have hχlen := congrArg List.length hχtok
        simp only [List.length_append, PEFFormula.length_tokens] at hχlen; simp at hχlen
        have hψpos : 1 ≤ ψ.size := by cases ψ <;> simp <;> omega
        omega
    · have hEq := ctx.tokens_plug v (l.and ψ)
      have hdrop : pre ++ (χ.tokens v ++ post) =
          ctx.preTokens v ++ ((l.and ψ).tokens v ++ ctx.postTokens v) := by
        simpa [List.append_assoc, TreeCtx.plug] using hts.trans hEq
      obtain ⟨rfl, _⟩ := tokens_prefix_unique v (List.append_inj hdrop hpre).2
      have hψpos : 1 ≤ ψ.size := by cases ψ <;> simp <;> omega
      simp [PEFFormula.length_tokens]
      omega
    · -- `j` lies inside the left sibling `l`, so `j + χ.size ≤ k` and `j ∉ ancIndices`!
      have hnotMem : j ∉ (TreeCtx.andR ctx l).ancIndices v := by
        simp only [TreeCtx.ancIndices, List.mem_append, List.mem_singleton]
        rintro (h | rfl)
        · have := ctx.ancIndices_lt v j h; omega
        · omega
      simp only [hnotMem, iff_false, not_lt]
      have hEq := ctx.tokens_plug v (l.and ψ)
      obtain ⟨ψ', ctx', hplug', hlen'⟩ :=
        exists_subformula_at v l (j - ((ctx.preTokens v).length + 1)) (by omega)
      have hlTok := ctx'.tokens_plug v ψ'
      rw [hplug'] at hlTok
      have h1 : pre ++ (χ.tokens v ++ post) =
          (ctx.preTokens v ++ [(.and, 0, [])] ++ ctx'.preTokens v) ++
            (ψ'.tokens v ++ (ctx'.postTokens v ++ ψ.tokens v ++ ctx.postTokens v)) := by
        have := hts.trans hEq
        simp only [PEFFormula.tokens_and, List.cons_append, List.append_assoc] at this
        rw [hlTok] at this
        simpa [List.append_assoc] using this
      have hlenEq : pre.length =
          (ctx.preTokens v ++ [(PEFKind.and, 0, [])] ++ ctx'.preTokens v).length := by
        simp [hpre, hlen']; omega
      obtain ⟨rfl, _⟩ := tokens_prefix_unique v (List.append_inj h1 hlenEq).2
      have hllen := congrArg List.length hlTok
      simp only [List.length_append, PEFFormula.length_tokens] at hllen
      simp [TreeCtx.preTokens, PEFFormula.length_tokens]; omega
  | orL ctx r ih =>
    intro ψ j χ pre post hts hpre hj
    have hj' : j ≤ (ctx.preTokens v).length := by simp [TreeCtx.preTokens] at hj; omega
    rcases Nat.eq_or_lt_of_le hj' with rfl | hlt
    · have hEq := ctx.tokens_plug v (ψ.or r)
      have hdrop : pre ++ (χ.tokens v ++ post) =
          ctx.preTokens v ++ ((ψ.or r).tokens v ++ ctx.postTokens v) := by
        simpa [List.append_assoc, TreeCtx.plug] using hts.trans hEq
      obtain ⟨rfl, _⟩ := tokens_prefix_unique v (List.append_inj hdrop hpre).2
      have hsz : 1 ≤ ψ.size := by cases ψ <;> simp <;> omega
      simp; omega
    · have hih := ih (ψ.or r) j χ pre post hts hpre hlt
      simp only [TreeCtx.preTokens, List.length_append, List.length_singleton, TreeCtx.ancIndices,
        List.mem_append, List.mem_singleton]
      have hne : j ≠ (ctx.preTokens v).length := Nat.ne_of_lt hlt
      simp only [hne, or_false]
      constructor
      · intro h; exact hih.mp (by omega)
      · intro h
        have hlt2 := hih.mpr h
        have hEq := ctx.tokens_plug v (ψ.or r)
        obtain ⟨ψ', ctx', hplug', hlen'⟩ :=
          exists_subformula_at v χ ((ctx.preTokens v).length - j) (by omega)
        have hχtok := ctx'.tokens_plug v ψ'
        rw [hplug'] at hχtok
        have h1 : (pre ++ ctx'.preTokens v) ++ (ψ'.tokens v ++ (ctx'.postTokens v ++ post)) =
            ctx.preTokens v ++ ((ψ.or r).tokens v ++ ctx.postTokens v) := by
          have := hts.trans hEq
          rw [hχtok] at this
          simpa [List.append_assoc] using this
        have hlenEq : (pre ++ ctx'.preTokens v).length = (ctx.preTokens v).length := by
          simp [hpre, hlen']; omega
        obtain ⟨rfl, _⟩ := tokens_prefix_unique v (List.append_inj h1 hlenEq).2
        have hχlen := congrArg List.length hχtok
        simp only [List.length_append, PEFFormula.length_tokens] at hχlen; simp at hχlen
        have hsz : 1 ≤ ψ.size := by cases ψ <;> simp <;> omega
        omega
  | orR ctx l ih =>
    intro ψ j χ pre post hts hpre hj
    have hj' : j < (ctx.preTokens v).length ∨ j = (ctx.preTokens v).length ∨
        ((ctx.preTokens v).length < j ∧ j < (ctx.preTokens v).length + 1 + l.size) := by
      simp [TreeCtx.preTokens, PEFFormula.length_tokens] at hj; omega
    rcases hj' with hlt | rfl | ⟨hgt, hltL⟩
    · have hih := ih (l.or ψ) j χ pre post hts hpre hlt
      simp only [TreeCtx.preTokens, List.length_append, List.length_singleton,
        PEFFormula.length_tokens, TreeCtx.ancIndices, List.mem_append, List.mem_singleton]
      have hne : j ≠ (ctx.preTokens v).length := Nat.ne_of_lt hlt
      simp only [hne, or_false]
      constructor
      · intro h; exact hih.mp (by omega)
      · intro h
        have hlt2 := hih.mpr h
        have hEq := ctx.tokens_plug v (l.or ψ)
        obtain ⟨ψ', ctx', hplug', hlen'⟩ :=
          exists_subformula_at v χ ((ctx.preTokens v).length - j) (by omega)
        have hχtok := ctx'.tokens_plug v ψ'
        rw [hplug'] at hχtok
        have h1 : (pre ++ ctx'.preTokens v) ++ (ψ'.tokens v ++ (ctx'.postTokens v ++ post)) =
            ctx.preTokens v ++ ((l.or ψ).tokens v ++ ctx.postTokens v) := by
          have := hts.trans hEq
          rw [hχtok] at this
          simpa [List.append_assoc] using this
        have hlenEq : (pre ++ ctx'.preTokens v).length = (ctx.preTokens v).length := by
          simp [hpre, hlen']; omega
        obtain ⟨rfl, _⟩ := tokens_prefix_unique v (List.append_inj h1 hlenEq).2
        have hχlen := congrArg List.length hχtok
        simp only [List.length_append, PEFFormula.length_tokens] at hχlen; simp at hχlen
        have hψpos : 1 ≤ ψ.size := by cases ψ <;> simp <;> omega
        omega
    · have hEq := ctx.tokens_plug v (l.or ψ)
      have hdrop : pre ++ (χ.tokens v ++ post) =
          ctx.preTokens v ++ ((l.or ψ).tokens v ++ ctx.postTokens v) := by
        simpa [List.append_assoc, TreeCtx.plug] using hts.trans hEq
      obtain ⟨rfl, _⟩ := tokens_prefix_unique v (List.append_inj hdrop hpre).2
      have hψpos : 1 ≤ ψ.size := by cases ψ <;> simp <;> omega
      simp [PEFFormula.length_tokens]
      omega
    · have hnotMem : j ∉ (TreeCtx.orR ctx l).ancIndices v := by
        simp only [TreeCtx.ancIndices, List.mem_append, List.mem_singleton]
        rintro (h | rfl)
        · have := ctx.ancIndices_lt v j h; omega
        · omega
      simp only [hnotMem, iff_false, not_lt]
      have hEq := ctx.tokens_plug v (l.or ψ)
      obtain ⟨ψ', ctx', hplug', hlen'⟩ :=
        exists_subformula_at v l (j - ((ctx.preTokens v).length + 1)) (by omega)
      have hlTok := ctx'.tokens_plug v ψ'
      rw [hplug'] at hlTok
      have h1 : pre ++ (χ.tokens v ++ post) =
          (ctx.preTokens v ++ [(.or, 0, [])] ++ ctx'.preTokens v) ++
            (ψ'.tokens v ++ (ctx'.postTokens v ++ ψ.tokens v ++ ctx.postTokens v)) := by
        have := hts.trans hEq
        simp only [PEFFormula.tokens_or, List.cons_append, List.append_assoc] at this
        rw [hlTok] at this
        simpa [List.append_assoc] using this
      have hlenEq : pre.length =
          (ctx.preTokens v ++ [(PEFKind.or, 0, [])] ++ ctx'.preTokens v).length := by
        simp [hpre, hlen']; omega
      obtain ⟨rfl, _⟩ := tokens_prefix_unique v (List.append_inj h1 hlenEq).2
      have hllen := congrArg List.length hlTok
      simp only [List.length_append, PEFFormula.length_tokens] at hllen
      simp [TreeCtx.preTokens, PEFFormula.length_tokens]; omega
  | allC ctx x ih =>
    intro ψ j χ pre post hts hpre hj
    have hj' : j ≤ (ctx.preTokens v).length := by simp [TreeCtx.preTokens] at hj; omega
    rcases Nat.eq_or_lt_of_le hj' with rfl | hlt
    · have hEq := ctx.tokens_plug v (ψ.all x)
      have hdrop : pre ++ (χ.tokens v ++ post) =
          ctx.preTokens v ++ ((ψ.all x).tokens v ++ ctx.postTokens v) := by
        simpa [List.append_assoc, TreeCtx.plug] using hts.trans hEq
      obtain ⟨rfl, _⟩ := tokens_prefix_unique v (List.append_inj hdrop hpre).2
      have hsz : 1 ≤ ψ.size := by cases ψ <;> simp <;> omega
      simp; omega
    · have hih := ih (ψ.all x) j χ pre post hts hpre hlt
      simp only [TreeCtx.preTokens, List.length_append, List.length_singleton, TreeCtx.ancIndices,
        List.mem_append, List.mem_singleton]
      have hne : j ≠ (ctx.preTokens v).length := Nat.ne_of_lt hlt
      simp only [hne, or_false]
      constructor
      · intro h; exact hih.mp (by omega)
      · intro h
        have hlt2 := hih.mpr h
        have hEq := ctx.tokens_plug v (ψ.all x)
        obtain ⟨ψ', ctx', hplug', hlen'⟩ :=
          exists_subformula_at v χ ((ctx.preTokens v).length - j) (by omega)
        have hχtok := ctx'.tokens_plug v ψ'
        rw [hplug'] at hχtok
        have h1 : (pre ++ ctx'.preTokens v) ++ (ψ'.tokens v ++ (ctx'.postTokens v ++ post)) =
            ctx.preTokens v ++ ((ψ.all x).tokens v ++ ctx.postTokens v) := by
          have := hts.trans hEq
          rw [hχtok] at this
          simpa [List.append_assoc] using this
        have hlenEq : (pre ++ ctx'.preTokens v).length = (ctx.preTokens v).length := by
          simp [hpre, hlen']; omega
        obtain ⟨rfl, _⟩ := tokens_prefix_unique v (List.append_inj h1 hlenEq).2
        have hχlen := congrArg List.length hχtok
        simp only [List.length_append, PEFFormula.length_tokens] at hχlen; simp at hχlen
        have hsz : 1 ≤ ψ.size := by cases ψ <;> simp <;> omega
        omega
  | exC ctx x ih =>
    intro ψ j χ pre post hts hpre hj
    have hj' : j ≤ (ctx.preTokens v).length := by simp [TreeCtx.preTokens] at hj; omega
    rcases Nat.eq_or_lt_of_le hj' with rfl | hlt
    · have hEq := ctx.tokens_plug v (ψ.ex x)
      have hdrop : pre ++ (χ.tokens v ++ post) =
          ctx.preTokens v ++ ((ψ.ex x).tokens v ++ ctx.postTokens v) := by
        simpa [List.append_assoc, TreeCtx.plug] using hts.trans hEq
      obtain ⟨rfl, _⟩ := tokens_prefix_unique v (List.append_inj hdrop hpre).2
      have hsz : 1 ≤ ψ.size := by cases ψ <;> simp <;> omega
      simp; omega
    · have hih := ih (ψ.ex x) j χ pre post hts hpre hlt
      simp only [TreeCtx.preTokens, List.length_append, List.length_singleton, TreeCtx.ancIndices,
        List.mem_append, List.mem_singleton]
      have hne : j ≠ (ctx.preTokens v).length := Nat.ne_of_lt hlt
      simp only [hne, or_false]
      constructor
      · intro h; exact hih.mp (by omega)
      · intro h
        have hlt2 := hih.mpr h
        have hEq := ctx.tokens_plug v (ψ.ex x)
        obtain ⟨ψ', ctx', hplug', hlen'⟩ :=
          exists_subformula_at v χ ((ctx.preTokens v).length - j) (by omega)
        have hχtok := ctx'.tokens_plug v ψ'
        rw [hplug'] at hχtok
        have h1 : (pre ++ ctx'.preTokens v) ++ (ψ'.tokens v ++ (ctx'.postTokens v ++ post)) =
            ctx.preTokens v ++ ((ψ.ex x).tokens v ++ ctx.postTokens v) := by
          have := hts.trans hEq
          rw [hχtok] at this
          simpa [List.append_assoc] using this
        have hlenEq : (pre ++ ctx'.preTokens v).length = (ctx.preTokens v).length := by
          simp [hpre, hlen']; omega
        obtain ⟨rfl, _⟩ := tokens_prefix_unique v (List.append_inj h1 hlenEq).2
        have hχlen := congrArg List.length hχtok
        simp only [List.length_append, PEFFormula.length_tokens] at hχlen; simp at hχlen
        have hsz : 1 ≤ ψ.size := by cases ψ <;> simp <;> omega
        omega

/-- Quantifier ancestors along `ctx` match `ctx.qPrefix` in exact left-to-right order. -/
theorem TreeCtx.qPrefix_eq_anc {L : Language.{0, 0}} (v : Vocabulary L) :
    ∀ (ctx : TreeCtx L) (ψ : PEFFormula L),
      let ts := (ctx.plug ψ).tokens v
      (ctx.qIndices v).length = ctx.qPrefix.length ∧
      (ctx.qIndices v).Pairwise (· < ·) ∧
      (∀ (t : ℕ) (ht : t < (ctx.qIndices v).length),
        let j := (ctx.qIndices v)[t]'ht
        ∃ (htq : t < ctx.qPrefix.length) (hj : j < ts.length),
          j ∈ ctx.ancIndices v ∧
          (ts[j]'hj).1 = (if (ctx.qPrefix[t]'htq).1 = .ex then .ex else .all) ∧
          (ts[j]'hj).2.1 = (ctx.qPrefix[t]'htq).2) ∧
      ∀ (j : ℕ) (hj : j < ts.length), j ∈ ctx.ancIndices v →
        ((ts[j]'hj).1 = .all ∨ (ts[j]'hj).1 = .ex) → j ∈ ctx.qIndices v := by
  intro ctx
  induction ctx with
  | root =>
    intro ψ; simp [TreeCtx.qIndices, TreeCtx.qPrefix, TreeCtx.ancIndices]
  | andL ctx r ih =>
    intro ψ; obtain ⟨hl, hpw, hget, honly⟩ := ih (ψ.and r)
    refine ⟨hl, hpw, fun t ht => let ⟨htq, hj, ha, hk, hv⟩ := hget t ht;
      ⟨htq, hj, List.mem_append_left _ ha, hk, hv⟩, fun j hj hanc hq => ?_⟩
    simp only [TreeCtx.ancIndices, List.mem_append, List.mem_singleton] at hanc
    rcases hanc with ha | rfl
    · exact honly j hj ha hq
    · simp [TreeCtx.plug, ctx.tokens_plug] at hq
  | andR ctx l ih =>
    intro ψ; obtain ⟨hl, hpw, hget, honly⟩ := ih (l.and ψ)
    refine ⟨hl, hpw, fun t ht => let ⟨htq, hj, ha, hk, hv⟩ := hget t ht;
      ⟨htq, hj, List.mem_append_left _ ha, hk, hv⟩, fun j hj hanc hq => ?_⟩
    simp only [TreeCtx.ancIndices, List.mem_append, List.mem_singleton] at hanc
    rcases hanc with ha | rfl
    · exact honly j hj ha hq
    · simp [TreeCtx.plug, ctx.tokens_plug] at hq
  | orL ctx r ih =>
    intro ψ; obtain ⟨hl, hpw, hget, honly⟩ := ih (ψ.or r)
    refine ⟨hl, hpw, fun t ht => let ⟨htq, hj, ha, hk, hv⟩ := hget t ht;
      ⟨htq, hj, List.mem_append_left _ ha, hk, hv⟩, fun j hj hanc hq => ?_⟩
    simp only [TreeCtx.ancIndices, List.mem_append, List.mem_singleton] at hanc
    rcases hanc with ha | rfl
    · exact honly j hj ha hq
    · simp [TreeCtx.plug, ctx.tokens_plug] at hq
  | orR ctx l ih =>
    intro ψ; obtain ⟨hl, hpw, hget, honly⟩ := ih (l.or ψ)
    refine ⟨hl, hpw, fun t ht => let ⟨htq, hj, ha, hk, hv⟩ := hget t ht;
      ⟨htq, hj, List.mem_append_left _ ha, hk, hv⟩, fun j hj hanc hq => ?_⟩
    simp only [TreeCtx.ancIndices, List.mem_append, List.mem_singleton] at hanc
    rcases hanc with ha | rfl
    · exact honly j hj ha hq
    · simp [TreeCtx.plug, ctx.tokens_plug] at hq
  | allC ctx x ih =>
    intro ψ
    obtain ⟨hl, hpw, hget, honly⟩ := ih (ψ.all x)
    refine ⟨by simp [TreeCtx.qIndices, TreeCtx.qPrefix, hl], ?_, fun t ht => ?_,
      fun j hj hanc hq => ?_⟩
    · rw [TreeCtx.qIndices, List.pairwise_append]
      refine ⟨hpw, List.pairwise_singleton _ _, fun a ha b hb => ?_⟩
      rw [List.mem_singleton] at hb; subst hb
      obtain ⟨t, ht, rfl⟩ := List.getElem_of_mem ha
      exact ctx.ancIndices_lt v _ (hget t ht).2.2.1
    · have ht' := ht
      simp only [TreeCtx.qIndices, List.length_append, List.length_singleton] at ht'
      by_cases hlt : t < (ctx.qIndices v).length
      · obtain ⟨htq, hj, ha, hk, hv⟩ := hget t hlt
        have htq' : t < (ctx.allC x).qPrefix.length := by
          simp [TreeCtx.qPrefix]; omega
        have hqi : ((ctx.allC x).qIndices v)[t]'ht = (ctx.qIndices v)[t]'hlt := by
          simp [TreeCtx.qIndices, List.getElem_append_left hlt]
        have hqp : (ctx.allC x).qPrefix[t]'htq' = ctx.qPrefix[t]'htq := by
          simp [TreeCtx.qPrefix, List.getElem_append_left htq]
        refine ⟨htq', hqi ▸ hj, ?_, ?_, ?_⟩
        · rw [hqi]; exact List.mem_append_left _ ha
        · simp only [hqi, hqp]; exact hk
        · simp only [hqi, hqp]; exact hv
      · have hteq : t = (ctx.qIndices v).length := by omega
        subst hteq
        have htq' : (ctx.qIndices v).length < (ctx.allC x).qPrefix.length := by
          simp [TreeCtx.qPrefix, hl]
        have hqi : ((ctx.allC x).qIndices v)[(ctx.qIndices v).length]'ht =
            (ctx.preTokens v).length := by
          simp [TreeCtx.qIndices]
        have hqp : (ctx.allC x).qPrefix[(ctx.qIndices v).length]'htq' = (.all, x) := by
          simp [TreeCtx.qPrefix, hl]
        have hj : (ctx.preTokens v).length < ((ctx.plug (ψ.all x)).tokens v).length := by
          rw [ctx.tokens_plug v (ψ.all x)]; simp
        have htk : ((ctx.plug (ψ.all x)).tokens v)[(ctx.preTokens v).length]'hj =
          (.all, x, []) := by
          simp only [ctx.tokens_plug v (ψ.all x), PEFFormula.tokens_all, List.append_assoc,
            List.getElem_append_right le_rfl, Nat.sub_self, List.cons_append,
            List.getElem_cons_zero]
        refine ⟨htq', hqi ▸ hj, ?_, ?_, ?_⟩
        · rw [hqi]; exact List.mem_append_right _ (List.mem_singleton.mpr rfl)
        · dsimp only [TreeCtx.plug]; simp only [hqi, hqp, htk]; rfl
        · dsimp only [TreeCtx.plug]; simp only [hqi, hqp, htk]
    · simp only [TreeCtx.ancIndices, TreeCtx.qIndices, List.mem_append,
      List.mem_singleton] at hanc ⊢
      rcases hanc with ha | rfl
      · exact Or.inl (honly j hj ha hq)
      · exact Or.inr rfl
  | exC ctx x ih =>
    intro ψ
    obtain ⟨hl, hpw, hget, honly⟩ := ih (ψ.ex x)
    refine ⟨by simp [TreeCtx.qIndices, TreeCtx.qPrefix, hl], ?_, fun t ht => ?_,
      fun j hj hanc hq => ?_⟩
    · rw [TreeCtx.qIndices, List.pairwise_append]
      refine ⟨hpw, List.pairwise_singleton _ _, fun a ha b hb => ?_⟩
      rw [List.mem_singleton] at hb; subst hb
      obtain ⟨t, ht, rfl⟩ := List.getElem_of_mem ha
      exact ctx.ancIndices_lt v _ (hget t ht).2.2.1
    · have ht' := ht
      simp only [TreeCtx.qIndices, List.length_append, List.length_singleton] at ht'
      by_cases hlt : t < (ctx.qIndices v).length
      · obtain ⟨htq, hj, ha, hk, hv⟩ := hget t hlt
        have htq' : t < (ctx.exC x).qPrefix.length := by
          simp [TreeCtx.qPrefix]; omega
        have hqi : ((ctx.exC x).qIndices v)[t]'ht = (ctx.qIndices v)[t]'hlt := by
          simp [TreeCtx.qIndices, List.getElem_append_left hlt]
        have hqp : (ctx.exC x).qPrefix[t]'htq' = ctx.qPrefix[t]'htq := by
          simp [TreeCtx.qPrefix, List.getElem_append_left htq]
        refine ⟨htq', hqi ▸ hj, ?_, ?_, ?_⟩
        · rw [hqi]; exact List.mem_append_left _ ha
        · simp only [hqi, hqp]; exact hk
        · simp only [hqi, hqp]; exact hv
      · have hteq : t = (ctx.qIndices v).length := by omega
        subst hteq
        have htq' : (ctx.qIndices v).length < (ctx.exC x).qPrefix.length := by
          simp [TreeCtx.qPrefix, hl]
        have hqi : ((ctx.exC x).qIndices v)[(ctx.qIndices v).length]'ht =
            (ctx.preTokens v).length := by
          simp [TreeCtx.qIndices]
        have hqp : (ctx.exC x).qPrefix[(ctx.qIndices v).length]'htq' = (.ex, x) := by
          simp [TreeCtx.qPrefix, hl]
        have hj : (ctx.preTokens v).length < ((ctx.plug (ψ.ex x)).tokens v).length := by
          rw [ctx.tokens_plug v (ψ.ex x)]; simp
        have htk : ((ctx.plug (ψ.ex x)).tokens v)[(ctx.preTokens v).length]'hj = (.ex, x, []) := by
          simp only [ctx.tokens_plug v (ψ.ex x), PEFFormula.tokens_ex, List.append_assoc,
            List.getElem_append_right le_rfl, Nat.sub_self, List.cons_append,
            List.getElem_cons_zero]
        refine ⟨htq', hqi ▸ hj, ?_, ?_, ?_⟩
        · rw [hqi]; exact List.mem_append_right _ (List.mem_singleton.mpr rfl)
        · dsimp only [TreeCtx.plug]; simp only [hqi, hqp, htk]; rfl
        · dsimp only [TreeCtx.plug]; simp only [hqi, hqp, htk]
    · simp only [TreeCtx.ancIndices, TreeCtx.qIndices, List.mem_append,
      List.mem_singleton] at hanc ⊢
      rcases hanc with ha | rfl
      · exact Or.inl (honly j hj ha hq)
      · exact Or.inr rfl

/-- Subroutine 7 (`parLoop`): scanning `p` from `0` to `cur = tokOff ts k` (for `ctx ≠ .root`)
finds the immediate parent offset `tokOff ts parIdx` where `parIdx` is the last element of
`ctx.ancIndices v`. -/
theorem reaches_parLoop {L : Language.{0, 0}} (v : Vocabulary L) (B : Type*) [L.Structure B]
    (ctx : TreeCtx L) (ψ : PEFFormula L) {parIdx : ℕ}
    (hpar : (ctx.ancIndices v).getLast? = some parIdx)
    (ret : LogRet) (val b0 b1 bk ck : Bool) (ri : Fin (v.count + 1)) (pw : Fin (v.count + 2))
    (ai : Fin (logMaxArity v + 1)) (bks : Fin (logMaxArity v) → Bool)
    (q need argPos cmpA cmpB : ℕ) (bindPos : List ℕ)
    (hb : RegsBounded (logMaxArity v) (encList encPEFToken ((ctx.plug ψ).tokens v)).length
      (mkRegs (tokOff ((ctx.plug ψ).tokens v) (ctx.preTokens v).length) 0 q need 0 argPos cmpA cmpB
        bindPos)) :
    let ts := (ctx.plug ψ).tokens v
    let k := (ctx.preTokens v).length
    ∃ ret' b0' b1' q' need',
      RegsBounded (logMaxArity v) (encList encPEFToken ts).length
        (mkRegs (tokOff ts k) (tokOff ts k) q' need' (tokOff ts parIdx) argPos cmpA cmpB bindPos) ∧
      Reaches v B (encList encPEFToken ts)
        ((.parLoop, ret, val, b0, b1, bk, ck, ri, pw, ai, bks),
          mkRegs (tokOff ts k) 0 q need 0 argPos cmpA cmpB bindPos)
        ((.dfsUpKind0, ret', val, b0', b1', bk, ck, ri, pw, ai, bks),
          mkRegs (tokOff ts k) (tokOff ts k) q' need' (tokOff ts parIdx)
            argPos cmpA cmpB bindPos) := by
  intro ts k
  set w := encList encPEFToken ts
  have hk_lt : k < ts.length := by
    have hplug := ctx.tokens_plug v ψ
    have hψ : 1 ≤ ψ.size := by cases ψ <;> simp <;> omega
    have hlen : ts.length = (ctx.preTokens v).length + ψ.size + (ctx.postTokens v).length := by
      rw [show ts = (ctx.plug ψ).tokens v from rfl, hplug, List.length_append, List.length_append,
        PEFFormula.length_tokens]
    omega
  have hanc_mono : (ctx.ancIndices v).Pairwise (· < ·) := by
    have haux : ∀ c : TreeCtx L, (c.ancIndices v).Pairwise (· < ·) := fun c => by
      induction c with
      | root => simp [TreeCtx.ancIndices]
      | andL c _ ih | andR c _ ih | orL c _ ih | orR c _ ih =>
        rw [TreeCtx.ancIndices, List.pairwise_append]
        exact ⟨ih, List.pairwise_singleton _ _, fun a ha b hb => by
          rw [List.mem_singleton] at hb; subst hb; exact c.ancIndices_lt v a ha⟩
      | allC c _ ih | exC c _ ih =>
        rw [TreeCtx.ancIndices, List.pairwise_append]
        exact ⟨ih, List.pairwise_singleton _ _, fun a ha b hb => by
          rw [List.mem_singleton] at hb; subst hb; exact c.ancIndices_lt v a ha⟩
    exact haux ctx
  -- Define the best ancestor seen strictly before index `j`
  let bestBefore (j : ℕ) : ℕ :=
    (((ctx.ancIndices v).filter (· < j)).getLast?).getD 0
  have hbest0 : bestBefore 0 = 0 := by
    have hnil : (ctx.ancIndices v).filter (· < 0) = [] :=
      List.filter_eq_nil_iff.mpr fun a _ => by simp
    dsimp only [bestBefore]; rw [hnil]; rfl
  have hbestK : bestBefore k = parIdx := by
    have hall : (ctx.ancIndices v).filter (· < k) = ctx.ancIndices v := by
      rw [List.filter_eq_self]
      intro a ha; exact decide_eq_true (ctx.ancIndices_lt v a ha)
    simp only [bestBefore, hall, hpar, Option.getD_some]
  have hbestStep : ∀ j < k,
      bestBefore (j + 1) = if j ∈ ctx.ancIndices v then j else bestBefore j := by
    intro j hj
    by_cases hmem : j ∈ ctx.ancIndices v
    · have hfilt : (ctx.ancIndices v).filter (· < j + 1) =
          (ctx.ancIndices v).filter (· < j) ++ [j] := by
        have haux : ∀ l : List ℕ, l.Pairwise (· < ·) → j ∈ l →
            l.filter (· < j + 1) = l.filter (· < j) ++ [j] := by
          intro l
          induction l with
          | nil => intro _ h; simp at h
          | cons a l ih =>
            intro hpw hmj
            rw [List.pairwise_cons] at hpw
            rw [List.mem_cons] at hmj
            rcases hmj with rfl | hmj
            · have hnone1 : l.filter (· < j + 1) = [] :=
                List.filter_eq_nil_iff.mpr fun x hx => by have := hpw.1 x hx; simp; omega
              have hnone2 : l.filter (· < j) = [] :=
                List.filter_eq_nil_iff.mpr fun x hx => by have := hpw.1 x hx; simp; omega
              simp only [List.filter_cons, decide_eq_true (Nat.lt_succ_self j), ↓reduceIte,
                decide_eq_false (Nat.lt_irrefl j), Bool.false_eq_true, hnone1, hnone2,
                List.nil_append]
            · have ha : a < j := hpw.1 j hmj
              have ha1 : a < j + 1 := by omega
              simp only [List.filter_cons, decide_eq_true ha, decide_eq_true ha1, ↓reduceIte,
                ih hpw.2 hmj, List.cons_append]
        exact haux _ hanc_mono hmem
      dsimp only [bestBefore]
      rw [hfilt, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]
      simp [hmem]
    · have hfilt : (ctx.ancIndices v).filter (· < j + 1) = (ctx.ancIndices v).filter (· < j) := by
        apply List.filter_congr
        intro a ha
        have hne : a ≠ j := fun h => hmem (h ▸ ha)
        by_cases hlt : a < j
        · simp [hlt, show a < j + 1 by omega]
        · simp [hlt, show ¬ a < j + 1 by omega]
      dsimp only [bestBefore]; rw [hfilt]; simp [hmem]
  have hloop : ∀ (rem j : ℕ), j + rem = k →
      ∀ (retc : LogRet) (b0c b1c : Bool) (qc needc : ℕ),
        RegsBounded (logMaxArity v) w.length
          (mkRegs (tokOff ts k) (tokOff ts j) qc needc (tokOff ts (bestBefore j))
            argPos cmpA cmpB bindPos) →
        ∃ ret' b0' b1' q' need',
          RegsBounded (logMaxArity v) w.length
            (mkRegs (tokOff ts k) (tokOff ts k) q' need' (tokOff ts (bestBefore k))
              argPos cmpA cmpB bindPos) ∧
          Reaches v B w
            ((.parLoop, retc, val, b0c, b1c, bk, ck, ri, pw, ai, bks),
              mkRegs (tokOff ts k) (tokOff ts j) qc needc (tokOff ts (bestBefore j))
                argPos cmpA cmpB bindPos)
            ((.dfsUpKind0, ret', val, b0', b1', bk, ck, ri, pw, ai, bks),
              mkRegs (tokOff ts k) (tokOff ts k) q' need' (tokOff ts (bestBefore k))
                argPos cmpA cmpB bindPos) := by
    intro rem
    induction rem with
    | zero =>
      intro j hj retc b0c b1c qc needc hbj
      have hjk : j = k := by omega
      subst hjk
      refine ⟨retc, b0c, b1c, qc, needc, hbj, Reaches.step hbj ?_ hbj⟩
      rw [logMachine_step_parLoop]; simp
    | succ rem ih =>
      intro j hj retc b0c b1c qc needc hbj
      have hjk : j < k := by omega
      have hj_lt : j < ts.length := lt_trans hjk hk_lt
      have hoff_lt : tokOff ts j < tokOff ts k := tokOff_strictMono hjk (Nat.le_of_lt hk_lt)
      obtain ⟨χ, ctxχ, hplugχ, hlenχ⟩ :=
        exists_subformula_at v (ctx.plug ψ) j (by simpa [ts, PEFFormula.length_tokens] using hj_lt)
      have hχtok : ctxχ.preTokens v ++ χ.tokens v ++ ctxχ.postTokens v = ts := by
        simpa [ts, hplugχ] using (ctxχ.tokens_plug v χ).symm
      have hcov := ctx.subformula_covers_iff v ψ j χ (ctxχ.preTokens v) (ctxχ.postTokens v)
        hχtok hlenχ hjk
      have hχle : j + χ.size ≤ ts.length := by
        have := congrArg List.length hχtok
        simp only [List.length_append, PEFFormula.length_tokens, hlenχ] at this; omega
      have hbdSub : RegsBounded (logMaxArity v) w.length
          (mkRegs (tokOff ts k) (tokOff ts j) (tokOff ts j) 1 (tokOff ts (bestBefore j))
            argPos cmpA cmpB bindPos) :=
        ⟨hbj.1, hbj.2.1, hbj.2.1, by rw [rNeed_mkRegs]; omega, hbj.2.2.2.2⟩
      have s1 : Reaches v B w
          ((.parLoop, retc, val, b0c, b1c, bk, ck, ri, pw, ai, bks),
            mkRegs (tokOff ts k) (tokOff ts j) qc needc (tokOff ts (bestBefore j))
              argPos cmpA cmpB bindPos)
          ((.subCheck, .toParAfterSub, val, b0c, b1c, bk, ck, ri, pw, ai, bks),
            mkRegs (tokOff ts k) (tokOff ts j) (tokOff ts j) 1 (tokOff ts (bestBefore j))
              argPos cmpA cmpB bindPos) := by
        refine Reaches.step hbj ?_ hbdSub
        rw [logMachine_step_parLoop]; simp [hoff_lt]
      obtain ⟨b0a, b1a, hsub⟩ := reaches_subCheck_formula v B χ (ctxχ.preTokens v)
        (ctxχ.postTokens v) .toParAfterSub val b0c b1c bk ck ri pw ai bks (tokOff ts k)
        (tokOff ts j) 0 (tokOff ts (bestBefore j)) argPos cmpA cmpB bindPos
        (by rw [hχtok]; omega) (by simpa [hχtok, hlenχ] using hbdSub)
      simp only [hχtok, hlenχ] at hsub
      have hbdAfter : RegsBounded (logMaxArity v) w.length
          (mkRegs (tokOff ts k) (tokOff ts j) (tokOff ts (j + χ.size)) 0 (tokOff ts (bestBefore j))
            argPos cmpA cmpB bindPos) :=
        ⟨hbj.1, hbj.2.1,
         by have hle : tokOff ts (j + χ.size) ≤ w.length := tokOff_le_len ts (j + χ.size)
            rw [rQ_mkRegs]; omega,
         by rw [rNeed_mkRegs]; omega, hbj.2.2.2.2⟩
      have s2 : Reaches v B w
          ((.subCheck, .toParAfterSub, val, b0a, b1a, bk, ck, ri, pw, ai, bks),
            mkRegs (tokOff ts k) (tokOff ts j) (tokOff ts (j + χ.size)) 0 (tokOff ts (bestBefore j))
              argPos cmpA cmpB bindPos)
          ((.parAfterSub, .toParAfterSub, val, b0a, b1a, bk, ck, ri, pw, ai, bks),
            mkRegs (tokOff ts k) (tokOff ts j) (tokOff ts (j + χ.size)) 0 (tokOff ts (bestBefore j))
              argPos cmpA cmpB bindPos) := by
        refine Reaches.step hbdAfter ?_ hbdAfter
        rw [logMachine_step_subCheck]; simp
      have hgtIff : tokOff ts k < tokOff ts (j + χ.size) ↔ j ∈ ctx.ancIndices v := by
        rw [← hcov]
        exact ⟨fun h => by by_contra hle; exact not_lt_of_ge (tokOff_mono (by omega)) h,
               fun h => tokOff_strictMono h hχle⟩
      have hbestEq : (if tokOff ts k < tokOff ts (j + χ.size) then tokOff ts j
          else tokOff ts (bestBefore j)) = tokOff ts (bestBefore (j + 1)) := by
        rw [hbestStep j hjk]
        by_cases hm : j ∈ ctx.ancIndices v
        · simp [hm, hgtIff.mpr hm]
        · have hnot : ¬ tokOff ts k < tokOff ts (j + χ.size) := fun h => hm (hgtIff.mp h)
          simp [hm, hnot]
      have hbdSkip : RegsBounded (logMaxArity v) w.length
          (mkRegs (tokOff ts k) (tokOff ts j) (tokOff ts j) 0 (tokOff ts (bestBefore (j + 1)))
            argPos cmpA cmpB bindPos) :=
        ⟨hbj.1, hbj.2.1, hbj.2.1, by rw [rNeed_mkRegs]; omega,
         by have hle : tokOff ts (bestBefore (j + 1)) ≤ w.length :=
           tokOff_le_len ts (bestBefore (j + 1))
            rw [rBest_mkRegs]; omega,
         hbj.2.2.2.2.2⟩
      have s3 : Reaches v B w
          ((.parAfterSub, .toParAfterSub, val, b0a, b1a, bk, ck, ri, pw, ai, bks),
            mkRegs (tokOff ts k) (tokOff ts j) (tokOff ts (j + χ.size)) 0
              (tokOff ts (bestBefore j)) argPos cmpA cmpB bindPos)
          ((.skipTok, .toParNext, val, b0a, b1a, bk, ck, ri, pw, ai, bks),
            mkRegs (tokOff ts k) (tokOff ts j) (tokOff ts j) 0 (tokOff ts (bestBefore (j + 1)))
              argPos cmpA cmpB bindPos) := by
        refine Reaches.step hbdAfter ?_ hbdSkip
        rw [logMachine_step_parAfterSub, hbestEq]
      have s4 := reaches_skipTok v B hj_lt .toParNext val b0a b1a bk ck ri pw ai bks
        (tokOff ts k) (tokOff ts j) 0 (tokOff ts (bestBefore (j + 1))) argPos cmpA cmpB bindPos
        hbdSkip (Or.inr (Or.inl rfl))
      dsimp only at s4
      have hbdNext : RegsBounded (logMaxArity v) w.length
          (mkRegs (tokOff ts k) (tokOff ts (j + 1)) (tokOff ts (j + 1)) 0
            (tokOff ts (bestBefore (j + 1))) argPos cmpA cmpB bindPos) :=
        ⟨hbj.1,
         by have hle : tokOff ts (j + 1) ≤ w.length := tokOff_le_len ts (j + 1)
            rw [rP_mkRegs]; omega,
         by have hle : tokOff ts (j + 1) ≤ w.length := tokOff_le_len ts (j + 1)
            rw [rQ_mkRegs]; omega,
         by rw [rNeed_mkRegs]; omega,
         by have hle : tokOff ts (bestBefore (j + 1)) ≤ w.length :=
           tokOff_le_len ts (bestBefore (j + 1))
            rw [rBest_mkRegs]; omega,
         hbj.2.2.2.2.2⟩
      obtain ⟨ret', b0', b1', q', need', hbdF, hrest⟩ :=
        ih (j + 1) (by omega) .toParNext b0a b1a (tokOff ts (j + 1)) 0 hbdNext
      exact ⟨ret', b0', b1', q', need', hbdF, (((s1.trans hsub).trans s2).trans s3).trans
        (s4.trans hrest)⟩
  obtain ⟨ret', b0', b1', q', need', hbdF, hr⟩ :=
    hloop k 0 (Nat.zero_add k) ret b0 b1 q need (by simpa [hbest0, tokOff_zero] using hb)
  rw [hbestK] at hbdF hr
  exact ⟨ret', b0', b1', q', need', hbdF, by simpa [hbest0, tokOff_zero] using hr⟩

/-- Subroutine 8 (`ancLoop`): for argument `i` of a `.rel` atom at `k = (ctx.preTokens v).length`,
scanning `p` from `0` to `tokOff ts k` finds the innermost ancestor quantifier offset and kind
binding `args i`. -/
theorem reaches_ancLoop {L : Language.{0, 0}} (v : Vocabulary L) (B : Type*) [L.Structure B]
    (ctx : TreeCtx L) {idx : Fin v.count} (args : Fin (v.symbol idx).1 → ℕ)
    {i : ℕ} (hi : i < (v.symbol idx).1)
    (hbound : ctx.qPrefix.any (fun p => decide (p.2 = args ⟨i, hi⟩)) = true)
    (ret : LogRet) (val b0 b1 ck : Bool) (pw : Fin (v.count + 2))
    (bks : Fin (logMaxArity v) → Bool) (q need cmpA cmpB : ℕ) (bindPos : List ℕ)
    (hb : RegsBounded (logMaxArity v)
      (encList encPEFToken ((ctx.plug (.rel (v.symbol idx).2 args)).tokens v)).length
      (mkRegs (tokOff ((ctx.plug (.rel (v.symbol idx).2 args)).tokens v) (ctx.preTokens v).length)
        0 q need 0 (argOff ((ctx.plug (.rel (v.symbol idx).2 args)).tokens v)
          (ctx.preTokens v).length i) cmpA cmpB bindPos)) :
    let ψ := PEFFormula.rel (v.symbol idx).2 args
    let ts := (ctx.plug ψ).tokens v
    let k := (ctx.preTokens v).length
    let qPos := lastBindPos ctx.qPrefix (args ⟨i, hi⟩)
    let qKind := lastBindKind ctx.qPrefix (args ⟨i, hi⟩)
    let hiMax : i < logMaxArity v := lt_of_lt_of_le hi (arity_le_logMaxArity v idx)
    let bks' : Fin (logMaxArity v) → Bool := fun j => if j.1 = i then qKind else bks j
    ∃ (hlt : qPos < (ctx.qIndices v).length) (ret' : LogRet) (b0' b1' ck' : Bool)
      (need' cmpA' cmpB' : ℕ),
      let bindOff := tokOff ts ((ctx.qIndices v)[qPos]'hlt)
      RegsBounded (logMaxArity v) (encList encPEFToken ts).length
        (mkRegs (tokOff ts k) (tokOff ts k) (argOff ts k i) need' bindOff (argOff ts k i)
          cmpA' cmpB' (bindPos.set i bindOff)) ∧
      Reaches v B (encList encPEFToken ts)
        ((.ancLoop, ret, val, b0, b1, false, ck, ⟨idx.1, Nat.lt_succ_of_lt idx.2⟩, pw,
            ⟨i, Nat.lt_succ_of_lt hiMax⟩, bks),
          mkRegs (tokOff ts k) 0 q need 0 (argOff ts k i) cmpA cmpB bindPos)
        ((.argSkip, ret', val, b0', b1', qKind, ck', ⟨idx.1, Nat.lt_succ_of_lt idx.2⟩, pw,
            ⟨i, Nat.lt_succ_of_lt hiMax⟩, bks'),
          mkRegs (tokOff ts k) (tokOff ts k) (argOff ts k i) need' bindOff (argOff ts k i)
            cmpA' cmpB' (bindPos.set i bindOff)) := by
  intro ψ ts k qPos qKind hiMax bks'
  set w := encList encPEFToken ts
  have hts_eq := ctx.tokens_plug v ψ
  have hk_lt : k < ts.length := by
    simp only [ts, hts_eq, ψ, PEFFormula.tokens_rel, List.length_append, List.length_cons]
    omega
  have htok_k : ts[k]'hk_lt = (.rel, idx.1, List.ofFn args) := by
    have hidx : v.index ⟨(v.symbol idx).1, (v.symbol idx).2⟩ = idx.1 := by
      simp [Vocabulary.index]
    simp only [ts, k, hts_eq, ψ, PEFFormula.tokens_rel, List.append_assoc,
      List.getElem_append_right, le_rfl, Nat.sub_self, List.cons_append, List.nil_append,
      List.getElem_cons_zero, hidx]
  have hi_args : i < (ts[k]'hk_lt).2.2.length := by rw [htok_k]; simp [hi]
  have harg_i : (ts[k]'hk_lt).2.2[i]'hi_args = args ⟨i, hi⟩ := by simp [htok_k]
  obtain ⟨hqLen, hqPw, hqGet, hqOnly⟩ := ctx.qPrefix_eq_anc v ψ
  obtain ⟨hqPosLt, hqVar, hqKindEq, hqMax⟩ := lastBind_spec ctx.qPrefix (args ⟨i, hi⟩) hbound
  have hqPosLt' : qPos < (ctx.qIndices v).length := by omega
  -- Track the best `(offset, kind)` seen among token indices `< j`
  let matchList (j : ℕ) : List (ℕ × Bool) :=
    ((List.range j).filter fun p =>
      if hp : p < ts.length then
        decide (p ∈ ctx.ancIndices v) &&
        (decide ((ts[p]'hp).1 = .all) || decide ((ts[p]'hp).1 = .ex)) &&
        decide ((ts[p]'hp).2.1 = args ⟨i, hi⟩)
      else false).map fun p =>
        (tokOff ts p, decide ((ts.getD p (.rel, 0, [])).1 = .ex))
  let bestPair (j : ℕ) : ℕ × Bool := (matchList j).getLast?.getD (0, false)
  have hbest0 : bestPair 0 = (0, false) := by simp [bestPair, matchList]
  have hbestStep : ∀ (j : ℕ) (hjk : j < k),
      let hj : j < ts.length := lt_trans hjk hk_lt
      bestPair (j + 1) =
        if j ∈ ctx.ancIndices v ∧ ((ts[j]'hj).1 = .all ∨ (ts[j]'hj).1 = .ex) ∧
            (ts[j]'hj).2.1 = args ⟨i, hi⟩ then
          (tokOff ts j, decide ((ts[j]'hj).1 = .ex))
        else bestPair j := by
    intro j hjk hj
    have hgd : ts.getD j (.rel, 0, []) = ts[j]'hj := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
    dsimp only [bestPair, matchList]
    rw [List.range_succ, List.filter_append, List.filter_cons, List.filter_nil]
    simp only [hj, ↓reduceDIte]
    by_cases hcond : j ∈ ctx.ancIndices v ∧ ((ts[j]'hj).1 = .all ∨ (ts[j]'hj).1 = .ex) ∧
        (ts[j]'hj).2.1 = args ⟨i, hi⟩
    · have hbtrue : (decide (j ∈ ctx.ancIndices v) &&
          (decide ((ts[j]'hj).1 = .all) || decide ((ts[j]'hj).1 = .ex)) &&
          decide ((ts[j]'hj).2.1 = args ⟨i, hi⟩)) = true := by
        rcases hcond with ⟨h1, h2 | h2, h3⟩ <;> simp [h1, h2, h3]
      rw [hbtrue, ite_eq_left_iff.mpr fun h => absurd hcond h]
      simp only [↓reduceIte, List.map_append, List.map_cons, List.map_nil, hgd,
        List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _), List.getLast?_singleton,
        Option.getD_some]
    · have hbfalse : (decide (j ∈ ctx.ancIndices v) &&
          (decide ((ts[j]'hj).1 = .all) || decide ((ts[j]'hj).1 = .ex)) &&
          decide ((ts[j]'hj).2.1 = args ⟨i, hi⟩)) = false := by
        rw [Bool.eq_false_iff]; intro ht
        simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at ht
        exact hcond ⟨ht.1.1, ht.1.2, ht.2⟩
      rw [hbfalse]
      simp [hcond]
  have hbestK : bestPair k = (tokOff ts ((ctx.qIndices v)[qPos]'hqPosLt'), qKind) := by
    set pStar := (ctx.qIndices v)[qPos]'hqPosLt'
    obtain ⟨hpStarQ, hpStarLt, hpStarAnc, hpStarKind, hpStarVar⟩ := hqGet qPos hqPosLt'
    change pStar ∈ ctx.ancIndices v at hpStarAnc
    have hpStarLtK : pStar < k := ctx.ancIndices_lt v pStar hpStarAnc
    have hpStarKind' : (ts[pStar]'hpStarLt).1 = .all ∨ (ts[pStar]'hpStarLt).1 = .ex := by
      rw [hpStarKind]; split_ifs <;> simp
    have hpStarEx : decide ((ts[pStar]'hpStarLt).1 = .ex) = qKind := by
      dsimp only [qKind]
      rw [hpStarKind, hqKindEq]
      cases h : (ctx.qPrefix[qPos]'hqPosLt).1 <;> simp
    have hnoneAfter : ∀ p, pStar < p → p < k →
        ∀ (hp : p < ts.length),
          ¬ (p ∈ ctx.ancIndices v ∧ ((ts[p]'hp).1 = .all ∨ (ts[p]'hp).1 = .ex) ∧
            (ts[p]'hp).2.1 = args ⟨i, hi⟩) := by
      rintro p hgt hlt hp ⟨hanc, hqk, hvar⟩
      have hmemQ := hqOnly p hp hanc hqk
      obtain ⟨t, ht, rfl⟩ := List.getElem_of_mem hmemQ
      have htGt : qPos < t := by
        by_contra hle
        rcases Nat.eq_or_lt_of_le (Nat.le_of_not_lt hle) with rfl | hlt'
        · omega
        · exact not_lt_of_gt hgt (List.pairwise_iff_getElem.mp hqPw t qPos ht hqPosLt' hlt')
      obtain ⟨htq, _, _, _, hvar'⟩ := hqGet t ht
      exact hqMax t htq htGt (hvar'.symm.trans hvar)
    have hup2 : ∀ (d : ℕ), pStar + 1 + d ≤ k →
        bestPair (pStar + 1 + d) = (tokOff ts pStar, qKind) := by
      intro d
      induction d with
      | zero =>
        intro _
        rw [Nat.add_zero, hbestStep pStar hpStarLtK]
        have hpStarVarEq : (ts[pStar]'hpStarLt).2.1 = args ⟨i, hi⟩ := hpStarVar.trans hqVar
        simp [hpStarAnc, hpStarKind', hpStarVarEq, hpStarEx]
      | succ d ih =>
        intro hle
        rw [show pStar + 1 + (d + 1) = (pStar + 1 + d) + 1 by omega,
          hbestStep (pStar + 1 + d) (by omega)]
        have hno := hnoneAfter (pStar + 1 + d) (by omega) (by omega) (by omega)
        simp [hno, ih (by omega)]
    have := hup2 (k - (pStar + 1)) (by omega)
    rwa [show pStar + 1 + (k - (pStar + 1)) = k by omega] at this
  have hloop : ∀ (rem j : ℕ), j + rem = k →
      ∀ (retc : LogRet) (b0c b1c ckc : Bool) (qc needc cmpAc cmpBc : ℕ),
        RegsBounded (logMaxArity v) w.length
          (mkRegs (tokOff ts k) (tokOff ts j) qc needc (bestPair j).1 (argOff ts k i)
            cmpAc cmpBc bindPos) →
        ∃ (ret' : LogRet) (b0' b1' ck' : Bool) (need' cmpA' cmpB' : ℕ),
          RegsBounded (logMaxArity v) w.length
            (mkRegs (tokOff ts k) (tokOff ts k) (argOff ts k i) need' (bestPair k).1
              (argOff ts k i) cmpA' cmpB' (bindPos.set i (bestPair k).1)) ∧
          Reaches v B w
            ((.ancLoop, retc, val, b0c, b1c, (bestPair j).2, ckc,
                ⟨idx.1, Nat.lt_succ_of_lt idx.2⟩, pw, ⟨i, Nat.lt_succ_of_lt hiMax⟩, bks),
              mkRegs (tokOff ts k) (tokOff ts j) qc needc (bestPair j).1 (argOff ts k i)
                cmpAc cmpBc bindPos)
            ((.argSkip, ret', val, b0', b1', (bestPair k).2, ck',
                ⟨idx.1, Nat.lt_succ_of_lt idx.2⟩, pw, ⟨i, Nat.lt_succ_of_lt hiMax⟩,
                fun m => if m.1 = i then (bestPair k).2 else bks m),
              mkRegs (tokOff ts k) (tokOff ts k) (argOff ts k i) need' (bestPair k).1
                (argOff ts k i) cmpA' cmpB' (bindPos.set i (bestPair k).1)) := by
    intro rem
    induction rem with
    | zero =>
      intro j hj retc b0c b1c ckc qc needc cmpAc cmpBc hbj
      have hjk : j = k := by omega
      subst hjk
      have hbdEnd : RegsBounded (logMaxArity v) w.length
          (mkRegs (tokOff ts k) (tokOff ts k) (argOff ts k i) needc (bestPair k).1
            (argOff ts k i) cmpAc cmpBc (bindPos.set i (bestPair k).1)) :=
        ⟨hbj.1, hbj.2.1, hbj.2.2.2.2.2.1, hbj.2.2.2.1, hbj.2.2.2.2.1, hbj.2.2.2.2.2.1,
         hbj.2.2.2.2.2.2.1, hbj.2.2.2.2.2.2.2.1,
         by have hlen :=
           hbj.2.2.2.2.2.2.2.2.1; rw [rBindPos_mkRegs] at hlen ⊢; simp [hlen],
         fun x hx => by
           rw [rBindPos_mkRegs] at hx
           obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem hx
           by_cases hmi : m = i
           · subst hmi; simp only [List.getElem_set_self]; exact hbj.2.2.2.2.1
           · simp only [List.getElem_set_ne (Ne.symm hmi)]
             have hm' : m < bindPos.length := by simpa using hm
             exact hbj.2.2.2.2.2.2.2.2.2 _ (List.getElem_mem hm')⟩
      refine ⟨retc, b0c, b1c, ckc, needc, cmpAc, cmpBc, hbdEnd, Reaches.step hbj ?_ hbdEnd⟩
      rw [logMachine_step_ancLoop]; simp
    | succ rem ih =>
      intro j hj retc b0c b1c ckc qc needc cmpAc cmpBc hbj
      have hjk : j < k := by omega
      have hj_lt : j < ts.length := lt_trans hjk hk_lt
      have hoff_lt : tokOff ts j < tokOff ts k := tokOff_strictMono hjk (Nat.le_of_lt hk_lt)
      have hkb := read_kind_bits hj_lt
      change w[tokOff ts j + 3]? = some _ ∧ w[tokOff ts j + 7]? = some _ ∧
        w[tokOff ts j + 11]? = some _ at hkb
      have s1 : Reaches v B w
          ((.ancLoop, retc, val, b0c, b1c, (bestPair j).2, ckc,
              ⟨idx.1, Nat.lt_succ_of_lt idx.2⟩, pw, ⟨i, Nat.lt_succ_of_lt hiMax⟩, bks),
            mkRegs (tokOff ts k) (tokOff ts j) qc needc (bestPair j).1 (argOff ts k i)
              cmpAc cmpBc bindPos)
          ((.ancKind0, retc, val, b0c, b1c, (bestPair j).2, ckc,
              ⟨idx.1, Nat.lt_succ_of_lt idx.2⟩, pw, ⟨i, Nat.lt_succ_of_lt hiMax⟩, bks),
            mkRegs (tokOff ts k) (tokOff ts j) qc needc (bestPair j).1 (argOff ts k i)
              cmpAc cmpBc bindPos) := by
        refine Reaches.step hbj ?_ hbj
        rw [logMachine_step_ancLoop]; simp [hoff_lt]
      have s2 : Reaches v B w
          ((.ancKind0, retc, val, b0c, b1c, (bestPair j).2, ckc,
              ⟨idx.1, Nat.lt_succ_of_lt idx.2⟩, pw, ⟨i, Nat.lt_succ_of_lt hiMax⟩, bks),
            mkRegs (tokOff ts k) (tokOff ts j) qc needc (bestPair j).1 (argOff ts k i)
              cmpAc cmpBc bindPos)
          ((.ancKind1, retc, val,
            (kindBits (ts[j]'hj_lt).1)[0]'(by cases (ts[j]'hj_lt).1 <;> decide),
              b1c, (bestPair j).2, ckc,
              ⟨idx.1, Nat.lt_succ_of_lt idx.2⟩, pw, ⟨i, Nat.lt_succ_of_lt hiMax⟩, bks),
            mkRegs (tokOff ts k) (tokOff ts j) qc needc (bestPair j).1 (argOff ts k i)
              cmpAc cmpBc bindPos) := by
        refine Reaches.step hbj ?_ hbj
        rw [logMachine_step_ancKind0, hkb.1]; simp
      have s3 : Reaches v B w
          ((.ancKind1, retc, val,
            (kindBits (ts[j]'hj_lt).1)[0]'(by cases (ts[j]'hj_lt).1 <;> decide),
              b1c, (bestPair j).2, ckc,
              ⟨idx.1, Nat.lt_succ_of_lt idx.2⟩, pw, ⟨i, Nat.lt_succ_of_lt hiMax⟩, bks),
            mkRegs (tokOff ts k) (tokOff ts j) qc needc (bestPair j).1 (argOff ts k i)
              cmpAc cmpBc bindPos)
          ((.ancKind2, retc, val,
            (kindBits (ts[j]'hj_lt).1)[0]'(by cases (ts[j]'hj_lt).1 <;> decide),
              (kindBits (ts[j]'hj_lt).1)[1]'(by cases (ts[j]'hj_lt).1 <;> decide), (bestPair j).2,
                ckc,
              ⟨idx.1, Nat.lt_succ_of_lt idx.2⟩, pw, ⟨i, Nat.lt_succ_of_lt hiMax⟩, bks),
            mkRegs (tokOff ts k) (tokOff ts j) qc needc (bestPair j).1 (argOff ts k i)
              cmpAc cmpBc bindPos) := by
        refine Reaches.step hbj ?_ hbj
        rw [logMachine_step_ancKind1, hkb.2.1]; simp
      -- Helper to finish once we reach `(.skipTok, .toAncNext, ...)` with updated `bestPair (j +
      -- 1)`
      have hfinish (b0s b1s cks : Bool) (needs cmpAs cmpBs : ℕ)
          (hbdS : RegsBounded (logMaxArity v) w.length
            (mkRegs (tokOff ts k) (tokOff ts j) (tokOff ts j) needs (bestPair (j + 1)).1
              (argOff ts k i) cmpAs cmpBs bindPos))
          (hreachS : Reaches v B w
            ((.ancLoop, retc, val, b0c, b1c, (bestPair j).2, ckc,
                ⟨idx.1, Nat.lt_succ_of_lt idx.2⟩, pw, ⟨i, Nat.lt_succ_of_lt hiMax⟩, bks),
              mkRegs (tokOff ts k) (tokOff ts j) qc needc (bestPair j).1 (argOff ts k i)
                cmpAc cmpBc bindPos)
            ((.skipTok, .toAncNext, val, b0s, b1s, (bestPair (j + 1)).2, cks,
                ⟨idx.1, Nat.lt_succ_of_lt idx.2⟩, pw, ⟨i, Nat.lt_succ_of_lt hiMax⟩, bks),
              mkRegs (tokOff ts k) (tokOff ts j) (tokOff ts j) needs (bestPair (j + 1)).1
                (argOff ts k i) cmpAs cmpBs bindPos)) :
          ∃ (ret' : LogRet) (b0' b1' ck' : Bool) (need' cmpA' cmpB' : ℕ),
            RegsBounded (logMaxArity v) w.length
              (mkRegs (tokOff ts k) (tokOff ts k) (argOff ts k i) need' (bestPair k).1
                (argOff ts k i) cmpA' cmpB' (bindPos.set i (bestPair k).1)) ∧
            Reaches v B w
              ((.ancLoop, retc, val, b0c, b1c, (bestPair j).2, ckc,
                  ⟨idx.1, Nat.lt_succ_of_lt idx.2⟩, pw, ⟨i, Nat.lt_succ_of_lt hiMax⟩, bks),
                mkRegs (tokOff ts k) (tokOff ts j) qc needc (bestPair j).1 (argOff ts k i)
                  cmpAc cmpBc bindPos)
              ((.argSkip, ret', val, b0', b1', (bestPair k).2, ck',
                  ⟨idx.1, Nat.lt_succ_of_lt idx.2⟩, pw, ⟨i, Nat.lt_succ_of_lt hiMax⟩,
                  fun m => if m.1 = i then (bestPair k).2 else bks m),
                mkRegs (tokOff ts k) (tokOff ts k) (argOff ts k i) need' (bestPair k).1
                  (argOff ts k i) cmpA' cmpB' (bindPos.set i (bestPair k).1)) := by
        have hsk := reaches_skipTok v B hj_lt .toAncNext val b0s b1s (bestPair (j + 1)).2 cks
          ⟨idx.1, Nat.lt_succ_of_lt idx.2⟩ pw ⟨i, Nat.lt_succ_of_lt hiMax⟩ bks (tokOff ts k)
          (tokOff ts j) needs (bestPair (j + 1)).1 (argOff ts k i) cmpAs cmpBs bindPos hbdS
          (Or.inr (Or.inr (Or.inr rfl)))
        dsimp only at hsk
        have hbdN : RegsBounded (logMaxArity v) w.length
            (mkRegs (tokOff ts k) (tokOff ts (j + 1)) (tokOff ts (j + 1)) needs
              (bestPair (j + 1)).1 (argOff ts k i) cmpAs cmpBs bindPos) :=
          ⟨hbdS.1,
           by have hle : tokOff ts (j + 1) ≤ w.length := tokOff_le_len ts (j + 1)
              rw [rP_mkRegs]; omega,
           by have hle : tokOff ts (j + 1) ≤ w.length := tokOff_le_len ts (j + 1)
              rw [rQ_mkRegs]; omega,
           hbdS.2.2.2⟩
        obtain ⟨ret', b0', b1', ck', need', cmpA', cmpB', hbdF, hrest⟩ :=
          ih (j + 1) (by omega) .toAncNext b0s b1s cks (tokOff ts (j + 1)) needs cmpAs cmpBs hbdN
        exact ⟨ret', b0', b1', ck', need', cmpA', cmpB', hbdF, (hreachS.trans hsk).trans hrest⟩
      -- Case split on kind of token `j`
      cases hkd : (ts[j]'hj_lt).1 with
      | rel | and | or =>
        have hbp : bestPair (j + 1) = bestPair j := by
          rw [hbestStep j hjk]; simp [hkd]
        have hbdS : RegsBounded (logMaxArity v) w.length
            (mkRegs (tokOff ts k) (tokOff ts j) (tokOff ts j) needc (bestPair (j + 1)).1
              (argOff ts k i) cmpAc cmpBc bindPos) := by
          rw [hbp]; exact ⟨hbj.1, hbj.2.1, hbj.2.1, hbj.2.2.2⟩
        have s4 : Reaches v B w
            ((.ancKind2, retc, val, (kindBits (ts[j]'hj_lt).1)[0]'(by simp [hkd]),
                (kindBits (ts[j]'hj_lt).1)[1]'(by simp [hkd]), (bestPair j).2, ckc,
                ⟨idx.1, Nat.lt_succ_of_lt idx.2⟩, pw, ⟨i, Nat.lt_succ_of_lt hiMax⟩, bks),
              mkRegs (tokOff ts k) (tokOff ts j) qc needc (bestPair j).1 (argOff ts k i)
                cmpAc cmpBc bindPos)
            ((.skipTok, .toAncNext, val, (kindBits (ts[j]'hj_lt).1)[0]'(by simp [hkd]),
                (kindBits (ts[j]'hj_lt).1)[1]'(by simp [hkd]), (bestPair (j + 1)).2, ckc,
                ⟨idx.1, Nat.lt_succ_of_lt idx.2⟩, pw, ⟨i, Nat.lt_succ_of_lt hiMax⟩, bks),
              mkRegs (tokOff ts k) (tokOff ts j) (tokOff ts j) needc (bestPair (j + 1)).1
                (argOff ts k i) cmpAc cmpBc bindPos) := by
          refine Reaches.step hbj ?_ hbdS
          rw [logMachine_step_ancKind2]
          simp [hbp, hkd]
        exact hfinish _ _ ckc needc cmpAc cmpBc hbdS (((s1.trans s2).trans s3).trans s4)
      | all | ex =>
        -- Quantifier token at `j`! Run `subCheck`, check if `cur < endSubtree j`, then `varCmp`.
        let isEx := decide ((ts[j]'hj_lt).1 = .ex)
        have hkb0 : (kindBits (ts[j]'hj_lt).1)[0]'(by simp [hkd]) = true := by
          simp [hkd]
        have hkb1 : (kindBits (ts[j]'hj_lt).1)[1]'(by simp [hkd]) = true := by
          simp [hkd]
        have hkb2 : (kindBits (ts[j]'hj_lt).1)[2]'(by simp [hkd]) = isEx := by
          simp [isEx, hkd]
        have hbdSub : RegsBounded (logMaxArity v) w.length
            (mkRegs (tokOff ts k) (tokOff ts j) (tokOff ts j) 1 (bestPair j).1 (argOff ts k i)
              cmpAc cmpBc bindPos) :=
          ⟨hbj.1, hbj.2.1, hbj.2.1, by rw [rNeed_mkRegs]; omega, hbj.2.2.2.2⟩
        have s4 : Reaches v B w
            ((.ancKind2, retc, val, (kindBits (ts[j]'hj_lt).1)[0]'(by simp [hkd]),
                (kindBits (ts[j]'hj_lt).1)[1]'(by simp [hkd]), (bestPair j).2, ckc,
                ⟨idx.1, Nat.lt_succ_of_lt idx.2⟩, pw, ⟨i, Nat.lt_succ_of_lt hiMax⟩, bks),
              mkRegs (tokOff ts k) (tokOff ts j) qc needc (bestPair j).1 (argOff ts k i)
                cmpAc cmpBc bindPos)
            ((.subCheck, .toAncAfterSub, val, true, true, (bestPair j).2, isEx,
                ⟨idx.1, Nat.lt_succ_of_lt idx.2⟩, pw, ⟨i, Nat.lt_succ_of_lt hiMax⟩, bks),
              mkRegs (tokOff ts k) (tokOff ts j) (tokOff ts j) 1 (bestPair j).1 (argOff ts k i)
                cmpAc cmpBc bindPos) := by
          refine Reaches.step hbj ?_ hbdSub
          rw [logMachine_step_ancKind2, hkb.2.2]
          simp [hkb0, hkb1, hkb2]
        obtain ⟨χ, ctxχ, hplugχ, hlenχ⟩ :=
          exists_subformula_at v (ctx.plug ψ) j
            (by simpa [ts, PEFFormula.length_tokens] using hj_lt)
        have hχtok : ctxχ.preTokens v ++ χ.tokens v ++ ctxχ.postTokens v = ts := by
          simpa [ts, hplugχ] using (ctxχ.tokens_plug v χ).symm
        have hcov := ctx.subformula_covers_iff v ψ j χ (ctxχ.preTokens v) (ctxχ.postTokens v)
          hχtok hlenχ hjk
        have hχle : j + χ.size ≤ ts.length := by
          have := congrArg List.length hχtok
          simp only [List.length_append, PEFFormula.length_tokens, hlenχ] at this; omega
        obtain ⟨b0a, b1a, hsub⟩ := reaches_subCheck_formula v B χ (ctxχ.preTokens v)
          (ctxχ.postTokens v) .toAncAfterSub val true true (bestPair j).2 isEx
          ⟨idx.1, Nat.lt_succ_of_lt idx.2⟩ pw ⟨i, Nat.lt_succ_of_lt hiMax⟩ bks (tokOff ts k)
          (tokOff ts j) 0 (bestPair j).1 (argOff ts k i) cmpAc cmpBc bindPos
          (by rw [hχtok]; omega) (by simpa [hχtok, hlenχ] using hbdSub)
        simp only [hχtok, hlenχ] at hsub
        have hbdAfter : RegsBounded (logMaxArity v) w.length
            (mkRegs (tokOff ts k) (tokOff ts j) (tokOff ts (j + χ.size)) 0 (bestPair j).1
              (argOff ts k i) cmpAc cmpBc bindPos) :=
          ⟨hbj.1, hbj.2.1,
           by have hle : tokOff ts (j + χ.size) ≤ w.length := tokOff_le_len ts (j + χ.size)
              rw [rQ_mkRegs]; omega,
           by rw [rNeed_mkRegs]; omega, hbj.2.2.2.2⟩
        have s5 : Reaches v B w
            ((.subCheck, .toAncAfterSub, val, b0a, b1a, (bestPair j).2, isEx,
                ⟨idx.1, Nat.lt_succ_of_lt idx.2⟩, pw, ⟨i, Nat.lt_succ_of_lt hiMax⟩, bks),
              mkRegs (tokOff ts k) (tokOff ts j) (tokOff ts (j + χ.size)) 0 (bestPair j).1
                (argOff ts k i) cmpAc cmpBc bindPos)
            ((.ancAfterSub, .toAncAfterSub, val, b0a, b1a, (bestPair j).2, isEx,
                ⟨idx.1, Nat.lt_succ_of_lt idx.2⟩, pw, ⟨i, Nat.lt_succ_of_lt hiMax⟩, bks),
              mkRegs (tokOff ts k) (tokOff ts j) (tokOff ts (j + χ.size)) 0 (bestPair j).1
                (argOff ts k i) cmpAc cmpBc bindPos) := by
          refine Reaches.step hbdAfter ?_ hbdAfter
          rw [logMachine_step_subCheck]; simp
        have hgtIff : tokOff ts k < tokOff ts (j + χ.size) ↔ j ∈ ctx.ancIndices v := by
          rw [← hcov]
          exact ⟨fun h => by by_contra hle; exact not_lt_of_ge (tokOff_mono (by omega)) h,
                 fun h => tokOff_strictMono h hχle⟩
        by_cases hanc : j ∈ ctx.ancIndices v
        · have hgt : tokOff ts k < tokOff ts (j + χ.size) := hgtIff.mpr hanc
          have hbdCmp : RegsBounded (logMaxArity v) w.length
              (mkRegs (tokOff ts k) (tokOff ts j) (tokOff ts (j + χ.size)) 0 (bestPair j).1
                (argOff ts k i) (tokOff ts j + 15) (argOff ts k i) bindPos) :=
            ⟨hbj.1, hbj.2.1,
             by have hle : tokOff ts (j + χ.size) ≤ w.length := tokOff_le_len ts (j + χ.size)
                rw [rQ_mkRegs]; omega,
             by rw [rNeed_mkRegs]; omega, hbj.2.2.2.2.1, hbj.2.2.2.2.2.1,
             by have hle : tokOff ts j ≤ w.length := tokOff_le_len ts j
                rw [rCmpA_mkRegs]; omega, hbj.2.2.2.2.2.1,
             hbj.2.2.2.2.2.2.2.2⟩
          have s6 : Reaches v B w
              ((.ancAfterSub, .toAncAfterSub, val, b0a, b1a, (bestPair j).2, isEx,
                  ⟨idx.1, Nat.lt_succ_of_lt idx.2⟩, pw, ⟨i, Nat.lt_succ_of_lt hiMax⟩, bks),
                mkRegs (tokOff ts k) (tokOff ts j) (tokOff ts (j + χ.size)) 0 (bestPair j).1
                  (argOff ts k i) cmpAc cmpBc bindPos)
              ((.cmpMarkA, .toAncAfterSub, val, b0a, b1a, (bestPair j).2, isEx,
                  ⟨idx.1, Nat.lt_succ_of_lt idx.2⟩, pw, ⟨i, Nat.lt_succ_of_lt hiMax⟩, bks),
                mkRegs (tokOff ts k) (tokOff ts j) (tokOff ts (j + χ.size)) 0 (bestPair j).1
                  (argOff ts k i) (tokOff ts j + 15) (argOff ts k i) bindPos) := by
            refine Reaches.step hbdAfter ?_ hbdCmp
            rw [logMachine_step_ancAfterSub]; simp [hgt]
          have hcmp := reaches_varCmp v B hj_lt hk_lt hi_args .toAncAfterSub val b0a b1a
            (bestPair j).2 isEx ⟨idx.1, Nat.lt_succ_of_lt idx.2⟩ pw
            ⟨i, Nat.lt_succ_of_lt hiMax⟩ bks (tokOff ts k) (tokOff ts (j + χ.size)) 0
            (bestPair j).1 (tokOff ts j + 15) (argOff ts k i) bindPos hbdCmp
          have hcmp' : ∃ b0' cA cB, cA ≤ w.length + 20 ∧ cB ≤ w.length + 20 ∧
              Reaches v B w
                ((.cmpMarkA, .toAncAfterSub, val, b0a, b1a, (bestPair j).2, isEx,
                    ⟨idx.1, Nat.lt_succ_of_lt idx.2⟩, pw, ⟨i, Nat.lt_succ_of_lt hiMax⟩, bks),
                  mkRegs (tokOff ts k) (tokOff ts j) (tokOff ts (j + χ.size)) 0 (bestPair j).1
                    (argOff ts k i) (tokOff ts j + 15) (argOff ts k i) bindPos)
                ((.skipTok, .toAncNext, val, b0', b1a, (bestPair (j + 1)).2, isEx,
                    ⟨idx.1, Nat.lt_succ_of_lt idx.2⟩, pw, ⟨i, Nat.lt_succ_of_lt hiMax⟩, bks),
                  mkRegs (tokOff ts k) (tokOff ts j) (tokOff ts j) 0 (bestPair (j + 1)).1
                    (argOff ts k i) cA cB bindPos) := by
            have hbp : bestPair (j + 1) =
                if (ts[j]'hj_lt).2.1 = args ⟨i, hi⟩ then (tokOff ts j, isEx) else bestPair j := by
              rw [hbestStep j hjk]; simp [hanc, hkd, isEx]
            obtain ⟨b0', cA, cB, hcA, hcB, h⟩ := hcmp
            refine ⟨b0', cA, cB, hcA, hcB, ?_⟩
            simpa [harg_i, hbp, apply_ite Prod.fst, apply_ite Prod.snd] using h
          obtain ⟨b0', cA, cB, hcA, hcB, hrCmp⟩ := hcmp'
          have hbdS : RegsBounded (logMaxArity v) w.length
              (mkRegs (tokOff ts k) (tokOff ts j) (tokOff ts j) 0 (bestPair (j + 1)).1
                (argOff ts k i) cA cB bindPos) := by
            have hbp : (bestPair (j + 1)).1 ≤ w.length + 20 := by
              rw [hbestStep j hjk]; split_ifs
              · exact hbj.2.1
              · exact hbj.2.2.2.2.1
            exact ⟨hbj.1, hbj.2.1, hbj.2.1, by rw [rNeed_mkRegs]; omega, hbp, hbj.2.2.2.2.2.1,
              hcA, hcB, hbj.2.2.2.2.2.2.2.2⟩
          exact hfinish b0' b1a isEx 0 cA cB hbdS
            ((((((s1.trans s2).trans s3).trans s4).trans hsub).trans s5).trans s6 |>.trans hrCmp)
        · have hnotGt : ¬ tokOff ts k < tokOff ts (j + χ.size) := fun h => hanc (hgtIff.mp h)
          have hbp : bestPair (j + 1) = bestPair j := by
            rw [hbestStep j hjk]; simp [hanc]
          have hbdS : RegsBounded (logMaxArity v) w.length
              (mkRegs (tokOff ts k) (tokOff ts j) (tokOff ts j) 0 (bestPair (j + 1)).1
                (argOff ts k i) cmpAc cmpBc bindPos) := by
            rw [hbp]; exact ⟨hbj.1, hbj.2.1, hbj.2.1, by rw [rNeed_mkRegs]; omega, hbj.2.2.2.2⟩
          have s6 : Reaches v B w
              ((.ancAfterSub, .toAncAfterSub, val, b0a, b1a, (bestPair j).2, isEx,
                  ⟨idx.1, Nat.lt_succ_of_lt idx.2⟩, pw, ⟨i, Nat.lt_succ_of_lt hiMax⟩, bks),
                mkRegs (tokOff ts k) (tokOff ts j) (tokOff ts (j + χ.size)) 0 (bestPair j).1
                  (argOff ts k i) cmpAc cmpBc bindPos)
              ((.skipTok, .toAncNext, val, b0a, b1a, (bestPair (j + 1)).2, isEx,
                  ⟨idx.1, Nat.lt_succ_of_lt idx.2⟩, pw, ⟨i, Nat.lt_succ_of_lt hiMax⟩, bks),
                mkRegs (tokOff ts k) (tokOff ts j) (tokOff ts j) 0 (bestPair (j + 1)).1
                  (argOff ts k i) cmpAc cmpBc bindPos) := by
            refine Reaches.step hbdAfter ?_ hbdS
            rw [logMachine_step_ancAfterSub]; simp [hbp, hnotGt]
          exact hfinish b0a b1a isEx 0 cmpAc cmpBc hbdS
            (((((s1.trans s2).trans s3).trans s4).trans hsub).trans s5 |>.trans s6)
  obtain ⟨ret', b0', b1', ck', need', cmpA', cmpB', hbdF, hr⟩ :=
    hloop k 0 (Nat.zero_add k) ret b0 b1 ck q need cmpA cmpB (by simpa [hbest0,
      tokOff_zero] using hb)
  rw [hbestK] at hbdF hr
  exact ⟨hqPosLt', ret', b0', b1', ck', need', cmpA', cmpB', hbdF,
    by simpa [hbest0, tokOff_zero] using hr⟩


end LogSpaceNav

end Papers.arxiv_2408_13840
