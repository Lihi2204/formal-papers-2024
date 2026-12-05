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

public import Papers.arxiv_2408_13840.PSpaceValid
import CslibFrontier.Computability.Complexity.Classes.Space.Closure
import CslibFrontier.Computability.Complexity.Classes.Space.TQBF
import CslibFrontier.Computability.Complexity.Classes.Space.TQBF.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeNatFrontends
import Mathlib.Data.Fintype.Pi

/-!
# `PSPACE` Upper Bound for Finitely Bounded Homogeneous Reducts (`prop:in-Pspace`)

Proves Proposition `prop:in-Pspace` (`main.tex:185-192`, Rydval 2023 Prop. 7(2)) unconditionally
under standard Lean axioms: for every first-order reduct `B` of a finitely bounded ultrahomogeneous
structure `M` over a finite relational signature, `MC(B) ∈ PSPACE`.

## Main results

* `Papers.arxiv_2408_13840.mem_PSPACE_MC_of_isFOReduct_finitelyBounded_homogeneous`:
  Proposition `prop:in-Pspace` (`main.tex:185-192`).
-/

public section

namespace Papers.arxiv_2408_13840

open FirstOrder FirstOrder.Language Cslib.Logic Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM

section FinitelyBoundedHomogeneousPSpace


/-- QBF expressing that the `k` variables `args` satisfy a fixed `AtomicType v₀ k`. -/
@[expose] noncomputable def fbMatchType {L₀ : Language.{0, 0}} (v₀ : Vocabulary L₀)
    (zeroVal : Fin v₀.count → Bool) (q : ℕ) {k : ℕ} (τ : AtomicType v₀ k) (args : List ℕ) :
    QBF ℕ :=
  let eqPart := (List.finRange k).flatMap fun i =>
    (List.finRange k).map fun j =>
      QBF.iff (fbEqAtom q (args.getD i.1 0) (args.getD j.1 0))
        (if τ.1 i j then QBF.top else QBF.bot)
  let relPart := (List.finRange v₀.count).flatMap fun idx =>
    ((Finset.univ : Finset (Fin (v₀.symbol idx).1 → Fin k)).toList).map fun t =>
      QBF.iff (fbRelAtom v₀ zeroVal q idx (List.ofFn fun p => args.getD (t p).1 0))
        (if τ.2 idx t then QBF.top else QBF.bot)
  QBF.and (QBF.conj eqPart) (QBF.conj relPart)

/-- QBF encoding an `L`-relation atom `idx(args)` via its finite list of realized `L₀`-types. -/
@[expose] noncomputable def fbReductAtom {L₀ L : Language.{0, 0}} (v₀ : Vocabulary L₀)
    (v : Vocabulary L) (zeroVal : Fin v₀.count → Bool)
    (goodTypes : ∀ idx : Fin v.count, List (AtomicType v₀ (v.symbol idx).1))
    (q : ℕ) (idx : Fin v.count) (args : List ℕ) : QBF ℕ :=
  qbfDisj ((goodTypes idx).map fun τ => fbMatchType v₀ zeroVal q τ args)

/-- Translate a quantifier-free `PEFFormula L` into a `QBF ℕ` over the `q`-variable atomic-type
bits. -/
@[expose] noncomputable def fbMatrixQBF {L₀ L : Language.{0, 0}} (v₀ : Vocabulary L₀)
    (v : Vocabulary L) (zeroVal : Fin v₀.count → Bool)
    (goodTypes : ∀ idx : Fin v.count, List (AtomicType v₀ (v.symbol idx).1))
    (q : ℕ) : PEFFormula L → QBF ℕ
  | .rel r args =>
    fbReductAtom v₀ v zeroVal goodTypes q ⟨v.index ⟨_, r⟩, v.index_lt ⟨_, r⟩⟩ (List.ofFn args)
  | .and φ ψ =>
    (fbMatrixQBF v₀ v zeroVal goodTypes q φ).and (fbMatrixQBF v₀ v zeroVal goodTypes q ψ)
  | .or φ ψ =>
    (fbMatrixQBF v₀ v zeroVal goodTypes q φ).or (fbMatrixQBF v₀ v zeroVal goodTypes q ψ)
  | .all _ _ => QBF.bot
  | .ex _ _ => QBF.bot

/-- Wrap a matrix QBF in the `q` guarded quantifier-extension blocks for prefix `qs`. -/
@[expose] noncomputable def fbWrapPrefix {L₀ : Language.{0, 0}} (v₀ : Vocabulary L₀)
    (zeroVal : Fin v₀.count → Bool)
    (m : ℕ) (nf : Fin m → ℕ)
    (SRel : ∀ f : Fin m, ∀ idx : Fin v₀.count, (Fin (v₀.symbol idx).1 → Fin (nf f)) → Bool)
    (q : ℕ) (qs : List (Bool × ℕ)) (mat : QBF ℕ) : QBF ℕ :=
  qs.foldr (fun e acc =>
    let vs := fbVarsAt v₀ q e.2
    let guard := fbValidExt v₀ zeroVal m nf SRel q e.2
    if e.1 then QBF.exs vs (QBF.and guard acc)
    else QBF.alls vs (QBF.imp guard acc)) mat

/-- Complete translation of `s : PEFSentence L` to `QBF ℕ` via prenex normal form and `L₀`-type
extensions. -/
@[expose] noncomputable def fbTranslate {L₀ L : Language.{0, 0}} (v₀ : Vocabulary L₀)
    (v : Vocabulary L) (zeroVal : Fin v₀.count → Bool)
    (m : ℕ) (nf : Fin m → ℕ)
    (SRel : ∀ f : Fin m, ∀ idx : Fin v₀.count, (Fin (v₀.symbol idx).1 → Fin (nf f)) → Bool)
    (goodTypes : ∀ idx : Fin v.count, List (AtomicType v₀ (v.symbol idx).1))
    (s : PEFSentence L) : QBF ℕ :=
  let qs := (prenexKinds s).map qkindToBool
  fbWrapPrefix v₀ zeroVal m nf SRel qs.length qs.zipIdx
    (fbMatrixQBF v₀ v zeroVal goodTypes qs.length (prenexMatrix s))


private theorem eval_fbMatrixQBF_iff {L₀ L : Language.{0, 0}} [L₀.IsRelational]
    (v₀ : Vocabulary L₀) (v : Vocabulary L)
    {zeroVal : Fin v₀.count → Bool} {M : Type*} {S₀ : L₀.Structure M} [L.Structure M]
    (goodTypes : ∀ idx : Fin v.count, List (AtomicType v₀ (v.symbol idx).1))
    (hgood : ∀ (idx : Fin v.count) (x : Fin (v.symbol idx).1 → M),
      @atomicTypeOf L₀ v₀ M S₀ _ x ∈ goodTypes idx ↔ Structure.RelMap (v.symbol idx).2 x)
    {q : ℕ} {σ : ℕ → Bool} {a : Fin q → M} {ρ : ℕ → M}
    (hmatch : @MatchesPrefix L₀ v₀ zeroVal M S₀ q q σ a)
    (hρ : ∀ j : Fin q, ρ j.1 = a j) :
    ∀ {φ : PEFFormula L}, φ.IsQF → (∀ y ∈ φ.freeVars, y < q) →
      ((fbMatrixQBF v₀ v zeroVal goodTypes q φ).eval σ = true ↔ φ.Realize M ρ)
  | @PEFFormula.rel _ n r args, _, hlt => by
    let _ := S₀
    set idx : Fin v.count := ⟨v.index ⟨n, r⟩, v.index_lt ⟨n, r⟩⟩
    have hsym : v.symbol idx = ⟨n, r⟩ := v.symbol.apply_symm_apply ⟨n, r⟩
    have hcast : ∀ (s : Σ k, L.Relations k) (hs : v.symbol idx = s)
        (args' : Fin s.1 → ℕ), (∀ y ∈ (PEFFormula.rel s.2 args').freeVars, y < q) →
        ((fbReductAtom v₀ v zeroVal goodTypes q idx (List.ofFn args')).eval σ = true ↔
          (PEFFormula.rel s.2 args').Realize M ρ) := by
      intro s hs
      cases hs
      intro args' hlt'
      dsimp only [fbReductAtom]
      rw [eval_qbfDisj, List.any_eq_true]
      have harg_lt : ∀ i : Fin (v.symbol idx).1, args' i < q :=
        fun i => hlt' _ (by simp)
      let x : Fin (v.symbol idx).1 → M := fun i => a ⟨args' i, harg_lt i⟩
      have hmatchT : ∀ τ : AtomicType v₀ (v.symbol idx).1,
          (fbMatchType v₀ zeroVal q τ (List.ofFn args')).eval σ = true ↔
            atomicTypeOf v₀ x = τ := by
        intro τ
        simp only [fbMatchType, QBF.eval_and, Bool.and_eq_true, QBF.eval_conj, List.all_eq_true,
          List.mem_flatMap, List.mem_finRange, true_and, List.mem_map, Finset.mem_toList,
          Finset.mem_univ]
        have hget : ∀ i : Fin (v.symbol idx).1, (List.ofFn args').getD i.1 0 = args' i :=
          fun i => by
          rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn, dite_eq_left i.2, Option.getD_some]
        constructor
        · rintro ⟨heqP, hrelP⟩
          ext i j
          · have h1 := heqP _ ⟨i, j, rfl⟩
            rw [QBF.eval_iff, beq_iff_eq, hget i, hget j] at h1
            have hm := hmatch.1 ⟨args' i, harg_lt i⟩ ⟨args' j, harg_lt j⟩
            rw [Bool.eq_iff_iff, atomicTypeOf_fst]
            cases ht : τ.1 i j
            · rw [ht] at h1; simp only [Bool.false_eq_true, ↓reduceIte, QBF.eval_bot] at h1
              simp only [x, ← hm, h1, Bool.false_eq_true]
            · rw [ht] at h1; simp only [↓reduceIte, QBF.eval_top] at h1
              simp only [x, ← hm, h1]
          · have h1 := hrelP _ ⟨i, j, rfl⟩
            rw [QBF.eval_iff, beq_iff_eq] at h1
            have hlist : (List.ofFn fun p => (List.ofFn args').getD (j p).1 0) =
                List.ofFn fun p => args' (j p) := by
              congr 1; funext p; exact hget (j p)
            rw [hlist] at h1
            have hm : (fbRelAtom v₀ zeroVal q i (List.ofFn fun p => args' (j p))).eval σ = true ↔
                Structure.RelMap (v₀.symbol i).2 (x ∘ j) :=
              hmatch.2 i (fun p => ⟨args' (j p), harg_lt (j p)⟩)
            rw [Bool.eq_iff_iff, atomicTypeOf_snd]
            cases ht : τ.2 i j
            · rw [ht] at h1; simp only [Bool.false_eq_true, ↓reduceIte, QBF.eval_bot] at h1
              simp only [← hm, h1, Bool.false_eq_true]
            · rw [ht] at h1; simp only [↓reduceIte, QBF.eval_top] at h1
              simp only [← hm, h1]
        · rintro rfl
          refine ⟨?_, ?_⟩
          · rintro _ ⟨i, j, rfl⟩
            rw [QBF.eval_iff, beq_iff_eq, hget i, hget j]
            have hm := hmatch.1 ⟨args' i, harg_lt i⟩ ⟨args' j, harg_lt j⟩
            cases hb : (atomicTypeOf v₀ x).1 i j
            · simp only [Bool.false_eq_true, ↓reduceIte, QBF.eval_bot]
              have hne : x i ≠ x j := fun h => by
                have := (atomicTypeOf_fst v₀ x i j).mpr h; rw [hb] at this; cases this
              exact Bool.eq_false_iff.mpr fun ht => hne (hm.mp ht)
            · simp only [↓reduceIte, QBF.eval_top]
              exact hm.mpr ((atomicTypeOf_fst v₀ x i j).mp hb)
          · rintro _ ⟨idx₀, t, rfl⟩
            rw [QBF.eval_iff, beq_iff_eq]
            have hlist : (List.ofFn fun p => (List.ofFn args').getD (t p).1 0) =
                List.ofFn fun p => args' (t p) := by
              congr 1; funext p; exact hget (t p)
            rw [hlist]
            have hm : (fbRelAtom v₀ zeroVal q idx₀ (List.ofFn fun p => args' (t p))).eval σ =
                true ↔ Structure.RelMap (v₀.symbol idx₀).2 (x ∘ t) :=
              hmatch.2 idx₀ (fun p => ⟨args' (t p), harg_lt (t p)⟩)
            cases hb : (atomicTypeOf v₀ x).2 idx₀ t
            · simp only [Bool.false_eq_true, ↓reduceIte, QBF.eval_bot]
              have hnr : ¬ Structure.RelMap (v₀.symbol idx₀).2 (x ∘ t) := fun h => by
                have := (atomicTypeOf_snd v₀ x idx₀ t).mpr h; rw [hb] at this; cases this
              exact Bool.eq_false_iff.mpr fun ht => hnr (hm.mp ht)
            · simp only [↓reduceIte, QBF.eval_top]
              exact hm.mpr ((atomicTypeOf_snd v₀ x idx₀ t).mp hb)
      have hrel_eq : (fun i => ρ (args' i)) = x := funext fun i => hρ ⟨args' i, harg_lt i⟩
      constructor
      · rintro ⟨φ, hφ, hev⟩
        rw [List.mem_map] at hφ; obtain ⟨τ, hτ, rfl⟩ := hφ
        rw [hmatchT τ] at hev
        change Structure.RelMap (v.symbol idx).2 (fun i => ρ (args' i))
        rw [hrel_eq, ← hgood idx x, hev]
        exact hτ
      · intro hr
        change Structure.RelMap (v.symbol idx).2 (fun i => ρ (args' i)) at hr
        rw [hrel_eq, ← hgood idx x] at hr
        exact ⟨fbMatchType v₀ zeroVal q (atomicTypeOf v₀ x) (List.ofFn args'),
          List.mem_map_of_mem hr, (hmatchT _).mpr rfl⟩
    exact hcast ⟨n, r⟩ hsym args hlt
  | .and φ ψ, ⟨h1, h2⟩, hlt => by
    simp only [fbMatrixQBF, QBF.eval_and, Bool.and_eq_true, PEFFormula.realize_and]
    exact and_congr
      (eval_fbMatrixQBF_iff v₀ v goodTypes hgood hmatch hρ h1 fun y hy =>
        hlt y (Finset.mem_union_left _ hy))
      (eval_fbMatrixQBF_iff v₀ v goodTypes hgood hmatch hρ h2 fun y hy =>
        hlt y (Finset.mem_union_right _ hy))
  | .or φ ψ, ⟨h1, h2⟩, hlt => by
    simp only [fbMatrixQBF, QBF.eval_or, Bool.or_eq_true, PEFFormula.realize_or]
    exact or_congr
      (eval_fbMatrixQBF_iff v₀ v goodTypes hgood hmatch hρ h1 fun y hy =>
        hlt y (Finset.mem_union_left _ hy))
      (eval_fbMatrixQBF_iff v₀ v goodTypes hgood hmatch hρ h2 fun y hy =>
        hlt y (Finset.mem_union_right _ hy))
  | .all _ _, h, _ => False.elim h
  | .ex _ _, h, _ => False.elim h

/-! ### Polynomial-time computability of `fbTranslate` -/


private theorem computableInPolyTime_fbMatchType {L₀ : Language.{0, 0}} (v₀ : Vocabulary L₀)
    (zeroVal : Fin v₀.count → Bool) {k : ℕ} (τ : AtomicType v₀ k) :
    ComputableInPolyTime (fun p : ℕ × List ℕ => fbMatchType v₀ zeroVal p.1 τ p.2)
      (encPair encNat (encList encNat)) encQBF := by
  unfold fbMatchType
  set encIn := encPair encNat (encList encNat)
  have hq : ComputableInPolyTime (fun p : ℕ × List ℕ => p.1) encIn encNat :=
    ComputableInPolyTime.fst _ _
  have hargs : ComputableInPolyTime (fun p : ℕ × List ℕ => p.2) encIn (encList encNat) :=
    ComputableInPolyTime.snd _ _
  have hget (u : ℕ) : ComputableInPolyTime (fun p : ℕ × List ℕ => p.2.getD u 0) encIn encNat :=
    ComputableInPolyTime.listGetD_binary (encA := encNat) (encL := encList encNat) 0
      hargs (ComputableInPolyTime.const u)
  have heqPart : ComputableInPolyTime
      (fun p : ℕ × List ℕ =>
        (List.finRange k).flatMap fun i =>
          (List.finRange k).map fun j =>
            QBF.iff (fbEqAtom p.1 (p.2.getD i.1 0) (p.2.getD j.1 0))
              (if τ.1 i j then QBF.top else QBF.bot))
      encIn (encList encQBF) :=
    ComputableInPolyTime.flatMapConst (List.finRange k) fun i _ =>
      ComputableInPolyTime.mapConst (List.finRange k) fun j _ =>
        TQBF.computableInPolyTime_iff
          (computableInPolyTime_fbEqAtom.comp (hq.prod ((hget i.1).prod (hget j.1))))
          (ComputableInPolyTime.const _)
  have hrelPart : ComputableInPolyTime
      (fun p : ℕ × List ℕ =>
        (List.finRange v₀.count).flatMap fun idx =>
          ((Finset.univ : Finset (Fin (v₀.symbol idx).1 → Fin k)).toList).map fun t =>
            QBF.iff (fbRelAtom v₀ zeroVal p.1 idx (List.ofFn fun j => p.2.getD (t j).1 0))
              (if τ.2 idx t then QBF.top else QBF.bot))
      encIn (encList encQBF) :=
    ComputableInPolyTime.flatMapConst (List.finRange v₀.count) fun idx _ =>
      ComputableInPolyTime.mapConst _ fun t _ => by
        have hlist : ComputableInPolyTime
            (fun p : ℕ × List ℕ => List.ofFn fun j : Fin (v₀.symbol idx).1 => p.2.getD (t j).1 0)
            encIn (encList encNat) := by
          have haux : ComputableInPolyTime
              (fun p : ℕ × List ℕ =>
                (List.finRange (v₀.symbol idx).1).map fun j => p.2.getD (t j).1 0)
              encIn (encList encNat) :=
            ComputableInPolyTime.mapConst (List.finRange (v₀.symbol idx).1) fun j _ => hget (t j).1
          exact polyTime_congr_pspace haux fun p => by
            apply List.ext_getElem (by simp); intro i hi _; simp
        exact TQBF.computableInPolyTime_iff
          ((computableInPolyTime_fbRelAtom v₀ zeroVal idx).comp (hq.prod hlist))
          (ComputableInPolyTime.const _)
  exact TQBF.computableInPolyTime_and (TQBF.computableInPolyTime_conj heqPart)
    (TQBF.computableInPolyTime_conj hrelPart)

private noncomputable def fbMatrixToken {L₀ L : Language.{0, 0}} (v₀ : Vocabulary L₀)
    (v : Vocabulary L) (zeroVal : Fin v₀.count → Bool)
    (goodTypes : ∀ idx : Fin v.count, List (AtomicType v₀ (v.symbol idx).1))
    (q : ℕ) (t : PEFToken) : List (QBF.Kind × ℕ) :=
  match t.1 with
  | .rel =>
    if h : t.2.1 < v.count then
      (fbReductAtom v₀ v zeroVal goodTypes q ⟨t.2.1, h⟩ t.2.2).tokens
    else [(.bot, 0)]
  | .and => [(.and, 0)]
  | .or => [(.or, 0)]
  | .all => [(.bot, 0)]
  | .ex => [(.bot, 0)]

private theorem tokens_fbMatrixQBF {L₀ L : Language.{0, 0}} (v₀ : Vocabulary L₀) (v : Vocabulary L)
    (zeroVal : Fin v₀.count → Bool)
    (goodTypes : ∀ idx : Fin v.count, List (AtomicType v₀ (v.symbol idx).1))
    (q : ℕ) :
    ∀ {φ : PEFFormula L}, φ.IsQF →
      (fbMatrixQBF v₀ v zeroVal goodTypes q φ).tokens =
        (φ.tokens v).flatMap (fbMatrixToken v₀ v zeroVal goodTypes q)
  | .rel r args, _ => by
    have hlt := v.index_lt ⟨_, r⟩
    simp [fbMatrixQBF, fbMatrixToken, hlt]
  | .and φ ψ, ⟨h1, h2⟩ => by
    simp [fbMatrixQBF, fbMatrixToken, QBF.tokens,
      tokens_fbMatrixQBF v₀ v zeroVal goodTypes q h1,
      tokens_fbMatrixQBF v₀ v zeroVal goodTypes q h2]
  | .or φ ψ, ⟨h1, h2⟩ => by
    simp [fbMatrixQBF, fbMatrixToken, QBF.tokens,
      tokens_fbMatrixQBF v₀ v zeroVal goodTypes q h1,
      tokens_fbMatrixQBF v₀ v zeroVal goodTypes q h2]
  | .all _ _, h => False.elim h
  | .ex _ _, h => False.elim h

private noncomputable def fbStepPrefixTokens {L₀ : Language.{0, 0}} (v₀ : Vocabulary L₀)
    (zeroVal : Fin v₀.count → Bool) (m : ℕ) (nf : Fin m → ℕ)
    (SRel : ∀ f : Fin m, ∀ idx : Fin v₀.count, (Fin (v₀.symbol idx).1 → Fin (nf f)) → Bool)
    (q : ℕ) (e : Bool × ℕ) : List (QBF.Kind × ℕ) :=
  let vs := fbVarsAt v₀ q e.2
  let guard := fbValidExt v₀ zeroVal m nf SRel q e.2
  if e.1 then (vs.map (QBF.Kind.ex, ·)) ++ [(.and, 0)] ++ guard.tokens
  else (vs.map (QBF.Kind.all, ·)) ++ [(.or, 0), (.not, 0)] ++ guard.tokens

private theorem tokens_fbWrapPrefix {L₀ : Language.{0, 0}} (v₀ : Vocabulary L₀)
    (zeroVal : Fin v₀.count → Bool) (m : ℕ) (nf : Fin m → ℕ)
    (SRel : ∀ f : Fin m, ∀ idx : Fin v₀.count, (Fin (v₀.symbol idx).1 → Fin (nf f)) → Bool)
    (q : ℕ) (qs : List (Bool × ℕ)) (mat : QBF ℕ) :
    (fbWrapPrefix v₀ zeroVal m nf SRel q qs mat).tokens =
      qs.flatMap (fbStepPrefixTokens v₀ zeroVal m nf SRel q) ++ mat.tokens := by
  induction qs with
  | nil => simp [fbWrapPrefix]
  | cons e qs ih =>
    rcases e with ⟨_ | _, i⟩
    · change (QBF.alls (fbVarsAt v₀ q i)
        (QBF.imp (fbValidExt v₀ zeroVal m nf SRel q i)
          (fbWrapPrefix v₀ zeroVal m nf SRel q qs mat))).tokens = _
      simp [fbStepPrefixTokens, QBF.tokens_alls, QBF.imp, QBF.tokens, ih, List.append_assoc]
    · change (QBF.exs (fbVarsAt v₀ q i)
        (QBF.and (fbValidExt v₀ zeroVal m nf SRel q i)
          (fbWrapPrefix v₀ zeroVal m nf SRel q qs mat))).tokens = _
      simp [fbStepPrefixTokens, QBF.tokens_exs, QBF.tokens, ih, List.append_assoc]

private theorem computableInPolyTime_fbStepPrefix {L₀ : Language.{0, 0}} (v₀ : Vocabulary L₀)
    (zeroVal : Fin v₀.count → Bool) (m : ℕ) (nf : Fin m → ℕ)
    (SRel : ∀ f : Fin m, ∀ idx : Fin v₀.count, (Fin (v₀.symbol idx).1 → Fin (nf f)) → Bool) :
    ComputableInPolyTime
      (fun p : ℕ × (Bool × ℕ) => fbStepPrefixTokens v₀ zeroVal m nf SRel p.1 p.2)
      (encPair encUnary (encPair encBool encUnary)) (encList TQBF.encToken) := by
  set encIn := encPair encUnary (encPair encBool encUnary)
  have hq : ComputableInPolyTime (fun p : ℕ × (Bool × ℕ) => p.1) encIn encUnary :=
    ComputableInPolyTime.fst _ _
  have hb : ComputableInPolyTime (fun p : ℕ × (Bool × ℕ) => p.2.1) encIn encBool :=
    (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _)
  have hi : ComputableInPolyTime (fun p : ℕ × (Bool × ℕ) => p.2.2) encIn encUnary :=
    (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _)
  have hvs := (computableInPolyTime_fbVarsAt v₀).comp (hq.prod hi)
  have hguard := TQBF.computableInPolyTime_tokens.comp
    ((computableInPolyTime_fbValidExt v₀ zeroVal m nf SRel).comp (hq.prod hi))
  have hmapEx : ComputableInPolyTime
      (fun p : ℕ × (Bool × ℕ) => (fbVarsAt v₀ p.1 p.2.2).map (QBF.Kind.ex, ·))
      encIn (encList TQBF.encToken) :=
    ComputableInPolyTime.mapWith
      ((ComputableInPolyTime.const (encOut := TQBF.encKind) QBF.Kind.ex).prod
        (ComputableInPolyTime.snd encBool encNat))
      (ComputableInPolyTime.const false) hvs
  have hmapAll : ComputableInPolyTime
      (fun p : ℕ × (Bool × ℕ) => (fbVarsAt v₀ p.1 p.2.2).map (QBF.Kind.all, ·))
      encIn (encList TQBF.encToken) :=
    ComputableInPolyTime.mapWith
      ((ComputableInPolyTime.const (encOut := TQBF.encKind) QBF.Kind.all).prod
        (ComputableInPolyTime.snd encBool encNat))
      (ComputableInPolyTime.const false) hvs
  have hEx := (ComputableInPolyTime.listAppend _).comp
    (((ComputableInPolyTime.listAppend _).comp
      (hmapEx.prod (ComputableInPolyTime.const [(.and, 0)]))).prod hguard)
  have hAll := (ComputableInPolyTime.listAppend _).comp
    (((ComputableInPolyTime.listAppend _).comp
      (hmapAll.prod (ComputableInPolyTime.const [(.or, 0), (.not, 0)]))).prod hguard)
  exact polyTime_congr_pspace (hb.ite hEx hAll) fun p => by
    rcases p with ⟨q, b, i⟩; cases b <;> simp [fbStepPrefixTokens]

private theorem computableInPolyTime_fbReductAtomTokens {L₀ L : Language.{0, 0}}
    (v₀ : Vocabulary L₀) (v : Vocabulary L) (zeroVal : Fin v₀.count → Bool)
    (goodTypes : ∀ idx : Fin v.count, List (AtomicType v₀ (v.symbol idx).1))
    (idx : Fin v.count) :
    ComputableInPolyTime
      (fun p : ℕ × PEFToken => (fbReductAtom v₀ v zeroVal goodTypes p.1 idx p.2.2.2).tokens)
      (encPair encNat encPEFToken) (encList TQBF.encToken) := by
  have h1 : ComputableInPolyTime
      (fun p : ℕ × List ℕ => fbReductAtom v₀ v zeroVal goodTypes p.1 idx p.2)
      (encPair encNat (encList encNat)) encQBF :=
    polyTime_congr_pspace
      (computableInPolyTime_qbfDisj
        (ComputableInPolyTime.mapConst (goodTypes idx) fun τ _ =>
          computableInPolyTime_fbMatchType v₀ zeroVal τ))
      fun _ => rfl
  have hproj : ComputableInPolyTime (fun p : ℕ × PEFToken => (p.1, p.2.2.2))
      (encPair encNat encPEFToken) (encPair encNat (encList encNat)) :=
    (ComputableInPolyTime.fst encNat encPEFToken).prod
      ((ComputableInPolyTime.snd encNat (encList encNat)).comp
        ((ComputableInPolyTime.snd encPEFKind (encPair encNat (encList encNat))).comp
          (ComputableInPolyTime.snd encNat encPEFToken)))
  exact polyTime_congr_pspace
    (TQBF.computableInPolyTime_tokens.comp (h1.comp hproj)) fun _ => rfl

private theorem computableInPolyTime_fbMatrixToken {L₀ L : Language.{0, 0}}
    (v₀ : Vocabulary L₀) (v : Vocabulary L) (zeroVal : Fin v₀.count → Bool)
    (goodTypes : ∀ idx : Fin v.count, List (AtomicType v₀ (v.symbol idx).1)) :
    ComputableInPolyTime
      (fun p : ℕ × PEFToken => fbMatrixToken v₀ v zeroVal goodTypes p.1 p.2)
      (encPair encNat encPEFToken) (encList TQBF.encToken) := by
  set encIn := encPair encNat encPEFToken
  have htok : ComputableInPolyTime (fun p : ℕ × PEFToken => p.2) encIn encPEFToken :=
    ComputableInPolyTime.snd _ _
  have hkind : ComputableInPolyTime (fun p : ℕ × PEFToken => p.2.1) encIn encPEFKind :=
    (ComputableInPolyTime.fst _ _).comp htok
  have hpay : ComputableInPolyTime (fun p : ℕ × PEFToken => p.2.2.1) encIn encNat :=
    (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.snd _ _).comp htok)
  have hrel : ComputableInPolyTime
      (fun p : ℕ × PEFToken =>
        if h : p.2.2.1 < v.count then
          (fbReductAtom v₀ v zeroVal goodTypes p.1 ⟨p.2.2.1, h⟩ p.2.2.2).tokens
        else [(.bot, 0)])
      encIn (encList TQBF.encToken) := by
    have haux : ∀ (k : ℕ) (hk : k ≤ v.count),
        ComputableInPolyTime
          (fun p : ℕ × PEFToken =>
            if h : p.2.2.1 < k then
              (fbReductAtom v₀ v zeroVal goodTypes p.1 ⟨p.2.2.1, lt_of_lt_of_le h hk⟩
                p.2.2.2).tokens
            else [(.bot, 0)])
          encIn (encList TQBF.encToken) := by
      intro k
      induction k with
      | zero =>
        intro _
        exact polyTime_congr_pspace (ComputableInPolyTime.const [(.bot, 0)]) fun _ => by simp
      | succ k ih =>
        intro hk
        have hprev := ih (Nat.le_of_succ_le hk)
        have hcur := computableInPolyTime_fbReductAtomTokens v₀ v zeroVal goodTypes ⟨k, hk⟩
        have heq := ComputableInPolyTime.decide_eq' hpay (ComputableInPolyTime.const k)
        exact polyTime_congr_pspace (heq.ite hcur hprev) fun p => by
          by_cases htk : p.2.2.1 = k
          · simp only [htk, decide_true, ↓reduceIte, Nat.lt_succ_self, ↓reduceDIte]
          · by_cases hlt : p.2.2.1 < k
            · simp only [htk, decide_false, Bool.false_eq_true, ↓reduceIte, hlt,
                Nat.lt_succ_of_lt hlt, ↓reduceDIte]
            · have hnot : ¬ p.2.2.1 < k + 1 := by omega
              simp only [htk, decide_false, Bool.false_eq_true, ↓reduceIte, hlt, hnot, ↓reduceDIte]
    exact haux v.count le_rfl
  have hcRel := ComputableInPolyTime.decide_eq' hkind (ComputableInPolyTime.const PEFKind.rel)
  have hcAnd := ComputableInPolyTime.decide_eq' hkind (ComputableInPolyTime.const PEFKind.and)
  have hcOr := ComputableInPolyTime.decide_eq' hkind (ComputableInPolyTime.const PEFKind.or)
  exact polyTime_congr_pspace
    (hcRel.ite hrel
      (hcAnd.ite (ComputableInPolyTime.const [(.and, 0)])
        (hcOr.ite (ComputableInPolyTime.const [(.or, 0)])
          (ComputableInPolyTime.const [(.bot, 0)]))))
    fun p => by rcases p with ⟨q, k, pay, args⟩; cases k <;> rfl

private theorem computableInPolyTime_fbTranslate {L₀ L : Language.{0, 0}}
    (v₀ : Vocabulary L₀) (v : Vocabulary L)
    (zeroVal : Fin v₀.count → Bool) (m : ℕ) (nf : Fin m → ℕ)
    (SRel : ∀ f : Fin m, ∀ idx : Fin v₀.count, (Fin (v₀.symbol idx).1 → Fin (nf f)) → Bool)
    (goodTypes : ∀ idx : Fin v.count, List (AtomicType v₀ (v.symbol idx).1)) :
    ComputableInPolyTime (fbTranslate v₀ v zeroVal m nf SRel goodTypes)
      (encPEFSentence v) encQBF := by
  have hprenex := computableInPolyTime_prenex v
  have hqs : ComputableInPolyTime (fun s : PEFSentence L => (prenexKinds s).map qkindToBool)
      (encPEFSentence v) (encList encBool) :=
    (ComputableInPolyTime.fst _ _).comp hprenex
  have hmatToks : ComputableInPolyTime (fun s : PEFSentence L => (prenexMatrix s).tokens v)
      (encPEFSentence v) (encList encPEFToken) :=
    (ComputableInPolyTime.snd _ _).comp hprenex
  have hqLenU : ComputableInPolyTime
      (fun s : PEFSentence L => ((prenexKinds s).map qkindToBool).length)
      (encPEFSentence v) encUnary :=
    (ComputableInPolyTime.length_list encBool).comp hqs
  have hqLenB : ComputableInPolyTime
      (fun s : PEFSentence L => ((prenexKinds s).map qkindToBool).length)
      (encPEFSentence v) encNat :=
    ComputableInPolyTime.unary_to_binary.comp hqLenU
  have hprefToks : ComputableInPolyTime
      (fun s : PEFSentence L =>
        (((prenexKinds s).map qkindToBool).zipIdx).flatMap
          (fbStepPrefixTokens v₀ zeroVal m nf SRel ((prenexKinds s).map qkindToBool).length))
      (encPEFSentence v) (encList TQBF.encToken) :=
    ComputableInPolyTime.flatMapWith
      (computableInPolyTime_fbStepPrefix v₀ zeroVal m nf SRel) hqLenU
      ((ComputableInPolyTime.zipIdx encBool).comp hqs)
  have hmatQToks : ComputableInPolyTime
      (fun s : PEFSentence L =>
        ((prenexMatrix s).tokens v).flatMap
          (fbMatrixToken v₀ v zeroVal goodTypes ((prenexKinds s).map qkindToBool).length))
      (encPEFSentence v) (encList TQBF.encToken) :=
    ComputableInPolyTime.flatMapWith
      (computableInPolyTime_fbMatrixToken v₀ v zeroVal goodTypes) hqLenB hmatToks
  refine TQBF.computableInPolyTime_of_tokens
    (ComputableInPolyTime.listAppend _ |>.comp (hprefToks.prod hmatQToks)) fun s => ?_
  dsimp only [fbTranslate, Function.comp_def]
  rw [tokens_fbWrapPrefix, tokens_fbMatrixQBF v₀ v zeroVal goodTypes _ (prenexMatrix_isQF s)]

/-- **Proposition `prop:in-Pspace`** (`main.tex:185-192`, Rydval 2023 Prop. 7(2)):
If `M` is a nonempty finitely bounded ultrahomogeneous relational `L₀`-structure over a finite
vocabulary `v₀`, and `L` (over finite vocabulary `v`) is a first-order reduct of `(M, L₀)`, then
`MC(M, L) ∈ PSPACE`. -/
theorem mem_PSPACE_MC_of_isFOReduct_finitelyBounded_homogeneous
    {L₀ L : Language.{0, 0}} [L₀.IsRelational]
    (v₀ : Vocabulary L₀) (v : Vocabulary L)
    {M : Type*} [Nonempty M] {S₀ : L₀.Structure M} [L.Structure M]
    (hred : IsFOReduct L₀ L M S₀) (hfb : @IsFinitelyBounded L₀ M S₀)
    (hhom : @Language.IsUltrahomogeneous L₀ M S₀) :
    MC L M ∈ PSPACE (encPEFSentence v) := by
  classical
  let _ := S₀
  obtain ⟨m, nf, Sf, hfbSpec⟩ := hfb
  let zeroVal : Fin v₀.count → Bool := fun idx =>
    if h0 : (v₀.symbol idx).1 = 0 then
      decide (Structure.RelMap (M := M) (v₀.symbol idx).2 (fun p => Fin.elim0 (h0 ▸ p)))
    else false
  have hzero : ∀ idx : Fin v₀.count, (h0 : (v₀.symbol idx).1 = 0) →
      (zeroVal idx = true ↔
        Structure.RelMap (M := M) (v₀.symbol idx).2 (fun p => Fin.elim0 (h0 ▸ p))) := by
    intro idx h0; simp [zeroVal, h0]
  let SRel : ∀ f : Fin m, ∀ idx : Fin v₀.count, (Fin (v₀.symbol idx).1 → Fin (nf f)) → Bool :=
    fun f idx t => decide (@Structure.RelMap L₀ _ (Sf f) _ (v₀.symbol idx).2 t)
  have hSRel : ∀ f idx t,
      SRel f idx t = true ↔ @Structure.RelMap L₀ _ (Sf f) _ (v₀.symbol idx).2 t :=
    fun f idx t => by simp [SRel]
  let goodTypes : ∀ idx : Fin v.count, List (AtomicType v₀ (v.symbol idx).1) := fun idx =>
    (Finset.univ.filter fun τ : AtomicType v₀ (v.symbol idx).1 =>
      ∃ x : Fin (v.symbol idx).1 → M, atomicTypeOf v₀ x = τ ∧ Structure.RelMap (v.symbol idx).2 x
    ).toList
  have hgood : ∀ (idx : Fin v.count) (x : Fin (v.symbol idx).1 → M),
      atomicTypeOf v₀ x ∈ goodTypes idx ↔ Structure.RelMap (v.symbol idx).2 x := by
    intro idx x
    simp only [goodTypes, Finset.mem_toList, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨y, hxy, hy⟩
      obtain ⟨g, hg⟩ := exists_equiv_of_atomicTypeOf_eq v₀ hhom hxy
      obtain ⟨φ, hφ⟩ := hred (v.symbol idx).2
      have hfun : ⇑g ∘ y = x := funext hg
      rw [hφ, ← hfun]
      exact (StrongHomClass.realize_formula g φ).mpr ((hφ y).mp hy)
    · intro hx; exact ⟨x, rfl, hx⟩
  refine PolyTimeReducible.mem_PSPACE (encB := encQBF) (B := TQBF) ?_ TQBF_mem_PSPACE
  refine ⟨fbTranslate v₀ v zeroVal m nf SRel goodTypes,
    computableInPolyTime_fbTranslate v₀ v zeroVal m nf SRel goodTypes, ?_⟩
  intro s
  set qs := (prenexKinds s).map qkindToBool
  set q := qs.length
  -- 1. Prove `fbTranslate` is closed
  have hmatFV : ∀ z ∈ (fbMatrixQBF v₀ v zeroVal goodTypes q (prenexMatrix s)).freeVars,
      ∃ j < q, z ∈ fbVarsAt v₀ q j := by
    have haux : ∀ {φ : PEFFormula L}, φ.IsQF → (∀ y ∈ φ.freeVars, y < q) →
        ∀ z ∈ (fbMatrixQBF v₀ v zeroVal goodTypes q φ).freeVars,
          ∃ j < q, z ∈ fbVarsAt v₀ q j := by
      intro φ hqf hlt z hz
      induction φ with
      | rel r args =>
        dsimp only [fbMatrixQBF, fbReductAtom] at hz
        rw [mem_freeVars_qbfDisj] at hz
        obtain ⟨ψ, hψ, hz⟩ := hz
        rw [List.mem_map] at hψ; obtain ⟨τ, _, rfl⟩ := hψ
        simp only [fbMatchType, QBF.freeVars_and, Finset.mem_union] at hz
        have harglt : ∀ u < (v.symbol ⟨v.index ⟨_, r⟩, v.index_lt ⟨_, r⟩⟩).1,
            (List.ofFn args).getD u 0 < q := by
          intro u hu
          have hlen : u < (List.ofFn args).length := by
            rw [List.length_ofFn]
            exact lt_of_lt_of_eq hu (congrArg Sigma.fst (v.symbol.apply_symm_apply ⟨_, r⟩))
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlen, Option.getD_some,
            List.getElem_ofFn]
          exact hlt _ (by simp)
        rcases hz with heqP | hrelP
        · rw [QBF.mem_freeVars_conj] at heqP
          obtain ⟨χ, hχ, hz⟩ := heqP
          rw [List.mem_flatMap] at hχ; obtain ⟨i, _, hχ⟩ := hχ
          rw [List.mem_map] at hχ; obtain ⟨j, _, rfl⟩ := hχ
          rw [QBF.freeVars_iff, Finset.mem_union] at hz
          rcases hz with hz | hz
          · exact freeVars_fbEqAtom_subset v₀ (harglt i.1 i.2) (harglt j.1 j.2) z hz
          · split_ifs at hz <;> simp at hz
        · rw [QBF.mem_freeVars_conj] at hrelP
          obtain ⟨χ, hχ, hz⟩ := hrelP
          rw [List.mem_flatMap] at hχ; obtain ⟨idx₀, _, hχ⟩ := hχ
          rw [List.mem_map] at hχ; obtain ⟨t, _, rfl⟩ := hχ
          rw [QBF.freeVars_iff, Finset.mem_union] at hz
          rcases hz with hz | hz
          · refine freeVars_fbRelAtom_subset v₀ zeroVal (by simp) (fun x hx => ?_) z hz
            rw [List.mem_ofFn] at hx; obtain ⟨p, rfl⟩ := hx
            exact harglt (t p).1 (t p).2
          · split_ifs at hz <;> simp at hz
      | and φ₁ φ₂ ih₁ ih₂ =>
        simp only [fbMatrixQBF, QBF.freeVars_and, Finset.mem_union] at hz
        rcases hz with hz | hz
        · exact ih₁ hqf.1 (fun y hy => hlt y (Finset.mem_union_left _ hy)) hz
        · exact ih₂ hqf.2 (fun y hy => hlt y (Finset.mem_union_right _ hy)) hz
      | or φ₁ φ₂ ih₁ ih₂ =>
        simp only [fbMatrixQBF, QBF.freeVars_or, Finset.mem_union] at hz
        rcases hz with hz | hz
        · exact ih₁ hqf.1 (fun y hy => hlt y (Finset.mem_union_left _ hy)) hz
        · exact ih₂ hqf.2 (fun y hy => hlt y (Finset.mem_union_right _ hy)) hz
      | all _ _ => exact False.elim hqf
      | ex _ _ => exact False.elim hqf
    exact haux (prenexMatrix_isQF s) (fun y hy => by
      simpa [q, qs] using prenexMatrix_freeVars_lt s y hy)
  have hwrapFV : ∀ (rem i : ℕ) (h : i + rem = q) (z : ℕ),
      z ∈ (fbWrapPrefix v₀ zeroVal m nf SRel q (qs.zipIdx.drop i)
        (fbMatrixQBF v₀ v zeroVal goodTypes q (prenexMatrix s))).freeVars →
      ∃ j < i, z ∈ fbVarsAt v₀ q j := by
    intro rem
    induction rem with
    | zero =>
      intro i hi z hz
      have hiq : i = q := by omega
      subst hiq
      have hdrop : qs.zipIdx.drop q = [] := by simp [q]
      rw [hdrop] at hz
      exact hmatFV z hz
    | succ rem ih =>
      intro i hi z hz
      have hilt : i < qs.length := by omega
      have hdrop : qs.zipIdx.drop i = (qs[i], i) :: qs.zipIdx.drop (i + 1) := by
        rw [List.drop_eq_getElem_cons (by simp [hilt])]; simp
      rw [hdrop] at hz
      have hz' : (z ∈ (fbValidExt v₀ zeroVal m nf SRel q i).freeVars ∨
          z ∈ (fbWrapPrefix v₀ zeroVal m nf SRel q (qs.zipIdx.drop (i + 1))
            (fbMatrixQBF v₀ v zeroVal goodTypes q (prenexMatrix s))).freeVars) ∧
          z ∉ fbVarsAt v₀ q i := by
        cases hqsi : qs[i]
        · rw [hqsi] at hz
          change z ∈ (QBF.alls (fbVarsAt v₀ q i)
            (QBF.imp (fbValidExt v₀ zeroVal m nf SRel q i)
              (fbWrapPrefix v₀ zeroVal m nf SRel q (qs.zipIdx.drop (i + 1))
                (fbMatrixQBF v₀ v zeroVal goodTypes q (prenexMatrix s))))).freeVars at hz
          simpa [QBF.freeVars_alls, QBF.freeVars_imp] using hz
        · rw [hqsi] at hz
          change z ∈ (QBF.exs (fbVarsAt v₀ q i)
            (QBF.and (fbValidExt v₀ zeroVal m nf SRel q i)
              (fbWrapPrefix v₀ zeroVal m nf SRel q (qs.zipIdx.drop (i + 1))
                (fbMatrixQBF v₀ v zeroVal goodTypes q (prenexMatrix s))))).freeVars at hz
          simpa [QBF.freeVars_exs, QBF.freeVars_and] using hz
      rcases hz'.1 with h1 | h2
      · obtain ⟨j, hj, hmem⟩ := freeVars_fbValidExt_subset v₀ zeroVal m nf SRel z h1
        have hne : j ≠ i := fun he => hz'.2 (he ▸ hmem)
        exact ⟨j, by omega, hmem⟩
      · obtain ⟨j, hj, hmem⟩ := ih (i + 1) (by omega) z h2
        have hne : j ≠ i := fun he => hz'.2 (he ▸ hmem)
        exact ⟨j, by omega, hmem⟩
  have hcl : (fbTranslate v₀ v zeroVal m nf SRel goodTypes s).Closed := by
    rw [QBF.Closed, Finset.eq_empty_iff_forall_notMem]
    intro z hz
    obtain ⟨j, hj, _⟩ := hwrapFV q 0 (Nat.zero_add q) z (by simpa [fbTranslate, qs, q] using hz)
    omega
  rw [mem_TQBF_iff_of_closed hcl (fun _ => false)]
  -- 2. Backward induction matching `fbWrapPrefix` with `applyPrefix (prenexPrefix s) ...`
  have hdisj : ∀ {i : ℕ} (hiq : i < q) {j : ℕ} (hji : j < i) (z : ℕ),
      z ∈ fbVarsAt v₀ q j → z ∉ fbVarsAt v₀ q i := by
    intro i hiq j hji z hzj hzi
    rw [mem_fbVarsAt] at hzj hzi
    rcases hzj with ⟨u₁, hu₁, rfl⟩ | ⟨idx₁, h01, xs₁, hxs₁, rfl⟩
    · rcases hzi with ⟨u₂, hu₂, heq⟩ | ⟨idx₂, _, xs₂, _, heq⟩
      · have ⟨_, hji'⟩ := fbEqVar_inj (by omega) (by omega) heq
        omega
      · exact fbEqVar_ne_fbRelVar _ _ _ _ _ _ _ heq
    · rcases hzi with ⟨u₂, _, heq⟩ | ⟨idx₂, h02, xs₂, hxs₂, heq⟩
      · exact fbEqVar_ne_fbRelVar _ _ _ _ _ _ _ heq.symm
      · obtain ⟨hl₁, hle₁, hj_in⟩ := mem_tuplesWithMax.mp hxs₁
        obtain ⟨hl₂, hle₂, hi_in⟩ := mem_tuplesWithMax.mp hxs₂
        have ⟨hidx, hxs_eq⟩ := fbRelVar_inj (arity_le_maxArity v₀ idx₁) (arity_le_maxArity v₀ idx₂)
          hl₁ hl₂ (fun x hx => by have := hle₁ x hx; omega)
          (fun x hx => by have := hle₂ x hx; omega) heq
        have hidxF : idx₁ = idx₂ := Fin.ext hidx
        subst hidxF
        have hxs := hxs_eq rfl
        subst hxs
        have := hle₁ i hi_in
        omega
  have hMatchPres : ∀ {i : ℕ} (hiq : i < q) {σ τ : ℕ → Bool} {a : Fin i → M},
      (∀ z ∉ fbVarsAt v₀ q i, τ z = σ z) →
      MatchesPrefix v₀ zeroVal q i σ a → MatchesPrefix v₀ zeroVal q i τ a := by
    intro i hiq σ τ a hagree hm
    refine ⟨fun u w => ?_, fun idx t => ?_⟩
    · have heq := QBF.eval_congr (φ := fbEqAtom q u.1 w.1) (σ := τ) (τ := σ) fun z hz => by
        obtain ⟨j, hj, hzj⟩ := freeVars_fbEqAtom_subset v₀ u.2 w.2 z hz
        exact hagree z (hdisj hiq hj z hzj)
      rw [heq]; exact hm.1 u w
    · have heq := QBF.eval_congr (φ := fbRelAtom v₀ zeroVal q idx (List.ofFn fun p => (t p).1))
          (σ := τ) (τ := σ) fun z hz => by
        obtain ⟨j, hj, hzj⟩ := freeVars_fbRelAtom_subset v₀ zeroVal (by simp)
          (fun x hx => by rw [List.mem_ofFn] at hx; obtain ⟨p, rfl⟩ := hx; exact (t p).2) z hz
        exact hagree z (hdisj hiq hj z hzj)
      rw [heq]; exact hm.2 idx t
  have hexistsTau : ∀ {i : ℕ} (hiq : i < q) (σ : ℕ → Bool) (a : Fin i → M) (x : M),
      MatchesPrefix v₀ zeroVal q i σ a →
      ∃ τ : ℕ → Bool, (∀ z ∉ fbVarsAt v₀ q i, τ z = σ z) ∧
        MatchesPrefix v₀ zeroVal q (i + 1) τ (Fin.snoc a x) := by
    intro i hiq σ a x hm
    let τ : ℕ → Bool := fun z =>
      if h1 : ∃ j < i, z = fbEqVar q j i then
        decide (a ⟨Classical.choose h1, (Classical.choose_spec h1).1⟩ = x)
      else if h2 : ∃ (idx : Fin v₀.count) (_ : (v₀.symbol idx).1 ≠ 0)
          (xs : List ℕ) (_ : xs ∈ tuplesWithMax i (v₀.symbol idx).1),
          z = fbRelVar (maxArity v₀) q idx.1 (v₀.symbol idx).1 xs then
        let idx := Classical.choose h2
        let h2a := Classical.choose_spec h2
        let xs := Classical.choose h2a.2
        let h2b := Classical.choose_spec h2a.2
        have hmem := mem_tuplesWithMax.mp h2b.1
        decide (Structure.RelMap (v₀.symbol idx).2 fun p =>
          (Fin.snoc a x : Fin (i + 1) → M) ⟨xs[p.1]'(by rw [hmem.1]; exact p.2),
            Nat.lt_succ_of_le (hmem.2.1 _ (List.getElem_mem _))⟩)
      else σ z
    have hagree : ∀ z ∉ fbVarsAt v₀ q i, τ z = σ z := by
      intro z hz
      dsimp only [τ]
      rw [dite_eq_right, dite_eq_right]
      · rintro ⟨idx, h0, xs, hxs, rfl⟩
        exact hz ((mem_fbVarsAt v₀).mpr (Or.inr ⟨idx, h0, xs, hxs, rfl⟩))
      · rintro ⟨j, hj, rfl⟩
        exact hz ((mem_fbVarsAt v₀).mpr (Or.inl ⟨j, hj, rfl⟩))
    have hτeq : ∀ j : Fin i, τ (fbEqVar q j.1 i) = true ↔ a j = x := by
      intro j
      dsimp only [τ]
      have h1 : ∃ j' < i, fbEqVar q j.1 i = fbEqVar q j' i := ⟨j.1, j.2, rfl⟩
      rw [dite_eq_left h1, decide_eq_true_eq]
      have hspec := Classical.choose_spec h1
      have hjeq := (fbEqVar_inj (by omega) (by omega) hspec.2).1
      have hfin : (⟨Classical.choose h1, hspec.1⟩ : Fin i) = j := Fin.ext hjeq.symm
      rw [hfin]
    have hτrel : ∀ (idx : Fin v₀.count) (h0 : (v₀.symbol idx).1 ≠ 0)
        (t : Fin (v₀.symbol idx).1 → Fin (i + 1)),
        (∃ p, (t p).1 = i) →
        (τ (fbRelVar (maxArity v₀) q idx.1 (v₀.symbol idx).1 (List.ofFn fun p => (t p).1)) = true ↔
          Structure.RelMap (v₀.symbol idx).2 (Fin.snoc a x ∘ t)) := by
      intro idx h0 t ⟨p₀, hp₀⟩
      set xs := List.ofFn fun p => (t p).1
      have hxsMem : xs ∈ tuplesWithMax i (v₀.symbol idx).1 :=
        mem_tuplesWithMax.mpr ⟨by simp [xs], fun y hy => by
          rw [List.mem_ofFn] at hy; obtain ⟨p, rfl⟩ := hy; have := (t p).2; omega,
          by rw [List.mem_ofFn]; exact ⟨p₀, hp₀⟩⟩
      dsimp only [τ]
      have hnot1 : ¬ ∃ j < i, fbRelVar (maxArity v₀) q idx.1 (v₀.symbol idx).1 xs = fbEqVar q j i :=
        by rintro ⟨j, _, heq⟩; exact fbEqVar_ne_fbRelVar _ _ _ _ _ _ _ heq.symm
      have h2 : ∃ (idx' : Fin v₀.count) (_ : (v₀.symbol idx').1 ≠ 0)
          (xs' : List ℕ) (_ : xs' ∈ tuplesWithMax i (v₀.symbol idx').1),
          fbRelVar (maxArity v₀) q idx.1 (v₀.symbol idx).1 xs =
            fbRelVar (maxArity v₀) q idx'.1 (v₀.symbol idx').1 xs' :=
        ⟨idx, h0, xs, hxsMem, rfl⟩
      rw [dite_eq_right hnot1, dite_eq_left h2, decide_eq_true_eq]
      set idx' := Classical.choose h2
      have h2a := Classical.choose_spec h2
      set xs' := Classical.choose h2a.2
      have h2b := Classical.choose_spec h2a.2
      obtain ⟨hl', hle', _⟩ := mem_tuplesWithMax.mp h2b.1
      have ⟨hidx_eq, hxs_eq⟩ := fbRelVar_inj (arity_le_maxArity v₀ idx) (arity_le_maxArity v₀ idx')
        (by simp [xs]) hl'
        (fun y hy => by rw [List.mem_ofFn] at hy; obtain ⟨p, rfl⟩ := hy; have := (t p).2; omega)
        (fun y hy => by have := hle' y hy; omega) h2b.2
      have hidxF : idx = idx' := Fin.ext hidx_eq
      have hcast : ∀ (idx₂ : Fin v₀.count) (hi₂ : idx = idx₂) (xs₂ : List ℕ)
          (hl₂ : xs₂.length = (v₀.symbol idx₂).1) (hle₂ : ∀ y ∈ xs₂, y ≤ i)
          (hxs₂ : (v₀.symbol idx).1 = (v₀.symbol idx₂).1 → xs = xs₂),
          Structure.RelMap (v₀.symbol idx₂).2 (fun p =>
            (Fin.snoc a x : Fin (i + 1) → M)
              ⟨xs₂[p.1]'(by omega), Nat.lt_succ_of_le (hle₂ _ (List.getElem_mem _))⟩) ↔
          Structure.RelMap (v₀.symbol idx).2 (Fin.snoc a x ∘ t) := by
        rintro _ rfl xs₂ hl₂ hle₂ hxs₂
        have heqxs := hxs₂ rfl
        subst heqxs
        have hfun : (fun p => (Fin.snoc a x : Fin (i + 1) → M)
            ⟨xs[p.1]'(by omega), Nat.lt_succ_of_le (hle₂ _ (List.getElem_mem _))⟩) =
            Fin.snoc a x ∘ t := by
          funext p; congr 1; ext; simp [xs]
        rw [hfun]
      exact hcast idx' hidxF xs' hl' hle' hxs_eq
    have hmτ := hMatchPres hiq hagree hm
    refine ⟨τ, hagree, ?_, ?_⟩
    · intro u w
      refine Fin.lastCases ?_ (fun u' => ?_) u
      · refine Fin.lastCases ?_ (fun w' => ?_) w
        · simp [Fin.snoc_last]
        · simp only [Fin.snoc_last, Fin.snoc_castSucc, Fin.val_last, Fin.val_castSucc]
          rw [fbEqAtom_of_gt w'.2, QBF.eval_var]
          exact (hτeq w').trans eq_comm
      · refine Fin.lastCases ?_ (fun w' => ?_) w
        · simp only [Fin.snoc_last, Fin.snoc_castSucc, Fin.val_last, Fin.val_castSucc]
          rw [fbEqAtom_of_lt u'.2, QBF.eval_var]
          exact hτeq u'
        · simpa [Fin.snoc_castSucc] using hmτ.1 u' w'
    · intro idx t
      by_cases h0 : (v₀.symbol idx).1 = 0
      · rw [fbRelAtom_of_arity_zero v₀ zeroVal q h0]
        have hfun : Fin.snoc a x ∘ t = fun p => Fin.elim0 (h0 ▸ p) := by
          funext p; exact Fin.elim0 (h0 ▸ p)
        rw [hfun]
        cases hz : zeroVal idx <;> simp [← hzero idx h0, hz]
      · by_cases hhit : ∃ p, (t p).1 = i
        · rw [fbRelAtom_of_arity_pos v₀ zeroVal q h0, QBF.eval_var]
          exact hτrel idx h0 t hhit
        · let t' : Fin (v₀.symbol idx).1 → Fin i := fun p =>
            ⟨(t p).1, by have := (t p).2; have : (t p).1 ≠ i := fun h => hhit ⟨p, h⟩; omega⟩
          have hfun : Fin.snoc a x ∘ t = a ∘ t' := by
            funext p
            dsimp only [Function.comp_def]
            have htp : t p = Fin.castSucc (t' p) := Fin.ext rfl
            conv_lhs => rw [htp]
            simp only [Fin.snoc_castSucc]
          rw [hfun]
          exact hmτ.2 idx t'
  have hmain : ∀ (rem i : ℕ) (h : i + rem = q) (σ : ℕ → Bool) (a : Fin i → M) (ρ : ℕ → M),
      MatchesPrefix v₀ zeroVal q i σ a →
      (∀ j : Fin i, ρ j.1 = a j) →
      ((fbWrapPrefix v₀ zeroVal m nf SRel q (qs.zipIdx.drop i)
          (fbMatrixQBF v₀ v zeroVal goodTypes q (prenexMatrix s))).eval σ = true ↔
        (applyPrefix ((prenexPrefix s).drop i) (prenexMatrix s)).Realize M ρ) := by
    intro rem
    induction rem with
    | zero =>
      intro i hi σ a ρ hmatch hρ
      have hiq : i = q := by omega
      subst hiq
      have hdrop1 : qs.zipIdx.drop q = [] := by simp [q]
      have hdrop2 : (prenexPrefix s).drop q = [] := by simp [q, qs]
      rw [hdrop1, hdrop2]
      simp only [fbWrapPrefix, List.foldr_nil, applyPrefix_nil]
      exact eval_fbMatrixQBF_iff v₀ v goodTypes hgood hmatch hρ (prenexMatrix_isQF s)
        (fun y hy => by simpa [q, qs] using prenexMatrix_freeVars_lt s y hy)
    | succ rem ih =>
      intro i hi σ a ρ hmatch hρ
      have hilt : i < (prenexKinds s).length := by simpa [q, qs] using show i < q by omega
      have hdrop1 : qs.zipIdx.drop i =
          (qs[i]'(by simpa [qs] using hilt), i) :: qs.zipIdx.drop (i + 1) := by
        rw [List.drop_eq_getElem_cons (by simp [qs, hilt])]; simp
      have hdrop2 : (prenexPrefix s).drop i =
          ((prenexKinds s)[i]'hilt, i) :: (prenexPrefix s).drop (i + 1) := by
        rw [List.drop_eq_getElem_cons (by simp [hilt])]; simp
      rw [hdrop1, hdrop2]
      have hqk : qs[i]'(by simpa [qs] using hilt) = qkindToBool ((prenexKinds s)[i]'hilt) := by
        simp [qs]
      rw [hqk]
      cases hki : (prenexKinds s)[i]'hilt with
      | all =>
        simp only [qkindToBool_all, fbWrapPrefix, List.foldr_cons, Bool.false_eq_true, ↓reduceIte,
          QBF.eval_alls_eq_true_iff, QBF.eval_imp, Bool.or_eq_true, Bool.not_eq_true',
          applyPrefix_cons_all, PEFFormula.realize_all]
        constructor
        · intro hall x
          obtain ⟨τ, hagree, hmatch'⟩ := hexistsTau (by omega) σ a x hmatch
          have hval : (fbValidExt v₀ zeroVal m nf SRel q i).eval τ = true :=
            (fbValidExt_iff_exists_ext v₀ hzero m nf Sf SRel hSRel hfbSpec hhom
              (hMatchPres (by omega) hagree hmatch)).mpr ⟨x, hmatch'⟩
          rcases hall τ hagree with hbad | hok
          · rw [hval] at hbad; exact Bool.noConfusion hbad
          · exact (ih (i + 1) (by omega) τ (Fin.snoc a x) (Function.update ρ i x) hmatch'
              (fun j => Fin.lastCases (by simp [Fin.snoc_last])
                (fun j' => by simp [Fin.snoc_castSucc, Function.update_of_ne (Nat.ne_of_lt j'.2),
                  hρ j']) j)).mp hok
        · intro hall τ hagree
          by_cases hval : (fbValidExt v₀ zeroVal m nf SRel q i).eval τ = true
          · right
            obtain ⟨x, hmatch'⟩ :=
              (fbValidExt_iff_exists_ext v₀ hzero m nf Sf SRel hSRel hfbSpec hhom
                (hMatchPres (by omega) hagree hmatch)).mp hval
            exact (ih (i + 1) (by omega) τ (Fin.snoc a x) (Function.update ρ i x) hmatch'
              (fun j => Fin.lastCases (by simp [Fin.snoc_last])
                (fun j' => by simp [Fin.snoc_castSucc, Function.update_of_ne (Nat.ne_of_lt j'.2),
                  hρ j']) j)).mpr (hall x)
          · left; exact Bool.eq_false_iff.mpr hval
      | ex =>
        simp only [qkindToBool_ex, fbWrapPrefix, List.foldr_cons, ↓reduceIte,
          QBF.eval_exs_eq_true_iff, QBF.eval_and, Bool.and_eq_true, applyPrefix_cons_ex,
          PEFFormula.realize_ex]
        constructor
        · rintro ⟨τ, hagree, hval, hok⟩
          obtain ⟨x, hmatch'⟩ :=
            (fbValidExt_iff_exists_ext v₀ hzero m nf Sf SRel hSRel hfbSpec hhom
              (hMatchPres (by omega) hagree hmatch)).mp hval
          exact ⟨x, (ih (i + 1) (by omega) τ (Fin.snoc a x) (Function.update ρ i x) hmatch'
            (fun j => Fin.lastCases (by simp [Fin.snoc_last])
              (fun j' => by simp [Fin.snoc_castSucc, Function.update_of_ne (Nat.ne_of_lt j'.2),
                hρ j']) j)).mp hok⟩
        · rintro ⟨x, hx⟩
          obtain ⟨τ, hagree, hmatch'⟩ := hexistsTau (by omega) σ a x hmatch
          have hval : (fbValidExt v₀ zeroVal m nf SRel q i).eval τ = true :=
            (fbValidExt_iff_exists_ext v₀ hzero m nf Sf SRel hSRel hfbSpec hhom
              (hMatchPres (by omega) hagree hmatch)).mpr ⟨x, hmatch'⟩
          exact ⟨τ, hagree, hval, (ih (i + 1) (by omega) τ (Fin.snoc a x) (Function.update ρ i x)
            hmatch' (fun j => Fin.lastCases (by simp [Fin.snoc_last])
              (fun j' => by simp [Fin.snoc_castSucc, Function.update_of_ne (Nat.ne_of_lt j'.2),
                hρ j']) j)).mpr hx⟩
  have hMatch0 : MatchesPrefix v₀ zeroVal q 0 (fun _ => false) (Fin.elim0 : Fin 0 → M) := by
    refine ⟨fun u => Fin.elim0 u, fun idx t => ?_⟩
    by_cases h0 : (v₀.symbol idx).1 = 0
    · rw [fbRelAtom_of_arity_zero v₀ zeroVal q h0]
      have hfun : (Fin.elim0 : Fin 0 → M) ∘ t = fun p => Fin.elim0 (h0 ▸ p) := by
        funext p; exact Fin.elim0 (h0 ▸ p)
      rw [hfun]
      cases hz : zeroVal idx <;> simp [← hzero idx h0, hz]
    · exact Fin.elim0 (t ⟨0, Nat.pos_of_ne_zero h0⟩)
  let ρ₀ : ℕ → M := fun _ => Classical.arbitrary M
  have h0 := hmain q 0 (Nat.zero_add q) (fun _ => false) Fin.elim0 ρ₀ hMatch0 (fun j => Fin.elim0 j)
  simp only [List.drop_zero] at h0
  change s.Models M ↔ (fbWrapPrefix v₀ zeroVal m nf SRel q qs.zipIdx
    (fbMatrixQBF v₀ v zeroVal goodTypes q (prenexMatrix s))).eval (fun _ => false) = true
  rw [models_prenex_iff, h0]
  exact ⟨fun h => h ρ₀,
    fun h => (PEFFormula.models_iff_realize_of_closed (closed_prenex s) ρ₀).mpr h⟩

end FinitelyBoundedHomogeneousPSpace

end Papers.arxiv_2408_13840
