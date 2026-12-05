module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ahmed Bhayat, Martin Suda, "A Higher-Order
   Vampire (Short Paper)", arXiv:2407.05208, https://arxiv.org/abs/2407.05208. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_05208.Calculus

/-!
# Formal Refutations of Examples 1 and 2 from Section 3

This module mechanizes both worked examples from Section 3 of Ahmed Bhayat and Martin Suda,
*A Higher-Order Vampire (Short Paper)* (`arXiv:2407.05208`, `main.tex:344-373`) directly as
verified `Cslib.Logic.PL.LineProof` derivations in `hoSupRules` using the nontrivial
`CalculusParams.sizeParams` selection function and term ordering, together with Henkin
unsatisfiability corollaries and formal witnesses for the minor prose discrepancies at
`main.tex:351` and `main.tex:371`.

## Main definitions

* `ex1Sig`, `ex1C`: signature and clause `x a b ≉ f b a ∨ x c d ≉ f b a` of Example 1
  (`main.tex:344-359`).
* `ex2Sig`, `ex2C1`, `ex2C2`: signature and clauses `f a ≈ c` and
  `h (y b) (y a) ≉ h (g (f b)) (g c)` of Example 2 (Example 1 of Bentkamp et al.,
  `main.tex:361-373`).

## Main results

* `example1_refutation`, `example1_unsatisfiable`: depth-1 `EqRes` refutation of Example 1
  and its Henkin unsatisfiability.
* `example1_line351_constant_body_mismatch`: formal witness that the literal constant-body
  binding `λ y z. f (x₁ a b) (x₂ a b)` printed at `main.tex:351` reduces on `c, d` to
  `f (x₁ a b) (x₂ a b)` rather than `f (x₁ c d) (x₂ c d)` (`main.tex:353`).
* `example2_refutation`, `example2_unsatisfiable`: depth-0 refutation of Example 2 using
  `EqRes`, `Imitate`, `Sup`, and `Project` (without `FluidSup`), and its Henkin
  unsatisfiability.
* `example2_imitate_c7_satisfiable`: counterexample Henkin model showing that applying
  `Imitate` (instead of `Project`) to `C₇` at `main.tex:371` yields a clause jointly
  satisfiable with `C₁ = f a ≈ c`.
-/

public section

namespace Papers.arxiv_2407_05208

open Cslib.LambdaCalculus.LocallyNameless.Stlc
open Cslib.Logic.PL

universe uM

/-! ### Shared β-Reduction Helpers -/

private theorem betaRed_lam1_app {Base TVar Const Var : Type*}
    (τ : PolyTy Base TVar) (body u : Term Base TVar Const Var) :
    Term.BetaRed (.app (.lam τ body) u) (body.substBVar 0 u) :=
  Relation.ReflTransGen.single (.beta τ body u)

private theorem betaRed_lam2_app {Base TVar Const Var : Type*}
    (τ₁ τ₂ : PolyTy Base TVar) (body u v : Term Base TVar Const Var) :
    Term.BetaRed (.app (.app (.lam τ₁ (.lam τ₂ body)) u) v)
      ((body.substBVar 1 (u.shift 1 0)).substBVar 0 v) := by
  apply Relation.ReflTransGen.head
  · exact .appL v (.beta τ₁ (.lam τ₂ body) u)
  · exact Relation.ReflTransGen.single (.beta τ₂ (body.substBVar 1 (u.shift 1 0)) v)

private theorem not_isFlexFlex_of_const_lhs {Base TVar Const Var : Type*}
    {s t : Term Base TVar Const Var} {c : Const} {args : List (PolyTy Base TVar)}
    (h : s.headTerm = .const c args) : ¬ (Literal.neg s t).IsFlexFlex := by
  intro hff
  obtain ⟨_, _, hv⟩ := Term.isVarHeaded_iff.mp (Literal.isFlexFlex_iff.mp hff).2.1
  rw [Literal.neg_lhs, h] at hv
  cases hv

private theorem not_isFlexFlex_of_const_rhs {Base TVar Const Var : Type*}
    {s t : Term Base TVar Const Var} {c : Const} {args : List (PolyTy Base TVar)}
    (h : t.headTerm = .const c args) : ¬ (Literal.neg s t).IsFlexFlex := by
  intro hff
  obtain ⟨_, _, hv⟩ := Term.isVarHeaded_iff.mp (Literal.isFlexFlex_iff.mp hff).2.2
  rw [Literal.neg_rhs, h] at hv
  cases hv

private theorem sizeParams_eligible_neg_nonFlexFlex {Base TVar Const Var : Type*}
    (n : ℕ) {C : Clause Base TVar Const Var} {s t : Term Base TVar Const Var}
    (hmem : Literal.neg s t ∈ C) (hnotff : ¬ (Literal.neg s t).IsFlexFlex)
    (σ : Term.Subst Base TVar Const Var) :
    (CalculusParams.sizeParams n).Eligible C (Literal.neg s t) σ :=
  CalculusParams.eligible_iff.mpr (Or.inl ⟨hmem, rfl, hnotff⟩)

/-! ### Example 1 (`main.tex:344-359`, depth 1) -/

/-- Base type `ι` for Example 1. -/
public inductive Ex1Base where
  | ι
  deriving DecidableEq

/-- Constants `a, b, c, d : ι` and `f : ι → ι → ι` for Example 1 (`main.tex:348`). -/
public inductive Ex1Const where
  | a
  | b
  | c
  | d
  | f
  deriving DecidableEq

/-- Signature for Example 1. -/
@[expose] public def ex1Sig : Ex1Const → PolyScheme Ex1Base
  | .a => PolyScheme.mono (.base .ι)
  | .b => PolyScheme.mono (.base .ι)
  | .c => PolyScheme.mono (.base .ι)
  | .d => PolyScheme.mono (.base .ι)
  | .f => PolyScheme.mono (.arrow (.base .ι) (.arrow (.base .ι) (.base .ι)))

/-- Variables `x, x₁, x₂` for Example 1 (`main.tex:348-358`). -/
public inductive Ex1Var where
  | x
  | x1
  | x2
  deriving DecidableEq

/-- Base polymorphic type `ι` for Example 1. -/
@[expose] public def ex1TyI : PolyTy Ex1Base Empty := tyBase .ι

/-- Binary function type `ι → ι → ι` for Example 1. -/
@[expose] public def ex1TyBin : PolyTy Ex1Base Empty :=
  .arrow ex1TyI (.arrow ex1TyI ex1TyI)

/-- Constant terms of Example 1. -/
@[expose] public def ex1A : Term Ex1Base Empty Ex1Const Ex1Var := .const .a []
/-- Constant `b` of Example 1. -/
@[expose] public def ex1B : Term Ex1Base Empty Ex1Const Ex1Var := .const .b []
/-- Constant `c` of Example 1. -/
@[expose] public def ex1Cst : Term Ex1Base Empty Ex1Const Ex1Var := .const .c []
/-- Constant `d` of Example 1. -/
@[expose] public def ex1D : Term Ex1Base Empty Ex1Const Ex1Var := .const .d []
/-- Constant `f` of Example 1. -/
@[expose] public def ex1F : Term Ex1Base Empty Ex1Const Ex1Var := .const .f []

/-- Term `f b a` in Example 1. -/
@[expose] public def ex1Fba : Term Ex1Base Empty Ex1Const Ex1Var :=
  Term.appSpine ex1F [ex1B, ex1A]

/-- Initial clause `C = x a b ≉ f b a ∨ x c d ≉ f b a` of Example 1 (`main.tex:348`). -/
@[expose] public def ex1C : Clause Ex1Base Empty Ex1Const Ex1Var :=
  [Literal.neg (Term.appSpine (.fvar .x ex1TyBin) [ex1A, ex1B]) ex1Fba,
   Literal.neg (Term.appSpine (.fvar .x ex1TyBin) [ex1Cst, ex1D]) ex1Fba]

private theorem ex1_ht_a : HasType ex1Sig [] ex1A ex1TyI := .const rfl
private theorem ex1_ht_b : HasType ex1Sig [] ex1B ex1TyI := .const rfl
private theorem ex1_ht_c : HasType ex1Sig [] ex1Cst ex1TyI := .const rfl
private theorem ex1_ht_d : HasType ex1Sig [] ex1D ex1TyI := .const rfl
private theorem ex1_ht_f : HasType ex1Sig [] ex1F ex1TyBin := .const rfl
private theorem ex1_ht_fba : HasType ex1Sig [] ex1Fba ex1TyI :=
  .app (.app ex1_ht_f ex1_ht_b) ex1_ht_a

/-- **Example 1 (`main.tex:344-359`)**: concrete depth-1 refutation of
`C = x a b ≉ f b a ∨ x c d ≉ f b a` in `hoSupRules` with `CalculusParams.sizeParams 1`. -/
theorem example1_refutation :
    ∃ ls, LineProof (hoSupRules ex1Sig (CalculusParams.sizeParams 1)) {ex1C} ls ∧
      Clause.empty ∈ ls := by
  let params := CalculusParams.sizeParams (Base := Ex1Base) (TVar := Empty)
    (Const := Ex1Const) (Var := Ex1Var) 1
  -- Imitation terms and single-variable substitutions for steps 1–3
  let tIm1 := imitateTerm [ex1TyI, ex1TyI] Ex1Const.f []
    [(Ex1Var.x1, ex1TyBin), (Ex1Var.x2, ex1TyBin)]
  let σ1 := singleSubst Ex1Var.x ex1TyBin tIm1
  have hσ1 : HasType.WellTypedSubst ex1Sig σ1 :=
    wellTypedSubst_singleSubst (hasType_imitateTerm [ex1TyI, ex1TyI] Ex1Const.f [] rfl
      [ex1TyI, ex1TyI] ex1TyI rfl [(Ex1Var.x1, ex1TyBin), (Ex1Var.x2, ex1TyBin)]
      (.cons rfl (.cons rfl .nil)))
  let tIm2 : Term Ex1Base Empty Ex1Const Ex1Var :=
    imitateTerm [ex1TyI, ex1TyI] Ex1Const.b [] []
  let σ2 := singleSubst Ex1Var.x1 ex1TyBin tIm2
  have hσ2 : HasType.WellTypedSubst ex1Sig σ2 :=
    wellTypedSubst_singleSubst
      (hasType_imitateTerm [ex1TyI, ex1TyI] Ex1Const.b [] rfl [] ex1TyI rfl [] .nil)
  let tIm3 : Term Ex1Base Empty Ex1Const Ex1Var :=
    imitateTerm [ex1TyI, ex1TyI] Ex1Const.a [] []
  let σ3 := singleSubst Ex1Var.x2 ex1TyBin tIm3
  have hσ3 : HasType.WellTypedSubst ex1Sig σ3 :=
    wellTypedSubst_singleSubst
      (hasType_imitateTerm [ex1TyI, ex1TyI] Ex1Const.a [] rfl [] ex1TyI rfl [] .nil)
  -- Intermediate clauses matching `main.tex:353-358`
  let x1ab := Term.appSpine (.fvar Ex1Var.x1 ex1TyBin) [ex1A, ex1B]
  let x2ab := Term.appSpine (.fvar Ex1Var.x2 ex1TyBin) [ex1A, ex1B]
  let x1cd := Term.appSpine (.fvar Ex1Var.x1 ex1TyBin) [ex1Cst, ex1D]
  let x2cd := Term.appSpine (.fvar Ex1Var.x2 ex1TyBin) [ex1Cst, ex1D]
  let C1_raw : Clause Ex1Base Empty Ex1Const Ex1Var :=
    [Literal.neg (.app (.app tIm1 ex1Cst) ex1D) ex1Fba,
     Literal.neg (Term.appSpine ex1F [x1ab, x2ab]) ex1Fba]
  let C1 : Clause Ex1Base Empty Ex1Const Ex1Var :=
    [Literal.neg (Term.appSpine ex1F [x1cd, x2cd]) ex1Fba,
     Literal.neg (Term.appSpine ex1F [x1ab, x2ab]) ex1Fba]
  let C2_raw : Clause Ex1Base Empty Ex1Const Ex1Var :=
    [Literal.neg (Term.appSpine ex1F [.app (.app tIm2 ex1Cst) ex1D, x2cd]) ex1Fba,
     Literal.neg x2ab ex1A]
  let C2 : Clause Ex1Base Empty Ex1Const Ex1Var :=
    [Literal.neg (Term.appSpine ex1F [ex1B, x2cd]) ex1Fba,
     Literal.neg x2ab ex1A]
  let C3_raw : Clause Ex1Base Empty Ex1Const Ex1Var :=
    [Literal.neg (Term.appSpine ex1F [ex1B, .app (.app tIm3 ex1Cst) ex1D]) ex1Fba]
  let C3 : Clause Ex1Base Empty Ex1Const Ex1Var :=
    [Literal.neg ex1Fba ex1Fba]
  -- Start derivation with hypothesis `ex1C`
  have hp0 : LineProof (hoSupRules ex1Sig params) {ex1C} [ex1C] :=
    LineProof.nil.hyp (Set.mem_singleton ex1C)
  -- Step 1a: `EqRes` on first literal of `ex1C` (depth 1) → `C1_raw`
  have hC_wt : Clause.WellTyped ex1Sig ex1C := by
    rw [Clause.wellTyped_iff]
    intro L hL
    simp only [ex1C, List.mem_cons, List.not_mem_nil, or_false] at hL
    rcases hL with rfl | rfl
    · exact Literal.wellTyped_iff.mpr
        ⟨ex1TyI, .app (.app (.fvar [] Ex1Var.x ex1TyBin) ex1_ht_a) ex1_ht_b, ex1_ht_fba⟩
    · exact Literal.wellTyped_iff.mpr
        ⟨ex1TyI, .app (.app (.fvar [] Ex1Var.x ex1TyBin) ex1_ht_c) ex1_ht_d, ex1_ht_fba⟩
  have hbeta1_ab : Term.BetaRed (.app (.app tIm1 ex1A) ex1B) (Term.appSpine ex1F [x1ab, x2ab]) := by
    have hraw := betaRed_lam2_app ex1TyI ex1TyI
      (Term.appSpine ex1F
        [Term.appSpine (.fvar Ex1Var.x1 ex1TyBin) [.bvar 1, .bvar 0],
         Term.appSpine (.fvar Ex1Var.x2 ex1TyBin) [.bvar 1, .bvar 0]]) ex1A ex1B
    simpa [tIm1, imitateTerm_pair, x1ab, x2ab, ex1F, ex1A, ex1B] using hraw
  have hbeta1_cd :
      Term.BetaRed (.app (.app tIm1 ex1Cst) ex1D) (Term.appSpine ex1F [x1cd, x2cd]) := by
    have hraw := betaRed_lam2_app ex1TyI ex1TyI
      (Term.appSpine ex1F
        [Term.appSpine (.fvar Ex1Var.x1 ex1TyBin) [.bvar 1, .bvar 0],
         Term.appSpine (.fvar Ex1Var.x2 ex1TyBin) [.bvar 1, .bvar 0]]) ex1Cst ex1D
    simpa [tIm1, imitateTerm_pair, x1cd, x2cd, ex1F, ex1Cst, ex1D] using hraw
  have hpath1 : PreunifyPath ex1Sig 1
      (ConstrainedUnifier.init (Term.appSpine (.fvar Ex1Var.x ex1TyBin) [ex1A, ex1B]) ex1Fba)
      ⟨Term.compSubst σ1 Term.idSubst, [⟨Term.appSpine ex1F [x1ab, x2ab], ex1Fba⟩]⟩ := by
    apply PreunifyPath.stepSucc (.imitateOrProject _ _ _ hσ1)
    have hmap : [⟨Term.appSpine (.fvar Ex1Var.x ex1TyBin) [ex1A, ex1B], ex1Fba⟩].map
        (EqPair.subst σ1) = [⟨.app (.app tIm1 ex1A) ex1B, ex1Fba⟩] := by
      simp [ex1A, ex1B, ex1Fba, ex1F, σ1, singleSubst_self]
    rw [hmap]
    exact PreunifyPath.stepZero (.betaRedL _ [] [] _ _ _ hbeta1_ab) (.refl _)
  have hstep1a : HOSupStep ex1Sig params ⟨[ex1C], C1_raw⟩ := by
    have helig := sizeParams_eligible_neg_nonFlexFlex 1
      (C := ex1C) (s := Term.appSpine (.fvar Ex1Var.x ex1TyBin) [ex1A, ex1B]) (t := ex1Fba)
      (List.mem_cons_self ..) (not_isFlexFlex_of_const_rhs (c := Ex1Const.f) (args := []) rfl)
      (Term.compSubst σ1 Term.idSubst)
    have hr := HOSupStep.eqRes (params := params) []
      [Literal.neg (Term.appSpine (.fvar Ex1Var.x ex1TyBin) [ex1Cst, ex1D]) ex1Fba]
      (Term.appSpine (.fvar Ex1Var.x ex1TyBin) [ex1A, ex1B]) ex1Fba 1
      ⟨Term.compSubst σ1 Term.idSubst, [⟨Term.appSpine ex1F [x1ab, x2ab], ex1Fba⟩]⟩
      hC_wt (le_refl 1) hpath1 helig
    simpa [ex1C, C1_raw, ex1Cst, ex1D, ex1Fba, ex1F, ex1B, ex1A, σ1, singleSubst_self] using hr
  have hp1a : LineProof (hoSupRules ex1Sig params) {ex1C} (C1_raw :: [ex1C]) :=
    hp0.step hstep1a (by simp)
  -- Step 1b: `BetaSimp` on first literal of `C1_raw` → `C1`
  have hC1_raw_wt : Clause.WellTyped ex1Sig C1_raw := by
    rw [Clause.wellTyped_iff]
    intro L hL
    simp only [C1_raw, List.mem_cons, List.not_mem_nil, or_false] at hL
    rcases hL with rfl | rfl
    · exact Literal.wellTyped_iff.mpr
        ⟨ex1TyI, .app (.app (hasType_imitateTerm [ex1TyI, ex1TyI] Ex1Const.f [] rfl
          [ex1TyI, ex1TyI] ex1TyI rfl [(Ex1Var.x1, ex1TyBin), (Ex1Var.x2, ex1TyBin)]
          (.cons rfl (.cons rfl .nil))) ex1_ht_c) ex1_ht_d, ex1_ht_fba⟩
    · exact Literal.wellTyped_iff.mpr
        ⟨ex1TyI, .app (.app ex1_ht_f
          (.app (.app (.fvar [] Ex1Var.x1 ex1TyBin) ex1_ht_a) ex1_ht_b))
          (.app (.app (.fvar [] Ex1Var.x2 ex1TyBin) ex1_ht_a) ex1_ht_b), ex1_ht_fba⟩
  have hstep1b : HOSupStep ex1Sig params ⟨[C1_raw], C1⟩ :=
    HOSupStep.betaSimp [] [Literal.neg (Term.appSpine ex1F [x1ab, x2ab]) ex1Fba]
      (.app (.app tIm1 ex1Cst) ex1D) (Term.appSpine ex1F [x1cd, x2cd])
      ex1Fba ex1Fba false hC1_raw_wt hbeta1_cd .refl
  have hp1 : LineProof (hoSupRules ex1Sig params) {ex1C} (C1 :: C1_raw :: [ex1C]) :=
    hp1a.step hstep1b (by simp)
  -- Step 2a: `EqRes` on second literal `f (x1 a b) (x2 a b) ≉ f b a` of `C1` (depth 1) → `C2_raw`
  have hC1_wt : Clause.WellTyped ex1Sig C1 := by
    rw [Clause.wellTyped_iff]
    intro L hL
    simp only [C1, List.mem_cons, List.not_mem_nil, or_false] at hL
    rcases hL with rfl | rfl
    · exact Literal.wellTyped_iff.mpr
        ⟨ex1TyI, .app (.app ex1_ht_f
          (.app (.app (.fvar [] Ex1Var.x1 ex1TyBin) ex1_ht_c) ex1_ht_d))
          (.app (.app (.fvar [] Ex1Var.x2 ex1TyBin) ex1_ht_c) ex1_ht_d), ex1_ht_fba⟩
    · exact Literal.wellTyped_iff.mpr
        ⟨ex1TyI, .app (.app ex1_ht_f
          (.app (.app (.fvar [] Ex1Var.x1 ex1TyBin) ex1_ht_a) ex1_ht_b))
          (.app (.app (.fvar [] Ex1Var.x2 ex1TyBin) ex1_ht_a) ex1_ht_b), ex1_ht_fba⟩
  have hbeta2_ab : Term.BetaRed (.app (.app tIm2 ex1A) ex1B) ex1B := by
    simpa [tIm2, imitateTerm_pair, ex1A, ex1B] using betaRed_lam2_app ex1TyI ex1TyI ex1B ex1A ex1B
  have hbeta2_cd : Term.BetaRed (.app (.app tIm2 ex1Cst) ex1D) ex1B := by
    simpa [tIm2, imitateTerm_pair, ex1Cst, ex1D, ex1B] using
      betaRed_lam2_app ex1TyI ex1TyI ex1B ex1Cst ex1D
  have hpath2 : PreunifyPath ex1Sig 1
      (ConstrainedUnifier.init (Term.appSpine ex1F [x1ab, x2ab]) ex1Fba)
      ⟨Term.compSubst σ2 Term.idSubst, [⟨x2ab, ex1A⟩]⟩ := by
    have hdec := PreunifyStep.decompose (sig := ex1Sig) Term.idSubst [] [] Ex1Const.f []
      [x1ab, x2ab] [ex1B, ex1A] rfl (by
        intro p hp
        simp only [List.zipWith_cons_cons, List.zipWith_nil_left, List.mem_cons,
          List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl
        · exact EqPair.wellTyped_iff.mpr
            ⟨ex1TyI, .app (.app (.fvar [] Ex1Var.x1 ex1TyBin) ex1_ht_a) ex1_ht_b, ex1_ht_b⟩
        · exact EqPair.wellTyped_iff.mpr
            ⟨ex1TyI, .app (.app (.fvar [] Ex1Var.x2 ex1TyBin) ex1_ht_a) ex1_ht_b, ex1_ht_a⟩)
    apply PreunifyPath.stepZero hdec
    simp only [List.nil_append, List.append_nil, List.zipWith_cons_cons, List.zipWith_nil_left]
    apply PreunifyPath.stepSucc (.imitateOrProject _ _ _ hσ2)
    have hmap : [⟨x1ab, ex1B⟩, ⟨x2ab, ex1A⟩].map (EqPair.subst σ2) =
        [⟨.app (.app tIm2 ex1A) ex1B, ex1B⟩, ⟨x2ab, ex1A⟩] := by
      simp [x1ab, x2ab, ex1A, ex1B, σ2, singleSubst_self, singleSubst_ne]
    rw [hmap]
    apply PreunifyPath.stepZero (.betaRedL _ [] [⟨x2ab, ex1A⟩] _ _ _ hbeta2_ab)
    exact PreunifyPath.stepZero (.delete _ [] [⟨x2ab, ex1A⟩] ex1B) (.refl _)
  have hstep2a : HOSupStep ex1Sig params ⟨[C1], C2_raw⟩ := by
    have helig := sizeParams_eligible_neg_nonFlexFlex 1
      (C := C1) (s := Term.appSpine ex1F [x1ab, x2ab]) (t := ex1Fba)
      (by simp [C1]) (not_isFlexFlex_of_const_lhs (c := Ex1Const.f) (args := []) rfl)
      (Term.compSubst σ2 Term.idSubst)
    have hr := HOSupStep.eqRes (params := params)
      [Literal.neg (Term.appSpine ex1F [x1cd, x2cd]) ex1Fba] []
      (Term.appSpine ex1F [x1ab, x2ab]) ex1Fba 1
      ⟨Term.compSubst σ2 Term.idSubst, [⟨x2ab, ex1A⟩]⟩
      hC1_wt (le_refl 1) hpath2 helig
    simpa [C1, C2_raw, x1cd, x2cd, ex1Cst, ex1D, ex1Fba, ex1F, ex1B, ex1A, σ2,
      singleSubst_self, singleSubst_ne] using hr
  have hp2a : LineProof (hoSupRules ex1Sig params) {ex1C} (C2_raw :: C1 :: C1_raw :: [ex1C]) :=
    hp1.step hstep2a (by simp)
  -- Step 2b: `BetaSimp` on first literal of `C2_raw` → `C2`
  have hC2_raw_wt : Clause.WellTyped ex1Sig C2_raw := by
    rw [Clause.wellTyped_iff]
    intro L hL
    simp only [C2_raw, List.mem_cons, List.not_mem_nil, or_false] at hL
    rcases hL with rfl | rfl
    · exact Literal.wellTyped_iff.mpr
        ⟨ex1TyI, .app (.app ex1_ht_f
          (.app (.app (hasType_imitateTerm [ex1TyI, ex1TyI] Ex1Const.b [] rfl [] ex1TyI rfl [] .nil)
            ex1_ht_c) ex1_ht_d))
          (.app (.app (.fvar [] Ex1Var.x2 ex1TyBin) ex1_ht_c) ex1_ht_d), ex1_ht_fba⟩
    · exact Literal.wellTyped_iff.mpr
        ⟨ex1TyI, .app (.app (.fvar [] Ex1Var.x2 ex1TyBin) ex1_ht_a) ex1_ht_b, ex1_ht_a⟩
  have hstep2b : HOSupStep ex1Sig params ⟨[C2_raw], C2⟩ :=
    HOSupStep.betaSimp [] [Literal.neg x2ab ex1A]
      (Term.appSpine ex1F [.app (.app tIm2 ex1Cst) ex1D, x2cd])
      (Term.appSpine ex1F [ex1B, x2cd]) ex1Fba ex1Fba false hC2_raw_wt
      (Term.betaRed_appL (Term.betaRed_appR hbeta2_cd)) .refl
  have hp2 : LineProof (hoSupRules ex1Sig params) {ex1C}
      (C2 :: C2_raw :: C1 :: C1_raw :: [ex1C]) :=
    hp2a.step hstep2b (by simp)
  -- Step 3a: `EqRes` on `x2 a b ≉ a` (depth 1) → `C3_raw`
  have hC2_wt : Clause.WellTyped ex1Sig C2 := by
    rw [Clause.wellTyped_iff]
    intro L hL
    simp only [C2, List.mem_cons, List.not_mem_nil, or_false] at hL
    rcases hL with rfl | rfl
    · exact Literal.wellTyped_iff.mpr
        ⟨ex1TyI, .app (.app ex1_ht_f ex1_ht_b)
          (.app (.app (.fvar [] Ex1Var.x2 ex1TyBin) ex1_ht_c) ex1_ht_d), ex1_ht_fba⟩
    · exact Literal.wellTyped_iff.mpr
        ⟨ex1TyI, .app (.app (.fvar [] Ex1Var.x2 ex1TyBin) ex1_ht_a) ex1_ht_b, ex1_ht_a⟩
  have hbeta3_ab : Term.BetaRed (.app (.app tIm3 ex1A) ex1B) ex1A := by
    simpa [tIm3, imitateTerm_pair, ex1A, ex1B] using betaRed_lam2_app ex1TyI ex1TyI ex1A ex1A ex1B
  have hbeta3_cd : Term.BetaRed (.app (.app tIm3 ex1Cst) ex1D) ex1A := by
    simpa [tIm3, imitateTerm_pair, ex1Cst, ex1D, ex1A] using
      betaRed_lam2_app ex1TyI ex1TyI ex1A ex1Cst ex1D
  have hpath3 : PreunifyPath ex1Sig 1 (ConstrainedUnifier.init x2ab ex1A)
      ⟨Term.compSubst σ3 Term.idSubst, []⟩ := by
    apply PreunifyPath.stepSucc (.imitateOrProject _ _ _ hσ3)
    have hmap : [⟨x2ab, ex1A⟩].map (EqPair.subst σ3) =
        [⟨.app (.app tIm3 ex1A) ex1B, ex1A⟩] := by
      simp [x2ab, ex1A, ex1B, σ3, singleSubst_self]
    rw [hmap]
    apply PreunifyPath.stepZero (.betaRedL _ [] [] _ _ _ hbeta3_ab)
    exact PreunifyPath.stepZero (.delete _ [] [] ex1A) (.refl _)
  have hstep3a : HOSupStep ex1Sig params ⟨[C2], C3_raw⟩ := by
    have helig := sizeParams_eligible_neg_nonFlexFlex 1
      (C := C2) (s := x2ab) (t := ex1A)
      (by simp [C2]) (fun hff ↦ Term.not_isVarHeaded_const Ex1Const.a []
        (Literal.isFlexFlex_iff.mp hff).2.2) (Term.compSubst σ3 Term.idSubst)
    have hr := HOSupStep.eqRes (params := params)
      [Literal.neg (Term.appSpine ex1F [ex1B, x2cd]) ex1Fba] []
      x2ab ex1A 1 ⟨Term.compSubst σ3 Term.idSubst, []⟩ hC2_wt (le_refl 1) hpath3 helig
    simpa [C2, C3_raw, x2cd, ex1Cst, ex1D, ex1Fba, ex1F, ex1B, ex1A, σ3, singleSubst_self] using hr
  have hp3a : LineProof (hoSupRules ex1Sig params) {ex1C}
      (C3_raw :: C2 :: C2_raw :: C1 :: C1_raw :: [ex1C]) :=
    hp2.step hstep3a (by simp)
  -- Step 3b: `BetaSimp` on `C3_raw` → `C3 = [f b a ≉ f b a]`
  have hC3_raw_wt : Clause.WellTyped ex1Sig C3_raw := by
    rw [Clause.wellTyped_iff]
    intro L hL
    simp only [C3_raw, List.mem_singleton] at hL
    subst hL
    exact Literal.wellTyped_iff.mpr
      ⟨ex1TyI, .app (.app ex1_ht_f ex1_ht_b)
        (.app (.app (hasType_imitateTerm [ex1TyI, ex1TyI] Ex1Const.a [] rfl [] ex1TyI rfl [] .nil)
          ex1_ht_c) ex1_ht_d), ex1_ht_fba⟩
  have hstep3b : HOSupStep ex1Sig params ⟨[C3_raw], C3⟩ :=
    HOSupStep.betaSimp [] []
      (Term.appSpine ex1F [ex1B, .app (.app tIm3 ex1Cst) ex1D]) ex1Fba
      ex1Fba ex1Fba false hC3_raw_wt (Term.betaRed_appR hbeta3_cd) .refl
  have hp3 : LineProof (hoSupRules ex1Sig params) {ex1C}
      (C3 :: C3_raw :: C2 :: C2_raw :: C1 :: C1_raw :: [ex1C]) :=
    hp3a.step hstep3b (by simp)
  -- Step 4: Final `EqRes` on `f b a ≉ f b a` (depth 0 ≤ 1) → `⊥`
  have hC3_wt : Clause.WellTyped ex1Sig C3 := by
    rw [Clause.wellTyped_iff]
    intro L hL
    simp only [C3, List.mem_singleton] at hL
    subst hL
    exact Literal.wellTyped_iff.mpr ⟨ex1TyI, ex1_ht_fba, ex1_ht_fba⟩
  have hstep4 : HOSupStep ex1Sig params ⟨[C3], Clause.empty⟩ := by
    have helig := sizeParams_eligible_neg_nonFlexFlex 1
      (C := C3) (s := ex1Fba) (t := ex1Fba) (by simp [C3])
      (not_isFlexFlex_of_const_lhs (c := Ex1Const.f) (args := []) rfl) Term.idSubst
    have hpath4 : PreunifyPath ex1Sig 0 (ConstrainedUnifier.init ex1Fba ex1Fba)
        ⟨Term.idSubst, []⟩ := .stepZero (.delete Term.idSubst [] [] ex1Fba) (.refl _)
    simpa [C3] using
      HOSupStep.eqRes (params := params) [] [] ex1Fba ex1Fba 0
        ⟨Term.idSubst, []⟩ hC3_wt (Nat.zero_le 1) hpath4 helig
  exact ⟨Clause.empty :: C3 :: C3_raw :: C2 :: C2_raw :: C1 :: C1_raw :: [ex1C],
    hp3.step hstep4 (by simp), List.mem_cons_self ..⟩

/-- **Unsatisfiability of Example 1 (`main.tex:345`)**, proved via
`calculus_refutationally_sound`. -/
theorem example1_unsatisfiable :
    Unsatisfiable.{0, 0, 0, 0, uM} ex1Sig {ex1C} := by
  obtain ⟨ls, hproof, hempty⟩ := example1_refutation
  exact calculus_refutationally_sound ⟨Empty.elim⟩ hproof hempty

/-- Witness for the minor typographical binding at `main.tex:351`: the constant-body binding
`λ y z. f (x₁ a b) (x₂ a b)` reduces on arguments `c, d` to `f (x₁ a b) (x₂ a b)` rather than
the `f (x₁ c d) (x₂ c d)` displayed in `C₁` at `main.tex:353`. -/
theorem example1_line351_constant_body_mismatch :
    let constBody : Term Ex1Base Empty Ex1Const Ex1Var :=
      Term.lamList [ex1TyI, ex1TyI]
        (Term.appSpine ex1F
          [Term.appSpine (.fvar Ex1Var.x1 ex1TyBin) [ex1A, ex1B],
           Term.appSpine (.fvar Ex1Var.x2 ex1TyBin) [ex1A, ex1B]])
    let targetAB := Term.appSpine ex1F
      [Term.appSpine (.fvar Ex1Var.x1 ex1TyBin) [ex1A, ex1B],
       Term.appSpine (.fvar Ex1Var.x2 ex1TyBin) [ex1A, ex1B]]
    let targetCD := Term.appSpine ex1F
      [Term.appSpine (.fvar Ex1Var.x1 ex1TyBin) [ex1Cst, ex1D],
       Term.appSpine (.fvar Ex1Var.x2 ex1TyBin) [ex1Cst, ex1D]]
    Term.BetaRed (.app (.app constBody ex1Cst) ex1D) targetAB ∧ targetAB ≠ targetCD := by
  refine ⟨?_, ?_⟩
  · simpa [ex1F, ex1A, ex1B, ex1Cst, ex1D] using betaRed_lam2_app ex1TyI ex1TyI
        (Term.appSpine ex1F
          [Term.appSpine (.fvar Ex1Var.x1 ex1TyBin) [ex1A, ex1B],
           Term.appSpine (.fvar Ex1Var.x2 ex1TyBin) [ex1A, ex1B]]) ex1Cst ex1D
  · intro h
    cases h

/-! ### Example 2: Example 1 of Bentkamp et al. (`main.tex:361-373`, depth 0) -/

/-- Base type `ι` for Example 2. -/
public inductive Ex2Base where
  | ι
  deriving DecidableEq

/-- Constants `a, b, c : ι`, `f, g : ι → ι`, `h : ι → ι → ι` for Example 2 (`main.tex:364`). -/
public inductive Ex2Const where
  | a
  | b
  | c
  | f
  | g
  | h
  deriving DecidableEq

/-- Signature for Example 2. -/
@[expose] public def ex2Sig : Ex2Const → PolyScheme Ex2Base
  | .a => PolyScheme.mono (.base .ι)
  | .b => PolyScheme.mono (.base .ι)
  | .c => PolyScheme.mono (.base .ι)
  | .f => PolyScheme.mono (.arrow (.base .ι) (.base .ι))
  | .g => PolyScheme.mono (.arrow (.base .ι) (.base .ι))
  | .h => PolyScheme.mono (.arrow (.base .ι) (.arrow (.base .ι) (.base .ι)))

/-- Variables `x, y, z : ι → ι` for Example 2 (`main.tex:364-371`). -/
public inductive Ex2Var where
  | x
  | y
  | z
  deriving DecidableEq

/-- Base polymorphic type `ι` for Example 2. -/
@[expose] public def ex2TyI : PolyTy Ex2Base Empty := tyBase .ι

/-- Unary function type `ι → ι` for Example 2. -/
@[expose] public def ex2TyUn : PolyTy Ex2Base Empty := .arrow ex2TyI ex2TyI

/-- Binary function type `ι → ι → ι` for Example 2. -/
@[expose] public def ex2TyBin : PolyTy Ex2Base Empty := .arrow ex2TyI (.arrow ex2TyI ex2TyI)

/-- Constant terms of Example 2. -/
@[expose] public def ex2A : Term Ex2Base Empty Ex2Const Ex2Var := .const .a []
/-- Constant `b` of Example 2. -/
@[expose] public def ex2B : Term Ex2Base Empty Ex2Const Ex2Var := .const .b []
/-- Constant `c` of Example 2. -/
@[expose] public def ex2Cst : Term Ex2Base Empty Ex2Const Ex2Var := .const .c []
/-- Constant `f` of Example 2. -/
@[expose] public def ex2F : Term Ex2Base Empty Ex2Const Ex2Var := .const .f []
/-- Constant `g` of Example 2. -/
@[expose] public def ex2G : Term Ex2Base Empty Ex2Const Ex2Var := .const .g []
/-- Constant `h` of Example 2. -/
@[expose] public def ex2H : Term Ex2Base Empty Ex2Const Ex2Var := .const .h []

/-- Clause `C₁ = f a ≈ c` of Example 2 (`main.tex:364`). -/
@[expose] public def ex2C1 : Clause Ex2Base Empty Ex2Const Ex2Var :=
  [Literal.pos (.app ex2F ex2A) ex2Cst]

/-- Clause `C₂ = h (y b) (y a) ≉ h (g (f b)) (g c)` of Example 2 (`main.tex:364`). -/
@[expose] public def ex2C2 : Clause Ex2Base Empty Ex2Const Ex2Var :=
  [Literal.neg
    (Term.appSpine ex2H [.app (.fvar .y ex2TyUn) ex2B, .app (.fvar .y ex2TyUn) ex2A])
    (Term.appSpine ex2H [.app ex2G (.app ex2F ex2B), .app ex2G ex2Cst])]

/-- Clause `C₇ = x b ≉ b ∨ c ≉ c ∨ x a ≉ a` produced by `Sup` at `main.tex:371`. -/
@[expose] public def ex2C7 : Clause Ex2Base Empty Ex2Const Ex2Var :=
  [Literal.neg (.app (.fvar .x ex2TyUn) ex2B) ex2B,
   Literal.neg ex2Cst ex2Cst,
   Literal.neg (.app (.fvar .x ex2TyUn) ex2A) ex2A]

private theorem ex2_ht_a : HasType ex2Sig [] ex2A ex2TyI := .const rfl
private theorem ex2_ht_b : HasType ex2Sig [] ex2B ex2TyI := .const rfl
private theorem ex2_ht_c : HasType ex2Sig [] ex2Cst ex2TyI := .const rfl
private theorem ex2_ht_f : HasType ex2Sig [] ex2F ex2TyUn := .const rfl
private theorem ex2_ht_g : HasType ex2Sig [] ex2G ex2TyUn := .const rfl
private theorem ex2_ht_h : HasType ex2Sig [] ex2H ex2TyBin := .const rfl

/-- **Example 2 (Example 1 of Bentkamp et al., `main.tex:361-373`)**: depth-0 refutation of
`{C₁, C₂}` in `hoSupRules` with `CalculusParams.sizeParams 0`, using `EqRes`, `Imitate`,
`Sup`, `Project`, and `BetaSimp` (with zero `FluidSup` steps). -/
theorem example2_refutation :
    ∃ ls, LineProof (hoSupRules ex2Sig (CalculusParams.sizeParams 0)) {ex2C1, ex2C2} ls ∧
      Clause.empty ∈ ls := by
  let params := CalculusParams.sizeParams (Base := Ex2Base) (TVar := Empty)
    (Const := Ex2Const) (Var := Ex2Var) 0
  let yb := Term.app (.fvar Ex2Var.y ex2TyUn) ex2B
  let ya := Term.app (.fvar Ex2Var.y ex2TyUn) ex2A
  let zb := Term.app (.fvar Ex2Var.z ex2TyUn) ex2B
  let za := Term.app (.fvar Ex2Var.z ex2TyUn) ex2A
  let xb := Term.app (.fvar Ex2Var.x ex2TyUn) ex2B
  let xa := Term.app (.fvar Ex2Var.x ex2TyUn) ex2A
  let gfb := Term.app ex2G (.app ex2F ex2B)
  let gc := Term.app ex2G ex2Cst
  let tImG := imitateTerm [ex2TyI] Ex2Const.g [] [(Ex2Var.z, ex2TyUn)]
  let tImF := imitateTerm [ex2TyI] Ex2Const.f [] [(Ex2Var.x, ex2TyUn)]
  let tProj : Term Ex2Base Empty Ex2Const Ex2Var :=
    projectTerm [ex2TyI] ⟨0, by decide⟩ []
  let C3 : Clause Ex2Base Empty Ex2Const Ex2Var := [Literal.neg yb gfb, Literal.neg ya gc]
  let C4a : Clause Ex2Base Empty Ex2Const Ex2Var :=
    [Literal.neg (.app tImG ex2B) gfb, Literal.neg (.app tImG ex2A) gc]
  let C4b : Clause Ex2Base Empty Ex2Const Ex2Var :=
    [Literal.neg (.app ex2G zb) gfb, Literal.neg (.app tImG ex2A) gc]
  let C4 : Clause Ex2Base Empty Ex2Const Ex2Var :=
    [Literal.neg (.app ex2G zb) gfb, Literal.neg (.app ex2G za) gc]
  let C5a : Clause Ex2Base Empty Ex2Const Ex2Var :=
    [Literal.neg (.app ex2G za) gc, Literal.neg zb (.app ex2F ex2B)]
  let C5 : Clause Ex2Base Empty Ex2Const Ex2Var :=
    [Literal.neg zb (.app ex2F ex2B), Literal.neg za ex2Cst]
  let C6a : Clause Ex2Base Empty Ex2Const Ex2Var :=
    [Literal.neg (.app tImF ex2B) (.app ex2F ex2B), Literal.neg (.app tImF ex2A) ex2Cst]
  let C6b : Clause Ex2Base Empty Ex2Const Ex2Var :=
    [Literal.neg (.app ex2F xb) (.app ex2F ex2B), Literal.neg (.app tImF ex2A) ex2Cst]
  let C6c : Clause Ex2Base Empty Ex2Const Ex2Var :=
    [Literal.neg (.app ex2F xb) (.app ex2F ex2B), Literal.neg (.app ex2F xa) ex2Cst]
  let C6 : Clause Ex2Base Empty Ex2Const Ex2Var :=
    [Literal.neg (.app ex2F xa) ex2Cst, Literal.neg xb ex2B]
  let C8a : Clause Ex2Base Empty Ex2Const Ex2Var :=
    [Literal.neg (.app tProj ex2B) ex2B, Literal.neg ex2Cst ex2Cst,
     Literal.neg (.app tProj ex2A) ex2A]
  let C8b : Clause Ex2Base Empty Ex2Const Ex2Var :=
    [Literal.neg ex2B ex2B, Literal.neg ex2Cst ex2Cst, Literal.neg (.app tProj ex2A) ex2A]
  let C8 : Clause Ex2Base Empty Ex2Const Ex2Var :=
    [Literal.neg ex2B ex2B, Literal.neg ex2Cst ex2Cst, Literal.neg ex2A ex2A]
  let C9 : Clause Ex2Base Empty Ex2Const Ex2Var :=
    [Literal.neg ex2Cst ex2Cst, Literal.neg ex2A ex2A]
  let C10 : Clause Ex2Base Empty Ex2Const Ex2Var := [Literal.neg ex2A ex2A]
  -- Hypotheses `C₁, C₂`
  have hp0 : LineProof (hoSupRules ex2Sig params) {ex2C1, ex2C2} [ex2C2, ex2C1] :=
    (LineProof.nil.hyp (Set.mem_insert ex2C1 _)).hyp (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  -- Step 1: `EqRes` on `C₂` (depth 0, decompose `h`) → `C₃`
  have hC1_wt : Clause.WellTyped ex2Sig ex2C1 := by
    rw [Clause.wellTyped_iff]
    intro L hL; simp only [ex2C1, List.mem_singleton] at hL; subst hL
    exact Literal.wellTyped_iff.mpr ⟨ex2TyI, .app ex2_ht_f ex2_ht_a, ex2_ht_c⟩
  have hC2_wt : Clause.WellTyped ex2Sig ex2C2 := by
    rw [Clause.wellTyped_iff]
    intro L hL; simp only [ex2C2, List.mem_singleton] at hL; subst hL
    exact Literal.wellTyped_iff.mpr
      ⟨ex2TyI,
       .app (.app ex2_ht_h (.app (.fvar [] Ex2Var.y ex2TyUn) ex2_ht_b))
         (.app (.fvar [] Ex2Var.y ex2TyUn) ex2_ht_a),
       .app (.app ex2_ht_h (.app ex2_ht_g (.app ex2_ht_f ex2_ht_b))) (.app ex2_ht_g ex2_ht_c)⟩
  have hpath1 : PreunifyPath ex2Sig 0
      (ConstrainedUnifier.init (Term.appSpine ex2H [yb, ya]) (Term.appSpine ex2H [gfb, gc]))
      ⟨Term.idSubst, [⟨yb, gfb⟩, ⟨ya, gc⟩]⟩ := by
    have hdec := PreunifyStep.decompose (sig := ex2Sig) Term.idSubst [] [] Ex2Const.h []
      [yb, ya] [gfb, gc] rfl (by
        intro p hp
        simp only [List.zipWith_cons_cons, List.zipWith_nil_left, List.mem_cons,
          List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl
        · exact EqPair.wellTyped_iff.mpr ⟨ex2TyI, .app (.fvar [] Ex2Var.y ex2TyUn) ex2_ht_b,
            .app ex2_ht_g (.app ex2_ht_f ex2_ht_b)⟩
        · exact EqPair.wellTyped_iff.mpr
            ⟨ex2TyI, .app (.fvar [] Ex2Var.y ex2TyUn) ex2_ht_a, .app ex2_ht_g ex2_ht_c⟩)
    exact PreunifyPath.stepZero hdec (.refl _)
  have hstep1 : HOSupStep ex2Sig params ⟨[ex2C2], C3⟩ := by
    have helig := sizeParams_eligible_neg_nonFlexFlex 0 (C := ex2C2)
      (s := Term.appSpine ex2H [yb, ya]) (t := Term.appSpine ex2H [gfb, gc])
      (List.mem_cons_self ..) (not_isFlexFlex_of_const_lhs (c := Ex2Const.h) (args := []) rfl)
      Term.idSubst
    simpa [ex2C2, C3] using
      HOSupStep.eqRes (params := params) [] []
        (Term.appSpine ex2H [yb, ya]) (Term.appSpine ex2H [gfb, gc])
        0 ⟨Term.idSubst, [⟨yb, gfb⟩, ⟨ya, gc⟩]⟩ hC2_wt (le_refl 0) hpath1 helig
  have hp1 := hp0.step hstep1 (by simp)
  -- Step 2: `Imitate` on `y b ≉ g (f b)` in `C₃` + `BetaSimp`×2 → `C₄`
  have hC3_wt : Clause.WellTyped ex2Sig C3 := by
    rw [Clause.wellTyped_iff]
    intro L hL; simp only [C3, List.mem_cons, List.not_mem_nil, or_false] at hL
    rcases hL with rfl | rfl
    · exact Literal.wellTyped_iff.mpr
        ⟨ex2TyI, .app (.fvar [] Ex2Var.y ex2TyUn) ex2_ht_b, .app ex2_ht_g (.app ex2_ht_f ex2_ht_b)⟩
    · exact Literal.wellTyped_iff.mpr
        ⟨ex2TyI, .app (.fvar [] Ex2Var.y ex2TyUn) ex2_ht_a, .app ex2_ht_g ex2_ht_c⟩
  have hstep2a : HOSupStep ex2Sig params ⟨[C3], C4a⟩ := by
    have hfresh : ∀ z ∈ [(Ex2Var.z, ex2TyUn)], z ∉ C3.freeVars := by
      intro z hz hmem
      simp only [List.mem_singleton] at hz
      subst hz
      rw [Clause.mem_freeVars_iff] at hmem
      obtain ⟨L, hL, hLz⟩ := hmem
      simp only [C3, List.mem_cons, List.not_mem_nil, or_false] at hL
      rw [Literal.mem_freeVars_iff] at hLz
      rcases hL with rfl | rfl <;>
      · simp only [Literal.neg_lhs, Literal.neg_rhs, yb, ya, gfb, gc, ex2B, ex2A, ex2F, ex2G,
          ex2Cst, Term.freeVars_app, Term.freeVars_fvar, Term.freeVars_const, Set.union_empty,
          Set.mem_singleton_iff, Prod.mk.injEq, Set.mem_empty_iff_false, or_false] at hLz
        cases hLz.1
    have helig := sizeParams_eligible_neg_nonFlexFlex 0 (C := C3) (s := yb) (t := gfb)
      (List.mem_cons_self ..) (not_isFlexFlex_of_const_rhs (c := Ex2Const.g) (args := []) rfl)
      Term.idSubst
    have hr := HOSupStep.imitate (params := params) [] [Literal.neg ya gc]
      Ex2Var.y [ex2TyI] [ex2TyI] ex2TyI [ex2B] [.app ex2F ex2B] Ex2Const.g [] rfl
      [(Ex2Var.z, ex2TyUn)] rfl hC3_wt rfl (.cons rfl .nil) hfresh helig
    simpa [C3, C4a, tImG, yb, ya, gfb, gc, ex2B, ex2A, ex2F, ex2G, ex2Cst, ex2TyUn,
      singleSubst_self] using hr
  have hp2a := hp1.step hstep2a (by simp)
  have hbetaG_b : Term.BetaRed (.app tImG ex2B) (.app ex2G zb) := by
    simpa [tImG, imitateTerm_singleton, zb, ex2G, ex2B] using
      betaRed_lam1_app ex2TyI (.app ex2G (.app (.fvar Ex2Var.z ex2TyUn) (.bvar 0))) ex2B
  have hbetaG_a : Term.BetaRed (.app tImG ex2A) (.app ex2G za) := by
    simpa [tImG, imitateTerm_singleton, za, ex2G, ex2A] using
      betaRed_lam1_app ex2TyI (.app ex2G (.app (.fvar Ex2Var.z ex2TyUn) (.bvar 0))) ex2A
  have htImG : HasType ex2Sig [] tImG ex2TyUn :=
    hasType_imitateTerm [ex2TyI] Ex2Const.g [] rfl [ex2TyI] ex2TyI rfl [(Ex2Var.z, ex2TyUn)]
      (.cons rfl .nil)
  have hC4a_wt : Clause.WellTyped ex2Sig C4a := by
    rw [Clause.wellTyped_iff]
    intro L hL; simp only [C4a, List.mem_cons, List.not_mem_nil, or_false] at hL
    rcases hL with rfl | rfl
    · exact Literal.wellTyped_iff.mpr
        ⟨ex2TyI, .app htImG ex2_ht_b, .app ex2_ht_g (.app ex2_ht_f ex2_ht_b)⟩
    · exact Literal.wellTyped_iff.mpr ⟨ex2TyI, .app htImG ex2_ht_a, .app ex2_ht_g ex2_ht_c⟩
  have hC4b_wt : Clause.WellTyped ex2Sig C4b := by
    rw [Clause.wellTyped_iff]
    intro L hL; simp only [C4b, List.mem_cons, List.not_mem_nil, or_false] at hL
    rcases hL with rfl | rfl
    · exact Literal.wellTyped_iff.mpr
        ⟨ex2TyI, .app ex2_ht_g (.app (.fvar [] Ex2Var.z ex2TyUn) ex2_ht_b),
          .app ex2_ht_g (.app ex2_ht_f ex2_ht_b)⟩
    · exact Literal.wellTyped_iff.mpr ⟨ex2TyI, .app htImG ex2_ht_a, .app ex2_ht_g ex2_ht_c⟩
  have hstep2b : HOSupStep ex2Sig params ⟨[C4a], C4b⟩ :=
    HOSupStep.betaSimp [] [Literal.neg (.app tImG ex2A) gc]
      (.app tImG ex2B) (.app ex2G zb) gfb gfb false hC4a_wt hbetaG_b .refl
  have hstep2c : HOSupStep ex2Sig params ⟨[C4b], C4⟩ :=
    HOSupStep.betaSimp [Literal.neg (.app ex2G zb) gfb] []
      (.app tImG ex2A) (.app ex2G za) gc gc false hC4b_wt hbetaG_a .refl
  have hp2b := hp2a.step hstep2b (by simp)
  have hp2 := hp2b.step hstep2c (by simp)
  -- Step 3: Double `EqRes` at depth 0 on `C₄` (decompose `g` twice) → `C₅`
  have hC4_wt : Clause.WellTyped ex2Sig C4 := by
    rw [Clause.wellTyped_iff]
    intro L hL; simp only [C4, List.mem_cons, List.not_mem_nil, or_false] at hL
    rcases hL with rfl | rfl
    · exact Literal.wellTyped_iff.mpr
        ⟨ex2TyI, .app ex2_ht_g (.app (.fvar [] Ex2Var.z ex2TyUn) ex2_ht_b),
          .app ex2_ht_g (.app ex2_ht_f ex2_ht_b)⟩
    · exact Literal.wellTyped_iff.mpr
        ⟨ex2TyI, .app ex2_ht_g (.app (.fvar [] Ex2Var.z ex2TyUn) ex2_ht_a),
          .app ex2_ht_g ex2_ht_c⟩
  have hstep3a : HOSupStep ex2Sig params ⟨[C4], C5a⟩ := by
    have hpath : PreunifyPath ex2Sig 0
        (ConstrainedUnifier.init (.app ex2G zb) gfb) ⟨Term.idSubst, [⟨zb, .app ex2F ex2B⟩]⟩ := by
      have hdec := PreunifyStep.decompose (sig := ex2Sig) Term.idSubst [] [] Ex2Const.g []
        [zb] [.app ex2F ex2B] rfl (by
          intro p hp; simp only [List.zipWith_cons_cons, List.zipWith_nil_left,
            List.mem_singleton] at hp; subst hp
          exact EqPair.wellTyped_iff.mpr
            ⟨ex2TyI, .app (.fvar [] Ex2Var.z ex2TyUn) ex2_ht_b, .app ex2_ht_f ex2_ht_b⟩)
      exact PreunifyPath.stepZero hdec (.refl _)
    have helig := sizeParams_eligible_neg_nonFlexFlex 0 (C := C4)
      (s := .app ex2G zb) (t := gfb) (List.mem_cons_self ..)
      (not_isFlexFlex_of_const_lhs (c := Ex2Const.g) (args := []) rfl) Term.idSubst
    simpa [C4, C5a] using
      HOSupStep.eqRes (params := params) [] [Literal.neg (.app ex2G za) gc]
        (.app ex2G zb) gfb 0 ⟨Term.idSubst, [⟨zb, .app ex2F ex2B⟩]⟩
        hC4_wt (le_refl 0) hpath helig
  have hp3a := hp2.step hstep3a (by simp)
  have hC5a_wt : Clause.WellTyped ex2Sig C5a := by
    rw [Clause.wellTyped_iff]
    intro L hL; simp only [C5a, List.mem_cons, List.not_mem_nil, or_false] at hL
    rcases hL with rfl | rfl
    · exact Literal.wellTyped_iff.mpr
        ⟨ex2TyI, .app ex2_ht_g (.app (.fvar [] Ex2Var.z ex2TyUn) ex2_ht_a),
          .app ex2_ht_g ex2_ht_c⟩
    · exact Literal.wellTyped_iff.mpr
        ⟨ex2TyI, .app (.fvar [] Ex2Var.z ex2TyUn) ex2_ht_b, .app ex2_ht_f ex2_ht_b⟩
  have hstep3b : HOSupStep ex2Sig params ⟨[C5a], C5⟩ := by
    have hpath : PreunifyPath ex2Sig 0
        (ConstrainedUnifier.init (.app ex2G za) gc) ⟨Term.idSubst, [⟨za, ex2Cst⟩]⟩ := by
      have hdec := PreunifyStep.decompose (sig := ex2Sig) Term.idSubst [] [] Ex2Const.g []
        [za] [ex2Cst] rfl (by
          intro p hp; simp only [List.zipWith_cons_cons, List.zipWith_nil_left,
            List.mem_singleton] at hp; subst hp
          exact EqPair.wellTyped_iff.mpr
            ⟨ex2TyI, .app (.fvar [] Ex2Var.z ex2TyUn) ex2_ht_a, ex2_ht_c⟩)
      exact PreunifyPath.stepZero hdec (.refl _)
    have helig := sizeParams_eligible_neg_nonFlexFlex 0 (C := C5a)
      (s := .app ex2G za) (t := gc) (List.mem_cons_self ..)
      (not_isFlexFlex_of_const_lhs (c := Ex2Const.g) (args := []) rfl) Term.idSubst
    simpa [C5a, C5] using
      HOSupStep.eqRes (params := params) [] [Literal.neg zb (.app ex2F ex2B)]
        (.app ex2G za) gc 0 ⟨Term.idSubst, [⟨za, ex2Cst⟩]⟩
        hC5a_wt (le_refl 0) hpath helig
  have hp3 := hp3a.step hstep3b (by simp)
  -- Step 4: `Imitate` on `z b ≉ f b` in `C₅` + `BetaSimp`×2 + `EqRes` → `C₆`
  have hC5_wt : Clause.WellTyped ex2Sig C5 := by
    rw [Clause.wellTyped_iff]
    intro L hL; simp only [C5, List.mem_cons, List.not_mem_nil, or_false] at hL
    rcases hL with rfl | rfl
    · exact Literal.wellTyped_iff.mpr
        ⟨ex2TyI, .app (.fvar [] Ex2Var.z ex2TyUn) ex2_ht_b, .app ex2_ht_f ex2_ht_b⟩
    · exact Literal.wellTyped_iff.mpr ⟨ex2TyI, .app (.fvar [] Ex2Var.z ex2TyUn) ex2_ht_a, ex2_ht_c⟩
  have hstep4a : HOSupStep ex2Sig params ⟨[C5], C6a⟩ := by
    have hfresh : ∀ v ∈ [(Ex2Var.x, ex2TyUn)], v ∉ C5.freeVars := by
      intro v hv hmem
      simp only [List.mem_singleton] at hv; subst hv
      rw [Clause.mem_freeVars_iff] at hmem
      obtain ⟨L, hL, hLv⟩ := hmem
      simp only [C5, List.mem_cons, List.not_mem_nil, or_false] at hL
      rw [Literal.mem_freeVars_iff] at hLv
      rcases hL with rfl | rfl <;>
      · simp only [Literal.neg_lhs, Literal.neg_rhs, zb, za, ex2B, ex2A, ex2F, ex2Cst,
          Term.freeVars_app, Term.freeVars_fvar, Term.freeVars_const, Set.union_empty,
          Set.mem_singleton_iff, Prod.mk.injEq, Set.mem_empty_iff_false, or_false] at hLv
        cases hLv.1
    have helig := sizeParams_eligible_neg_nonFlexFlex 0 (C := C5) (s := zb) (t := .app ex2F ex2B)
      (List.mem_cons_self ..) (not_isFlexFlex_of_const_rhs (c := Ex2Const.f) (args := []) rfl)
      Term.idSubst
    have hr := HOSupStep.imitate (params := params) [] [Literal.neg za ex2Cst]
      Ex2Var.z [ex2TyI] [ex2TyI] ex2TyI [ex2B] [ex2B] Ex2Const.f [] rfl
      [(Ex2Var.x, ex2TyUn)] rfl hC5_wt rfl (.cons rfl .nil) hfresh helig
    simpa [C5, C6a, tImF, zb, za, ex2B, ex2A, ex2F, ex2Cst, ex2TyUn, singleSubst_self] using hr
  have hp4a := hp3.step hstep4a (by simp)
  have hbetaF_b : Term.BetaRed (.app tImF ex2B) (.app ex2F xb) := by
    simpa [tImF, imitateTerm_singleton, xb, ex2F, ex2B] using
      betaRed_lam1_app ex2TyI (.app ex2F (.app (.fvar Ex2Var.x ex2TyUn) (.bvar 0))) ex2B
  have hbetaF_a : Term.BetaRed (.app tImF ex2A) (.app ex2F xa) := by
    simpa [tImF, imitateTerm_singleton, xa, ex2F, ex2A] using
      betaRed_lam1_app ex2TyI (.app ex2F (.app (.fvar Ex2Var.x ex2TyUn) (.bvar 0))) ex2A
  have htImF : HasType ex2Sig [] tImF ex2TyUn :=
    hasType_imitateTerm [ex2TyI] Ex2Const.f [] rfl [ex2TyI] ex2TyI rfl [(Ex2Var.x, ex2TyUn)]
      (.cons rfl .nil)
  have hC6a_wt : Clause.WellTyped ex2Sig C6a := by
    rw [Clause.wellTyped_iff]
    intro L hL; simp only [C6a, List.mem_cons, List.not_mem_nil, or_false] at hL
    rcases hL with rfl | rfl
    · exact Literal.wellTyped_iff.mpr ⟨ex2TyI, .app htImF ex2_ht_b, .app ex2_ht_f ex2_ht_b⟩
    · exact Literal.wellTyped_iff.mpr ⟨ex2TyI, .app htImF ex2_ht_a, ex2_ht_c⟩
  have hC6b_wt : Clause.WellTyped ex2Sig C6b := by
    rw [Clause.wellTyped_iff]
    intro L hL; simp only [C6b, List.mem_cons, List.not_mem_nil, or_false] at hL
    rcases hL with rfl | rfl
    · exact Literal.wellTyped_iff.mpr
        ⟨ex2TyI, .app ex2_ht_f (.app (.fvar [] Ex2Var.x ex2TyUn) ex2_ht_b),
          .app ex2_ht_f ex2_ht_b⟩
    · exact Literal.wellTyped_iff.mpr ⟨ex2TyI, .app htImF ex2_ht_a, ex2_ht_c⟩
  have hC6c_wt : Clause.WellTyped ex2Sig C6c := by
    rw [Clause.wellTyped_iff]
    intro L hL; simp only [C6c, List.mem_cons, List.not_mem_nil, or_false] at hL
    rcases hL with rfl | rfl
    · exact Literal.wellTyped_iff.mpr
        ⟨ex2TyI, .app ex2_ht_f (.app (.fvar [] Ex2Var.x ex2TyUn) ex2_ht_b),
          .app ex2_ht_f ex2_ht_b⟩
    · exact Literal.wellTyped_iff.mpr
        ⟨ex2TyI, .app ex2_ht_f (.app (.fvar [] Ex2Var.x ex2TyUn) ex2_ht_a), ex2_ht_c⟩
  have hstep4b : HOSupStep ex2Sig params ⟨[C6a], C6b⟩ :=
    HOSupStep.betaSimp [] [Literal.neg (.app tImF ex2A) ex2Cst]
      (.app tImF ex2B) (.app ex2F xb) (.app ex2F ex2B) (.app ex2F ex2B) false
      hC6a_wt hbetaF_b .refl
  have hstep4c : HOSupStep ex2Sig params ⟨[C6b], C6c⟩ :=
    HOSupStep.betaSimp [Literal.neg (.app ex2F xb) (.app ex2F ex2B)] []
      (.app tImF ex2A) (.app ex2F xa) ex2Cst ex2Cst false hC6b_wt hbetaF_a .refl
  have hp4b := hp4a.step hstep4b (by simp)
  have hp4c := hp4b.step hstep4c (by simp)
  have hstep4d : HOSupStep ex2Sig params ⟨[C6c], C6⟩ := by
    have hpath : PreunifyPath ex2Sig 0
        (ConstrainedUnifier.init (.app ex2F xb) (.app ex2F ex2B))
        ⟨Term.idSubst, [⟨xb, ex2B⟩]⟩ := by
      have hdec := PreunifyStep.decompose (sig := ex2Sig) Term.idSubst [] [] Ex2Const.f []
        [xb] [ex2B] rfl (by
          intro p hp; simp only [List.zipWith_cons_cons, List.zipWith_nil_left,
            List.mem_singleton] at hp; subst hp
          exact EqPair.wellTyped_iff.mpr
            ⟨ex2TyI, .app (.fvar [] Ex2Var.x ex2TyUn) ex2_ht_b, ex2_ht_b⟩)
      exact PreunifyPath.stepZero hdec (.refl _)
    have helig := sizeParams_eligible_neg_nonFlexFlex 0 (C := C6c)
      (s := .app ex2F xb) (t := .app ex2F ex2B) (List.mem_cons_self ..)
      (not_isFlexFlex_of_const_lhs (c := Ex2Const.f) (args := []) rfl) Term.idSubst
    simpa [C6c, C6] using
      HOSupStep.eqRes (params := params) [] [Literal.neg (.app ex2F xa) ex2Cst]
        (.app ex2F xb) (.app ex2F ex2B) 0 ⟨Term.idSubst, [⟨xb, ex2B⟩]⟩
        hC6c_wt (le_refl 0) hpath helig
  have hp4 := hp4c.step hstep4d (by simp)
  -- Step 5: `Sup` between `C₁ = [f a ≈ c]` and `C₆ = [f (x a) ≉ c, x b ≉ b]` → `C₇`
  have hC6_wt : Clause.WellTyped ex2Sig C6 := by
    rw [Clause.wellTyped_iff]
    intro L hL; simp only [C6, List.mem_cons, List.not_mem_nil, or_false] at hL
    rcases hL with rfl | rfl
    · exact Literal.wellTyped_iff.mpr
        ⟨ex2TyI, .app ex2_ht_f (.app (.fvar [] Ex2Var.x ex2TyUn) ex2_ht_a), ex2_ht_c⟩
    · exact Literal.wellTyped_iff.mpr ⟨ex2TyI, .app (.fvar [] Ex2Var.x ex2TyUn) ex2_ht_b, ex2_ht_b⟩
  have hstep5 : HOSupStep ex2Sig params ⟨[ex2C1, C6], ex2C7⟩ := by
    have hpath : PreunifyPath ex2Sig 0
        (ConstrainedUnifier.init (.app ex2F ex2A) (.app ex2F xa))
        ⟨Term.idSubst, [⟨xa, ex2A⟩]⟩ := by
      have hdec := PreunifyStep.decompose (sig := ex2Sig) Term.idSubst [] [] Ex2Const.f []
        [ex2A] [xa] rfl (by
          intro p hp; simp only [List.zipWith_cons_cons, List.zipWith_nil_left,
            List.mem_singleton] at hp; subst hp
          exact EqPair.wellTyped_iff.mpr
            ⟨ex2TyI, ex2_ht_a, .app (.fvar [] Ex2Var.x ex2TyUn) ex2_ht_a⟩)
      apply PreunifyPath.stepZero hdec
      simp only [List.nil_append, List.append_nil, List.zipWith_cons_cons, List.zipWith_nil_left]
      exact PreunifyPath.stepZero (.orient Term.idSubst [] [] ex2A xa) (.refl _)
    have heligD : params.StrictlyEligible ex2C1 (Literal.pos (.app ex2F ex2A) ex2Cst)
        Term.idSubst := by
      rw [CalculusParams.strictlyEligible_iff]
      right
      refine ⟨?_, ?_⟩
      · intro L' hL' hsel
        simp only [ex2C1, List.mem_singleton] at hL'
        subst hL'
        cases hsel.2.1
      · intro L' hL' hne
        simp only [ex2C1, List.mem_singleton] at hL'
        exact absurd hL' hne
    have heligC := sizeParams_eligible_neg_nonFlexFlex 0 (C := C6)
      (s := .app ex2F xa) (t := ex2Cst) (List.mem_cons_self ..)
      (not_isFlexFlex_of_const_lhs (c := Ex2Const.f) (args := []) rfl) Term.idSubst
    have hnonvar : ¬ (Term.app ex2F xa).IsVar := by
      intro hv; obtain ⟨_, _, h⟩ := Term.isVar_iff.mp hv; cases h
    have hord1 : ¬ params.termGt (ex2Cst.subst Term.idSubst)
        ((Term.app ex2F ex2A).subst Term.idSubst) := by
      simp [params, ex2F, ex2A, ex2Cst]
    have hord2 : ¬ params.termGt (ex2Cst.subst Term.idSubst)
        ((Term.app ex2F xa).subst Term.idSubst) := by
      simp [params, ex2F, ex2A, ex2Cst, xa]
    have hr := HOSupStep.sup (params := params) [] [] [] [Literal.neg xb ex2B]
      (.app ex2F ex2A) ex2Cst (.app ex2F xa) ex2Cst FOCtx.hole false 0
      ⟨Term.idSubst, [⟨xa, ex2A⟩]⟩ hC1_wt hC6_wt hnonvar (le_refl 0) hpath
      ⟨ex2TyI, .app ex2_ht_f ex2_ht_a, .app ex2_ht_f (.app (.fvar [] Ex2Var.x ex2TyUn) ex2_ht_a)⟩
      heligD heligC hord1 hord2
    exact hr
  have hp5 := hp4.step hstep5 (by simp)
  -- Step 6: `Project` on `x b ≉ b` in `C₇` (`x ↦ λ w. w`) + `BetaSimp`×2 + `EqRes`×3 → `⊥`
  have hC7_wt : Clause.WellTyped ex2Sig ex2C7 := by
    rw [Clause.wellTyped_iff]
    intro L hL; simp only [ex2C7, List.mem_cons, List.not_mem_nil, or_false] at hL
    rcases hL with rfl | rfl | rfl
    · exact Literal.wellTyped_iff.mpr ⟨ex2TyI, .app (.fvar [] Ex2Var.x ex2TyUn) ex2_ht_b, ex2_ht_b⟩
    · exact Literal.wellTyped_iff.mpr ⟨ex2TyI, ex2_ht_c, ex2_ht_c⟩
    · exact Literal.wellTyped_iff.mpr ⟨ex2TyI, .app (.fvar [] Ex2Var.x ex2TyUn) ex2_ht_a, ex2_ht_a⟩
  have hstep6a : HOSupStep ex2Sig params ⟨[ex2C7], C8a⟩ := by
    have helig := sizeParams_eligible_neg_nonFlexFlex 0 (C := ex2C7) (s := xb) (t := ex2B)
      (List.mem_cons_self ..) (not_isFlexFlex_of_const_rhs (c := Ex2Const.b) (args := []) rfl)
      Term.idSubst
    have hr := HOSupStep.project (params := params) []
      [Literal.neg ex2Cst ex2Cst, Literal.neg xa ex2A]
      Ex2Var.x [ex2TyI] [] ex2TyI ⟨0, by decide⟩ [ex2B] [] Ex2Const.b [] [] rfl
      hC7_wt rfl .nil (fun _ h ↦ nomatch h) helig
    simpa [ex2C7, C8a, tProj, xb, xa, ex2B, ex2A, ex2Cst, ex2TyUn, singleSubst_self] using hr
  have hp6a := hp5.step hstep6a (by simp)
  have hbetaP_b : Term.BetaRed (.app tProj ex2B) ex2B := by
    simpa [tProj, projectTerm_singleton, ex2B] using betaRed_lam1_app ex2TyI (.bvar 0) ex2B
  have hbetaP_a : Term.BetaRed (.app tProj ex2A) ex2A := by
    simpa [tProj, projectTerm_singleton, ex2A] using betaRed_lam1_app ex2TyI (.bvar 0) ex2A
  have htProj : HasType ex2Sig [] tProj ex2TyUn :=
    hasType_projectTerm [ex2TyI] ⟨0, by decide⟩ [] ex2TyI rfl [] .nil
  have hC8a_wt : Clause.WellTyped ex2Sig C8a := by
    rw [Clause.wellTyped_iff]
    intro L hL; simp only [C8a, List.mem_cons, List.not_mem_nil, or_false] at hL
    rcases hL with rfl | rfl | rfl
    · exact Literal.wellTyped_iff.mpr ⟨ex2TyI, .app htProj ex2_ht_b, ex2_ht_b⟩
    · exact Literal.wellTyped_iff.mpr ⟨ex2TyI, ex2_ht_c, ex2_ht_c⟩
    · exact Literal.wellTyped_iff.mpr ⟨ex2TyI, .app htProj ex2_ht_a, ex2_ht_a⟩
  have hC8b_wt : Clause.WellTyped ex2Sig C8b := by
    rw [Clause.wellTyped_iff]
    intro L hL; simp only [C8b, List.mem_cons, List.not_mem_nil, or_false] at hL
    rcases hL with rfl | rfl | rfl
    · exact Literal.wellTyped_iff.mpr ⟨ex2TyI, ex2_ht_b, ex2_ht_b⟩
    · exact Literal.wellTyped_iff.mpr ⟨ex2TyI, ex2_ht_c, ex2_ht_c⟩
    · exact Literal.wellTyped_iff.mpr ⟨ex2TyI, .app htProj ex2_ht_a, ex2_ht_a⟩
  have hC8_wt : Clause.WellTyped ex2Sig C8 := by
    rw [Clause.wellTyped_iff]
    intro L hL; simp only [C8, List.mem_cons, List.not_mem_nil, or_false] at hL
    rcases hL with rfl | rfl | rfl
    · exact Literal.wellTyped_iff.mpr ⟨ex2TyI, ex2_ht_b, ex2_ht_b⟩
    · exact Literal.wellTyped_iff.mpr ⟨ex2TyI, ex2_ht_c, ex2_ht_c⟩
    · exact Literal.wellTyped_iff.mpr ⟨ex2TyI, ex2_ht_a, ex2_ht_a⟩
  have hC9_wt : Clause.WellTyped ex2Sig C9 := by
    rw [Clause.wellTyped_iff]
    intro L hL; simp only [C9, List.mem_cons, List.not_mem_nil, or_false] at hL
    rcases hL with rfl | rfl
    · exact Literal.wellTyped_iff.mpr ⟨ex2TyI, ex2_ht_c, ex2_ht_c⟩
    · exact Literal.wellTyped_iff.mpr ⟨ex2TyI, ex2_ht_a, ex2_ht_a⟩
  have hC10_wt : Clause.WellTyped ex2Sig C10 := by
    rw [Clause.wellTyped_iff]
    intro L hL; simp only [C10, List.mem_singleton] at hL; subst hL
    exact Literal.wellTyped_iff.mpr ⟨ex2TyI, ex2_ht_a, ex2_ht_a⟩
  have hstep6b : HOSupStep ex2Sig params ⟨[C8a], C8b⟩ :=
    HOSupStep.betaSimp [] [Literal.neg ex2Cst ex2Cst, Literal.neg (.app tProj ex2A) ex2A]
      (.app tProj ex2B) ex2B ex2B ex2B false hC8a_wt hbetaP_b .refl
  have hstep6c : HOSupStep ex2Sig params ⟨[C8b], C8⟩ :=
    HOSupStep.betaSimp [Literal.neg ex2B ex2B, Literal.neg ex2Cst ex2Cst] []
      (.app tProj ex2A) ex2A ex2A ex2A false hC8b_wt hbetaP_a .refl
  have hp6b := hp6a.step hstep6b (by simp)
  have hp6c := hp6b.step hstep6c (by simp)
  -- Three depth-0 `EqRes` deletions: `b ≉ b`, `c ≉ c`, `a ≉ a` → `⊥`
  have hstep7 : HOSupStep ex2Sig params ⟨[C8], C9⟩ := by
    have helig := sizeParams_eligible_neg_nonFlexFlex 0 (C := C8) (s := ex2B) (t := ex2B)
      (List.mem_cons_self ..) (not_isFlexFlex_of_const_lhs (c := Ex2Const.b) (args := []) rfl)
      Term.idSubst
    simpa [C8, C9] using
      HOSupStep.eqRes (params := params) [] [Literal.neg ex2Cst ex2Cst, Literal.neg ex2A ex2A]
        ex2B ex2B 0 ⟨Term.idSubst, []⟩ hC8_wt (le_refl 0)
        (.stepZero (.delete Term.idSubst [] [] ex2B) (.refl _)) helig
  have hp7 := hp6c.step hstep7 (by simp)
  have hstep8 : HOSupStep ex2Sig params ⟨[C9], C10⟩ := by
    have helig := sizeParams_eligible_neg_nonFlexFlex 0 (C := C9) (s := ex2Cst) (t := ex2Cst)
      (List.mem_cons_self ..) (not_isFlexFlex_of_const_lhs (c := Ex2Const.c) (args := []) rfl)
      Term.idSubst
    simpa [C9, C10] using
      HOSupStep.eqRes (params := params) [] [Literal.neg ex2A ex2A]
        ex2Cst ex2Cst 0 ⟨Term.idSubst, []⟩ hC9_wt (le_refl 0)
        (.stepZero (.delete Term.idSubst [] [] ex2Cst) (.refl _)) helig
  have hp8 := hp7.step hstep8 (by simp)
  have hstep9 : HOSupStep ex2Sig params ⟨[C10], Clause.empty⟩ := by
    have helig := sizeParams_eligible_neg_nonFlexFlex 0 (C := C10) (s := ex2A) (t := ex2A)
      (List.mem_cons_self ..) (not_isFlexFlex_of_const_lhs (c := Ex2Const.a) (args := []) rfl)
      Term.idSubst
    simpa [C10] using
      HOSupStep.eqRes (params := params) [] [] ex2A ex2A 0 ⟨Term.idSubst, []⟩ hC10_wt (le_refl 0)
        (.stepZero (.delete Term.idSubst [] [] ex2A) (.refl _)) helig
  exact ⟨_, hp8.step hstep9 (by simp), List.mem_cons_self ..⟩

/-- **Unsatisfiability of Example 2 (`main.tex:362`)**, proved via
`calculus_refutationally_sound`. -/
theorem example2_unsatisfiable :
    Unsatisfiable.{0, 0, 0, 0, uM} ex2Sig {ex2C1, ex2C2} := by
  obtain ⟨ls, hproof, hempty⟩ := example2_refutation
  exact calculus_refutationally_sound ⟨Empty.elim⟩ hproof hempty

/-- Counterexample witness for `main.tex:371`: applying `Imitate` (binding `x ↦ λ w. b`) to the
first literal `x b ≉ b` of `C₇` yields (after β-reduction) `b ≉ b ∨ c ≉ c ∨ b ≉ a`, which is
jointly satisfiable with `C₁ = f a ≈ c` in a 2-element Henkin model (`a = c = false, b = true`).
Hence `Project` (`x ↦ λ w. w`, used in `example2_refutation`), rather than `Imitate`, is needed
to derive `⊥` from `C₇`. -/
theorem example2_imitate_c7_satisfiable :
    let imitateResult : Clause Ex2Base Empty Ex2Const Ex2Var :=
      [Literal.neg ex2B ex2B, Literal.neg ex2Cst ex2Cst, Literal.neg ex2B ex2A]
    ∃ M : HenkinModel.{0, 0, 0} Ex2Base Ex2Const ex2Sig,
      M.SatisfiesSet {ex2C1, imitateResult} := by
  let M : HenkinModel.{0, 0, 0} Ex2Base Ex2Const ex2Sig :=
    fullHenkinModel (fun _ ↦ Bool) (fun _ ↦ ⟨false⟩) fun cst tyArgs hlen ↦
      match cst with
      | .a => by cases tyArgs with | nil => exact false | cons _ _ => cases hlen
      | .b => by cases tyArgs with | nil => exact true | cons _ _ => cases hlen
      | .c => by cases tyArgs with | nil => exact false | cons _ _ => cases hlen
      | .f => by cases tyArgs with | nil => exact fun x ↦ x | cons _ _ => cases hlen
      | .g => by cases tyArgs with | nil => exact fun x ↦ x | cons _ _ => cases hlen
      | .h => by cases tyArgs with | nil => exact fun _ _ ↦ false | cons _ _ => cases hlen
  refine ⟨M, ?_⟩
  rw [HenkinModel.satisfiesSet_iff]
  intro C hC
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hC
  rw [HenkinModel.satisfiesClause_iff]
  intro θ ρ hρ
  rcases hC with rfl | rfl
  · -- `C₁ = f a ≈ c`: `M(f a) = M(a) = false = M(c)`
    rw [Clause.satisfiedAt_iff]
    refine ⟨Literal.pos (.app ex2F ex2A) ex2Cst, List.mem_cons_self .., ?_⟩
    rw [Literal.satisfied_pos_iff]
    obtain ⟨vf, va, hvf, hva, _, _, happ⟩ := evalClosed_app ex2_ht_f ex2_ht_a hρ
    have hvf_eq : evalClosed M θ ρ ex2F = some (M.constVal Ex2Const.f [] rfl) :=
      eval_const (M := M) (θ := θ) (c := Ex2Const.f) (args := []) rfl
    have hva_eq : evalClosed M θ ρ ex2A = some (M.constVal Ex2Const.a [] rfl) :=
      eval_const (M := M) (θ := θ) (c := Ex2Const.a) (args := []) rfl
    have hvc_eq : evalClosed M θ ρ ex2Cst = some (M.constVal Ex2Const.c [] rfl) :=
      eval_const (M := M) (θ := θ) (c := Ex2Const.c) (args := []) rfl
    have h1 : vf = M.constVal Ex2Const.f [] rfl := Option.some.inj (hvf.symm.trans hvf_eq)
    have h2 : va = M.constVal Ex2Const.a [] rfl := Option.some.inj (hva.symm.trans hva_eq)
    have happ_val : M.app vf va = M.constVal Ex2Const.c [] rfl := by
      rw [h1, h2]
      exact fullHenkinModel_app (fun _ ↦ Bool) (fun _ ↦ ⟨false⟩) _
        (τ₁ := .base Ex2Base.ι) (τ₂ := .base Ex2Base.ι) (fun x ↦ x) false
    exact ⟨M.constVal Ex2Const.c [] rfl, by rw [happ, happ_val], hvc_eq⟩
  · -- `b ≉ b ∨ c ≉ c ∨ b ≉ a`: satisfied by `b ≉ a` since `true ≠ false`
    rw [Clause.satisfiedAt_iff]
    refine ⟨Literal.neg ex2B ex2A, by simp, ?_⟩
    rw [Literal.satisfied_neg_iff]
    have hvb : evalClosed M θ ρ ex2B = some (M.constVal Ex2Const.b [] rfl) :=
      eval_const (M := M) (θ := θ) (c := Ex2Const.b) (args := []) rfl
    have hva : evalClosed M θ ρ ex2A = some (M.constVal Ex2Const.a [] rfl) :=
      eval_const (M := M) (θ := θ) (c := Ex2Const.a) (args := []) rfl
    refine ⟨M.constVal Ex2Const.b [] rfl, M.constVal Ex2Const.a [] rfl, hvb, hva, ?_⟩
    intro heq
    have hval := eq_of_heq (Sigma.mk.inj heq).2
    cases hval

end Papers.arxiv_2407_05208
