module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liao Zhang, David M. Cerna, Cezary
   Kaliszyk, "Learning Rules Explaining Interactive Theorem Proving Tactic Prediction",
   arXiv:2411.01188, https://arxiv.org/abs/2411.01188. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2411_01188.Orthogonalization

/-!
# Definitional Normalization & CIC Elimination Separation Witnesses

This module supplies concrete CIC separation witnesses verifying that the tactic operational
semantics in `Orthogonalization.lean` captures genuine definitional normalization ($\beta, \iota,
\delta$), backward chaining (`applyHyp`), and CIC inductive/equality elimination rules
(`False_ind`, `and_ind`, `or_ind`, `eq_ind`):

- `betaReflSequent_mem_refl_not_assumption`: $\beta$-reduction in $R \setminus AS$.
- `iotaReflSequent_mem_refl_not_assumption`: $\iota$-reduction (`bool_rect`) in $R \setminus AS$.
- `deltaReflSequent_mem_refl_not_assumption`: $\delta$-unfolding (`not`) in $R \setminus AS$.
- `modusPonensSequent_mem_auto_not_trivial`: backward chaining in $AT \setminus T$
  (`main.tex:190`).
- `falseElimSequent_mem_intuition_not_auto`: `False_ind` in $I \setminus AT$.
- `andCommSequent_mem_intuition_not_auto`: `and_ind` in $I \setminus AT$.
- `orCommSequent_mem_intuition_not_auto`: `or_ind` in $I \setminus AT$.
- `eqRewriteSequent_mem_intuition_not_auto`: `eq_ind` Leibniz rewriting in $I \setminus AT$
  (modeling extension beyond standard Coq `intuition`).
-/

public section

namespace Papers.arxiv_2411_01188

open PaperLib.Computability.TypeTheory.PureTypeSystem

/-! ### Witness Sequent Definitions -/

/-- $\beta$-normalization witness in $R \setminus AS$:
$\emptyset \vdash ((\lambda z : \mathrm{nat}, z)\,O) =_{\mathrm{nat}} O$. -/
abbrev betaReflSequent : CICSequent where
  hyps := []
  goal := mkEq (.const .nat) (.app (.lam (.const .nat) (.var 0)) (.const .natO)) (.const .natO)

/-- $\iota$-normalization witness in $R \setminus AS$: $\emptyset \vdash$
$\mathrm{bool\_rect}\,(\lambda\_:\mathrm{bool},\mathrm{nat})\,O\,(S\,O)\,\mathrm{true}
=_{\mathrm{nat}} O$. -/
abbrev iotaReflSequent : CICSequent where
  hyps := []
  goal := mkEq (.const .nat)
    (mkBoolRect (.lam (.const .bool) (.const .nat))
      (.const .natO) (.app (.const .natS) (.const .natO)) (.const .boolTrue))
    (.const .natO)

/-- $\delta$-normalization witness in $R \setminus AS$:
$\emptyset \vdash (\neg \mathrm{True}) =_{\mathrm{Prop}} (\mathrm{True} \to \mathrm{False})$. -/
abbrev deltaReflSequent : CICSequent where
  hyps := []
  goal := mkEq (.sort .prop) (mkNot mkTrue) (Term.arrow mkTrue mkFalse)

/-- Sequent $H_1 : P\,x, H_2 : P\,x \to Q\,x \vdash Q\,x$ (`main.tex:190`), closable by `auto`,
not by `trivial`. -/
abbrev modusPonensSequent : CICSequent where
  hyps := [("H1", uPx), ("H2", Term.arrow uPx uQx)]
  goal := uQx

/-- `False_ind` elimination witness in $I \setminus AT$: $H : \mathrm{False} \vdash A$. -/
abbrev falseElimSequent : CICSequent where
  hyps := [("H", mkFalse)]
  goal := uA

/-- `and_ind` elimination witness in $I \setminus AT$: $H : A \land B \vdash B \land A$. -/
abbrev andCommSequent : CICSequent where
  hyps := [("H", mkAnd uA uB)]
  goal := mkAnd uB uA

/-- `or_ind` elimination witness in $I \setminus AT$: $H : A \lor B \vdash B \lor A$. -/
abbrev orCommSequent : CICSequent where
  hyps := [("H", mkOr uA uB)]
  goal := mkOr uB uA

/-- `eq_ind` Leibniz rewriting witness in $I \setminus AT$ (modeling extension beyond standard
Coq `intuition`): $H_1 : x =_{\mathrm{nat}} y, H_2 : P\,x \vdash P\,y$. -/
abbrev eqRewriteSequent : CICSequent where
  hyps := [("H1", mkEq (.const .nat) ux uy), ("H2", uPx)]
  goal := uPy

/-! ### Definitional Normalization ($\beta, \iota, \delta$) Proofs -/

/-- **$\beta$-definitional normalization witness**: `betaReflSequent ∈ R \ AS` and has a CIC proof
term. -/
theorem betaReflSequent_mem_refl_not_assumption :
    betaReflSequent ∈ reflexivitySet paperEnv \ assumptionSet paperEnv ∧
    ∃ M : CoqTerm, CICDerivable paperEnv betaReflSequent.hypTypes M betaReflSequent.goal := by
  have hvc : CICValidCtx paperEnv [] := .nil
  have hlam : CICDerivable paperEnv [] (.app (.lam (.const .nat) (.var 0)) (.const .natO))
      (.const .nat) := by
    have hv : CICDerivable paperEnv [.const .nat] (.var 0) (.const .nat) := by
      simpa using Derivable.var paperEnv_Nat0
    have hid := Derivable.arrow_lam (coqPTS_rules_type 0 0) paperEnv_Nat0 paperEnv_Nat0 hv
    exact .arrow_app hid (paperEnv_natO hvc)
  have hg : CICDerivable paperEnv [] betaReflSequent.goal (.sort .prop) :=
    derivable_mkEq paperEnv_Nat0 hlam (paperEnv_natO hvc)
  have hconv :
      CICConv paperEnv (.app (.lam (.const .nat) (.var 0)) (.const .natO)) (.const .natO) :=
    cicConv_beta_id paperEnv (.const .nat) (.const .natO)
  have hR : betaReflSequent ∈ reflexivitySet paperEnv :=
    ⟨⟨.prop, hg⟩, .const .nat, _, .const .natO, paperEnv_Nat0, hlam, hconv, CompatConv.refl _ _⟩
  have hnotA : betaReflSequent ∉ assumptionSet paperEnv := fun ⟨_, _, _, hi, _⟩ ↦ by cases hi
  exact ⟨⟨hR, hnotA⟩, closesByIntuition_sound (closesByIntuition_of_auto (.reflexivity hR))⟩

/-- **$\iota$-definitional normalization witness**: `iotaReflSequent ∈ R \ AS` and has a CIC proof
term. -/
theorem iotaReflSequent_mem_refl_not_assumption :
    iotaReflSequent ∈ reflexivitySet paperEnv \ assumptionSet paperEnv ∧
    ∃ M : CoqTerm, CICDerivable paperEnv iotaReflSequent.hypTypes M iotaReflSequent.goal := by
  have hvc : CICValidCtx paperEnv [] := .nil
  have hP : CICDerivable paperEnv [] (.lam (.const .bool) (.const .nat))
      (Term.arrow (.const .bool) (.sort (.type 0))) :=
    .arrow_lam (coqPTS_rules_type 0 1) paperEnv_Bool0 (.sort (coqPTS_axioms_type 0))
      (by simpa using Derivable.weak paperEnv_Nat0 paperEnv_Bool0)
  have hrect : CICDerivable paperEnv [] (.const .boolRect)
      (.pi (Term.arrow (.const .bool) (.sort (.type 0)))
        (.pi (.app (.var 0) (.const .boolTrue))
          (.pi (.app (.var 1) (.const .boolFalse))
            (.pi (.const .bool) (.app (.var 3) (.var 0)))))) := by
    simpa using CICValidCtx.coreConst' hvc (c := .boolRect) (T := _) rfl
  have h1 : CICDerivable paperEnv []
      (.app (.const .boolRect) (.lam (.const .bool) (.const .nat)))
      (.pi (.app (.lam (.const .bool) (.const .nat)) (.const .boolTrue))
        (.pi (.app (.lam (.const .bool) (.const .nat)) (.const .boolFalse))
          (.pi (.const .bool) (.app (.lam (.const .bool) (.const .nat)) (.var 0))))) := by
    simpa using Derivable.app hrect hP
  have htTy : CICDerivable paperEnv [] (.app (.lam (.const .bool) (.const .nat)) (.const .boolTrue))
      (.sort (.type 0)) :=
    .arrow_app hP (paperEnv_boolTrue hvc)
  have hbt : CompatConv (CICStep true paperEnv)
      (.app (.lam (.const .bool) (.const .nat)) (.const .boolTrue)) (.const .nat) := by
    simpa only [subst_const] using
      CompatConv.beta (CICStep true paperEnv) (.const .bool) (.const .nat) (.const .boolTrue)
  have hO' : CICDerivable paperEnv [] (.const .natO)
      (.app (.lam (.const .bool) (.const .nat)) (.const .boolTrue)) :=
    .conv (paperEnv_natO hvc) htTy (CompatConv.symm hbt)
  have h2 : CICDerivable paperEnv []
      (.app (.app (.const .boolRect) (.lam (.const .bool) (.const .nat))) (.const .natO))
      (.pi (.app (.lam (.const .bool) (.const .nat)) (.const .boolFalse))
        (.pi (.const .bool) (.app (.lam (.const .bool) (.const .nat)) (.var 0)))) := by
    simpa using Derivable.app h1 hO'
  have hfTy :
      CICDerivable paperEnv [] (.app (.lam (.const .bool) (.const .nat)) (.const .boolFalse))
        (.sort (.type 0)) :=
    .arrow_app hP (paperEnv_boolFalse hvc)
  have hSO : CICDerivable paperEnv [] (.app (.const .natS) (.const .natO)) (.const .nat) :=
    .arrow_app (paperEnv_natS hvc) (paperEnv_natO hvc)
  have hbf : CompatConv (CICStep true paperEnv)
      (.app (.lam (.const .bool) (.const .nat)) (.const .boolFalse)) (.const .nat) := by
    simpa only [subst_const] using
      CompatConv.beta (CICStep true paperEnv) (.const .bool) (.const .nat) (.const .boolFalse)
  have hSO' : CICDerivable paperEnv [] (.app (.const .natS) (.const .natO))
      (.app (.lam (.const .bool) (.const .nat)) (.const .boolFalse)) :=
    .conv hSO hfTy (CompatConv.symm hbf)
  have h3 : CICDerivable paperEnv []
      (.app (.app (.app (.const .boolRect) (.lam (.const .bool) (.const .nat))) (.const .natO))
        (.app (.const .natS) (.const .natO)))
      (.pi (.const .bool) (.app (.lam (.const .bool) (.const .nat)) (.var 0))) := by
    simpa using Derivable.app h2 hSO'
  have h4 : CICDerivable paperEnv []
      (.app (.app (.app (.app (.const .boolRect) (.lam (.const .bool) (.const .nat)))
        (.const .natO)) (.app (.const .natS) (.const .natO))) (.const .boolTrue))
      (.app (.lam (.const .bool) (.const .nat)) (.const .boolTrue)) := by
    simpa using Derivable.app h3 (paperEnv_boolTrue hvc)
  have hlhs : CICDerivable paperEnv []
      (mkBoolRect (.lam (.const .bool) (.const .nat))
        (.const .natO) (.app (.const .natS) (.const .natO)) (.const .boolTrue))
      (.const .nat) :=
    .conv h4 paperEnv_Nat0 hbt
  have hg : CICDerivable paperEnv [] iotaReflSequent.goal (.sort .prop) :=
    derivable_mkEq paperEnv_Nat0 hlhs (paperEnv_natO hvc)
  have hconv : CICConv paperEnv
      (mkBoolRect (.lam (.const .bool) (.const .nat))
        (.const .natO) (.app (.const .natS) (.const .natO)) (.const .boolTrue))
      (.const .natO) :=
    cicConv_boolRect_true paperEnv _ _ _
  have hR : iotaReflSequent ∈ reflexivitySet paperEnv :=
    ⟨⟨.prop, hg⟩, .const .nat, _, .const .natO, paperEnv_Nat0, hlhs, hconv, CompatConv.refl _ _⟩
  have hnotA : iotaReflSequent ∉ assumptionSet paperEnv := fun ⟨_, _, _, hi, _⟩ ↦ by cases hi
  exact ⟨⟨hR, hnotA⟩, closesByIntuition_sound (closesByIntuition_of_auto (.reflexivity hR))⟩

/-- **$\delta$-definitional normalization witness**: `deltaReflSequent ∈ R \ AS` and has a CIC proof
term. -/
theorem deltaReflSequent_mem_refl_not_assumption :
    deltaReflSequent ∈ reflexivitySet paperEnv \ assumptionSet paperEnv ∧
    ∃ M : CoqTerm, CICDerivable paperEnv deltaReflSequent.hypTypes M deltaReflSequent.goal := by
  have hvc : CICValidCtx paperEnv [] := .nil
  have hnotc : CICDerivable paperEnv [] (.const .not) (Term.arrow (.sort .prop) (.sort .prop)) := by
    simpa using CICValidCtx.coreConst' hvc (c := .not)
      (T := Term.arrow (.sort .prop) (.sort .prop)) rfl
  have hnotT : CICDerivable paperEnv [] (mkNot mkTrue) (.sort .prop) :=
    .arrow_app hnotc (derivable_mkTrue hvc)
  have hTF : CICDerivable paperEnv [] (Term.arrow mkTrue mkFalse) (.sort .prop) :=
    .arrow_pi (coqPTS_rules_prop .prop) (derivable_mkTrue hvc) (derivable_mkFalse hvc)
  have hg : CICDerivable paperEnv [] deltaReflSequent.goal (.sort .prop) :=
    derivable_mkEq paperEnv_Prop0 hnotT hTF
  have hR : deltaReflSequent ∈ reflexivitySet paperEnv :=
    ⟨⟨.prop, hg⟩, .sort .prop, mkNot mkTrue, Term.arrow mkTrue mkFalse, paperEnv_Prop0, hnotT,
      cicConv_not_eq paperEnv mkTrue, CompatConv.refl _ _⟩
  have hnotA : deltaReflSequent ∉ assumptionSet paperEnv := fun ⟨_, _, _, hi, _⟩ ↦ by cases hi
  exact ⟨⟨hR, hnotA⟩, closesByIntuition_sound (closesByIntuition_of_auto (.reflexivity hR))⟩

/-! ### Backward Chaining & CIC Elimination Separation Proofs -/

private theorem isNF_emptyUserConst (s : String) :
    Relation.IsNormalForm (CICRed false emptyCoqEnv) (.const (.userConst s)) :=
  isNormalForm_cicRed_const (fun _ hd ↦ by cases hd with | user hu => cases hu)

private theorem isNF_emptyPx : Relation.IsNormalForm (CICRed false emptyCoqEnv) uPx :=
  isNormalForm_cicRed_app_userConst (fun _ hd ↦ by cases hd with | user hu => cases hu)
    (isNF_emptyUserConst "x")

private theorem isNF_emptyPy : Relation.IsNormalForm (CICRed false emptyCoqEnv) uPy :=
  isNormalForm_cicRed_app_userConst (fun _ hd ↦ by cases hd with | user hu => cases hu)
    (isNF_emptyUserConst "y")

private theorem isNF_emptyQx : Relation.IsNormalForm (CICRed false emptyCoqEnv) uQx :=
  isNormalForm_cicRed_app_userConst (fun _ hd ↦ by cases hd with | user hu => cases hu)
    (isNF_emptyUserConst "x")

/-- Second paper witness for $AT \setminus T$ (`main.tex:190`):
$H_1 : P\,x, H_2 : P\,x \to Q\,x \vdash Q\,x$ is closed by `auto` via `applyHyp` but not by
`trivial`. -/
theorem modusPonensSequent_mem_auto_not_trivial :
    modusPonensSequent ∈ autoSet paperEnv ∧ modusPonensSequent ∉ trivialSet paperEnv := by
  have hPQ0 : CICDerivable paperEnv [] (Term.arrow uPx uQx) (.sort .prop) :=
    .arrow_pi (coqPTS_rules_prop .prop) (paperEnv_Px .nil) (paperEnv_Qx .nil)
  have hvc1 : CICValidCtx paperEnv [Term.arrow uPx uQx] := .cons .nil hPQ0
  have hvc2 : CICValidCtx paperEnv [uPx, Term.arrow uPx uQx] := .cons hvc1 (paperEnv_Px hvc1)
  have hQx2 := paperEnv_Qx hvc2
  have hPx2 := paperEnv_Px hvc2
  have hPQ2 :
      CICDerivable paperEnv [uPx, Term.arrow uPx uQx] (Term.arrow uPx uQx) (.sort .prop) :=
    .arrow_pi (coqPTS_rules_prop .prop) hPx2 hQx2
  refine ⟨?_, ?_⟩
  · refine .applyHyp ⟨.prop, hQx2⟩ (i := 1) rfl
      (by simpa only [shift_arrow, shift_uPx, shift_uQx] using
        BetaIotaConv.refl' (Term.arrow uPx uQx))
      ⟨.prop, hPQ2⟩ (CompatConv.refl _ _) ?_
    exact .assumption ⟨⟨.prop, hPx2⟩, 0, uPx, rfl, CompatConv.refl _ _⟩
  · intro hT
    cases hT with
    | assumption ha =>
      rcases ha with ⟨_, i, A, hi, hc⟩
      rcases i with _ | _ | _
      · rcases hypTypes_pair_get0 hi with rfl
        have heq := CICConv.eq_of_isNormalForm hc (isNF_Px true) (isNF_Qx true)
        exact uPx_ne_uQx (by simpa only [shift_uPx] using heq)
      · rcases hypTypes_pair_get1 hi with rfl
        have hnf1 : Relation.IsNormalForm (CICRed true paperEnv) (Term.arrow uPx uQx) :=
          isNormalForm_cicRed_pi (isNF_Px true) (by simpa only [shift_uQx] using isNF_Qx true)
        have heq := CICConv.eq_of_isNormalForm hc hnf1 (isNF_Qx true)
        cases heq
      · exact hypTypes_pair_get_ge2 hi
    | reflexivity hr =>
      rcases hr with ⟨_, _, _, _, _, _, _, hcg⟩
      rcases reflTransGen_cicRed_mkEq (hcg.reflTransGen_of_isNormalForm_left (isNF_Qx true)) with
        ⟨_, _, _, heq⟩
      cases heq
    | verum _ hc =>
      have heq := reflTransGen_cicRed_const_eq (fun _ hd ↦ by cases hd)
        (hc.reflTransGen_of_isNormalForm_left isNF_emptyQx)
      cases heq
    | impIntro _ hc _ _ _ _ =>
      rcases reflTransGen_cicRed_pi_head (hc.reflTransGen_of_isNormalForm_left isNF_emptyQx)
        with ⟨_, _, heq⟩
      cases heq

private theorem not_mem_autoSet_falseElim : falseElimSequent ∉ autoSet paperEnv := by
  intro hAT
  cases hAT with
  | assumption ha =>
    rcases ha with ⟨_, i, A, hi, hc⟩
    rcases i with _ | _
    · rcases hypTypes_singleton_get0 hi with rfl
      have hnf1 : Relation.IsNormalForm (CICRed true paperEnv) mkFalse :=
        isNormalForm_cicRed_const (fun _ hd ↦ by cases hd)
      have heq := CICConv.eq_of_isNormalForm hc hnf1 (isNF_userConst true "A")
      cases heq
    · exact hypTypes_singleton_get_succ hi
  | reflexivity hr =>
    rcases hr with ⟨_, T, lhs, rhs, _, _, _, hcg⟩
    have hred := hcg.reflTransGen_of_isNormalForm_left (isNF_userConst true "A")
    rcases reflTransGen_cicRed_mkEq hred with ⟨_, _, _, heq⟩
    cases heq
  | verum _ hc =>
    have hred := hc.reflTransGen_of_isNormalForm_left (isNF_emptyUserConst "A")
    have heq := reflTransGen_cicRed_const_eq (fun _ hd ↦ by cases hd) hred
    cases heq
  | impIntro _ hc _ _ _ _ =>
    have hred := hc.reflTransGen_of_isNormalForm_left (isNF_emptyUserConst "A")
    rcases reflTransGen_cicRed_pi_head hred with ⟨_, _, heq⟩
    cases heq
  | andIntro _ hc _ _ _ _ =>
    have hred := hc.reflTransGen_of_isNormalForm_left (isNF_emptyUserConst "A")
    rcases reflTransGen_cicRed_mkAnd hred with ⟨_, _, heq⟩
    cases heq
  | orIntroL _ hc _ _ _ =>
    have hred := hc.reflTransGen_of_isNormalForm_left (isNF_emptyUserConst "A")
    rcases reflTransGen_cicRed_mkOr hred with ⟨_, _, heq⟩
    cases heq
  | orIntroR _ hc _ _ _ =>
    have hred := hc.reflTransGen_of_isNormalForm_left (isNF_emptyUserConst "A")
    rcases reflTransGen_cicRed_mkOr hred with ⟨_, _, heq⟩
    cases heq
  | @applyHyp _ _ i H_ty A q _ hi hc1 _ _ _ =>
    rcases i with _ | _
    · rcases hypTypes_singleton_get0 hi with rfl
      have hred := hc1.reflTransGen_of_isNormalForm_left
        (isNormalForm_cicRed_const (fun _ hd ↦ by cases hd))
      rcases reflTransGen_cicRed_pi_head hred with ⟨_, _, heq⟩
      cases heq
    · exact hypTypes_singleton_get_succ hi

/-- **`False_ind` witness**: $H : \mathrm{False} \vdash A$ lies in $I \setminus AT$. -/
theorem falseElimSequent_mem_intuition_not_auto :
    falseElimSequent ∈ intuitionSet paperEnv \ autoSet paperEnv ∧
    ∃ M : CoqTerm, CICDerivable paperEnv falseElimSequent.hypTypes M falseElimSequent.goal := by
  have hvc : CICValidCtx paperEnv [mkFalse] := .cons .nil (derivable_mkFalse .nil)
  have hI : falseElimSequent ∈ intuitionSet paperEnv :=
    .falseInd (paperEnv_A hvc) (i := 0) rfl
      (by simpa only [shift_mkFalse] using CICConv.refl' paperEnv mkFalse)
  exact ⟨⟨hI, not_mem_autoSet_falseElim⟩, closesByIntuition_sound hI⟩

private theorem betaIotaConv_of_reflTransGen {M N : CoqTerm}
    (h : Relation.ReflTransGen (CICRed false emptyCoqEnv) M N) : BetaIotaConv M N := by
  induction h with
  | refl => exact Relation.EqvGen.refl _
  | tail _ hstep ih => exact Relation.EqvGen.trans _ _ _ ih (Relation.EqvGen.rel _ _ hstep)

private theorem closesByAuto_of_betaIotaConv {env : CoqEnv} {Γ : List CoqTerm} {g g' : CoqTerm}
    (hs : ∃ s : CoqSort, CICDerivable env Γ g' (.sort s))
    (hc : BetaIotaConv g' g) (h : ClosesByAuto env Γ g) : ClosesByAuto env Γ g' := by
  have hc' : CICConv env g' g := CICConv.of_betaIotaConv env hc
  cases h with
  | assumption ha =>
    rcases ha with ⟨_, i, A, hi, hca⟩
    exact .assumption ⟨hs, i, A, hi, hca.trans hc'.symm⟩
  | reflexivity hr =>
    rcases hr with ⟨_, T, lhs, rhs, hT, hlhs, hclr, hcg⟩
    exact .reflexivity ⟨hs, T, lhs, rhs, hT, hlhs, hclr, hc'.trans hcg⟩
  | verum _ hcg => exact .verum hs (hc.trans hcg)
  | impIntro _ hcg hrul hA hB hb => exact .impIntro hs (hc.trans hcg) hrul hA hB hb
  | andIntro _ hcg hp hq h1 h2 => exact .andIntro hs (hc.trans hcg) hp hq h1 h2
  | orIntroL _ hcg hp hq h1 => exact .orIntroL hs (hc.trans hcg) hp hq h1
  | orIntroR _ hcg hp hq h2 => exact .orIntroR hs (hc.trans hcg) hp hq h2
  | applyHyp _ hi h1 hs' h2 ha => exact .applyHyp hs hi h1 hs' (h2.trans hc.symm) ha

private theorem not_mem_autoSet_of_andHyp_atom (gname : String) :
    ¬ ClosesByAuto paperEnv [mkAnd uA uB] (.const (.userConst gname)) := by
  intro hAT
  cases hAT with
  | assumption ha =>
    rcases ha with ⟨_, i, A, hi, hc⟩
    rcases i with _ | _
    · simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
      subst hi
      have hnf1 : Relation.IsNormalForm (CICRed true paperEnv) (mkAnd uA uB) :=
        isNormalForm_cicRed_mkAnd (isNF_userConst true "A") (isNF_userConst true "B")
      have heq := CICConv.eq_of_isNormalForm hc hnf1 (isNF_userConst true gname)
      cases heq
    · cases hi
  | reflexivity hr =>
    rcases hr with ⟨_, T, lhs, rhs, _, _, _, hcg⟩
    rcases reflTransGen_cicRed_mkEq
      (hcg.reflTransGen_of_isNormalForm_left (isNF_userConst true gname)) with ⟨_, _, _, heq⟩
    cases heq
  | verum _ hc =>
    have heq := reflTransGen_cicRed_const_eq (fun _ hd ↦ by cases hd)
      (hc.reflTransGen_of_isNormalForm_left (isNF_emptyUserConst gname))
    cases heq
  | impIntro _ hc _ _ _ _ =>
    rcases reflTransGen_cicRed_pi_head
      (hc.reflTransGen_of_isNormalForm_left (isNF_emptyUserConst gname)) with ⟨_, _, heq⟩
    cases heq
  | andIntro _ hc _ _ _ _ =>
    rcases reflTransGen_cicRed_mkAnd
      (hc.reflTransGen_of_isNormalForm_left (isNF_emptyUserConst gname)) with ⟨_, _, heq⟩
    cases heq
  | orIntroL _ hc _ _ _ =>
    rcases reflTransGen_cicRed_mkOr
      (hc.reflTransGen_of_isNormalForm_left (isNF_emptyUserConst gname)) with ⟨_, _, heq⟩
    cases heq
  | orIntroR _ hc _ _ _ =>
    rcases reflTransGen_cicRed_mkOr
      (hc.reflTransGen_of_isNormalForm_left (isNF_emptyUserConst gname)) with ⟨_, _, heq⟩
    cases heq
  | @applyHyp _ _ i H_ty A q _ hi hc1 _ _ _ =>
    rcases i with _ | _
    · simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
      subst hi
      have hnf : Relation.IsNormalForm (CICRed false emptyCoqEnv) (mkAnd uA uB) :=
        isNormalForm_cicRed_mkAnd (isNF_emptyUserConst "A") (isNF_emptyUserConst "B")
      rcases reflTransGen_cicRed_pi_head
        (hc1.reflTransGen_of_isNormalForm_left hnf) with ⟨_, _, heq⟩
      cases heq
    · cases hi

/-- **`and_ind` witness**: $H : A \land B \vdash B \land A$ lies in $I \setminus AT$. -/
theorem andCommSequent_mem_intuition_not_auto :
    andCommSequent ∈ intuitionSet paperEnv \ autoSet paperEnv ∧
    ∃ M : CoqTerm, CICDerivable paperEnv andCommSequent.hypTypes M andCommSequent.goal := by
  have hA0 := paperEnv_A .nil
  have hB0 := paperEnv_B .nil
  have hvc1 : CICValidCtx paperEnv [mkAnd uA uB] := .cons .nil (derivable_mkAnd hA0 hB0)
  have hvc2 : CICValidCtx paperEnv [uA, mkAnd uA uB] := .cons hvc1 (paperEnv_A hvc1)
  have hvc3 : CICValidCtx paperEnv [uB, uA, mkAnd uA uB] := .cons hvc2 (paperEnv_B hvc2)
  have hAnd := derivable_mkAnd (paperEnv_B hvc1) (paperEnv_A hvc1)
  have hI : andCommSequent ∈ intuitionSet paperEnv := by
    refine .andElim hAnd (i := 0) rfl
      (by simpa only [shift_mkAnd, shift_uA, shift_uB] using CICConv.refl' paperEnv (mkAnd uA uB))
      (paperEnv_A hvc1) (paperEnv_B hvc1) ?_
    have hAnd3 := derivable_mkAnd (paperEnv_B hvc3) (paperEnv_A hvc3)
    refine .andIntro ⟨.prop, hAnd3⟩ (CompatConv.refl _ _)
      (paperEnv_B hvc3) (paperEnv_A hvc3) ?_ ?_
    · exact .assumption ⟨⟨.prop, paperEnv_B hvc3⟩, 0, uB, rfl, CompatConv.refl _ _⟩
    · exact .assumption ⟨⟨.prop, paperEnv_A hvc3⟩, 1, uA, rfl, CompatConv.refl _ _⟩
  have hnotAT : andCommSequent ∉ autoSet paperEnv := by
    intro hAT
    cases hAT with
    | assumption ha =>
      rcases ha with ⟨_, i, A, hi, hc⟩
      rcases i with _ | _
      · rcases hypTypes_singleton_get0 hi with rfl
        have hnf1 : Relation.IsNormalForm (CICRed true paperEnv) (mkAnd uA uB) :=
          isNormalForm_cicRed_mkAnd (isNF_userConst true "A") (isNF_userConst true "B")
        have hnf2 : Relation.IsNormalForm (CICRed true paperEnv) (mkAnd uB uA) :=
          isNormalForm_cicRed_mkAnd (isNF_userConst true "B") (isNF_userConst true "A")
        have heq := CICConv.eq_of_isNormalForm hc hnf1 hnf2
        exact mkAnd_uA_uB_ne (by simpa only [shift_mkAnd, shift_uA, shift_uB] using heq)
      · exact hypTypes_singleton_get_succ hi
    | reflexivity hr =>
      rcases hr with ⟨_, T, lhs, rhs, _, _, _, hcg⟩
      have hnf : Relation.IsNormalForm (CICRed true paperEnv) (mkAnd uB uA) :=
        isNormalForm_cicRed_mkAnd (isNF_userConst true "B") (isNF_userConst true "A")
      rcases reflTransGen_cicRed_mkEq (hcg.reflTransGen_of_isNormalForm_left hnf) with
        ⟨_, _, _, heq⟩
      cases heq
    | verum _ hc =>
      have hnf : Relation.IsNormalForm (CICRed false emptyCoqEnv) (mkAnd uB uA) :=
        isNormalForm_cicRed_mkAnd (isNF_emptyUserConst "B") (isNF_emptyUserConst "A")
      have heq := reflTransGen_cicRed_const_eq (fun _ hd ↦ by cases hd)
        (hc.reflTransGen_of_isNormalForm_left hnf)
      cases heq
    | impIntro _ hc _ _ _ _ =>
      have hnf : Relation.IsNormalForm (CICRed false emptyCoqEnv) (mkAnd uB uA) :=
        isNormalForm_cicRed_mkAnd (isNF_emptyUserConst "B") (isNF_emptyUserConst "A")
      rcases reflTransGen_cicRed_pi_head (hc.reflTransGen_of_isNormalForm_left hnf) with
        ⟨_, _, heq⟩
      cases heq
    | @andIntro _ _ p q _ hc _ _ hp _ =>
      have hnf : Relation.IsNormalForm (CICRed false emptyCoqEnv) (mkAnd uB uA) :=
        isNormalForm_cicRed_mkAnd (isNF_emptyUserConst "B") (isNF_emptyUserConst "A")
      have hred := hc.reflTransGen_of_isNormalForm_left hnf
      rcases reflTransGen_cicRed_mkAnd_inj hred with ⟨hp_red, _⟩
      have hpb : BetaIotaConv uB p := (betaIotaConv_of_reflTransGen hp_red).symm
      exact not_mem_autoSet_of_andHyp_atom "B"
        (closesByAuto_of_betaIotaConv ⟨.prop, paperEnv_B hvc1⟩ hpb hp)
    | orIntroL _ hc _ _ _ =>
      have hnf : Relation.IsNormalForm (CICRed false emptyCoqEnv) (mkAnd uB uA) :=
        isNormalForm_cicRed_mkAnd (isNF_emptyUserConst "B") (isNF_emptyUserConst "A")
      rcases reflTransGen_cicRed_mkOr (hc.reflTransGen_of_isNormalForm_left hnf) with
        ⟨_, _, heq⟩
      cases heq
    | orIntroR _ hc _ _ _ =>
      have hnf : Relation.IsNormalForm (CICRed false emptyCoqEnv) (mkAnd uB uA) :=
        isNormalForm_cicRed_mkAnd (isNF_emptyUserConst "B") (isNF_emptyUserConst "A")
      rcases reflTransGen_cicRed_mkOr (hc.reflTransGen_of_isNormalForm_left hnf) with
        ⟨_, _, heq⟩
      cases heq
    | @applyHyp _ _ i H_ty A q _ hi hc1 _ _ _ =>
      rcases i with _ | _
      · rcases hypTypes_singleton_get0 hi with rfl
        have hnf : Relation.IsNormalForm (CICRed false emptyCoqEnv) (mkAnd uA uB) :=
          isNormalForm_cicRed_mkAnd (isNF_emptyUserConst "A") (isNF_emptyUserConst "B")
        rcases reflTransGen_cicRed_pi_head (hc1.reflTransGen_of_isNormalForm_left hnf) with
          ⟨_, _, heq⟩
        cases heq
      · exact hypTypes_singleton_get_succ hi
  exact ⟨⟨hI, hnotAT⟩, closesByIntuition_sound hI⟩

private theorem not_mem_autoSet_of_orHyp_atom (gname : String) :
    ¬ ClosesByAuto paperEnv [mkOr uA uB] (.const (.userConst gname)) := by
  intro hAT
  cases hAT with
  | assumption ha =>
    rcases ha with ⟨_, i, A, hi, hc⟩
    rcases i with _ | _
    · simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
      subst hi
      have hnf1 : Relation.IsNormalForm (CICRed true paperEnv) (mkOr uA uB) :=
        isNormalForm_cicRed_mkOr (isNF_userConst true "A") (isNF_userConst true "B")
      have heq := CICConv.eq_of_isNormalForm hc hnf1 (isNF_userConst true gname)
      cases heq
    · cases hi
  | reflexivity hr =>
    rcases hr with ⟨_, T, lhs, rhs, _, _, _, hcg⟩
    rcases reflTransGen_cicRed_mkEq
      (hcg.reflTransGen_of_isNormalForm_left (isNF_userConst true gname)) with ⟨_, _, _, heq⟩
    cases heq
  | verum _ hc =>
    have heq := reflTransGen_cicRed_const_eq (fun _ hd ↦ by cases hd)
      (hc.reflTransGen_of_isNormalForm_left (isNF_emptyUserConst gname))
    cases heq
  | impIntro _ hc _ _ _ _ =>
    rcases reflTransGen_cicRed_pi_head
      (hc.reflTransGen_of_isNormalForm_left (isNF_emptyUserConst gname)) with ⟨_, _, heq⟩
    cases heq
  | andIntro _ hc _ _ _ _ =>
    rcases reflTransGen_cicRed_mkAnd
      (hc.reflTransGen_of_isNormalForm_left (isNF_emptyUserConst gname)) with ⟨_, _, heq⟩
    cases heq
  | orIntroL _ hc _ _ _ =>
    rcases reflTransGen_cicRed_mkOr
      (hc.reflTransGen_of_isNormalForm_left (isNF_emptyUserConst gname)) with ⟨_, _, heq⟩
    cases heq
  | orIntroR _ hc _ _ _ =>
    rcases reflTransGen_cicRed_mkOr
      (hc.reflTransGen_of_isNormalForm_left (isNF_emptyUserConst gname)) with ⟨_, _, heq⟩
    cases heq
  | @applyHyp _ _ i H_ty A q _ hi hc1 _ _ _ =>
    rcases i with _ | _
    · simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
      subst hi
      have hnf : Relation.IsNormalForm (CICRed false emptyCoqEnv) (mkOr uA uB) :=
        isNormalForm_cicRed_mkOr (isNF_emptyUserConst "A") (isNF_emptyUserConst "B")
      rcases reflTransGen_cicRed_pi_head
        (hc1.reflTransGen_of_isNormalForm_left hnf) with ⟨_, _, heq⟩
      cases heq
    · cases hi

/-- **`or_ind` witness**: $H : A \lor B \vdash B \lor A$ lies in $I \setminus AT$. -/
theorem orCommSequent_mem_intuition_not_auto :
    orCommSequent ∈ intuitionSet paperEnv \ autoSet paperEnv ∧
    ∃ M : CoqTerm, CICDerivable paperEnv orCommSequent.hypTypes M orCommSequent.goal := by
  have hA0 := paperEnv_A .nil
  have hB0 := paperEnv_B .nil
  have hvc1 : CICValidCtx paperEnv [mkOr uA uB] := .cons .nil (derivable_mkOr hA0 hB0)
  have hvcA : CICValidCtx paperEnv [uA, mkOr uA uB] := .cons hvc1 (paperEnv_A hvc1)
  have hvcB : CICValidCtx paperEnv [uB, mkOr uA uB] := .cons hvc1 (paperEnv_B hvc1)
  have hOr := derivable_mkOr (paperEnv_B hvc1) (paperEnv_A hvc1)
  have hI : orCommSequent ∈ intuitionSet paperEnv := by
    refine .orElim hOr (i := 0) rfl
      (by simpa only [shift_mkOr, shift_uA, shift_uB] using CICConv.refl' paperEnv (mkOr uA uB))
      (paperEnv_A hvc1) (paperEnv_B hvc1) ?_ ?_
    · refine .orIntroR ⟨.prop, derivable_mkOr (paperEnv_B hvcA) (paperEnv_A hvcA)⟩
        (CompatConv.refl _ _) (paperEnv_B hvcA) (paperEnv_A hvcA) ?_
      exact .assumption ⟨⟨.prop, paperEnv_A hvcA⟩, 0, uA, rfl, CompatConv.refl _ _⟩
    · refine .orIntroL ⟨.prop, derivable_mkOr (paperEnv_B hvcB) (paperEnv_A hvcB)⟩
        (CompatConv.refl _ _) (paperEnv_B hvcB) (paperEnv_A hvcB) ?_
      exact .assumption ⟨⟨.prop, paperEnv_B hvcB⟩, 0, uB, rfl, CompatConv.refl _ _⟩
  have hnotAT : orCommSequent ∉ autoSet paperEnv := by
    intro hAT
    cases hAT with
    | assumption ha =>
      rcases ha with ⟨_, i, A, hi, hc⟩
      rcases i with _ | _
      · rcases hypTypes_singleton_get0 hi with rfl
        have hnf1 : Relation.IsNormalForm (CICRed true paperEnv) (mkOr uA uB) :=
          isNormalForm_cicRed_mkOr (isNF_userConst true "A") (isNF_userConst true "B")
        have hnf2 : Relation.IsNormalForm (CICRed true paperEnv) (mkOr uB uA) :=
          isNormalForm_cicRed_mkOr (isNF_userConst true "B") (isNF_userConst true "A")
        have heq := CICConv.eq_of_isNormalForm hc hnf1 hnf2
        exact mkOr_uA_uB_ne (by simpa only [shift_mkOr, shift_uA, shift_uB] using heq)
      · exact hypTypes_singleton_get_succ hi
    | reflexivity hr =>
      rcases hr with ⟨_, T, lhs, rhs, _, _, _, hcg⟩
      have hnf : Relation.IsNormalForm (CICRed true paperEnv) (mkOr uB uA) :=
        isNormalForm_cicRed_mkOr (isNF_userConst true "B") (isNF_userConst true "A")
      rcases reflTransGen_cicRed_mkEq (hcg.reflTransGen_of_isNormalForm_left hnf) with
        ⟨_, _, _, heq⟩
      cases heq
    | verum _ hc =>
      have hnf : Relation.IsNormalForm (CICRed false emptyCoqEnv) (mkOr uB uA) :=
        isNormalForm_cicRed_mkOr (isNF_emptyUserConst "B") (isNF_emptyUserConst "A")
      have heq := reflTransGen_cicRed_const_eq (fun _ hd ↦ by cases hd)
        (hc.reflTransGen_of_isNormalForm_left hnf)
      cases heq
    | impIntro _ hc _ _ _ _ =>
      have hnf : Relation.IsNormalForm (CICRed false emptyCoqEnv) (mkOr uB uA) :=
        isNormalForm_cicRed_mkOr (isNF_emptyUserConst "B") (isNF_emptyUserConst "A")
      rcases reflTransGen_cicRed_pi_head (hc.reflTransGen_of_isNormalForm_left hnf) with
        ⟨_, _, heq⟩
      cases heq
    | andIntro _ hc _ _ _ _ =>
      have hnf : Relation.IsNormalForm (CICRed false emptyCoqEnv) (mkOr uB uA) :=
        isNormalForm_cicRed_mkOr (isNF_emptyUserConst "B") (isNF_emptyUserConst "A")
      rcases reflTransGen_cicRed_mkAnd (hc.reflTransGen_of_isNormalForm_left hnf) with
        ⟨_, _, heq⟩
      cases heq
    | @orIntroL _ _ p q _ hc _ _ hp =>
      have hnf : Relation.IsNormalForm (CICRed false emptyCoqEnv) (mkOr uB uA) :=
        isNormalForm_cicRed_mkOr (isNF_emptyUserConst "B") (isNF_emptyUserConst "A")
      rcases reflTransGen_cicRed_mkOr_inj (hc.reflTransGen_of_isNormalForm_left hnf) with
        ⟨hp_red, _⟩
      have hpb : BetaIotaConv uB p := (betaIotaConv_of_reflTransGen hp_red).symm
      exact not_mem_autoSet_of_orHyp_atom "B"
        (closesByAuto_of_betaIotaConv ⟨.prop, paperEnv_B hvc1⟩ hpb hp)
    | @orIntroR _ _ p q _ hc _ _ hq =>
      have hnf : Relation.IsNormalForm (CICRed false emptyCoqEnv) (mkOr uB uA) :=
        isNormalForm_cicRed_mkOr (isNF_emptyUserConst "B") (isNF_emptyUserConst "A")
      rcases reflTransGen_cicRed_mkOr_inj (hc.reflTransGen_of_isNormalForm_left hnf) with
        ⟨_, hq_red⟩
      have hqa : BetaIotaConv uA q := (betaIotaConv_of_reflTransGen hq_red).symm
      exact not_mem_autoSet_of_orHyp_atom "A"
        (closesByAuto_of_betaIotaConv ⟨.prop, paperEnv_A hvc1⟩ hqa hq)
    | @applyHyp _ _ i H_ty A q _ hi hc1 _ _ _ =>
      rcases i with _ | _
      · rcases hypTypes_singleton_get0 hi with rfl
        have hnf : Relation.IsNormalForm (CICRed false emptyCoqEnv) (mkOr uA uB) :=
          isNormalForm_cicRed_mkOr (isNF_emptyUserConst "A") (isNF_emptyUserConst "B")
        rcases reflTransGen_cicRed_pi_head (hc1.reflTransGen_of_isNormalForm_left hnf) with
          ⟨_, _, heq⟩
        cases heq
      · exact hypTypes_singleton_get_succ hi
  exact ⟨⟨hI, hnotAT⟩, closesByIntuition_sound hI⟩

/-- **`eq_ind` Leibniz equality rewriting witness** (modeling extension beyond standard Coq
`intuition`): $H_1 : x =_{\mathrm{nat}} y, H_2 : P\,x \vdash P\,y$ lies in $I \setminus AT$. -/
theorem eqRewriteSequent_mem_intuition_not_auto :
    eqRewriteSequent ∈ intuitionSet paperEnv \ autoSet paperEnv ∧
    ∃ M : CoqTerm,
      CICDerivable paperEnv eqRewriteSequent.hypTypes M eqRewriteSequent.goal := by
  have hvc1 : CICValidCtx paperEnv [uPx] := .cons .nil (paperEnv_Px .nil)
  have heq_ty1 : CICDerivable paperEnv [uPx] (mkEq (.const .nat) ux uy) (.sort .prop) :=
    derivable_mkEq (paperEnv_nat hvc1) (paperEnv_x hvc1) (paperEnv_y hvc1)
  have hvc2 : CICValidCtx paperEnv [mkEq (.const .nat) ux uy, uPx] := .cons hvc1 heq_ty1
  have hI : eqRewriteSequent ∈ intuitionSet paperEnv := by
    refine .eqElim (paperEnv_Py hvc2) (i := 0) rfl
      (by simpa only [shift_mkEq, shift_const, shift_ux, shift_uy] using
        CICConv.refl' paperEnv (mkEq (.const .nat) ux uy))
      (paperEnv_nat hvc2) (paperEnv_x hvc2) (paperEnv_y hvc2) (paperEnv_P hvc2)
      (CompatConv.refl _ _) ?_
    exact .assumption ⟨⟨.prop, paperEnv_Px hvc2⟩, 1, uPx, rfl, CompatConv.refl _ _⟩
  have hnotAT : eqRewriteSequent ∉ autoSet paperEnv := by
    intro hAT
    cases hAT with
    | assumption ha =>
      rcases ha with ⟨_, i, A, hi, hc⟩
      rcases i with _ | _ | _
      · rcases hypTypes_pair_get0 hi with rfl
        have hnf1 : Relation.IsNormalForm (CICRed true paperEnv) (mkEq (.const .nat) ux uy) :=
          isNormalForm_cicRed_mkEq (isNF_nat true) (isNF_userConst true "x")
            (isNF_userConst true "y")
        have heq := CICConv.eq_of_isNormalForm hc hnf1 (isNF_Py true)
        cases heq
      · rcases hypTypes_pair_get1 hi with rfl
        have heq := CICConv.eq_of_isNormalForm hc (isNF_Px true) (isNF_Py true)
        exact uPx_ne_uPy (by simpa only [shift_uPx] using heq)
      · exact hypTypes_pair_get_ge2 hi
    | reflexivity hr =>
      rcases hr with ⟨_, T, lhs, rhs, _, _, _, hcg⟩
      rcases reflTransGen_cicRed_mkEq (hcg.reflTransGen_of_isNormalForm_left (isNF_Py true)) with
        ⟨_, _, _, heq⟩
      cases heq
    | verum _ hc =>
      have heq := reflTransGen_cicRed_const_eq (fun _ hd ↦ by cases hd)
        (hc.reflTransGen_of_isNormalForm_left isNF_emptyPy)
      cases heq
    | impIntro _ hc _ _ _ _ =>
      rcases reflTransGen_cicRed_pi_head (hc.reflTransGen_of_isNormalForm_left isNF_emptyPy)
        with ⟨_, _, heq⟩
      cases heq
    | andIntro _ hc _ _ _ _ =>
      rcases reflTransGen_cicRed_mkAnd (hc.reflTransGen_of_isNormalForm_left isNF_emptyPy)
        with ⟨_, _, heq⟩
      cases heq
    | orIntroL _ hc _ _ _ =>
      rcases reflTransGen_cicRed_mkOr (hc.reflTransGen_of_isNormalForm_left isNF_emptyPy)
        with ⟨_, _, heq⟩
      cases heq
    | orIntroR _ hc _ _ _ =>
      rcases reflTransGen_cicRed_mkOr (hc.reflTransGen_of_isNormalForm_left isNF_emptyPy)
        with ⟨_, _, heq⟩
      cases heq
    | @applyHyp _ _ i H_ty A q _ hi hc1 _ _ _ =>
      rcases i with _ | _ | _
      · rcases hypTypes_pair_get0 hi with rfl
        have hnf : Relation.IsNormalForm (CICRed false emptyCoqEnv) (mkEq (.const .nat) ux uy) :=
          isNormalForm_cicRed_mkEq (isNormalForm_cicRed_const (fun _ hd ↦ by cases hd))
            (isNF_emptyUserConst "x") (isNF_emptyUserConst "y")
        rcases reflTransGen_cicRed_pi_head (hc1.reflTransGen_of_isNormalForm_left hnf) with
          ⟨_, _, heq⟩
        cases heq
      · rcases hypTypes_pair_get1 hi with rfl
        rcases reflTransGen_cicRed_pi_head (hc1.reflTransGen_of_isNormalForm_left isNF_emptyPx)
          with ⟨_, _, heq⟩
        cases heq
      · exact hypTypes_pair_get_ge2 hi
  exact ⟨⟨hI, hnotAT⟩, closesByIntuition_sound hI⟩

/-! ### Non-Collapse Regression Witnesses for `auto` and `orthogonalize` -/

private theorem reflTransGen_cicRed_pi_aux {allowDelta : Bool} {env : CoqEnv}
    {A₁ B₁ P : CoqTerm}
    (h : Relation.ReflTransGen (CICRed allowDelta env) (.pi A₁ B₁) P) :
    ∃ A' B', P = .pi A' B' ∧
      Relation.ReflTransGen (CICRed allowDelta env) A₁ A' ∧
      Relation.ReflTransGen (CICRed allowDelta env) B₁ B' := by
  induction h with
  | refl => exact ⟨A₁, B₁, rfl, .refl, .refl⟩
  | @tail b d _ hbd ih =>
    rcases ih with ⟨A', B', rfl, hA, hB⟩
    rcases hbd with hb | hc
    · cases hb with
      | piDom hb' => exact ⟨_, B', rfl, hA.tail (Or.inl hb'), hB⟩
      | piBody hb' => exact ⟨A', _, rfl, hA, hB.tail (Or.inl hb')⟩
    · cases hc with
      | step hs =>
        cases hs with
        | iota hi => cases hi
      | piDom hc' => exact ⟨_, B', rfl, hA.tail (Or.inr hc'), hB⟩
      | piBody hc' => exact ⟨A', _, rfl, hA, hB.tail (Or.inr hc')⟩

private theorem not_closesByAuto_iffSelf_of_impIff :
    ¬ ClosesByAuto paperEnv [Term.arrow (mkIff uA uA) uB] (mkIff uA uA) := by
  intro hAT
  have hnf0 : Relation.IsNormalForm (CICRed false emptyCoqEnv) (mkIff uA uA) :=
    isNormalForm_betaIota_mkIff (isNF_emptyUserConst "A") (isNF_emptyUserConst "A")
  cases hAT with
  | assumption ha =>
    rcases ha with ⟨_, i, A, hi, hc⟩
    rcases i with _ | _
    · simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
      subst hi
      have hiffDelta :
          CICConv paperEnv (mkIff uA uA) (mkAnd (Term.arrow uA uA) (Term.arrow uA uA)) :=
        cicConv_iff_mkAnd paperEnv uA uA
      have hpiConv : CICConv paperEnv
          (Term.arrow (mkAnd (Term.arrow uA uA) (Term.arrow uA uA)) uB)
          (mkAnd (Term.arrow uA uA) (Term.arrow uA uA)) := by
        have h1 : CICConv paperEnv
            (Term.arrow (mkAnd (Term.arrow uA uA) (Term.arrow uA uA)) uB)
            (Term.arrow (mkIff uA uA) uB) :=
          CompatConv.piDom (CompatConv.symm hiffDelta)
        have h2 : CICConv paperEnv (Term.arrow (mkIff uA uA) uB) (mkIff uA uA) := by
          simpa only [Term.arrow, shift_pi, shift_mkIff, shift_uA, shift_uB] using hc
        exact h1.trans (h2.trans hiffDelta)
      have hnfAA : Relation.IsNormalForm (CICRed true paperEnv) (Term.arrow uA uA) :=
        isNF_arrow true (isNF_userConst true "A") (isNF_userConst true "A")
      have hnfAnd : Relation.IsNormalForm (CICRed true paperEnv)
          (mkAnd (Term.arrow uA uA) (Term.arrow uA uA)) :=
        isNormalForm_cicRed_mkAnd hnfAA hnfAA
      have hnfPi : Relation.IsNormalForm (CICRed true paperEnv)
          (Term.arrow (mkAnd (Term.arrow uA uA) (Term.arrow uA uA)) uB) :=
        isNF_arrow true hnfAnd (isNF_userConst true "B")
      have heq := CICConv.eq_of_isNormalForm hpiConv hnfPi hnfAnd
      cases heq
    · cases hi
  | reflexivity hr =>
    rcases hr with ⟨_, T, lhs, rhs, _, _, _, hcg⟩
    have hiffDelta :
        CICConv paperEnv (mkIff uA uA) (mkAnd (Term.arrow uA uA) (Term.arrow uA uA)) :=
      cicConv_iff_mkAnd paperEnv uA uA
    have hnfAA : Relation.IsNormalForm (CICRed true paperEnv) (Term.arrow uA uA) :=
      isNF_arrow true (isNF_userConst true "A") (isNF_userConst true "A")
    have hnfAnd : Relation.IsNormalForm (CICRed true paperEnv)
        (mkAnd (Term.arrow uA uA) (Term.arrow uA uA)) :=
      isNormalForm_cicRed_mkAnd hnfAA hnfAA
    have hconv : CICConv paperEnv (mkAnd (Term.arrow uA uA) (Term.arrow uA uA)) (mkEq T lhs rhs) :=
      (CompatConv.symm hiffDelta).trans hcg
    rcases reflTransGen_cicRed_mkEq (hconv.reflTransGen_of_isNormalForm_left hnfAnd) with
      ⟨_, _, _, heq⟩
    cases heq
  | verum _ hc =>
    have heq := reflTransGen_cicRed_const_eq (fun _ hd ↦ by cases hd)
      (hc.reflTransGen_of_isNormalForm_left hnf0)
    cases heq
  | impIntro _ hc _ _ _ _ =>
    rcases reflTransGen_cicRed_pi_head (hc.reflTransGen_of_isNormalForm_left hnf0) with
      ⟨_, _, heq⟩
    cases heq
  | andIntro _ hc _ _ _ _ =>
    rcases reflTransGen_cicRed_mkAnd (hc.reflTransGen_of_isNormalForm_left hnf0) with
      ⟨_, _, heq⟩
    cases heq
  | orIntroL _ hc _ _ _ =>
    rcases reflTransGen_cicRed_mkOr (hc.reflTransGen_of_isNormalForm_left hnf0) with
      ⟨_, _, heq⟩
    cases heq
  | orIntroR _ hc _ _ _ =>
    rcases reflTransGen_cicRed_mkOr (hc.reflTransGen_of_isNormalForm_left hnf0) with
      ⟨_, _, heq⟩
    cases heq
  | @applyHyp _ _ i H_ty A q _ hi hc1 _ hc2 _ =>
    rcases i with _ | _
    · simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
      subst hi
      have hnfHyp :
          Relation.IsNormalForm (CICRed false emptyCoqEnv) (Term.arrow (mkIff uA uA) uB) :=
        isNormalForm_cicRed_pi hnf0 (by simpa only [shift_uB] using isNF_emptyUserConst "B")
      have hc1' : BetaIotaConv (Term.arrow (mkIff uA uA) uB) (A.arrow q) := by
        simpa only [Term.arrow, shift_pi, shift_mkIff, shift_uA, shift_uB] using hc1
      rcases reflTransGen_cicRed_pi_aux (hc1'.reflTransGen_of_isNormalForm_left hnfHyp) with
        ⟨_, B', heqPi, _, hB⟩
      injection heqPi with _ hBeq
      rw [← hBeq, shift_uB] at hB
      have hqB : BetaIotaConv (shift 1 0 q) uB := betaIotaConv_of_reflTransGen hB
      have hqIff : BetaIotaConv (shift 1 0 q) (mkIff uA uA) := by
        simpa only [shift_mkIff, shift_uA] using betaIotaConv_shift 1 0 hc2
      have heq := BetaIotaConv.eq_of_isNormalForm (hqB.symm.trans hqIff)
        (isNF_emptyUserConst "B") hnf0
      cases heq
    · cases hi

/-- Non-collapse regression witness: `H : (A ↔ A) → B ⊢ B` is NOT closed by `auto`, and
`orthogonalize` preserves `"intuition"` rather than misclassifying it as `"auto"`. -/
theorem impIffArrow_not_mem_autoSet :
    let s : CICSequent := { hyps := [("H", Term.arrow (mkIff uA uA) uB)], goal := uB }
    s ∉ autoSet paperEnv ∧ orthogonalize paperEnv s "intuition" = "intuition" := by
  intro s
  have hnotAT : s ∉ autoSet paperEnv := by
    intro hAT
    cases hAT with
    | assumption ha =>
      rcases ha with ⟨_, i, A, hi, hc⟩
      rcases i with _ | _
      · rcases hypTypes_singleton_get0 hi with rfl
        have hiffDelta :
            CICConv paperEnv (mkIff uA uA) (mkAnd (Term.arrow uA uA) (Term.arrow uA uA)) :=
          cicConv_iff_mkAnd paperEnv uA uA
        have hpiConv : CICConv paperEnv
            (Term.arrow (mkAnd (Term.arrow uA uA) (Term.arrow uA uA)) uB) uB := by
          have h1 : CICConv paperEnv
              (Term.arrow (mkAnd (Term.arrow uA uA) (Term.arrow uA uA)) uB)
              (Term.arrow (mkIff uA uA) uB) :=
            CompatConv.piDom (CompatConv.symm hiffDelta)
          have h2 : CICConv paperEnv (Term.arrow (mkIff uA uA) uB) uB := by
            simpa only [Term.arrow, shift_pi, shift_mkIff, shift_uA, shift_uB] using hc
          exact h1.trans h2
        have hnfAA : Relation.IsNormalForm (CICRed true paperEnv) (Term.arrow uA uA) :=
          isNF_arrow true (isNF_userConst true "A") (isNF_userConst true "A")
        have hnfAnd : Relation.IsNormalForm (CICRed true paperEnv)
            (mkAnd (Term.arrow uA uA) (Term.arrow uA uA)) :=
          isNormalForm_cicRed_mkAnd hnfAA hnfAA
        have hnfPi : Relation.IsNormalForm (CICRed true paperEnv)
            (Term.arrow (mkAnd (Term.arrow uA uA) (Term.arrow uA uA)) uB) :=
          isNF_arrow true hnfAnd (isNF_userConst true "B")
        have heq := CICConv.eq_of_isNormalForm hpiConv hnfPi (isNF_userConst true "B")
        cases heq
      · exact hypTypes_singleton_get_succ hi
    | reflexivity hr =>
      rcases hr with ⟨_, T, lhs, rhs, _, _, _, hcg⟩
      rcases reflTransGen_cicRed_mkEq
        (hcg.reflTransGen_of_isNormalForm_left (isNF_userConst true "B")) with ⟨_, _, _, heq⟩
      cases heq
    | verum _ hc =>
      have heq := reflTransGen_cicRed_const_eq (fun _ hd ↦ by cases hd)
        (hc.reflTransGen_of_isNormalForm_left (isNF_emptyUserConst "B"))
      cases heq
    | impIntro _ hc _ _ _ _ =>
      rcases reflTransGen_cicRed_pi_head
        (hc.reflTransGen_of_isNormalForm_left (isNF_emptyUserConst "B")) with ⟨_, _, heq⟩
      cases heq
    | andIntro _ hc _ _ _ _ =>
      rcases reflTransGen_cicRed_mkAnd
        (hc.reflTransGen_of_isNormalForm_left (isNF_emptyUserConst "B")) with ⟨_, _, heq⟩
      cases heq
    | orIntroL _ hc _ _ _ =>
      rcases reflTransGen_cicRed_mkOr
        (hc.reflTransGen_of_isNormalForm_left (isNF_emptyUserConst "B")) with ⟨_, _, heq⟩
      cases heq
    | orIntroR _ hc _ _ _ =>
      rcases reflTransGen_cicRed_mkOr
        (hc.reflTransGen_of_isNormalForm_left (isNF_emptyUserConst "B")) with ⟨_, _, heq⟩
      cases heq
    | @applyHyp _ _ i H_ty A q _ hi hc1 _ _ hA =>
      rcases i with _ | _
      · rcases hypTypes_singleton_get0 hi with rfl
        have hnf0 : Relation.IsNormalForm (CICRed false emptyCoqEnv) (mkIff uA uA) :=
          isNormalForm_betaIota_mkIff (isNF_emptyUserConst "A") (isNF_emptyUserConst "A")
        have hnfHyp :
            Relation.IsNormalForm (CICRed false emptyCoqEnv) (Term.arrow (mkIff uA uA) uB) :=
          isNormalForm_cicRed_pi hnf0 (by simpa only [shift_uB] using isNF_emptyUserConst "B")
        have hc1' : BetaIotaConv (Term.arrow (mkIff uA uA) uB) (A.arrow q) := by
          simpa only [Term.arrow, shift_pi, shift_mkIff, shift_uA, shift_uB] using hc1
        rcases reflTransGen_cicRed_pi_aux (hc1'.reflTransGen_of_isNormalForm_left hnfHyp) with
          ⟨A', _, heqPi, hAred, _⟩
        injection heqPi with hAeq _
        rw [← hAeq] at hAred
        have hAconv : BetaIotaConv (mkIff uA uA) A :=
          Relation.EqvGen.symm _ _ (betaIotaConv_of_reflTransGen hAred)
        have hvc : CICValidCtx paperEnv [Term.arrow (mkIff uA uA) uB] := by
          have hiffc : CICDerivable paperEnv [] (.const .iff)
              (Term.arrow (.sort .prop) (Term.arrow (.sort .prop) (.sort .prop))) := by
            simpa using CICValidCtx.coreConst' .nil (c := .iff) (T := _) rfl
          have hiffAA : CICDerivable paperEnv [] (mkIff uA uA) (.sort .prop) :=
            .arrow_app (.arrow_app hiffc (paperEnv_A .nil)) (paperEnv_A .nil)
          exact .cons .nil (.arrow_pi (coqPTS_rules_prop .prop) hiffAA (paperEnv_B .nil))
        have hiffc' : CICDerivable paperEnv [Term.arrow (mkIff uA uA) uB] (.const .iff)
            (Term.arrow (.sort .prop) (Term.arrow (.sort .prop) (.sort .prop))) := by
          simpa using CICValidCtx.coreConst' hvc (c := .iff) (T := _) rfl
        have hiffAA' : CICDerivable paperEnv [Term.arrow (mkIff uA uA) uB] (mkIff uA uA)
            (.sort .prop) :=
          .arrow_app (.arrow_app hiffc' (paperEnv_A hvc)) (paperEnv_A hvc)
        exact not_closesByAuto_iffSelf_of_impIff
          (closesByAuto_of_betaIotaConv ⟨.prop, hiffAA'⟩ hAconv hA)
      · exact hypTypes_singleton_get_succ hi
  exact ⟨hnotAT, orthogonalize_of_not_mem_autoSet "intuition" hnotAT⟩

private theorem not_closesByAuto_falseHyp_uPx :
    ¬ ClosesByAuto paperEnv [mkFalse, Term.arrow uPx uQx] uPx := by
  intro hAT
  cases hAT with
  | assumption ha =>
    rcases ha with ⟨_, i, A, hi, hc⟩
    rcases i with _ | _ | _
    · simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
      subst hi
      have hnf1 : Relation.IsNormalForm (CICRed true paperEnv) mkFalse :=
        isNormalForm_cicRed_const (fun _ hd ↦ by cases hd)
      have heq := CICConv.eq_of_isNormalForm hc hnf1 (isNF_Px true)
      cases heq
    · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hi
      subst hi
      have hnf1 : Relation.IsNormalForm (CICRed true paperEnv) (Term.arrow uPx uQx) :=
        isNormalForm_cicRed_pi (isNF_Px true) (by simpa only [shift_uQx] using isNF_Qx true)
      have hc' : CICConv paperEnv (Term.arrow uPx uQx) uPx := by
        simpa only [Term.arrow, shift_pi, shift_uPx, shift_uQx] using hc
      have heq := CICConv.eq_of_isNormalForm hc' hnf1 (isNF_Px true)
      cases heq
    · cases hi
  | reflexivity hr =>
    rcases hr with ⟨_, T, lhs, rhs, _, _, _, hcg⟩
    rcases reflTransGen_cicRed_mkEq (hcg.reflTransGen_of_isNormalForm_left (isNF_Px true)) with
      ⟨_, _, _, heq⟩
    cases heq
  | verum _ hc =>
    have heq := reflTransGen_cicRed_const_eq (fun _ hd ↦ by cases hd)
      (hc.reflTransGen_of_isNormalForm_left isNF_emptyPx)
    cases heq
  | impIntro _ hc _ _ _ _ =>
    rcases reflTransGen_cicRed_pi_head (hc.reflTransGen_of_isNormalForm_left isNF_emptyPx)
      with ⟨_, _, heq⟩
    cases heq
  | andIntro _ hc _ _ _ _ =>
    rcases reflTransGen_cicRed_mkAnd (hc.reflTransGen_of_isNormalForm_left isNF_emptyPx)
      with ⟨_, _, heq⟩
    cases heq
  | orIntroL _ hc _ _ _ =>
    rcases reflTransGen_cicRed_mkOr (hc.reflTransGen_of_isNormalForm_left isNF_emptyPx)
      with ⟨_, _, heq⟩
    cases heq
  | orIntroR _ hc _ _ _ =>
    rcases reflTransGen_cicRed_mkOr (hc.reflTransGen_of_isNormalForm_left isNF_emptyPx)
      with ⟨_, _, heq⟩
    cases heq
  | @applyHyp _ _ i H_ty A q _ hi hc1 _ hc2 _ =>
    rcases i with _ | _ | _
    · simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
      subst hi
      have hnf : Relation.IsNormalForm (CICRed false emptyCoqEnv) mkFalse :=
        isNormalForm_cicRed_const (fun _ hd ↦ by cases hd)
      rcases reflTransGen_cicRed_pi_head (hc1.reflTransGen_of_isNormalForm_left hnf) with
        ⟨_, _, heq⟩
      cases heq
    · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hi
      subst hi
      have hnfHyp : Relation.IsNormalForm (CICRed false emptyCoqEnv) (Term.arrow uPx uQx) :=
        isNormalForm_cicRed_pi isNF_emptyPx (by simpa only [shift_uQx] using isNF_emptyQx)
      have hc1' : BetaIotaConv (Term.arrow uPx uQx) (A.arrow q) := by
        simpa only [Term.arrow, shift_pi, shift_uPx, shift_uQx] using hc1
      rcases reflTransGen_cicRed_pi_aux (hc1'.reflTransGen_of_isNormalForm_left hnfHyp) with
        ⟨_, B', heqPi, _, hB⟩
      injection heqPi with _ hBeq
      rw [← hBeq, shift_uQx] at hB
      have hqQ : BetaIotaConv (shift 1 0 q) uQx := betaIotaConv_of_reflTransGen hB
      have hqP : BetaIotaConv (shift 1 0 q) uPx := by
        simpa only [shift_uPx] using betaIotaConv_shift 1 0 hc2
      have heq := BetaIotaConv.eq_of_isNormalForm (hqQ.symm.trans hqP) isNF_emptyQx isNF_emptyPx
      exact uPx_ne_uQx heq.symm
    · cases hi

/-- Non-collapse regression witness: `H1 : False, H2 : P x → Q x ⊢ Q x` is NOT closed by `auto`
(no `False_ind` smuggling via backward chaining). -/
theorem falseAndImp_not_mem_autoSet :
    ({ hyps := [("H1", mkFalse), ("H2", Term.arrow uPx uQx)], goal := uQx } : CICSequent) ∉
      autoSet paperEnv := by
  intro hAT
  cases hAT with
  | assumption ha =>
    rcases ha with ⟨_, i, A, hi, hc⟩
    rcases i with _ | _ | _
    · rcases hypTypes_pair_get0 hi with rfl
      have hnf1 : Relation.IsNormalForm (CICRed true paperEnv) mkFalse :=
        isNormalForm_cicRed_const (fun _ hd ↦ by cases hd)
      have heq := CICConv.eq_of_isNormalForm hc hnf1 (isNF_Qx true)
      cases heq
    · rcases hypTypes_pair_get1 hi with rfl
      have hnf1 : Relation.IsNormalForm (CICRed true paperEnv) (Term.arrow uPx uQx) :=
        isNormalForm_cicRed_pi (isNF_Px true) (by simpa only [shift_uQx] using isNF_Qx true)
      have hc' : CICConv paperEnv (Term.arrow uPx uQx) uQx := by
        simpa only [Term.arrow, shift_pi, shift_uPx, shift_uQx] using hc
      have heq := CICConv.eq_of_isNormalForm hc' hnf1 (isNF_Qx true)
      cases heq
    · exact hypTypes_pair_get_ge2 hi
  | reflexivity hr =>
    rcases hr with ⟨_, T, lhs, rhs, _, _, _, hcg⟩
    rcases reflTransGen_cicRed_mkEq (hcg.reflTransGen_of_isNormalForm_left (isNF_Qx true)) with
      ⟨_, _, _, heq⟩
    cases heq
  | verum _ hc =>
    have heq := reflTransGen_cicRed_const_eq (fun _ hd ↦ by cases hd)
      (hc.reflTransGen_of_isNormalForm_left isNF_emptyQx)
    cases heq
  | impIntro _ hc _ _ _ _ =>
    rcases reflTransGen_cicRed_pi_head (hc.reflTransGen_of_isNormalForm_left isNF_emptyQx)
      with ⟨_, _, heq⟩
    cases heq
  | andIntro _ hc _ _ _ _ =>
    rcases reflTransGen_cicRed_mkAnd (hc.reflTransGen_of_isNormalForm_left isNF_emptyQx)
      with ⟨_, _, heq⟩
    cases heq
  | orIntroL _ hc _ _ _ =>
    rcases reflTransGen_cicRed_mkOr (hc.reflTransGen_of_isNormalForm_left isNF_emptyQx)
      with ⟨_, _, heq⟩
    cases heq
  | orIntroR _ hc _ _ _ =>
    rcases reflTransGen_cicRed_mkOr (hc.reflTransGen_of_isNormalForm_left isNF_emptyQx)
      with ⟨_, _, heq⟩
    cases heq
  | @applyHyp _ _ i H_ty A q _ hi hc1 _ _ hA =>
    rcases i with _ | _ | _
    · rcases hypTypes_pair_get0 hi with rfl
      have hnf : Relation.IsNormalForm (CICRed false emptyCoqEnv) mkFalse :=
        isNormalForm_cicRed_const (fun _ hd ↦ by cases hd)
      rcases reflTransGen_cicRed_pi_head (hc1.reflTransGen_of_isNormalForm_left hnf) with
        ⟨_, _, heq⟩
      cases heq
    · rcases hypTypes_pair_get1 hi with rfl
      have hnfHyp : Relation.IsNormalForm (CICRed false emptyCoqEnv) (Term.arrow uPx uQx) :=
        isNormalForm_cicRed_pi isNF_emptyPx (by simpa only [shift_uQx] using isNF_emptyQx)
      have hc1' : BetaIotaConv (Term.arrow uPx uQx) (A.arrow q) := by
        simpa only [Term.arrow, shift_pi, shift_uPx, shift_uQx] using hc1
      rcases reflTransGen_cicRed_pi_aux (hc1'.reflTransGen_of_isNormalForm_left hnfHyp) with
        ⟨A', _, heqPi, hAred, _⟩
      injection heqPi with hAeq _
      rw [← hAeq] at hAred
      have hAconv : BetaIotaConv uPx A :=
        Relation.EqvGen.symm _ _ (betaIotaConv_of_reflTransGen hAred)
      have hPQ0 : CICDerivable paperEnv [] (Term.arrow uPx uQx) (.sort .prop) :=
        .arrow_pi (coqPTS_rules_prop .prop) (paperEnv_Px .nil) (paperEnv_Qx .nil)
      have hvc1 : CICValidCtx paperEnv [Term.arrow uPx uQx] := .cons .nil hPQ0
      have hvc2 : CICValidCtx paperEnv [mkFalse, Term.arrow uPx uQx] :=
        .cons hvc1 (derivable_mkFalse hvc1)
      exact not_closesByAuto_falseHyp_uPx
        (closesByAuto_of_betaIotaConv ⟨.prop, paperEnv_Px hvc2⟩ hAconv hA)
    · exact hypTypes_pair_get_ge2 hi

end Papers.arxiv_2411_01188
