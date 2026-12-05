module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fairouz Kamareddine, Joe Wells,
   "Intersection Types via Finite-Set Declarations", arXiv:2405.00440 (v1),
   https://arxiv.org/abs/2405.00440. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_00440.IntersectionTypes.Toolkit

import Mathlib.Data.Nat.Notation

/-!
# Typing Urzyczyn's Untypable Term in the $\mathsf{f}$-Cube

This module formalizes Subsection `sec:typing-urzyczyn` of `arXiv:2405.00440`, showing that
Urzyczyn's pure $\lambda$-term
$$\dot{U} = (\lambda r.\, h\,(r\,(\lambda f\,\lambda s.\,f\,s))\,
  (r\,(\lambda q\,\lambda g.\,g\,q)))\,(\lambda o.\,o\,o\,o)$$
(untypable in $F_\omega$ and the $\lambda$-cube) is typable in the $\mathsf{f}$-cube for every
higher-order rule set $\mathbfit{R}$ with $\{(\square,\square), (\square,*)\} \subseteq
\mathbfit{R}$ (in particular $\widehat{\lambda\omega}$ and $\widehat{\lambda C}$).

## Main declarations

- `Papers.arxiv_2405_00440.urzF` .. `Papers.arxiv_2405_00440.urzR`: type and kind building
  blocks of Definition `fseqetcdef`.
- `Papers.arxiv_2405_00440.typinguntypablelem`: well-typedness of `urzF`..`urzR` under
  `RuleSet.HasHigherOrder` (Lemma `typinguntypablelem`).
- `Papers.arxiv_2405_00440.viewingedrasinter_B1` ..
  `Papers.arxiv_2405_00440.viewingedrasinter_R2`: normal-form identities of Example
  `viewingedrasinter`, plus structural arrow identities and `RestrSat` equivalence with
  `interType`.
- `Papers.arxiv_2405_00440.hVar` .. `Papers.arxiv_2405_00440.declG`,
  `Papers.arxiv_2405_00440.urzT` .. `Papers.arxiv_2405_00440.urzU`: declarations and terms
  for Urzyczyn's term.
- `Papers.arxiv_2405_00440.typeurz_1a` .. `Papers.arxiv_2405_00440.typeurz_7`: Lemma
  `typeurz` (Items 1--7).
- `Papers.arxiv_2405_00440.uDot`, `Papers.arxiv_2405_00440.TE_urzU`,
  `Papers.arxiv_2405_00440.urzyczyn_isTypable`: type erasure and typability of $\dot{U}$.

## Source correspondence

Corresponds to `main.tex` (Subsection `sec:typing-urzyczyn`,
Definition `fseqetcdef`, Lemma `typinguntypablelem`, Example `viewingedrasinter`, Lemma
`typeurz`, and Example "Urzyczyn's Term Is Typable").

## Formalization Notes

None.
-/

namespace Papers.arxiv_2405_00440

public section

/-! ### Terms of Type $*$ and Sort $\square$ for Urzyczyn's Term (`fseqetcdef`) -/

/-- Type $F = z_3\,\overline{y}^3\,\overline{y}^2\,\overline{y}$ of Definition `fseqetcdef`. -/
noncomputable def urzF : Term :=
  appList (z0 3) [overlinePow y0 3, overlinePow y0 2, overline y0]

/-- Type $Q = z_3\,\underline{y}\,y\,\underline{y}$ of Definition `fseqetcdef`. -/
noncomputable def urzQ : Term :=
  appList (z0 3) [underline y0, y0, underline y0]

/-- Type $S = z_3\,\overline{y}^2\,\overline{y}^1\,y$ of Definition `fseqetcdef`. -/
noncomputable def urzS : Term :=
  appList (z0 3) [overlinePow y0 2, overlinePow y0 1, y0]

/-- Type $G = z_3\,\underline{y}_2\,\overline{y}\,\overline{(\underline{y})}$ of Definition
`fseqetcdef`. -/
noncomputable def urzG : Term :=
  appList (z0 3) [underlineSub y0 2, overline y0, overline (underline y0)]

/-- Type $M = z_3\,\widetilde{(\underline{y})}\,y\,\underline{y}$ of Definition `fseqetcdef`. -/
noncomputable def urzM : Term :=
  appList (z0 3) [tilde (underline y0), y0, underline y0]

/-- Type $B = F \to S \to S$ of Definition `fseqetcdef`. -/
noncomputable def urzB : Term := arrow urzF (arrow urzS urzS)

/-- Type $A = Q \to G \to M$ of Definition `fseqetcdef`. -/
noncomputable def urzA : Term := arrow urzQ (arrow urzG urzM)

/-- Component type $E_1 = \overline{y}^4$ of Definition `fseqetcdef`. -/
noncomputable def urzE1 : Term := overlinePow y0 4

/-- Component type $E_2 = \overline{y}^3$ of Definition `fseqetcdef`. -/
noncomputable def urzE2 : Term := overlinePow y0 3

/-- Component type $E_3 = \overline{y}^2$ of Definition `fseqetcdef`. -/
noncomputable def urzE3 : Term := overlinePow y0 2

/-- Component type $D_1 = \underline{y} \to \underline{y}_2 \to \widetilde{(\underline{y})}$
of Definition `fseqetcdef`. -/
noncomputable def urzD1 : Term :=
  arrow (underline y0) (arrow (underlineSub y0 2) (tilde (underline y0)))

/-- Component type $D_2 = \underline{y}$ of Definition `fseqetcdef`. -/
noncomputable def urzD2 : Term := underline y0

/-- Component type $D_3 = \underline{y}_2$ of Definition `fseqetcdef`. -/
noncomputable def urzD3 : Term := underlineSub y0 2

/-- Intersection-like type $E = \Pi \delta^{z_3}.\, B$ of Definition `fseqetcdef`. -/
noncomputable def urzE : Term :=
  Term.bind .pi (zVar 0 3) (restrProj 3) (starPow 3) urzB

/-- Intersection-like type $D = \Pi \delta^{z_3}.\, A$ of Definition `fseqetcdef`. -/
noncomputable def urzD : Term :=
  Term.bind .pi (zVar 0 3) (restrProj 3) (starPow 3) urzA

/-- Component type $C_1 = \overline{y}^2$ of Definition `fseqetcdef`. -/
noncomputable def urzC1 : Term := overlinePow y0 2

/-- Component type $C_2 = \widetilde{(\underline{y})}$ of Definition `fseqetcdef`. -/
noncomputable def urzC2 : Term := tilde (underline y0)

/-- Type $C = z_2\,C_1\,C_2$ of Definition `fseqetcdef`. -/
noncomputable def urzC : Term := appList (z0 2) [urzC1, urzC2]

/-- Type $O = z_2\,E\,D$ of Definition `fseqetcdef`. -/
noncomputable def urzO : Term := appList (z0 2) [urzE, urzD]

/-- Body type $R' = O \to C$ of Definition `fseqetcdef`. -/
noncomputable def urzR' : Term := arrow urzO urzC

/-- Component type $R_1 = E \to C_1$ of Definition `fseqetcdef`. -/
noncomputable def urzR1 : Term := arrow urzE urzC1

/-- Component type $R_2 = D \to C_2$ of Definition `fseqetcdef`. -/
noncomputable def urzR2 : Term := arrow urzD urzC2

/-- Intersection-like type $R = \Pi \delta^{z_2}.\, R'$ of Definition `fseqetcdef`. -/
noncomputable def urzR : Term :=
  Term.bind .pi (zVar 0 2) (restrProj 2) (starPow 2) urzR'

lemma urzF_def :
    urzF = appList (z0 3) [overlinePow y0 3, overlinePow y0 2, overline y0] := by rfl
lemma urzQ_def :
    urzQ = appList (z0 3) [underline y0, y0, underline y0] := by rfl
lemma urzS_def :
    urzS = appList (z0 3) [overlinePow y0 2, overlinePow y0 1, y0] := by rfl
lemma urzG_def :
    urzG = appList (z0 3) [underlineSub y0 2, overline y0, overline (underline y0)] := by rfl
lemma urzM_def :
    urzM = appList (z0 3) [tilde (underline y0), y0, underline y0] := by rfl
lemma urzB_def : urzB = arrow urzF (arrow urzS urzS) := by rfl
lemma urzA_def : urzA = arrow urzQ (arrow urzG urzM) := by rfl
lemma urzE1_def : urzE1 = overlinePow y0 4 := by rfl
lemma urzE2_def : urzE2 = overlinePow y0 3 := by rfl
lemma urzE3_def : urzE3 = overlinePow y0 2 := by rfl
lemma urzD1_def :
    urzD1 = arrow (underline y0) (arrow (underlineSub y0 2) (tilde (underline y0))) := by rfl
lemma urzD2_def : urzD2 = underline y0 := by rfl
lemma urzD3_def : urzD3 = underlineSub y0 2 := by rfl
lemma urzE_def : urzE = Term.bind .pi (zVar 0 3) (restrProj 3) (starPow 3) urzB := by rfl
lemma urzD_def : urzD = Term.bind .pi (zVar 0 3) (restrProj 3) (starPow 3) urzA := by rfl
lemma urzC1_def : urzC1 = overlinePow y0 2 := by rfl
lemma urzC2_def : urzC2 = tilde (underline y0) := by rfl
lemma urzC_def : urzC = appList (z0 2) [urzC1, urzC2] := by rfl
lemma urzO_def : urzO = appList (z0 2) [urzE, urzD] := by rfl
lemma urzR'_def : urzR' = arrow urzO urzC := by rfl
lemma urzR1_def : urzR1 = arrow urzE urzC1 := by rfl
lemma urzR2_def : urzR2 = arrow urzD urzC2 := by rfl
lemma urzR_def : urzR = Term.bind .pi (zVar 0 2) (restrProj 2) (starPow 2) urzR' := by rfl

@[simp] lemma sharp_urzF : urzF.sharp = 1 := by simp [urzF]
@[simp] lemma sharp_urzQ : urzQ.sharp = 1 := by simp [urzQ]
@[simp] lemma sharp_urzS : urzS.sharp = 1 := by simp [urzS]
@[simp] lemma sharp_urzG : urzG.sharp = 1 := by simp [urzG]
@[simp] lemma sharp_urzM : urzM.sharp = 1 := by simp [urzM]
@[simp] lemma sharp_urzB : urzB.sharp = 1 := by simp [urzB]
@[simp] lemma sharp_urzA : urzA.sharp = 1 := by simp [urzA]
@[simp] lemma sharp_urzE1 : urzE1.sharp = 1 := by simp [urzE1]
@[simp] lemma sharp_urzE2 : urzE2.sharp = 1 := by simp [urzE2]
@[simp] lemma sharp_urzE3 : urzE3.sharp = 1 := by simp [urzE3]
@[simp] lemma sharp_urzD1 : urzD1.sharp = 1 := by simp [urzD1]
@[simp] lemma sharp_urzD2 : urzD2.sharp = 1 := by simp [urzD2]
@[simp] lemma sharp_urzD3 : urzD3.sharp = 1 := by simp [urzD3]
@[simp] lemma sharp_urzE : urzE.sharp = 1 := by simp [urzE]
@[simp] lemma sharp_urzD : urzD.sharp = 1 := by simp [urzD]
@[simp] lemma sharp_urzC1 : urzC1.sharp = 1 := by simp [urzC1]
@[simp] lemma sharp_urzC2 : urzC2.sharp = 1 := by simp [urzC2]
@[simp] lemma sharp_urzO : urzO.sharp = 1 := by simp [urzO]
@[simp] lemma sharp_urzC : urzC.sharp = 1 := by simp [urzC]
@[simp] lemma sharp_urzR' : urzR'.sharp = 1 := by simp [urzR']
@[simp] lemma sharp_urzR1 : urzR1.sharp = 1 := by simp [urzR1]
@[simp] lemma sharp_urzR2 : urzR2.sharp = 1 := by simp [urzR2]
@[simp] lemma sharp_urzR : urzR.sharp = 1 := by simp [urzR]

@[simp] lemma tsort_urzF : urzF.tsort = .star := by simp [Term.tsort_def]
@[simp] lemma tsort_urzQ : urzQ.tsort = .star := by simp [Term.tsort_def]
@[simp] lemma tsort_urzS : urzS.tsort = .star := by simp [Term.tsort_def]
@[simp] lemma tsort_urzG : urzG.tsort = .star := by simp [Term.tsort_def]
@[simp] lemma tsort_urzM : urzM.tsort = .star := by simp [Term.tsort_def]
@[simp] lemma tsort_urzB : urzB.tsort = .star := by simp [Term.tsort_def]
@[simp] lemma tsort_urzA : urzA.tsort = .star := by simp [Term.tsort_def]
@[simp] lemma tsort_urzO : urzO.tsort = .star := by simp [Term.tsort_def]
@[simp] lemma tsort_urzC : urzC.tsort = .star := by simp [Term.tsort_def]
@[simp] lemma tsort_urzR' : urzR'.tsort = .star := by simp [Term.tsort_def]
@[simp] lemma tsort_urzR : urzR.tsort = .star := by simp [Term.tsort_def]

private lemma freeVars_restrProj (q : ℕ) : ∀ a ∈ restrProj q, a.freeVars = ∅ := by
  intro a ha
  rcases mem_restrProj_iff.mp ha with ⟨i, hi1, hiq, rfl⟩
  exact freeVars_projTerm_of_mem hi1 hiq

@[simp] lemma freeVars_urzE1 : urzE1.freeVars = {yVar 0} := by simp [urzE1]
@[simp] lemma freeVars_urzE2 : urzE2.freeVars = {yVar 0} := by simp [urzE2]
@[simp] lemma freeVars_urzE3 : urzE3.freeVars = {yVar 0} := by simp [urzE3]
@[simp] lemma freeVars_urzD1 : urzD1.freeVars = {yVar 0} := by simp [urzD1]
@[simp] lemma freeVars_urzD2 : urzD2.freeVars = {yVar 0} := by simp [urzD2]
@[simp] lemma freeVars_urzD3 : urzD3.freeVars = {yVar 0} := by simp [urzD3]
@[simp] lemma freeVars_urzC1 : urzC1.freeVars = {yVar 0} := by simp [urzC1]
@[simp] lemma freeVars_urzC2 : urzC2.freeVars = {yVar 0} := by simp [urzC2]

private lemma freeVars_urzB : urzB.freeVars = {zVar 0 3, yVar 0} := by
  ext u; simp [urzB, urzF, urzS, or_comm]

private lemma freeVars_urzA : urzA.freeVars = {zVar 0 3, yVar 0} := by
  ext u; simp [urzA, urzQ, urzG, urzM, or_comm]

private lemma freeVars_pi_z0 {q : ℕ} {B : Term} (hB : B.freeVars = {zVar 0 q, yVar 0}) :
    (Term.bind .pi (zVar 0 q) (restrProj q) (starPow q) B).freeVars = {yVar 0} := by
  ext u
  simp only [Term.mem_freeVars_bind_iff, freeVars_starPow, Finset.notMem_empty,
    hB, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro (⟨a, ha, hua⟩ | hua | ⟨(rfl | rfl), hne⟩)
    · rw [freeVars_restrProj q a ha] at hua; cases hua
    · cases hua
    · exact absurd rfl hne
    · rfl
  · intro hu; subst hu; exact Or.inr (Or.inr ⟨Or.inr rfl, by simp⟩)

@[simp] lemma freeVars_urzE : urzE.freeVars = {yVar 0} := freeVars_pi_z0 freeVars_urzB
@[simp] lemma freeVars_urzD : urzD.freeVars = {yVar 0} := freeVars_pi_z0 freeVars_urzA
@[simp] lemma freeVars_urzC : urzC.freeVars = {zVar 0 2, yVar 0} := by
  ext u; simp [urzC, or_comm]
@[simp] lemma freeVars_urzR1 : urzR1.freeVars = {yVar 0} := by simp [urzR1]
@[simp] lemma freeVars_urzR2 : urzR2.freeVars = {yVar 0} := by simp [urzR2]

/-! ### Private Typing and Rewriting Helpers -/

private lemma hasTypeF3_iff {R : RuleSet} {Δ : Context} {A B C : Term} :
    HasTypeF3 R Δ A B C ↔ HasTypeF R Δ A B ∧ HasTypeF R Δ B C :=
  Iff.of_eq (hasType3_def true R Δ A B C)

private lemma hasTypeF_app_arrow {R : RuleSet} {Δ : Context} {F X A B : Term}
    (hF : HasTypeF R Δ F (arrow A B)) (hX : HasTypeF R Δ X A) :
    HasTypeF R Δ (Term.app F X) B := by
  rw [arrow_def] at hF
  have happ := HasType.app hF hX
    (fun _ hne ↦ by rcases hne with ⟨_, hb⟩; exact absurd hb (Finset.notMem_empty _))
  rwa [Term.subst_of_notMem_freeVars (Term.freshVar_not_mem A.tsort B.freeVars) X] at happ

private lemma hasTypeF_lam_arrow {R : RuleSet} {Δ : Context} {x : Var} {A B M : Term}
    (hxsort : x.sort = A.tsort) (hxB : x ∉ B.freeVars)
    (hBody : HasTypeF R (Δ ++ [Decl.ofVar x A]) M B)
    (hPi : HasTypeF R Δ (arrow A B) (Term.sort .star)) :
    HasTypeF R Δ (Term.bind .lam x diamond A M) (arrow A B) := by
  rw [arrow_eq_bind hxsort hxB] at hPi ⊢
  rw [← Context.snoc_eq_append, Decl.ofVar_def] at hBody
  exact .lam (δ := ⟨x, diamond, A⟩) hBody hPi

private lemma hasTypeF_lam_declZ0 {R : RuleSet} {Δ : Context} {q : ℕ} {B' B : Term}
    (hBody : HasTypeF R (Δ ++ [declZ0 q]) B' B)
    (hPi : HasTypeF R Δ (Term.bind .pi (zVar 0 q) (restrProj q) (starPow q) B)
      (Term.sort .star)) :
    HasTypeF R Δ (Term.bind .lam (zVar 0 q) (restrProj q) (starPow q) B')
      (Term.bind .pi (zVar 0 q) (restrProj q) (starPow q) B) := by
  rw [← Context.snoc_eq_append] at hBody
  simpa only [declZ0_var, declZ0_restr, declZ0_type] using
    HasType.lam (δ := declZ0 q) hBody
      (by simpa only [declZ0_var, declZ0_restr, declZ0_type] using hPi)

private lemma hasTypeF_lam_ofVar {R : RuleSet} {Δ : Context} {x : Var} {A B' B : Term}
    (hBody : HasTypeF R (Δ ++ [Decl.ofVar x A]) B' B)
    (hPi : HasTypeF R Δ (Term.bind .pi x diamond A B) (Term.sort .star)) :
    HasTypeF R Δ (Term.bind .lam x diamond A B') (Term.bind .pi x diamond A B) := by
  rw [← Context.snoc_eq_append] at hBody
  simpa only [Decl.ofVar_var, Decl.ofVar_restr, Decl.ofVar_type] using
    HasType.lam (δ := Decl.ofVar x A) hBody
      (by simpa only [Decl.ofVar_var, Decl.ofVar_restr, Decl.ofVar_type] using hPi)

private lemma hasTypeF_pi_z0 {R : RuleSet} (hR : R.HasHigherOrder) {Δ : Context}
    (hlegal : IsLegalCtx true R Δ) {q : ℕ} {B : Term}
    (hBody : HasTypeF R (Δ ++ [declZ0 q]) B (Term.sort .star)) :
    HasTypeF R Δ (Term.bind .pi (zVar 0 q) (restrProj q) (starPow q) B) (Term.sort .star) := by
  rw [← Context.snoc_eq_append, declZ0_def, declZ_def] at hBody
  exact .pi hBody (hasTypeF_starPow_of_legal hR hlegal q) hR.box_star_mem

private lemma hasTypeF_conv_restrSat {R : RuleSet} {Δ : Context} {A B C : Term} {ς : CubeSort}
    (hA : HasTypeF R Δ A B) (hC : HasTypeF R Δ C (Term.sort ς))
    (hsat : RestrSat (rdec Δ) B {C}) : HasTypeF R Δ A C :=
  .conv hA hC (fun _ ↦ hsat) (fun hc ↦ by cases hc)

private lemma hasTypeF_conv_betaConv {R : RuleSet} {Δ : Context} {A B C : Term} {ς : CubeSort}
    (hA : HasTypeF R Δ A B) (hC : HasTypeF R Δ C (Term.sort ς))
    (hconv : Term.BetaConv B C) : HasTypeF R Δ A C :=
  hasTypeF_conv_restrSat hA hC
    (RestrSat.of_betaConv_left (.symm _ _ hconv) (RestrSat.refl_rdec hC.wellScoped.1 C))

private lemma hasTypeF_y0_of_mem {R : RuleSet} {Δ : Context} (hlegal : IsLegalCtx true R Δ)
    (hy : declY0 ∈ Δ) : HasTypeF R Δ y0 (Term.sort .star) :=
  y0_def ▸ hasTypeF_yVar_of_mem hlegal (by simpa [declY0_def] using hy)

private lemma hasTypeF_z0_of_mem {R : RuleSet} {Δ : Context} (hlegal : IsLegalCtx true R Δ)
    {q : ℕ} (hz : declZ0 q ∈ Δ) : HasTypeF R Δ (z0 q) (starPow q) :=
  z0_def q ▸ hasTypeF_zVar_of_mem hlegal (by simpa [declZ0_def] using hz)

private lemma hasTypeF_ofVar_of_mem {R : RuleSet} {Δ : Context} (hlegal : IsLegalCtx true R Δ)
    {x : Var} {A : Term} (hx : Decl.ofVar x A ∈ Δ) : HasTypeF R Δ (Term.var x) A :=
  hasTypeF_var_of_mem hlegal (Decl.ofVar_def x A ▸ hx)

private lemma isLegalCtx_y0 {R : RuleSet} : IsLegalCtx true R [declY0] :=
  declY0_def ▸ isLegalCtx_singleton_declY (R := R) 0

private lemma isLegalCtx_y0_z0 {R : RuleSet} (hR : R.HasHigherOrder) {q : ℕ} (hq : 0 < q) :
    IsLegalCtx true R [declY0, declZ0 q] := by
  rw [show ([declY0, declZ0 q] : Context) = Context.snoc [declY0] (declZ 0 q) from by
    rw [Context.snoc_eq_append, declZ0_def]; rfl]
  exact isLegalCtx_snoc_declZ (q := q) hR isLegalCtx_y0 hq (by simp)

private lemma isLegalCtx_append_ofVar {R : RuleSet} {Δ : Context} {x : Var} {A : Term}
    (hx : x ∉ Δ.vars) (hA : HasTypeF R Δ A (Term.sort x.sort)) :
    IsLegalCtx true R (Δ ++ [Decl.ofVar x A]) :=
  Context.snoc_eq_append Δ (Decl.ofVar x A) ▸ isLegalCtx_snoc_ofVar hx hA

private lemma rdec_cons_ofVar (x : Var) (A : Term) (Δ : Context) :
    rdec (Decl.ofVar x A :: Δ) = rdec Δ :=
  rdec_cons_empty (Decl.ofVar_restr x A) Δ

private lemma rdec_y0_z0 {q : ℕ} (hq : 0 < q) :
    rdec [declY0, declZ0 q] = [rdeclZ0 q hq] := by
  rw [declY0_def, declY_def, declZ0_def, declZ_def, rdec_cons_ofVar,
    rdec_cons_nonempty (restrProj_nonempty hq), rdec_nil, rdeclZ0_def, rdeclZ_def]

private lemma restrSat_rdeclZ0_singleton_iff {q : ℕ} (hq : 0 < q) {B C : Term} :
    RestrSat [rdeclZ0 q hq] B {C} ↔
      ∀ i, 1 ≤ i → i ≤ q →
        Term.BetaConv (B.subst (zVar 0 q) (projTerm i q))
          (C.subst (zVar 0 q) (projTerm i q)) := by
  rw [restrSat_cons_iff]
  simp only [rdeclZ0_var, rdeclZ0_restr, RContext.vars_nil, Finset.notMem_empty,
    not_false_eq_true, RContext.subst_nil, Restriction.subst_def, Finset.image_singleton,
    restrSat_nil_singleton_iff, mem_restrProj_iff, true_and]
  exact ⟨fun h i hi1 hiq ↦ h (projTerm i q) ⟨i, hi1, hiq, rfl⟩,
    by rintro h _ ⟨i, hi1, hiq, rfl⟩; exact h i hi1 hiq⟩

private lemma restrSat_projTerm_of_rdeclZ0 {q p : ℕ} (hq : 0 < q)
    {i : ℕ} (hi1 : 1 ≤ i) (hip : i ≤ p) :
    RestrSat [rdeclZ0 q hq] (projTerm i p) (restrProj p) := by
  rw [restrSat_cons_iff]
  refine ⟨by simp, fun a _ ↦ ?_⟩
  rw [RContext.subst_nil, subst_projTerm_of_mem hi1 hip, subst_restrProj]
  exact restrSat_nil_iff.mpr ⟨projTerm i p, mem_restrProj_iff.mpr ⟨i, hi1, hip, rfl⟩, .refl _⟩

private lemma restrSat_projTerm_nil {p i : ℕ} (hi1 : 1 ≤ i) (hip : i ≤ p) :
    RestrSat [] (projTerm i p) (restrProj p) :=
  restrSat_nil_iff.mpr ⟨projTerm i p, mem_restrProj_iff.mpr ⟨i, hi1, hip, rfl⟩, .refl _⟩

/-! ### Typing of the Building Blocks (`typinguntypablelem`) -/

private lemma hasTypeF_y0_component {R : RuleSet} {Δ : Context} (hlegal : IsLegalCtx true R Δ)
    (hy : declY0 ∈ Δ) :
    HasTypeF R Δ (overline y0) (Term.sort .star) ∧
    (∀ k : ℕ, HasTypeF R Δ (overlinePow y0 k) (Term.sort .star)) ∧
    HasTypeF R Δ (tilde y0) (Term.sort .star) ∧
    HasTypeF R Δ (underline y0) (Term.sort .star) ∧
    (∀ k : ℕ, HasTypeF R Δ (underlineSub y0 k) (Term.sort .star)) ∧
    HasTypeF R Δ (tilde (underline y0)) (Term.sort .star) ∧
    HasTypeF R Δ (overline (underline y0)) (Term.sort .star) := by
  have hy0 := hasTypeF_y0_of_mem hlegal hy
  have hul := hasTypeF_underline hy0
  exact ⟨hasTypeF_overline hy0, fun k ↦ hasTypeF_overlinePow hy0 k, hasTypeF_tilde hy0, hul,
    fun k ↦ hasTypeF_underlineSub hy0 k, hasTypeF_tilde hul, hasTypeF_overline hul⟩

private lemma hasTypeF_appList_z0 {R : RuleSet} {Δ : Context} (hlegal : IsLegalCtx true R Δ)
    {q : ℕ} (hq : 0 < q) (hz : declZ0 q ∈ Δ) (Bs : List Term) (hlen : Bs.length = q)
    (hBs : ∀ B ∈ Bs, HasTypeF R Δ B (Term.sort .star)) :
    HasTypeF R Δ (appList (z0 q) Bs) (Term.sort .star) := by
  have h := hasTypeF_appList_starPow_of_list hq (hasTypeF_z0_of_mem hlegal hz) (le_of_eq hlen) hBs
  rwa [hlen, Nat.sub_self, starPow_zero] at h

private lemma hasTypeF_z0_3_y0 {R : RuleSet} (hR : R.HasHigherOrder) (B1 B2 B3 : Term)
    (h1 : ∀ {Δ : Context}, IsLegalCtx true R Δ → declY0 ∈ Δ → HasTypeF R Δ B1 (Term.sort .star))
    (h2 : ∀ {Δ : Context}, IsLegalCtx true R Δ → declY0 ∈ Δ → HasTypeF R Δ B2 (Term.sort .star))
    (h3 : ∀ {Δ : Context}, IsLegalCtx true R Δ → declY0 ∈ Δ → HasTypeF R Δ B3 (Term.sort .star)) :
    HasTypeF R [declY0, declZ0 3] (appList (z0 3) [B1, B2, B3]) (Term.sort .star) := by
  have hleg := isLegalCtx_y0_z0 hR (Nat.zero_lt_succ 2)
  refine hasTypeF_appList_z0 hleg (Nat.zero_lt_succ 2) (by simp) _ rfl fun B hB ↦ ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hB
  rcases hB with rfl | rfl | rfl
  · exact h1 hleg (by simp)
  · exact h2 hleg (by simp)
  · exact h3 hleg (by simp)

/-- Typing of $F$ in $\delta^y, \delta^{z_3}$. -/
theorem hasTypeF_urzF {R : RuleSet} (hR : R.HasHigherOrder) :
    HasTypeF R [declY0, declZ0 3] urzF (Term.sort .star) :=
  urzF_def ▸ hasTypeF_z0_3_y0 hR _ _ _
    (fun h hy ↦ (hasTypeF_y0_component h hy).2.1 3)
    (fun h hy ↦ (hasTypeF_y0_component h hy).2.1 2)
    (fun h hy ↦ (hasTypeF_y0_component h hy).1)

/-- Typing of $S$ in $\delta^y, \delta^{z_3}$. -/
theorem hasTypeF_urzS {R : RuleSet} (hR : R.HasHigherOrder) :
    HasTypeF R [declY0, declZ0 3] urzS (Term.sort .star) :=
  urzS_def ▸ hasTypeF_z0_3_y0 hR _ _ _
    (fun h hy ↦ (hasTypeF_y0_component h hy).2.1 2)
    (fun h hy ↦ (hasTypeF_y0_component h hy).2.1 1)
    hasTypeF_y0_of_mem

/-- Typing of $B$ in $\delta^y, \delta^{z_3}$. -/
theorem hasTypeF_urzB {R : RuleSet} (hR : R.HasHigherOrder) :
    HasTypeF R [declY0, declZ0 3] urzB (Term.sort .star) :=
  hasTypeF_arrow (hasTypeF_urzF hR) (hasTypeF_arrow (hasTypeF_urzS hR) (hasTypeF_urzS hR))

/-- Typing of $Q$ in $\delta^y, \delta^{z_3}$. -/
theorem hasTypeF_urzQ {R : RuleSet} (hR : R.HasHigherOrder) :
    HasTypeF R [declY0, declZ0 3] urzQ (Term.sort .star) :=
  urzQ_def ▸ hasTypeF_z0_3_y0 hR _ _ _
    (fun h hy ↦ (hasTypeF_y0_component h hy).2.2.2.1) hasTypeF_y0_of_mem
    (fun h hy ↦ (hasTypeF_y0_component h hy).2.2.2.1)

/-- Typing of $G$ in $\delta^y, \delta^{z_3}$. -/
theorem hasTypeF_urzG {R : RuleSet} (hR : R.HasHigherOrder) :
    HasTypeF R [declY0, declZ0 3] urzG (Term.sort .star) :=
  urzG_def ▸ hasTypeF_z0_3_y0 hR _ _ _
    (fun h hy ↦ (hasTypeF_y0_component h hy).2.2.2.2.1 2)
    (fun h hy ↦ (hasTypeF_y0_component h hy).1)
    (fun h hy ↦ (hasTypeF_y0_component h hy).2.2.2.2.2.2)

/-- Typing of $M$ in $\delta^y, \delta^{z_3}$. -/
theorem hasTypeF_urzM {R : RuleSet} (hR : R.HasHigherOrder) :
    HasTypeF R [declY0, declZ0 3] urzM (Term.sort .star) :=
  urzM_def ▸ hasTypeF_z0_3_y0 hR _ _ _
    (fun h hy ↦ (hasTypeF_y0_component h hy).2.2.2.2.2.1) hasTypeF_y0_of_mem
    (fun h hy ↦ (hasTypeF_y0_component h hy).2.2.2.1)

/-- Typing of $A$ in $\delta^y, \delta^{z_3}$. -/
theorem hasTypeF_urzA {R : RuleSet} (hR : R.HasHigherOrder) :
    HasTypeF R [declY0, declZ0 3] urzA (Term.sort .star) :=
  hasTypeF_arrow (hasTypeF_urzQ hR) (hasTypeF_arrow (hasTypeF_urzG hR) (hasTypeF_urzM hR))

/-- Typing of $E$ in $\delta^y$. -/
theorem hasTypeF_urzE {R : RuleSet} (hR : R.HasHigherOrder) :
    HasTypeF R [declY0] urzE (Term.sort .star) :=
  hasTypeF_pi_z0 hR isLegalCtx_y0 (hasTypeF_urzB hR)

/-- Typing of $D$ in $\delta^y$. -/
theorem hasTypeF_urzD {R : RuleSet} (hR : R.HasHigherOrder) :
    HasTypeF R [declY0] urzD (Term.sort .star) :=
  hasTypeF_pi_z0 hR isLegalCtx_y0 (hasTypeF_urzA hR)

/-- Typing of $C$ in $\delta^y, \delta^{z_2}$. -/
theorem hasTypeF_urzC {R : RuleSet} (hR : R.HasHigherOrder) :
    HasTypeF R [declY0, declZ0 2] urzC (Term.sort .star) := by
  have hleg := isLegalCtx_y0_z0 hR (Nat.zero_lt_succ 1)
  have hc := hasTypeF_y0_component hleg (by simp)
  refine urzC_def ▸ hasTypeF_appList_z0 hleg (Nat.zero_lt_succ 1) (by simp) _ rfl fun B hB ↦ ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hB
  rcases hB with rfl | rfl
  · exact hc.2.1 2
  · exact hc.2.2.2.2.2.1

/-- Typing of $O$ in $\delta^y, \delta^{z_2}$. -/
theorem hasTypeF_urzO {R : RuleSet} (hR : R.HasHigherOrder) :
    HasTypeF R [declY0, declZ0 2] urzO (Term.sort .star) := by
  have hleg := isLegalCtx_y0_z0 hR (Nat.zero_lt_succ 1)
  have hE := HasType.weak_right_append (Δ₁ := [declY0]) (Δ₂ := [declZ0 2]) (hasTypeF_urzE hR) hleg
  have hD := HasType.weak_right_append (Δ₁ := [declY0]) (Δ₂ := [declZ0 2]) (hasTypeF_urzD hR) hleg
  refine urzO_def ▸ hasTypeF_appList_z0 hleg (Nat.zero_lt_succ 1) (by simp) _ rfl fun B hB ↦ ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hB
  rcases hB with rfl | rfl <;> assumption

/-- Typing of $R'$ in $\delta^y, \delta^{z_2}$. -/
theorem hasTypeF_urzR' {R : RuleSet} (hR : R.HasHigherOrder) :
    HasTypeF R [declY0, declZ0 2] urzR' (Term.sort .star) :=
  hasTypeF_arrow (hasTypeF_urzO hR) (hasTypeF_urzC hR)

/-- Typing of $R$ in $\delta^y$. -/
theorem hasTypeF_urzR {R : RuleSet} (hR : R.HasHigherOrder) :
    HasTypeF R [declY0] urzR (Term.sort .star) :=
  hasTypeF_pi_z0 hR isLegalCtx_y0 (hasTypeF_urzR' hR)

/-- Lemma `typinguntypablelem`: all building-block types for Urzyczyn's term have type $*$ in
their respective contexts under `R.HasHigherOrder`. -/
theorem typinguntypablelem {R : RuleSet} (hR : R.HasHigherOrder) :
    (∀ H ∈ ({urzF, urzS, urzB, urzQ, urzG, urzM, urzA} : Finset Term),
      HasTypeF R [declY0, declZ0 3] H (Term.sort .star)) ∧
    (∀ J ∈ ({urzE, urzD, urzR} : Finset Term),
      HasTypeF R [declY0] J (Term.sort .star)) ∧
    HasTypeF R [declY0, declZ0 2] urzC (Term.sort .star) ∧
    HasTypeF R [declY0, declZ0 2] urzR' (Term.sort .star) := by
  refine ⟨fun H hH ↦ ?_, fun J hJ ↦ ?_, hasTypeF_urzC hR, hasTypeF_urzR' hR⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hH
    rcases hH with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      first
      | exact hasTypeF_urzF hR
      | exact hasTypeF_urzS hR
      | exact hasTypeF_urzB hR
      | exact hasTypeF_urzQ hR
      | exact hasTypeF_urzG hR
      | exact hasTypeF_urzM hR
      | exact hasTypeF_urzA hR
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hJ
    rcases hJ with rfl | rfl | rfl <;>
      first | exact hasTypeF_urzE hR | exact hasTypeF_urzD hR | exact hasTypeF_urzR hR

/-! ### Normal-Form and Structural Identities (`viewingedrasinter`) -/

private lemma subst_zVar_of_freeVars_y0 {A : Term} (hA : A.freeVars = {yVar 0}) {q : ℕ}
    (N : Term) : A.subst (zVar 0 q) N = A :=
  Term.subst_of_notMem_freeVars (by rw [hA]; simp) N

private lemma subst_appList_z0_two {A B : Term} (hA : A.freeVars = {yVar 0})
    (hB : B.freeVars = {yVar 0}) (q i : ℕ) :
    (appList (z0 q) [A, B]).subst (zVar 0 q) (projTerm i q) =
      appList (projTerm i q) [A, B] := by
  rw [appList_subst, z0_def, Term.subst_var_self]
  simp only [List.map_cons, List.map_nil,
    subst_zVar_of_freeVars_y0 hA, subst_zVar_of_freeVars_y0 hB]

private lemma subst_appList_z0_three {A B C : Term} (hA : A.freeVars = {yVar 0})
    (hB : B.freeVars = {yVar 0}) (hC : C.freeVars = {yVar 0}) (q i : ℕ) :
    (appList (z0 q) [A, B, C]).subst (zVar 0 q) (projTerm i q) =
      appList (projTerm i q) [A, B, C] := by
  rw [appList_subst, z0_def, Term.subst_var_self]
  simp only [List.map_cons, List.map_nil, subst_zVar_of_freeVars_y0 hA,
    subst_zVar_of_freeVars_y0 hB, subst_zVar_of_freeVars_y0 hC]

private lemma isNF_y0 : IsNF Term.BetaStep y0 := by
  rw [y0_def]; exact isNF_var (yVar 0)

private lemma isNF_urzE : IsNF Term.BetaStep urzE := by
  refine isNF_bind_pi (fun a ha ↦ ?_) (isNF_starPow 3) ?_
  · rcases mem_restrProj_iff.mp ha with ⟨i, _, _, rfl⟩
    exact isNF_projTerm i 3
  · rw [urzB_def, urzF_def, urzS_def, z0_def]
    refine isNF_arrow (isNF_appList_var _ ?_) (isNF_arrow (isNF_appList_var _ ?_)
      (isNF_appList_var _ ?_)) <;>
    · intro A hA
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hA
      rcases hA with rfl | rfl | rfl <;>
        first | exact isNF_y0 | exact isNF_overline isNF_y0 | exact isNF_overlinePow isNF_y0 _

private lemma isNF_urzD : IsNF Term.BetaStep urzD := by
  refine isNF_bind_pi (fun a ha ↦ ?_) (isNF_starPow 3) ?_
  · rcases mem_restrProj_iff.mp ha with ⟨i, _, _, rfl⟩
    exact isNF_projTerm i 3
  · rw [urzA_def, urzQ_def, urzG_def, urzM_def, z0_def]
    refine isNF_arrow (isNF_appList_var _ ?_) (isNF_arrow (isNF_appList_var _ ?_)
      (isNF_appList_var _ ?_)) <;>
    · intro A hA
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hA
      rcases hA with rfl | rfl | rfl <;>
        first
        | exact isNF_y0
        | exact isNF_overline isNF_y0
        | exact isNF_underline isNF_y0
        | exact isNF_overline (isNF_underline isNF_y0)
        | exact isNF_tilde (isNF_underline isNF_y0)
        | exact isNF_underlineSub isNF_y0 _

private lemma subst_arrow2_z0_3 {U1 U2 U3 V1 V2 V3 W1 W2 W3 : Term}
    (hU1 : U1.freeVars = {yVar 0}) (hU2 : U2.freeVars = {yVar 0}) (hU3 : U3.freeVars = {yVar 0})
    (hV1 : V1.freeVars = {yVar 0}) (hV2 : V2.freeVars = {yVar 0}) (hV3 : V3.freeVars = {yVar 0})
    (hW1 : W1.freeVars = {yVar 0}) (hW2 : W2.freeVars = {yVar 0}) (hW3 : W3.freeVars = {yVar 0})
    (i : ℕ) :
    (arrow (appList (z0 3) [U1, U2, U3])
      (arrow (appList (z0 3) [V1, V2, V3]) (appList (z0 3) [W1, W2, W3]))).subst
        (zVar 0 3) (projTerm i 3) =
      arrow (appList (projTerm i 3) [U1, U2, U3])
        (arrow (appList (projTerm i 3) [V1, V2, V3])
          (appList (projTerm i 3) [W1, W2, W3])) := by
  have sX := subst_appList_z0_three hU1 hU2 hU3 3 i
  have sY := subst_appList_z0_three hV1 hV2 hV3 3 i
  have sZ := subst_appList_z0_three hW1 hW2 hW3 3 i
  rw [arrow_subst_of_sharp_eq (by rw [sX]; simp),
    arrow_subst_of_sharp_eq (by rw [sY]; simp), sX, sY, sZ]

private lemma subst_urzB_proj {i : ℕ} :
    urzB.subst (zVar 0 3) (projTerm i 3) =
      arrow (appList (projTerm i 3) [overlinePow y0 3, overlinePow y0 2, overline y0])
        (arrow (appList (projTerm i 3) [overlinePow y0 2, overlinePow y0 1, y0])
          (appList (projTerm i 3) [overlinePow y0 2, overlinePow y0 1, y0])) := by
  rw [urzB_def, urzF_def, urzS_def]
  exact subst_arrow2_z0_3 (by simp) (by simp) (by simp)
    (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) i

private lemma subst_urzA_proj {i : ℕ} :
    urzA.subst (zVar 0 3) (projTerm i 3) =
      arrow (appList (projTerm i 3) [underline y0, y0, underline y0])
        (arrow (appList (projTerm i 3) [underlineSub y0 2, overline y0, overline (underline y0)])
          (appList (projTerm i 3) [tilde (underline y0), y0, underline y0])) := by
  rw [urzA_def, urzQ_def, urzG_def, urzM_def]
  exact subst_arrow2_z0_3 (by simp) (by simp) (by simp)
    (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) i

private lemma subst_urzO_proj {i : ℕ} :
    urzO.subst (zVar 0 2) (projTerm i 2) = appList (projTerm i 2) [urzE, urzD] :=
  subst_appList_z0_two freeVars_urzE freeVars_urzD 2 i

private lemma subst_urzC_proj {i : ℕ} :
    urzC.subst (zVar 0 2) (projTerm i 2) = appList (projTerm i 2) [urzC1, urzC2] :=
  subst_appList_z0_two freeVars_urzC1 freeVars_urzC2 2 i

private lemma subst_urzR'_proj {i : ℕ} :
    urzR'.subst (zVar 0 2) (projTerm i 2) =
      arrow (appList (projTerm i 2) [urzE, urzD]) (appList (projTerm i 2) [urzC1, urzC2]) := by
  rw [urzR'_def, arrow_subst_of_sharp_eq (by rw [subst_urzO_proj]; simp),
    subst_urzO_proj, subst_urzC_proj]

/-- Structural identity $E_1 = E_2 \to (E_3 \to E_3)$. -/
theorem urzE1_eq_arrow : urzE1 = arrow urzE2 (arrow urzE3 urzE3) := by
  rw [urzE1_def, urzE2_def, urzE3_def, overlinePow_succ, overlinePow_succ,
    overline_def, overline_def]

/-- Structural identity $D_2 = y \to (\overline{y} \to y)$. -/
theorem urzD2_eq_arrow : urzD2 = arrow y0 (arrow (overline y0) y0) := by
  rw [urzD2_def, underline_def, tilde_def, overline_def]

/-- Structural identity $D_3 = \underline{y} \to (\overline{(\underline{y})} \to \underline{y})$.
-/
theorem urzD3_eq_arrow :
    urzD3 = arrow (underline y0) (arrow (overline (underline y0)) (underline y0)) := by
  rw [urzD3_def, underlineSub_succ, underlineSub_one, underline_def, tilde_def, overline_def]

private lemma multiBeta_arrow2 {X1 X2 X3 Y1 Y2 Y3 : Term}
    (hts1 : Y1.tsort = X1.tsort) (hts2 : Y2.tsort = X2.tsort)
    (h1 : Term.MultiBeta X1 Y1) (h2 : Term.MultiBeta X2 Y2) (h3 : Term.MultiBeta X3 Y3) :
    Term.MultiBeta (arrow X1 (arrow X2 X3)) (arrow Y1 (arrow Y2 Y3)) :=
  MultiBeta.arrow hts1 h1 (MultiBeta.arrow hts2 h2 h3)

private lemma multiBeta_urzB_proj {i : ℕ} (hi1 : 1 ≤ i) (hi3 : i ≤ 3) :
    Term.MultiBeta (urzB.subst (zVar 0 3) (projTerm i 3))
      (arrow
        ([overlinePow y0 3, overlinePow y0 2, overline y0][i - 1]!)
        (arrow
          ([overlinePow y0 2, overlinePow y0 1, y0][i - 1]!)
          ([overlinePow y0 2, overlinePow y0 1, y0][i - 1]!))) := by
  rw [subst_urzB_proj]
  have h1 := multiBeta_projTerm_appList hi1 hi3
    [overlinePow y0 3, overlinePow y0 2, overline y0] rfl
  have h2 := multiBeta_projTerm_appList hi1 hi3
    [overlinePow y0 2, overlinePow y0 1, y0] rfl
  rcases (by omega : i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl <;>
  · simp only [List.get_eq_getElem] at h1 h2
    exact multiBeta_arrow2 (by simp [Term.tsort_def]) (by simp [Term.tsort_def]) h1 h2 h2

private lemma multiBeta_urzA_proj {i : ℕ} (hi1 : 1 ≤ i) (hi3 : i ≤ 3) :
    Term.MultiBeta (urzA.subst (zVar 0 3) (projTerm i 3))
      (arrow
        ([underline y0, y0, underline y0][i - 1]!)
        (arrow
          ([underlineSub y0 2, overline y0, overline (underline y0)][i - 1]!)
          ([tilde (underline y0), y0, underline y0][i - 1]!))) := by
  rw [subst_urzA_proj]
  have h1 := multiBeta_projTerm_appList hi1 hi3 [underline y0, y0, underline y0] rfl
  have h2 := multiBeta_projTerm_appList hi1 hi3
    [underlineSub y0 2, overline y0, overline (underline y0)] rfl
  have h3 := multiBeta_projTerm_appList hi1 hi3 [tilde (underline y0), y0, underline y0] rfl
  rcases (by omega : i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl <;>
  · simp only [List.get_eq_getElem] at h1 h2 h3
    exact multiBeta_arrow2 (by simp [Term.tsort_def]) (by simp [Term.tsort_def]) h1 h2 h3

/-- Example `viewingedrasinter`, row $B_1$: $\mathrm{nf}(B[z_3 := P_{1,3}]) = E_1$. -/
theorem viewingedrasinter_B1 :
    IsNFOf Term.BetaStep (urzB.subst (zVar 0 3) (projTerm 1 3)) urzE1 :=
  ⟨by simpa [urzE1_eq_arrow, urzE2_def, urzE3_def] using
    multiBeta_urzB_proj (i := 1) (by decide) (by decide), isNF_overlinePow isNF_y0 4⟩

/-- Example `viewingedrasinter`, row $B_2$: $\mathrm{nf}(B[z_3 := P_{2,3}]) = E_2$. -/
theorem viewingedrasinter_B2 :
    IsNFOf Term.BetaStep (urzB.subst (zVar 0 3) (projTerm 2 3)) urzE2 :=
  ⟨by simpa [urzE2_def, overlinePow_succ, overlinePow_one, overline_def] using
    multiBeta_urzB_proj (i := 2) (by decide) (by decide), isNF_overlinePow isNF_y0 3⟩

/-- Example `viewingedrasinter`, row $B_3$: $\mathrm{nf}(B[z_3 := P_{3,3}]) = E_3$. -/
theorem viewingedrasinter_B3 :
    IsNFOf Term.BetaStep (urzB.subst (zVar 0 3) (projTerm 3 3)) urzE3 :=
  ⟨by simpa [urzE3_def, overlinePow_succ, overlinePow_zero, overline_def] using
    multiBeta_urzB_proj (i := 3) (by decide) (by decide), isNF_overlinePow isNF_y0 2⟩

/-- Example `viewingedrasinter`, row $A_1$: $\mathrm{nf}(A[z_3 := P_{1,3}]) = D_1$. -/
theorem viewingedrasinter_A1 :
    IsNFOf Term.BetaStep (urzA.subst (zVar 0 3) (projTerm 1 3)) urzD1 :=
  ⟨by simpa [urzD1_def] using multiBeta_urzA_proj (i := 1) (by decide) (by decide),
    isNF_arrow (isNF_underline isNF_y0)
      (isNF_arrow (isNF_underlineSub isNF_y0 2) (isNF_tilde (isNF_underline isNF_y0)))⟩

/-- Example `viewingedrasinter`, row $A_2$: $\mathrm{nf}(A[z_3 := P_{2,3}]) = D_2$. -/
theorem viewingedrasinter_A2 :
    IsNFOf Term.BetaStep (urzA.subst (zVar 0 3) (projTerm 2 3)) urzD2 :=
  ⟨by simpa [urzD2_eq_arrow] using multiBeta_urzA_proj (i := 2) (by decide) (by decide),
    isNF_underline isNF_y0⟩

/-- Example `viewingedrasinter`, row $A_3$: $\mathrm{nf}(A[z_3 := P_{3,3}]) = D_3$. -/
theorem viewingedrasinter_A3 :
    IsNFOf Term.BetaStep (urzA.subst (zVar 0 3) (projTerm 3 3)) urzD3 :=
  ⟨by simpa [urzD3_eq_arrow] using multiBeta_urzA_proj (i := 3) (by decide) (by decide),
    isNF_underlineSub isNF_y0 2⟩

private lemma multiBeta_urzR'_proj {i : ℕ} (hi1 : 1 ≤ i) (hi2 : i ≤ 2) :
    Term.MultiBeta (urzR'.subst (zVar 0 2) (projTerm i 2))
      (arrow ([urzE, urzD][i - 1]!) ([urzC1, urzC2][i - 1]!)) := by
  rw [subst_urzR'_proj]
  have h1 := multiBeta_projTerm_appList hi1 hi2 [urzE, urzD] rfl
  have h2 := multiBeta_projTerm_appList hi1 hi2 [urzC1, urzC2] rfl
  rcases (by omega : i = 1 ∨ i = 2) with rfl | rfl <;>
  · simp only [List.get_eq_getElem] at h1 h2
    exact MultiBeta.arrow (by simp [Term.tsort_def]) h1 h2

/-- Example `viewingedrasinter`, row $R_1$: $\mathrm{nf}(R'[z_2 := P_{1,2}]) = R_1$. -/
theorem viewingedrasinter_R1 :
    IsNFOf Term.BetaStep (urzR'.subst (zVar 0 2) (projTerm 1 2)) urzR1 :=
  ⟨by simpa [urzR1_def] using multiBeta_urzR'_proj (i := 1) (by decide) (by decide),
    isNF_arrow isNF_urzE (isNF_overlinePow isNF_y0 2)⟩

/-- Example `viewingedrasinter`, row $R_2$: $\mathrm{nf}(R'[z_2 := P_{2,2}]) = R_2$. -/
theorem viewingedrasinter_R2 :
    IsNFOf Term.BetaStep (urzR'.subst (zVar 0 2) (projTerm 2 2)) urzR2 :=
  ⟨by simpa [urzR2_def] using multiBeta_urzR'_proj (i := 2) (by decide) (by decide),
    isNF_arrow isNF_urzD (isNF_tilde (isNF_underline isNF_y0))⟩

private lemma betaConv_of_multiBeta_eq {A B C : Term}
    (h1 : Term.MultiBeta A C) (h2 : Term.MultiBeta B C) : Term.BetaConv A B :=
  Relation.EqvGen.trans _ _ _
    (Relation.EqvGen.reflTransGen_le_eqvGen Term.BetaStep _ _ h1)
    (Relation.EqvGen.symm _ _ (Relation.EqvGen.reflTransGen_le_eqvGen Term.BetaStep _ _ h2))

private lemma restrSat_z0_3_body {B C1 C2 C3 : Term}
    (h1 : C1.freeVars = {yVar 0}) (h2 : C2.freeVars = {yVar 0}) (h3 : C3.freeVars = {yVar 0})
    (r1 : Term.MultiBeta (B.subst (zVar 0 3) (projTerm 1 3)) C1)
    (r2 : Term.MultiBeta (B.subst (zVar 0 3) (projTerm 2 3)) C2)
    (r3 : Term.MultiBeta (B.subst (zVar 0 3) (projTerm 3 3)) C3) :
    RestrSat [rdeclZ0 3 (by decide)] B {appList (z0 3) [C1, C2, C3]} := by
  rw [restrSat_rdeclZ0_singleton_iff]
  intro i hi1 hi3
  rw [subst_appList_z0_three h1 h2 h3 3 i]
  have hrhs := multiBeta_projTerm_appList hi1 hi3 [C1, C2, C3] rfl
  rcases (by omega : i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl
  · exact betaConv_of_multiBeta_eq r1 (by simpa using hrhs)
  · exact betaConv_of_multiBeta_eq r2 (by simpa using hrhs)
  · exact betaConv_of_multiBeta_eq r3 (by simpa using hrhs)

/-- In Example `viewingedrasinter`, the body of $E$ works like the intersection type
$\bigcap^{\cdot}\{E_1, E_2, E_3\}$ under $\gamma^{z_3}$. -/
theorem urzE_body_restrSat_interType :
    RestrSat [rdeclZ0 3 (by decide)] urzB {appList (z0 3) [urzE1, urzE2, urzE3]} :=
  restrSat_z0_3_body freeVars_urzE1 freeVars_urzE2 freeVars_urzE3
    viewingedrasinter_B1.1 viewingedrasinter_B2.1 viewingedrasinter_B3.1

/-- In Example `viewingedrasinter`, the body of $D$ works like the intersection type
$\bigcap^{\cdot}\{D_1, D_2, D_3\}$ under $\gamma^{z_3}$. -/
theorem urzD_body_restrSat_interType :
    RestrSat [rdeclZ0 3 (by decide)] urzA {appList (z0 3) [urzD1, urzD2, urzD3]} :=
  restrSat_z0_3_body freeVars_urzD1 freeVars_urzD2 freeVars_urzD3
    viewingedrasinter_A1.1 viewingedrasinter_A2.1 viewingedrasinter_A3.1

/-- In Example `viewingedrasinter`, the body of $R$ works like the intersection type
$\bigcap^{\cdot}\{R_1, R_2\}$ under $\gamma^{z_2}$. -/
theorem urzR_body_restrSat_interType :
    RestrSat [rdeclZ0 2 (by decide)] urzR' {appList (z0 2) [urzR1, urzR2]} := by
  rw [restrSat_rdeclZ0_singleton_iff]
  intro i hi1 hi2
  rw [subst_appList_z0_two freeVars_urzR1 freeVars_urzR2 2 i]
  have hrhs := multiBeta_projTerm_appList hi1 hi2 [urzR1, urzR2] rfl
  rcases (by omega : i = 1 ∨ i = 2) with rfl | rfl
  · exact betaConv_of_multiBeta_eq viewingedrasinter_R1.1 (by simpa using hrhs)
  · exact betaConv_of_multiBeta_eq viewingedrasinter_R2.1 (by simpa using hrhs)

private lemma bind_pi_z0_arrow_ne_interType {A1 A2 : Term} {As : List Term}
    (hAs : ∀ A ∈ As, zVar 0 As.length ∉ A.freeVars)
    (happ : ∃ F X, appList (z0 As.length) As = Term.app F X) :
    Term.bind .pi (zVar 0 As.length) (restrProj As.length) (starPow As.length) (arrow A1 A2) ≠
      interType As := by
  rw [interType_eq_of_notMem hAs]
  intro heq
  have hbody := (Term.bind_inj_same.mp heq).2.2
  rw [← z0_def] at hbody
  rcases happ with ⟨F, X, hFX⟩
  rw [← hbody] at hFX
  exact arrow_ne_app A1 A2 F X hFX

private lemma notMem_zVar3_of_freeVars_y0 {T : Term} (hT : T.freeVars = {yVar 0}) :
    zVar 0 3 ∉ T.freeVars := by
  rw [hT, Finset.mem_singleton]
  exact zVar_ne_yVar 0 3 0

private lemma bind_pi_z0_arrow_ne_interType_three {A1 A2 X1 X2 X3 : Term}
    (h1 : X1.freeVars = {yVar 0}) (h2 : X2.freeVars = {yVar 0}) (h3 : X3.freeVars = {yVar 0}) :
    Term.bind .pi (zVar 0 3) (restrProj 3) (starPow 3) (arrow A1 A2) ≠
      interType [X1, X2, X3] := by
  refine bind_pi_z0_arrow_ne_interType (As := [X1, X2, X3]) (fun A hA ↦ ?_)
    ⟨_, _, by rw [appList_cons, appList_cons, appList_cons, appList_nil]⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hA
  rcases hA with rfl | rfl | rfl <;>
    first
    | exact notMem_zVar3_of_freeVars_y0 h1
    | exact notMem_zVar3_of_freeVars_y0 h2
    | exact notMem_zVar3_of_freeVars_y0 h3

/-- Syntactically (up to $\alpha$-equivalence), $E \neq \bigcap^{\cdot}\{E_1, E_2, E_3\}$ because
$E$'s body is an arrow type whereas $\bigcap^{\cdot}\{E_1, E_2, E_3\}$'s body is an application. -/
theorem urzE_ne_interType : urzE ≠ interType [urzE1, urzE2, urzE3] := by
  rw [urzE_def, urzB_def]
  exact bind_pi_z0_arrow_ne_interType_three freeVars_urzE1 freeVars_urzE2 freeVars_urzE3

/-- Syntactically (up to $\alpha$-equivalence), $D \neq \bigcap^{\cdot}\{D_1, D_2, D_3\}$. -/
theorem urzD_ne_interType : urzD ≠ interType [urzD1, urzD2, urzD3] := by
  rw [urzD_def, urzA_def]
  exact bind_pi_z0_arrow_ne_interType_three freeVars_urzD1 freeVars_urzD2 freeVars_urzD3

/-- Syntactically (up to $\alpha$-equivalence), $R \neq \bigcap^{\cdot}\{R_1, R_2\}$. -/
theorem urzR_ne_interType : urzR ≠ interType [urzR1, urzR2] := by
  rw [urzR_def, urzR'_def]
  refine bind_pi_z0_arrow_ne_interType (As := [urzR1, urzR2]) (fun A hA ↦ ?_)
    ⟨_, _, by rw [appList_cons, appList_cons, appList_nil]⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hA
  rcases hA with rfl | rfl
  · rw [freeVars_urzR1, Finset.mem_singleton]; exact zVar_ne_yVar 0 2 0
  · rw [freeVars_urzR2, Finset.mem_singleton]; exact zVar_ne_yVar 0 2 0

/-! ### Declarations and Terms for Urzyczyn's Term -/

/-- Term variable $h^*$. -/
def hVar : Var := .star 0
/-- Term variable $r^*$. -/
def rVar : Var := .star 1
/-- Term variable $o^*$. -/
def oVar : Var := .star 2
/-- Term variable $f^*$. -/
def fVar : Var := .star 3
/-- Term variable $s^*$. -/
def sVar : Var := .star 4
/-- Term variable $q^*$. -/
def qVar : Var := .star 5
/-- Term variable $g^*$. -/
def gVar : Var := .star 6

lemma hVar_def : hVar = .star 0 := by rfl
lemma rVar_def : rVar = .star 1 := by rfl
lemma oVar_def : oVar = .star 2 := by rfl
lemma fVar_def : fVar = .star 3 := by rfl
lemma sVar_def : sVar = .star 4 := by rfl
lemma qVar_def : qVar = .star 5 := by rfl
lemma gVar_def : gVar = .star 6 := by rfl

@[simp] lemma hVar_sort : hVar.sort = .star := by rfl
@[simp] lemma rVar_sort : rVar.sort = .star := by rfl
@[simp] lemma oVar_sort : oVar.sort = .star := by rfl
@[simp] lemma fVar_sort : fVar.sort = .star := by rfl
@[simp] lemma sVar_sort : sVar.sort = .star := by rfl
@[simp] lemma qVar_sort : qVar.sort = .star := by rfl
@[simp] lemma gVar_sort : gVar.sort = .star := by rfl

/-- Declaration $\delta^h = h\,\diamond : (C_1 \to C_2 \to y)$. -/
noncomputable def declH : Decl := Decl.ofVar hVar (arrow urzC1 (arrow urzC2 y0))
/-- Declaration $\delta^r = r\,\diamond : R$. -/
noncomputable def declR : Decl := Decl.ofVar rVar urzR
/-- Declaration $\delta^o = o\,\diamond : O$. -/
noncomputable def declO : Decl := Decl.ofVar oVar urzO
/-- Declaration $\delta^f = f\,\diamond : F$. -/
noncomputable def declF : Decl := Decl.ofVar fVar urzF
/-- Declaration $\delta^s = s\,\diamond : S$. -/
noncomputable def declS : Decl := Decl.ofVar sVar urzS
/-- Declaration $\delta^q = q\,\diamond : Q$. -/
noncomputable def declQ : Decl := Decl.ofVar qVar urzQ
/-- Declaration $\delta^g = g\,\diamond : G$. -/
noncomputable def declG : Decl := Decl.ofVar gVar urzG

lemma declH_def : declH = Decl.ofVar hVar (arrow urzC1 (arrow urzC2 y0)) := by rfl
lemma declR_def : declR = Decl.ofVar rVar urzR := by rfl
lemma declO_def : declO = Decl.ofVar oVar urzO := by rfl
lemma declF_def : declF = Decl.ofVar fVar urzF := by rfl
lemma declS_def : declS = Decl.ofVar sVar urzS := by rfl
lemma declQ_def : declQ = Decl.ofVar qVar urzQ := by rfl
lemma declG_def : declG = Decl.ofVar gVar urzG := by rfl

@[simp] lemma declH_var : declH.var = hVar := by simp [declH]
@[simp] lemma declH_restr : declH.restr = diamond := by simp [declH]
@[simp] lemma declH_type : declH.type = arrow urzC1 (arrow urzC2 y0) := by simp [declH]
@[simp] lemma declR_var : declR.var = rVar := by simp [declR]
@[simp] lemma declR_restr : declR.restr = diamond := by simp [declR]
@[simp] lemma declR_type : declR.type = urzR := by simp [declR]
@[simp] lemma declO_var : declO.var = oVar := by simp [declO]
@[simp] lemma declO_restr : declO.restr = diamond := by simp [declO]
@[simp] lemma declO_type : declO.type = urzO := by simp [declO]
@[simp] lemma declF_var : declF.var = fVar := by simp [declF]
@[simp] lemma declF_restr : declF.restr = diamond := by simp [declF]
@[simp] lemma declF_type : declF.type = urzF := by simp [declF]
@[simp] lemma declS_var : declS.var = sVar := by simp [declS]
@[simp] lemma declS_restr : declS.restr = diamond := by simp [declS]
@[simp] lemma declS_type : declS.type = urzS := by simp [declS]
@[simp] lemma declQ_var : declQ.var = qVar := by simp [declQ]
@[simp] lemma declQ_restr : declQ.restr = diamond := by simp [declQ]
@[simp] lemma declQ_type : declQ.type = urzQ := by simp [declQ]
@[simp] lemma declG_var : declG.var = gVar := by simp [declG]
@[simp] lemma declG_restr : declG.restr = diamond := by simp [declG]
@[simp] lemma declG_type : declG.type = urzG := by simp [declG]

/-- Term $T = \lambda \delta^{z_3}.\,\lambda \delta^f.\,\lambda \delta^s.\,f\,s$. -/
noncomputable def urzT : Term :=
  Term.bind .lam (zVar 0 3) (restrProj 3) (starPow 3)
    (Term.bind .lam fVar diamond urzF
      (Term.bind .lam sVar diamond urzS (Term.app (Term.var fVar) (Term.var sVar))))

/-- Term $J = \lambda \delta^{z_3}.\,\lambda \delta^q.\,\lambda \delta^g.\,g\,q$. -/
noncomputable def urzJ : Term :=
  Term.bind .lam (zVar 0 3) (restrProj 3) (starPow 3)
    (Term.bind .lam qVar diamond urzQ
      (Term.bind .lam gVar diamond urzG (Term.app (Term.var gVar) (Term.var qVar))))

/-- Term $L = h\,(r\,P_{1,2}\,T)\,(r\,P_{2,2}\,J)$. -/
noncomputable def urzL : Term :=
  Term.app
    (Term.app (Term.var hVar) (Term.app (Term.app (Term.var rVar) (projTerm 1 2)) urzT))
    (Term.app (Term.app (Term.var rVar) (projTerm 2 2)) urzJ)

/-- Term $V = \lambda \delta^{z_2}.\,\lambda \delta^o.\,(o\,P_{1,3})\,(o\,P_{2,3})\,(o\,P_{3,3})$.
-/
noncomputable def urzV : Term :=
  Term.bind .lam (zVar 0 2) (restrProj 2) (starPow 2)
    (Term.bind .lam oVar diamond urzO
      (Term.app
        (Term.app (Term.app (Term.var oVar) (projTerm 1 3))
          (Term.app (Term.var oVar) (projTerm 2 3)))
        (Term.app (Term.var oVar) (projTerm 3 3))))

/-- Urzyczyn's typed $\mathsf{f}$-cube term $U = (\lambda \delta^r.\, L)\,V$. -/
noncomputable def urzU : Term :=
  Term.app (Term.bind .lam rVar diamond urzR urzL) urzV

lemma urzT_def :
    urzT = Term.bind .lam (zVar 0 3) (restrProj 3) (starPow 3)
      (Term.bind .lam fVar diamond urzF
        (Term.bind .lam sVar diamond urzS (Term.app (Term.var fVar) (Term.var sVar)))) := by rfl
lemma urzJ_def :
    urzJ = Term.bind .lam (zVar 0 3) (restrProj 3) (starPow 3)
      (Term.bind .lam qVar diamond urzQ
        (Term.bind .lam gVar diamond urzG (Term.app (Term.var gVar) (Term.var qVar)))) := by rfl
lemma urzL_def :
    urzL = Term.app
      (Term.app (Term.var hVar) (Term.app (Term.app (Term.var rVar) (projTerm 1 2)) urzT))
      (Term.app (Term.app (Term.var rVar) (projTerm 2 2)) urzJ) := by rfl
lemma urzV_def :
    urzV = Term.bind .lam (zVar 0 2) (restrProj 2) (starPow 2)
      (Term.bind .lam oVar diamond urzO
        (Term.app
          (Term.app (Term.app (Term.var oVar) (projTerm 1 3))
            (Term.app (Term.var oVar) (projTerm 2 3)))
          (Term.app (Term.var oVar) (projTerm 3 3)))) := by rfl
lemma urzU_def : urzU = Term.app (Term.bind .lam rVar diamond urzR urzL) urzV := by rfl

/-! ### Typing Urzyczyn's Term (`typeurz`) -/

/-- Lemma `typeurz`, Item 1(a): $\gamma^{z_3} \Vdash F\,\overline{\in}\{S \to S\}$. -/
theorem typeurz_1a :
    RestrSat [rdeclZ0 3 (by decide)] urzF {arrow urzS urzS} := by
  rw [restrSat_rdeclZ0_singleton_iff]
  intro i hi1 hi3
  have sS : urzS.subst (zVar 0 3) (projTerm i 3) =
      appList (projTerm i 3) [overlinePow y0 2, overlinePow y0 1, y0] :=
    urzS_def ▸ subst_appList_z0_three (by simp) (by simp) (by simp) 3 i
  have sF : urzF.subst (zVar 0 3) (projTerm i 3) =
      appList (projTerm i 3) [overlinePow y0 3, overlinePow y0 2, overline y0] :=
    urzF_def ▸ subst_appList_z0_three (by simp) (by simp) (by simp) 3 i
  rw [arrow_subst_of_sharp_eq (by rw [sS]; simp), sF, sS]
  have h1 := multiBeta_projTerm_appList hi1 hi3
    [overlinePow y0 3, overlinePow y0 2, overline y0] rfl
  have h2 := multiBeta_projTerm_appList hi1 hi3 [overlinePow y0 2, overlinePow y0 1, y0] rfl
  rcases (by omega : i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl <;>
  · simp only [List.get_eq_getElem] at h1 h2
    exact betaConv_of_multiBeta_eq h1 (by simpa [overlinePow_succ, overlinePow_one,
      overlinePow_zero, overline_def] using MultiBeta.arrow (by simp [Term.tsort_def]) h2 h2)

/-- Lemma `typeurz`, Item 1(b): $\gamma^{z_3} \Vdash G\,\overline{\in}\{Q \to M\}$. -/
theorem typeurz_1b :
    RestrSat [rdeclZ0 3 (by decide)] urzG {arrow urzQ urzM} := by
  rw [restrSat_rdeclZ0_singleton_iff]
  intro i hi1 hi3
  have sQ : urzQ.subst (zVar 0 3) (projTerm i 3) =
      appList (projTerm i 3) [underline y0, y0, underline y0] :=
    urzQ_def ▸ subst_appList_z0_three (by simp) (by simp) (by simp) 3 i
  have sG : urzG.subst (zVar 0 3) (projTerm i 3) =
      appList (projTerm i 3) [underlineSub y0 2, overline y0, overline (underline y0)] :=
    urzG_def ▸ subst_appList_z0_three (by simp) (by simp) (by simp) 3 i
  have sM : urzM.subst (zVar 0 3) (projTerm i 3) =
      appList (projTerm i 3) [tilde (underline y0), y0, underline y0] :=
    urzM_def ▸ subst_appList_z0_three (by simp) (by simp) (by simp) 3 i
  rw [arrow_subst_of_sharp_eq (by rw [sQ]; simp), sG, sQ, sM]
  have h1 := multiBeta_projTerm_appList hi1 hi3
    [underlineSub y0 2, overline y0, overline (underline y0)] rfl
  have h2 := multiBeta_projTerm_appList hi1 hi3 [underline y0, y0, underline y0] rfl
  have h3 := multiBeta_projTerm_appList hi1 hi3 [tilde (underline y0), y0, underline y0] rfl
  rcases (by omega : i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl <;>
  · simp only [List.get_eq_getElem] at h1 h2 h3
    exact betaConv_of_multiBeta_eq h1 (by simpa [underlineSub_succ, underlineSub_one,
      underline_def, overline_def] using MultiBeta.arrow (by simp [Term.tsort_def]) h2 h3)

/-- Lemma `typeurz`, Item 1(c):
$\gamma^{z_2} \Vdash O\,\overline{\in}\{\Pi \delta^{z_3}.\, z_2\,B\,A\}$. -/
theorem typeurz_1c :
    RestrSat [rdeclZ0 2 (by decide)] urzO
      {Term.bind .pi (zVar 0 3) (restrProj 3) (starPow 3) (appList (z0 2) [urzB, urzA])} := by
  rw [restrSat_rdeclZ0_singleton_iff]
  intro i hi1 hi2
  have hB : urzB.subst (zVar 0 2) (projTerm i 2) = urzB :=
    Term.subst_of_notMem_freeVars (by rw [freeVars_urzB]; simp) _
  have hA : urzA.subst (zVar 0 2) (projTerm i 2) = urzA :=
    Term.subst_of_notMem_freeVars (by rw [freeVars_urzA]; simp) _
  have hz3_fv : zVar 0 3 ∉ (projTerm i 2).freeVars := by
    rw [freeVars_projTerm_of_mem hi1 hi2]; exact Finset.notMem_empty _
  rw [subst_urzO_proj, Term.subst_bind .pi (by simp) hz3_fv, ← Restriction.subst_def,
    subst_restrProj, subst_starPow, appList_subst, z0_def, Term.subst_var_self]
  simp only [List.map_cons, List.map_nil, hB, hA]
  have hL := multiBeta_projTerm_appList hi1 hi2 [urzE, urzD] rfl
  have hR := multiBeta_projTerm_appList hi1 hi2 [urzB, urzA] rfl
  rcases (by omega : i = 1 ∨ i = 2) with rfl | rfl
  · simp only [List.get_eq_getElem] at hL hR
    exact betaConv_of_multiBeta_eq hL
      (by rw [urzE_def]; exact Term.multiBeta_bindBody .pi _ _ _ hR)
  · simp only [List.get_eq_getElem, List.getElem_cons_succ, List.getElem_cons_zero] at hL hR
    exact betaConv_of_multiBeta_eq hL
      (by rw [urzD_def]; exact Term.multiBeta_bindBody .pi _ _ _ hR)

private lemma typeurz_23_aux {R : RuleSet} (hR : R.HasHigherOrder)
    {x1 x2 : Var} {T1 T2 T3 : Term}
    (hx1 : x1.sort = .star) (hx2 : x2.sort = .star)
    (hx1_not : x1 ∉ Context.vars [declY0, declZ0 3])
    (hx2_not : x2 ∉ Context.vars [declY0, declZ0 3, Decl.ofVar x1 T1])
    (hx1_fv : x1 ∉ (arrow T2 T3).freeVars) (hx2_fv : x2 ∉ T3.freeVars)
    (hT1 : HasTypeF R [declY0, declZ0 3] T1 (Term.sort .star))
    (hT2 : HasTypeF R [declY0, declZ0 3] T2 (Term.sort .star))
    (hT3 : HasTypeF R [declY0, declZ0 3] T3 (Term.sort .star))
    (hsat : RestrSat [rdeclZ0 3 (Nat.zero_lt_succ 2)] T1 {arrow T2 T3}) :
    HasTypeF R [declY0]
      (Term.bind .lam (zVar 0 3) (restrProj 3) (starPow 3)
        (Term.bind .lam x1 diamond T1
          (Term.bind .lam x2 diamond T2 (Term.app (Term.var x1) (Term.var x2)))))
      (Term.bind .pi (zVar 0 3) (restrProj 3) (starPow 3) (arrow T1 (arrow T2 T3))) := by
  have h23 := hasTypeF_arrow hT2 hT3
  have h123 := hasTypeF_arrow hT1 h23
  have hleg1 : IsLegalCtx true R ([declY0, declZ0 3] ++ [Decl.ofVar x1 T1]) :=
    isLegalCtx_append_ofVar hx1_not (by simpa [hx1] using hT1)
  have hleg12 : IsLegalCtx true R ([declY0, declZ0 3, Decl.ofVar x1 T1] ++ [Decl.ofVar x2 T2]) :=
    isLegalCtx_append_ofVar hx2_not (by simpa [hx2] using HasType.weak_right_append hT2 hleg1)
  have hrdec : rdec ([declY0, declZ0 3, Decl.ofVar x1 T1] ++ [Decl.ofVar x2 T2]) =
      [rdeclZ0 3 (Nat.zero_lt_succ 2)] := by
    rw [show ([declY0, declZ0 3, Decl.ofVar x1 T1] ++ [Decl.ofVar x2 T2] : Context) =
      [declY0, declZ0 3] ++ [Decl.ofVar x1 T1, Decl.ofVar x2 T2] from rfl, rdec_append,
      rdec_y0_z0 (Nat.zero_lt_succ 2), rdec_cons_ofVar, rdec_cons_ofVar, rdec_nil, List.append_nil]
  have hx1_conv := hasTypeF_conv_restrSat
    (hasTypeF_ofVar_of_mem hleg12 (by simp) : HasTypeF R _ (Term.var x1) T1)
    (HasType.weak_right_append (Δ₁ := [declY0, declZ0 3])
      (Δ₂ := [Decl.ofVar x1 T1, Decl.ofVar x2 T2]) h23 hleg12)
    (by rw [hrdec]; exact hsat)
  have hts2 : T2.tsort = .star := by
    have h := HasTypeF.sharp_eq hT2; rw [Term.sharp_sort, CubeSort.sharp_star] at h
    exact Term.tsort_eq_star (by omega)
  have hts1 : T1.tsort = .star := by
    have h := HasTypeF.sharp_eq hT1; rw [Term.sharp_sort, CubeSort.sharp_star] at h
    exact Term.tsort_eq_star (by omega)
  have hx2_lam : HasTypeF R ([declY0, declZ0 3] ++ [Decl.ofVar x1 T1])
      (Term.bind .lam x2 diamond T2 (Term.app (Term.var x1) (Term.var x2))) (arrow T2 T3) :=
    hasTypeF_lam_arrow (hx2.trans hts2.symm) hx2_fv
      (hasTypeF_app_arrow hx1_conv
        (hasTypeF_ofVar_of_mem hleg12 (by simp) : HasTypeF R _ (Term.var x2) T2))
      (HasType.weak_right_append h23 hleg1)
  exact hasTypeF_lam_declZ0
    (hasTypeF_lam_arrow (hx1.trans hts1.symm) hx1_fv hx2_lam h123)
    (hasTypeF_pi_z0 hR isLegalCtx_y0 h123)

/-- Lemma `typeurz`, Item 2: $\delta^y \vdash T : E : *$. -/
theorem typeurz_2 {R : RuleSet} (hR : R.HasHigherOrder) :
    HasTypeF3 R [declY0] urzT urzE (Term.sort .star) := by
  have hT : HasTypeF R [declY0] urzT urzE := by
    rw [urzT_def, urzE_def, urzB_def]
    exact typeurz_23_aux hR (x1 := fVar) (x2 := sVar) rfl rfl (by simp [fVar])
      (by simp [fVar, sVar]) (by simp [urzS, fVar]) (by simp [urzS, sVar])
      (hasTypeF_urzF hR) (hasTypeF_urzS hR) (hasTypeF_urzS hR) typeurz_1a
  exact hasTypeF3_iff.mpr ⟨hT, hasTypeF_urzE hR⟩

/-- Lemma `typeurz`, Item 3: $\delta^y \vdash J : D : *$. -/
theorem typeurz_3 {R : RuleSet} (hR : R.HasHigherOrder) :
    HasTypeF3 R [declY0] urzJ urzD (Term.sort .star) := by
  have hQ_ty := hasTypeF_urzQ hR
  have hG_ty := hasTypeF_urzG hR
  have hM_ty := hasTypeF_urzM hR
  have hlegQ : IsLegalCtx true R ([declY0, declZ0 3] ++ [declQ]) :=
    declQ_def ▸ isLegalCtx_append_ofVar (by simp [qVar]) (by simpa [qVar_sort] using hQ_ty)
  have hlegQG : IsLegalCtx true R ([declY0, declZ0 3, declQ] ++ [declG]) :=
    declG_def ▸ isLegalCtx_append_ofVar (by simp [qVar, gVar])
      (by simpa [gVar_sort] using HasType.weak_right_append hG_ty hlegQ)
  have hrdec : rdec ([declY0, declZ0 3, declQ] ++ [declG]) =
      [rdeclZ0 3 (Nat.zero_lt_succ 2)] := by
    rw [show ([declY0, declZ0 3, declQ] ++ [declG] : Context) =
      [declY0, declZ0 3] ++ [declQ, declG] from rfl, rdec_append, rdec_y0_z0 (Nat.zero_lt_succ 2),
      declQ_def, declG_def, rdec_cons_ofVar, rdec_cons_ofVar, rdec_nil, List.append_nil]
  have hgq := hasTypeF_app_arrow
    (hasTypeF_conv_restrSat
      (hasTypeF_ofVar_of_mem hlegQG (by rw [← declG_def]; simp) : HasTypeF R _ (Term.var gVar) urzG)
      (HasType.weak_right_append (Δ₁ := [declY0, declZ0 3]) (Δ₂ := [declQ, declG])
        (hasTypeF_arrow hQ_ty hM_ty) hlegQG)
      (by rw [hrdec]; exact typeurz_1b))
    (hasTypeF_ofVar_of_mem hlegQG (by rw [← declQ_def]; simp) : HasTypeF R _ (Term.var qVar) urzQ)
  have hg_lam : HasTypeF R ([declY0, declZ0 3] ++ [declQ])
      (Term.bind .lam gVar diamond urzG (Term.app (Term.var gVar) (Term.var qVar)))
      (arrow urzG urzM) := by
    rw [declG_def] at hgq
    exact hasTypeF_lam_arrow (by simp) (by simp [urzM, gVar]) hgq
      (HasType.weak_right_append (hasTypeF_arrow hG_ty hM_ty) hlegQ)
  have hq_lam : HasTypeF R ([declY0] ++ [declZ0 3])
      (Term.bind .lam qVar diamond urzQ
        (Term.bind .lam gVar diamond urzG (Term.app (Term.var gVar) (Term.var qVar)))) urzA := by
    rw [declQ_def] at hg_lam
    rw [urzA_def]
    exact hasTypeF_lam_arrow (by simp) (by simp [urzG, urzM, qVar]) hg_lam
      (by simpa [urzA_def] using hasTypeF_urzA hR)
  have hJ : HasTypeF R [declY0] urzJ urzD := by
    rw [urzJ_def, urzD_def]
    exact hasTypeF_lam_declZ0 hq_lam (by rw [← urzD_def]; exact hasTypeF_urzD hR)
  exact hasTypeF3_iff.mpr ⟨hJ, hasTypeF_urzD hR⟩

/-- Ordered list of $E$-components $[E_1, E_2, E_3]$. -/
noncomputable def urzEList : List Term := [urzE1, urzE2, urzE3]

/-- Ordered list of $D$-components $[D_1, D_2, D_3]$. -/
noncomputable def urzDList : List Term := [urzD1, urzD2, urzD3]

lemma urzEList_def : urzEList = [urzE1, urzE2, urzE3] := by rfl
lemma urzDList_def : urzDList = [urzD1, urzD2, urzD3] := by rfl

private lemma isLegalCtx_y0_z2_o {R : RuleSet} (hR : R.HasHigherOrder) :
    IsLegalCtx true R [declY0, declZ0 2, declO] := by
  rw [show ([declY0, declZ0 2, declO] : Context) = [declY0, declZ0 2] ++ [declO] from rfl,
    declO_def]
  exact isLegalCtx_append_ofVar (by simp [oVar]) (by simpa [oVar_sort] using hasTypeF_urzO hR)

private lemma rdec_y0_z2_o :
    rdec [declY0, declZ0 2, declO] = [rdeclZ0 2 (Nat.zero_lt_succ 1)] := by
  rw [show ([declY0, declZ0 2, declO] : Context) = [declY0, declZ0 2] ++ [declO] from rfl,
    rdec_append, rdec_y0_z0 (Nat.zero_lt_succ 1), declO_def,
    rdec_cons_ofVar, rdec_nil, List.append_nil]

private lemma weak_y0_z3_to_o_z3 {R : RuleSet} (hR : R.HasHigherOrder) {T : Term}
    (hT : HasTypeF R [declY0, declZ0 3] T (Term.sort .star)) :
    HasTypeF R ([declY0, declZ0 2, declO] ++ [declZ0 3]) T (Term.sort .star) := by
  have h1 : HasTypeF R [declY0, declZ0 2, declZ0 3] T (Term.sort .star) := by
    simpa [Context.snoc_eq_append] using
      HasType.weak_middle (Δ₁ := [declY0]) (Δ₂ := [declZ0 3]) (δ := declZ0 2) hT
        (by simpa [Context.snoc_eq_append] using isLegalCtx_y0_z0 hR (Nat.zero_lt_succ 1)) (by simp)
  simpa [Context.snoc_eq_append] using
    HasType.weak_middle (Δ₁ := [declY0, declZ0 2]) (Δ₂ := [declZ0 3]) (δ := declO) h1
      (by simpa [Context.snoc_eq_append] using isLegalCtx_y0_z2_o hR) (by simp [oVar])

private lemma hasTypeF3_o_proj {R : RuleSet} (hR : R.HasHigherOrder) {i : ℕ}
    (hi1 : 1 ≤ i) (hi3 : i ≤ 3) (Ei Di : Term)
    (hEi : HasTypeF R [declY0, declZ0 2, declO] Ei (Term.sort .star))
    (hDi : HasTypeF R [declY0, declZ0 2, declO] Di (Term.sort .star))
    (hBconv : Term.BetaConv (urzB.subst (zVar 0 3) (projTerm i 3)) Ei)
    (hAconv : Term.BetaConv (urzA.subst (zVar 0 3) (projTerm i 3)) Di) :
    HasTypeF3 R [declY0, declZ0 2, declO] (Term.app (Term.var oVar) (projTerm i 3))
      (appList (z0 2) [Ei, Di]) (Term.sort .star) := by
  have hlegO := isLegalCtx_y0_z2_o hR
  have ho_var : HasTypeF R [declY0, declZ0 2, declO] (Term.var oVar) urzO :=
    hasTypeF_ofVar_of_mem hlegO (by rw [← declO_def]; simp)
  have hlegOZ3 : IsLegalCtx true R ([declY0, declZ0 2, declO] ++ [declZ0 3]) := by
    rw [← Context.snoc_eq_append, declZ0_def 3]
    exact isLegalCtx_snoc_declZ (j := 0) (q := 3) hR hlegO (Nat.zero_lt_succ 2) (by simp [oVar])
  have hBA_ty : HasTypeF R ([declY0, declZ0 2, declO] ++ [declZ0 3])
      (appList (z0 2) [urzB, urzA]) (Term.sort .star) :=
    hasTypeF_appList_z0 hlegOZ3 (q := 2) (Nat.zero_lt_succ 1) (by simp) _ rfl fun t ht ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl
      · exact weak_y0_z3_to_o_z3 hR (hasTypeF_urzB hR)
      · exact weak_y0_z3_to_o_z3 hR (hasTypeF_urzA hR)
  have ho_conv := hasTypeF_conv_restrSat ho_var (hasTypeF_pi_z0 hR hlegO hBA_ty)
    (by rw [rdec_y0_z2_o]; exact typeurz_1c)
  have happ : HasTypeF R [declY0, declZ0 2, declO] (Term.app (Term.var oVar) (projTerm i 3))
      ((appList (z0 2) [urzB, urzA]).subst (zVar 0 3) (projTerm i 3)) :=
    .app ho_conv (hasTypeF_projTerm_of_legal hR hlegO hi1 hi3) fun _ _ ↦ by
      rw [rdec_y0_z2_o]; exact restrSat_projTerm_of_rdeclZ0 (Nat.zero_lt_succ 1) hi1 hi3
  have hEiDi_ty : HasTypeF R [declY0, declZ0 2, declO] (appList (z0 2) [Ei, Di])
      (Term.sort .star) :=
    hasTypeF_appList_z0 hlegO (q := 2) (Nat.zero_lt_succ 1) (by simp) _ rfl fun t ht ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl <;> assumption
  have hsub_eq : (appList (z0 2) [urzB, urzA]).subst (zVar 0 3) (projTerm i 3) =
      appList (z0 2) [urzB.subst (zVar 0 3) (projTerm i 3),
        urzA.subst (zVar 0 3) (projTerm i 3)] := by
    rw [appList_subst, z0_def, Term.subst_var_ne (by simp)]; rfl
  have hconv : Term.BetaConv
      ((appList (z0 2) [urzB, urzA]).subst (zVar 0 3) (projTerm i 3))
      (appList (z0 2) [Ei, Di]) := by
    rw [hsub_eq]; exact betaConv_appList (.refl _) (.cons hBconv (.cons hAconv .nil))
  exact hasTypeF3_iff.mpr ⟨hasTypeF_conv_betaConv happ hEiDi_ty hconv, hEiDi_ty⟩

/-- Lemma `typeurz`, Item 4(a): typing of $o\,P_{i,3} : z_2\,E_i\,D_i : *$ for $i = 1, 2, 3$. -/
theorem typeurz_4a {R : RuleSet} (hR : R.HasHigherOrder) :
    HasTypeF3 R [declY0, declZ0 2, declO] (Term.app (Term.var oVar) (projTerm 1 3))
      (appList (z0 2) [urzE1, urzD1]) (Term.sort .star) ∧
    HasTypeF3 R [declY0, declZ0 2, declO] (Term.app (Term.var oVar) (projTerm 2 3))
      (appList (z0 2) [urzE2, urzD2]) (Term.sort .star) ∧
    HasTypeF3 R [declY0, declZ0 2, declO] (Term.app (Term.var oVar) (projTerm 3 3))
      (appList (z0 2) [urzE3, urzD3]) (Term.sort .star) := by
  have hleg := isLegalCtx_y0_z2_o hR
  have hc := hasTypeF_y0_component hleg (by simp)
  refine ⟨?_, ?_, ?_⟩
  · exact hasTypeF3_o_proj hR (by decide) (by decide) urzE1 urzD1 (hc.2.1 4)
      (hasTypeF_arrow hc.2.2.2.1 (hasTypeF_arrow (hc.2.2.2.2.1 2) hc.2.2.2.2.2.1))
      (Relation.EqvGen.reflTransGen_le_eqvGen Term.BetaStep _ _ viewingedrasinter_B1.1)
      (Relation.EqvGen.reflTransGen_le_eqvGen Term.BetaStep _ _ viewingedrasinter_A1.1)
  · exact hasTypeF3_o_proj hR (by decide) (by decide) urzE2 urzD2 (hc.2.1 3) hc.2.2.2.1
      (Relation.EqvGen.reflTransGen_le_eqvGen Term.BetaStep _ _ viewingedrasinter_B2.1)
      (Relation.EqvGen.reflTransGen_le_eqvGen Term.BetaStep _ _ viewingedrasinter_A2.1)
  · exact hasTypeF3_o_proj hR (by decide) (by decide) urzE3 urzD3 (hc.2.1 2) (hc.2.2.2.2.1 2)
      (Relation.EqvGen.reflTransGen_le_eqvGen Term.BetaStep _ _ viewingedrasinter_B3.1)
      (Relation.EqvGen.reflTransGen_le_eqvGen Term.BetaStep _ _ viewingedrasinter_A3.1)

/-- Indexed form of Lemma `typeurz`, Item 4(a) for $i \in \{1, 2, 3\}$. -/
theorem typeurz_4a_indexed {R : RuleSet} (hR : R.HasHigherOrder) {i : ℕ}
    (hi : i ∈ ({1, 2, 3} : Finset ℕ)) :
    HasTypeF3 R [declY0, declZ0 2, declO] (Term.app (Term.var oVar) (projTerm i 3))
      (appList (z0 2) [urzEList[i - 1]!, urzDList[i - 1]!]) (Term.sort .star) := by
  obtain ⟨h1, h2, h3⟩ := typeurz_4a hR
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl | rfl
  · simpa [urzEList, urzDList] using h1
  · simpa [urzEList, urzDList] using h2
  · simpa [urzEList, urzDList] using h3

/-- Lemma `typeurz`, Item 4(b):
$\Delta^{y, z_2, o} \vdash (o\,P_{1,3})\,(o\,P_{2,3})\,(o\,P_{3,3}) : C : *$. -/
theorem typeurz_4b {R : RuleSet} (hR : R.HasHigherOrder) :
    HasTypeF3 R [declY0, declZ0 2, declO]
      (Term.app
        (Term.app (Term.app (Term.var oVar) (projTerm 1 3))
          (Term.app (Term.var oVar) (projTerm 2 3)))
        (Term.app (Term.var oVar) (projTerm 3 3)))
      urzC (Term.sort .star) := by
  have hlegO := isLegalCtx_y0_z2_o hR
  obtain ⟨h4a1, h4a2, h4a3⟩ := typeurz_4a hR
  obtain ⟨hO1, _⟩ := hasTypeF3_iff.mp h4a1
  obtain ⟨hO2, hT2⟩ := hasTypeF3_iff.mp h4a2
  obtain ⟨hO3, hT3⟩ := hasTypeF3_iff.mp h4a3
  have hC_ty : HasTypeF R [declY0, declZ0 2, declO] urzC (Term.sort .star) :=
    HasType.weak_right_append (Δ₁ := [declY0, declZ0 2]) (Δ₂ := [declO]) (hasTypeF_urzC hR) hlegO
  have hsat : RestrSat [rdeclZ0 2 (by decide)] (appList (z0 2) [urzE1, urzD1])
      {arrow (appList (z0 2) [urzE2, urzD2]) (arrow (appList (z0 2) [urzE3, urzD3]) urzC)} := by
    rw [restrSat_rdeclZ0_singleton_iff]
    intro i hi1 hi2
    have hs1 := subst_appList_z0_two freeVars_urzE1 freeVars_urzD1 2 i
    have hs2 := subst_appList_z0_two freeVars_urzE2 freeVars_urzD2 2 i
    have hs3 := subst_appList_z0_two freeVars_urzE3 freeVars_urzD3 2 i
    rw [arrow_subst_of_sharp_eq (by rw [hs2]; simp),
      arrow_subst_of_sharp_eq (by rw [hs3]; simp), hs1, hs2, hs3, subst_urzC_proj]
    have m1 := multiBeta_projTerm_appList hi1 hi2 [urzE1, urzD1] rfl
    have m2 := multiBeta_projTerm_appList hi1 hi2 [urzE2, urzD2] rfl
    have m3 := multiBeta_projTerm_appList hi1 hi2 [urzE3, urzD3] rfl
    have mC := multiBeta_projTerm_appList hi1 hi2 [urzC1, urzC2] rfl
    rcases (by omega : i = 1 ∨ i = 2) with rfl | rfl
    · simp only [List.get_eq_getElem] at m1 m2 m3 mC
      have mr := multiBeta_arrow2 (by simp [Term.tsort_def]) (by simp [Term.tsort_def]) m2 m3 mC
      exact betaConv_of_multiBeta_eq m1 (by simpa [urzE1_eq_arrow, urzC1_def, urzE3_def] using mr)
    · simp only [List.get_eq_getElem, List.getElem_cons_succ, List.getElem_cons_zero] at m1 m2 m3 mC
      have mr := multiBeta_arrow2 (by simp [Term.tsort_def]) (by simp [Term.tsort_def]) m2 m3 mC
      exact betaConv_of_multiBeta_eq m1
        (by simpa [urzD1_def, urzD2_def, urzD3_def, urzC2_def] using mr)
  have hO1' := hasTypeF_conv_restrSat hO1 (hasTypeF_arrow hT2 (hasTypeF_arrow hT3 hC_ty))
    (by rw [rdec_y0_z2_o]; exact hsat)
  exact hasTypeF3_iff.mpr ⟨hasTypeF_app_arrow (hasTypeF_app_arrow hO1' hO2) hO3, hC_ty⟩

/-- Lemma `typeurz`, Item 4(c): $\delta^y \vdash V : R : *$. -/
theorem typeurz_4c {R : RuleSet} (hR : R.HasHigherOrder) :
    HasTypeF3 R [declY0] urzV urzR (Term.sort .star) := by
  have hR_ty := hasTypeF_urzR hR
  have h4b : HasTypeF R ([declY0, declZ0 2] ++ [declO])
      (Term.app
        (Term.app (Term.app (Term.var oVar) (projTerm 1 3))
          (Term.app (Term.var oVar) (projTerm 2 3)))
        (Term.app (Term.var oVar) (projTerm 3 3)))
      urzC := (hasTypeF3_iff.mp (typeurz_4b hR)).1
  have ho_lam : HasTypeF R ([declY0] ++ [declZ0 2])
      (Term.bind .lam oVar diamond urzO
        (Term.app
          (Term.app (Term.app (Term.var oVar) (projTerm 1 3))
            (Term.app (Term.var oVar) (projTerm 2 3)))
          (Term.app (Term.var oVar) (projTerm 3 3))))
      urzR' := by
    rw [declO_def] at h4b
    rw [urzR'_def]
    exact hasTypeF_lam_arrow (by simp) (by simp [oVar]) h4b
      (by simpa [urzR'_def] using hasTypeF_urzR' hR)
  have hV : HasTypeF R [declY0] urzV urzR := by
    rw [urzV_def, urzR_def]
    exact hasTypeF_lam_declZ0 ho_lam (by rw [← urzR_def]; exact hR_ty)
  exact hasTypeF3_iff.mpr ⟨hV, hR_ty⟩

private lemma isLegalCtx_y0_h {R : RuleSet} :
    IsLegalCtx true R [declY0, declH] := by
  have hc := hasTypeF_y0_component (isLegalCtx_y0 (R := R)) (by simp)
  have hHty := hasTypeF_arrow (hc.2.1 2)
    (hasTypeF_arrow hc.2.2.2.2.2.1 (hasTypeF_y0_of_mem isLegalCtx_y0 (by simp)))
  rw [show ([declY0, declH] : Context) = [declY0] ++ [declH] from rfl, declH_def]
  exact isLegalCtx_append_ofVar (by simp [hVar])
    (by simpa [hVar_sort, urzC1_def, urzC2_def] using hHty)

private lemma isLegalCtx_y0_h_r {R : RuleSet} (hR : R.HasHigherOrder) :
    IsLegalCtx true R [declY0, declH, declR] := by
  have hlegH := isLegalCtx_y0_h (R := R)
  have hR_ty : HasTypeF R [declY0, declH] urzR (Term.sort .star) :=
    HasType.weak_right_append (Δ₁ := [declY0]) (Δ₂ := [declH]) (hasTypeF_urzR hR) hlegH
  rw [show ([declY0, declH, declR] : Context) = [declY0, declH] ++ [declR] from rfl, declR_def]
  exact isLegalCtx_append_ofVar (by simp [hVar, rVar]) (by simpa [rVar_sort] using hR_ty)

/-- Lemma `typeurz`, Item 5(a): $\Delta^{y,h,r} \vdash r\,P_{i,2} : R_i : *$ for $i = 1, 2$. -/
theorem typeurz_5a {R : RuleSet} (hR : R.HasHigherOrder) :
    HasTypeF3 R [declY0, declH, declR] (Term.app (Term.var rVar) (projTerm 1 2))
      urzR1 (Term.sort .star) ∧
    HasTypeF3 R [declY0, declH, declR] (Term.app (Term.var rVar) (projTerm 2 2))
      urzR2 (Term.sort .star) := by
  have hlegR := isLegalCtx_y0_h_r hR
  have hr_ty : HasTypeF R [declY0, declH, declR] (Term.var rVar) urzR :=
    hasTypeF_ofVar_of_mem hlegR (by rw [← declR_def]; simp)
  rw [urzR_def] at hr_ty
  have hc := hasTypeF_y0_component hlegR (by simp)
  have hR1_ty := hasTypeF_arrow (HasType.weak_right_append (Δ₁ := [declY0]) (Δ₂ := [declH, declR])
    (hasTypeF_urzE hR) hlegR) (hc.2.1 2)
  have hR2_ty := hasTypeF_arrow (HasType.weak_right_append (Δ₁ := [declY0]) (Δ₂ := [declH, declR])
    (hasTypeF_urzD hR) hlegR) hc.2.2.2.2.2.1
  have hrdec : rdec [declY0, declH, declR] = [] := by
    rw [declY0_def, declY_def, declH_def, declR_def,
      rdec_cons_ofVar, rdec_cons_ofVar, rdec_cons_ofVar, rdec_nil]
  refine ⟨?_, ?_⟩
  · have happ := HasType.app hr_ty
      (hasTypeF_projTerm_of_legal hR hlegR (i := 1) (q := 2) (by decide) (by decide)) fun _ _ ↦ by
        rw [hrdec]; exact restrSat_projTerm_nil (by decide) (by decide)
    exact hasTypeF3_iff.mpr ⟨hasTypeF_conv_betaConv happ hR1_ty
      (Relation.EqvGen.reflTransGen_le_eqvGen Term.BetaStep _ _ viewingedrasinter_R1.1), hR1_ty⟩
  · have happ := HasType.app hr_ty
      (hasTypeF_projTerm_of_legal hR hlegR (i := 2) (q := 2) (by decide) (by decide)) fun _ _ ↦ by
        rw [hrdec]; exact restrSat_projTerm_nil (by decide) (by decide)
    exact hasTypeF3_iff.mpr ⟨hasTypeF_conv_betaConv happ hR2_ty
      (Relation.EqvGen.reflTransGen_le_eqvGen Term.BetaStep _ _ viewingedrasinter_R2.1), hR2_ty⟩

/-- Lemma `typeurz`, Item 5(b): $\Delta^{y,h,r} \vdash r\,P_{1,2}\,T : C_1 : *$. -/
theorem typeurz_5b {R : RuleSet} (hR : R.HasHigherOrder) :
    HasTypeF3 R [declY0, declH, declR]
      (Term.app (Term.app (Term.var rVar) (projTerm 1 2)) urzT) urzC1 (Term.sort .star) := by
  have hlegR := isLegalCtx_y0_h_r hR
  have h5a := (hasTypeF3_iff.mp (typeurz_5a hR).1).1
  rw [urzR1_def] at h5a
  exact hasTypeF3_iff.mpr
    ⟨hasTypeF_app_arrow h5a
      (HasType.weak_right_append (Δ₁ := [declY0]) (Δ₂ := [declH, declR])
        (hasTypeF3_iff.mp (typeurz_2 hR)).1 hlegR),
      (hasTypeF_y0_component hlegR (by simp)).2.1 2⟩

/-- Lemma `typeurz`, Item 5(c): $\Delta^{y,h,r} \vdash r\,P_{2,2}\,J : C_2 : *$. -/
theorem typeurz_5c {R : RuleSet} (hR : R.HasHigherOrder) :
    HasTypeF3 R [declY0, declH, declR]
      (Term.app (Term.app (Term.var rVar) (projTerm 2 2)) urzJ) urzC2 (Term.sort .star) := by
  have hlegR := isLegalCtx_y0_h_r hR
  have h5a := (hasTypeF3_iff.mp (typeurz_5a hR).2).1
  rw [urzR2_def] at h5a
  exact hasTypeF3_iff.mpr
    ⟨hasTypeF_app_arrow h5a
      (HasType.weak_right_append (Δ₁ := [declY0]) (Δ₂ := [declH, declR])
        (hasTypeF3_iff.mp (typeurz_3 hR)).1 hlegR),
      (hasTypeF_y0_component hlegR (by simp)).2.2.2.2.2.1⟩

/-- Lemma `typeurz`, Item 6:
$\Delta^{y,h,r} \vdash L : y : *$ and $\Delta^{y,h} \vdash \lambda \delta^r.\,L : \Pi \delta^r.\, y
: *$.
-/
theorem typeurz_6 {R : RuleSet} (hR : R.HasHigherOrder) :
    HasTypeF3 R [declY0, declH, declR] urzL y0 (Term.sort .star) ∧
    HasTypeF3 R [declY0, declH] (Term.bind .lam rVar diamond urzR urzL)
      (Term.bind .pi rVar diamond urzR y0) (Term.sort .star) := by
  have hlegH := isLegalCtx_y0_h (R := R)
  have hlegR := isLegalCtx_y0_h_r hR
  have hh_ty : HasTypeF R [declY0, declH, declR] (Term.var hVar)
      (arrow urzC1 (arrow urzC2 y0)) :=
    hasTypeF_ofVar_of_mem hlegR (by rw [← declH_def]; simp)
  have hL : HasTypeF R ([declY0, declH] ++ [declR]) urzL y0 :=
    hasTypeF_app_arrow (hasTypeF_app_arrow hh_ty (hasTypeF3_iff.mp (typeurz_5b hR)).1)
      (hasTypeF3_iff.mp (typeurz_5c hR)).1
  have hy0_R := hasTypeF_y0_of_mem hlegR (by simp)
  have hpi : HasTypeF R [declY0, declH] (Term.bind .pi rVar diamond urzR y0) (Term.sort .star) := by
    have hy0_snoc : HasTypeF R (Context.snoc [declY0, declH] ⟨rVar, diamond, urzR⟩)
        y0 (Term.sort .star) := by
      simpa [Context.snoc_eq_append, declR_def, Decl.ofVar_def] using hy0_R
    exact .pi hy0_snoc
      (HasType.weak_right_append (Δ₁ := [declY0]) (Δ₂ := [declH]) (hasTypeF_urzR hR) hlegH)
      R.star_mem
  exact ⟨hasTypeF3_iff.mpr ⟨hL, hy0_R⟩,
    hasTypeF3_iff.mpr ⟨hasTypeF_lam_ofVar (by rwa [← declR_def]) hpi, hpi⟩⟩

/-- Lemma `typeurz`, Item 7: $\Delta^{y,h} \vdash U : y : *$. -/
theorem typeurz_7 {R : RuleSet} (hR : R.HasHigherOrder) :
    HasTypeF3 R [declY0, declH] urzU y0 (Term.sort .star) := by
  have hlegH := isLegalCtx_y0_h (R := R)
  have happ : HasTypeF R [declY0, declH] urzU (y0.subst rVar urzV) :=
    .app (hasTypeF3_iff.mp (typeurz_6 hR).2).1
      (HasType.weak_right_append (Δ₁ := [declY0]) (Δ₂ := [declH])
        (hasTypeF3_iff.mp (typeurz_4c hR)).1 hlegH)
      (fun _ hne ↦ by rcases hne with ⟨_, hb⟩; exact absurd hb (Finset.notMem_empty _))
  rw [show y0.subst rVar urzV = y0 from by rw [y0_def, Term.subst_var_ne (by simp [rVar])]] at happ
  exact hasTypeF3_iff.mpr ⟨happ, hasTypeF_y0_of_mem hlegH (by simp)⟩

/-! ### Typability of Urzyczyn's Term -/

/-- Urzyczyn's pure $\lambda$-term
$\dot{U} = (\lambda r.\, h\,(r\,(\lambda f\,\lambda s.\,f\,s))\,(r\,(\lambda q\,\lambda g.\,
g\,q)))\,(\lambda o.\,o\,o\,o)$. -/
def uDot : LTerm :=
  LTerm.app (LTerm.lam 1 (LTerm.app
    (LTerm.app (LTerm.var 0)
      (LTerm.app (LTerm.var 1) (LTerm.lam 3 (LTerm.lam 4 (LTerm.app (LTerm.var 3) (LTerm.var 4))))))
    (LTerm.app (LTerm.var 1) (LTerm.lam 5 (LTerm.lam 6 (LTerm.app (LTerm.var 6) (LTerm.var 5)))))))
    (LTerm.lam 2 (LTerm.app (LTerm.app (LTerm.var 2) (LTerm.var 2)) (LTerm.var 2)))

lemma uDot_def : uDot =
    LTerm.app (LTerm.lam 1 (LTerm.app
      (LTerm.app (LTerm.var 0) (LTerm.app (LTerm.var 1)
        (LTerm.lam 3 (LTerm.lam 4 (LTerm.app (LTerm.var 3) (LTerm.var 4))))))
      (LTerm.app (LTerm.var 1)
        (LTerm.lam 5 (LTerm.lam 6 (LTerm.app (LTerm.var 6) (LTerm.var 5)))))))
      (LTerm.lam 2 (LTerm.app (LTerm.app (LTerm.var 2) (LTerm.var 2)) (LTerm.var 2))) := by rfl

/-- Type erasure of `urzU` equals Urzyczyn's pure $\lambda$-term `uDot`. -/
theorem TE_urzU : TE urzU = uDot := by
  have hT : TE urzT = LTerm.lam 3 (LTerm.lam 4 (LTerm.app (LTerm.var 3) (LTerm.var 4))) := by
    rw [urzT_def, zVar_def, TE_lam_box, fVar_def, TE_lam_star, sVar_def, TE_lam_star,
      TE_app_of_sharp_zero (by simp), TE_var_star, TE_var_star]
  have hJ : TE urzJ = LTerm.lam 5 (LTerm.lam 6 (LTerm.app (LTerm.var 6) (LTerm.var 5))) := by
    rw [urzJ_def, zVar_def, TE_lam_box, qVar_def, TE_lam_star, gVar_def, TE_lam_star,
      TE_app_of_sharp_zero (by simp), TE_var_star, TE_var_star]
  have hL : TE urzL =
      LTerm.app
        (LTerm.app (LTerm.var 0)
          (LTerm.app (LTerm.var 1)
            (LTerm.lam 3 (LTerm.lam 4 (LTerm.app (LTerm.var 3) (LTerm.var 4))))))
        (LTerm.app (LTerm.var 1)
          (LTerm.lam 5 (LTerm.lam 6 (LTerm.app (LTerm.var 6) (LTerm.var 5))))) := by
    rw [urzL_def, TE_app_of_sharp_zero (by simp [rVar]), TE_app_of_sharp_zero (by simp [rVar]),
      hVar_def, TE_var_star, TE_app_of_sharp_zero (by simp [urzT, fVar]),
      TE_app_of_sharp_one (sharp_projTerm 1 2), rVar_def, TE_var_star, hT,
      TE_app_of_sharp_zero (by simp [urzJ, qVar]),
      TE_app_of_sharp_one (sharp_projTerm 2 2), TE_var_star, hJ]
  have hV : TE urzV =
      LTerm.lam 2 (LTerm.app (LTerm.app (LTerm.var 2) (LTerm.var 2)) (LTerm.var 2)) := by
    rw [urzV_def, zVar_def, TE_lam_box, oVar_def, TE_lam_star, TE_app_of_sharp_zero (by simp),
      TE_app_of_sharp_zero (by simp), TE_app_of_sharp_one (sharp_projTerm 1 3),
      TE_app_of_sharp_one (sharp_projTerm 2 3), TE_app_of_sharp_one (sharp_projTerm 3 3),
      TE_var_star]
  rw [urzU_def, TE_app_of_sharp_zero (by simp [urzV, oVar]), rVar_def, TE_lam_star, hL, hV,
    uDot_def]

/-- Urzyczyn's term $\dot{U}$ is typable in $\lambda^{\mathbfit{R}}_{\mathsf{f}}$ for every
higher-order rule set $\mathbfit{R}$ (`HasHigherOrder`). -/
theorem urzyczyn_isTypable {R : RuleSet} (hR : R.HasHigherOrder) : IsTypable R uDot :=
  (isTypable_def R uDot).mpr ⟨[declY0, declH], urzU, y0, typeurz_7 hR, TE_urzU⟩

/-- Urzyczyn's term $\dot{U}$ is typable in $\widehat{\lambda\omega}_{\mathsf{f}}$. -/
theorem urzyczyn_isTypable_lambdaOmega : IsTypable RuleSet.lambdaOmega uDot :=
  urzyczyn_isTypable RuleSet.lambdaOmega_hasHigherOrder

/-- Urzyczyn's term $\dot{U}$ is typable in $\widehat{\lambda C}_{\mathsf{f}}$. -/
theorem urzyczyn_isTypable_lambdaC : IsTypable RuleSet.lambdaC uDot :=
  urzyczyn_isTypable RuleSet.lambdaC_hasHigherOrder

end

end Papers.arxiv_2405_00440
