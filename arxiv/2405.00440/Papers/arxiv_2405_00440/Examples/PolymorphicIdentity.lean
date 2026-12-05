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
# Section 4.1 Simple Examples: Polymorphic Identity and Self-Application

This module formalizes Subsection 4.1 (`sec:simple-examples`) of `arXiv:2405.00440`:
the needed terms and declarations (`uVar`, `wVar`, `exU`, `declU`, `exV`, `exW'`, `exW`, `declW`),
Example 1 (`derexamplely`, items 1--20, simulating polymorphic identity with intersection types),
and Example 2 (`derexamplelyint`, items 21--32, typing $(\lambda w.\,w\,w)(\lambda u.\,u)$ in
intersection-types style).

## Main declarations

- `Papers.arxiv_2405_00440.uVar`, `Papers.arxiv_2405_00440.wVar`,
  `Papers.arxiv_2405_00440.exU`, `Papers.arxiv_2405_00440.declU`,
  `Papers.arxiv_2405_00440.exV`, `Papers.arxiv_2405_00440.exW'`,
  `Papers.arxiv_2405_00440.exW`, `Papers.arxiv_2405_00440.declW`:
  terms and declarations of Section 4.1.
- `Papers.arxiv_2405_00440.derexamplely_1` .. `Papers.arxiv_2405_00440.derexamplely_20`:
  all 20 items of Example `derexamplely`, including the counterexample
  (`derexamplely_8_counterexample`) and sharp repair (`derexamplely_8_repaired`) for Item 8 and
  multi-step reduction repairs (`derexamplely_18_not_one_step`, `derexamplely_18_repaired`,
  `derexamplely_19_not_one_step`, `derexamplely_19_repaired`) for Items 18 and 19.
- `Papers.arxiv_2405_00440.derexamplelyint_21` ..
  `Papers.arxiv_2405_00440.derexamplelyint_32`: all 12 items of Example `derexamplelyint`.

## Source correspondence

Corresponds to `main.tex` (Subsection `sec:simple-examples`,
lines 849--1055, Examples `derexamplely` and `derexamplelyint`).
-/

namespace Papers.arxiv_2405_00440

public section

/-! ### Needed Terms and Declarations (`main.tex:852–865`) -/

/-- Term variable $u^*$. -/
def uVar : Var := .star 0

/-- Term variable $w^*$. -/
def wVar : Var := .star 1

/-- Type $U = z_2\,y\,\overline{y}$. -/
noncomputable def exU : Term := appList (z0 2) [y0, overline y0]

/-- Declaration $\delta^u = u\,\diamond : U$. -/
noncomputable def declU : Decl := Decl.ofVar uVar exU

/-- Type $V = z_2\,\overline{y}\,\overline{y}^2$. -/
noncomputable def exV : Term := appList (z0 2) [overline y0, overlinePow y0 2]

/-- Polymorphic identity term $W' = \lambda \delta^{z_2}.\,\lambda \delta^u.\, u$. -/
noncomputable def exW' : Term :=
  Term.bind .lam (zVar 0 2) (restrProj 2) (starPow 2)
    (Term.bind .lam uVar diamond exU (Term.var uVar))

/-- Polymorphic identity type $W = \Pi \delta^{z_2}.\,\Pi \delta^u.\, U$. -/
noncomputable def exW : Term :=
  Term.bind .pi (zVar 0 2) (restrProj 2) (starPow 2)
    (Term.bind .pi uVar diamond exU exU)

/-- Declaration $\delta^w = w\,\diamond : W$. -/
noncomputable def declW : Decl := Decl.ofVar wVar exW

lemma uVar_def : uVar = .star 0 := by rfl
lemma wVar_def : wVar = .star 1 := by rfl
lemma exU_def : exU = appList (z0 2) [y0, overline y0] := by rfl
lemma declU_def : declU = Decl.ofVar uVar exU := by rfl
lemma exV_def : exV = appList (z0 2) [overline y0, overlinePow y0 2] := by rfl
lemma exW'_def :
    exW' = Term.bind .lam (zVar 0 2) (restrProj 2) (starPow 2)
      (Term.bind .lam uVar diamond exU (Term.var uVar)) := by rfl
lemma exW_def :
    exW = Term.bind .pi (zVar 0 2) (restrProj 2) (starPow 2)
      (Term.bind .pi uVar diamond exU exU) := by rfl
lemma declW_def : declW = Decl.ofVar wVar exW := by rfl

@[simp] lemma uVar_sort : uVar.sort = .star := by rfl
@[simp] lemma wVar_sort : wVar.sort = .star := by rfl
@[simp] lemma uVar_ne_wVar : uVar ≠ wVar := by rw [uVar_def, wVar_def]; simp
@[simp] lemma wVar_ne_uVar : wVar ≠ uVar := by rw [uVar_def, wVar_def]; simp
@[simp] lemma uVar_ne_yVar (j : ℕ) : uVar ≠ yVar j := by simp [uVar]
@[simp] lemma yVar_ne_uVar (j : ℕ) : yVar j ≠ uVar := by simp [uVar]
@[simp] lemma uVar_ne_zVar (j q : ℕ) : uVar ≠ zVar j q := by simp [uVar]
@[simp] lemma zVar_ne_uVar (j q : ℕ) : zVar j q ≠ uVar := by simp [uVar]
@[simp] lemma wVar_ne_yVar (j : ℕ) : wVar ≠ yVar j := by simp [wVar]
@[simp] lemma yVar_ne_wVar (j : ℕ) : yVar j ≠ wVar := by simp [wVar]
@[simp] lemma wVar_ne_zVar (j q : ℕ) : wVar ≠ zVar j q := by simp [wVar]
@[simp] lemma zVar_ne_wVar (j q : ℕ) : zVar j q ≠ wVar := by simp [wVar]

@[simp] lemma declU_var : declU.var = uVar := by simp [declU_def]
@[simp] lemma declU_restr : declU.restr = diamond := by simp [declU_def]
@[simp] lemma declU_type : declU.type = exU := by simp [declU_def]
@[simp] lemma declW_var : declW.var = wVar := by simp [declW_def]
@[simp] lemma declW_restr : declW.restr = diamond := by simp [declW_def]
@[simp] lemma declW_type : declW.type = exW := by simp [declW_def]

@[simp] lemma sharp_exU : exU.sharp = 1 := by simp [exU]
@[simp] lemma tsort_exU : exU.tsort = .star := by simp [exU, Term.tsort_def]
@[simp] lemma freeVars_exU : exU.freeVars = {zVar 0 2, yVar 0} := by
  ext v
  simp only [exU, freeVars_appList, freeVars_z0, freeVars_y0, freeVars_overline,
    List.foldr_cons, List.foldr_nil, Finset.union_empty, Finset.mem_union,
    Finset.mem_insert, Finset.mem_singleton]
  tauto

@[simp] lemma sharp_exV : exV.sharp = 1 := by simp [exV]
@[simp] lemma tsort_exV : exV.tsort = .star := by simp [exV, Term.tsort_def]
@[simp] lemma freeVars_exV : exV.freeVars = {zVar 0 2, yVar 0} := by
  ext v
  simp only [exV, freeVars_appList, freeVars_z0, freeVars_overline, freeVars_overlinePow,
    freeVars_y0, List.foldr_cons, List.foldr_nil, Finset.union_empty, Finset.mem_union,
    Finset.mem_insert, Finset.mem_singleton]
  tauto

@[simp] lemma sharp_exW : exW.sharp = 1 := by simp [exW]
@[simp] lemma tsort_exW : exW.tsort = .star := by simp [exW, Term.tsort_def]

/-- $W = \Pi\delta^{z_2}.\, (U \to U)$. -/
theorem exW_eq_pi_arrow :
    exW = Term.bind .pi (zVar 0 2) (restrProj 2) (starPow 2) (arrow exU exU) := by
  rw [exW_def, arrow_eq_bind (w := uVar) (by simp) (by simp)]

/-! ### Private Structural and Rewriting Helpers -/

private lemma hasTypeF3_iff_ex {R : RuleSet} {Δ : Context} {A B C : Term} :
    HasTypeF3 R Δ A B C ↔ HasTypeF R Δ A B ∧ HasTypeF R Δ B C :=
  Iff.of_eq (hasType3_def true R Δ A B C)

private lemma mem_one_two_iff {i : ℕ} : i ∈ ({1, 2} : Finset ℕ) ↔ 1 ≤ i ∧ i ≤ 2 := by
  simp only [Finset.mem_insert, Finset.mem_singleton]
  omega

private lemma isNF_overlinePow_y0 (i : ℕ) : IsNF Term.BetaStep (overlinePow y0 i) := by
  rw [y0_def]
  exact isNF_overlinePow (isNF_var (yVar 0)) i

private lemma subst_y0_z0 (i : ℕ) : y0.subst (zVar 0 2) (projTerm i 2) = y0 :=
  Term.subst_of_notMem_freeVars (by simp) _

private lemma subst_overline_y0_z0 (i : ℕ) :
    (overline y0).subst (zVar 0 2) (projTerm i 2) = overline y0 :=
  Term.subst_of_notMem_freeVars (by simp) _

private lemma subst_overlinePow_y0_z0 (k i : ℕ) :
    (overlinePow y0 k).subst (zVar 0 2) (projTerm i 2) = overlinePow y0 k :=
  Term.subst_of_notMem_freeVars (by simp) _

private lemma subst_exU_proj (i : ℕ) :
    exU.subst (zVar 0 2) (projTerm i 2) = appList (projTerm i 2) [y0, overline y0] := by
  rw [exU_def, z0_def, appList_cons, appList_cons, appList_nil, appList_cons, appList_cons,
    appList_nil, Term.subst_app, Term.subst_app, Term.subst_var_self, subst_y0_z0,
    subst_overline_y0_z0]

private lemma not_betaStep_appList_two {F A B T : Term} (hB : IsNF Term.BetaStep B)
    (hnotapp : ∀ X Y, T ≠ Term.app X Y) : ¬ Term.BetaStep (appList F [A, B]) T := by
  intro h
  have aux : ∀ M₀ M₁ : Term, Term.BetaStep M₀ M₁ →
      M₀ = Term.app (Term.app F A) B → M₁ = T → False := by
    intro M₀ M₁ h hM₀ hM₁
    cases h with
    | beta x ρ T₀ B₀ C =>
      obtain ⟨hL, _⟩ := Term.app_inj.mp hM₀
      exact absurd hL (Term.bind_ne_app _ _ _ _ _ _ _)
    | appL _ _ =>
      exact hnotapp _ _ hM₁.symm
    | @appR _ _ B' hstep =>
      obtain ⟨_, rfl⟩ := Term.app_inj.mp hM₀
      exact hB B' hstep
    | bindRestrErase _ _ _ _ _ _
    | bindType _ _ _ _ _ | bindBody _ _ _ _ _ =>
      exact absurd hM₀ (Term.bind_ne_app _ _ _ _ _ _ _)
  have h0 : appList F [A, B] = Term.app (Term.app F A) B := by
    rw [appList_cons, appList_cons, appList_nil]
  exact aux _ _ h h0 rfl

private lemma not_betaStep_bind_lam_diamond_var {u : Var} {A B : Term}
    (hnot : ¬ Term.BetaStep A B) :
    ¬ Term.BetaStep (Term.bind .lam u diamond A (Term.var u))
      (Term.bind .lam u diamond B (Term.var u)) := by
  intro h
  have aux : ∀ M₀ M₁ : Term, Term.BetaStep M₀ M₁ →
      M₀ = Term.bind .lam u diamond A (Term.var u) →
      M₁ = Term.bind .lam u diamond B (Term.var u) → False := by
    intro M₀ M₁ h hM₀ hM₁
    cases h with
    | beta _ _ _ _ _ | appL _ _ | appR _ _ =>
      exact absurd hM₀.symm (Term.bind_ne_app _ _ _ _ _ _ _)
    | @bindRestrErase _ _ _ a _ _ _ ha _ =>
      obtain ⟨_, _, rfl, _⟩ := Term.bind_inj_head hM₀.symm
      exact Finset.notMem_empty a ha
    | @bindType _ _ _ A₀ A₁ _ hs =>
      obtain ⟨_, _, _, rfl⟩ := Term.bind_inj_head hM₀.symm
      obtain ⟨_, _, _, rfl⟩ := Term.bind_inj_head hM₁.symm
      exact hnot hs
    | @bindBody _ x₀ _ _ B₀ _ hs =>
      obtain ⟨_, _, _, _⟩ := Term.bind_inj_head hM₀.symm
      obtain ⟨z, hzs, hz⟩ := Term.exists_freshVar u.sort
        (insert u (insert x₀ (({u} : Finset Var) ∪ B₀.freeVars)))
      have hsw := Term.bind_inj_of_fresh hM₀.symm hzs
        (Or.inr fun hm ↦ by
          rw [Term.freeVars_var, Finset.mem_singleton] at hm
          exact hz (by simp [hm]))
        (Or.inr fun hm ↦ hz (by simp [hm]))
      have hs1 := Term.betaStep_swapVar x₀ z hs
      rw [← hsw] at hs1
      have hs2 := Term.betaStep_swapVar u z hs1
      rw [Term.swapVar_involutive] at hs2
      exact isNF_var _ _ hs2
  exact aux _ _ h rfl rfl

private lemma rdec_declY0_declZ0_2 :
    rdec [declY0, declZ0 2] = [rdeclZ0 2 (by decide)] := by
  have hy : declY0.restr = ∅ := declY0_restr
  have hz : (declZ0 2).restr.Nonempty := by
    rw [declZ0_restr]
    exact restrProj_nonempty (by decide)
  change rdec (declY0 :: [declZ0 2]) = [rdeclZ0 2 (by decide)]
  rw [rdec_cons_empty hy, rdec_cons_nonempty hz, rdec_nil, List.cons.injEq]
  refine ⟨?_, rfl⟩
  ext <;> simp [rdeclZ0_var, rdeclZ0_restr]

private lemma rdec_declY0 : rdec [declY0] = [] := by
  have hy : declY0.restr = ∅ := declY0_restr
  change rdec (declY0 :: []) = []
  rw [rdec_cons_empty hy, rdec_nil]

private lemma rdec_declY0_declW : rdec [declY0, declW] = [] := by
  have hy : declY0.restr = ∅ := declY0_restr
  have hw : declW.restr = ∅ := declW_restr
  change rdec (declY0 :: declW :: []) = []
  rw [rdec_cons_empty hy, rdec_cons_empty hw, rdec_nil]

private lemma isLegalCtx_declY0 {R : RuleSet} : IsLegalCtx true R [declY0] := by
  rw [declY0_def]
  exact isLegalCtx_singleton_declY 0

private lemma ctx_snoc_declZ0_2 :
    ([declY0, declZ0 2] : Context) = Context.snoc [declY0] (declZ0 2) := by
  rw [Context.snoc_def]; rfl

/-! ### Example 1 (`derexamplely`, `main.tex:867–971`, Items 1–20) -/

/-- Item 5 of Example `derexamplely`: $\Delta^{y,z_2}$ is legal. -/
theorem derexamplely_5 {R : RuleSet} (hR : R.HasHigherOrder) :
    IsLegalCtx true R [declY0, declZ0 2] := by
  have hnot : zVar 0 2 ∉ Context.vars [declY0] := by
    rw [Context.vars_cons, Context.vars_nil]
    simp
  rw [ctx_snoc_declZ0_2, declZ0_def]
  exact isLegalCtx_snoc_declZ hR isLegalCtx_declY0 (by decide) hnot

/-- Item 6 of Example `derexamplely`: $\Delta^{y,z_2} \vdash y : *$,
$\Delta^{y,z_2} \vdash \overline{y} : *$, and $\Delta^{y,z_2} \vdash \overline{y}^2 : *$. -/
theorem derexamplely_6 {R : RuleSet} (hR : R.HasHigherOrder) :
    HasTypeF R [declY0, declZ0 2] y0 (Term.sort .star) ∧
      HasTypeF R [declY0, declZ0 2] (overline y0) (Term.sort .star) ∧
      HasTypeF R [declY0, declZ0 2] (overlinePow y0 2) (Term.sort .star) := by
  have hleg := derexamplely_5 hR
  have hy : HasTypeF R [declY0, declZ0 2] y0 (Term.sort .star) := by
    rw [y0_def]
    exact hasTypeF_yVar_of_mem hleg (by rw [declY0_def]; exact List.mem_cons_self)
  exact ⟨hy, hasTypeF_overline hy, hasTypeF_overlinePow hy 2⟩

/-- Item 1 of Example `derexamplely`: $\Delta^{y,z_2} \vdash U : *$. -/
theorem derexamplely_1 {R : RuleSet} (hR : R.HasHigherOrder) :
    HasTypeF R [declY0, declZ0 2] exU (Term.sort .star) := by
  have hleg := derexamplely_5 hR
  obtain ⟨hy, hovy, _⟩ := derexamplely_6 hR
  have hz : HasTypeF R [declY0, declZ0 2] (z0 2) (starPow 2) := by
    rw [z0_def]
    exact hasTypeF_zVar_of_mem hleg (by rw [declZ0_def]; simp)
  have h := hasTypeF_appList_starPow_of_list (by decide) hz (Bs := [y0, overline y0])
    (by decide) fun B hB ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hB
    rcases hB with rfl | rfl <;> assumption
  rw [← exU_def] at h
  simpa [starPow_zero] using h

/-- Item 2 of Example `derexamplely`: $\Delta^{y,z_2,u} \vdash u : U$. -/
theorem derexamplely_2 {R : RuleSet} (hR : R.HasHigherOrder) :
    HasTypeF R [declY0, declZ0 2, declU] (Term.var uVar) exU := by
  have hctx : ([declY0, declZ0 2, declU] : Context) =
      Context.snoc [declY0, declZ0 2] declU := by
    rw [Context.snoc_def]; rfl
  have hnot : uVar ∉ Context.vars [declY0, declZ0 2] := by
    rw [Context.vars_cons, Context.vars_cons, Context.vars_nil]
    simp
  have hleg : IsLegalCtx true R [declY0, declZ0 2, declU] := by
    rw [hctx, declU_def]
    exact isLegalCtx_snoc_ofVar hnot (by simpa using derexamplely_1 hR)
  have hmem : ⟨uVar, diamond, exU⟩ ∈ ([declY0, declZ0 2, declU] : Context) := by
    rw [← Decl.ofVar_def, ← declU_def]
    simp
  exact hasTypeF_var_of_mem hleg hmem

/-- Item 3 of Example `derexamplely`:
$\Delta^{y,z_2} \vdash (\lambda \delta^u.\, u) : (\Pi \delta^u.\, U) : *$. -/
theorem derexamplely_3 {R : RuleSet} (hR : R.HasHigherOrder) :
    HasTypeF3 R [declY0, declZ0 2]
      (Term.bind .lam uVar diamond exU (Term.var uVar))
      (Term.bind .pi uVar diamond exU exU) (Term.sort .star) := by
  rw [hasTypeF3_iff_ex]
  have hU := derexamplely_1 hR
  have hu := derexamplely_2 hR
  have hctx : ([declY0, declZ0 2, declU] : Context) =
      Context.snoc [declY0, declZ0 2] ⟨uVar, diamond, exU⟩ := by
    rw [Context.snoc_def, declU_def, Decl.ofVar_def]
    rfl
  have hleg_u : IsLegalCtx true R (Context.snoc [declY0, declZ0 2] ⟨uVar, diamond, exU⟩) := by
    rw [← hctx]
    exact hasType_isLegalCtx hu
  have hpi : HasTypeF R [declY0, declZ0 2]
      (Term.bind .pi uVar diamond exU exU) (Term.sort .star) :=
    .pi (hasType_weak_legal hleg_u hU) hU R.star_mem
  have hlam : HasTypeF R [declY0, declZ0 2]
      (Term.bind .lam uVar diamond exU (Term.var uVar))
      (Term.bind .pi uVar diamond exU exU) := by
    have hu' : HasTypeF R (Context.snoc [declY0, declZ0 2] declU) (Term.var uVar) exU := by
      simpa [Context.snoc_def] using hu
    simpa [declU_var, declU_restr, declU_type] using HasType.lam (δ := declU) hu'
      (by simpa [declU_var, declU_restr, declU_type] using hpi)
  exact ⟨hlam, hpi⟩

/-- Item 4 of Example `derexamplely`: $\delta^y \vdash W' : W : *$. -/
theorem derexamplely_4 {R : RuleSet} (hR : R.HasHigherOrder) :
    HasTypeF3 R [declY0] exW' exW (Term.sort .star) := by
  rw [hasTypeF3_iff_ex]
  obtain ⟨hbody_lam, hbody_pi⟩ := hasTypeF3_iff_ex.mp (derexamplely_3 hR)
  have hstar2 : HasTypeF R [declY0] (starPow 2) (Term.sort .box) :=
    hasTypeF_starPow_of_legal hR isLegalCtx_declY0 2
  have hpi_body : HasTypeF R (Context.snoc [declY0] ⟨zVar 0 2, restrProj 2, starPow 2⟩)
      (Term.bind .pi uVar diamond exU exU) (Term.sort .star) := by
    simpa [ctx_snoc_declZ0_2, declZ0_def, declZ_def] using hbody_pi
  have hpi : HasTypeF R [declY0] exW (Term.sort .star) := by
    rw [exW_def]
    exact .pi hpi_body hstar2 hR.box_star_mem
  have hlam : HasTypeF R [declY0] exW' exW := by
    rw [exW'_def, exW_def]
    have hlam_body : HasTypeF R (Context.snoc [declY0] (declZ0 2))
        (Term.bind .lam uVar diamond exU (Term.var uVar))
        (Term.bind .pi uVar diamond exU exU) := by
      rwa [← ctx_snoc_declZ0_2]
    have hpi' : HasTypeF R [declY0]
        (Term.bind .pi (declZ0 2).var (declZ0 2).restr (declZ0 2).type
          (Term.bind .pi uVar diamond exU exU))
        (Term.sort .star) := by
      simpa [declZ0_var, declZ0_restr, declZ0_type, exW_def] using hpi
    simpa [declZ0_var, declZ0_restr, declZ0_type] using HasType.lam (δ := declZ0 2) hlam_body hpi'
  exact ⟨hlam, hpi⟩

/-- Item 7 of Example `derexamplely`: $\Delta^{y,z_2} \vdash z_2 : *_2$ and
$\Delta^{y,z_2} \vdash V : *$. -/
theorem derexamplely_7 {R : RuleSet} (hR : R.HasHigherOrder) :
    HasTypeF R [declY0, declZ0 2] (z0 2) (starPow 2) ∧
      HasTypeF R [declY0, declZ0 2] exV (Term.sort .star) := by
  have hleg := derexamplely_5 hR
  obtain ⟨_, hovy, hovy2⟩ := derexamplely_6 hR
  have hz : HasTypeF R [declY0, declZ0 2] (z0 2) (starPow 2) := by
    rw [z0_def]
    exact hasTypeF_zVar_of_mem hleg (by rw [declZ0_def]; simp)
  have hV : HasTypeF R [declY0, declZ0 2] exV (Term.sort .star) := by
    have h := hasTypeF_appList_starPow_of_list (by decide) hz
      (Bs := [overline y0, overlinePow y0 2]) (by decide) fun B hB ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hB
      rcases hB with rfl | rfl <;> assumption
    rw [← exV_def] at h
    simpa [starPow_zero] using h
  exact ⟨hz, hV⟩

/-- Item 8 (left equality) of Example `derexamplely`:
$(\Pi \delta^u.\, U)[z_2 := P_{i,2}] = (P_{i,2}\,y\,\overline{y}) \to
(P_{i,2}\,y\,\overline{y})$ for $i \in \{1, 2\}$. -/
theorem derexamplely_8_eq_left :
    ∀ i ∈ ({1, 2} : Finset ℕ),
      (Term.bind .pi uVar diamond exU exU).subst (zVar 0 2) (projTerm i 2) =
        arrow (appList (projTerm i 2) [y0, overline y0])
          (appList (projTerm i 2) [y0, overline y0]) := by
  intro i hi
  obtain ⟨hi1, hi2⟩ := mem_one_two_iff.mp hi
  have hfv : uVar ∉ (projTerm i 2).freeVars := by
    simp [freeVars_projTerm_of_mem hi1 hi2]
  rw [Term.subst_bind .pi (by simp) hfv, ← Restriction.subst_def, Restriction.subst_empty,
    subst_exU_proj]
  have hsort : uVar.sort = (appList (projTerm i 2) [y0, overline y0]).tsort := by
    simp [Term.tsort_def]
  have huA : uVar ∉ (appList (projTerm i 2) [y0, overline y0]).freeVars := by
    simp [freeVars_projTerm_of_mem hi1 hi2]
  exact (arrow_eq_bind hsort huA).symm

/-- Item 8 (right equality) of Example `derexamplely`:
$V[z_2 := P_{i,2}] = P_{i,2}\,\overline{y}\,\overline{y}^2$ for $i \in \{1, 2\}$. -/
theorem derexamplely_8_eq_right :
    ∀ i ∈ ({1, 2} : Finset ℕ),
      exV.subst (zVar 0 2) (projTerm i 2) =
        appList (projTerm i 2) [overline y0, overlinePow y0 2] := by
  intro i _
  rw [exV_def, z0_def, appList_cons, appList_cons, appList_nil, appList_cons, appList_cons,
    appList_nil, Term.subst_app, Term.subst_app, Term.subst_var_self, subst_overline_y0_z0,
    subst_overlinePow_y0_z0]

/-- Item 8 (counterexample to literal `main.tex:908` middle term $\overline{y}^2$ at $i = 1$):
$((\Pi \delta^u.\, U)[z_2 := P_{1,2}]) \neq_\beta \overline{y}^2$. -/
theorem derexamplely_8_counterexample :
    ¬ Term.BetaConv
      ((Term.bind .pi uVar diamond exU exU).subst (zVar 0 2) (projTerm 1 2))
      (overlinePow y0 2) := by
  rw [derexamplely_8_eq_left 1 (by simp)]
  have hred1 : Term.MultiBeta (appList (projTerm 1 2) [y0, overline y0]) y0 := by
    have h := multiBeta_projTerm_appList (i := 1) (q := 2) (by decide) (by decide)
      [y0, overline y0] rfl
    simpa using h
  have hred : Term.MultiBeta
      (arrow (appList (projTerm 1 2) [y0, overline y0])
        (appList (projTerm 1 2) [y0, overline y0]))
      (overline y0) := by
    conv_rhs => rw [overline_def]
    exact MultiBeta.arrow (by simp [Term.tsort_def]) hred1 hred1
  have hconv : Term.BetaConv
      (arrow (appList (projTerm 1 2) [y0, overline y0])
        (appList (projTerm 1 2) [y0, overline y0]))
      (overline y0) :=
    Relation.EqvGen.reflTransGen_le_eqvGen Term.BetaStep _ _ hred
  have hne : overline y0 ≠ overlinePow y0 2 := by
    intro heq
    rw [overlinePow_succ, overlinePow_one, overline_inj] at heq
    rw [overline_def, y0_def] at heq
    exact arrow_ne_var (Term.var (yVar 0)) (Term.var (yVar 0)) (yVar 0) heq.symm
  have hnf1 : IsNF Term.BetaStep (overline y0) := by
    rw [y0_def]
    exact isNF_overline (isNF_var (yVar 0))
  have hnot := not_betaConv_of_isNF_ne hnf1 (isNF_overlinePow_y0 2) hne
  intro hbad
  exact hnot (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ hconv) hbad)

/-- Item 8 (sharp repair) of Example `derexamplely`: replacing $\overline{y}^2$ by
$\overline{y}^i$ yields $((\Pi \delta^u.\, U)[z_2 := P_{i,2}]) =_\beta \overline{y}^i =_\beta
V[z_2 := P_{i,2}]$ for $i \in \{1, 2\}$. -/
theorem derexamplely_8_repaired :
    ∀ i ∈ ({1, 2} : Finset ℕ),
      Term.BetaConv
        ((Term.bind .pi uVar diamond exU exU).subst (zVar 0 2) (projTerm i 2))
        (overlinePow y0 i) ∧
      Term.BetaConv (overlinePow y0 i) (exV.subst (zVar 0 2) (projTerm i 2)) := by
  intro i hi
  rw [derexamplely_8_eq_left i hi, derexamplely_8_eq_right i hi]
  rcases Finset.mem_insert.mp hi with rfl | hi2
  · have hL : Term.MultiBeta (appList (projTerm 1 2) [y0, overline y0]) y0 := by
      simpa using multiBeta_projTerm_appList (i := 1) (q := 2) (by decide) (by decide)
        [y0, overline y0] rfl
    have hR : Term.MultiBeta (appList (projTerm 1 2) [overline y0, overlinePow y0 2])
        (overlinePow y0 1) := by
      rw [overlinePow_one]
      simpa using multiBeta_projTerm_appList (i := 1) (q := 2) (by decide) (by decide)
        [overline y0, overlinePow y0 2] rfl
    have hL' : Term.MultiBeta
        (arrow (appList (projTerm 1 2) [y0, overline y0])
          (appList (projTerm 1 2) [y0, overline y0]))
        (overlinePow y0 1) := by
      conv_rhs => rw [overlinePow_one, overline_def]
      exact MultiBeta.arrow (by simp [Term.tsort_def]) hL hL
    exact ⟨Relation.EqvGen.reflTransGen_le_eqvGen Term.BetaStep _ _ hL',
      Relation.EqvGen.symm _ _ (Relation.EqvGen.reflTransGen_le_eqvGen Term.BetaStep _ _ hR)⟩
  · obtain rfl : i = 2 := Finset.mem_singleton.mp hi2
    have hL : Term.MultiBeta (appList (projTerm 2 2) [y0, overline y0]) (overline y0) := by
      simpa using multiBeta_projTerm_appList (i := 2) (q := 2) (by decide) (by decide)
        [y0, overline y0] rfl
    have hR : Term.MultiBeta (appList (projTerm 2 2) [overline y0, overlinePow y0 2])
        (overlinePow y0 2) := by
      simpa using multiBeta_projTerm_appList (i := 2) (q := 2) (by decide) (by decide)
        [overline y0, overlinePow y0 2] rfl
    have hL' : Term.MultiBeta
        (arrow (appList (projTerm 2 2) [y0, overline y0])
          (appList (projTerm 2 2) [y0, overline y0]))
        (overlinePow y0 2) := by
      conv_rhs => rw [overlinePow_succ, overlinePow_one, overline_def]
      exact MultiBeta.arrow (by simp [Term.tsort_def]) hL hL
    exact ⟨Relation.EqvGen.reflTransGen_le_eqvGen Term.BetaStep _ _ hL',
      Relation.EqvGen.symm _ _ (Relation.EqvGen.reflTransGen_le_eqvGen Term.BetaStep _ _ hR)⟩

/-- Item 8 (outer conversion) of Example `derexamplely`:
$((\Pi \delta^u.\, U)[z_2 := P_{i,2}]) =_\beta V[z_2 := P_{i,2}]$ for $i \in \{1, 2\}$. -/
theorem derexamplely_8_outer :
    ∀ i ∈ ({1, 2} : Finset ℕ),
      Term.BetaConv
        ((Term.bind .pi uVar diamond exU exU).subst (zVar 0 2) (projTerm i 2))
        (exV.subst (zVar 0 2) (projTerm i 2)) := by
  intro i hi
  obtain ⟨h1, h2⟩ := derexamplely_8_repaired i hi
  exact Relation.EqvGen.trans _ _ _ h1 h2

/-- Item 9 of Example `derexamplely`:
$\varepsilon \Vdash (\Pi \delta^u.\, U)[z_2 := P_{i,2}]\,\overline{\in}\{V[z_2 := P_{i,2}]\}$
for $i \in \{1, 2\}$. -/
theorem derexamplely_9 :
    ∀ i ∈ ({1, 2} : Finset ℕ),
      RestrSat []
        ((Term.bind .pi uVar diamond exU exU).subst (zVar 0 2) (projTerm i 2))
        {exV.subst (zVar 0 2) (projTerm i 2)} :=
  fun i hi ↦ restrSat_nil_singleton_iff.mpr (derexamplely_8_outer i hi)

/-- Item 10 of Example `derexamplely`:
$\gamma^{z_2} \Vdash (\Pi \delta^u.\, U)\,\overline{\in}\{V\}$. -/
theorem derexamplely_10 :
    RestrSat [rdeclZ0 2 (by decide)] (Term.bind .pi uVar diamond exU exU) {exV} := by
  refine .ctR (by simp) fun a ha ↦ ?_
  rw [rdeclZ0_restr] at ha
  rcases mem_restrProj_iff.mp ha with ⟨i, hi1, hi2, rfl⟩
  have hi : i ∈ ({1, 2} : Finset ℕ) := mem_one_two_iff.mpr ⟨hi1, hi2⟩
  simpa [rdeclZ0_var, Restriction.subst_insert, Restriction.subst_empty] using derexamplely_9 i hi

/-- Item 11 of Example `derexamplely`:
$\Delta^{y,z_2} \vdash (\lambda \delta^u.\, u) : V : *$. -/
theorem derexamplely_11 {R : RuleSet} (hR : R.HasHigherOrder) :
    HasTypeF3 R [declY0, declZ0 2]
      (Term.bind .lam uVar diamond exU (Term.var uVar)) exV (Term.sort .star) := by
  rw [hasTypeF3_iff_ex]
  have hlam := (hasTypeF3_iff_ex.mp (derexamplely_3 hR)).1
  have hV := (derexamplely_7 hR).2
  have hsat : RestrSat (rdec [declY0, declZ0 2])
      (Term.bind .pi uVar diamond exU exU) {exV} := by
    rw [rdec_declY0_declZ0_2]
    exact derexamplely_10
  exact ⟨.conv hlam hV (fun _ ↦ hsat) (fun hc ↦ by cases hc), hV⟩

/-- Equality showing $\Pi \delta^{z_2}.\, V = \bigcap^\cdot\{\overline{y}, \overline{y}^2\}$. -/
theorem exW_inter_eq :
    Term.bind .pi (zVar 0 2) (restrProj 2) (starPow 2) exV =
      interType [overline y0, overlinePow y0 2] := by
  have hnot : ∀ A ∈ ([overline y0, overlinePow y0 2] : List Term),
      zVar 0 ([overline y0, overlinePow y0 2] : List Term).length ∉ A.freeVars := by
    intro A hA
    simp only [List.length_cons, List.length_nil, List.mem_cons, List.not_mem_nil,
      or_false] at hA ⊢
    rcases hA with rfl | rfl <;> simp
  have h := interType_eq_of_notMem hnot
  simp only [List.length_cons, List.length_nil] at h
  rw [exV_def, z0_def]
  exact h.symm

/-- Item 12 of Example `derexamplely`:
$\delta^y \vdash W' : (\Pi \delta^{z_2}.\, V) : *$. -/
theorem derexamplely_12 {R : RuleSet} (hR : R.HasHigherOrder) :
    HasTypeF3 R [declY0] exW'
      (Term.bind .pi (zVar 0 2) (restrProj 2) (starPow 2) exV) (Term.sort .star) := by
  rw [hasTypeF3_iff_ex]
  obtain ⟨hbody, hV⟩ := hasTypeF3_iff_ex.mp (derexamplely_11 hR)
  have hstar2 : HasTypeF R [declY0] (starPow 2) (Term.sort .box) :=
    hasTypeF_starPow_of_legal hR isLegalCtx_declY0 2
  have hpi : HasTypeF R [declY0]
      (Term.bind .pi (zVar 0 2) (restrProj 2) (starPow 2) exV) (Term.sort .star) :=
    .pi (by simpa [ctx_snoc_declZ0_2, declZ0_def, declZ_def] using hV) hstar2 hR.box_star_mem
  have hlam : HasTypeF R [declY0] exW'
      (Term.bind .pi (zVar 0 2) (restrProj 2) (starPow 2) exV) := by
    rw [exW'_def]
    have hbody' : HasTypeF R (Context.snoc [declY0] (declZ0 2))
        (Term.bind .lam uVar diamond exU (Term.var uVar)) exV := by
      rwa [← ctx_snoc_declZ0_2]
    have hpi' : HasTypeF R [declY0]
        (Term.bind .pi (declZ0 2).var (declZ0 2).restr (declZ0 2).type exV)
        (Term.sort .star) := by
      simpa [declZ0_var, declZ0_restr, declZ0_type] using hpi
    simpa [declZ0_var, declZ0_restr, declZ0_type] using HasType.lam (δ := declZ0 2) hbody' hpi'
  exact ⟨hlam, hpi⟩

/-- Item 13 of Example `derexamplely`: $\delta^y$ is legal. -/
theorem derexamplely_13 {R : RuleSet} : IsLegalCtx true R [declY0] :=
  isLegalCtx_declY0

/-- Item 14 of Example `derexamplely`:
$\delta^y \vdash P_{i,2} : *_2 : \square$ for $i \in \{1, 2\}$. -/
theorem derexamplely_14 {R : RuleSet} (hR : R.HasHigherOrder) :
    ∀ i ∈ ({1, 2} : Finset ℕ),
      HasTypeF3 R [declY0] (projTerm i 2) (starPow 2) (Term.sort .box) := by
  intro i hi
  obtain ⟨hi1, hi2⟩ := mem_one_two_iff.mp hi
  exact hasTypeF3_projTerm_of_legal hR (derexamplely_13 (R := R)) hi1 hi2

/-- Item 15 of Example `derexamplely`:
$\varepsilon \Vdash P_{i,2}\,\rho^{P..2}$ for $i \in \{1, 2\}$. -/
theorem derexamplely_15 :
    ∀ i ∈ ({1, 2} : Finset ℕ), RestrSat [] (projTerm i 2) (restrProj 2) := by
  intro i hi
  obtain ⟨hi1, hi2⟩ := mem_one_two_iff.mp hi
  exact .ref (mem_restrProj_iff.mpr ⟨i, hi1, hi2, rfl⟩) (.refl _)

/-- Item 16 of Example `derexamplely`:
$\mathrm{rdec}(\delta^y) \Vdash P_{i,2}\,\rho^{P..2}$ for $i \in \{1, 2\}$. -/
theorem derexamplely_16 :
    ∀ i ∈ ({1, 2} : Finset ℕ), RestrSat (rdec [declY0]) (projTerm i 2) (restrProj 2) := by
  intro i hi
  rw [rdec_declY0]
  exact derexamplely_15 i hi

/-- Item 17 of Example `derexamplely`:
$\delta^y \vdash (\lambda \delta^u.\, u)[z_2 := P_{i,2}] : V[z_2 := P_{i,2}] : *$
for $i \in \{1, 2\}$. -/
theorem derexamplely_17 {R : RuleSet} (hR : R.HasHigherOrder) :
    ∀ i ∈ ({1, 2} : Finset ℕ),
      HasTypeF3 R [declY0]
        ((Term.bind .lam uVar diamond exU (Term.var uVar)).subst (zVar 0 2) (projTerm i 2))
        (exV.subst (zVar 0 2) (projTerm i 2)) (Term.sort .star) := by
  intro i hi
  rw [hasTypeF3_iff_ex]
  obtain ⟨h11, hV⟩ := hasTypeF3_iff_ex.mp (derexamplely_11 hR)
  have hP := (hasTypeF3_iff_ex.mp (derexamplely_14 hR i hi)).1
  have hctx : ([declY0, declZ0 2] : Context) =
      Context.snoc [declY0] ⟨zVar 0 2, restrProj 2, starPow 2⟩ := by
    rw [Context.snoc_def, declZ0_def, declZ_def]
    rfl
  rw [hctx] at h11 hV
  have hleft := HasTypeF.subst_head h11 hP (fun _ ↦ derexamplely_16 i hi)
  have hright : HasTypeF R [declY0] (exV.subst (zVar 0 2) (projTerm i 2)) (Term.sort .star) := by
    simpa using HasTypeF.subst_head hV hP (fun _ ↦ derexamplely_16 i hi)
  exact ⟨hleft, hright⟩

/-- Item 18 (equality) of Example `derexamplely`:
$(\lambda \delta^u.\, u)[z_2 := P_{i,2}] = \lambda (u\,\diamond : P_{i,2}\,y\,\overline{y}).\, u$
for $i \in \{1, 2\}$. -/
theorem derexamplely_18_eq :
    ∀ i ∈ ({1, 2} : Finset ℕ),
      (Term.bind .lam uVar diamond exU (Term.var uVar)).subst (zVar 0 2) (projTerm i 2) =
        Term.bind .lam uVar diamond (appList (projTerm i 2) [y0, overline y0]) (Term.var uVar) := by
  intro i hi
  obtain ⟨hi1, hi2⟩ := mem_one_two_iff.mp hi
  have hfv : uVar ∉ (projTerm i 2).freeVars := by
    simp [freeVars_projTerm_of_mem hi1 hi2]
  rw [Term.subst_bind .lam (by simp) hfv, ← Restriction.subst_def, Restriction.subst_empty,
    subst_exU_proj, Term.subst_var_ne (by simp)]

/-- Item 18 (counterexample to single-step $\to_\beta$):
two $\beta$-steps are needed to reduce $P_{i,2}\,y\,\overline{y}$ to $\overline{y}^{i-1}$. -/
theorem derexamplely_18_not_one_step :
    ∀ i ∈ ({1, 2} : Finset ℕ),
      ¬ Term.BetaStep
        (Term.bind .lam uVar diamond (appList (projTerm i 2) [y0, overline y0]) (Term.var uVar))
        (Term.bind .lam uVar diamond (overlinePow y0 (i - 1)) (Term.var uVar)) := by
  intro i hi
  have hnf : IsNF Term.BetaStep (overline y0) := by
    rw [y0_def]
    exact isNF_overline (isNF_var (yVar 0))
  refine not_betaStep_bind_lam_diamond_var (not_betaStep_appList_two hnf fun X Y ↦ ?_)
  rcases Finset.mem_insert.mp hi with rfl | hi2
  · rw [Nat.sub_self, overlinePow_zero, y0_def]
    exact Term.var_ne_app (yVar 0) X Y
  · obtain rfl : i = 2 := Finset.mem_singleton.mp hi2
    rw [show 2 - 1 = 1 from rfl, overlinePow_one, overline_def]
    exact arrow_ne_app y0 y0 X Y

/-- Item 18 (repaired multi-step $\rrightarrow_\beta$) of Example `derexamplely`:
$(\lambda (u\,\diamond : P_{i,2}\,y\,\overline{y}).\, u) \rrightarrow_\beta
(\lambda (u\,\diamond : \overline{y}^{i-1}).\, u)$ for $i \in \{1, 2\}$. -/
theorem derexamplely_18_repaired :
    ∀ i ∈ ({1, 2} : Finset ℕ),
      Term.MultiBeta
        (Term.bind .lam uVar diamond (appList (projTerm i 2) [y0, overline y0]) (Term.var uVar))
        (Term.bind .lam uVar diamond (overlinePow y0 (i - 1)) (Term.var uVar)) := by
  intro i hi
  refine Term.multiBeta_bindType .lam uVar diamond (Term.var uVar) ?_
  rcases Finset.mem_insert.mp hi with rfl | hi2
  · simpa using multiBeta_projTerm_appList (i := 1) (q := 2) (by decide) (by decide)
      [y0, overline y0] rfl
  · obtain rfl : i = 2 := Finset.mem_singleton.mp hi2
    simpa using multiBeta_projTerm_appList (i := 2) (q := 2) (by decide) (by decide)
      [y0, overline y0] rfl

/-- Item 19 (equality) of Example `derexamplely`:
$V[z_2 := P_{i,2}] = P_{i,2}\,\overline{y}\,\overline{y}^2$ for $i \in \{1, 2\}$. -/
theorem derexamplely_19_eq :
    ∀ i ∈ ({1, 2} : Finset ℕ),
      exV.subst (zVar 0 2) (projTerm i 2) =
        appList (projTerm i 2) [overline y0, overlinePow y0 2] :=
  derexamplely_8_eq_right

/-- Item 19 (counterexample to single-step $\to_\beta$):
two $\beta$-steps are needed to reduce $P_{i,2}\,\overline{y}\,\overline{y}^2$ to
$\overline{y}^i$. -/
theorem derexamplely_19_not_one_step :
    ∀ i ∈ ({1, 2} : Finset ℕ),
      ¬ Term.BetaStep
        (appList (projTerm i 2) [overline y0, overlinePow y0 2]) (overlinePow y0 i) := by
  intro i hi
  refine not_betaStep_appList_two (isNF_overlinePow_y0 2) fun X Y ↦ ?_
  rcases Finset.mem_insert.mp hi with rfl | hi2
  · rw [overlinePow_one, overline_def]
    exact arrow_ne_app y0 y0 X Y
  · obtain rfl : i = 2 := Finset.mem_singleton.mp hi2
    rw [overlinePow_succ, overlinePow_one, overline_def]
    exact arrow_ne_app (overline y0) (overline y0) X Y

/-- Item 19 (repaired multi-step $\rrightarrow_\beta$) of Example `derexamplely`:
$P_{i,2}\,\overline{y}\,\overline{y}^2 \rrightarrow_\beta \overline{y}^i$ for $i \in \{1, 2\}$. -/
theorem derexamplely_19_repaired :
    ∀ i ∈ ({1, 2} : Finset ℕ),
      Term.MultiBeta (appList (projTerm i 2) [overline y0,
        overlinePow y0 2]) (overlinePow y0 i) := by
  intro i hi
  rcases Finset.mem_insert.mp hi with rfl | hi2
  · rw [overlinePow_one]
    simpa using multiBeta_projTerm_appList (i := 1) (q := 2)
      (by decide) (by decide) [overline y0, overlinePow y0 2] rfl
  · obtain rfl : i = 2 := Finset.mem_singleton.mp hi2
    simpa using multiBeta_projTerm_appList (i := 2) (q := 2) (by decide) (by decide)
      [overline y0, overlinePow y0 2] rfl

/-- Item 20 of Example `derexamplely`:
$\delta^y \vdash (\lambda (u\,\diamond : \overline{y}^{i-1}).\, u) : \overline{y}^i : *$
for $i \in \{1, 2\}$. -/
theorem derexamplely_20 {R : RuleSet} (hR : R.HasHigherOrder) :
    ∀ i ∈ ({1, 2} : Finset ℕ),
      HasTypeF3 R [declY0]
        (Term.bind .lam uVar diamond (overlinePow y0 (i - 1)) (Term.var uVar))
        (overlinePow y0 i) (Term.sort .star) := by
  intro i hi
  rw [hasTypeF3_iff_ex]
  obtain ⟨h17L, h17R⟩ := hasTypeF3_iff_ex.mp (derexamplely_17 hR i hi)
  rw [derexamplely_18_eq i hi] at h17L
  have hterm : HasTypeF R [declY0]
      (Term.bind .lam uVar diamond (overlinePow y0 (i - 1)) (Term.var uVar))
      (exV.subst (zVar 0 2) (projTerm i 2)) :=
    h17L.subject_reduction_multi (derexamplely_18_repaired i hi)
  have hconv : Term.MultiBeta (exV.subst (zVar 0 2) (projTerm i 2)) (overlinePow y0 i) := by
    rw [derexamplely_19_eq i hi]
    exact derexamplely_19_repaired i hi
  have hty : HasTypeF R [declY0] (overlinePow y0 i) (Term.sort .star) :=
    h17R.subject_reduction_multi hconv
  have hsat : RestrSat (rdec [declY0]) (exV.subst (zVar 0 2) (projTerm i 2))
      {overlinePow y0 i} := by
    rw [rdec_declY0, restrSat_nil_singleton_iff]
    exact Relation.EqvGen.reflTransGen_le_eqvGen Term.BetaStep _ _ hconv
  exact ⟨.conv hterm hty (fun _ ↦ hsat) (fun hc ↦ by cases hc), hty⟩

/-! ### Example 2 (`derexamplelyint`, `main.tex:973–1055`, Items 21–32) -/

/-- Item 21 of Example `derexamplelyint`: $\delta^y \vdash W : * : \square$. -/
theorem derexamplelyint_21 {R : RuleSet} (hR : R.HasHigherOrder) :
    HasTypeF3 R [declY0] exW (Term.sort .star) (Term.sort .box) := by
  rw [hasTypeF3_iff_ex]
  have hW := (hasTypeF3_iff_ex.mp (derexamplely_4 hR)).2
  exact ⟨hW, HasType.weak_right_append (Δ₁ := []) (Δ₂ := [declY0]) .ax (derexamplely_13 (R := R))⟩

/-- Item 23 of Example `derexamplelyint`: $\Delta^{y,w}$ is legal. -/
theorem derexamplelyint_23 {R : RuleSet} (hR : R.HasHigherOrder) :
    IsLegalCtx true R [declY0, declW] := by
  have hW := (hasTypeF3_iff_ex.mp (derexamplely_4 hR)).2
  have hnot : wVar ∉ Context.vars [declY0] := by
    rw [Context.vars_cons, Context.vars_nil]
    simp
  have hctx : ([declY0, declW] : Context) = Context.snoc [declY0] declW := by
    rw [Context.snoc_def]; rfl
  rw [hctx, declW_def]
  exact isLegalCtx_snoc_ofVar hnot (by simpa using hW)

/-- Item 22 of Example `derexamplelyint`: $\Delta^{y,w} \vdash w : W : *$. -/
theorem derexamplelyint_22 {R : RuleSet} (hR : R.HasHigherOrder) :
    HasTypeF3 R [declY0, declW] (Term.var wVar) exW (Term.sort .star) := by
  have hmem : ⟨wVar, diamond, exW⟩ ∈ ([declY0, declW] : Context) := by
    rw [← Decl.ofVar_def, ← declW_def]
    simp
  have h := hasTypeF3_var_of_mem (derexamplelyint_23 hR) hmem
  rwa [wVar_sort] at h

/-- Item 24 of Example `derexamplelyint`:
$\Delta^{y,w} \vdash P_{i,2} : *_2 : \square$ for $i \in \{1, 2\}$. -/
theorem derexamplelyint_24 {R : RuleSet} (hR : R.HasHigherOrder) :
    ∀ i ∈ ({1, 2} : Finset ℕ),
      HasTypeF3 R [declY0, declW] (projTerm i 2) (starPow 2) (Term.sort .box) := by
  intro i hi
  obtain ⟨hi1, hi2⟩ := mem_one_two_iff.mp hi
  exact hasTypeF3_projTerm_of_legal hR (derexamplelyint_23 hR) hi1 hi2

/-- Item 25 of Example `derexamplelyint`:
$\mathrm{rdec}(\Delta^{y,w}) \Vdash P_{i,2}\,\rho^{P..2}$ for $i \in \{1, 2\}$. -/
theorem derexamplelyint_25 :
    ∀ i ∈ ({1, 2} : Finset ℕ),
      RestrSat (rdec [declY0, declW]) (projTerm i 2) (restrProj 2) := by
  intro i hi
  rw [rdec_declY0_declW]
  exact derexamplely_15 i hi

/-- Item 26 of Example `derexamplelyint`:
$\Delta^{y,w} \vdash w\,P_{i,2} : (\Pi \delta^u.\, U)[z_2 := P_{i,2}] : *$
for $i \in \{1, 2\}$. -/
theorem derexamplelyint_26 {R : RuleSet} (hR : R.HasHigherOrder) :
    ∀ i ∈ ({1, 2} : Finset ℕ),
      HasTypeF3 R [declY0, declW] (Term.app (Term.var wVar) (projTerm i 2))
        ((Term.bind .pi uVar diamond exU exU).subst (zVar 0 2) (projTerm i 2))
        (Term.sort .star) := by
  intro i hi
  rw [hasTypeF3_iff_ex]
  have hw := (hasTypeF3_iff_ex.mp (derexamplelyint_22 hR)).1
  have hP24 := (hasTypeF3_iff_ex.mp (derexamplelyint_24 hR i hi)).1
  rw [exW_def] at hw
  have happ : HasTypeF R [declY0, declW] (Term.app (Term.var wVar) (projTerm i 2))
      ((Term.bind .pi uVar diamond exU exU).subst (zVar 0 2) (projTerm i 2)) :=
    .app hw hP24 (fun _ _ ↦ derexamplelyint_25 i hi)
  have hpi3 := (hasTypeF3_iff_ex.mp (derexamplely_3 hR)).2
  have hP14 := (hasTypeF3_iff_ex.mp (derexamplely_14 hR i hi)).1
  have hctxZ : ([declY0, declZ0 2] : Context) =
      Context.snoc [declY0] ⟨zVar 0 2, restrProj 2, starPow 2⟩ := by
    rw [Context.snoc_def, declZ0_def, declZ_def]
    rfl
  rw [hctxZ] at hpi3
  have hsub_star : HasTypeF R [declY0]
      ((Term.bind .pi uVar diamond exU exU).subst (zVar 0 2) (projTerm i 2))
      (Term.sort .star) := by
    simpa using HasTypeF.subst_head hpi3 hP14 (fun _ ↦ derexamplely_16 i hi)
  have hctxW : ([declY0, declW] : Context) = Context.snoc [declY0] declW := by
    rw [Context.snoc_def]; rfl
  have hty : HasTypeF R [declY0, declW]
      ((Term.bind .pi uVar diamond exU exU).subst (zVar 0 2) (projTerm i 2))
      (Term.sort .star) := by
    rw [hctxW]
    exact hasType_weak_legal (by simpa [← hctxW] using derexamplelyint_23 hR) hsub_star
  exact ⟨happ, hty⟩

/-- Item 27 of Example `derexamplelyint`:
$\Delta^{y,w} \vdash w\,P_{i,2} :
(\Pi (u\,\diamond : P_{i,2}\,y\,\overline{y}).\, P_{i,2}\,y\,\overline{y}) : *$
for $i \in \{1, 2\}$. -/
theorem derexamplelyint_27 {R : RuleSet} (hR : R.HasHigherOrder) :
    ∀ i ∈ ({1, 2} : Finset ℕ),
      HasTypeF3 R [declY0, declW] (Term.app (Term.var wVar) (projTerm i 2))
        (Term.bind .pi uVar diamond (appList (projTerm i 2) [y0, overline y0])
          (appList (projTerm i 2) [y0, overline y0]))
        (Term.sort .star) := by
  intro i hi
  obtain ⟨hi1, hi2⟩ := mem_one_two_iff.mp hi
  have h26 := derexamplelyint_26 hR i hi
  rw [derexamplely_8_eq_left i hi] at h26
  have hsort : uVar.sort = (appList (projTerm i 2) [y0, overline y0]).tsort := by
    simp [Term.tsort_def]
  have huA : uVar ∉ (appList (projTerm i 2) [y0, overline y0]).freeVars := by
    simp [freeVars_projTerm_of_mem hi1 hi2]
  rwa [arrow_eq_bind hsort huA] at h26

/-- Item 28 of Example `derexamplelyint`:
$\Delta^{y,w} \vdash w\,P_{1,2} : \overline{y} : *$. -/
theorem derexamplelyint_28 {R : RuleSet} (hR : R.HasHigherOrder) :
    HasTypeF3 R [declY0, declW]
      (Term.app (Term.var wVar) (projTerm 1 2)) (overline y0) (Term.sort .star) := by
  rw [hasTypeF3_iff_ex]
  have h26 := (hasTypeF3_iff_ex.mp (derexamplelyint_26 hR 1 (by simp))).1
  have hy : HasTypeF R [declY0, declW] y0 (Term.sort .star) := by
    rw [y0_def]
    exact hasTypeF_yVar_of_mem (derexamplelyint_23 hR) (by rw [declY0_def]; simp)
  have hovy : HasTypeF R [declY0, declW] (overline y0) (Term.sort .star) :=
    hasTypeF_overline hy
  have hsat : RestrSat (rdec [declY0, declW])
      ((Term.bind .pi uVar diamond exU exU).subst (zVar 0 2) (projTerm 1 2)) {overline y0} := by
    rw [rdec_declY0_declW, restrSat_nil_singleton_iff]
    rw [← overlinePow_one y0]
    exact (derexamplely_8_repaired 1 (by simp)).1
  exact ⟨.conv h26 hovy (fun _ ↦ hsat) (fun hc ↦ by cases hc), hovy⟩

/-- Item 29 of Example `derexamplelyint`:
$\Delta^{y,w} \vdash w\,P_{2,2} : (\overline{y} \to \overline{y}) : *$. -/
theorem derexamplelyint_29 {R : RuleSet} (hR : R.HasHigherOrder) :
    HasTypeF3 R [declY0, declW]
      (Term.app (Term.var wVar) (projTerm 2 2)) (arrow (overline y0) (overline y0))
      (Term.sort .star) := by
  rw [hasTypeF3_iff_ex]
  have h26 := (hasTypeF3_iff_ex.mp (derexamplelyint_26 hR 2 (by simp))).1
  have hy : HasTypeF R [declY0, declW] y0 (Term.sort .star) := by
    rw [y0_def]
    exact hasTypeF_yVar_of_mem (derexamplelyint_23 hR) (by rw [declY0_def]; simp)
  have hovy : HasTypeF R [declY0, declW] (overline y0) (Term.sort .star) :=
    hasTypeF_overline hy
  have hovy2 : HasTypeF R [declY0, declW] (arrow (overline y0) (overline y0)) (Term.sort .star) :=
    hasTypeF_arrow hovy hovy
  have hsat : RestrSat (rdec [declY0, declW])
      ((Term.bind .pi uVar diamond exU exU).subst (zVar 0 2) (projTerm 2 2))
      {arrow (overline y0) (overline y0)} := by
    rw [rdec_declY0_declW, restrSat_nil_singleton_iff]
    rw [← overline_def, ← overlinePow_one y0, ← overlinePow_succ y0 1]
    exact (derexamplely_8_repaired 2 (by simp)).1
  exact ⟨.conv h26 hovy2 (fun _ ↦ hsat) (fun hc ↦ by cases hc), hovy2⟩

/-- Item 30 of Example `derexamplelyint`:
$\Delta^{y,w} \vdash (w\,P_{2,2})\,(w\,P_{1,2}) : \overline{y} : *$. -/
theorem derexamplelyint_30 {R : RuleSet} (hR : R.HasHigherOrder) :
    HasTypeF3 R [declY0, declW]
      (Term.app (Term.app (Term.var wVar) (projTerm 2 2))
        (Term.app (Term.var wVar) (projTerm 1 2)))
      (overline y0) (Term.sort .star) := by
  rw [hasTypeF3_iff_ex]
  have h29 := (hasTypeF3_iff_ex.mp (derexamplelyint_29 hR)).1
  have h28 := (hasTypeF3_iff_ex.mp (derexamplelyint_28 hR)).1
  rw [arrow_def] at h29
  have hfv : Term.freshVar (overline y0).tsort (overline y0).freeVars ∉ (overline y0).freeVars :=
    Term.freshVar_not_mem _ _
  have happ : HasTypeF R [declY0, declW]
      (Term.app (Term.app (Term.var wVar) (projTerm 2 2))
        (Term.app (Term.var wVar) (projTerm 1 2)))
      (overline y0) := by
    have h := HasType.app h29 h28 (fun _ hne ↦ absurd hne Finset.not_nonempty_empty)
    rwa [Term.subst_of_notMem_freeVars hfv] at h
  have hy : HasTypeF R [declY0, declW] y0 (Term.sort .star) := by
    rw [y0_def]
    exact hasTypeF_yVar_of_mem (derexamplelyint_23 hR) (by rw [declY0_def]; simp)
  exact ⟨happ, hasTypeF_overline hy⟩

/-- Item 31 of Example `derexamplelyint`:
$\delta^y \vdash (\lambda \delta^w.\, (w\,P_{2,2})\,(w\,P_{1,2})) : (W \to \overline{y}) : *$. -/
theorem derexamplelyint_31 {R : RuleSet} (hR : R.HasHigherOrder) :
    HasTypeF3 R [declY0]
      (Term.bind .lam wVar diamond exW
        (Term.app (Term.app (Term.var wVar) (projTerm 2 2))
          (Term.app (Term.var wVar) (projTerm 1 2))))
      (arrow exW (overline y0)) (Term.sort .star) := by
  rw [hasTypeF3_iff_ex]
  have h30 := (hasTypeF3_iff_ex.mp (derexamplelyint_30 hR)).1
  have hW := (hasTypeF3_iff_ex.mp (derexamplely_4 hR)).2
  have hy : HasTypeF R [declY0] y0 (Term.sort .star) := by
    rw [y0_def]
    exact hasTypeF_yVar_of_mem (derexamplely_13 (R := R)) (by rw [declY0_def]; simp)
  have hovy : HasTypeF R [declY0] (overline y0) (Term.sort .star) :=
    hasTypeF_overline hy
  have har : HasTypeF R [declY0] (arrow exW (overline y0)) (Term.sort .star) :=
    hasTypeF_arrow hW hovy
  have hbind : arrow exW (overline y0) = Term.bind .pi wVar diamond exW (overline y0) :=
    arrow_eq_bind (w := wVar) (by simp) (by simp)
  have hlam : HasTypeF R [declY0]
      (Term.bind .lam wVar diamond exW
        (Term.app (Term.app (Term.var wVar) (projTerm 2 2))
          (Term.app (Term.var wVar) (projTerm 1 2))))
      (arrow exW (overline y0)) := by
    rw [hbind]
    have h30' : HasTypeF R (Context.snoc [declY0] declW)
        (Term.app (Term.app (Term.var wVar) (projTerm 2 2))
          (Term.app (Term.var wVar) (projTerm 1 2))) (overline y0) := by
      simpa [Context.snoc_def] using h30
    have har' : HasTypeF R [declY0]
        (Term.bind .pi declW.var declW.restr declW.type (overline y0)) (Term.sort .star) := by
      simpa [declW_var, declW_restr, declW_type, ← hbind] using har
    simpa [declW_var, declW_restr, declW_type] using HasType.lam (δ := declW) h30' har'
  exact ⟨hlam, har⟩

/-- Item 32 of Example `derexamplelyint`:
$\delta^y \vdash (\lambda \delta^w.\, (w\,P_{2,2})\,(w\,P_{1,2}))\,W' : \overline{y} : *$. -/
theorem derexamplelyint_32 {R : RuleSet} (hR : R.HasHigherOrder) :
    HasTypeF3 R [declY0]
      (Term.app
        (Term.bind .lam wVar diamond exW
          (Term.app (Term.app (Term.var wVar) (projTerm 2 2))
            (Term.app (Term.var wVar) (projTerm 1 2))))
        exW')
      (overline y0) (Term.sort .star) := by
  rw [hasTypeF3_iff_ex]
  have h31 := (hasTypeF3_iff_ex.mp (derexamplelyint_31 hR)).1
  have hW' := (hasTypeF3_iff_ex.mp (derexamplely_4 hR)).1
  have hbind : arrow exW (overline y0) = Term.bind .pi wVar diamond exW (overline y0) :=
    arrow_eq_bind (w := wVar) (by simp) (by simp)
  rw [hbind] at h31
  have happ : HasTypeF R [declY0]
      (Term.app
        (Term.bind .lam wVar diamond exW
          (Term.app (Term.app (Term.var wVar) (projTerm 2 2))
            (Term.app (Term.var wVar) (projTerm 1 2))))
        exW')
      (overline y0) := by
    have h := HasType.app h31 hW' (fun _ hne ↦ absurd hne Finset.not_nonempty_empty)
    rwa [Term.subst_of_notMem_freeVars (show wVar ∉ (overline y0).freeVars by simp)] at h
  have hy : HasTypeF R [declY0] y0 (Term.sort .star) := by
    rw [y0_def]
    exact hasTypeF_yVar_of_mem (derexamplely_13 (R := R)) (by rw [declY0_def]; simp)
  exact ⟨happ, hasTypeF_overline hy⟩

end

end Papers.arxiv_2405_00440
