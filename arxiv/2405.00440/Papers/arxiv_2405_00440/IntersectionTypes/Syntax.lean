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

public import Papers.arxiv_2405_00440.TypeSystem
public import Papers.arxiv_2405_00440.Metatheory.NoStarArg
public import Mathlib.Data.Nat.Pairing

import Mathlib.Data.Nat.Notation

/-!
# Section 4 Syntax Abbreviations, Projection Combinators, and Intersection Types

This module formalizes the standing Section 4 rule-set hypothesis `RuleSet.HasHigherOrder`, the
general syntax abbreviations (`arrow`, `starPow`, `appList`), the specialized projection and
variable building blocks (`yVar`, `xVar`, `zVar`, `projTerm`, `restrProj`, `declY`, `declX`,
`declZ`, `rdeclZ`) with multi-step projection reduction (`multiBeta_projTerm_appList`),
$\mathsf{f}$-cube intersection types (`interType`), the Section 4 shorthand abbreviations (`y0`,
`z0`, `overline`, `tilde`, `underline`, `overlinePow`, `underlineSub`), and structural normal-form
and non-convertibility helpers.

## Main declarations

- `Papers.arxiv_2405_00440.RuleSet.HasHigherOrder`,
  `Papers.arxiv_2405_00440.RuleSet.hasHigherOrder_iff`: standing Section 4 rule-set condition
  $\{(\square, \square), (\square, *)\} \subseteq \mathbfit{R}$.
- `Papers.arxiv_2405_00440.arrow`, `Papers.arxiv_2405_00440.starPow`,
  `Papers.arxiv_2405_00440.appList`: function-type arrow $A \to B$, iterated star kinds $*_i$,
  and left-nested application lists.
- `Papers.arxiv_2405_00440.yVar`, `Papers.arxiv_2405_00440.xVar`,
  `Papers.arxiv_2405_00440.zVar`, `Papers.arxiv_2405_00440.projTerm`,
  `Papers.arxiv_2405_00440.restrProj`, `Papers.arxiv_2405_00440.declY`,
  `Papers.arxiv_2405_00440.declX`, `Papers.arxiv_2405_00440.declZ`,
  `Papers.arxiv_2405_00440.rdeclZ`: disjoint box-variable families, projection combinators
  $P_{i,q}$, projection restriction sets $\rho^{P..q}$, and declarations.
- `Papers.arxiv_2405_00440.interType`: $\mathsf{f}$-cube intersection type
  $\bigcap^{\cdot}\{A_1,\dots,A_q\}$.
- `Papers.arxiv_2405_00440.y0`, `Papers.arxiv_2405_00440.z0`,
  `Papers.arxiv_2405_00440.overline`, `Papers.arxiv_2405_00440.tilde`,
  `Papers.arxiv_2405_00440.underline`, `Papers.arxiv_2405_00440.overlinePow`,
  `Papers.arxiv_2405_00440.underlineSub`: intersection-type abbreviations.
- `Papers.arxiv_2405_00440.isNF_arrow`, `Papers.arxiv_2405_00440.isNF_projTerm`,
  `Papers.arxiv_2405_00440.isNF_appList_var`,
  `Papers.arxiv_2405_00440.not_betaConv_of_isNF_ne`: normal-form structural helpers.

## Source correspondence

Corresponds to `main.tex` (Section `sec4`, Definition
`defpieces`, and Section 4 syntax definitions).

## Formalization Notes

None.
-/

namespace Papers.arxiv_2405_00440

public section

/-! ### Standing Section 4 Rule-Set Hypothesis (`sec4`) -/

namespace RuleSet

/-- Standing Section 4 assumption: $\{(\square, \square), (\square, *)\} \subseteq \mathbfit{R}$. -/
def HasHigherOrder (R : RuleSet) : Prop :=
  (CubeSort.box, CubeSort.box) ∈ R ∧ (CubeSort.box, CubeSort.star) ∈ R

@[simp]
lemma hasHigherOrder_def (R : RuleSet) :
    R.HasHigherOrder ↔ (CubeSort.box, CubeSort.box) ∈ R ∧ (CubeSort.box, CubeSort.star) ∈ R :=
  Iff.rfl

lemma HasHigherOrder.box_box_mem {R : RuleSet} (h : R.HasHigherOrder) :
    (CubeSort.box, CubeSort.box) ∈ R := h.1

lemma HasHigherOrder.box_star_mem {R : RuleSet} (h : R.HasHigherOrder) :
    (CubeSort.box, CubeSort.star) ∈ R := h.2

/-- The two higher-order systems in Section 4 are precisely $\widehat{\lambda\omega}$ and
$\widehat{\lambda C}$. -/
theorem hasHigherOrder_iff (R : RuleSet) :
    R.HasHigherOrder ↔ R = .lambdaOmega ∨ R = .lambdaC := by
  constructor
  · intro h
    rcases RuleSet.eq_one_of_eight R with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exfalso; simp [HasHigherOrder] at h
    · exfalso; simp [HasHigherOrder] at h
    · exfalso; simp [HasHigherOrder] at h
    · exfalso; simp [HasHigherOrder] at h
    · exfalso; simp [HasHigherOrder] at h
    · exact Or.inl rfl
    · exfalso; simp [HasHigherOrder] at h
    · exact Or.inr rfl
  · rintro (rfl | rfl) <;> simp [HasHigherOrder]

lemma lambdaOmega_hasHigherOrder : RuleSet.lambdaOmega.HasHigherOrder :=
  (hasHigherOrder_iff .lambdaOmega).mpr (Or.inl rfl)

lemma lambdaC_hasHigherOrder : RuleSet.lambdaC.HasHigherOrder :=
  (hasHigherOrder_iff .lambdaC).mpr (Or.inr rfl)

end RuleSet

/-! ### General Syntax Abbreviations (`sec4`) -/

/-- Non-dependent function type $A \to B = \Pi (w^\varsigma\,\diamond : A).\, B$ where
$\varsigma = \mathrm{tsort}(A)$ and $w^\varsigma \notin \mathrm{FV}(B)$. -/
noncomputable def arrow (A B : Term) : Term :=
  let w := Term.freshVar A.tsort B.freeVars
  Term.bind .pi w diamond A B

lemma arrow_def (A B : Term) :
    arrow A B = Term.bind .pi (Term.freshVar A.tsort B.freeVars) diamond A B := by rfl

/-- Representation of `arrow A B` using any binder variable `w` of sort `A.tsort` avoiding
`B.freeVars`. -/
lemma arrow_eq_bind {A B : Term} {w : Var} (hsort : w.sort = A.tsort)
    (hfree : w ∉ B.freeVars) : arrow A B = Term.bind .pi w diamond A B := by
  dsimp only [arrow]
  have hxs : w.sort = (Term.freshVar A.tsort B.freeVars).sort := by
    rw [Term.sort_freshVar, hsort]
  rw [Term.bind_alpha .pi (Term.freshVar A.tsort B.freeVars) w hxs diamond A B (Or.inr hfree),
    Term.swapVar_eq_self_of_notMem (Term.freshVar_not_mem A.tsort B.freeVars) hfree]

@[simp] lemma sharp_arrow (A B : Term) : (arrow A B).sharp = B.sharp := by simp [arrow]
@[simp] lemma tsort_arrow (A B : Term) : (arrow A B).tsort = B.tsort := by simp [Term.tsort_def]

@[simp]
lemma freeVars_arrow (A B : Term) : (arrow A B).freeVars = A.freeVars ∪ B.freeVars := by
  dsimp only [arrow]
  have hnot := Term.freshVar_not_mem A.tsort B.freeVars
  ext u
  simp only [Term.mem_freeVars_bind_iff, Finset.notMem_empty, false_and, exists_false,
    false_or, Finset.mem_union]
  exact ⟨by rintro (h | ⟨h, _⟩) <;> [exact Or.inl h; exact Or.inr h],
    by rintro (h | h) <;> [exact Or.inl h; exact Or.inr ⟨h, fun heq ↦ hnot (heq ▸ h)⟩]⟩

/-- Substitution distributes over `arrow` when `(A.subst x N).tsort = A.tsort`. -/
lemma arrow_subst {A B : Term} (x : Var) (N : Term)
    (hts : (A.subst x N).tsort = A.tsort) :
    (arrow A B).subst x N = arrow (A.subst x N) (B.subst x N) := by
  obtain ⟨w, hws, hw⟩ := Term.exists_freshVar A.tsort
    (insert x (B.freeVars ∪ N.freeVars ∪ (B.subst x N).freeVars))
  have hwx : w ≠ x := fun h ↦ hw (by simp [h])
  have hwB : w ∉ B.freeVars := fun h ↦ hw (by simp [h])
  have hwN : w ∉ N.freeVars := fun h ↦ hw (by simp [h])
  have hwBN : w ∉ (B.subst x N).freeVars := fun h ↦ hw (by simp [h])
  rw [arrow_eq_bind hws hwB, Term.subst_bind .pi hwx hwN,
    arrow_eq_bind (hws.trans hts.symm) hwBN]
  simp

lemma arrow_subst_of_sharp_eq {A B : Term} {x : Var} {N : Term}
    (hs : (A.subst x N).sharp = A.sharp) :
    (arrow A B).subst x N = arrow (A.subst x N) (B.subst x N) :=
  arrow_subst x N (by simp [Term.tsort_def, hs])

lemma arrow_perm (π : VarPerm) (A B : Term) :
    (arrow A B).perm π = arrow (A.perm π) (B.perm π) := by
  conv_lhs => dsimp only [arrow]; rw [Term.perm_bind]
  have hsort : (π.apply (Term.freshVar A.tsort B.freeVars)).sort = (A.perm π).tsort := by
    simp [Term.sort_freshVar, Term.tsort_def]
  have hnot : π.apply (Term.freshVar A.tsort B.freeVars) ∉ (B.perm π).freeVars := by
    simp [Term.mem_freeVars_perm_iff, Term.freshVar_not_mem]
  have hdiam : (by classical exact diamond.image (Term.perm π)) = diamond := by classical simp
  rw [hdiam, ← arrow_eq_bind hsort hnot]

lemma arrow_inj {A₁ A₂ B₁ B₂ : Term} : arrow A₁ B₁ = arrow A₂ B₂ ↔ A₁ = A₂ ∧ B₁ = B₂ := by
  constructor
  · intro h
    obtain ⟨w, hws, hw⟩ := Term.exists_freshVar A₁.tsort (B₁.freeVars ∪ B₂.freeVars)
    have hA : A₁ = A₂ := by dsimp only [arrow] at h; exact (Term.bind_inj_head h).2.2.2
    subst hA
    rw [arrow_eq_bind hws fun hm ↦ hw (Finset.mem_union_left _ hm),
      arrow_eq_bind hws fun hm ↦ hw (Finset.mem_union_right _ hm)] at h
    exact ⟨rfl, (Term.bind_inj_same.mp h).2.2⟩
  · rintro ⟨rfl, rfl⟩; rfl

lemma var_ne_arrow (v : Var) (A B : Term) : Term.var v ≠ arrow A B :=
  Term.var_ne_bind _ _ _ _ _ _
lemma arrow_ne_var (A B : Term) (v : Var) : arrow A B ≠ Term.var v := (var_ne_arrow v A B).symm
lemma app_ne_arrow (F X A B : Term) : Term.app F X ≠ arrow A B :=
  (Term.bind_ne_app _ _ _ _ _ _ _).symm
lemma arrow_ne_app (A B F X : Term) : arrow A B ≠ Term.app F X := (app_ne_arrow F X A B).symm

lemma BetaStep.arrow_left {A A' : Term} (B : Term) (hts : A'.tsort = A.tsort)
    (h : Term.BetaStep A A') : Term.BetaStep (arrow A B) (arrow A' B) := by
  let w := Term.freshVar A.tsort B.freeVars
  rw [arrow_eq_bind (Term.sort_freshVar _ _) (Term.freshVar_not_mem _ _),
    arrow_eq_bind ((Term.sort_freshVar _ _).trans hts.symm) (Term.freshVar_not_mem _ _)]
  exact Term.BetaStep.bindType .pi w diamond B h

lemma BetaStep.arrow_right (A : Term) {B B' : Term} (h : Term.BetaStep B B') :
    Term.BetaStep (arrow A B) (arrow A B') := by
  obtain ⟨w, hws, hw⟩ := Term.exists_freshVar A.tsort (B.freeVars ∪ B'.freeVars)
  rw [arrow_eq_bind hws fun hm ↦ hw (Finset.mem_union_left _ hm),
    arrow_eq_bind hws fun hm ↦ hw (Finset.mem_union_right _ hm)]
  exact Term.BetaStep.bindBody .pi w diamond A h

lemma MultiBeta.arrow_left {A A' : Term} (B : Term) (hts : A'.tsort = A.tsort)
    (h : Term.MultiBeta A A') : Term.MultiBeta (arrow A B) (arrow A' B) := by
  let w := Term.freshVar A.tsort B.freeVars
  rw [arrow_eq_bind (Term.sort_freshVar _ _) (Term.freshVar_not_mem _ _),
    arrow_eq_bind ((Term.sort_freshVar _ _).trans hts.symm) (Term.freshVar_not_mem _ _)]
  exact Term.multiBeta_bindType .pi w diamond B h

lemma MultiBeta.arrow_right (A : Term) {B B' : Term} (h : Term.MultiBeta B B') :
    Term.MultiBeta (arrow A B) (arrow A B') := by
  obtain ⟨w, hws, hw⟩ := Term.exists_freshVar A.tsort (B.freeVars ∪ B'.freeVars)
  rw [arrow_eq_bind hws fun hm ↦ hw (Finset.mem_union_left _ hm),
    arrow_eq_bind hws fun hm ↦ hw (Finset.mem_union_right _ hm)]
  exact Term.multiBeta_bindBody .pi w diamond A h

lemma MultiBeta.arrow {A A' B B' : Term} (hts : A'.tsort = A.tsort)
    (hA : Term.MultiBeta A A') (hB : Term.MultiBeta B B') :
    Term.MultiBeta (arrow A B) (arrow A' B') :=
  (MultiBeta.arrow_left B hts hA).trans (MultiBeta.arrow_right A' hB)

lemma BetaConv.arrow_of_join {A A' B B' C D : Term}
    (hAC : Term.MultiBeta A C) (hA'C : Term.MultiBeta A' C)
    (hBD : Term.MultiBeta B D) (hB'D : Term.MultiBeta B' D)
    (hts : C.tsort = A.tsort) (hts' : C.tsort = A'.tsort) :
    Term.BetaConv (Papers.arxiv_2405_00440.arrow A B)
      (Papers.arxiv_2405_00440.arrow A' B') :=
  Relation.EqvGen.trans _ _ _
    (Relation.EqvGen.reflTransGen_le_eqvGen Term.BetaStep _ _ (MultiBeta.arrow hts hAC hBD))
    (Relation.EqvGen.symm _ _
      (Relation.EqvGen.reflTransGen_le_eqvGen Term.BetaStep _ _ (MultiBeta.arrow hts' hA'C hB'D)))

lemma BetaConv.arrow {A A' B B' : Term} (hts : A'.tsort = A.tsort)
    (hA : Term.BetaConv A A') (hB : Term.BetaConv B B') :
    Term.BetaConv (Papers.arxiv_2405_00440.arrow A B)
      (Papers.arxiv_2405_00440.arrow A' B') := by
  obtain ⟨w, hws, hw⟩ := Term.exists_freshVar A.tsort (B.freeVars ∪ B'.freeVars)
  rw [arrow_eq_bind hws fun hm ↦ hw (Finset.mem_union_left _ hm),
    arrow_eq_bind (hws.trans hts.symm) fun hm ↦ hw (Finset.mem_union_right _ hm)]
  exact Term.betaConv_bind .pi w (Relation.EqvGen.refl _) hA hB

@[simp] lemma noBox_arrow_iff {A B : Term} : (arrow A B).NoBox ↔ A.NoBox ∧ B.NoBox := by
  simp [arrow]

@[simp] lemma noStarArg_arrow_iff {A B : Term} :
    (arrow A B).NoStarArg ↔ A.NoStarArg ∧ B.NoStarArg := by simp [arrow]

/-- Iterated star kinds $*_0 = *$ and $*_{i+1} = * \to *_i$. -/
noncomputable def starPow : ℕ → Term
  | 0 => Term.sort .star
  | i + 1 => arrow (Term.sort .star) (starPow i)

@[simp] lemma starPow_zero : starPow 0 = Term.sort .star := by rfl
@[simp] lemma starPow_succ (i : ℕ) : starPow (i + 1) = arrow (Term.sort .star) (starPow i) := by rfl

@[simp] lemma sharp_starPow (i : ℕ) : (starPow i).sharp = 2 := by
  induction i with | zero => simp | succ i ih => simp [ih]

@[simp] lemma tsort_starPow (i : ℕ) : (starPow i).tsort = .box := by simp [Term.tsort_def]

@[simp] lemma freeVars_starPow (i : ℕ) : (starPow i).freeVars = ∅ := by
  induction i with | zero => simp | succ i ih => simp [ih]

lemma subst_starPow (i : ℕ) (x : Var) (N : Term) : (starPow i).subst x N = starPow i :=
  Term.subst_of_notMem_freeVars (by simp) N

@[simp] lemma perm_starPow (i : ℕ) (π : VarPerm) : (starPow i).perm π = starPow i := by
  induction i with | zero => simp | succ i ih => simp [arrow_perm, ih]

@[simp] lemma noBox_starPow (i : ℕ) : (starPow i).NoBox := by
  induction i with | zero => simp | succ i ih => simp [ih]

@[simp] lemma noStarArg_starPow (i : ℕ) : (starPow i).NoStarArg := by
  induction i with | zero => simp | succ i ih => simp [ih]

/-- Left-associated application of `F` to a list of arguments `As`. -/
def appList (F : Term) (As : List Term) : Term := As.foldl Term.app F

lemma appList_def (F : Term) (As : List Term) : appList F As = As.foldl Term.app F := by rfl
@[simp] lemma appList_nil (F : Term) : appList F [] = F := by rfl
@[simp] lemma appList_cons (F A : Term) (As : List Term) :
    appList F (A :: As) = appList (Term.app F A) As := by rfl
@[simp] lemma appList_append (F : Term) (As Bs : List Term) :
    appList F (As ++ Bs) = appList (appList F As) Bs := List.foldl_append

@[simp] lemma sharp_appList (F : Term) (As : List Term) : (appList F As).sharp = F.sharp := by
  induction As generalizing F with | nil => simp | cons A As ih => simp [ih]

@[simp] lemma appList_subst (F : Term) (As : List Term) (x : Var) (N : Term) :
    (appList F As).subst x N = appList (F.subst x N) (As.map fun A ↦ A.subst x N) := by
  induction As generalizing F with | nil => simp | cons A As ih => simp [ih]

lemma appList_perm (π : VarPerm) (F : Term) (As : List Term) :
    (appList F As).perm π = appList (F.perm π) (As.map (Term.perm π)) := by
  induction As generalizing F with | nil => simp | cons A As ih => simp [ih]

@[simp]
lemma mem_freeVars_appList_iff {F : Term} {As : List Term} {u : Var} :
    u ∈ (appList F As).freeVars ↔ u ∈ F.freeVars ∨ ∃ A ∈ As, u ∈ A.freeVars := by
  induction As generalizing F with
  | nil => simp
  | cons A As ih =>
    simp only [appList_cons, ih, Term.freeVars_app, Finset.mem_union, List.mem_cons,
      exists_eq_or_imp]
    tauto

lemma freeVars_appList (F : Term) (As : List Term) :
    (appList F As).freeVars = F.freeVars ∪ As.foldr (fun A s ↦ A.freeVars ∪ s) ∅ := by
  induction As generalizing F with
  | nil => simp
  | cons A As ih =>
    simp only [appList_cons, ih, Term.freeVars_app, List.foldr_cons]
    ext u; simp only [Finset.mem_union]; tauto

lemma multiBeta_appList {F F' : Term} {As As' : List Term}
    (hF : Term.MultiBeta F F') (hAs : List.Forall₂ Term.MultiBeta As As') :
    Term.MultiBeta (appList F As) (appList F' As') := by
  induction hAs generalizing F F' with
  | nil => exact hF
  | cons hA _ ih => exact ih (Term.multiBeta_app hF hA)

lemma multiBeta_appList_left {F F' : Term} (hF : Term.MultiBeta F F') (As : List Term) :
    Term.MultiBeta (appList F As) (appList F' As) := by
  induction As generalizing F F' with
  | nil => exact hF
  | cons A As ih => exact ih (Term.multiBeta_appL A hF)

lemma betaConv_appList {F F' : Term} {As As' : List Term}
    (hF : Term.BetaConv F F') (hAs : List.Forall₂ Term.BetaConv As As') :
    Term.BetaConv (appList F As) (appList F' As') := by
  induction hAs generalizing F F' with
  | nil => exact hF
  | cons hA _ ih => exact ih (Term.betaConv_app hF hA)

lemma betaConv_appList_left {F F' : Term} (hF : Term.BetaConv F F') (As : List Term) :
    Term.BetaConv (appList F As) (appList F' As) := by
  induction As generalizing F F' with
  | nil => exact hF
  | cons A As ih => exact ih (Term.betaConv_appL A hF)

@[simp]
lemma noBox_appList_iff {F : Term} {As : List Term} :
    (appList F As).NoBox ↔ F.NoBox ∧ ∀ A ∈ As, A.NoBox := by
  induction As generalizing F with
  | nil => simp
  | cons A As ih =>
    simp only [appList_cons, ih, Term.noBox_app_iff, List.mem_cons, forall_eq_or_imp]; tauto

@[simp]
lemma noStarArg_appList_iff {F : Term} {As : List Term} :
    (appList F As).NoStarArg ↔ F.NoStarArg ∧ ∀ A ∈ As, A.NoStarArg ∧ A.sharp ≤ 1 := by
  induction As generalizing F with
  | nil => simp
  | cons A As ih =>
    simp only [appList_cons, ih, Term.noStarArg_app_iff, List.mem_cons, forall_eq_or_imp]; tauto

/-! ### Pieces of Syntax (`defpieces`) -/

/-- Type variable $y_j^\square$ encoded in the disjoint family `0`. -/
def yVar (j : ℕ) : Var := .box (Nat.pair 0 j)

/-- Type-choice projection variable $x_i^\square$ encoded in the disjoint family `1`. -/
def xVar (i : ℕ) : Var := .box (Nat.pair 1 i)

/-- Restricted type-constructor variable $(z_q^j)^\square$ encoded in the disjoint family `2`. -/
def zVar (j q : ℕ) : Var := .box (Nat.pair 2 (Nat.pair j q))

lemma yVar_def (j : ℕ) : yVar j = .box (Nat.pair 0 j) := by rfl
lemma xVar_def (i : ℕ) : xVar i = .box (Nat.pair 1 i) := by rfl
lemma zVar_def (j q : ℕ) : zVar j q = .box (Nat.pair 2 (Nat.pair j q)) := by rfl

@[simp] lemma yVar_sort (j : ℕ) : (yVar j).sort = .box := by rfl
@[simp] lemma xVar_sort (i : ℕ) : (xVar i).sort = .box := by rfl
@[simp] lemma zVar_sort (j q : ℕ) : (zVar j q).sort = .box := by rfl

@[simp] lemma yVar_inj {j₁ j₂ : ℕ} : yVar j₁ = yVar j₂ ↔ j₁ = j₂ := by
  simp [yVar, Nat.pair_eq_pair]
@[simp] lemma xVar_inj {i₁ i₂ : ℕ} : xVar i₁ = xVar i₂ ↔ i₁ = i₂ := by
  simp [xVar, Nat.pair_eq_pair]
@[simp] lemma zVar_inj {j₁ q₁ j₂ q₂ : ℕ} : zVar j₁ q₁ = zVar j₂ q₂ ↔ j₁ = j₂ ∧ q₁ = q₂ := by
  simp [zVar, Nat.pair_eq_pair]

@[simp] lemma yVar_ne_xVar (j i : ℕ) : yVar j ≠ xVar i := by simp [yVar, xVar, Nat.pair_eq_pair]
@[simp] lemma xVar_ne_yVar (i j : ℕ) : xVar i ≠ yVar j := (yVar_ne_xVar j i).symm
@[simp] lemma yVar_ne_zVar (j j' q : ℕ) : yVar j ≠ zVar j' q := by
  simp [yVar, zVar, Nat.pair_eq_pair]
@[simp] lemma zVar_ne_yVar (j' q j : ℕ) : zVar j' q ≠ yVar j := (yVar_ne_zVar j j' q).symm
@[simp] lemma xVar_ne_zVar (i j q : ℕ) : xVar i ≠ zVar j q := by
  simp [xVar, zVar, Nat.pair_eq_pair]
@[simp] lemma zVar_ne_xVar (j q i : ℕ) : zVar j q ≠ xVar i := (xVar_ne_zVar i j q).symm
@[simp] lemma yVar_ne_star (j n : ℕ) : yVar j ≠ .star n := by simp [yVar]
@[simp] lemma star_ne_yVar (n j : ℕ) : .star n ≠ yVar j := by simp [yVar]
@[simp] lemma xVar_ne_star (i n : ℕ) : xVar i ≠ .star n := by simp [xVar]
@[simp] lemma star_ne_xVar (n i : ℕ) : .star n ≠ xVar i := by simp [xVar]
@[simp] lemma zVar_ne_star (j q n : ℕ) : zVar j q ≠ .star n := by simp [zVar]
@[simp] lemma star_ne_zVar (n j q : ℕ) : .star n ≠ zVar j q := by simp [zVar]

/-- Type-variable declaration $\delta^{y_j} = y_j^\square\,\diamond : *$. -/
def declY (j : ℕ) : Decl := Decl.ofVar (yVar j) (Term.sort .star)

/-- Projection-variable declaration $\delta^{x_i} = x_i^\square\,\diamond : *$. -/
def declX (i : ℕ) : Decl := Decl.ofVar (xVar i) (Term.sort .star)

lemma declY_def (j : ℕ) : declY j = Decl.ofVar (yVar j) (Term.sort .star) := by rfl
@[simp] lemma declY_var (j : ℕ) : (declY j).var = yVar j := by simp [declY]
@[simp] lemma declY_restr (j : ℕ) : (declY j).restr = diamond := by simp [declY]
@[simp] lemma declY_type (j : ℕ) : (declY j).type = Term.sort .star := by simp [declY]

lemma declX_def (i : ℕ) : declX i = Decl.ofVar (xVar i) (Term.sort .star) := by rfl
@[simp] lemma declX_var (i : ℕ) : (declX i).var = xVar i := by simp [declX]
@[simp] lemma declX_restr (i : ℕ) : (declX i).restr = diamond := by simp [declX]
@[simp] lemma declX_type (i : ℕ) : (declX i).type = Term.sort .star := by simp [declX]

/-- Type-choice projection combinator
$P_{i,q} = \lambda \delta^{x_1}.\cdots\lambda \delta^{x_q}.\,x_i$. -/
noncomputable def projTerm (i q : ℕ) : Term :=
  (List.range q).foldr
    (fun k acc ↦ Term.bind .lam (xVar (k + 1)) diamond (Term.sort .star) acc)
    (Term.var (xVar i))

lemma projTerm_def (i q : ℕ) :
    projTerm i q = (List.range q).foldr
      (fun k acc ↦ Term.bind .lam (xVar (k + 1)) diamond (Term.sort .star) acc)
      (Term.var (xVar i)) := by rfl

private noncomputable def lamVars (xs : List Var) (body : Term) : Term :=
  xs.foldr (fun x acc ↦ Term.bind .lam x diamond (Term.sort .star) acc) body

private lemma projTerm_eq_lamVars (i q : ℕ) :
    projTerm i q = lamVars ((List.range q).map fun k ↦ xVar (k + 1)) (Term.var (xVar i)) := by
  simp [projTerm, lamVars, List.foldr_map]

private lemma sharp_lamVars (xs : List Var) (body : Term) :
    (lamVars xs body).sharp = body.sharp := by
  induction xs with | nil => rfl | cons _ _ ih => exact (Term.sharp_bind _ _ _ _ _).trans ih

private lemma noBox_lamVars_iff (xs : List Var) (body : Term) :
    (lamVars xs body).NoBox ↔ body.NoBox := by
  induction xs with
  | nil => rfl
  | cons _ _ ih =>
    simp only [lamVars, List.foldr_cons, Term.noBox_bind_iff, Finset.notMem_empty,
      false_implies, implies_true, Term.noBox_sort_star, true_and]
    exact ih

private lemma noStarArg_lamVars_iff (xs : List Var) (body : Term) :
    (lamVars xs body).NoStarArg ↔ body.NoStarArg := by
  induction xs with
  | nil => rfl
  | cons _ _ ih =>
    simp only [lamVars, List.foldr_cons, Term.noStarArg_bind_iff, Finset.notMem_empty,
      false_implies, implies_true, Term.noStarArg_sort, true_and]
    exact ih

private lemma mem_freeVars_lamVars_iff (xs : List Var) (body : Term) (u : Var) :
    u ∈ (lamVars xs body).freeVars ↔ u ∈ body.freeVars ∧ u ∉ xs := by
  induction xs with
  | nil => simp [lamVars]
  | cons x xs ih =>
    simp only [lamVars, List.foldr_cons, Term.mem_freeVars_bind_iff, Finset.notMem_empty,
      false_and, exists_false, Term.freeVars_sort, false_or, List.mem_cons, not_or]
    change u ∈ (lamVars xs body).freeVars ∧ u ≠ x ↔ u ∈ body.freeVars ∧ u ≠ x ∧ u ∉ xs
    rw [ih]; tauto

private lemma swapVar_lamVars {u v : Var} (xs : List Var) (body : Term)
    (hu : u ∉ xs) (hv : v ∉ xs) :
    Term.swapVar u v (lamVars xs body) = lamVars xs (Term.swapVar u v body) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.mem_cons, not_or] at hu hv
    have hdiam : (by classical exact diamond.image (Term.swapVar u v)) = diamond := by
      classical simp
    simp only [lamVars, List.foldr_cons, Term.swapVar_bind, Term.swapVar_sort, hdiam]
    rw [VarPerm.swap_apply_of_ne (Ne.symm hu.1) (Ne.symm hv.1)]
    exact congrArg (Term.bind .lam x diamond (Term.sort .star)) (ih hu.2 hv.2)

private lemma lamVars_subst_ne {w : Var} {B : Term} (ws : List Var) (body : Term)
    (hw : w ∉ ws) (hws : ∀ w' ∈ ws, w' ∉ B.freeVars) :
    (lamVars ws body).subst w B = lamVars ws (body.subst w B) := by
  induction ws with
  | nil => rfl
  | cons w' ws' ih =>
    simp only [List.mem_cons, not_or, forall_eq_or_imp] at hw hws
    have hdiam : (by classical exact diamond.image fun a ↦ a.subst w B) = diamond := by
      classical simp
    simp only [lamVars, List.foldr_cons]
    rw [Term.subst_bind .lam (Ne.symm hw.1) hws.1, Term.subst_sort, hdiam]
    exact congrArg (Term.bind .lam w' diamond (Term.sort .star)) (ih hw.2 hws.2)

private lemma lamVars_alpha_const (u : Var) :
    ∀ xs ws : List Var, xs.length = ws.length →
      (∀ x ∈ xs, x.sort = .box) → (∀ w ∈ ws, w.sort = .box) →
      (∀ x ∈ xs, x ≠ u) → (∀ w ∈ ws, w ≠ u) →
      xs.Nodup → ws.Nodup → (∀ x ∈ xs, ∀ w ∈ ws, x ≠ w) →
      lamVars xs (Term.var u) = lamVars ws (Term.var u) := by
  intro xs
  induction xs with
  | nil =>
    intro ws hlen _ _ _ _ _ _ _
    cases ws with | nil => rfl | cons _ _ => simp at hlen
  | cons x xs ih =>
    intro ws hlen hxs hws hxu hwu hnodx hnodw hdisj
    cases ws with
    | nil => simp at hlen
    | cons w ws =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      simp only [List.mem_cons, forall_eq_or_imp] at hxs hws hxu hwu
      rw [List.nodup_cons] at hnodx hnodw
      have hdisj' : (x ≠ w ∧ ∀ w' ∈ ws, x ≠ w') ∧
          (∀ x' ∈ xs, x' ≠ w ∧ ∀ w' ∈ ws, x' ≠ w') := by
        simpa [List.mem_cons, forall_eq_or_imp] using hdisj
      have hw_not_mem : w ∉ (lamVars xs (Term.var u)).freeVars := by
        rw [mem_freeVars_lamVars_iff]; rintro ⟨hu, _⟩
        simp only [Term.freeVars_var, Finset.mem_singleton] at hu; exact hwu.1 hu
      have hsort : w.sort = x.sort := hws.1.trans hxs.1.symm
      change Term.bind .lam x diamond (Term.sort .star) (lamVars xs (Term.var u)) =
        Term.bind .lam w diamond (Term.sort .star) (lamVars ws (Term.var u))
      rw [Term.bind_alpha .lam x w hsort diamond (Term.sort .star) _ (Or.inr hw_not_mem)]
      have hwx : w ∉ xs := fun hm ↦ (hdisj'.2 w hm).1 rfl
      rw [swapVar_lamVars xs (Term.var u) hnodx.1 hwx, Term.swapVar_var,
        VarPerm.swap_apply_of_ne (Ne.symm hxu.1) (Ne.symm hwu.1)]
      exact congrArg (Term.bind .lam w diamond (Term.sort .star))
        (ih ws hlen hxs.2 hws.2 hxu.2 hwu.2 hnodx.2 hnodw.2 fun x' hx' w' hw' ↦
          (hdisj'.2 x' hx').2 w' hw')

private lemma lamVars_alpha_var :
    ∀ (xs ws : List Var) (k : ℕ) (hk : k < xs.length) (hlen : xs.length = ws.length),
      (∀ x ∈ xs, x.sort = .box) → (∀ w ∈ ws, w.sort = .box) →
      xs.Nodup → ws.Nodup → (∀ x ∈ xs, ∀ w ∈ ws, x ≠ w) →
      lamVars xs (Term.var (xs.get ⟨k, hk⟩)) = lamVars ws (Term.var (ws.get ⟨k, by omega⟩)) := by
  intro xs
  induction xs with
  | nil => intro _ k hk; simp at hk
  | cons x xs ih =>
    intro ws k hk hlen hxs hws hnodx hnodw hdisj
    cases ws with
    | nil => simp at hlen
    | cons w ws =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      simp only [List.length_cons] at hk
      simp only [List.mem_cons, forall_eq_or_imp] at hxs hws
      rw [List.nodup_cons] at hnodx hnodw
      have hdisj' : (x ≠ w ∧ ∀ w' ∈ ws, x ≠ w') ∧
          (∀ x' ∈ xs, x' ≠ w ∧ ∀ w' ∈ ws, x' ≠ w') := by
        simpa [List.mem_cons, forall_eq_or_imp] using hdisj
      have hw_not_mem : w ∉ (lamVars xs (Term.var ((x :: xs).get ⟨k, by simp; omega⟩))).freeVars :=
        by rw [mem_freeVars_lamVars_iff]; rintro ⟨hu, _⟩
           simp only [Term.freeVars_var, Finset.mem_singleton] at hu
           exact hdisj _ (List.get_mem _ _) w List.mem_cons_self hu.symm
      have hsort : w.sort = x.sort := hws.1.trans hxs.1.symm
      change Term.bind .lam x diamond (Term.sort .star)
          (lamVars xs (Term.var ((x :: xs).get ⟨k, by simp; omega⟩))) =
        Term.bind .lam w diamond (Term.sort .star)
          (lamVars ws (Term.var ((w :: ws).get ⟨k, by simp; omega⟩)))
      rw [Term.bind_alpha .lam x w hsort diamond (Term.sort .star) _ (Or.inr hw_not_mem)]
      have hwx : w ∉ xs := fun hm ↦ (hdisj'.2 w hm).1 rfl
      rw [swapVar_lamVars xs _ hnodx.1 hwx]
      cases k with
      | zero =>
        have h0x : (x :: xs).get ⟨0, by simp⟩ = x := rfl
        have h0w : (w :: ws).get ⟨0, by simp⟩ = w := rfl
        rw [h0x, h0w, Term.swapVar_var, VarPerm.swap_apply_left hsort.symm]
        exact congrArg (Term.bind .lam w diamond (Term.sort .star))
          (lamVars_alpha_const w xs ws hlen hxs.2 hws.2
            (fun x' hx' hxw ↦ hwx (hxw ▸ hx')) (fun w' hw' hww ↦ hnodw.1 (hww ▸ hw'))
            hnodx.2 hnodw.2 fun x' hx' w' hw' ↦ (hdisj'.2 x' hx').2 w' hw')
      | succ k' =>
        simp only [List.get_cons_succ]
        have hmem' : xs.get ⟨k', by omega⟩ ∈ xs := List.get_mem _ _
        have hnx : xs.get ⟨k', by omega⟩ ≠ x := fun h ↦ hnodx.1 (h ▸ hmem')
        have hnw : xs.get ⟨k', by omega⟩ ≠ w := (hdisj'.2 _ hmem').1
        rw [Term.swapVar_var, VarPerm.swap_apply_of_ne hnx hnw]
        exact congrArg (Term.bind .lam w diamond (Term.sort .star))
          (ih ws k' (by omega) hlen hxs.2 hws.2 hnodx.2 hnodw.2 fun x' hx' w' hw' ↦
            (hdisj'.2 x' hx').2 w' hw')

private noncomputable def freshBoxList (avoid : Finset Var) : ℕ → List Var
  | 0 => []
  | n + 1 => let w := Term.freshVar .box avoid; w :: freshBoxList (insert w avoid) n

private lemma freshBoxList_spec (avoid : Finset Var) (n : ℕ) :
    (freshBoxList avoid n).length = n ∧ (∀ w ∈ freshBoxList avoid n, w.sort = .box) ∧
    (freshBoxList avoid n).Nodup ∧ (∀ w ∈ freshBoxList avoid n, w ∉ avoid) := by
  induction n generalizing avoid with
  | zero => simp [freshBoxList]
  | succ n ih =>
    set w := Term.freshVar .box avoid
    obtain ⟨hlen, hsort, hnod, hnot⟩ := ih (insert w avoid)
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [freshBoxList, List.length_cons]; exact congrArg (· + 1) hlen
    · rintro u hu; simp only [freshBoxList, List.mem_cons] at hu
      rcases hu with rfl | hu'
      · exact Term.sort_freshVar .box avoid
      · exact hsort u hu'
    · simp only [freshBoxList, List.nodup_cons]
      exact ⟨fun hm ↦ hnot w hm (Finset.mem_insert_self _ _), hnod⟩
    · rintro u hu hm; simp only [freshBoxList, List.mem_cons] at hu
      rcases hu with rfl | hu'
      · exact Term.freshVar_not_mem .box avoid hm
      · exact hnot u hu' (Finset.mem_insert_of_mem hm)

private lemma multiBeta_lamVars_drop (B : Term) :
    ∀ (ws : List Var) (Bs : List Term),
      ws.length = Bs.length → ws.Nodup → (∀ w ∈ ws, w ∉ B.freeVars) →
      Term.MultiBeta (appList (lamVars ws B) Bs) B := by
  intro ws
  induction ws with
  | nil => intro Bs hlen _ _; cases Bs with | nil => exact .refl | cons _ _ => simp at hlen
  | cons w ws ih =>
    intro Bs hlen hnod hfv
    cases Bs with
    | nil => simp at hlen
    | cons B₀ Bs =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      rw [List.nodup_cons] at hnod
      simp only [List.mem_cons, forall_eq_or_imp] at hfv
      have hw_not_mem : w ∉ (lamVars ws B).freeVars := by
        rw [mem_freeVars_lamVars_iff]; rintro ⟨hm, _⟩; exact hfv.1 hm
      have hstep : Term.BetaStep
          (Term.app (Term.bind .lam w diamond (Term.sort .star) (lamVars ws B)) B₀)
          (lamVars ws B) := by
        have hb := Term.BetaStep.beta w diamond (Term.sort .star) (lamVars ws B) B₀
        rwa [Term.subst_of_notMem_freeVars hw_not_mem B₀] at hb
      exact (multiBeta_appList_left (.single hstep) Bs).trans (ih Bs hlen hnod.2 hfv.2)

private lemma multiBeta_lamVars_appList :
    ∀ (ws : List Var) (Bs : List Term) (k : ℕ) (hk : k < ws.length) (hlen : ws.length = Bs.length),
      ws.Nodup → (∀ w ∈ ws, ∀ B ∈ Bs, w ∉ B.freeVars) →
      Term.MultiBeta (appList (lamVars ws (Term.var (ws.get ⟨k, hk⟩))) Bs)
        (Bs.get ⟨k, by omega⟩) := by
  intro ws
  induction ws with
  | nil => intro _ k hk; simp at hk
  | cons w ws ih =>
    intro Bs k hk hlen hnod hfv
    cases Bs with
    | nil => simp at hlen
    | cons B Bs =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      simp only [List.length_cons] at hk
      rw [List.nodup_cons] at hnod
      have hfv' : (w ∉ B.freeVars ∧ ∀ B' ∈ Bs, w ∉ B'.freeVars) ∧
          (∀ w' ∈ ws, w' ∉ B.freeVars ∧ ∀ B' ∈ Bs, w' ∉ B'.freeVars) := by
        simpa [List.mem_cons, forall_eq_or_imp] using hfv
      cases k with
      | zero =>
        have hgw : (w :: ws).get ⟨0, by simp⟩ = w := rfl
        have hgb : (B :: Bs).get ⟨0, by simp⟩ = B := rfl
        rw [hgw, hgb]
        have hsub : (lamVars ws (Term.var w)).subst w B = lamVars ws B := by
          rw [lamVars_subst_ne ws (Term.var w) hnod.1 fun w' hw' ↦ (hfv'.2 w' hw').1,
            Term.subst_var_self]
        have hstep : Term.BetaStep
            (Term.app (Term.bind .lam w diamond (Term.sort .star) (lamVars ws (Term.var w))) B)
            (lamVars ws B) := by
          have hb := Term.BetaStep.beta w diamond (Term.sort .star) (lamVars ws (Term.var w)) B
          rwa [hsub] at hb
        exact (multiBeta_appList_left (.single hstep) Bs).trans
          (multiBeta_lamVars_drop B ws Bs hlen hnod.2 fun w' hw' ↦ (hfv'.2 w' hw').1)
      | succ k' =>
        simp only [List.get_cons_succ]
        have hmem : ws.get ⟨k', by omega⟩ ∈ ws := List.get_mem _ _
        have hw_not_mem : w ∉ (lamVars ws (Term.var (ws.get ⟨k', by omega⟩))).freeVars := by
          rw [mem_freeVars_lamVars_iff]; rintro ⟨hm, _⟩
          simp only [Term.freeVars_var, Finset.mem_singleton] at hm
          exact hnod.1 (hm ▸ hmem)
        have hstep : Term.BetaStep
            (Term.app (Term.bind .lam w diamond (Term.sort .star)
              (lamVars ws (Term.var (ws.get ⟨k', by omega⟩)))) B)
            (lamVars ws (Term.var (ws.get ⟨k', by omega⟩))) := by
          have hb := Term.BetaStep.beta w diamond (Term.sort .star)
            (lamVars ws (Term.var (ws.get ⟨k', by omega⟩))) B
          rwa [Term.subst_of_notMem_freeVars hw_not_mem B] at hb
        exact (multiBeta_appList_left (.single hstep) Bs).trans
          (ih Bs k' (by omega) hlen hnod.2 fun w' hw' B' hB' ↦ (hfv'.2 w' hw').2 B' hB')

private lemma mem_foldr_freeVars_iff (As : List Term) (u : Var) :
    u ∈ As.foldr (fun A s ↦ A.freeVars ∪ s) ∅ ↔ ∃ A ∈ As, u ∈ A.freeVars := by
  induction As with
  | nil => simp
  | cons A As ih => simp only [List.foldr_cons, Finset.mem_union, List.mem_cons, ih,
    exists_eq_or_imp]

@[simp] lemma sharp_projTerm (i q : ℕ) : (projTerm i q).sharp = 1 := by
  rw [projTerm_eq_lamVars, sharp_lamVars, Term.sharp_var, xVar_sort]; rfl

lemma freeVars_projTerm_of_mem {i q : ℕ} (hi1 : 1 ≤ i) (hiq : i ≤ q) :
    (projTerm i q).freeVars = ∅ := by
  rw [projTerm_eq_lamVars]
  ext u
  simp only [mem_freeVars_lamVars_iff, Term.freeVars_var, Finset.mem_singleton,
    Finset.notMem_empty, iff_false, not_and, List.mem_map, List.mem_range, not_exists]
  rintro rfl hnot
  exact hnot (i - 1) (by omega) (by congr 1; omega)

lemma subst_projTerm_of_mem {i q : ℕ} (hi1 : 1 ≤ i) (hiq : i ≤ q) (v : Var) (N : Term) :
    (projTerm i q).subst v N = projTerm i q :=
  Term.subst_of_notMem_freeVars (by simp [freeVars_projTerm_of_mem hi1 hiq]) N

@[simp] lemma noBox_projTerm (i q : ℕ) : (projTerm i q).NoBox := by
  rw [projTerm_eq_lamVars, noBox_lamVars_iff]; simp

@[simp] lemma noStarArg_projTerm (i q : ℕ) : (projTerm i q).NoStarArg := by
  rw [projTerm_eq_lamVars, noStarArg_lamVars_iff]; simp

/-- Multi-step $\beta$-reduction of $P_{i,q}\,B_1\cdots B_q \rrightarrow_\beta B_i$ for
$i \in 1..q$. -/
theorem multiBeta_projTerm_appList {i q : ℕ} (hi1 : 1 ≤ i) (hiq : i ≤ q)
    (Bs : List Term) (hlen : Bs.length = q) :
    Term.MultiBeta (appList (projTerm i q) Bs) (Bs.get ⟨i - 1, by omega⟩) := by
  rw [projTerm_eq_lamVars]
  let xs : List Var := (List.range q).map fun k ↦ xVar (k + 1)
  have hxs_len : xs.length = q := by simp [xs]
  have hxs_sort : ∀ x ∈ xs, x.sort = .box := by
    intro x hx; simp only [xs, List.mem_map] at hx; rcases hx with ⟨k, _, rfl⟩; simp
  have hxs_nod : xs.Nodup :=
    List.Nodup.map (fun a b h ↦ by have := xVar_inj.mp h; omega) List.nodup_range
  have hxs_get : xs.get ⟨i - 1, by rw [hxs_len]; omega⟩ = xVar i := by
    simp only [xs, List.get_eq_getElem, List.getElem_map, List.getElem_range]; congr 1; omega
  let avoid : Finset Var := xs.toFinset ∪ Bs.foldr (fun B s ↦ B.freeVars ∪ s) ∅
  let ws := freshBoxList avoid q
  obtain ⟨hws_len, hws_sort, hws_nod, hws_not⟩ := freshBoxList_spec avoid q
  have hdisj : ∀ x ∈ xs, ∀ w ∈ ws, x ≠ w := fun x hx w hw heq ↦
    hws_not x (heq ▸ hw) (Finset.mem_union_left _ (List.mem_toFinset.mpr hx))
  have hfv_ws : ∀ w ∈ ws, ∀ B ∈ Bs, w ∉ B.freeVars := fun w hw B hB hm ↦
    hws_not w hw (Finset.mem_union_right _ ((mem_foldr_freeVars_iff Bs w).mpr ⟨B, hB, hm⟩))
  rw [← hxs_get, lamVars_alpha_var xs ws (i - 1) (by rw [hxs_len]; omega)
    (by rw [hxs_len, hws_len]) hxs_sort hws_sort hxs_nod hws_nod hdisj]
  have hm := multiBeta_lamVars_appList ws Bs (i - 1) (by rw [hws_len]; omega)
    (by rw [hws_len, hlen]) hws_nod hfv_ws
  simpa only [List.get_eq_getElem] using hm

/-- Projection restriction set $\rho^{P..q} = \overline{\in}\{P_{1,q}, \dots, P_{q,q}\}$. -/
noncomputable def restrProj (q : ℕ) : Restriction := by
  classical exact ((List.range' 1 q).map fun i ↦ projTerm i q).toFinset

lemma restrProj_def (q : ℕ) :
    restrProj q = by classical exact ((List.range' 1 q).map fun i ↦ projTerm i q).toFinset := by
  classical rfl

@[simp]
lemma mem_restrProj_iff {q : ℕ} {t : Term} :
    t ∈ restrProj q ↔ ∃ i, 1 ≤ i ∧ i ≤ q ∧ t = projTerm i q := by
  classical
  simp only [restrProj, List.mem_toFinset, List.mem_map, List.mem_range']
  exact ⟨by rintro ⟨i, ⟨k, hk, rfl⟩, rfl⟩; exact ⟨1 + 1 * k, by omega, by omega, rfl⟩,
    by rintro ⟨i, hi1, hiq, rfl⟩; exact ⟨i, ⟨i - 1, by omega, by omega⟩, rfl⟩⟩

lemma restrProj_nonempty {q : ℕ} (hq : 0 < q) : (restrProj q).Nonempty :=
  ⟨projTerm 1 q, mem_restrProj_iff.mpr ⟨1, le_rfl, hq, rfl⟩⟩

@[simp]
lemma subst_restrProj (q : ℕ) (v : Var) (N : Term) :
    Restriction.subst (restrProj q) v N = restrProj q := by
  refine Restriction.subst_of_notMem_freeVars (fun a ha ↦ ?_) N
  rcases mem_restrProj_iff.mp ha with ⟨i, hi1, hiq, rfl⟩
  simp [freeVars_projTerm_of_mem hi1 hiq]

lemma mem_restrProj_noBox {q : ℕ} {a : Term} (ha : a ∈ restrProj q) : a.NoBox := by
  rcases mem_restrProj_iff.mp ha with ⟨i, _, _, rfl⟩; exact noBox_projTerm i q

lemma mem_restrProj_noStarArg {q : ℕ} {a : Term} (ha : a ∈ restrProj q) : a.NoStarArg := by
  rcases mem_restrProj_iff.mp ha with ⟨i, _, _, rfl⟩; exact noStarArg_projTerm i q

lemma mem_restrProj_sharp {q : ℕ} {a : Term} (ha : a ∈ restrProj q) : a.sharp = 1 := by
  rcases mem_restrProj_iff.mp ha with ⟨i, _, _, rfl⟩; exact sharp_projTerm i q

/-- Restricted constructor declaration $\delta^{z_q^j} = (z_q^j)^\square\,\rho^{P..q} : *_q$. -/
noncomputable def declZ (j q : ℕ) : Decl := ⟨zVar j q, restrProj q, starPow q⟩

lemma declZ_def (j q : ℕ) : declZ j q = ⟨zVar j q, restrProj q, starPow q⟩ := by rfl
@[simp] lemma declZ_var (j q : ℕ) : (declZ j q).var = zVar j q := by rfl
@[simp] lemma declZ_restr (j q : ℕ) : (declZ j q).restr = restrProj q := by rfl
@[simp] lemma declZ_type (j q : ℕ) : (declZ j q).type = starPow q := by rfl

/-- Restricted declaration $\gamma^{z_q^j} = (z_q^j)^\square\,\rho^{P..q}$ for $q \ge 1$. -/
noncomputable def rdeclZ (j q : ℕ) (hq : 0 < q) : RDecl :=
  ⟨zVar j q, restrProj q, restrProj_nonempty hq⟩

lemma rdeclZ_def (j q : ℕ) (hq : 0 < q) :
    rdeclZ j q hq = ⟨zVar j q, restrProj q, restrProj_nonempty hq⟩ := by rfl
@[simp] lemma rdeclZ_var (j q : ℕ) (hq : 0 < q) : (rdeclZ j q hq).var = zVar j q := by rfl
@[simp] lemma rdeclZ_restr (j q : ℕ) (hq : 0 < q) : (rdeclZ j q hq).restr = restrProj q := by
  rfl

/-! ### Intersection Types in the $\mathsf{f}$-Cube (`sec4`) -/

private lemma exists_fresh_zVar (q : ℕ) (S : Finset Var) : ∃ j : ℕ, zVar j q ∉ S := by
  classical
  let ids : Finset ℕ := S.image fun v ↦ (Nat.unpair (Nat.unpair v.idx).2).1
  obtain ⟨l, hl⟩ := Quot.exists_rep ids.1
  refine ⟨freshNat l, fun hm ↦ ?_⟩
  have him : (Nat.unpair (Nat.unpair (zVar (freshNat l) q).idx).2).1 ∈ ids :=
    Finset.mem_image.mpr ⟨zVar (freshNat l) q, hm, rfl⟩
  have hidx : (Nat.unpair (Nat.unpair (zVar (freshNat l) q).idx).2).1 = freshNat l := by
    simp [zVar, Nat.unpair_pair]
  rw [hidx] at him
  have hmult : freshNat l ∈ ids.1 := him
  have hcoe : (l : Multiset ℕ) = ids.1 := hl
  rw [← hcoe, Multiset.mem_coe] at hmult
  exact freshNat_not_mem l hmult

/-- $\mathsf{f}$-cube intersection type $\bigcap^{\cdot}\{A_1,\dots,A_q\} =
\Pi \delta^{z_q^j}.\, (z_q^j\,A_1\cdots A_q)$ where $z_q^j \notin \mathrm{FV}(A_i)$. -/
noncomputable def interType (As : List Term) : Term := by
  classical
  let j := Nat.find (exists_fresh_zVar As.length (As.foldr (fun A s ↦ A.freeVars ∪ s) ∅))
  exact Term.bind .pi (zVar j As.length) (restrProj As.length) (starPow As.length)
    (appList (Term.var (zVar j As.length)) As)

/-- Representation of `interType As` with any fresh index `j` avoiding `A.freeVars` for `A ∈ As`. -/
lemma interType_eq_of_notMem {As : List Term} {j : ℕ}
    (hj : ∀ A ∈ As, zVar j As.length ∉ A.freeVars) :
    interType As = Term.bind .pi (zVar j As.length) (restrProj As.length)
      (starPow As.length) (appList (Term.var (zVar j As.length)) As) := by
  classical
  dsimp only [interType]
  set j₀ := Nat.find (exists_fresh_zVar As.length (As.foldr (fun A s ↦ A.freeVars ∪ s) ∅))
  have hj₀_spec : zVar j₀ As.length ∉ As.foldr (fun A s ↦ A.freeVars ∪ s) ∅ :=
    Nat.find_spec (exists_fresh_zVar As.length (As.foldr (fun A s ↦ A.freeVars ∪ s) ∅))
  have hj₀ : ∀ A ∈ As, zVar j₀ As.length ∉ A.freeVars := fun A hA hm ↦
    hj₀_spec ((mem_foldr_freeVars_iff As _).mpr ⟨A, hA, hm⟩)
  have hnot_app : zVar j As.length = zVar j₀ As.length ∨
      zVar j As.length ∉ (appList (Term.var (zVar j₀ As.length)) As).freeVars := by
    by_cases hjj : j = j₀
    · left; subst hjj; rfl
    · right
      rw [mem_freeVars_appList_iff, Term.freeVars_var, Finset.mem_singleton]
      rintro (heq | ⟨A, hA, hm⟩)
      · exact hjj (zVar_inj.mp heq).1
      · exact hj A hA hm
  rw [Term.bind_alpha .pi (zVar j₀ As.length) (zVar j As.length) rfl
    (restrProj As.length) (starPow As.length) _ hnot_app,
    Term.swapVar_def, appList_perm, Term.perm_var, VarPerm.swap_apply_left (by simp)]
  have hmap :
      As.map (Term.perm (VarPerm.swap (zVar j₀ As.length) (zVar j As.length))) = As := by
    conv_rhs => rw [← List.map_id (l := As)]
    exact List.map_congr_left fun A hA ↦ by
      simpa only [Term.swapVar_def, id_eq] using
        Term.swapVar_eq_self_of_notMem (hj₀ A hA) (hj A hA)
  congr 1; exact congrArg (appList (Term.var (zVar j As.length))) hmap

@[simp] lemma sharp_interType (As : List Term) : (interType As).sharp = 1 := by simp [interType]

@[simp]
lemma mem_freeVars_interType_iff {As : List Term} {u : Var} :
    u ∈ (interType As).freeVars ↔ ∃ A ∈ As, u ∈ A.freeVars := by
  classical
  dsimp only [interType]
  set j₀ := Nat.find (exists_fresh_zVar As.length (As.foldr (fun A s ↦ A.freeVars ∪ s) ∅))
  have hj₀_spec : zVar j₀ As.length ∉ As.foldr (fun A s ↦ A.freeVars ∪ s) ∅ :=
    Nat.find_spec (exists_fresh_zVar As.length (As.foldr (fun A s ↦ A.freeVars ∪ s) ∅))
  have hj₀ : ∀ A ∈ As, zVar j₀ As.length ∉ A.freeVars := fun A hA hm ↦
    hj₀_spec ((mem_foldr_freeVars_iff As _).mpr ⟨A, hA, hm⟩)
  simp only [Term.mem_freeVars_bind_iff, freeVars_starPow, Finset.notMem_empty,
    mem_freeVars_appList_iff, Term.freeVars_var, Finset.mem_singleton, false_or]
  constructor
  · rintro (⟨a, ha, hua⟩ | ⟨(rfl | ⟨A, hA, huA⟩), hne⟩)
    · rcases mem_restrProj_iff.mp ha with ⟨i, hi1, hiq, rfl⟩
      simp [freeVars_projTerm_of_mem hi1 hiq] at hua
    · exact absurd rfl hne
    · exact ⟨A, hA, huA⟩
  · rintro ⟨A, hA, huA⟩
    exact Or.inr ⟨Or.inr ⟨A, hA, huA⟩, fun heq ↦ hj₀ A hA (heq ▸ huA)⟩

@[simp]
lemma interType_subst (As : List Term) (x : Var) (N : Term) :
    (interType As).subst x N = interType (As.map fun A ↦ A.subst x N) := by
  let S : Finset Var := insert x N.freeVars ∪
    As.foldr (fun A s ↦ A.freeVars ∪ s) ∅ ∪
    (As.map fun A ↦ A.subst x N).foldr (fun A s ↦ A.freeVars ∪ s) ∅
  obtain ⟨j, hj⟩ := exists_fresh_zVar As.length S
  have hjx : zVar j As.length ≠ x := fun h ↦ hj (by simp [S, h])
  have hjN : zVar j As.length ∉ N.freeVars := fun h ↦ hj (by simp [S, h])
  have hjAs : ∀ A ∈ As, zVar j As.length ∉ A.freeVars := fun A hA hm ↦
    hj (Finset.mem_union_left _ (Finset.mem_union_right _
      ((mem_foldr_freeVars_iff As _).mpr ⟨A, hA, hm⟩)))
  have hjAs' : ∀ A ∈ As.map (fun A ↦ A.subst x N), zVar j As.length ∉ A.freeVars :=
    fun A hA hm ↦ hj (Finset.mem_union_right _
      ((mem_foldr_freeVars_iff (As.map fun A ↦ A.subst x N) _).mpr ⟨A, hA, hm⟩))
  rw [interType_eq_of_notMem hjAs, Term.subst_bind .pi hjx hjN, ← Restriction.subst_def,
    subst_restrProj, subst_starPow, appList_subst, Term.subst_var_ne hjx]
  have hlen : (As.map fun A ↦ A.subst x N).length = As.length := List.length_map _
  have hjAs'' : ∀ A ∈ As.map (fun A ↦ A.subst x N),
      zVar j (As.map fun A ↦ A.subst x N).length ∉ A.freeVars := by rwa [hlen]
  rw [interType_eq_of_notMem hjAs'', hlen]

@[simp]
lemma noBox_interType_iff {As : List Term} : (interType As).NoBox ↔ ∀ A ∈ As, A.NoBox := by
  classical
  dsimp only [interType]
  simp only [Term.noBox_bind_iff, noBox_starPow, noBox_appList_iff, Term.noBox_var, true_and]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨fun _ ha ↦ mem_restrProj_noBox ha, h⟩⟩

@[simp]
lemma noStarArg_interType_iff {As : List Term} :
    (interType As).NoStarArg ↔ ∀ A ∈ As, A.NoStarArg ∧ A.sharp ≤ 1 := by
  classical
  dsimp only [interType]
  simp only [Term.noStarArg_bind_iff, noStarArg_starPow, noStarArg_appList_iff,
    Term.noStarArg_var, true_and]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨fun _ ha ↦ mem_restrProj_noStarArg ha, h⟩⟩

/-! ### Syntax Abbreviations for Intersection Types (`sec4`) -/

/-- Default type variable $y = y_0$. -/
def y0 : Term := Term.var (yVar 0)

/-- Default type-variable declaration $\delta^y = \delta^{y_0}$. -/
def declY0 : Decl := declY 0

/-- Default restricted constructor variable $z_q = z_q^0$. -/
def z0 (q : ℕ) : Term := Term.var (zVar 0 q)

/-- Default restricted constructor declaration $\delta^{z_q} = \delta^{z_q^0}$. -/
noncomputable def declZ0 (q : ℕ) : Decl := declZ 0 q

/-- Default restricted declaration $\gamma^{z_q} = \gamma^{z_q^0}$ for $q \ge 1$. -/
noncomputable def rdeclZ0 (q : ℕ) (hq : 0 < q) : RDecl := rdeclZ 0 q hq

lemma y0_def : y0 = Term.var (yVar 0) := by rfl
@[simp] lemma sharp_y0 : y0.sharp = 1 := by simp [y0]
@[simp] lemma tsort_y0 : y0.tsort = .star := by simp [y0, Term.tsort_def]
@[simp] lemma freeVars_y0 : y0.freeVars = {yVar 0} := by simp [y0]
@[simp] lemma noBox_y0 : y0.NoBox := by simp [y0]
@[simp] lemma noStarArg_y0 : y0.NoStarArg := by simp [y0]

lemma declY0_def : declY0 = declY 0 := by rfl
@[simp] lemma declY0_var : declY0.var = yVar 0 := by simp [declY0]
@[simp] lemma declY0_restr : declY0.restr = diamond := by simp [declY0]
@[simp] lemma declY0_type : declY0.type = Term.sort .star := by simp [declY0]

lemma z0_def (q : ℕ) : z0 q = Term.var (zVar 0 q) := by rfl
@[simp] lemma sharp_z0 (q : ℕ) : (z0 q).sharp = 1 := by simp [z0]
@[simp] lemma tsort_z0 (q : ℕ) : (z0 q).tsort = .star := by simp [z0, Term.tsort_def]
@[simp] lemma freeVars_z0 (q : ℕ) : (z0 q).freeVars = {zVar 0 q} := by simp [z0]
@[simp] lemma noBox_z0 (q : ℕ) : (z0 q).NoBox := by simp [z0]
@[simp] lemma noStarArg_z0 (q : ℕ) : (z0 q).NoStarArg := by simp [z0]

lemma declZ0_def (q : ℕ) : declZ0 q = declZ 0 q := by rfl
@[simp] lemma declZ0_var (q : ℕ) : (declZ0 q).var = zVar 0 q := by rfl
@[simp] lemma declZ0_restr (q : ℕ) : (declZ0 q).restr = restrProj q := by rfl
@[simp] lemma declZ0_type (q : ℕ) : (declZ0 q).type = starPow q := by rfl

lemma rdeclZ0_def (q : ℕ) (hq : 0 < q) : rdeclZ0 q hq = rdeclZ 0 q hq := by rfl
@[simp] lemma rdeclZ0_var (q : ℕ) (hq : 0 < q) : (rdeclZ0 q hq).var = zVar 0 q := by rfl
@[simp] lemma rdeclZ0_restr (q : ℕ) (hq : 0 < q) : (rdeclZ0 q hq).restr = restrProj q := by rfl

/-- Shorthand $\overline{A} = A \to A$. -/
noncomputable def overline (A : Term) : Term := arrow A A

/-- Shorthand $\widetilde{A} = \overline{A} \to A$. -/
noncomputable def tilde (A : Term) : Term := arrow (overline A) A

/-- Shorthand $\underline{A} = A \to \widetilde{A} = A \to ((A \to A) \to A)$. -/
noncomputable def underline (A : Term) : Term := arrow A (tilde A)

/-- Iterated overline $\overline{A}^0 = A$, $\overline{A}^{i+1} = \overline{\overline{A}^i}$. -/
noncomputable def overlinePow (A : Term) : ℕ → Term
  | 0 => A
  | i + 1 => overline (overlinePow A i)

/-- Iterated underline $\underline{A}_0 = A$, $\underline{A}_{i+1} = \underline{\underline{A}_i}$.
-/
noncomputable def underlineSub (A : Term) : ℕ → Term
  | 0 => A
  | i + 1 => underline (underlineSub A i)

lemma overline_def (A : Term) : overline A = arrow A A := by rfl
lemma tilde_def (A : Term) : tilde A = arrow (overline A) A := by rfl
lemma underline_def (A : Term) : underline A = arrow A (tilde A) := by rfl
@[simp] lemma overlinePow_zero (A : Term) : overlinePow A 0 = A := by rfl
@[simp] lemma overlinePow_succ (A : Term) (i : ℕ) :
    overlinePow A (i + 1) = overline (overlinePow A i) := by rfl
lemma overlinePow_one (A : Term) : overlinePow A 1 = overline A := by rfl
@[simp] lemma underlineSub_zero (A : Term) : underlineSub A 0 = A := by rfl
@[simp] lemma underlineSub_succ (A : Term) (i : ℕ) :
    underlineSub A (i + 1) = underline (underlineSub A i) := by rfl
lemma underlineSub_one (A : Term) : underlineSub A 1 = underline A := by rfl

lemma overline_inj {A B : Term} : overline A = overline B ↔ A = B := by
  simp only [overline_def, arrow_inj, and_self]

@[simp] lemma sharp_overline (A : Term) : (overline A).sharp = A.sharp := by simp [overline]
@[simp] lemma sharp_tilde (A : Term) : (tilde A).sharp = A.sharp := by simp [tilde]
@[simp] lemma sharp_underline (A : Term) : (underline A).sharp = A.sharp := by simp [underline]
@[simp] lemma sharp_overlinePow (A : Term) (i : ℕ) : (overlinePow A i).sharp = A.sharp := by
  induction i with | zero => rfl | succ i ih => simp [ih]
@[simp] lemma sharp_underlineSub (A : Term) (i : ℕ) : (underlineSub A i).sharp = A.sharp := by
  induction i with | zero => rfl | succ i ih => simp [ih]

@[simp] lemma tsort_overline (A : Term) : (overline A).tsort = A.tsort := by simp [overline]
@[simp] lemma tsort_tilde (A : Term) : (tilde A).tsort = A.tsort := by simp [tilde]
@[simp] lemma tsort_underline (A : Term) : (underline A).tsort = A.tsort := by simp [underline]
@[simp] lemma tsort_overlinePow (A : Term) (i : ℕ) : (overlinePow A i).tsort = A.tsort := by
  simp [Term.tsort_def]
@[simp] lemma tsort_underlineSub (A : Term) (i : ℕ) : (underlineSub A i).tsort = A.tsort := by
  simp [Term.tsort_def]

@[simp] lemma freeVars_overline (A : Term) : (overline A).freeVars = A.freeVars := by
  simp [overline]
@[simp] lemma freeVars_tilde (A : Term) : (tilde A).freeVars = A.freeVars := by simp [tilde]
@[simp] lemma freeVars_underline (A : Term) : (underline A).freeVars = A.freeVars := by
  simp [underline]
@[simp] lemma freeVars_overlinePow (A : Term) (i : ℕ) :
    (overlinePow A i).freeVars = A.freeVars := by
  induction i with | zero => rfl | succ i ih => simp [ih]
@[simp] lemma freeVars_underlineSub (A : Term) (i : ℕ) :
    (underlineSub A i).freeVars = A.freeVars := by
  induction i with | zero => rfl | succ i ih => simp [ih]

@[simp] lemma subst_overline {A : Term} (x : Var) (N : Term)
    (hts : (A.subst x N).tsort = A.tsort) : (overline A).subst x N = overline (A.subst x N) :=
  arrow_subst x N hts

@[simp] lemma subst_tilde {A : Term} (x : Var) (N : Term)
    (hts : (A.subst x N).tsort = A.tsort) : (tilde A).subst x N = tilde (A.subst x N) := by
  dsimp only [tilde]
  rw [arrow_subst x N (by rw [subst_overline x N hts, tsort_overline, tsort_overline]; exact hts),
    subst_overline x N hts]

@[simp] lemma subst_underline {A : Term} (x : Var) (N : Term)
    (hts : (A.subst x N).tsort = A.tsort) :
    (underline A).subst x N = underline (A.subst x N) := by
  dsimp only [underline]; rw [arrow_subst x N hts, subst_tilde x N hts]

@[simp] lemma subst_overlinePow {A : Term} (i : ℕ) (x : Var) (N : Term)
    (hts : (A.subst x N).tsort = A.tsort) :
    (overlinePow A i).subst x N = overlinePow (A.subst x N) i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    simp only [overlinePow_succ]
    rw [subst_overline x N (by rw [ih, tsort_overlinePow, tsort_overlinePow]; exact hts), ih]

@[simp] lemma subst_underlineSub {A : Term} (i : ℕ) (x : Var) (N : Term)
    (hts : (A.subst x N).tsort = A.tsort) :
    (underlineSub A i).subst x N = underlineSub (A.subst x N) i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    simp only [underlineSub_succ]
    rw [subst_underline x N (by rw [ih, tsort_underlineSub, tsort_underlineSub]; exact hts), ih]

@[simp] lemma noBox_overline_iff {A : Term} : (overline A).NoBox ↔ A.NoBox := by simp [overline]
@[simp] lemma noBox_tilde_iff {A : Term} : (tilde A).NoBox ↔ A.NoBox := by simp [tilde]
@[simp] lemma noBox_underline_iff {A : Term} : (underline A).NoBox ↔ A.NoBox := by simp [underline]
@[simp] lemma noBox_overlinePow_iff {A : Term} {i : ℕ} : (overlinePow A i).NoBox ↔ A.NoBox := by
  induction i with | zero => rfl | succ i ih => simp [ih]
@[simp] lemma noBox_underlineSub_iff {A : Term} {i : ℕ} : (underlineSub A i).NoBox ↔ A.NoBox := by
  induction i with | zero => rfl | succ i ih => simp [ih]

@[simp] lemma noStarArg_overline_iff {A : Term} : (overline A).NoStarArg ↔ A.NoStarArg := by
  simp [overline]
@[simp] lemma noStarArg_tilde_iff {A : Term} : (tilde A).NoStarArg ↔ A.NoStarArg := by
  simp [tilde]
@[simp] lemma noStarArg_underline_iff {A : Term} : (underline A).NoStarArg ↔ A.NoStarArg := by
  simp [underline]
@[simp] lemma noStarArg_overlinePow_iff {A : Term} {i : ℕ} :
    (overlinePow A i).NoStarArg ↔ A.NoStarArg := by
  induction i with | zero => rfl | succ i ih => simp [ih]
@[simp] lemma noStarArg_underlineSub_iff {A : Term} {i : ℕ} :
    (underlineSub A i).NoStarArg ↔ A.NoStarArg := by
  induction i with | zero => rfl | succ i ih => simp [ih]

lemma MultiBeta.overline {A B : Term} (hts : B.tsort = A.tsort) (h : Term.MultiBeta A B) :
    Term.MultiBeta (overline A) (overline B) := MultiBeta.arrow hts h h
lemma MultiBeta.tilde {A B : Term} (hts : B.tsort = A.tsort) (h : Term.MultiBeta A B) :
    Term.MultiBeta (tilde A) (tilde B) :=
  MultiBeta.arrow (by simpa using hts) (MultiBeta.overline hts h) h
lemma MultiBeta.underline {A B : Term} (hts : B.tsort = A.tsort) (h : Term.MultiBeta A B) :
    Term.MultiBeta (underline A) (underline B) := MultiBeta.arrow hts h (MultiBeta.tilde hts h)
lemma MultiBeta.overlinePow {A B : Term} (i : ℕ) (hts : B.tsort = A.tsort)
    (h : Term.MultiBeta A B) : Term.MultiBeta (overlinePow A i) (overlinePow B i) := by
  induction i with | zero => exact h | succ i ih => exact MultiBeta.overline (by simpa using hts) ih
lemma MultiBeta.underlineSub {A B : Term} (i : ℕ) (hts : B.tsort = A.tsort)
    (h : Term.MultiBeta A B) : Term.MultiBeta (underlineSub A i) (underlineSub B i) := by
  induction i with
  | zero => exact h
  | succ i ih => exact MultiBeta.underline (by simpa using hts) ih

lemma BetaConv.overline {A B : Term} (hts : B.tsort = A.tsort) (h : Term.BetaConv A B) :
    Term.BetaConv (overline A) (overline B) := BetaConv.arrow hts h h
lemma BetaConv.tilde {A B : Term} (hts : B.tsort = A.tsort) (h : Term.BetaConv A B) :
    Term.BetaConv (tilde A) (tilde B) :=
  BetaConv.arrow (by simpa using hts) (BetaConv.overline hts h) h
lemma BetaConv.underline {A B : Term} (hts : B.tsort = A.tsort) (h : Term.BetaConv A B) :
    Term.BetaConv (underline A) (underline B) := BetaConv.arrow hts h (BetaConv.tilde hts h)
lemma BetaConv.overlinePow {A B : Term} (i : ℕ) (hts : B.tsort = A.tsort)
    (h : Term.BetaConv A B) : Term.BetaConv (overlinePow A i) (overlinePow B i) := by
  induction i with | zero => exact h | succ i ih => exact BetaConv.overline (by simpa using hts) ih
lemma BetaConv.underlineSub {A B : Term} (i : ℕ) (hts : B.tsort = A.tsort)
    (h : Term.BetaConv A B) : Term.BetaConv (underlineSub A i) (underlineSub B i) := by
  induction i with
  | zero => exact h
  | succ i ih => exact BetaConv.underline (by simpa using hts) ih

/-! ### Normal-Form Structural Helpers -/

/-- Every sort constant is in $\beta$-normal form. -/
lemma isNF_sort (s : CubeSort) : IsNF Term.BetaStep (Term.sort s) := by
  intro M h
  have aux : ∀ A B : Term, Term.BetaStep A B → A = Term.sort s → False := by
    intro A B h hA
    cases h with
    | beta _ _ _ _ _ | appL _ _ | appR _ _ => exact absurd hA.symm (Term.sort_ne_app _ _ _)
    | bindRestrErase _ _ _ _ _ _
    | bindType _ _ _ _ _ | bindBody _ _ _ _ _ =>
      exact absurd hA.symm (Term.sort_ne_bind _ _ _ _ _ _)
  exact aux (Term.sort s) M h rfl

/-- Every variable is in $\beta$-normal form. -/
lemma isNF_var (v : Var) : IsNF Term.BetaStep (Term.var v) := by
  intro M h
  have aux : ∀ A B : Term, Term.BetaStep A B → A = Term.var v → False := by
    intro A B h hA
    cases h with
    | beta _ _ _ _ _ | appL _ _ | appR _ _ => exact absurd hA.symm (Term.var_ne_app _ _ _)
    | bindRestrErase _ _ _ _ _ _
    | bindType _ _ _ _ _ | bindBody _ _ _ _ _ =>
      exact absurd hA.symm (Term.var_ne_bind _ _ _ _ _ _)
  exact aux (Term.var v) M h rfl

/-- A binding term $\pi (x\,\rho : A).\, B$ is in $\beta$-normal form when $\rho$, $A$, and $B$
are in $\beta$-normal form. -/
lemma isNF_bind {b : Binder} {x : Var} {ρ : Finset Term} {A B : Term}
    (hρ : ∀ a ∈ ρ, IsNF Term.BetaStep a) (hA : IsNF Term.BetaStep A)
    (hB : IsNF Term.BetaStep B) : IsNF Term.BetaStep (Term.bind b x ρ A B) := by
  intro M h
  have aux : ∀ M₀ M₁ : Term, Term.BetaStep M₀ M₁ → M₀ = Term.bind b x ρ A B → False := by
    intro M₀ M₁ h hM
    cases h with
    | beta _ _ _ _ _ | appL _ _ | appR _ _ =>
      exact absurd hM.symm (Term.bind_ne_app _ _ _ _ _ _ _)
    | @bindRestrErase _ _ _ a _ _ _ ha hs =>
      obtain ⟨_, _, rfl, _⟩ := Term.bind_inj_head hM.symm; exact hρ a ha _ hs
    | @bindType _ _ _ _ A' _ hs =>
      obtain ⟨_, _, _, rfl⟩ := Term.bind_inj_head hM.symm; exact hA A' hs
    | @bindBody _ x₀ _ _ B₀ _ hs =>
      obtain ⟨_, hxs, _, _⟩ := Term.bind_inj_head hM.symm
      obtain ⟨z, hzs, hz⟩ := Term.exists_freshVar x.sort
        (insert x (insert x₀ (B.freeVars ∪ B₀.freeVars)))
      have hsw := Term.bind_inj_of_fresh hM.symm hzs
        (Or.inr fun hm ↦ hz (by simp [hm])) (Or.inr fun hm ↦ hz (by simp [hm]))
      have hs1 := Term.betaStep_swapVar x₀ z hs
      rw [← hsw] at hs1
      have hs2 := Term.betaStep_swapVar x z hs1
      rw [Term.swapVar_involutive] at hs2
      exact hB _ hs2
  exact aux (Term.bind b x ρ A B) M h rfl

lemma isNF_bind_pi {x : Var} {ρ : Finset Term} {A B : Term}
    (hρ : ∀ a ∈ ρ, IsNF Term.BetaStep a) (hA : IsNF Term.BetaStep A)
    (hB : IsNF Term.BetaStep B) : IsNF Term.BetaStep (Term.bind .pi x ρ A B) :=
  isNF_bind hρ hA hB

lemma isNF_bind_diamond {b : Binder} {x : Var} {A B : Term}
    (hA : IsNF Term.BetaStep A) (hB : IsNF Term.BetaStep B) :
    IsNF Term.BetaStep (Term.bind b x diamond A B) :=
  isNF_bind (fun _ ha ↦ absurd ha (Finset.notMem_empty _)) hA hB

lemma isNF_arrow {A B : Term} (hA : IsNF Term.BetaStep A) (hB : IsNF Term.BetaStep B) :
    IsNF Term.BetaStep (arrow A B) := isNF_bind_diamond hA hB

lemma isNF_starPow (i : ℕ) : IsNF Term.BetaStep (starPow i) := by
  induction i with
  | zero => exact isNF_sort .star
  | succ i ih => exact isNF_arrow (isNF_sort .star) ih

private lemma isNF_lamVars (xs : List Var) {body : Term} (hbody : IsNF Term.BetaStep body) :
    IsNF Term.BetaStep (lamVars xs body) := by
  induction xs with
  | nil => exact hbody
  | cons _ _ ih => exact isNF_bind_diamond (isNF_sort .star) ih

lemma isNF_projTerm (i q : ℕ) : IsNF Term.BetaStep (projTerm i q) := by
  rw [projTerm_eq_lamVars]; exact isNF_lamVars _ (isNF_var _)

lemma isNF_overline {A : Term} (hA : IsNF Term.BetaStep A) : IsNF Term.BetaStep (overline A) :=
  isNF_arrow hA hA
lemma isNF_tilde {A : Term} (hA : IsNF Term.BetaStep A) : IsNF Term.BetaStep (tilde A) :=
  isNF_arrow (isNF_overline hA) hA
lemma isNF_underline {A : Term} (hA : IsNF Term.BetaStep A) : IsNF Term.BetaStep (underline A) :=
  isNF_arrow hA (isNF_tilde hA)
lemma isNF_overlinePow {A : Term} (hA : IsNF Term.BetaStep A) (i : ℕ) :
    IsNF Term.BetaStep (overlinePow A i) := by
  induction i with | zero => exact hA | succ i ih => exact isNF_overline ih
lemma isNF_underlineSub {A : Term} (hA : IsNF Term.BetaStep A) (i : ℕ) :
    IsNF Term.BetaStep (underlineSub A i) := by
  induction i with | zero => exact hA | succ i ih => exact isNF_underline ih

lemma isNF_app {F A : Term} (hnotlam : ∀ x ρ T B, F ≠ Term.bind .lam x ρ T B)
    (hF : IsNF Term.BetaStep F) (hA : IsNF Term.BetaStep A) :
    IsNF Term.BetaStep (Term.app F A) := by
  intro M h
  have aux : ∀ M₀ M₁ : Term, Term.BetaStep M₀ M₁ → M₀ = Term.app F A → False := by
    intro M₀ M₁ h hM
    cases h with
    | @beta x ρ T B C =>
      obtain ⟨hF_eq, _⟩ := Term.app_inj.mp hM; exact hnotlam x ρ T B hF_eq.symm
    | @appL _ F' _ hstep => obtain ⟨rfl, _⟩ := Term.app_inj.mp hM; exact hF F' hstep
    | @appR _ _ A' hstep => obtain ⟨_, rfl⟩ := Term.app_inj.mp hM; exact hA A' hstep
    | bindRestrErase _ _ _ _ _ _
    | bindType _ _ _ _ _ | bindBody _ _ _ _ _ =>
      exact absurd hM (Term.bind_ne_app _ _ _ _ _ _ _)
  exact aux (Term.app F A) M h rfl

private lemma isNF_appList_neutral :
    ∀ (As : List Term) (F : Term), (∀ x ρ T B, F ≠ Term.bind .lam x ρ T B) →
      IsNF Term.BetaStep F → (∀ A ∈ As, IsNF Term.BetaStep A) →
      IsNF Term.BetaStep (appList F As) := by
  intro As
  induction As with
  | nil => intro F _ hF _; exact hF
  | cons A As ih =>
    intro F hnotlam hF hAs
    simp only [List.mem_cons, forall_eq_or_imp] at hAs
    exact ih (Term.app F A) (fun _ _ _ _ ↦ (Term.bind_ne_app _ _ _ _ _ _ _).symm)
      (isNF_app hnotlam hF hAs.1) hAs.2

lemma isNF_appList_var (v : Var) {As : List Term} (hAs : ∀ A ∈ As, IsNF Term.BetaStep A) :
    IsNF Term.BetaStep (appList (Term.var v) As) :=
  isNF_appList_neutral As (Term.var v) (fun _ _ _ _ ↦ Term.var_ne_bind _ _ _ _ _ _)
    (isNF_var v) hAs

lemma isNF_interType {As : List Term} (hAs : ∀ A ∈ As, IsNF Term.BetaStep A) :
    IsNF Term.BetaStep (interType As) := by
  classical
  dsimp only [interType]
  refine isNF_bind_pi (fun a ha ↦ ?_) (isNF_starPow As.length) (isNF_appList_var _ hAs)
  rcases mem_restrProj_iff.mp ha with ⟨i, _, _, rfl⟩
  exact isNF_projTerm i As.length

/-- Distinct $\beta$-normal forms are not $\beta$-convertible. -/
theorem not_betaConv_of_isNF_ne {A B : Term}
    (hA : IsNF Term.BetaStep A) (hB : IsNF Term.BetaStep B) (hne : A ≠ B) :
    ¬ Term.BetaConv A B :=
  Term.not_betaConv_of_isNormalForm_ne hA hB hne

end

end Papers.arxiv_2405_00440
