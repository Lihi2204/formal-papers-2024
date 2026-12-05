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

public import Papers.arxiv_2405_00440.Rewriting.TermStep
public import Papers.arxiv_2405_00440.Substitution
public import PaperLib.Logic.ProofTheory.Rewriting

import Mathlib.Data.Nat.Notation

/-!
# Non-Confluence of Pure $\beta$-Reduction on Finite-Set Declarations

This module proves that compatible one-step $\beta$-reduction `Term.BetaStep` ($\to_\beta$) on
$\mathsf{f}$-cube terms with finite-set restrictions (`Finset Term`), as well as the induced
restriction reduction `Term.RestrBetaStep`, is **not** confluent, refuting the confluence claim
of Theorem 1 (`thm:confluence`) in `main.tex` under standard Lean
axioms. It also proves strong normalization (`Relation.wellFoundedPart`) for a $\Pi$-term carrying
a $\beta$-redex inside its finite-set restriction.

## Main declarations

- `Papers.arxiv_2405_00440.Term.nonConfluent_witness`: closed term `A` with two multi-step
  $\beta$-reducts `N₁`, `N₂` that are not joinable under `BetaStep`.
- `Papers.arxiv_2405_00440.Term.not_confluent_betaStep`: `¬ Relation.IsConfluent BetaStep`.
- `Papers.arxiv_2405_00440.Term.not_confluent_restrBetaStep`:
  `¬ Relation.IsConfluent RestrBetaStep`.
- `Papers.arxiv_2405_00440.Term.isSN_pi_betaRedex_example`: strong-normalization witness for
  a $\Pi$-term with a $\beta$-redex in its finite-set restriction.

## References

* Fairouz Kamareddine and Joe Wells, *Intersection Types via Finite-Set Declarations*,
  arXiv:2405.00440v1 (`thm:confluence`).
-/

namespace Papers.arxiv_2405_00440

public section

namespace Term

/-! ### Private syntactic and reduction helpers -/

private noncomputable def setBox (ρ : Finset Term) : Term :=
  bind .pi (.star 0) ρ (sort .star) (sort .star)

private noncomputable def lam0 (v : Var) (body : Term) : Term :=
  bind .lam v ∅ (sort .star) body

private lemma setBox_subst (ρ : Finset Term) (y : Var) (N : Term) :
    (setBox ρ).subst y N = setBox (by classical exact ρ.image fun a ↦ a.subst y N) := by
  classical
  let s : Finset Var := {y, .star 0} ∪ N.freeVars
  have hzs : (freshVar .star s).sort = (Var.star 0).sort := sort_freshVar .star s
  have hzy : freshVar .star s ≠ y := fun h ↦
    freshVar_not_mem .star s (by rw [h]; simp [s])
  have hzN : freshVar .star s ∉ N.freeVars := fun h ↦
    freshVar_not_mem .star s (Finset.mem_union_right _ h)
  have h1 : setBox ρ = bind .pi (freshVar .star s) ρ (sort .star) (sort .star) := by
    simpa [setBox] using bind_alpha .pi (.star 0) (freshVar .star s) hzs ρ (sort .star)
      (sort .star) (Or.inr (by simp))
  rw [h1, subst_bind .pi hzy hzN, subst_sort]
  symm
  simpa [setBox] using bind_alpha .pi (.star 0) (freshVar .star s) hzs
    (ρ.image fun a ↦ a.subst y N) (sort .star) (sort .star) (Or.inr (by simp))

private lemma freeVars_betaStep_subset_aux {M N : Term} (h : BetaStep M N) :
    N.freeVars ⊆ M.freeVars := by
  classical
  induction h with
  | beta x _ _ B C =>
    intro u hu
    have hsub := freeVars_subst_subset B x C hu
    simp only [Finset.mem_union, Finset.mem_erase] at hsub
    simp only [freeVars_app, Finset.mem_union, mem_freeVars_bind_iff]
    exact hsub.elim (fun ⟨h1, h2⟩ ↦ Or.inl (Or.inr (Or.inr ⟨h2, h1⟩))) Or.inr
  | appL _ _ ih => simp only [freeVars_app]; exact Finset.union_subset_union_left ih
  | appR _ _ ih => simp only [freeVars_app]; exact Finset.union_subset_union_right ih
  | @bindRestrErase _ _ _ a _ _ _ ha _ ih =>
    intro u hu; rw [mem_freeVars_bind_iff] at hu ⊢
    rcases hu with ⟨c, hc, huc⟩ | huA | huB
    · simp only [Finset.mem_insert, Finset.mem_erase] at hc
      exact hc.elim (fun h ↦ Or.inl ⟨a, ha, ih (h ▸ huc)⟩) (fun ⟨_, h⟩ ↦ Or.inl ⟨c, h, huc⟩)
    · exact Or.inr (Or.inl huA)
    · exact Or.inr (Or.inr huB)
  | bindType _ _ _ _ _ ih =>
    intro u hu; rw [mem_freeVars_bind_iff] at hu ⊢
    exact hu.elim Or.inl fun h ↦ Or.inr (h.elim (fun hA ↦ Or.inl (ih hA)) Or.inr)
  | bindBody _ _ _ _ _ ih =>
    intro u hu; rw [mem_freeVars_bind_iff] at hu ⊢
    exact hu.elim Or.inl fun h ↦ Or.inr (h.elim Or.inl fun ⟨hB, hx⟩ ↦ Or.inr ⟨ih hB, hx⟩)

private lemma not_betaStep_sort (s : CubeSort) (M : Term) : ¬ BetaStep (sort s) M := by
  intro h; generalize hL : sort s = L at h
  cases h with
  | beta | appL | appR => exact sort_ne_app s _ _ hL
  | bindRestrErase | bindType | bindBody => exact sort_ne_bind s _ _ _ _ _ hL

private lemma not_betaStep_var (v : Var) (M : Term) : ¬ BetaStep (var v) M := by
  intro h; generalize hL : var v = L at h
  cases h with
  | beta | appL | appR => exact var_ne_app v _ _ hL
  | bindRestrErase | bindType | bindBody => exact var_ne_bind v _ _ _ _ _ hL

private lemma multiBeta_var_eq {v : Var} {M : Term} (h : MultiBeta (var v) M) : M = var v :=
  h.cases_head.elim Eq.symm fun ⟨_, hs, _⟩ ↦ False.elim (not_betaStep_var v _ hs)

private lemma eq_sort_of_bind_eq_setBox {b : Binder} {x : Var} {ρ₀ ρ : Finset Term}
    {A₀ B₀ : Term} (h : bind b x ρ₀ A₀ B₀ = setBox ρ) :
    b = .pi ∧ x.sort = .star ∧ ρ₀ = ρ ∧ A₀ = sort .star ∧ B₀ = sort .star := by
  obtain ⟨rfl, hsort, rfl, rfl⟩ := bind_inj_head h
  have hsw := bind_inj_of_fresh h (sort_freshVar x.sort B₀.freeVars)
    (Or.inr (freshVar_not_mem x.sort B₀.freeVars)) (Or.inr (by simp))
  exact ⟨rfl, hsort, rfl, rfl,
    by simpa using congrArg (swapVar x (freshVar x.sort B₀.freeVars)) hsw⟩

private lemma betaStep_setBox_inv {ρ : Finset Term} {M : Term} (h : BetaStep (setBox ρ) M) :
    ∃ a a', a ∈ ρ ∧ BetaStep a a' ∧ M = setBox (by classical exact insert a' (ρ.erase a)) := by
  classical
  generalize hL : setBox ρ = L at h
  cases h with
  | beta | appL | appR => exact False.elim (bind_ne_app _ _ _ _ _ _ _ hL)
  | @bindRestrErase _ x ρ₀ a a' _ _ ha hs =>
    obtain ⟨rfl, hsort, rfl, rfl, rfl⟩ := eq_sort_of_bind_eq_setBox hL.symm
    refine ⟨a, a', ha, hs, ?_⟩; symm
    simpa [setBox] using bind_alpha .pi (.star 0) x hsort
      (insert a' (ρ₀.erase a)) (sort .star) (sort .star) (Or.inr (by simp))
  | bindType _ _ _ _ hA =>
    obtain ⟨_, _, _, rfl, _⟩ := eq_sort_of_bind_eq_setBox hL.symm
    exact False.elim (not_betaStep_sort .star _ hA)
  | bindBody _ _ _ _ hB =>
    obtain ⟨_, _, _, _, rfl⟩ := eq_sort_of_bind_eq_setBox hL.symm
    exact False.elim (not_betaStep_sort .star _ hB)

private lemma multiBeta_setBox_track {ρ : Finset Term} {M : Term} (h : MultiBeta (setBox ρ) M) :
    ∃ ρ', M = setBox ρ' ∧ ∀ a ∈ ρ, ∃ b ∈ ρ', MultiBeta a b := by
  classical
  generalize hL : setBox ρ = L at h
  induction h generalizing ρ with
  | refl => exact ⟨ρ, hL.symm, fun a ha ↦ ⟨a, ha, .refl⟩⟩
  | tail _ hstep ih =>
    rcases ih hL with ⟨ρ₁, rfl, htr⟩
    rcases betaStep_setBox_inv hstep with ⟨c, c', hc, hcc', rfl⟩
    refine ⟨insert c' (ρ₁.erase c), rfl, fun a ha ↦ ?_⟩
    rcases htr a ha with ⟨b, hb, hab⟩
    by_cases hbc : b = c
    · subst hbc; exact ⟨c', Finset.mem_insert_self _ _, hab.tail hcc'⟩
    · exact ⟨b, Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hbc, hb⟩), hab⟩

private def Singleton (t : Term) : Prop := ∃ u : Term, t = setBox {u}

private lemma singleton_multiBeta {t t' : Term} (ht : Singleton t) (h : MultiBeta t t') :
    Singleton t' := by
  classical
  rcases ht with ⟨u, rfl⟩
  induction h with
  | refl => exact ⟨u, rfl⟩
  | tail _ hstep ih =>
    rcases ih with ⟨u₁, rfl⟩
    rcases betaStep_setBox_inv hstep with ⟨a, a', ha, _, rfl⟩
    simp only [Finset.mem_singleton] at ha; subst ha; exact ⟨a', by simp⟩

private lemma betaStep_lam0_inv {v : Var} {B M : Term} (h : BetaStep (lam0 v B) M) :
    ∃ B', BetaStep B B' ∧ M = lam0 v B' := by
  generalize hL : lam0 v B = L at h
  cases h with
  | beta | appL | appR => exact False.elim (bind_ne_app _ _ _ _ _ _ _ hL)
  | bindRestrErase _ _ _ _ ha _ =>
    exact False.elim (Finset.notMem_empty _ ((bind_inj_head hL.symm).2.2.1 ▸ ha))
  | bindType _ _ _ _ hA =>
    exact False.elim (not_betaStep_sort .star _ ((bind_inj_head hL.symm).2.2.2 ▸ hA))
  | @bindBody _ x _ _ B₀ B₀' hB =>
    obtain ⟨rfl, hsort, rfl, rfl⟩ := bind_inj_head hL.symm
    by_cases hxv : x = v
    · subst hxv; exact ⟨B₀', (bind_inj_same.mp hL.symm).2.2 ▸ hB, rfl⟩
    · have hv_not : v ∉ (bind .lam x ∅ (sort .star) B₀).freeVars := by rw [hL.symm]; simp [lam0]
      have hvB₀ : v ∉ B₀.freeVars := fun hm ↦
        hv_not (mem_freeVars_bind_iff.mpr (Or.inr (Or.inr ⟨hm, Ne.symm hxv⟩)))
      have hvB₀' : v ∉ B₀'.freeVars := fun hm ↦ hvB₀ (freeVars_betaStep_subset_aux hB hm)
      have hα := bind_alpha .lam x v hsort.symm ∅ (sort .star) B₀ (Or.inr hvB₀)
      rw [hL.symm, lam0, bind_inj_same] at hα
      refine ⟨swapVar x v B₀', hα.2.2 ▸ betaStep_swapVar x v hB, ?_⟩
      simpa [lam0] using bind_alpha .lam x v hsort.symm ∅ (sort .star) B₀' (Or.inr hvB₀')

private lemma subst_swapVar_fresh {x z : Var} {M C : Term}
    (hzs : z.sort = x.sort) (hzM : z ∉ M.freeVars) :
    (swapVar x z M).subst z C = M.subst x C := by
  classical
  induction M using recOn_fresh ({x, z} ∪ C.freeVars) with
  | hsort _ => simp
  | hvar u =>
    by_cases hux : u = x
    · subst hux; rw [swapVar_var, VarPerm.swap_apply_left hzs.symm, subst_var_self, subst_var_self]
    · have huz : u ≠ z := fun h ↦ hzM (by simp [h])
      rw [swapVar_var, VarPerm.swap_apply_of_ne hux huz, subst_var_ne huz, subst_var_ne hux]
  | happ _ _ ihA ihB => simp [ihA (fun h ↦ hzM (by simp [h])), ihB (fun h ↦ hzM (by simp [h]))]
  | hbind b y ρ A B hy ihρ ihA ihB =>
    have hyx : y ≠ x := fun h ↦ hy (by simp [h])
    have hyz : y ≠ z := fun h ↦ hy (by simp [h])
    have hyC : y ∉ C.freeVars := fun h ↦ hy (by simp [h])
    have hzρ : ∀ a ∈ ρ, z ∉ a.freeVars := fun a ha h ↦
      hzM (mem_freeVars_bind_iff.mpr (Or.inl ⟨a, ha, h⟩))
    rw [swapVar_bind, VarPerm.swap_apply_of_ne hyx hyz, subst_bind b hyz hyC, subst_bind b hyx hyC,
      ihA (fun h ↦ hzM (mem_freeVars_bind_iff.mpr (Or.inr (Or.inl h)))),
      ihB (fun h ↦ hzM (mem_freeVars_bind_iff.mpr (Or.inr (Or.inr ⟨h, hyz.symm⟩))))]
    congr 1; ext t; simp only [Finset.mem_image]
    exact ⟨fun ⟨_, ⟨a, ha, rfl⟩, h⟩ ↦ ⟨a, ha, h ▸ (ihρ a ha (hzρ a ha)).symm⟩,
      fun ⟨a, ha, h⟩ ↦ ⟨swapVar x z a, ⟨a, ha, rfl⟩, h ▸ ihρ a ha (hzρ a ha)⟩⟩

private lemma subst_eq_of_bind_eq {b : Binder} {x₀ v : Var} {ρ₀ ρ : Finset Term}
    {A₀ A B₀ B : Term} (h : bind b x₀ ρ₀ A₀ B₀ = bind b v ρ A B) (C : Term) :
    B₀.subst x₀ C = B.subst v C := by
  classical
  obtain ⟨_, hsort, _, _⟩ := bind_inj_head h
  let s : Finset Var := B₀.freeVars ∪ B.freeVars
  have hzs : (freshVar x₀.sort s).sort = x₀.sort := sort_freshVar x₀.sort s
  have hzB₀ : freshVar x₀.sort s ∉ B₀.freeVars := fun hm ↦
    freshVar_not_mem x₀.sort s (Finset.mem_union_left _ hm)
  have hzB : freshVar x₀.sort s ∉ B.freeVars := fun hm ↦
    freshVar_not_mem x₀.sort s (Finset.mem_union_right _ hm)
  rw [← subst_swapVar_fresh hzs hzB₀, bind_inj_of_fresh h hzs (Or.inr hzB₀) (Or.inr hzB),
    subst_swapVar_fresh (hzs.trans hsort) hzB]

/-! ### Counterexample terms and reduction invariants -/

private def cVar : Var := .star 1
private def xVar : Var := .star 2
private def aVar : Var := .star 3
private lemma xVar_ne_cVar : xVar ≠ cVar := fun h ↦ by cases h

private noncomputable def ncP : Term :=
  lam0 cVar (lam0 xVar (setBox {var xVar, app (app (var cVar) (var cVar)) (var xVar)}))
private noncomputable def ncC : Term := app ncP ncP
private noncomputable def ncT0 : Term := setBox {var xVar, app ncC (var xVar)}
private noncomputable def ncQ : Term := lam0 aVar (app ncC (app (var aVar) (var aVar)))
private noncomputable def ncA : Term := app ncQ ncQ
private noncomputable def ncN1 : Term := setBox {app ncC ncA}
private noncomputable def ncN2 : Term := app ncC ncN1

private lemma ncP_freeVars : ncP.freeVars = ∅ := by
  classical
  ext u
  simp only [ncP, lam0, setBox, mem_freeVars_bind_iff, freeVars_sort, Finset.notMem_empty,
    Finset.mem_insert, Finset.mem_singleton, false_and, exists_false, false_or, or_false, iff_false]
  rintro ⟨⟨⟨_, rfl | rfl, ha⟩, hux⟩, huc⟩
  · simp only [freeVars_var, Finset.mem_singleton] at ha; exact hux ha
  · simp only [freeVars_app, freeVars_var, Finset.mem_union, Finset.mem_singleton] at ha
    rcases ha with (rfl | rfl) | rfl <;> [exact huc rfl; exact huc rfl; exact hux rfl]

private lemma ncC_freeVars : ncC.freeVars = ∅ := by simp [ncC, ncP_freeVars]

private lemma ncA_freeVars : ncA.freeVars = ∅ := by
  classical
  ext u
  simp only [ncA, ncQ, lam0, freeVars_app, Finset.mem_union, mem_freeVars_bind_iff, freeVars_sort,
    Finset.notMem_empty, ncC_freeVars, freeVars_var, Finset.mem_singleton, or_self, false_or,
    iff_false]
  exact fun | Or.inl ⟨_, hf, _⟩ => hf | Or.inr ⟨h, hua⟩ => hua h

private lemma ncP_isNF : Relation.IsNormalForm BetaStep ncP := by
  intro M hM
  rcases betaStep_lam0_inv hM with ⟨M₁, hM₁, _⟩
  rcases betaStep_lam0_inv hM₁ with ⟨M₂, hM₂, _⟩
  rcases betaStep_setBox_inv hM₂ with ⟨a, _, ha, hstep, _⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha
  rcases ha with rfl | rfl
  · exact not_betaStep_var xVar _ hstep
  · generalize hL : app (app (var cVar) (var cVar)) (var xVar) = L at hstep
    cases hstep with
    | beta => exact bind_ne_app _ _ _ _ _ _ _ (app_inj.mp hL.symm).1
    | appL _ hL' =>
      rw [(app_inj.mp hL.symm).1] at hL'
      generalize hL₂ : app (var cVar) (var cVar) = L₂ at hL'
      cases hL' with
      | beta => exact var_ne_bind _ _ _ _ _ _ (app_inj.mp hL₂.symm).1.symm
      | appL _ h1 => exact not_betaStep_var cVar _ ((app_inj.mp hL₂.symm).1 ▸ h1)
      | appR _ h2 => exact not_betaStep_var cVar _ ((app_inj.mp hL₂.symm).2 ▸ h2)
      | bindRestrErase | bindType | bindBody => exact bind_ne_app _ _ _ _ _ _ _ hL₂.symm
    | appR _ hR' => exact not_betaStep_var xVar _ ((app_inj.mp hL.symm).2 ▸ hR')
    | bindRestrErase | bindType | bindBody => exact bind_ne_app _ _ _ _ _ _ _ hL.symm

private lemma betaStep_ncC_iff {L : Term} : BetaStep ncC L ↔ L = lam0 xVar ncT0 := by
  classical
  have hxnf : xVar ∉ ncP.freeVars := by simp [ncP_freeVars]
  constructor
  · intro h; generalize hX : ncC = X at h
    cases h with
    | beta =>
      have ⟨h1, h2⟩ := app_inj.mp hX.symm
      rw [h2, subst_eq_of_bind_eq h1 ncP, lam0, subst_bind .lam xVar_ne_cVar hxnf, subst_sort,
        Finset.image_empty, setBox_subst]
      simp only [Finset.image_insert, Finset.image_singleton, subst_var_ne xVar_ne_cVar,
        subst_app, subst_var_self]; rfl
    | appL _ hL => exact False.elim (ncP_isNF _ ((app_inj.mp hX.symm).1 ▸ hL))
    | appR _ hR => exact False.elim (ncP_isNF _ ((app_inj.mp hX.symm).2 ▸ hR))
    | bindRestrErase | bindType | bindBody => exact False.elim (bind_ne_app _ _ _ _ _ _ _ hX.symm)
  · rintro rfl
    have hstep : BetaStep ncC
        ((lam0 xVar (setBox {var xVar, app (app (var cVar) (var cVar)) (var xVar)})).subst
          cVar ncP) := .beta cVar ∅ (sort .star) _ ncP
    rw [lam0, subst_bind .lam xVar_ne_cVar hxnf, subst_sort, Finset.image_empty, setBox_subst]
      at hstep
    simpa [lam0, ncT0, ncC, subst_var_ne xVar_ne_cVar] using hstep

private lemma betaStep_ncA_unfold : BetaStep ncA (app ncC ncA) := by
  have hstep : BetaStep ncA ((app ncC (app (var aVar) (var aVar))).subst aVar ncQ) :=
    .beta aVar ∅ (sort .star) _ ncQ
  have hanf : aVar ∉ ncC.freeVars := by simp [ncC_freeVars]
  simpa [ncA, subst_of_notMem_freeVars hanf] using hstep

private lemma multiBeta_ncA_ncN1 : MultiBeta ncA ncN1 := by
  classical
  have h1 := betaStep_ncA_unfold
  have h2 : BetaStep (app ncC ncA) (app (lam0 xVar ncT0) ncA) :=
    .appL ncA (betaStep_ncC_iff.mpr rfl)
  have h3 : BetaStep (app (lam0 xVar ncT0) ncA) (setBox {ncA, app ncC ncA}) := by
    have hb : BetaStep (app (lam0 xVar ncT0) ncA) (ncT0.subst xVar ncA) :=
      .beta xVar ∅ (sort .star) ncT0 ncA
    have hxnf : xVar ∉ ncC.freeVars := by simp [ncC_freeVars]
    have hsub : ncT0.subst xVar ncA = setBox {ncA, app ncC ncA} := by
      rw [ncT0, setBox_subst]; simp [subst_of_notMem_freeVars hxnf]
    rwa [hsub] at hb
  have h4 : BetaStep (setBox {ncA, app ncC ncA}) ncN1 := by
    have heq : insert (app ncC ncA) (({ncA, app ncC ncA} : Finset Term).erase ncA) =
        {app ncC ncA} := by
      ext t; simp only [Finset.mem_insert, Finset.mem_erase, Finset.mem_singleton]
      exact ⟨fun
        | Or.inl h => h | Or.inr ⟨hne, Or.inl h⟩ => absurd h hne | Or.inr ⟨_, Or.inr h⟩ => h,
        Or.inl⟩
    have hb := BetaStep.bindRestrErase .pi (.star 0) (sort .star) (sort .star)
      (Finset.mem_insert_self ncA {app ncC ncA}) h1
    rwa [heq] at hb
  exact .head h1 (.head h2 (.head h3 (.single h4)))

private lemma multiBeta_ncA_ncN2 : MultiBeta ncA ncN2 :=
  .head betaStep_ncA_unfold (multiBeta_appR ncC multiBeta_ncA_ncN1)

private lemma multiBeta_app_lam0_cases {X M : Term} (h : MultiBeta X M) :
    ∀ T t, X = app (lam0 xVar T) t →
      (∃ T' t', MultiBeta T T' ∧ MultiBeta t t' ∧ M = app (lam0 xVar T') t') ∨
      (∃ T' t', MultiBeta T T' ∧ MultiBeta t t' ∧ MultiBeta (T'.subst xVar t') M) := by
  induction h with
  | refl => exact fun T t hX ↦ Or.inl ⟨T, t, .refl, .refl, hX⟩
  | tail _ hstep ih =>
    intro T t hX
    rcases ih T t hX with ⟨T', t', hT', ht', rfl⟩ | ⟨T', t', hT', ht', hM⟩
    · generalize hL : app (lam0 xVar T') t' = L at hstep
      cases hstep with
      | beta =>
        have ⟨h1, h2⟩ := app_inj.mp hL.symm
        rw [h2, subst_eq_of_bind_eq h1 t']; exact Or.inr ⟨T', t', hT', ht', .refl⟩
      | appL _ hL' =>
        have ⟨h1, h2⟩ := app_inj.mp hL.symm
        rcases betaStep_lam0_inv (h1 ▸ hL') with ⟨T'', hTT'', rfl⟩
        exact Or.inl ⟨T'', t', hT'.tail hTT'', ht', by rw [h2]⟩
      | appR _ hR' =>
        have ⟨h1, h2⟩ := app_inj.mp hL.symm
        exact Or.inl ⟨T', _, hT', ht'.tail (h2 ▸ hR'), by rw [h1]⟩
      | bindRestrErase | bindType | bindBody => exact False.elim (bind_ne_app _ _ _ _ _ _ _ hL.symm)
    · exact Or.inr ⟨T', t', hT', ht', hM.tail hstep⟩

private lemma multiBeta_app_ncC_cases {X M : Term} (h : MultiBeta X M) :
    ∀ t, X = app ncC t →
      (∃ t', MultiBeta t t' ∧ M = app ncC t') ∨
      (∃ T t', MultiBeta ncT0 T ∧ MultiBeta t t' ∧ M = app (lam0 xVar T) t') ∨
      (∃ T t', MultiBeta ncT0 T ∧ MultiBeta t t' ∧ MultiBeta (T.subst xVar t') M) := by
  induction h with
  | refl => exact fun t hX ↦ Or.inl ⟨t, .refl, hX⟩
  | tail _ hstep ih =>
    intro t hX
    rcases ih t hX with ⟨t', ht', rfl⟩ | ⟨T, t', hT, ht', rfl⟩ | ⟨T, t', hT, ht', hM⟩
    · generalize hL : app ncC t' = L at hstep
      cases hstep with
      | beta => exact False.elim (bind_ne_app _ _ _ _ _ _ _ (app_inj.mp hL.symm).1)
      | appL _ hL' =>
        have ⟨h1, h2⟩ := app_inj.mp hL.symm
        rw [h1] at hL'; rw [h2, betaStep_ncC_iff.mp hL']
        exact Or.inr (Or.inl ⟨ncT0, t', .refl, ht', rfl⟩)
      | appR _ hR' =>
        have ⟨h1, h2⟩ := app_inj.mp hL.symm
        exact Or.inl ⟨_, ht'.tail (h2 ▸ hR'), by rw [h1]⟩
      | bindRestrErase | bindType | bindBody => exact False.elim (bind_ne_app _ _ _ _ _ _ _ hL.symm)
    · rcases multiBeta_app_lam0_cases (.single hstep) T t' rfl with
        ⟨T', t'', hTT', ht't'', rfl⟩ | ⟨T', t'', hTT', ht't'', hM'⟩
      · exact Or.inr (Or.inl ⟨T', t'', hT.trans hTT', ht'.trans ht't'', rfl⟩)
      · exact Or.inr (Or.inr ⟨T', t'', hT.trans hTT', ht'.trans ht't'', hM'⟩)
    · exact Or.inr (Or.inr ⟨T, t', hT, ht', hM.tail hstep⟩)

private lemma not_multiBeta_subst_singleton :
    ∀ n : ℕ, ∀ W t T : Term, W.height ≤ n → Singleton W → Singleton t → MultiBeta ncT0 T →
      ¬ MultiBeta (T.subst xVar t) W := by
  classical
  intro n; induction n using Nat.strongRecOn with
  | ind n ih =>
    intro W t T hlen hW ht hT hred
    rcases hW with ⟨w, rfl⟩
    have hw_lt : w.height < n :=
      lt_of_lt_of_le (height_bind_gt_mem (Finset.mem_singleton_self w)) hlen
    rcases multiBeta_setBox_track hT with ⟨ρ', rfl, htr⟩
    rcases htr (var xVar) (Finset.mem_insert_self _ _) with ⟨b₁, hb₁, hxb₁⟩
    rcases htr (app ncC (var xVar))
      (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) with ⟨b₂, hb₂, hcb₂⟩
    rw [setBox_subst] at hred
    rcases multiBeta_setBox_track hred with ⟨ρ'', hbox, htr'⟩
    have hρ'' : ρ'' = {w} := (bind_inj_head hbox).2.2.1.symm; subst hρ''
    have hsub_to_w : ∀ a ∈ ρ', MultiBeta (a.subst xVar t) w := fun a ha ↦ by
      rcases htr' (a.subst xVar t) (Finset.mem_image_of_mem _ ha) with ⟨d, hd, hdw⟩
      exact (Finset.mem_singleton.mp hd) ▸ hdw
    have htw : MultiBeta t w := by simpa using hsub_to_w (var xVar) ((multiBeta_var_eq hxb₁) ▸ hb₁)
    rcases singleton_multiBeta ht htw with ⟨w', hw'⟩
    have hb₂w : MultiBeta (b₂.subst xVar t) w := hsub_to_w b₂ hb₂
    have hnot_app : ∀ A B, w ≠ app A B := fun _ _ h ↦ bind_ne_app _ _ _ _ _ _ _ (hw'.symm.trans h)
    rcases multiBeta_app_ncC_cases hcb₂ (var xVar) rfl with
      ⟨t', ht', rfl⟩ | ⟨T', t', hT', ht', rfl⟩ | ⟨T', t', hT', ht', hT'b₂⟩
    · rw [multiBeta_var_eq ht'] at hb₂w
      have hxnf : xVar ∉ ncC.freeVars := by simp [ncC_freeVars]
      simp only [subst_app, subst_of_notMem_freeVars hxnf, subst_var_self] at hb₂w
      rcases multiBeta_app_ncC_cases hb₂w t rfl with
        ⟨_, _, heq⟩ | ⟨_, _, _, _, heq⟩ | ⟨T'', t'', hT'', htt'', hsub⟩
      · exact hnot_app _ _ heq
      · exact hnot_app _ _ heq
      · exact ih w.height hw_lt w t'' T'' le_rfl ⟨w', hw'⟩ (singleton_multiBeta ht htt'') hT'' hsub
    · rw [multiBeta_var_eq ht'] at hb₂w
      simp only [subst_app, lam0, subst_bind_self, Finset.image_empty, subst_sort,
        subst_var_self] at hb₂w
      rcases multiBeta_app_lam0_cases hb₂w T' t rfl with
        ⟨_, _, _, _, heq⟩ | ⟨T'', t'', hT'T'', htt'', hsub⟩
      · exact hnot_app _ _ heq
      · exact ih w.height hw_lt w t'' T'' le_rfl ⟨w', hw'⟩ (singleton_multiBeta ht htt'')
          (hT'.trans hT'T'') hsub
    · rw [multiBeta_var_eq ht', subst_id] at hT'b₂
      exact ih w.height hw_lt w t b₂ le_rfl ⟨w', hw'⟩ ht (hT'.trans hT'b₂) hb₂w

private lemma not_multiBeta_app_ncC_singleton {t W : Term}
    (ht : Singleton t) (hW : Singleton W) : ¬ MultiBeta (app ncC t) W := by
  intro h; rcases hW with ⟨w, rfl⟩
  rcases multiBeta_app_ncC_cases h t rfl with
    ⟨_, _, heq⟩ | ⟨_, _, _, _, heq⟩ | ⟨T', t', hT', ht', hsub⟩
  · exact bind_ne_app _ _ _ _ _ _ _ heq
  · exact bind_ne_app _ _ _ _ _ _ _ heq
  · exact not_multiBeta_subst_singleton (setBox {w}).height (setBox {w}) t' T' le_rfl
      ⟨w, rfl⟩ (singleton_multiBeta ht ht') hT' hsub

private lemma restrMultiBeta_singleton_inv {t : Term} {ρ' : Finset Term}
    (h : RestrMultiBeta {t} ρ') : ∃ u, ρ' = {u} ∧ MultiBeta t u := by
  classical
  induction h with
  | refl => exact ⟨t, rfl, .refl⟩
  | tail _ hstep ih =>
    rcases ih with ⟨u, rfl, htu⟩
    cases hstep with
    | eraseInsert ha hs =>
      simp only [Finset.mem_singleton] at ha; subst ha; exact ⟨_, by simp, htu.tail hs⟩

/-! ### Main non-confluence theorems -/

/-- Closed non-confluence witness for compatible one-step $\beta$-reduction `Term.BetaStep`:
there exists a closed term `A` with two multi-step reducts `N₁` and `N₂` that admit no common
reduct under `BetaStep`. -/
theorem nonConfluent_witness :
    ∃ A N₁ N₂ : Term, A.freeVars = ∅ ∧ MultiBeta A N₁ ∧ MultiBeta A N₂ ∧
      ¬ Relation.Joinable BetaStep N₁ N₂ := by
  refine ⟨ncA, ncN1, ncN2, ncA_freeVars, multiBeta_ncA_ncN1, multiBeta_ncA_ncN2, ?_⟩
  rintro ⟨W, h1W, h2W⟩
  have hsing1 : Singleton ncN1 := ⟨app ncC ncA, rfl⟩
  exact not_multiBeta_app_ncC_singleton hsing1 (singleton_multiBeta hsing1 h1W) h2W

/-- Compatible one-step $\beta$-reduction `Term.BetaStep` on `Term` with finite-set restrictions
is not confluent, refuting Theorem 1 (`thm:confluence`) of arXiv:2405.00440v1. -/
theorem not_confluent_betaStep : ¬ Relation.IsConfluent BetaStep := by
  intro hconf
  rcases nonConfluent_witness with ⟨A, N₁, N₂, _, h1, h2, hnj⟩
  exact hnj (hconf A N₁ N₂ h1 h2)

/-- One-step $\beta$-reduction `Term.RestrBetaStep` on finite-set restrictions (`Finset Term`)
is not confluent. -/
theorem not_confluent_restrBetaStep : ¬ Relation.IsConfluent RestrBetaStep := by
  classical
  intro hconf
  have lift : ∀ {t u : Term}, MultiBeta t u → RestrMultiBeta {t} {u} := fun h ↦ by
    induction h with
    | refl => exact .refl
    | @tail b c _ hstep ih =>
      exact ih.tail (by simpa using RestrBetaStep.eraseInsert (Finset.mem_singleton_self b) hstep)
  rcases hconf {ncA} {ncN1} {ncN2} (lift multiBeta_ncA_ncN1) (lift multiBeta_ncA_ncN2) with
    ⟨_, h1, h2⟩
  rcases restrMultiBeta_singleton_inv h1 with ⟨u₁, rfl, hu₁⟩
  rcases restrMultiBeta_singleton_inv h2 with ⟨u₂, heq, hu₂⟩
  have hu : u₁ = u₂ := Finset.singleton_injective heq
  subst hu
  have hsing1 : Singleton ncN1 := ⟨app ncC ncA, rfl⟩
  exact not_multiBeta_app_ncC_singleton hsing1 (singleton_multiBeta hsing1 hu₁) hu₂

/-! ### Positive strong-normalization witness for a $\Pi$-term with a restriction redex -/

private lemma bind_eq_var_body {b : Binder} {x v w : Var} {ρ₀ ρ : Finset Term}
    {A₀ A B₀ : Term} (h : bind b x ρ₀ A₀ B₀ = bind b v ρ A (var w)) :
    ∃ u : Var, B₀ = var u := by
  let s : Finset Var := insert w B₀.freeVars
  have hzw : freshVar x.sort s ≠ w := fun hm ↦
    freshVar_not_mem x.sort s (hm ▸ Finset.mem_insert_self w B₀.freeVars)
  have hzB₀ : freshVar x.sort s ∉ B₀.freeVars := fun hm ↦
    freshVar_not_mem x.sort s (Finset.mem_insert_of_mem hm)
  have hsw := bind_inj_of_fresh h (sort_freshVar x.sort s) (Or.inr hzB₀)
    (Or.inr (by simp [hzw]))
  have hsw' := congrArg (swapVar x (freshVar x.sort s)) hsw
  simp only [swapVar_involutive, swapVar_var] at hsw'
  exact ⟨_, hsw'⟩

private lemma bind_var_isNF {b : Binder} {x v w : Var} {ρ : Finset Term}
    (hρ : ∀ a ∈ ρ, Relation.IsNormalForm BetaStep a) :
    Relation.IsNormalForm BetaStep (bind b x ρ (var v) (var w)) := by
  intro M h; generalize hL : bind b x ρ (var v) (var w) = L at h
  cases h with
  | beta | appL | appR => exact bind_ne_app _ _ _ _ _ _ _ hL
  | bindRestrErase _ _ _ _ ha hs => exact hρ _ ((bind_inj_head hL.symm).2.2.1 ▸ ha) _ hs
  | bindType _ _ _ _ hA => exact not_betaStep_var v _ ((bind_inj_head hL.symm).2.2.2 ▸ hA)
  | bindBody _ _ _ _ hB =>
    obtain ⟨rfl, _, _, _⟩ := bind_inj_head hL.symm
    rcases bind_eq_var_body hL.symm with ⟨u, rfl⟩; exact not_betaStep_var u _ hB

/-- Positive strong-normalization witness: the $\Pi$-term
$\Pi (z^*\,\{(\lambda (x^*\,\varnothing : y^\square).\,x^*)\,u^*\} : y^\square).\,y^\square$
belongs to `Relation.wellFoundedPart (flip BetaStep)`, reducing in a single unique step to the
normal form $\Pi (z^*\,\{u^*\} : y^\square).\,y^\square$. -/
theorem isSN_pi_betaRedex_example :
    let y := var (.box 0)
    let u := var (.star 0)
    let a := app (bind .lam (.star 1) ∅ y (var (.star 1))) u
    let t := bind .pi (.star 2) {a} y y
    t ∈ Relation.wellFoundedPart (flip BetaStep) := by
  classical
  intro y u a t
  have hidNF : Relation.IsNormalForm BetaStep (bind .lam (.star 1) ∅ y (var (.star 1))) :=
    bind_var_isNF fun _ h ↦ False.elim (Finset.notMem_empty _ h)
  have ht'NF : Relation.IsNormalForm BetaStep (bind .pi (.star 2) {u} y y) :=
    bind_var_isNF fun _ h ↦ (Finset.mem_singleton.mp h) ▸ not_betaStep_var (.star 0)
  have ha_step : ∀ a', BetaStep a a' → a' = u := by
    intro a' h; generalize hL : a = L at h
    cases h with
    | beta => have ⟨h1, h2⟩ := app_inj.mp hL.symm; rw [h2, subst_eq_of_bind_eq h1 u, subst_var_self]
    | appL _ hL' => exact False.elim (hidNF _ ((app_inj.mp hL.symm).1 ▸ hL'))
    | appR _ hR' => exact False.elim (not_betaStep_var (.star 0) _ ((app_inj.mp hL.symm).2 ▸ hR'))
    | bindRestrErase | bindType | bindBody => exact False.elim (bind_ne_app _ _ _ _ _ _ _ hL.symm)
  refine Acc.intro t fun M hM ↦ ?_
  have hMt' : M = bind .pi (.star 2) {u} y y := by
    generalize hL : t = L at hM
    cases hM with
    | beta | appL | appR => exact False.elim (bind_ne_app _ _ _ _ _ _ _ hL)
    | @bindRestrErase _ x _ _ a' _ B₀ ha hs =>
      obtain ⟨rfl, hsort, rfl, rfl⟩ := bind_inj_head hL.symm
      simp only [Finset.mem_singleton] at ha; subst ha
      have ha'u : a' = u := ha_step a' hs; subst ha'u
      have hxb : x ≠ Var.box 0 := fun hm ↦ by
        have := congrArg Var.sort hm; rw [hsort] at this; cases this
      have h2b : (Var.box 0) ≠ Var.star 2 := fun hm ↦ by cases hm
      have hB₀ : B₀ = y := by
        have hzb : freshVar x.sort B₀.freeVars ≠ Var.box 0 := fun hm ↦ by
          have := congrArg Var.sort hm; rw [sort_freshVar, hsort] at this; cases this
        have hsw := bind_inj_of_fresh hL.symm (sort_freshVar x.sort B₀.freeVars)
          (Or.inr (freshVar_not_mem _ _)) (Or.inr (by simp [y, hzb]))
        have hsw' := congrArg (swapVar x (freshVar x.sort B₀.freeVars)) hsw
        simp only [swapVar_involutive, swapVar_var, y] at hsw'
        rwa [VarPerm.swap_apply_of_ne h2b hzb.symm, VarPerm.swap_apply_of_ne hxb.symm hzb.symm]
          at hsw'
      subst hB₀
      have hα := bind_alpha .pi (.star 2) x hsort {u} y y (Or.inr (by simp [y, hxb]))
      have hfix : swapVar (.star 2) x y = y := by
        simp only [y, swapVar_var, VarPerm.swap_apply_of_ne h2b hxb.symm]
      simpa [hfix] using hα.symm
    | bindType _ _ _ _ hA =>
      exact False.elim (not_betaStep_var (.box 0) _ ((bind_inj_head hL.symm).2.2.2 ▸ hA))
    | bindBody _ _ _ _ hB =>
      obtain ⟨rfl, _, _, _⟩ := bind_inj_head hL.symm
      rcases bind_eq_var_body hL.symm with ⟨v, rfl⟩; exact False.elim (not_betaStep_var v _ hB)
  exact hMt' ▸ Acc.intro _ fun _ h ↦ False.elim (ht'NF _ h)

end Term

end

end Papers.arxiv_2405_00440
