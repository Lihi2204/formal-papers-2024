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
# Parallel $\beta$-Reduction, Church–Rosser for $\beta$-Conversion, and Normal-Form Uniqueness

This module defines Takahashi parallel $\beta$-reduction `Term.ParStep` and `Term.RestrParStep`
along with their reflexive-transitive closures `Term.ParMulti` and `Term.RestrParMulti`, proves
the complete-development diamond property (`diamond_parStep`) and confluence for `ParStep`
(`confluent_parStep`), and deduces the Church–Rosser characterization of $\beta$-conversion
(`betaConv_iff_joinable_parStep`), substitution compatibility for `ParMulti` and `BetaConv`,
binder/sort inversion for `ParMulti`, and uniqueness of `BetaStep` and `RestrBetaStep` normal
forms.

## Main declarations

- `Papers.arxiv_2405_00440.Term.ParStep`, `Papers.arxiv_2405_00440.Term.RestrParStep`,
  `Papers.arxiv_2405_00440.Term.ParMulti`, `Papers.arxiv_2405_00440.Term.RestrParMulti`:
  Takahashi parallel $\beta$-reduction and its multi-step closure on `Term` and `Finset Term`.
- `Papers.arxiv_2405_00440.Term.diamond_parStep`,
  `Papers.arxiv_2405_00440.Term.confluent_parStep`: diamond property and confluence of `ParStep`.
- `Papers.arxiv_2405_00440.Term.betaConv_iff_eqvGen_parStep`,
  `Papers.arxiv_2405_00440.Term.betaConv_iff_joinable_parStep`,
  `Papers.arxiv_2405_00440.Term.betaConv_subst`: Church–Rosser characterization and substitution
  congruence for $\beta$-conversion.
- `Papers.arxiv_2405_00440.Term.parMulti_sort_inv`,
  `Papers.arxiv_2405_00440.Term.parMulti_bind_inv`,
  `Papers.arxiv_2405_00440.Term.not_betaConv_of_isNormalForm_ne`,
  `Papers.arxiv_2405_00440.Term.normalForm_unique`,
  `Papers.arxiv_2405_00440.Term.normalForm_unique_restr`: parallel inversion and uniqueness of
  normal forms.

## Source correspondence

Corresponds to `main.tex` (`\label{def:rewriting}`,
`\label{thm:confluence}` on `Term` and `Restriction`).
-/

namespace Papers.arxiv_2405_00440

public section

namespace Term

lemma exists_freshVar (k : CubeSort) (s : Finset Var) :
    ∃ z : Var, z.sort = k ∧ z ∉ s :=
  ⟨freshVar k s, sort_freshVar k s, freshVar_not_mem k s⟩

lemma subst_swapVar_fresh {x z : Var} (hxs : z.sort = x.sort) (M N : Term)
    (hz : z ∉ M.freeVars) : (swapVar x z M).subst z N = M.subst x N := by
  classical
  induction M using recOn_fresh (insert x (insert z N.freeVars)) with
  | hsort _ => rw [swapVar_sort, subst_sort, subst_sort]
  | hvar v =>
    by_cases hvx : v = x
    · subst hvx
      rw [swapVar_var, VarPerm.swap_apply_left hxs.symm, subst_var_self, subst_var_self]
    · have hvz : v ≠ z := fun h ↦ hz (by simp [h])
      rw [swapVar_var, VarPerm.swap_apply_of_ne hvx hvz, subst_var_ne hvz, subst_var_ne hvx]
  | happ A B ihA ihB =>
    have hzA : z ∉ A.freeVars := fun h ↦ hz (by simp [h])
    have hzB : z ∉ B.freeVars := fun h ↦ hz (by simp [h])
    simp [ihA hzA, ihB hzB]
  | hbind b y ρ A B hy ihρ ihA ihB =>
    have hyx : y ≠ x := fun h ↦ hy (by simp [h])
    have hyz : y ≠ z := fun h ↦ hy (by simp [h])
    have hyN : y ∉ N.freeVars := fun h ↦ hy (by simp [h])
    have hzρ : ∀ a ∈ ρ, z ∉ a.freeVars := fun a ha h ↦
      hz (mem_freeVars_bind_iff.mpr (Or.inl ⟨a, ha, h⟩))
    have hzA : z ∉ A.freeVars := fun h ↦
      hz (mem_freeVars_bind_iff.mpr (Or.inr (Or.inl h)))
    have hzB : z ∉ B.freeVars := fun h ↦
      hz (mem_freeVars_bind_iff.mpr (Or.inr (Or.inr ⟨h, hyz.symm⟩)))
    rw [swapVar_bind, VarPerm.swap_apply_of_ne hyx hyz, subst_bind b hyz hyN,
      subst_bind b hyx hyN, ihA hzA, ihB hzB]
    congr 1
    ext t
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
      exact ⟨a, ha, (ihρ a ha (hzρ a ha)).symm⟩
    · rintro ⟨a, ha, rfl⟩
      exact ⟨swapVar x z a, ⟨a, ha, rfl⟩, ihρ a ha (hzρ a ha)⟩

lemma betaConv_of_betaStep {A B : Term} (h : BetaStep A B) : BetaConv A B :=
  .rel A B h

mutual
  /-- Parallel $\beta$-reduction on `Term` for Takahashi's confluence proof. -/
  inductive ParStep : Term → Term → Prop
    /-- Reflexive sort step. -/
    | sort (s : CubeSort) : ParStep (sort s) (sort s)
    /-- Reflexive variable step. -/
    | var (v : Var) : ParStep (var v) (var v)
    /-- Parallel application step. -/
    | app {A A' B B' : Term} : ParStep A A' → ParStep B B' → ParStep (app A B) (app A' B')
    /-- Parallel binding step across restriction set, domain type, and body. -/
    | bind (b : Binder) (x : Var) {ρ ρ' : Finset Term} {A A' B B' : Term} :
        RestrParStep ρ ρ' → ParStep A A' → ParStep B B' →
        ParStep (bind b x ρ A B) (bind b x ρ' A' B')
    /-- Parallel $\beta$-contraction inside redex subterms. -/
    | beta (x : Var) (ρ : Finset Term) (A : Term) {B B' C C' : Term} :
        ParStep B B' → ParStep C C' →
        ParStep (app (bind .lam x ρ A B) C) (B'.subst x C')

  /-- Parallel $\beta$-reduction on finite-set restrictions. -/
  inductive RestrParStep : Finset Term → Finset Term → Prop
    /-- Empty restriction step. -/
    | empty : RestrParStep ∅ ∅
    /-- Elementwise parallel step under `insert`. -/
    | step {a a' : Term} {ρ ρ' : Finset Term} :
        ParStep a a' → RestrParStep ρ ρ' → RestrParStep (insert a ρ) (insert a' ρ')
end

/-- Multi-step parallel $\beta$-reduction on `Term`. -/
abbrev ParMulti : Term → Term → Prop := Relation.ReflTransGen ParStep

/-- Multi-step parallel $\beta$-reduction on finite-set restrictions. -/
abbrev RestrParMulti : Finset Term → Finset Term → Prop := Relation.ReflTransGen RestrParStep

@[simp]
lemma parStep_refl (M : Term) : ParStep M M := by
  classical
  induction M using recOn_strong with
  | hsort s => exact .sort s
  | hvar v => exact .var v
  | happ _ _ ihA ihB => exact .app ihA ihB
  | hbind b x ρ A B ihρ ihA ihB =>
    refine .bind b x ?_ ihA ihB
    have hmem : ∀ a ∈ ρ, ParStep a a := ihρ
    clear ihA ihB ihρ
    induction ρ using Finset.induction_on with
    | empty => exact .empty
    | @insert a s _ ihs =>
      exact .step (hmem a (Finset.mem_insert_self a s))
        (ihs fun c hc ↦ hmem c (Finset.mem_insert_of_mem hc))

@[simp]
lemma restrParStep_refl (ρ : Finset Term) : RestrParStep ρ ρ := by
  classical
  induction ρ using Finset.induction_on with
  | empty => exact .empty
  | @insert a s _ ih => exact .step (parStep_refl a) ih

lemma parStep_of_betaStep {M N : Term} (h : BetaStep M N) : ParStep M N := by
  classical
  induction h with
  | beta x ρ A B C => exact .beta x ρ A (parStep_refl B) (parStep_refl C)
  | appL B _ ih => exact .app ih (parStep_refl B)
  | appR A _ ih => exact .app (parStep_refl A) ih
  | @bindRestrErase b x ρ a a' A B ha _ ih =>
    have hins : insert a (ρ.erase a) = ρ := Finset.insert_erase ha
    conv_lhs => rw [← hins]
    exact .bind b x (.step ih (restrParStep_refl (ρ.erase a))) (parStep_refl A) (parStep_refl B)
  | bindType b x ρ B _ ih => exact .bind b x (restrParStep_refl ρ) ih (parStep_refl B)
  | bindBody b x ρ A _ ih => exact .bind b x (restrParStep_refl ρ) (parStep_refl A) ih

/-- Mutual recursion principle for `ParStep` and `RestrParStep`. -/
theorem parStep_and_restr_rec
    {motive₁ : Term → Term → Prop} {motive₂ : Finset Term → Finset Term → Prop}
    (hsort : ∀ s, motive₁ (sort s) (sort s))
    (hvar : ∀ v, motive₁ (var v) (var v))
    (happ : ∀ {A A' B B'}, ParStep A A' → ParStep B B' →
      motive₁ A A' → motive₁ B B' → motive₁ (app A B) (app A' B'))
    (hbind : ∀ {ρ ρ' A A' B B'} b x, RestrParStep ρ ρ' → ParStep A A' → ParStep B B' →
      motive₂ ρ ρ' → motive₁ A A' → motive₁ B B' →
      motive₁ (bind b x ρ A B) (bind b x ρ' A' B'))
    (hbeta : ∀ {B B' C C'} x ρ A, ParStep B B' → ParStep C C' →
      motive₁ B B' → motive₁ C C' → motive₁ (app (bind .lam x ρ A B) C) (B'.subst x C'))
    (hempty : motive₂ ∅ ∅)
    (hstep : ∀ {a a' ρ ρ'}, ParStep a a' → RestrParStep ρ ρ' →
      motive₁ a a' → motive₂ ρ ρ' → motive₂ (insert a ρ) (insert a' ρ')) :
    (∀ {M N}, ParStep M N → motive₁ M N) ∧ (∀ {ρ ρ'}, RestrParStep ρ ρ' → motive₂ ρ ρ') := by
  refine ⟨fun {M N} h ↦ ?_, fun {ρ ρ'} h ↦ ?_⟩
  · exact @ParStep.rec (fun a b _ ↦ motive₁ a b) (fun s s' _ ↦ motive₂ s s')
      hsort hvar happ (fun b x {_ _ _ _ _ _} hρ hA hB ↦ hbind b x hρ hA hB)
      (fun x ρ A {_ _ _ _} hB hC ↦ hbeta x ρ A hB hC) hempty hstep M N h
  · exact @RestrParStep.rec (fun a b _ ↦ motive₁ a b) (fun s s' _ ↦ motive₂ s s')
      hsort hvar happ (fun b x {_ _ _ _ _ _} hρ hA hB ↦ hbind b x hρ hA hB)
      (fun x ρ A {_ _ _ _} hB hC ↦ hbeta x ρ A hB hC) hempty hstep ρ ρ' h

private lemma parStep_and_restr_to_betaConv :
    (∀ {M N : Term}, ParStep M N → BetaConv M N) ∧
    (∀ {ρ ρ' : Finset Term}, RestrParStep ρ ρ' → RestrBetaConv ρ ρ') :=
  parStep_and_restr_rec
    (motive₁ := BetaConv) (motive₂ := RestrBetaConv)
    (fun _ ↦ .refl _) (fun _ ↦ .refl _)
    (fun _ _ ihA ihB ↦ betaConv_app ihA ihB)
    (fun b x _ _ _ ihρ ihA ihB ↦ betaConv_bind b x ihρ ihA ihB)
    (fun x ρ A _ _ ihB ihC ↦
      .trans _ _ _ (betaConv_app (betaConv_bindBody .lam x ρ A ihB) ihC)
        (.rel _ _ (.beta x ρ A _ _)))
    (.refl _) (fun _ _ iha ihρ ↦ restrBetaConv_insert iha ihρ)

lemma parStep_to_betaConv {M N : Term} (h : ParStep M N) : BetaConv M N :=
  parStep_and_restr_to_betaConv.1 h

lemma restrParStep_to_restrBetaConv {ρ ρ' : Finset Term} (h : RestrParStep ρ ρ') :
    RestrBetaConv ρ ρ' :=
  parStep_and_restr_to_betaConv.2 h

lemma parMulti_to_betaConv {M N : Term} (h : ParMulti M N) : BetaConv M N := by
  induction h with
  | refl => exact .refl _
  | tail _ hstep ih => exact .trans _ _ _ ih (parStep_to_betaConv hstep)

lemma parMulti_of_multiBeta {M N : Term} (h : MultiBeta M N) : ParMulti M N :=
  Relation.ReflTransGen.mono (fun _ _ hstep ↦ parStep_of_betaStep hstep) _ _ h

lemma parStep_perm (π : VarPerm) {M N : Term} (h : ParStep M N) :
    ParStep (M.perm π) (N.perm π) := by
  classical
  have hall := parStep_and_restr_rec
    (motive₁ := fun A B ↦ ParStep (A.perm π) (B.perm π))
    (motive₂ := fun ρ ρ' ↦ RestrParStep (ρ.image (perm π)) (ρ'.image (perm π)))
    (fun s ↦ by rw [perm_sort]; exact .sort s)
    (fun v ↦ by rw [perm_var]; exact .var (π.apply v))
    (fun _ _ ihA ihB ↦ by simp only [perm_app]; exact .app ihA ihB)
    (fun b x _ _ _ ihρ ihA ihB ↦ by simp only [perm_bind]; exact .bind b (π.apply x) ihρ ihA ihB)
    (fun x ρ A _ _ ihB ihC ↦ by
      simp only [perm_app, perm_bind, perm_subst]
      exact .beta (π.apply x) (ρ.image (perm π)) (A.perm π) ihB ihC)
    (by simp only [Finset.image_empty]; exact .empty)
    (fun _ _ iha ihρ ↦ by
      rw [Finset.image_insert, Finset.image_insert]
      exact .step iha ihρ)
  exact hall.1 h

lemma parStep_swapVar (u v : Var) {M N : Term} (h : ParStep M N) :
    ParStep (swapVar u v M) (swapVar u v N) := by
  rw [swapVar_def, swapVar_def]
  exact parStep_perm (VarPerm.swap u v) h

private lemma restrParStep_subst_of_forall {ρ ρ' : Finset Term} (h : RestrParStep ρ ρ')
    (x : Var) {N N' : Term}
    (hsub : ∀ a ∈ ρ, ∀ a', ParStep a a' → ParStep (a.subst x N) (a'.subst x N')) :
    RestrParStep (by classical exact ρ.image fun a ↦ a.subst x N)
      (by classical exact ρ'.image fun a ↦ a.subst x N') := by
  classical
  have hall := parStep_and_restr_rec
    (motive₁ := fun _ _ ↦ True)
    (motive₂ := fun s s' ↦
      (∀ a ∈ s, ∀ a', ParStep a a' → ParStep (a.subst x N) (a'.subst x N')) →
      RestrParStep (s.image fun a ↦ a.subst x N) (s'.image fun a ↦ a.subst x N'))
    (fun _ ↦ trivial) (fun _ ↦ trivial) (fun _ _ _ _ ↦ trivial)
    (fun _ _ _ _ _ _ _ _ ↦ trivial) (fun _ _ _ _ _ _ _ ↦ trivial)
    (fun _ ↦ by simp only [Finset.image_empty]; exact .empty)
    (fun ha _ _ ihρ hall' ↦ by
      rw [Finset.image_insert, Finset.image_insert]
      exact .step (hall' _ (Finset.mem_insert_self _ _) _ ha)
        (ihρ fun c hc ↦ hall' c (Finset.mem_insert_of_mem hc)))
  exact hall.2 h hsub

private lemma parStep_subst_aux : ∀ n : ℕ, ∀ M M' : Term, M.height ≤ n →
    ∀ (x : Var) {N N' : Term}, ParStep M M' → ParStep N N' →
    ParStep (M.subst x N) (M'.subst x N') := by
  classical
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro M M' hsz x N N' hM hN
    cases hM with
    | sort s => rw [subst_sort, subst_sort]; exact .sort s
    | var v =>
      rw [subst_var, subst_var]
      split_ifs
      · exact hN
      · exact .var v
    | @app A A' B B' hA hB =>
      have := height_app A B
      rw [subst_app, subst_app]
      exact .app (ih A.height (by omega) A A' (Nat.le_refl _) x hA hN)
        (ih B.height (by omega) B B' (Nat.le_refl _) x hB hN)
    | @bind b y ρ ρ' A A' B B' hρ hA hB =>
      obtain ⟨z, hzs, hz⟩ := exists_freshVar y.sort
        ({x, y} ∪ B.freeVars ∪ B'.freeVars ∪ N.freeVars ∪ N'.freeVars)
      have hzx : z ≠ x := fun hm ↦ hz (by simp [hm])
      have hzB : z ∉ B.freeVars := fun hm ↦ hz (by simp [hm])
      have hzB' : z ∉ B'.freeVars := fun hm ↦ hz (by simp [hm])
      have hzN : z ∉ N.freeVars := fun hm ↦ hz (by simp [hm])
      have hzN' : z ∉ N'.freeVars := fun hm ↦ hz (by simp [hm])
      rw [bind_alpha b y z hzs ρ A B (Or.inr hzB),
        bind_alpha b y z hzs ρ' A' B' (Or.inr hzB'),
        subst_bind b hzx hzN, subst_bind b hzx hzN']
      have hB_lt : (swapVar y z B).height < n := by
        rw [height_swapVar]
        exact lt_of_lt_of_le (height_bind_gt_body b y ρ A B) hsz
      refine .bind b z (restrParStep_subst_of_forall hρ x fun a ha a' hstep ↦
          ih a.height (lt_of_lt_of_le (height_bind_gt_mem ha) hsz)
            a a' (Nat.le_refl _) x hstep hN)
        (ih A.height (lt_of_lt_of_le (height_bind_gt_type b y ρ A B) hsz)
          A A' (Nat.le_refl _) x hA hN)
        (ih (swapVar y z B).height hB_lt _ _ (Nat.le_refl _) x (parStep_swapVar y z hB) hN)
    | @beta y ρ A B B' C C' hB hC =>
      obtain ⟨z, hzs, hz⟩ := exists_freshVar y.sort
        ({x, y} ∪ B.freeVars ∪ B'.freeVars ∪ N.freeVars ∪ N'.freeVars)
      have hzx : z ≠ x := fun hm ↦ hz (by simp [hm])
      have hzB : z ∉ B.freeVars := fun hm ↦ hz (by simp [hm])
      have hzB' : z ∉ B'.freeVars := fun hm ↦ hz (by simp [hm])
      have hzN : z ∉ N.freeVars := fun hm ↦ hz (by simp [hm])
      have hzN' : z ∉ N'.freeVars := fun hm ↦ hz (by simp [hm])
      rw [subst_app, bind_alpha .lam y z hzs ρ A B (Or.inr hzB), subst_bind .lam hzx hzN,
        ← subst_swapVar_fresh hzs B' C' hzB', subst_comm (swapVar y z B') C' N' hzx hzN']
      have ha := height_app (bind .lam y ρ A B) C
      have hb := height_bind_gt_body .lam y ρ A B
      have hB_lt : (swapVar y z B).height < n := by rw [height_swapVar]; omega
      exact .beta z (ρ.image fun a ↦ a.subst x N) (A.subst x N)
        (ih (swapVar y z B).height hB_lt _ _ (Nat.le_refl _) x (parStep_swapVar y z hB) hN)
        (ih C.height (by omega) C C' (Nat.le_refl _) x hC hN)

lemma parStep_subst {M M' N N' : Term} (x : Var) (hM : ParStep M M') (hN : ParStep N N') :
    ParStep (M.subst x N) (M'.subst x N') :=
  parStep_subst_aux M.height M M' (Nat.le_refl _) x hM hN

lemma parStep_sort_inv {s : CubeSort} {N : Term} (h : ParStep (sort s) N) :
    N = sort s := by
  have aux : ∀ M N : Term, ParStep M N → M = sort s → N = sort s := by
    intro M N h hM
    cases h with
    | sort _ => exact hM
    | var _ => exact absurd hM (sort_ne_var _ _).symm
    | app _ _ => exact absurd hM (sort_ne_app _ _ _).symm
    | bind _ _ _ _ _ => exact absurd hM (sort_ne_bind _ _ _ _ _ _).symm
    | beta _ _ _ _ _ => exact absurd hM (sort_ne_app _ _ _).symm
  exact aux (sort s) N h rfl

lemma parStep_var_inv {v : Var} {N : Term} (h : ParStep (var v) N) : N = var v := by
  have aux : ∀ M N : Term, ParStep M N → M = var v → N = var v := by
    intro M N h hM
    cases h with
    | sort _ => exact absurd hM (sort_ne_var _ _)
    | var _ => exact hM
    | app _ _ => exact absurd hM (var_ne_app _ _ _).symm
    | bind _ _ _ _ _ => exact absurd hM (var_ne_bind _ _ _ _ _ _).symm
    | beta _ _ _ _ _ => exact absurd hM (var_ne_app _ _ _).symm
  exact aux (var v) N h rfl

lemma parStep_bind_inv {b : Binder} {x : Var} {ρ : Finset Term} {A B N : Term}
    (h : ParStep (bind b x ρ A B) N) :
    ∃ x₀ ρ' A' B₀ B₀', bind b x ρ A B = bind b x₀ ρ A B₀ ∧ N = bind b x₀ ρ' A' B₀' ∧
      RestrParStep ρ ρ' ∧ ParStep A A' ∧ ParStep B₀ B₀' := by
  have aux : ∀ M N : Term, ParStep M N → M = bind b x ρ A B →
      ∃ x₀ ρ' A' B₀ B₀', bind b x ρ A B = bind b x₀ ρ A B₀ ∧ N = bind b x₀ ρ' A' B₀' ∧
        RestrParStep ρ ρ' ∧ ParStep A A' ∧ ParStep B₀ B₀' := by
    intro M N h hM
    cases h with
    | sort _ => exact absurd hM (sort_ne_bind _ _ _ _ _ _)
    | var _ => exact absurd hM (var_ne_bind _ _ _ _ _ _)
    | app _ _ => exact absurd hM (bind_ne_app _ _ _ _ _ _ _).symm
    | @bind b₀ x₀ ρ₀ ρ' A₀ A' B₀ B₀' hρ hA hB =>
      obtain ⟨rfl, _, rfl, rfl⟩ := bind_inj_head hM.symm
      exact ⟨x₀, ρ', A', B₀, B₀', hM.symm, rfl, hρ, hA, hB⟩
    | beta _ _ _ _ _ => exact absurd hM (bind_ne_app _ _ _ _ _ _ _).symm
  exact aux (bind b x ρ A B) N h rfl

lemma parStep_app_inv {A B N : Term} (h : ParStep (app A B) N) :
    (∃ A' B', N = app A' B' ∧ ParStep A A' ∧ ParStep B B') ∨
    (∃ x ρ C D D' B', A = bind .lam x ρ C D ∧ N = D'.subst x B' ∧
      ParStep D D' ∧ ParStep B B') := by
  have aux : ∀ M N : Term, ParStep M N → M = app A B →
      (∃ A' B', N = app A' B' ∧ ParStep A A' ∧ ParStep B B') ∨
      (∃ x ρ C D D' B', A = bind .lam x ρ C D ∧ N = D'.subst x B' ∧
        ParStep D D' ∧ ParStep B B') := by
    intro M N h hM
    cases h with
    | sort _ => exact absurd hM (sort_ne_app _ _ _)
    | var _ => exact absurd hM (var_ne_app _ _ _)
    | bind _ _ _ _ _ => exact absurd hM (bind_ne_app _ _ _ _ _ _ _)
    | app hA hB =>
      obtain ⟨rfl, rfl⟩ := app_inj.mp hM
      exact Or.inl ⟨_, _, rfl, hA, hB⟩
    | beta x ρ C hD hB =>
      obtain ⟨hAeq, rfl⟩ := app_inj.mp hM
      exact Or.inr ⟨x, ρ, C, _, _, _, hAeq.symm, rfl, hD, hB⟩
  exact aux (app A B) N h rfl

private lemma freeVars_parStep_subset {M N : Term} (h : ParStep M N) :
    N.freeVars ⊆ M.freeVars := by
  classical
  have hall := parStep_and_restr_rec
    (motive₁ := fun A B ↦ B.freeVars ⊆ A.freeVars)
    (motive₂ := fun ρ ρ' ↦ ∀ b ∈ ρ', ∃ a ∈ ρ, b.freeVars ⊆ a.freeVars)
    (fun _ ↦ Finset.Subset.rfl) (fun _ ↦ Finset.Subset.rfl)
    (fun _ _ ihA ihB u hu ↦ by
      simp only [freeVars_app, Finset.mem_union] at hu ⊢
      exact hu.elim (fun hA ↦ Or.inl (ihA hA)) (fun hB ↦ Or.inr (ihB hB)))
    (fun _ _ _ _ _ ihρ ihA ihB u hu ↦ by
      rw [mem_freeVars_bind_iff] at hu ⊢
      rcases hu with ⟨b', hb', hub'⟩ | huA | ⟨huB, hux⟩
      · obtain ⟨a, ha, hsub⟩ := ihρ b' hb'
        exact Or.inl ⟨a, ha, hsub hub'⟩
      · exact Or.inr (Or.inl (ihA huA))
      · exact Or.inr (Or.inr ⟨ihB huB, hux⟩))
    (fun x _ _ _ _ ihB ihC u hu ↦ by
      have hsub := freeVars_subst_subset _ x _ hu
      simp only [Finset.mem_union, Finset.mem_erase] at hsub
      simp only [freeVars_app, Finset.mem_union, mem_freeVars_bind_iff]
      rcases hsub with ⟨hux, huB'⟩ | huC'
      · exact Or.inl (Or.inr (Or.inr ⟨ihB huB', hux⟩))
      · exact Or.inr (ihC huC'))
    (fun _ hm ↦ by cases hm)
    (fun _ _ iha ihρ b hb ↦ by
      rcases Finset.mem_insert.mp hb with rfl | hb'
      · exact ⟨_, Finset.mem_insert_self _ _, iha⟩
      · obtain ⟨a, ha, hsub⟩ := ihρ b hb'
        exact ⟨a, Finset.mem_insert_of_mem ha, hsub⟩)
  exact hall.1 h

private lemma parStep_bind_inv_same {b : Binder} {x : Var} {ρ : Finset Term} {A B N : Term}
    (h : ParStep (bind b x ρ A B) N) :
    ∃ ρ' A' B', N = bind b x ρ' A' B' ∧ RestrParStep ρ ρ' ∧ ParStep A A' ∧ ParStep B B' := by
  classical
  obtain ⟨x₀, ρ', A', B₀, B₀', heq, rfl, hρ, hA, hB⟩ := parStep_bind_inv h
  obtain ⟨_, hxs, _, _⟩ := bind_inj_head heq
  by_cases hxx : x = x₀
  · subst hxx
    obtain ⟨_, _, rfl⟩ := bind_inj_same.mp heq
    exact ⟨ρ', A', B₀', rfl, hρ, hA, hB⟩
  · obtain ⟨z, hzs, hz⟩ :=
      exists_freshVar x.sort ({x, x₀} ∪ B.freeVars ∪ B₀.freeVars ∪ B₀'.freeVars)
    have hzx : z ≠ x := fun hm ↦ hz (by simp [hm])
    have hzB : z ∉ B.freeVars := fun hm ↦ hz (by simp [hm])
    have hzB₀ : z ∉ B₀.freeVars := fun hm ↦ hz (by simp [hm])
    have hzB₀' : z ∉ B₀'.freeVars := fun hm ↦ hz (by simp [hm])
    have hsw : swapVar x z B = swapVar x₀ z B₀ :=
      bind_inj_of_fresh heq hzs (Or.inr hzB) (Or.inr hzB₀)
    have hxB₀ : x ∉ B₀.freeVars := by
      intro hxmem
      have hmem : x ∈ (swapVar x₀ z B₀).freeVars := by
        rw [mem_freeVars_swapVar_iff, VarPerm.swap_apply_of_ne hxx hzx.symm]
        exact hxmem
      rw [← hsw, mem_freeVars_swapVar_iff, VarPerm.swap_apply_left hzs.symm] at hmem
      exact hzB hmem
    have hxB₀' : x ∉ B₀'.freeVars := fun hm ↦ hxB₀ (freeVars_parStep_subset hB hm)
    let B' := swapVar x z (swapVar x₀ z B₀')
    have hzB' : z ∉ B'.freeVars := by
      intro hzmem
      simp only [B', mem_freeVars_swapVar_iff] at hzmem
      rw [VarPerm.swap_apply_right hzs.symm, VarPerm.swap_apply_of_ne hxx hzx.symm] at hzmem
      exact hxB₀' hzmem
    have hstepB : ParStep B B' := by
      have hs1 := parStep_swapVar x₀ z hB
      rw [← hsw] at hs1
      simpa [B'] using parStep_swapVar x z hs1
    refine ⟨ρ', A', B', ?_, hρ, hA, hstepB⟩
    rw [bind_alpha b x₀ z (hzs.trans hxs) ρ' A' B₀' (Or.inr hzB₀'),
      bind_alpha b x z hzs ρ' A' B' (Or.inr hzB')]
    simp [B']

private lemma restrParStep_complete_dev {ρ ρ₀ ρ' : Finset Term} (dev : Term → Term)
    (hsub : ρ ⊆ ρ₀)
    (hdev : ∀ {a : Term}, a ∈ ρ₀ → ∀ {a' : Term}, ParStep a a' → ParStep a' (dev a))
    (h : RestrParStep ρ ρ') : RestrParStep ρ' (by classical exact ρ.image dev) := by
  classical
  have hall := parStep_and_restr_rec
    (motive₁ := fun _ _ ↦ True)
    (motive₂ := fun s s' ↦ s ⊆ ρ₀ → RestrParStep s' (s.image dev))
    (fun _ ↦ trivial) (fun _ ↦ trivial) (fun _ _ _ _ ↦ trivial)
    (fun _ _ _ _ _ _ _ _ ↦ trivial) (fun _ _ _ _ _ _ _ ↦ trivial)
    (fun _ ↦ by simp only [Finset.image_empty]; exact .empty)
    (fun ha _ _ ih hs ↦ by
      rw [Finset.image_insert]
      exact .step (hdev (hs (Finset.mem_insert_self _ _)) ha)
        (ih fun c hc ↦ hs (Finset.mem_insert_of_mem hc)))
  exact hall.2 h hsub

private lemma exists_complete_dev_parStep : ∀ n : ℕ, ∀ M : Term, M.height ≤ n →
    ∃ Mstar : Term, ∀ N : Term, ParStep M N → ParStep N Mstar := by
  classical
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro M hsz
    induction M using Term.recOn_strong with
    | hsort s =>
      refine ⟨sort s, fun N h ↦ ?_⟩
      rw [parStep_sort_inv h]
      exact .sort s
    | hvar v =>
      refine ⟨var v, fun N h ↦ ?_⟩
      rw [parStep_var_inv h]
      exact .var v
    | hbind b x ρ A B _ _ _ =>
      let dev (a : Term) : Term :=
        if ha : a ∈ ρ then
          Classical.choose (ih a.height (lt_of_lt_of_le (height_bind_gt_mem ha) hsz)
            a (Nat.le_refl _))
        else a
      have hdev : ∀ {a : Term}, a ∈ ρ → ∀ {a' : Term}, ParStep a a' → ParStep a' (dev a) := by
        intro a ha a' hstep
        simp only [dev, ha, ↓reduceDIte]
        exact Classical.choose_spec
          (ih a.height (lt_of_lt_of_le (height_bind_gt_mem ha) hsz) a (Nat.le_refl _)) a' hstep
      let ρstar : Finset Term := ρ.image dev
      obtain ⟨Astar, hAstar⟩ :=
        ih A.height (lt_of_lt_of_le (height_bind_gt_type b x ρ A B) hsz) A (Nat.le_refl _)
      obtain ⟨Bstar, hBstar⟩ :=
        ih B.height (lt_of_lt_of_le (height_bind_gt_body b x ρ A B) hsz) B (Nat.le_refl _)
      refine ⟨bind b x ρstar Astar Bstar, fun N h ↦ ?_⟩
      obtain ⟨ρ', A', B', rfl, hρ, hA, hB⟩ := parStep_bind_inv_same h
      exact .bind b x (restrParStep_complete_dev dev Finset.Subset.rfl hdev hρ)
        (hAstar A' hA) (hBstar B' hB)
    | happ A B _ _ =>
      have hltB : B.height < n := by
        have := height_app A B
        omega
      obtain ⟨Bstar, hBstar⟩ := ih B.height hltB B (Nat.le_refl _)
      by_cases hlam : ∃ x ρ C D, A = bind .lam x ρ C D
      · rcases hlam with ⟨x, ρ, C, D, rfl⟩
        have hltD : D.height < n := by
          have ha := height_app (bind .lam x ρ C D) B
          have hb := height_bind_gt_body .lam x ρ C D
          omega
        obtain ⟨Dstar, hDstar⟩ := ih D.height hltD D (Nat.le_refl _)
        refine ⟨Dstar.subst x Bstar, fun N h ↦ ?_⟩
        rcases parStep_app_inv h with
          ⟨A', B', rfl, hA, hB⟩ | ⟨x₀, ρ₀, C₀, D₀, D₀', B', heq, rfl, hD, hB⟩
        · obtain ⟨ρ', C', D', rfl, _, _, hD⟩ := parStep_bind_inv_same hA
          exact .beta x ρ' C' (hDstar D' hD) (hBstar B' hB)
        · obtain ⟨_, hxs, _, _⟩ := bind_inj_head heq
          obtain ⟨z, hzs, hz⟩ := exists_freshVar x.sort
            ({x, x₀} ∪ D.freeVars ∪ D₀.freeVars ∪ D₀'.freeVars ∪ Dstar.freeVars)
          have hzD : z ∉ D.freeVars := fun hm ↦ hz (by simp [hm])
          have hzD₀ : z ∉ D₀.freeVars := fun hm ↦ hz (by simp [hm])
          have hzD₀' : z ∉ D₀'.freeVars := fun hm ↦ hz (by simp [hm])
          have hzDs : z ∉ Dstar.freeVars := fun hm ↦ hz (by simp [hm])
          have hDeq : swapVar x z D = swapVar x₀ z D₀ :=
            bind_inj_of_fresh heq hzs (Or.inr hzD) (Or.inr hzD₀)
          have hD' : ParStep D (swapVar x z (swapVar x₀ z D₀')) := by
            have hs1 := parStep_swapVar x₀ z hD
            rw [← hDeq] at hs1
            simpa using parStep_swapVar x z hs1
          have hDto : ParStep (swapVar x₀ z D₀') (swapVar x z Dstar) := by
            simpa using parStep_swapVar x z (hDstar _ hD')
          rw [← subst_swapVar_fresh (hzs.trans hxs) D₀' B' hzD₀',
            ← subst_swapVar_fresh hzs Dstar Bstar hzDs]
          exact parStep_subst z hDto (hBstar B' hB)
      · have hltA : A.height < n := by
          have := height_app A B
          omega
        obtain ⟨Astar, hAstar⟩ := ih A.height hltA A (Nat.le_refl _)
        refine ⟨app Astar Bstar, fun N h ↦ ?_⟩
        rcases parStep_app_inv h with
          ⟨A', B', rfl, hA, hB⟩ | ⟨x, ρ, C, D, _, _, heq, _⟩
        · exact .app (hAstar _ hA) (hBstar _ hB)
        · exact absurd ⟨x, ρ, C, D, heq⟩ hlam

/-- Diamond property for parallel $\beta$-reduction on `Term`. -/
theorem diamond_parStep {M N₁ N₂ : Term} (h₁ : ParStep M N₁) (h₂ : ParStep M N₂) :
    ∃ M' : Term, ParStep N₁ M' ∧ ParStep N₂ M' := by
  obtain ⟨Mstar, hMstar⟩ := exists_complete_dev_parStep M.height M (Nat.le_refl _)
  exact ⟨Mstar, hMstar N₁ h₁, hMstar N₂ h₂⟩

/-- Confluence for parallel $\beta$-reduction `ParStep` on `Term`. -/
theorem confluent_parStep : Relation.IsConfluent ParStep := by
  refine Relation.strip_lemma ?_
  intro a b c hab hac
  induction hac using Relation.ReflTransGen.head_induction_on generalizing b with
  | refl => exact ⟨b, .refl, .single hab⟩
  | head haa₁ _ ih =>
    obtain ⟨d, hbd, ha₁d⟩ := diamond_parStep hab haa₁
    obtain ⟨e, hde, hce⟩ := ih d ha₁d
    exact ⟨e, Relation.ReflTransGen.head hbd hde, hce⟩

/-- Equivalence of $\beta$-conversion with the equivalence closure of `ParStep`. -/
theorem betaConv_iff_eqvGen_parStep {A B : Term} :
    BetaConv A B ↔ Relation.EqvGen ParStep A B := by
  refine ⟨Relation.EqvGen.mono (fun _ _ hr ↦ parStep_of_betaStep hr) _ _, fun h ↦ ?_⟩
  induction h with
  | rel _ _ hr => exact parStep_to_betaConv hr
  | refl _ => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact .trans _ _ _ ih₁ ih₂

/-- Church–Rosser characterization of $\beta$-conversion via `ParMulti`-joinability. -/
theorem betaConv_iff_joinable_parStep {A B : Term} :
    BetaConv A B ↔ Relation.Join ParMulti A B :=
  betaConv_iff_eqvGen_parStep.trans
    (Relation.IsConfluent.joinable_iff_eqvGen confluent_parStep).symm

lemma parMulti_subst {M M' N N' : Term} (x : Var) (hM : ParMulti M M') (hN : ParMulti N N') :
    ParMulti (M.subst x N) (M'.subst x N') :=
  (hM.lift (fun t : Term ↦ t.subst x N) (fun _ _ h ↦ parStep_subst x h (parStep_refl N))).trans
    (hN.lift (fun t : Term ↦ M'.subst x t) (fun _ _ h ↦ parStep_subst x (parStep_refl M') h))

lemma betaConv_subst {M M' N N' : Term} (x : Var) (hM : BetaConv M M') (hN : BetaConv N N') :
    BetaConv (M.subst x N) (M'.subst x N') := by
  obtain ⟨K, hMK, hM'K⟩ := betaConv_iff_joinable_parStep.mp hM
  obtain ⟨L, hNL, hN'L⟩ := betaConv_iff_joinable_parStep.mp hN
  exact betaConv_iff_joinable_parStep.mpr
    ⟨K.subst x L, parMulti_subst x hMK hNL, parMulti_subst x hM'K hN'L⟩

lemma betaConv_subst_left {M M' : Term} (x : Var) (N : Term) (h : BetaConv M M') :
    BetaConv (M.subst x N) (M'.subst x N) :=
  betaConv_subst x h (.refl N)

lemma betaConv_subst_right (M : Term) (x : Var) {N N' : Term} (h : BetaConv N N') :
    BetaConv (M.subst x N) (M.subst x N') :=
  betaConv_subst x (.refl M) h

lemma parMulti_sort_inv {s : CubeSort} {N : Term} (h : ParMulti (sort s) N) : N = sort s := by
  induction h with
  | refl => rfl
  | tail _ hstep ih =>
    subst ih
    exact parStep_sort_inv hstep

lemma parMulti_swapVar (u v : Var) {A B : Term} (h : ParMulti A B) :
    ParMulti (swapVar u v A) (swapVar u v B) :=
  h.lift (swapVar u v) (fun _ _ hstep ↦ parStep_swapVar u v hstep)

lemma restrParStep_betaConv_mem {ρ₁ ρ₂ : Finset Term} (h : RestrParStep ρ₁ ρ₂) :
    (∀ a ∈ ρ₁, ∃ b ∈ ρ₂, BetaConv a b) ∧ (∀ b ∈ ρ₂, ∃ a ∈ ρ₁, BetaConv b a) := by
  classical
  have hall := parStep_and_restr_rec
    (motive₁ := fun _ _ ↦ True)
    (motive₂ := fun s₁ s₂ ↦
      (∀ a ∈ s₁, ∃ b ∈ s₂, BetaConv a b) ∧ (∀ b ∈ s₂, ∃ a ∈ s₁, BetaConv b a))
    (fun _ ↦ trivial) (fun _ ↦ trivial) (fun _ _ _ _ ↦ trivial)
    (fun _ _ _ _ _ _ _ _ ↦ trivial) (fun _ _ _ _ _ _ _ ↦ trivial)
    ⟨fun _ hm ↦ absurd hm (Finset.notMem_empty _), fun _ hm ↦ absurd hm (Finset.notMem_empty _)⟩
    (fun {u u' s₁ s₂} hu _ _ ih ↦ by
      have hconv : BetaConv u u' := parStep_to_betaConv hu
      refine ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
      · rcases Finset.mem_insert.mp ha with rfl | ha'
        · exact ⟨u', Finset.mem_insert_self u' s₂, hconv⟩
        · obtain ⟨b, hb, hab⟩ := ih.1 a ha'
          exact ⟨b, Finset.mem_insert_of_mem hb, hab⟩
      · rcases Finset.mem_insert.mp hb with rfl | hb'
        · exact ⟨u, Finset.mem_insert_self u s₁, .symm _ _ hconv⟩
        · obtain ⟨a, ha, hba⟩ := ih.2 b hb'
          exact ⟨a, Finset.mem_insert_of_mem ha, hba⟩)
  exact hall.2 h

lemma restrParMulti_betaConv_mem {ρ₁ ρ₂ : Finset Term} (h : RestrParMulti ρ₁ ρ₂) :
    (∀ a ∈ ρ₁, ∃ b ∈ ρ₂, BetaConv a b) ∧ (∀ b ∈ ρ₂, ∃ a ∈ ρ₁, BetaConv b a) := by
  induction h with
  | refl => exact ⟨fun a ha ↦ ⟨a, ha, .refl a⟩, fun b hb ↦ ⟨b, hb, .refl b⟩⟩
  | tail _ hstep ih =>
    obtain ⟨hf, hb⟩ := restrParStep_betaConv_mem hstep
    refine ⟨fun a ha ↦ ?_, fun c hc ↦ ?_⟩
    · obtain ⟨b, hb', hab⟩ := ih.1 a ha
      obtain ⟨c, hc', hbc⟩ := hf b hb'
      exact ⟨c, hc', .trans _ _ _ hab hbc⟩
    · obtain ⟨b, hb', hcb⟩ := hb c hc
      obtain ⟨a, ha', hba⟩ := ih.2 b hb'
      exact ⟨a, ha', .trans _ _ _ hcb hba⟩

lemma restrParStep_nonempty_iff {ρ₁ ρ₂ : Finset Term} (h : RestrParStep ρ₁ ρ₂) :
    ρ₁.Nonempty ↔ ρ₂.Nonempty := by
  obtain ⟨hf, hb⟩ := restrParStep_betaConv_mem h
  exact ⟨fun ⟨a, ha⟩ ↦ let ⟨b, hb', _⟩ := hf a ha; ⟨b, hb'⟩,
    fun ⟨b, hb'⟩ ↦ let ⟨a, ha, _⟩ := hb b hb'; ⟨a, ha⟩⟩

lemma restrParMulti_nonempty_iff {ρ₁ ρ₂ : Finset Term} (h : RestrParMulti ρ₁ ρ₂) :
    ρ₁.Nonempty ↔ ρ₂.Nonempty := by
  obtain ⟨hf, hb⟩ := restrParMulti_betaConv_mem h
  exact ⟨fun ⟨a, ha⟩ ↦ let ⟨b, hb', _⟩ := hf a ha; ⟨b, hb'⟩,
    fun ⟨b, hb'⟩ ↦ let ⟨a, ha, _⟩ := hb b hb'; ⟨a, ha⟩⟩

lemma parMulti_bind_inv {b : Binder} {x : Var} {ρ : Finset Term} {A B N : Term}
    (h : ParMulti (bind b x ρ A B) N) :
    ∃ ρ' A' B', N = bind b x ρ' A' B' ∧
      RestrParMulti ρ ρ' ∧ ParMulti A A' ∧ ParMulti B B' := by
  induction h with
  | refl => exact ⟨ρ, A, B, rfl, .refl, .refl, .refl⟩
  | tail _ hstep ih =>
    obtain ⟨ρ', A', B', rfl, hρ, hA, hB⟩ := ih
    obtain ⟨ρ'', A'', B'', rfl, hρs, hAs, hBs⟩ := parStep_bind_inv_same hstep
    exact ⟨ρ'', A'', B'', rfl, hρ.tail hρs, hA.tail hAs, hB.tail hBs⟩

private lemma parStep_and_restr_eq_self_of_isNormalForm :
    (∀ {A B : Term}, ParStep A B → Relation.IsNormalForm BetaStep A → B = A) ∧
    (∀ {ρ ρ' : Finset Term}, RestrParStep ρ ρ' →
      (∀ a ∈ ρ, Relation.IsNormalForm BetaStep a) → ρ' = ρ) := by
  classical
  exact parStep_and_restr_rec
    (motive₁ := fun A B ↦ Relation.IsNormalForm BetaStep A → B = A)
    (motive₂ := fun ρ ρ' ↦ (∀ a ∈ ρ, Relation.IsNormalForm BetaStep a) → ρ' = ρ)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun {A _ B _} _ _ ihA ihB hnf ↦ by
      rw [ihA (fun A' h ↦ hnf _ (.appL B h)), ihB (fun B' h ↦ hnf _ (.appR A h))])
    (fun {ρ _ A _ B _} b x _ _ _ ihρ ihA ihB hnf ↦ by
      rw [ihρ (fun a ha a' h ↦ hnf _ (.bindRestrErase b x A B ha h)),
        ihA (fun A' h ↦ hnf _ (.bindType b x ρ B h)),
        ihB (fun B' h ↦ hnf _ (.bindBody b x ρ A h))])
    (fun x ρ A _ _ _ _ hnf ↦ absurd (.beta x ρ A _ _) (hnf _))
    (fun _ ↦ rfl)
    (fun {a _ ρ _} _ _ iha ihρ hnf ↦ by
      rw [iha (hnf a (Finset.mem_insert_self a ρ)),
        ihρ (fun c hc ↦ hnf c (Finset.mem_insert_of_mem hc))])

lemma parStep_eq_self_of_isNormalForm {A B : Term}
    (hA : Relation.IsNormalForm BetaStep A) (h : ParStep A B) : B = A :=
  parStep_and_restr_eq_self_of_isNormalForm.1 h hA

lemma restrParStep_eq_self_of_forall_isNormalForm {ρ ρ' : Finset Term}
    (hρ : ∀ a ∈ ρ, Relation.IsNormalForm BetaStep a) (h : RestrParStep ρ ρ') : ρ' = ρ :=
  parStep_and_restr_eq_self_of_isNormalForm.2 h hρ

lemma parMulti_eq_self_of_isNormalForm {A B : Term}
    (hA : Relation.IsNormalForm BetaStep A) (h : ParMulti A B) : B = A := by
  induction h with
  | refl => rfl
  | tail _ hstep ih =>
    subst ih
    exact parStep_eq_self_of_isNormalForm hA hstep

/-- Distinct `BetaStep` normal forms are not $\beta$-convertible. -/
theorem not_betaConv_of_isNormalForm_ne {A B : Term}
    (hA : Relation.IsNormalForm BetaStep A) (hB : Relation.IsNormalForm BetaStep B)
    (hne : A ≠ B) : ¬ BetaConv A B := by
  intro hconv
  obtain ⟨C, hAC, hBC⟩ := betaConv_iff_joinable_parStep.mp hconv
  exact hne ((parMulti_eq_self_of_isNormalForm hA hAC).symm.trans
    (parMulti_eq_self_of_isNormalForm hB hBC))

/-- Uniqueness of `BetaStep` normal forms on `Term`. -/
theorem normalForm_unique {A B C : Term}
    (hB : Relation.HasNormalForm BetaStep A B) (hC : Relation.HasNormalForm BetaStep A C) :
    B = C := by
  by_contra hne
  have hconv : BetaConv B C :=
    .trans B A C (.symm A B (Relation.EqvGen.reflTransGen_le_eqvGen BetaStep A B hB.1))
      (Relation.EqvGen.reflTransGen_le_eqvGen BetaStep A C hC.1)
  exact not_betaConv_of_isNormalForm_ne hB.2 hC.2 hne hconv

private lemma not_betaStep_sort (s : CubeSort) (C : Term) : ¬ BetaStep (sort s) C := by
  intro h
  have aux : ∀ M N : Term, BetaStep M N → M = sort s → False := by
    intro M N h hM
    cases h with
    | beta _ _ _ _ _ | appL _ _ | appR _ _ => exact absurd hM.symm (sort_ne_app _ _ _)
    | bindRestrErase _ _ _ _ _ _ | bindType _ _ _ _ _ | bindBody _ _ _ _ _ =>
      exact absurd hM.symm (sort_ne_bind _ _ _ _ _ _)
  exact aux (sort s) C h rfl

/-- Uniqueness of `RestrBetaStep` normal forms on finite-set restrictions. -/
theorem normalForm_unique_restr {ρ ρ₁ ρ₂ : Finset Term}
    (h₁ : Relation.HasNormalForm RestrBetaStep ρ ρ₁)
    (h₂ : Relation.HasNormalForm RestrBetaStep ρ ρ₂) : ρ₁ = ρ₂ := by
  let wrap (s : Finset Term) : Term := bind .lam (.star 0) s (sort .star) (sort .star)
  have hwrap_nf : ∀ {s : Finset Term},
      Relation.IsNormalForm RestrBetaStep s → Relation.IsNormalForm BetaStep (wrap s) := by
    intro s hs N hstep
    have aux : ∀ M N : Term, BetaStep M N → M = wrap s → False := by
      intro M N hstep hM
      cases hstep with
      | beta _ _ _ _ _ | appL _ _ | appR _ _ =>
        exact absurd hM.symm (bind_ne_app _ _ _ _ _ _ _)
      | @bindRestrErase b₀ x₀ ρ₀ a a' A₀ B₀ ha hst =>
        obtain ⟨rfl, _, rfl, rfl⟩ := bind_inj_head hM.symm
        exact hs _ (.eraseInsert ha hst)
      | @bindType b₀ x₀ ρ₀ A₀ A' B₀ hA =>
        obtain ⟨rfl, _, rfl, rfl⟩ := bind_inj_head hM.symm
        exact not_betaStep_sort .star A' hA
      | @bindBody b₀ x₀ ρ₀ A₀ B₀ B' hB =>
        obtain ⟨rfl, hxs, rfl, rfl⟩ := bind_inj_head hM.symm
        have hB₀ : B₀ = sort .star := by
          have hsw := bind_alpha .lam (.star 0) x₀ hxs.symm s (sort .star) (sort .star)
            (Or.inr (by simp))
          simp only [swapVar_sort] at hsw
          exact (bind_inj_same.mp (hM.trans hsw)).2.2
        subst hB₀
        exact not_betaStep_sort .star B' hB
    exact aux (wrap s) N hstep rfl
  have hw₁ : Relation.HasNormalForm BetaStep (wrap ρ) (wrap ρ₁) :=
    ⟨multiBeta_bindRestr .lam (.star 0) _ _ h₁.1, hwrap_nf h₁.2⟩
  have hw₂ : Relation.HasNormalForm BetaStep (wrap ρ) (wrap ρ₂) :=
    ⟨multiBeta_bindRestr .lam (.star 0) _ _ h₂.1, hwrap_nf h₂.2⟩
  exact (bind_inj_head (normalForm_unique hw₁ hw₂)).2.2.1

end Term

end

end Papers.arxiv_2405_00440
