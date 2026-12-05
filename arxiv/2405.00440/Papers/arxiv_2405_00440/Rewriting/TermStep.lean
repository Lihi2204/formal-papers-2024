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

public import Papers.arxiv_2405_00440.Substitution.Term
public import Mathlib.Data.Finset.Card

import Mathlib.Data.Nat.Notation

/-!
# One-Step and Multi-Step $\beta$-Reduction on `Term`

This module defines the $\alpha$-invariant structural height `Term.height`, compatible one-step
$\beta$-reduction `Term.BetaStep` ($\to_\beta$) and finite-set restriction reduction
`Term.RestrBetaStep`, together with their reflexive-transitive closures (`MultiBeta`,
`RestrMultiBeta`), equivalence closures (`BetaConv`, `RestrBetaConv`), permutation equivariance,
and congruence laws.

## Main declarations

- `Papers.arxiv_2405_00440.Term.height`: $\alpha$-invariant structural height on `Term`.
- `Papers.arxiv_2405_00440.Term.BetaStep`,
  `Papers.arxiv_2405_00440.Term.RestrBetaStep`: one-step $\beta$-reduction on `Term` and
  `Finset Term` restrictions.
- `Papers.arxiv_2405_00440.Term.MultiBeta`, `Papers.arxiv_2405_00440.Term.BetaConv`,
  `Papers.arxiv_2405_00440.Term.RestrMultiBeta`,
  `Papers.arxiv_2405_00440.Term.RestrBetaConv`: multi-step and conversion closures.

## Source correspondence

Corresponds to `main.tex` (`\label{def:rewriting}` on `Term` and
`Restriction`).
-/

namespace Papers.arxiv_2405_00440

public section

namespace Term

mutual
  private def rawHeight : RawTerm → ℕ
    | .sort _ => 1
    | .var _ => 1
    | .app A B => 1 + max (rawHeight A) (rawHeight B)
    | .bind _ _ ρ A B => 1 + max (rawHeightList ρ) (max (rawHeight A) (rawHeight B))

  private def rawHeightList : List RawTerm → ℕ
    | [] => 0
    | a :: as => max (rawHeight a) (rawHeightList as)
end

private lemma rawHeight_le_rawHeightList {a : RawTerm} {ρ : List RawTerm} (ha : a ∈ ρ) :
    rawHeight a ≤ rawHeightList ρ := by
  induction ρ with
  | nil => cases ha
  | cons b bs ih =>
    simp only [List.mem_cons] at ha
    simp only [rawHeightList]
    rcases ha with rfl | hmem
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih hmem) (Nat.le_max_right _ _)

private lemma rawHeightList_le_of_forall_le {ρ₁ ρ₂ : List RawTerm}
    (h : ∀ a ∈ ρ₁, ∃ b ∈ ρ₂, rawHeight a = rawHeight b) :
    rawHeightList ρ₁ ≤ rawHeightList ρ₂ := by
  induction ρ₁ with
  | nil => simp [rawHeightList]
  | cons a as ih =>
    rcases h a List.mem_cons_self with ⟨b, hb, hab⟩
    have h1 : rawHeight a ≤ rawHeightList ρ₂ := hab ▸ rawHeight_le_rawHeightList hb
    have h2 : rawHeightList as ≤ rawHeightList ρ₂ :=
      ih fun c hc ↦ h c (List.mem_cons_of_mem _ hc)
    simp only [rawHeightList]
    exact Nat.max_le.mpr ⟨h1, h2⟩

private lemma rawHeight_perm (π : VarPerm) (r : RawTerm) :
    rawHeight (r.perm π) = rawHeight r := by
  induction r using RawTerm.recOn_strong with
  | hsort _ | hvar _ => simp [rawHeight]
  | happ A B ihA ihB => simp [RawTerm.perm_app, rawHeight, ihA, ihB]
  | hbind b x ρ A B ihρ ihA ihB =>
    simp only [RawTerm.perm_bind, rawHeight, ihA, ihB]
    have hl : rawHeightList (ρ.map (RawTerm.perm π)) = rawHeightList ρ := by
      induction ρ with
      | nil => rfl
      | cons a as ihas =>
        simp only [List.map_cons, rawHeightList]
        rw [ihρ a List.mem_cons_self, ihas fun c hc ↦ ihρ c (List.mem_cons_of_mem _ hc)]
    rw [hl]

private lemma alphaEq_rawHeight_aux : ∀ n : ℕ, ∀ M N : RawTerm, M.size ≤ n →
    AlphaEq M N → rawHeight M = rawHeight N := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro M N hsz h
    cases h with
    | sort _ | var _ => rfl
    | @app A₁ A₂ B₁ B₂ hA hB =>
      simp only [RawTerm.size_app] at hsz
      simp only [rawHeight]
      rw [ih A₁.size (by omega) A₁ A₂ (Nat.le_refl _) hA,
        ih B₁.size (by omega) B₁ B₂ (Nat.le_refl _) hB]
    | @bind b x₁ x₂ ρ₁ ρ₂ A₁ A₂ B₁ B₂ L _ hρ₁ hρ₂ hA hB =>
      simp only [RawTerm.size_bind] at hsz
      have hAeq := ih A₁.size (by omega) A₁ A₂ (Nat.le_refl _) hA
      obtain ⟨z, hz⟩ := exists_fresh_nat L
      have hBeq := ih (RawTerm.swapVar x₁ (Var.mk x₁.sort z) B₁).size
        (by simp; omega) _ _ (Nat.le_refl _) (hB z hz)
      simp only [RawTerm.swapVar_def, rawHeight_perm] at hBeq
      have hρ_eq : rawHeightList ρ₁ = rawHeightList ρ₂ := by
        apply Nat.le_antisymm
        · refine rawHeightList_le_of_forall_le fun a ha ↦ ?_
          rcases alphaEqSub_iff.mp hρ₁ a ha with ⟨c, hc, hac⟩
          have hlt : a.size < n :=
            lt_of_le_of_lt (RawTerm.size_le_sizeList_of_mem ha) (by omega)
          exact ⟨c, hc, ih a.size hlt a c (Nat.le_refl _) hac⟩
        · refine rawHeightList_le_of_forall_le fun c hc ↦ ?_
          rcases alphaEqSub_iff.mp hρ₂ c hc with ⟨a, ha, hca⟩
          have hlt : a.size < n :=
            lt_of_le_of_lt (RawTerm.size_le_sizeList_of_mem ha) (by omega)
          exact ⟨a, ha, (ih a.size hlt a c (Nat.le_refl _) hca.symm).symm⟩
      simp only [rawHeight, hρ_eq, hAeq, hBeq]

private lemma alphaEq_rawHeight {M N : RawTerm} (h : AlphaEq M N) :
    rawHeight M = rawHeight N :=
  alphaEq_rawHeight_aux M.size M N (Nat.le_refl _) h

/-- $\alpha$-invariant structural height of a `Term`, strictly larger than all subterms
including elements of finite-set restrictions. -/
def height : Term → ℕ :=
  Quotient.lift rawHeight fun _ _ h ↦ alphaEq_rawHeight h

@[simp]
lemma height_sort (s : CubeSort) : (sort s).height = 1 := by
  dsimp only [height]
  rw [sort_mk, Quotient.lift_mk]
  rfl

@[simp]
lemma height_var (v : Var) : (var v).height = 1 := by
  dsimp only [height]
  rw [var_mk, Quotient.lift_mk]
  rfl

@[simp]
lemma height_app (A B : Term) : (app A B).height = 1 + max A.height B.height := by
  induction A using Quotient.inductionOn with | h rA =>
  induction B using Quotient.inductionOn with | h rB =>
    dsimp only [height]
    rw [app_mk, Quotient.lift_mk, Quotient.lift_mk, Quotient.lift_mk]
    rfl

@[simp]
lemma height_perm (π : VarPerm) (t : Term) : (t.perm π).height = t.height := by
  induction t using Quotient.inductionOn with
  | h r =>
    dsimp only [height]
    rw [perm_mk, Quotient.lift_mk, Quotient.lift_mk, rawHeight_perm]

@[simp]
lemma height_swapVar (u v : Var) (t : Term) : (swapVar u v t).height = t.height := by
  rw [swapVar_def, height_perm]

private lemma height_bind_gt_parts (b : Binder) (x : Var) (ρ : Finset Term) (A B : Term) :
    A.height < (bind b x ρ A B).height ∧
      B.height < (bind b x ρ A B).height ∧
      ∀ a ∈ ρ, a.height < (bind b x ρ A B).height := by
  classical
  have hex : ∃ l : List RawTerm, ∀ t : Term, t ∈ ρ ↔ ∃ c ∈ l, Quotient.mk AlphaEq.setoid c = t :=
    by
      induction ρ using Finset.induction_on with
      | empty => exact ⟨[], fun t ↦ by simp⟩
      | @insert u s _ ih =>
        obtain ⟨ru, hru⟩ := Quotient.exists_rep u
        rcases ih with ⟨ls, hls⟩
        refine ⟨ru :: ls, fun t ↦ ?_⟩
        simp only [Finset.mem_insert, List.mem_cons]
        constructor
        · rintro (rfl | hts)
          · exact ⟨ru, Or.inl rfl, hru⟩
          · rcases (hls t).mp hts with ⟨c, hc, rfl⟩
            exact ⟨c, Or.inr hc, rfl⟩
        · rintro ⟨c, rfl | hc, rfl⟩
          · exact Or.inl hru
          · exact Or.inr ((hls _).mpr ⟨c, hc, rfl⟩)
  rcases hex with ⟨l, hl⟩
  induction A using Quotient.inductionOn with | h rA =>
  induction B using Quotient.inductionOn with | h rB =>
    rw [bind_mk b x hl rA rB]
    have hA : rawHeight rA < rawHeight (.bind b x l rA rB) := by
      simp only [rawHeight]
      omega
    have hB : rawHeight rB < rawHeight (.bind b x l rA rB) := by
      simp only [rawHeight]
      omega
    refine ⟨?_, ?_, fun a ha ↦ ?_⟩
    · simpa [height] using hA
    · simpa [height] using hB
    · rcases (hl a).mp ha with ⟨rc, hrc, rfl⟩
      have hc : rawHeight rc < rawHeight (.bind b x l rA rB) := by
        have hle := rawHeight_le_rawHeightList hrc
        simp only [rawHeight]
        omega
      simpa [height] using hc

lemma height_bind_gt_type (b : Binder) (x : Var) (ρ : Finset Term) (A B : Term) :
    A.height < (bind b x ρ A B).height :=
  (height_bind_gt_parts b x ρ A B).1

lemma height_bind_gt_body (b : Binder) (x : Var) (ρ : Finset Term) (A B : Term) :
    B.height < (bind b x ρ A B).height :=
  (height_bind_gt_parts b x ρ A B).2.1

lemma height_bind_gt_mem {b : Binder} {x : Var} {ρ : Finset Term} {A B a : Term}
    (ha : a ∈ ρ) : a.height < (bind b x ρ A B).height :=
  (height_bind_gt_parts b x ρ A B).2.2 a ha

/-- Compatible one-step $\beta$-reduction $M \to_\beta N$ on `Term`. -/
inductive BetaStep : Term → Term → Prop
  /-- Root $\beta$-contraction $(\lambda (x\,\rho : A).\,B)\,C \to_\beta B[x := C]$. -/
  | beta (x : Var) (ρ : Finset Term) (A B C : Term) :
      BetaStep (app (bind .lam x ρ A B) C) (B.subst x C)
  /-- Left application congruence. -/
  | appL {A A' : Term} (B : Term) : BetaStep A A' → BetaStep (app A B) (app A' B)
  /-- Right application congruence. -/
  | appR (A : Term) {B B' : Term} : BetaStep B B' → BetaStep (app A B) (app A B')
  /-- Replace a single element `a ∈ ρ` by `a'` in a restriction set. -/
  | bindRestrErase (b : Binder) (x : Var) {ρ : Finset Term} {a a' : Term} (A B : Term) :
      a ∈ ρ → BetaStep a a' →
      BetaStep (bind b x ρ A B) (bind b x (by classical exact insert a' (ρ.erase a)) A B)
  /-- Domain type congruence inside a binding term. -/
  | bindType (b : Binder) (x : Var) (ρ : Finset Term) {A A' : Term} (B : Term) :
      BetaStep A A' → BetaStep (bind b x ρ A B) (bind b x ρ A' B)
  /-- Body congruence inside a binding term. -/
  | bindBody (b : Binder) (x : Var) (ρ : Finset Term) (A : Term) {B B' : Term} :
      BetaStep B B' → BetaStep (bind b x ρ A B) (bind b x ρ A B')

/-- One-step $\beta$-reduction on finite-set restrictions $\overline{\in}\{A_1,\dots,A_k\}$,
replacing a single element $a \in \rho$ by $a'$ via erase-and-insert on `Finset Term`. -/
inductive RestrBetaStep : Finset Term → Finset Term → Prop
  /-- Replace a single element `a ∈ ρ` with `a'`. -/
  | eraseInsert {ρ : Finset Term} {a a' : Term} :
      a ∈ ρ → BetaStep a a' → RestrBetaStep ρ (by classical exact insert a' (ρ.erase a))

lemma BetaStep.bindRestr (b : Binder) (x : Var) {ρ ρ' : Finset Term} (A B : Term)
    (h : RestrBetaStep ρ ρ') : BetaStep (bind b x ρ A B) (bind b x ρ' A B) := by
  cases h with
  | eraseInsert ha hs => exact .bindRestrErase b x A B ha hs

/-- Multi-step $\beta$-reduction $A \rrightarrow_\beta B$ on `Term`. -/
abbrev MultiBeta : Term → Term → Prop := Relation.ReflTransGen BetaStep

/-- $\beta$-conversion $A =_\beta B$ on `Term`. -/
abbrev BetaConv : Term → Term → Prop := Relation.EqvGen BetaStep

/-- Multi-step $\beta$-reduction on finite-set restrictions. -/
abbrev RestrMultiBeta : Finset Term → Finset Term → Prop := Relation.ReflTransGen RestrBetaStep

/-- $\beta$-conversion on finite-set restrictions. -/
abbrev RestrBetaConv : Finset Term → Finset Term → Prop := Relation.EqvGen RestrBetaStep

lemma multiBeta_appL {A A' : Term} (B : Term) (h : MultiBeta A A') :
    MultiBeta (app A B) (app A' B) := by
  induction h with
  | refl => exact .refl
  | tail _ hstep ih => exact ih.tail (.appL B hstep)

lemma multiBeta_appR (A : Term) {B B' : Term} (h : MultiBeta B B') :
    MultiBeta (app A B) (app A B') := by
  induction h with
  | refl => exact .refl
  | tail _ hstep ih => exact ih.tail (.appR A hstep)

lemma multiBeta_app {A A' B B' : Term} (hA : MultiBeta A A') (hB : MultiBeta B B') :
    MultiBeta (app A B) (app A' B') :=
  (multiBeta_appL B hA).trans (multiBeta_appR A' hB)

lemma multiBeta_bindRestr (b : Binder) (x : Var) {ρ ρ' : Finset Term} (A B : Term)
    (h : RestrMultiBeta ρ ρ') : MultiBeta (bind b x ρ A B) (bind b x ρ' A B) := by
  induction h with
  | refl => exact .refl
  | tail _ hstep ih => exact ih.tail (.bindRestr b x A B hstep)

lemma multiBeta_bindType (b : Binder) (x : Var) (ρ : Finset Term) {A A' : Term} (B : Term)
    (h : MultiBeta A A') : MultiBeta (bind b x ρ A B) (bind b x ρ A' B) := by
  induction h with
  | refl => exact .refl
  | tail _ hstep ih => exact ih.tail (.bindType b x ρ B hstep)

lemma multiBeta_bindBody (b : Binder) (x : Var) (ρ : Finset Term) (A : Term) {B B' : Term}
    (h : MultiBeta B B') : MultiBeta (bind b x ρ A B) (bind b x ρ A B') := by
  induction h with
  | refl => exact .refl
  | tail _ hstep ih => exact ih.tail (.bindBody b x ρ A hstep)

lemma multiBeta_bind (b : Binder) (x : Var) {ρ ρ' : Finset Term} {A A' B B' : Term}
    (hρ : RestrMultiBeta ρ ρ') (hA : MultiBeta A A') (hB : MultiBeta B B') :
    MultiBeta (bind b x ρ A B) (bind b x ρ' A' B') :=
  (multiBeta_bindRestr b x A B hρ).trans
    ((multiBeta_bindType b x ρ' B hA).trans (multiBeta_bindBody b x ρ' A' hB))

lemma betaConv_appL {A A' : Term} (B : Term) (h : BetaConv A A') :
    BetaConv (app A B) (app A' B) := by
  induction h with
  | rel _ _ hr => exact .rel _ _ (.appL B hr)
  | refl _ => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact .trans _ _ _ ih₁ ih₂

lemma betaConv_appR (A : Term) {B B' : Term} (h : BetaConv B B') :
    BetaConv (app A B) (app A B') := by
  induction h with
  | rel _ _ hr => exact .rel _ _ (.appR A hr)
  | refl _ => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact .trans _ _ _ ih₁ ih₂

lemma betaConv_app {A A' B B' : Term} (hA : BetaConv A A') (hB : BetaConv B B') :
    BetaConv (app A B) (app A' B') :=
  .trans _ _ _ (betaConv_appL B hA) (betaConv_appR A' hB)

lemma betaConv_bindRestr (b : Binder) (x : Var) {ρ ρ' : Finset Term} (A B : Term)
    (h : RestrBetaConv ρ ρ') : BetaConv (bind b x ρ A B) (bind b x ρ' A B) := by
  induction h with
  | rel _ _ hr => exact .rel _ _ (.bindRestr b x A B hr)
  | refl _ => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact .trans _ _ _ ih₁ ih₂

lemma betaConv_bindType (b : Binder) (x : Var) (ρ : Finset Term) {A A' : Term} (B : Term)
    (h : BetaConv A A') : BetaConv (bind b x ρ A B) (bind b x ρ A' B) := by
  induction h with
  | rel _ _ hr => exact .rel _ _ (.bindType b x ρ B hr)
  | refl _ => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact .trans _ _ _ ih₁ ih₂

lemma betaConv_bindBody (b : Binder) (x : Var) (ρ : Finset Term) (A : Term) {B B' : Term}
    (h : BetaConv B B') : BetaConv (bind b x ρ A B) (bind b x ρ A B') := by
  induction h with
  | rel _ _ hr => exact .rel _ _ (.bindBody b x ρ A hr)
  | refl _ => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact .trans _ _ _ ih₁ ih₂

lemma betaConv_bind (b : Binder) (x : Var) {ρ ρ' : Finset Term} {A A' B B' : Term}
    (hρ : RestrBetaConv ρ ρ') (hA : BetaConv A A') (hB : BetaConv B B') :
    BetaConv (bind b x ρ A B) (bind b x ρ' A' B') :=
  .trans _ _ _ (betaConv_bindRestr b x A B hρ)
    (.trans _ _ _ (betaConv_bindType b x ρ' B hA) (betaConv_bindBody b x ρ' A' hB))

lemma RestrBetaStep.card_le {ρ ρ' : Finset Term} (h : RestrBetaStep ρ ρ') :
    ρ'.card ≤ ρ.card := by
  classical
  cases h with
  | @eraseInsert a a' ha _ =>
    have h1 := Finset.card_insert_le a' (ρ.erase a)
    have h2 := Finset.card_erase_of_mem ha
    have h3 : 1 ≤ ρ.card := Finset.one_le_card.mpr ⟨_, ha⟩
    omega

lemma RestrMultiBeta.card_le {ρ ρ' : Finset Term} (h : RestrMultiBeta ρ ρ') :
    ρ'.card ≤ ρ.card := by
  induction h with
  | refl => exact le_rfl
  | tail _ hstep ih => exact le_trans hstep.card_le ih

lemma restrBetaConv_insert_dup {ρ : Finset Term} {a a' : Term} (ha : a ∈ ρ) (h : BetaStep a a') :
    RestrBetaConv ρ (insert a' ρ) := by
  classical
  have h1 : RestrBetaStep ρ (insert a' (ρ.erase a)) := .eraseInsert ha h
  have h2 : RestrBetaStep (insert a' ρ) (insert a' ((insert a' ρ).erase a)) :=
    .eraseInsert (Finset.mem_insert_of_mem ha) h
  have heq : insert a' ((insert a' ρ).erase a) = insert a' (ρ.erase a) := by
    ext t
    simp only [Finset.mem_insert, Finset.mem_erase]
    by_cases hta' : t = a'
    · subst hta'; simp
    · simp [hta']
  rw [heq] at h2
  exact .trans _ _ _ (.rel _ _ h1) (.symm _ _ (.rel _ _ h2))

lemma restrBetaConv_insert_right_step (x : Term) {ρ ρ' : Finset Term} (h : RestrBetaStep ρ ρ') :
    RestrBetaConv (insert x ρ) (insert x ρ') := by
  classical
  cases h with
  | eraseInsert ha hstep =>
    rename_i a a'
    by_cases hxa : x = a
    · subst hxa
      have hsub : insert x (insert a' (ρ.erase x)) = insert a' (insert x ρ) := by
        ext t
        simp only [Finset.mem_insert, Finset.mem_erase]
        constructor
        · rintro (rfl | rfl | ⟨_, ht⟩)
          · exact Or.inr (Or.inl rfl)
          · exact Or.inl rfl
          · exact Or.inr (Or.inr ht)
        · rintro (rfl | rfl | ht)
          · exact Or.inr (Or.inl rfl)
          · exact Or.inl rfl
          · by_cases htx : t = x
            · subst htx; exact Or.inl rfl
            · exact Or.inr (Or.inr ⟨htx, ht⟩)
      rw [hsub]
      exact restrBetaConv_insert_dup (Finset.mem_insert_self x ρ) hstep
    · have hsub : insert x (insert a' (ρ.erase a)) = insert a' ((insert x ρ).erase a) := by
        ext t
        simp only [Finset.mem_insert, Finset.mem_erase]
        by_cases htx : t = x
        · subst htx; simp [hxa]
        · simp [htx]
      rw [hsub]
      exact .rel _ _ (.eraseInsert (Finset.mem_insert_of_mem ha) hstep)

lemma restrBetaConv_insert_right (x : Term) {ρ ρ' : Finset Term} (h : RestrBetaConv ρ ρ') :
    RestrBetaConv (insert x ρ) (insert x ρ') := by
  induction h with
  | rel _ _ hr => exact restrBetaConv_insert_right_step x hr
  | refl _ => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact .trans _ _ _ ih₁ ih₂

lemma restrBetaConv_insert_left_step {a a' : Term} (h : BetaStep a a') (ρ : Finset Term) :
    RestrBetaConv (insert a ρ) (insert a' ρ) := by
  classical
  by_cases ha : a ∈ ρ
  · rw [Finset.insert_eq_of_mem ha]
    exact restrBetaConv_insert_dup ha h
  · have her : insert a' ρ = insert a' ((insert a ρ).erase a) := by
      ext t
      simp only [Finset.mem_insert, Finset.mem_erase]
      constructor
      · rintro (rfl | ht)
        · exact Or.inl rfl
        · exact Or.inr ⟨fun he ↦ ha (he ▸ ht), Or.inr ht⟩
      · rintro (rfl | ⟨hne, rfl | ht⟩)
        · exact Or.inl rfl
        · exact absurd rfl hne
        · exact Or.inr ht
    rw [her]
    exact .rel _ _ (.eraseInsert (Finset.mem_insert_self a ρ) h)

lemma restrBetaConv_insert_left {a a' : Term} (h : BetaConv a a') (ρ : Finset Term) :
    RestrBetaConv (insert a ρ) (insert a' ρ) := by
  induction h with
  | rel _ _ hr => exact restrBetaConv_insert_left_step hr ρ
  | refl _ => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact .trans _ _ _ ih₁ ih₂

lemma restrBetaConv_insert {a a' : Term} {ρ ρ' : Finset Term}
    (ha : BetaConv a a') (hρ : RestrBetaConv ρ ρ') :
    RestrBetaConv (insert a ρ) (insert a' ρ') :=
  .trans _ _ _ (restrBetaConv_insert_right a hρ) (restrBetaConv_insert_left ha ρ')

private lemma perm_symm_cancel (π : VarPerm) (t : Term) : (t.perm π).perm π.symm = t := by
  classical
  induction t using Term.recOn_strong with
  | hsort _ | hvar _ => simp
  | happ A B ihA ihB => simp [ihA, ihB]
  | hbind b x ρ A B ihρ ihA ihB =>
    simp only [perm_bind, VarPerm.apply_symm_apply, ihA, ihB]
    congr 1
    ext u
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
      rwa [ihρ a ha]
    · intro hu
      exact ⟨_, ⟨u, hu, rfl⟩, ihρ u hu⟩

private lemma perm_injective (π : VarPerm) : Function.Injective (perm π) := by
  intro a b h
  have h1 := congrArg (perm π.symm) h
  simpa [perm_symm_cancel] using h1

lemma betaStep_perm (π : VarPerm) {A B : Term} (h : BetaStep A B) :
    BetaStep (A.perm π) (B.perm π) := by
  classical
  induction h with
  | beta x ρ A B C =>
    simp only [perm_app, perm_bind, perm_subst]
    exact .beta (π.apply x) (ρ.image (perm π)) (A.perm π) (B.perm π) (C.perm π)
  | appL B _ ih => simpa using BetaStep.appL (B.perm π) ih
  | appR A _ ih => simpa using BetaStep.appR (A.perm π) ih
  | @bindRestrErase b x ρ a a' A B ha _ ih =>
    simp only [perm_bind, Finset.image_insert, Finset.image_erase (perm_injective π)]
    exact .bindRestrErase b (π.apply x) (A.perm π) (B.perm π) (Finset.mem_image_of_mem _ ha) ih
  | bindType b x ρ B _ ih => simpa using BetaStep.bindType b (π.apply x) _ (B.perm π) ih
  | bindBody b x ρ A _ ih => simpa using BetaStep.bindBody b (π.apply x) _ (A.perm π) ih

lemma restrBetaStep_perm (π : VarPerm) {ρ ρ' : Finset Term} (h : RestrBetaStep ρ ρ') :
    RestrBetaStep (by classical exact ρ.image (perm π)) (by classical exact ρ'.image (perm π)) := by
  classical
  cases h with
  | eraseInsert ha hs =>
    rw [Finset.image_insert, Finset.image_erase (perm_injective π)]
    exact .eraseInsert (Finset.mem_image_of_mem _ ha) (betaStep_perm π hs)

lemma betaStep_swapVar (u v : Var) {A B : Term} (h : BetaStep A B) :
    BetaStep (swapVar u v A) (swapVar u v B) := by
  rw [swapVar_def, swapVar_def]
  exact betaStep_perm (VarPerm.swap u v) h

lemma multiBeta_perm (π : VarPerm) {A B : Term} (h : MultiBeta A B) :
    MultiBeta (A.perm π) (B.perm π) := by
  induction h with
  | refl => exact .refl
  | tail _ hstep ih => exact ih.tail (betaStep_perm π hstep)

lemma betaConv_perm (π : VarPerm) {A B : Term} (h : BetaConv A B) :
    BetaConv (A.perm π) (B.perm π) := by
  induction h with
  | rel _ _ hr => exact .rel _ _ (betaStep_perm π hr)
  | refl _ => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact .trans _ _ _ ih₁ ih₂

lemma betaConv_swapVar (u v : Var) {A B : Term} (h : BetaConv A B) :
    BetaConv (swapVar u v A) (swapVar u v B) := by
  rw [swapVar_def, swapVar_def]
  exact betaConv_perm (VarPerm.swap u v) h

end Term

end

end Papers.arxiv_2405_00440
