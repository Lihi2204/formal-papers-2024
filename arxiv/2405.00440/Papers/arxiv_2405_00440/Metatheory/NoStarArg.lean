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

public import Papers.arxiv_2405_00440.Metatheory.RestrSatTheory

import Mathlib.Data.Nat.Notation

/-!
# The `NoStarArg` Syntactic Invariant and Degree Preservation Across `RestrSat`

This module defines the $\alpha$-invariant syntactic predicate `Term.NoStarArg` stating that no
application argument has degree $\ge 2$, proves stability under substitution and $\beta$-reduction,
and proves degree-$2$ equivalence across `RestrSat` (`RestrSat.sharp_eq_of_noStarArg`).

## Main declarations

- `Papers.arxiv_2405_00440.Term.NoStarArg`: absence of degree $\ge 2$ application arguments.
- `Papers.arxiv_2405_00440.Term.sharp_le_two_of_noBox`,
  `Papers.arxiv_2405_00440.Term.sharp_ge_two_subst`,
  `Papers.arxiv_2405_00440.Term.sharp_le_one_subst`,
  `Papers.arxiv_2405_00440.Term.sharp_ge_two_multiBeta`,
  `Papers.arxiv_2405_00440.Term.sharp_le_one_multiBeta`: degree stability laws.
- `Papers.arxiv_2405_00440.RestrSat.sharp_eq_of_noStarArg`: degree-$2$ equivalence across
  restriction satisfaction.

## Source correspondence

Supports the PTS metatheory used in `main.tex` (Section 3,
Figure `fig:syntaxintertype`, Figure `fig:restrsat`, Figure `newsimplifiedtypes`).

## Formalization Notes

None.
-/

namespace Papers.arxiv_2405_00440

public section

private def RawTerm.noStarArg : RawTerm → Bool
  | .sort _ => true
  | .var _ => true
  | .app A B => A.noStarArg && B.noStarArg && decide (B.sharp ≤ 1)
  | .bind _ _ ρ A B => ρ.all RawTerm.noStarArg && A.noStarArg && B.noStarArg

private lemma RawTerm.noStarArg_perm (π : VarPerm) (r : RawTerm) :
    (r.perm π).noStarArg = r.noStarArg := by
  induction r using RawTerm.recOn_strong with
  | hsort _ | hvar _ => simp [RawTerm.noStarArg]
  | happ A B ihA ihB =>
    simp only [RawTerm.perm_app, RawTerm.noStarArg, RawTerm.sharp_perm, ihA, ihB]
  | hbind b x ρ A B ihρ ihA ihB =>
    simp only [RawTerm.perm_bind, RawTerm.noStarArg, ihA, ihB, List.all_map]
    congr 2
    induction ρ with
    | nil => rfl
    | cons a as ihas =>
      simp only [List.all_cons, Function.comp_apply, ihρ a List.mem_cons_self]
      rw [ihas fun c hc ↦ ihρ c (List.mem_cons_of_mem _ hc)]

private lemma RawTerm.noStarArg_alphaEq_aux :
    ∀ n : ℕ, ∀ r₁ r₂ : RawTerm, r₁.size ≤ n → AlphaEq r₁ r₂ → r₁.noStarArg = r₂.noStarArg := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro r₁ r₂ hsz h
    cases h with
    | sort _ | var _ => rfl
    | @app A₁ A₂ B₁ B₂ hA hB =>
      simp only [RawTerm.size_app] at hsz
      simp only [RawTerm.noStarArg, AlphaEq.sharp_eq hB]
      rw [ih A₁.size (by omega) A₁ A₂ (Nat.le_refl _) hA,
        ih B₁.size (by omega) B₁ B₂ (Nat.le_refl _) hB]
    | @bind b x₁ x₂ ρ₁ ρ₂ A₁ A₂ B₁ B₂ L _ hρ₁ hρ₂ hA hB =>
      simp only [RawTerm.size_bind] at hsz
      have hAeq := ih A₁.size (by omega) A₁ A₂ (Nat.le_refl _) hA
      obtain ⟨z, hz⟩ := exists_fresh_nat L
      have hBeq := ih (RawTerm.swapVar x₁ (Var.mk x₁.sort z) B₁).size
        (by simp; omega) _ _ (Nat.le_refl _) (hB z hz)
      simp only [RawTerm.swapVar_def, RawTerm.noStarArg_perm] at hBeq
      have hρeq : ρ₁.all RawTerm.noStarArg = ρ₂.all RawTerm.noStarArg := by
        apply Bool.eq_iff_iff.mpr
        simp only [List.all_eq_true]
        constructor
        · intro h1 c hc
          rcases alphaEqSub_iff.mp hρ₂ c hc with ⟨a, ha, hca⟩
          have hlt : a.size < n :=
            lt_of_le_of_lt (RawTerm.size_le_sizeList_of_mem ha) (by omega)
          have hna := ih a.size hlt a c (Nat.le_refl _) hca.symm
          exact hna ▸ h1 a ha
        · intro h2 a ha
          rcases alphaEqSub_iff.mp hρ₁ a ha with ⟨c, hc, hac⟩
          have hlt : a.size < n :=
            lt_of_le_of_lt (RawTerm.size_le_sizeList_of_mem ha) (by omega)
          have hna := ih a.size hlt a c (Nat.le_refl _) hac
          exact hna.symm ▸ h2 c hc
      simp [RawTerm.noStarArg, hρeq, hAeq, hBeq]

private lemma RawTerm.noStarArg_alphaEq {r₁ r₂ : RawTerm} (h : AlphaEq r₁ r₂) :
    r₁.noStarArg = r₂.noStarArg :=
  RawTerm.noStarArg_alphaEq_aux r₁.size r₁ r₂ (Nat.le_refl _) h

private lemma exists_rawList_ns (ρ : Finset Term) :
    ∃ l : List RawTerm, ∀ t : Term, t ∈ ρ ↔ ∃ a ∈ l, Quotient.mk AlphaEq.setoid a = t := by
  classical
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
      · rcases (hls t).mp hts with ⟨a, ha, rfl⟩
        exact ⟨a, Or.inr ha, rfl⟩
    · rintro ⟨a, rfl | ha, rfl⟩
      · exact Or.inl hru
      · exact Or.inr ((hls _).mpr ⟨a, ha, rfl⟩)

private lemma rawSharp_mk (r : RawTerm) :
    Term.sharp (Quotient.mk AlphaEq.setoid r) = r.sharp := by
  induction r using RawTerm.recOn_strong with
  | hsort s => rw [← Term.sort_mk, Term.sharp_sort]; rfl
  | hvar v => rw [← Term.var_mk, Term.sharp_var]; rfl
  | happ A B ihA _ => rw [← Term.app_mk, Term.sharp_app, ihA]; rfl
  | hbind b x ρ A B _ _ ihB =>
    classical
    let s : Finset Term := ρ.toFinset.image (Quotient.mk AlphaEq.setoid)
    have hl : ∀ t, t ∈ s ↔ ∃ a ∈ ρ, Quotient.mk AlphaEq.setoid a = t := by
      intro t; simp [s]
    rw [← Term.bind_mk b x hl A B, Term.sharp_bind, ihB]
    rfl

/-- Predicate asserting that no application argument in `t` has degree `≥ 2`. -/
def Term.NoStarArg : Term → Prop :=
  Quotient.lift (fun r ↦ r.noStarArg = true) fun _ _ h ↦
    propext (by rw [RawTerm.noStarArg_alphaEq h])

@[simp]
lemma Term.noStarArg_sort (s : CubeSort) : (Term.sort s).NoStarArg := by
  rw [Term.NoStarArg, Term.sort_mk, Quotient.lift_mk]; simp [RawTerm.noStarArg]

@[simp]
lemma Term.noStarArg_var (v : Var) : (Term.var v).NoStarArg := by
  rw [Term.NoStarArg, Term.var_mk, Quotient.lift_mk]; simp [RawTerm.noStarArg]

@[simp]
lemma Term.noStarArg_app_iff {A B : Term} :
    (Term.app A B).NoStarArg ↔ A.NoStarArg ∧ B.NoStarArg ∧ B.sharp ≤ 1 := by
  induction A using Quotient.inductionOn with | h rA =>
  induction B using Quotient.inductionOn with | h rB =>
    dsimp only [Term.NoStarArg]
    rw [Term.app_mk, Quotient.lift_mk, Quotient.lift_mk, Quotient.lift_mk, rawSharp_mk rB]
    simp [RawTerm.noStarArg, and_assoc]

@[simp]
lemma Term.noStarArg_bind_iff {b : Binder} {x : Var} {ρ : Finset Term} {A B : Term} :
    (Term.bind b x ρ A B).NoStarArg ↔ (∀ a ∈ ρ, a.NoStarArg) ∧ A.NoStarArg ∧ B.NoStarArg := by
  induction A using Quotient.inductionOn with | h rA =>
  induction B using Quotient.inductionOn with | h rB =>
    obtain ⟨l, hl⟩ := exists_rawList_ns ρ
    have hlall : l.all RawTerm.noStarArg = true ↔ ∀ a ∈ ρ, a.NoStarArg := by
      rw [List.all_eq_true]
      constructor
      · intro h a ha
        rcases (hl a).mp ha with ⟨ra, hra, rfl⟩
        rw [Term.NoStarArg, Quotient.lift_mk]
        exact h ra hra
      · intro h ra hra
        have := h (Quotient.mk AlphaEq.setoid ra) ((hl _).mpr ⟨ra, hra, rfl⟩)
        rwa [Term.NoStarArg, Quotient.lift_mk] at this
    rw [← hlall, Term.bind_mk b x hl rA rB]
    simp only [Term.NoStarArg, Quotient.lift_mk, RawTerm.noStarArg, Bool.and_eq_true, and_assoc]

lemma Term.sharp_le_two_of_noBox {M : Term} (h : M.NoBox) : M.sharp ≤ 2 := by
  induction M using Term.recOn_strong with
  | hsort s =>
    cases s
    · simp
    · exact absurd h Term.not_noBox_sort_box
  | hvar v =>
    cases hv : v.sort <;> simp [hv]
  | happ A B ihA _ =>
    rw [Term.noBox_app_iff] at h
    simpa [Term.sharp_app] using ihA h.1
  | hbind b x ρ A B _ _ ihB =>
    rw [Term.noBox_bind_iff] at h
    simpa [Term.sharp_bind] using ihB h.2.2

lemma Term.sharp_ge_two_subst {M N : Term} (hM : 2 ≤ M.sharp) (x : Var) :
    2 ≤ (M.subst x N).sharp := by
  induction M using Term.recOn_fresh (insert x N.freeVars) with
  | hsort s =>
    rw [Term.subst_sort]
    exact hM
  | hvar v =>
    rw [Term.sharp_var] at hM
    have hle : v.sort.sharp ≤ 3 := by cases v.sort <;> simp
    omega
  | happ A B ihA _ =>
    rw [Term.sharp_app] at hM
    rw [Term.subst_app, Term.sharp_app]
    exact ihA hM
  | hbind b y ρ A B hy _ _ ihB =>
    have hyx : y ≠ x := fun hm ↦ hy (by simp [hm])
    have hyN : y ∉ N.freeVars := fun hm ↦ hy (by simp [hm])
    rw [Term.sharp_bind] at hM
    rw [Term.subst_bind b hyx hyN, Term.sharp_bind]
    exact ihB hM

lemma Term.sharp_le_one_subst {M N : Term} (hM : M.sharp ≤ 1) (hN : N.sharp ≤ 1) (x : Var) :
    (M.subst x N).sharp ≤ 1 := by
  induction M using Term.recOn_fresh (insert x N.freeVars) with
  | hsort s =>
    cases s <;> simp at hM
  | hvar v =>
    rw [Term.subst_var]
    split_ifs
    · exact hN
    · exact hM
  | happ A B ihA _ =>
    rw [Term.sharp_app] at hM
    rw [Term.subst_app, Term.sharp_app]
    exact ihA hM
  | hbind b y ρ A B hy _ _ ihB =>
    have hyx : y ≠ x := fun hm ↦ hy (by simp [hm])
    have hyN : y ∉ N.freeVars := fun hm ↦ hy (by simp [hm])
    rw [Term.sharp_bind] at hM
    rw [Term.subst_bind b hyx hyN, Term.sharp_bind]
    exact ihB hM

lemma Term.noStarArg_subst {M N : Term} (hM : M.NoStarArg) (hN : N.NoStarArg)
    (hNs : N.sharp ≤ 1) (x : Var) : (M.subst x N).NoStarArg := by
  induction M using Term.recOn_fresh (insert x N.freeVars) with
  | hsort s => simp
  | hvar v =>
    rw [Term.subst_var]
    split_ifs
    · exact hN
    · simp
  | happ A B ihA ihB =>
    simp only [Term.noStarArg_app_iff] at hM
    simp only [Term.subst_app, Term.noStarArg_app_iff]
    exact ⟨ihA hM.1, ihB hM.2.1, Term.sharp_le_one_subst hM.2.2 hNs x⟩
  | hbind b y ρ A B hy ihρ ihA ihB =>
    have hyx : y ≠ x := fun hm ↦ hy (by simp [hm])
    have hyN : y ∉ N.freeVars := fun hm ↦ hy (by simp [hm])
    simp only [Term.noStarArg_bind_iff] at hM
    rw [Term.subst_bind b hyx hyN, Term.noStarArg_bind_iff]
    refine ⟨fun t ht ↦ ?_, ihA hM.2.1, ihB hM.2.2⟩
    rcases Finset.mem_image.mp ht with ⟨a, ha, rfl⟩
    exact ihρ a ha (hM.1 a ha)

lemma Term.sharp_ge_two_betaStep {M N : Term} (hM : 2 ≤ M.sharp) (h : Term.BetaStep M N) :
    2 ≤ N.sharp := by
  induction h with
  | beta x ρ A B C =>
    simp only [Term.sharp_app, Term.sharp_bind] at hM
    exact Term.sharp_ge_two_subst hM x
  | appL B _ ih =>
    simp only [Term.sharp_app] at hM ⊢
    exact ih hM
  | appR A _ _ =>
    simp only [Term.sharp_app] at hM ⊢
    exact hM
  | bindRestrErase _ _ _ _ _ _ | bindType _ _ _ _ _ =>
    simpa [Term.sharp_bind] using hM
  | bindBody _ _ _ _ _ ih =>
    simp only [Term.sharp_bind] at hM ⊢
    exact ih hM

lemma Term.sharp_ge_two_multiBeta {M N : Term} (hM : 2 ≤ M.sharp) (h : Term.MultiBeta M N) :
    2 ≤ N.sharp := by
  induction h with
  | refl => exact hM
  | tail _ hstep ih => exact Term.sharp_ge_two_betaStep ih hstep

lemma Term.sharp_le_one_betaStep {M N : Term} (hns : M.NoStarArg) (hM : M.sharp ≤ 1)
    (h : Term.BetaStep M N) : N.sharp ≤ 1 := by
  induction h with
  | beta x ρ A B C =>
    simp only [Term.noStarArg_app_iff, Term.noStarArg_bind_iff] at hns
    simp only [Term.sharp_app, Term.sharp_bind] at hM
    exact Term.sharp_le_one_subst hM hns.2.2 x
  | appL B _ ih =>
    simp only [Term.noStarArg_app_iff] at hns
    simp only [Term.sharp_app] at hM ⊢
    exact ih hns.1 hM
  | appR A _ _ =>
    simp only [Term.sharp_app] at hM ⊢
    exact hM
  | bindRestrErase _ _ _ _ _ _ | bindType _ _ _ _ _ =>
    simpa [Term.sharp_bind] using hM
  | bindBody _ _ _ _ _ ih =>
    simp only [Term.noStarArg_bind_iff] at hns
    simp only [Term.sharp_bind] at hM ⊢
    exact ih hns.2.2 hM

lemma Term.noStarArg_betaStep {M N : Term} (hns : M.NoStarArg) (h : Term.BetaStep M N) :
    N.NoStarArg := by
  induction h with
  | beta x ρ A B C =>
    simp only [Term.noStarArg_app_iff, Term.noStarArg_bind_iff] at hns
    exact Term.noStarArg_subst hns.1.2.2 hns.2.1 hns.2.2 x
  | appL B _ ih =>
    simp only [Term.noStarArg_app_iff] at hns ⊢
    exact ⟨ih hns.1, hns.2⟩
  | appR A hB ih =>
    simp only [Term.noStarArg_app_iff] at hns ⊢
    exact ⟨hns.1, ih hns.2.1, Term.sharp_le_one_betaStep hns.2.1 hns.2.2 hB⟩
  | @bindRestrErase b x ρ a a' A B ha _ ih =>
    simp only [Term.noStarArg_bind_iff] at hns ⊢
    refine ⟨fun t ht ↦ ?_, hns.2⟩
    rcases Finset.mem_insert.mp ht with rfl | ht'
    · exact ih (hns.1 a ha)
    · exact hns.1 t (Finset.mem_erase.mp ht').2
  | bindType b x ρ B _ ih =>
    simp only [Term.noStarArg_bind_iff] at hns ⊢
    exact ⟨hns.1, ih hns.2.1, hns.2.2⟩
  | bindBody b x ρ A _ ih =>
    simp only [Term.noStarArg_bind_iff] at hns ⊢
    exact ⟨hns.1, hns.2.1, ih hns.2.2⟩

lemma Term.sharp_le_one_multiBeta {M N : Term} (hns : M.NoStarArg) (hM : M.sharp ≤ 1)
    (h : Term.MultiBeta M N) : N.sharp ≤ 1 := by
  have aux : N.sharp ≤ 1 ∧ N.NoStarArg := by
    induction h with
    | refl => exact ⟨hM, hns⟩
    | tail _ hstep ih =>
      exact ⟨Term.sharp_le_one_betaStep ih.2 ih.1 hstep, Term.noStarArg_betaStep ih.2 hstep⟩
  exact aux.1

private lemma Term.sharp_ge_two_parStep {M N : Term} (hM : 2 ≤ M.sharp) (h : Term.ParStep M N) :
    2 ≤ N.sharp := by
  have hall := Term.parStep_and_restr_rec
    (motive₁ := fun M N ↦ 2 ≤ M.sharp → 2 ≤ N.sharp)
    (motive₂ := fun _ _ ↦ True)
    (fun _ hM ↦ hM)
    (fun _ hM ↦ hM)
    (fun _ _ ihA _ hM ↦ by
      simp only [Term.sharp_app] at hM ⊢
      exact ihA hM)
    (fun _ _ _ _ _ _ _ ihB hM ↦ by
      simp only [Term.sharp_bind] at hM ⊢
      exact ihB hM)
    (fun x _ _ _ _ ihB _ hM ↦ by
      simp only [Term.sharp_app, Term.sharp_bind] at hM
      exact Term.sharp_ge_two_subst (ihB hM) x)
    trivial
    (fun _ _ _ _ ↦ trivial)
  exact hall.1 h hM

private lemma Term.sharp_ge_two_parMulti {M N : Term} (hM : 2 ≤ M.sharp) (h : Term.ParMulti M N) :
    2 ≤ N.sharp := by
  induction h with
  | refl => exact hM
  | tail _ hstep ih => exact Term.sharp_ge_two_parStep ih hstep

private lemma Term.sharp_le_one_and_noStarArg_parStep {M N : Term} (h : Term.ParStep M N) :
    (M.NoStarArg → N.NoStarArg) ∧ (M.NoStarArg → M.sharp ≤ 1 → N.sharp ≤ 1) := by
  have hall := Term.parStep_and_restr_rec
    (motive₁ := fun M N ↦
      (M.NoStarArg → N.NoStarArg) ∧ (M.NoStarArg → M.sharp ≤ 1 → N.sharp ≤ 1))
    (motive₂ := fun ρ ρ' ↦ (∀ a ∈ ρ, a.NoStarArg) → ∀ b ∈ ρ', b.NoStarArg)
    (fun _ ↦ ⟨fun hns ↦ hns, fun _ hM ↦ hM⟩)
    (fun _ ↦ ⟨fun hns ↦ hns, fun _ hM ↦ hM⟩)
    (fun _ _ ihA ihB ↦
      ⟨fun hns ↦ by
        simp only [Term.noStarArg_app_iff] at hns ⊢
        exact ⟨ihA.1 hns.1, ihB.1 hns.2.1, ihB.2 hns.2.1 hns.2.2⟩,
       fun hns hM ↦ by
        simp only [Term.noStarArg_app_iff] at hns
        simp only [Term.sharp_app] at hM ⊢
        exact ihA.2 hns.1 hM⟩)
    (fun _ _ _ _ _ ihρ ihA ihB ↦
      ⟨fun hns ↦ by
        simp only [Term.noStarArg_bind_iff] at hns ⊢
        exact ⟨ihρ hns.1, ihA.1 hns.2.1, ihB.1 hns.2.2⟩,
       fun hns hM ↦ by
        simp only [Term.noStarArg_bind_iff] at hns
        simp only [Term.sharp_bind] at hM ⊢
        exact ihB.2 hns.2.2 hM⟩)
    (fun x _ _ _ _ ihB ihC ↦
      ⟨fun hns ↦ by
        simp only [Term.noStarArg_app_iff, Term.noStarArg_bind_iff] at hns
        exact Term.noStarArg_subst (ihB.1 hns.1.2.2) (ihC.1 hns.2.1)
          (ihC.2 hns.2.1 hns.2.2) x,
       fun hns hM ↦ by
        simp only [Term.noStarArg_app_iff, Term.noStarArg_bind_iff] at hns
        simp only [Term.sharp_app, Term.sharp_bind] at hM
        exact Term.sharp_le_one_subst (ihB.2 hns.1.2.2 hM) (ihC.2 hns.2.1 hns.2.2) x⟩)
    (fun _ _ hb ↦ by simp at hb)
    (fun _ _ iha ihρ hρ b hb ↦ by
      rcases Finset.mem_insert.mp hb with rfl | hb'
      · exact iha.1 (hρ _ (Finset.mem_insert_self _ _))
      · exact ihρ (fun c hc ↦ hρ c (Finset.mem_insert_of_mem hc)) b hb')
  exact hall.1 h

private lemma Term.sharp_le_one_parMulti {M N : Term} (hns : M.NoStarArg) (hM : M.sharp ≤ 1)
    (h : Term.ParMulti M N) : N.sharp ≤ 1 := by
  have aux : N.sharp ≤ 1 ∧ N.NoStarArg := by
    induction h with
    | refl => exact ⟨hM, hns⟩
    | tail _ hstep ih =>
      have hp := Term.sharp_le_one_and_noStarArg_parStep hstep
      exact ⟨hp.2 ih.2 ih.1, hp.1 ih.2⟩
  exact aux.1

theorem RestrSat.sharp_eq_of_noStarArg {Γ : RContext} {B C : Term}
    (hΓ : ∀ γ ∈ Γ, ∀ a ∈ γ.restr, a.NoBox ∧ a.NoStarArg ∧ a.sharp ≤ 1)
    (hBnb : B.NoBox) (hBns : B.NoStarArg) (hCnb : C.NoBox) (hCns : C.NoStarArg)
    (hsat : RestrSat Γ B {C}) : B.sharp = 2 ↔ C.sharp = 2 := by
  have aux : ∀ n : ℕ, ∀ Γ : RContext, ∀ B C : Term, Γ.length = n →
      (∀ γ ∈ Γ, ∀ a ∈ γ.restr, a.NoBox ∧ a.NoStarArg ∧ a.sharp ≤ 1) →
      B.NoBox → B.NoStarArg → C.NoBox → C.NoStarArg → RestrSat Γ B {C} →
      (B.sharp = 2 → C.sharp ≤ 1 → False) ∧ (B.sharp ≤ 1 → C.sharp = 2 → False) := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro Γ B C hlen hΓ hBnb hBns hCnb hCns hsat
      cases Γ with
      | nil =>
        have hconv := restrSat_nil_singleton_iff.mp hsat
        rcases Term.betaConv_iff_joinable_parStep.mp hconv with ⟨K, hBK, hCK⟩
        refine ⟨fun hB2 hC1 ↦ ?_, fun hB1 hC2 ↦ ?_⟩
        · have hK2 := Term.sharp_ge_two_parMulti (by omega) hBK
          have hK1 := Term.sharp_le_one_parMulti hCns hC1 hCK
          omega
        · have hK1 := Term.sharp_le_one_parMulti hBns hB1 hBK
          have hK2 := Term.sharp_ge_two_parMulti (by omega) hCK
          omega
      | cons γ Γ =>
        rcases restrSat_cons_iff.mp hsat with ⟨_, hsub⟩
        obtain ⟨a, ha⟩ := γ.nonempty
        obtain ⟨ha_nb, ha_ns, ha_sh⟩ := hΓ γ List.mem_cons_self a ha
        have hs := hsub a ha
        rw [Restriction.subst_def, Finset.image_singleton] at hs
        have hlt : (RContext.subst Γ γ.var a).length < n := by
          rw [RContext.subst_def, List.length_map, ← hlen]; simp
        have hΓ' : ∀ γ' ∈ RContext.subst Γ γ.var a,
            ∀ b ∈ γ'.restr, b.NoBox ∧ b.NoStarArg ∧ b.sharp ≤ 1 := by
          intro γ' hγ' b hb
          rw [RContext.subst_def] at hγ'
          rcases List.mem_map.mp hγ' with ⟨γ₀, hγ₀, rfl⟩
          rw [RDecl.subst_restr, Restriction.mem_subst_iff] at hb
          rcases hb with ⟨b₀, hb₀, rfl⟩
          obtain ⟨hb0nb, hb0ns, hb0sh⟩ := hΓ γ₀ (List.mem_cons_of_mem _ hγ₀) b₀ hb₀
          exact ⟨Term.noBox_subst hb0nb ha_nb γ.var,
            Term.noStarArg_subst hb0ns ha_ns ha_sh γ.var,
            Term.sharp_le_one_subst hb0sh ha_sh γ.var⟩
        have hrec := ih _ hlt _ (B.subst γ.var a) (C.subst γ.var a) rfl hΓ'
          (Term.noBox_subst hBnb ha_nb γ.var) (Term.noStarArg_subst hBns ha_ns ha_sh γ.var)
          (Term.noBox_subst hCnb ha_nb γ.var) (Term.noStarArg_subst hCns ha_ns ha_sh γ.var) hs
        refine ⟨fun hB2 hC1 ↦ ?_, fun hB1 hC2 ↦ ?_⟩
        · have hB2' : (B.subst γ.var a).sharp = 2 := by
            have hge := Term.sharp_ge_two_subst (M := B) (N := a) (by omega) γ.var
            have hle := Term.sharp_le_two_of_noBox (Term.noBox_subst hBnb ha_nb γ.var)
            omega
          exact hrec.1 hB2' (Term.sharp_le_one_subst hC1 ha_sh γ.var)
        · have hC2' : (C.subst γ.var a).sharp = 2 := by
            have hge := Term.sharp_ge_two_subst (M := C) (N := a) (by omega) γ.var
            have hle := Term.sharp_le_two_of_noBox (Term.noBox_subst hCnb ha_nb γ.var)
            omega
          exact hrec.2 (Term.sharp_le_one_subst hB1 ha_sh γ.var) hC2'
  have hdisj := aux Γ.length Γ B C rfl hΓ hBnb hBns hCnb hCns hsat
  have hBle := Term.sharp_le_two_of_noBox hBnb
  have hCle := Term.sharp_le_two_of_noBox hCnb
  constructor
  · intro hB2
    by_contra hne
    exact hdisj.1 hB2 (by omega)
  · intro hC2
    by_contra hne
    exact hdisj.2 (by omega) hC2

end

end Papers.arxiv_2405_00440
