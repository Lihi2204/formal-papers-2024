module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: G. Pantelis, "RA: A machine based rational
   agent, Part 2, Preliminary test", arXiv:2405.16613, https://arxiv.org/abs/2405.16613.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Finite.Defs
public import Papers.arxiv_2405_16613.Defs

import Mathlib.Data.Set.Finite.List
import Mathlib.Logic.Function.Basic

/-!
# Soundness and Derived-Rule Admissibility for PECR

Establishes the metatheory of the PECR derivation calculus defined in
`Papers.arxiv_2405_16613.Defs` for G. Pantelis, *RA: A machine based rational agent, Part 2,
Preliminary test* (`arXiv:2405.16613`).

## Main results

- `Derives.inVarsIn`: every derivable conclusion is input-variable closed in its context.
- `derives_sound`: semantic soundness of `Derives Ax` on every bounded machine `{0, …, mnat}`.
- `Derives.applyDerived`: full substitution and theorem-reuse admissibility over any infinite
  variable supply `[Infinite V]`.
- `Derives.dcr2_le`, `Derives.dcr2_trich`: disjunction contraction rules (`dcr2`, Section 8 /
  Appendix A2).
-/

public section

namespace Papers.arxiv_2405_16613

private lemma forall₂_mem_left {α β : Type*} {R : α → β → Prop} {l₁ : List α} {l₂ : List β}
    (h : List.Forall₂ R l₁ l₂) {a : α} (ha : a ∈ l₁) : ∃ b ∈ l₂, R a b := by
  induction h with
  | nil => cases ha
  | cons hr _ ih =>
      rcases List.mem_cons.mp ha with rfl | ha'
      · exact ⟨_, List.mem_cons_self, hr⟩
      · rcases ih ha' with ⟨b, hb, hrb⟩
        exact ⟨b, List.mem_cons_of_mem _ hb, hrb⟩

private lemma forall₂_append_self {α β : Type*} {R : α → β → Prop}
    {l₁ l₁' : List α} {l₂ l₂' : List β}
    (h1 : List.Forall₂ R l₁ l₂) (h2 : List.Forall₂ R l₁' l₂') :
    List.Forall₂ R (l₁ ++ l₁') (l₂ ++ l₂') := by
  induction h1 with
  | nil => exact h2
  | cons hr _ ih => exact .cons hr ih

/-- Every derivable conclusion has all its input variables already in the premise context `Γ`. -/
theorem Derives.inVarsIn {V : Type*} {Ax : Set (IEP V)} {Γ : List (Atom V)} {C : Conclusion V}
    (h : Derives Ax Γ C) : C.InVarsIn Γ := by
  induction h with
  | assump ha =>
      rw [Conclusion.inVarsIn_iff]
      intro v hv
      exact Program.mem_vars_iff.mpr ⟨_, ha, Atom.mem_vars_of_mem_inVars hv⟩
  | iot ha ht =>
      rw [Conclusion.inVarsIn_iff]
      intro v hv
      simp only [Conclusion.inVars_atom, Atom.inVars_typen] at hv
      exact Program.mem_vars_iff.mpr ⟨_, ha, Atom.mem_vars_of_mem_allTerms ht hv⟩
  | @sr1 Γ s t a a' heq ha hstep _ =>
      rw [Conclusion.inVarsIn_iff]
      have hterm : ∀ {u u' v}, Term.Sr1Equiv s t u u' → u ∈ a.inTerms → v ∈ u'.vars →
          v ∈ Program.vars Γ := by
        intro u u' v hsu hu hv
        rw [Term.sr1Equiv_iff] at hsu
        rcases hsu with h1 | ⟨h1, h2⟩
        · rw [h1] at hv
          exact Program.mem_vars_iff.mpr ⟨a, ha,
            Atom.mem_vars_of_mem_inVars (List.mem_flatMap.mpr ⟨u, hu, hv⟩)⟩
        · rw [h2] at hv
          exact Program.mem_vars_iff.mpr ⟨.eqn s t, heq, by simp [hv]⟩
      cases hstep with
      | typen hx =>
          intro v hv
          simp only [Conclusion.inVars_atom, Atom.inVars_typen] at hv
          exact hterm hx (by simp) hv
      | eqn hx hy =>
          intro v hv; simp only [Conclusion.inVars_atom, Atom.inVars_eqn, List.mem_append] at hv
          exact hv.elim (hterm hx (by simp)) (hterm hy (by simp))
      | lt hx hy =>
          intro v hv; simp only [Conclusion.inVars_atom, Atom.inVars_lt, List.mem_append] at hv
          exact hv.elim (hterm hx (by simp)) (hterm hy (by simp))
      | add hx hy =>
          intro v hv; simp only [Conclusion.inVars_atom, Atom.inVars_add, List.mem_append] at hv
          exact hv.elim (hterm hx (by simp)) (hterm hy (by simp))
      | mult hx hy =>
          intro v hv; simp only [Conclusion.inVars_atom, Atom.inVars_mult, List.mem_append] at hv
          exact hv.elim (hterm hx (by simp)) (hterm hy (by simp))
      | le hx hy =>
          intro v hv; simp only [Conclusion.inVars_atom, Atom.inVars_le, List.mem_append] at hv
          exact hv.elim (hterm hx (by simp)) (hterm hy (by simp))
      | trich hx hy =>
          intro v hv; simp only [Conclusion.inVars_atom, Atom.inVars_trich, List.mem_append] at hv
          exact hv.elim (hterm hx (by simp)) (hterm hy (by simp))
  | @applyIEP Γ e σ p' C' _ hwf hp hsub hc _ =>
      rw [Conclusion.inVarsIn_iff]
      intro w hw
      rw [IEP.wellFormed_iff, Conclusion.inVarsIn_iff] at hwf
      cases e with
      | mk _ _ =>
          cases hc with
          | falsum => simp only [Conclusion.inVars_falsum, List.not_mem_nil] at hw
          | atom ha =>
              rcases ha.exists_mem_inVars hw with ⟨v, hv, hvw⟩
              rcases Program.mem_vars_iff.mp (hwf.1 v hv) with ⟨b, hb, hvb⟩
              rcases forall₂_mem_left hp hb with ⟨b', hb', hbb'⟩
              exact Program.mem_vars_iff.mpr ⟨b', hsub b' hb', hbb'.mem_vars_of_mem hvb hvw⟩
  | cut _ _ hclosed _ => exact hclosed
  | exfalso _ hclosed => exact hclosed
  | @elim_le Γ a b C hle _ _ ih_lt _ =>
      rw [Conclusion.inVarsIn_iff] at ih_lt ⊢
      intro v hv
      have h1 := ih_lt v hv
      rw [Program.vars_append, List.mem_append] at h1
      rcases h1 with h1 | h1
      · exact h1
      · exact Program.mem_vars_iff.mpr ⟨.le a b, hle, by simpa using h1⟩
  | @elim_trich Γ a b C htr _ _ ih_lt _ =>
      rw [Conclusion.inVarsIn_iff] at ih_lt ⊢
      intro v hv
      have h1 := ih_lt v hv
      rw [Program.vars_append, List.mem_append] at h1
      rcases h1 with h1 | h1
      · exact h1
      · simp only [Program.vars_cons, Program.vars_nil, Atom.vars_lt, List.append_nil,
          List.mem_append] at h1
        exact Program.mem_vars_iff.mpr ⟨.trich a b, htr, by
          simp only [Atom.vars_trich, List.mem_append]
          exact h1.symm⟩

private lemma sr1Equiv_eval {V : Type*} {mnat : ℕ} {ρ : V → ℕ} {s t u u' : Term V}
    (heq : s.eval mnat ρ = t.eval mnat ρ) (h : Term.Sr1Equiv s t u u') :
    u'.eval mnat ρ = u.eval mnat ρ := by
  rw [Term.sr1Equiv_iff] at h
  rcases h with rfl | ⟨rfl, rfl⟩
  · rfl
  · exact heq.symm

private lemma valid_falsum_of_branch {V : Type*} {mnat : ℕ} {Γ : List (Atom V)} {b : Atom V}
    (hbranch : (IEP.mk (Γ ++ [b]) .falsum).Valid mnat)
    {ρ : V → ℕ} (hρ : Program.Holds mnat ρ Γ) (hb : b.Holds mnat ρ) : False := by
  rw [IEP.valid_falsum_iff] at hbranch
  refine hbranch ρ ?_
  rw [Program.holds_iff] at hρ ⊢
  intro a ha
  rw [List.mem_append, List.mem_singleton] at ha
  exact ha.elim (hρ a) (fun r ↦ r ▸ hb)

private lemma valid_atom_of_branch {V : Type*} {mnat : ℕ} {Γ : List (Atom V)} {b c : Atom V}
    (hbranch : (IEP.mk (Γ ++ [b]) (.atom c)).Valid mnat)
    {ρ : V → ℕ} (hρ : Program.Holds mnat ρ Γ) (hb : b.Holds mnat ρ) :
    ∃ ρ' : V → ℕ, (∀ v ∈ Program.vars Γ, ρ' v = ρ v) ∧
      Program.Holds mnat ρ' (Γ ++ [c]) := by
  rw [IEP.valid_atom_iff] at hbranch
  have hρb : Program.Holds mnat ρ (Γ ++ [b]) := by
    rw [Program.holds_iff] at hρ ⊢
    intro a ha
    rw [List.mem_append, List.mem_singleton] at ha
    exact ha.elim (hρ a) (fun r ↦ r ▸ hb)
  rcases hbranch ρ hρb with ⟨ρ', hag, hhold⟩
  refine ⟨ρ', fun v hv ↦ hag v (by simp [hv]), ?_⟩
  rw [Program.holds_iff] at hhold ⊢
  intro a ha
  rw [List.mem_append, List.mem_singleton] at ha
  rcases ha with ha | rfl
  · exact hhold a (by simp [ha])
  · exact hhold a (by simp)

/-- **Soundness of PECR (`derives_sound`)**: If every axiom in `Ax` is semantically valid on a
machine with maximum number `mnat`, then every IEP derivable in `Derives Ax` is semantically
valid on `mnat`. -/
theorem derives_sound {V : Type*} {Ax : Set (IEP V)} {mnat : ℕ}
    (hAx : ∀ e ∈ Ax, e.Valid mnat) {Γ : List (Atom V)} {C : Conclusion V}
    (h : Derives Ax Γ C) : (IEP.mk Γ C).Valid mnat := by
  classical
  induction h with
  | assump ha =>
      exact IEP.valid_of_holds (fun ρ hp ↦ (Program.holds_iff mnat ρ _).mp hp _ ha)
  | iot ha ht =>
      exact IEP.valid_of_holds (fun ρ hp ↦
        Atom.holds_typen_of_mem_allTerms ((Program.holds_iff mnat ρ _).mp hp _ ha) ht)
  | @sr1 Γ s t a a' heq ha hstep hfresh =>
      have hinVars : (Conclusion.atom a').InVarsIn Γ :=
        (Derives.sr1 (Ax := Ax) heq ha hstep hfresh).inVarsIn
      rw [Conclusion.inVarsIn_iff] at hinVars
      rw [Conclusion.freshFor_iff] at hfresh
      cases hstep with
      | typen hx =>
          refine IEP.valid_of_holds (fun ρ hp ↦ ?_)
          have he := (Atom.holds_eqn_iff mnat ρ s t).mp ((Program.holds_iff mnat ρ Γ).mp hp _ heq)
          have hb := (Atom.holds_typen_iff mnat ρ _).mp ((Program.holds_iff mnat ρ Γ).mp hp _ ha)
          rw [Atom.holds_typen_iff, sr1Equiv_eval he.2.2 hx]; exact hb
      | eqn hx hy =>
          refine IEP.valid_of_holds (fun ρ hp ↦ ?_)
          have he := (Atom.holds_eqn_iff mnat ρ s t).mp ((Program.holds_iff mnat ρ Γ).mp hp _ heq)
          have hb := (Atom.holds_eqn_iff mnat ρ _ _).mp ((Program.holds_iff mnat ρ Γ).mp hp _ ha)
          rw [Atom.holds_eqn_iff, sr1Equiv_eval he.2.2 hx, sr1Equiv_eval he.2.2 hy]; exact hb
      | lt hx hy =>
          refine IEP.valid_of_holds (fun ρ hp ↦ ?_)
          have he := (Atom.holds_eqn_iff mnat ρ s t).mp ((Program.holds_iff mnat ρ Γ).mp hp _ heq)
          have hb := (Atom.holds_lt_iff mnat ρ _ _).mp ((Program.holds_iff mnat ρ Γ).mp hp _ ha)
          rw [Atom.holds_lt_iff, sr1Equiv_eval he.2.2 hx, sr1Equiv_eval he.2.2 hy]; exact hb
      | @add x x' y y' c c' hx hy =>
          have hc' : c' ∉ Program.vars Γ := hfresh c' rfl
          refine IEP.valid_add_fresh hc' (fun hm ↦ hc' (hinVars c' (by simp [hm])))
            (fun hm ↦ hc' (hinVars c' (by simp [hm]))) ?_
          intro ρ hp
          have he := (Atom.holds_eqn_iff mnat ρ s t).mp ((Program.holds_iff mnat ρ Γ).mp hp _ heq)
          have hb := (Atom.holds_add_iff mnat ρ x y c).mp ((Program.holds_iff mnat ρ Γ).mp hp _ ha)
          rw [sr1Equiv_eval he.2.2 hx, sr1Equiv_eval he.2.2 hy]
          exact ⟨hb.1, hb.2.1, hb.2.2.2.symm ▸ hb.2.2.1⟩
      | @mult x x' y y' c c' hx hy =>
          have hc' : c' ∉ Program.vars Γ := hfresh c' rfl
          refine IEP.valid_mult_fresh hc' (fun hm ↦ hc' (hinVars c' (by simp [hm])))
            (fun hm ↦ hc' (hinVars c' (by simp [hm]))) ?_
          intro ρ hp
          have he := (Atom.holds_eqn_iff mnat ρ s t).mp ((Program.holds_iff mnat ρ Γ).mp hp _ heq)
          have hb := (Atom.holds_mult_iff mnat ρ x y c).mp ((Program.holds_iff mnat ρ Γ).mp hp _ ha)
          rw [sr1Equiv_eval he.2.2 hx, sr1Equiv_eval he.2.2 hy]
          exact ⟨hb.1, hb.2.1, hb.2.2.2.symm ▸ hb.2.2.1⟩
      | le hx hy =>
          refine IEP.valid_of_holds (fun ρ hp ↦ ?_)
          have he := (Atom.holds_eqn_iff mnat ρ s t).mp ((Program.holds_iff mnat ρ Γ).mp hp _ heq)
          have hb := (Atom.holds_le_iff mnat ρ _ _).mp ((Program.holds_iff mnat ρ Γ).mp hp _ ha)
          rw [Atom.holds_le_iff, sr1Equiv_eval he.2.2 hx, sr1Equiv_eval he.2.2 hy]; exact hb
      | trich hx hy =>
          refine IEP.valid_of_holds (fun ρ hp ↦ ?_)
          have he := (Atom.holds_eqn_iff mnat ρ s t).mp ((Program.holds_iff mnat ρ Γ).mp hp _ heq)
          have hb := (Atom.holds_trich_iff mnat ρ _ _).mp ((Program.holds_iff mnat ρ Γ).mp hp _ ha)
          rw [Atom.holds_trich_iff, sr1Equiv_eval he.2.2 hx, sr1Equiv_eval he.2.2 hy]; exact hb
  | @applyIEP Γ e σ p' C' he hwf hp hsub hc hfresh =>
      have hinVars : C'.InVarsIn Γ := (Derives.applyIEP he hwf hp hsub hc hfresh).inVarsIn
      rw [Conclusion.inVarsIn_iff] at hinVars
      rw [Conclusion.freshFor_iff] at hfresh
      rw [IEP.wellFormed_iff, Conclusion.inVarsIn_iff] at hwf
      have hev : e.Valid mnat := hAx e he
      have hprem : ∀ ρ : V → ℕ, Program.Holds mnat ρ Γ →
          Program.Holds mnat (fun v ↦ (σ v).eval mnat ρ) e.premise := by
        intro ρ hρ
        rw [Program.holds_iff] at hρ ⊢
        intro a ha
        rcases forall₂_mem_left hp ha with ⟨a', ha', haa'⟩
        exact (haa'.holds_iff mnat ρ).mp (hρ a' (hsub a' ha'))
      cases e with
      | mk eprem econc =>
          cases hc with
          | falsum =>
              rw [IEP.valid_falsum_iff] at hev ⊢
              intro ρ hρ
              exact hev (fun v ↦ (σ v).eval mnat ρ) (hprem ρ hρ)
          | @atom c c' hcc =>
              rw [IEP.valid_atom_iff] at hev
              cases hcc with
              | typen x =>
                  refine IEP.valid_of_holds (fun ρ hρ ↦ ?_)
                  rcases hev (fun v ↦ (σ v).eval mnat ρ) (hprem ρ hρ) with ⟨ρ₀', hag, hh⟩
                  have hc₀ := (Atom.holds_typen_iff mnat ρ₀' x).mp
                    ((Program.holds_iff mnat ρ₀' _).mp hh _ (by simp))
                  rw [Atom.holds_typen_iff, Term.eval_subst,
                    Term.eval_congr (fun v hv ↦ (hag v (hwf.1 v (by simpa))).symm)]
                  exact hc₀
              | eqn x y =>
                  refine IEP.valid_of_holds (fun ρ hρ ↦ ?_)
                  rcases hev (fun v ↦ (σ v).eval mnat ρ) (hprem ρ hρ) with ⟨ρ₀', hag, hh⟩
                  have hc₀ := (Atom.holds_eqn_iff mnat ρ₀' x y).mp
                    ((Program.holds_iff mnat ρ₀' _).mp hh _ (by simp))
                  rw [Atom.holds_eqn_iff, Term.eval_subst, Term.eval_subst,
                    Term.eval_congr (fun v hv ↦ (hag v (hwf.1 v (by simp [hv]))).symm),
                    Term.eval_congr (fun v hv ↦ (hag v (hwf.1 v (by simp [hv]))).symm)]
                  exact hc₀
              | lt x y =>
                  refine IEP.valid_of_holds (fun ρ hρ ↦ ?_)
                  rcases hev (fun v ↦ (σ v).eval mnat ρ) (hprem ρ hρ) with ⟨ρ₀', hag, hh⟩
                  have hc₀ := (Atom.holds_lt_iff mnat ρ₀' x y).mp
                    ((Program.holds_iff mnat ρ₀' _).mp hh _ (by simp))
                  rw [Atom.holds_lt_iff, Term.eval_subst, Term.eval_subst,
                    Term.eval_congr (fun v hv ↦ (hag v (hwf.1 v (by simp [hv]))).symm),
                    Term.eval_congr (fun v hv ↦ (hag v (hwf.1 v (by simp [hv]))).symm)]
                  exact hc₀
              | le x y =>
                  refine IEP.valid_of_holds (fun ρ hρ ↦ ?_)
                  rcases hev (fun v ↦ (σ v).eval mnat ρ) (hprem ρ hρ) with ⟨ρ₀', hag, hh⟩
                  have hc₀ := (Atom.holds_le_iff mnat ρ₀' x y).mp
                    ((Program.holds_iff mnat ρ₀' _).mp hh _ (by simp))
                  rw [Atom.holds_le_iff, Term.eval_subst, Term.eval_subst,
                    Term.eval_congr (fun v hv ↦ (hag v (hwf.1 v (by simp [hv]))).symm),
                    Term.eval_congr (fun v hv ↦ (hag v (hwf.1 v (by simp [hv]))).symm)]
                  exact hc₀
              | trich x y =>
                  refine IEP.valid_of_holds (fun ρ hρ ↦ ?_)
                  rcases hev (fun v ↦ (σ v).eval mnat ρ) (hprem ρ hρ) with ⟨ρ₀', hag, hh⟩
                  have hc₀ := (Atom.holds_trich_iff mnat ρ₀' x y).mp
                    ((Program.holds_iff mnat ρ₀' _).mp hh _ (by simp))
                  rw [Atom.holds_trich_iff, Term.eval_subst, Term.eval_subst,
                    Term.eval_congr (fun v hv ↦ (hag v (hwf.1 v (by simp [hv]))).symm),
                    Term.eval_congr (fun v hv ↦ (hag v (hwf.1 v (by simp [hv]))).symm)]
                  exact hc₀
              | add x y z z' _ =>
                  have hz' : z' ∉ Program.vars Γ := hfresh z' rfl
                  refine IEP.valid_add_fresh hz' (fun hm ↦ hz' (hinVars z' (by simp [hm])))
                    (fun hm ↦ hz' (hinVars z' (by simp [hm]))) ?_
                  intro ρ hρ
                  rcases hev (fun v ↦ (σ v).eval mnat ρ) (hprem ρ hρ) with ⟨ρ₀', hag, hh⟩
                  have hc₀ := (Atom.holds_add_iff mnat ρ₀' x y z).mp
                    ((Program.holds_iff mnat ρ₀' _).mp hh _ (by simp))
                  rw [Term.eval_subst, Term.eval_subst,
                    Term.eval_congr (fun v hv ↦ (hag v (hwf.1 v (by simp [hv]))).symm),
                    Term.eval_congr (fun v hv ↦ (hag v (hwf.1 v (by simp [hv]))).symm)]
                  exact ⟨hc₀.1, hc₀.2.1, hc₀.2.2.2.symm ▸ hc₀.2.2.1⟩
              | mult x y z z' _ =>
                  have hz' : z' ∉ Program.vars Γ := hfresh z' rfl
                  refine IEP.valid_mult_fresh hz' (fun hm ↦ hz' (hinVars z' (by simp [hm])))
                    (fun hm ↦ hz' (hinVars z' (by simp [hm]))) ?_
                  intro ρ hρ
                  rcases hev (fun v ↦ (σ v).eval mnat ρ) (hprem ρ hρ) with ⟨ρ₀', hag, hh⟩
                  have hc₀ := (Atom.holds_mult_iff mnat ρ₀' x y z).mp
                    ((Program.holds_iff mnat ρ₀' _).mp hh _ (by simp))
                  rw [Term.eval_subst, Term.eval_subst,
                    Term.eval_congr (fun v hv ↦ (hag v (hwf.1 v (by simp [hv]))).symm),
                    Term.eval_congr (fun v hv ↦ (hag v (hwf.1 v (by simp [hv]))).symm)]
                  exact ⟨hc₀.1, hc₀.2.1, hc₀.2.2.2.symm ▸ hc₀.2.2.1⟩
  | @cut Γ a C _ _ _ _ iha ihnext =>
      rw [IEP.valid_atom_iff] at iha
      cases C with
      | falsum =>
          rw [IEP.valid_falsum_iff] at ihnext ⊢
          intro ρ hρ
          rcases iha ρ hρ with ⟨ρ₁, _, hρ₁⟩
          exact ihnext ρ₁ hρ₁
      | atom c =>
          rw [IEP.valid_atom_iff] at ihnext ⊢
          intro ρ hρ
          rcases iha ρ hρ with ⟨ρ₁, hagree₁, hρ₁⟩
          rcases ihnext ρ₁ hρ₁ with ⟨ρ₂, hagree₂, hρ₂⟩
          refine ⟨ρ₂, fun v hv ↦ (hagree₂ v (by simp [hv])).trans (hagree₁ v hv), ?_⟩
          rw [Program.holds_iff] at hρ₂ ⊢
          intro b hb
          rw [List.mem_append, List.mem_singleton] at hb
          rcases hb with hb | rfl
          · exact hρ₂ b (by simp [hb])
          · exact hρ₂ b (by simp)
  | @exfalso Γ C _ _ ihf =>
      rw [IEP.valid_falsum_iff] at ihf
      cases C with
      | falsum => rw [IEP.valid_falsum_iff]; exact ihf
      | atom _ =>
          rw [IEP.valid_atom_iff]
          intro ρ hρ; exact False.elim (ihf ρ hρ)
  | @elim_le Γ a b C hle _ _ ih_lt ih_eq =>
      cases C with
      | falsum =>
          rw [IEP.valid_falsum_iff]
          intro ρ hρ
          have hle_h := (Program.holds_iff mnat ρ Γ).mp hρ _ hle
          rcases (Atom.holds_le_disj_iff mnat ρ a b).mp hle_h with hlt | heq
          · exact valid_falsum_of_branch ih_lt hρ hlt
          · exact valid_falsum_of_branch ih_eq hρ heq
      | atom c =>
          rw [IEP.valid_atom_iff]
          intro ρ hρ
          have hle_h := (Program.holds_iff mnat ρ Γ).mp hρ _ hle
          rcases (Atom.holds_le_disj_iff mnat ρ a b).mp hle_h with hlt | heq
          · exact valid_atom_of_branch ih_lt hρ hlt
          · exact valid_atom_of_branch ih_eq hρ heq
  | @elim_trich Γ a b C htr _ _ ih_lt ih_le =>
      cases C with
      | falsum =>
          rw [IEP.valid_falsum_iff]
          intro ρ hρ
          have htr_h := (Program.holds_iff mnat ρ Γ).mp hρ _ htr
          rcases (Atom.holds_trich_disj_iff mnat ρ a b).mp htr_h with hlt | hle
          · exact valid_falsum_of_branch ih_lt hρ hlt
          · exact valid_falsum_of_branch ih_le hρ hle
      | atom c =>
          rw [IEP.valid_atom_iff]
          intro ρ hρ
          have htr_h := (Program.holds_iff mnat ρ Γ).mp hρ _ htr
          rcases (Atom.holds_trich_disj_iff mnat ρ a b).mp htr_h with hlt | hle
          · exact valid_atom_of_branch ih_lt hρ hlt
          · exact valid_atom_of_branch ih_le hρ hle

private lemma sr1Step_subst {V : Type*} {σ : V → Term V} {s t : Term V} {a a' b b' : Atom V}
    (hstep : Atom.Sr1Step s t a b) (ha : Atom.SubstApplies σ a a')
    (hb : Atom.SubstApplies σ b b') :
    Atom.Sr1Step (s.subst σ) (t.subst σ) a' b' := by
  have heq : ∀ {u u'}, Term.Sr1Equiv s t u u' →
      Term.Sr1Equiv (s.subst σ) (t.subst σ) (u.subst σ) (u'.subst σ) := by
    intro u u' h
    rw [Term.sr1Equiv_iff] at h ⊢
    rcases h with rfl | ⟨rfl, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨rfl, rfl⟩
  cases hstep with
  | typen hx => cases ha; cases hb; exact .typen (heq hx)
  | eqn hx hy => cases ha; cases hb; exact .eqn (heq hx) (heq hy)
  | lt hx hy => cases ha; cases hb; exact .lt (heq hx) (heq hy)
  | add hx hy => cases ha; cases hb; exact .add (heq hx) (heq hy)
  | mult hx hy => cases ha; cases hb; exact .mult (heq hx) (heq hy)
  | le hx hy => cases ha; cases hb; exact .le (heq hx) (heq hy)
  | trich hx hy => cases ha; cases hb; exact .trich (heq hx) (heq hy)

private lemma substApplies_mem_allTerms {V : Type*} {σ : V → Term V} {a a' : Atom V} {t : Term V}
    (h : Atom.SubstApplies σ a a') (ht : t ∈ a.allTerms) : t.subst σ ∈ a'.allTerms := by
  cases h with
  | typen x =>
      simp only [Atom.allTerms_typen, List.mem_singleton] at ht ⊢; subst ht; rfl
  | eqn x y =>
      simp only [Atom.allTerms_eqn, List.mem_cons, List.not_mem_nil, or_false] at ht ⊢
      rcases ht with rfl | rfl <;> simp
  | lt x y =>
      simp only [Atom.allTerms_lt, List.mem_cons, List.not_mem_nil, or_false] at ht ⊢
      rcases ht with rfl | rfl <;> simp
  | add x y c c' hc =>
      simp only [Atom.allTerms_add, List.mem_cons, List.not_mem_nil, or_false] at ht ⊢
      rcases ht with rfl | rfl | rfl
      · simp
      · simp
      · simp [hc]
  | mult x y c c' hc =>
      simp only [Atom.allTerms_mult, List.mem_cons, List.not_mem_nil, or_false] at ht ⊢
      rcases ht with rfl | rfl | rfl
      · simp
      · simp
      · simp [hc]
  | le x y =>
      simp only [Atom.allTerms_le, List.mem_cons, List.not_mem_nil, or_false] at ht ⊢
      rcases ht with rfl | rfl <;> simp
  | trich x y =>
      simp only [Atom.allTerms_trich, List.mem_cons, List.not_mem_nil, or_false] at ht ⊢
      rcases ht with rfl | rfl <;> simp

private lemma exists_substApplies_of_outVar_none {V : Type*} (σ : V → Term V) {a : Atom V}
    (h : a.outVar? = none) : ∃ a' : Atom V, Atom.SubstApplies σ a a' ∧ a'.outVar? = none := by
  cases a with
  | typen x => exact ⟨.typen (x.subst σ), .typen x, rfl⟩
  | eqn x y => exact ⟨.eqn (x.subst σ) (y.subst σ), .eqn x y, rfl⟩
  | lt x y => exact ⟨.lt (x.subst σ) (y.subst σ), .lt x y, rfl⟩
  | le x y => exact ⟨.le (x.subst σ) (y.subst σ), .le x y, rfl⟩
  | trich x y => exact ⟨.trich (x.subst σ) (y.subst σ), .trich x y, rfl⟩
  | add _ _ _ => cases h
  | mult _ _ _ => cases h

private lemma exists_substApplies_of_outVar_some {V : Type*} (σ : V → Term V) {a : Atom V}
    {z z' : V} (h : a.outVar? = some z) (hz : σ z = .var z') :
    ∃ a' : Atom V, Atom.SubstApplies σ a a' ∧ a'.outVar? = some z' := by
  cases a with
  | add x y c =>
      simp only [Atom.outVar?_add, Option.some.injEq] at h
      subst h
      exact ⟨.add (x.subst σ) (y.subst σ) z', .add x y c z' hz, rfl⟩
  | mult x y c =>
      simp only [Atom.outVar?_mult, Option.some.injEq] at h
      subst h
      exact ⟨.mult (x.subst σ) (y.subst σ) z', .mult x y c z' hz, rfl⟩
  | typen _ => cases h
  | eqn _ _ => cases h
  | lt _ _ => cases h
  | le _ _ => cases h
  | trich _ _ => cases h

private lemma forall₂_substApplies_congr {V : Type*} {σ₁ σ₂ : V → Term V} {Δ Δ' : List (Atom V)}
    (h : List.Forall₂ (Atom.SubstApplies σ₁) Δ Δ')
    (heq : ∀ v ∈ Program.vars Δ, σ₁ v = σ₂ v) :
    List.Forall₂ (Atom.SubstApplies σ₂) Δ Δ' := by
  induction h with
  | nil => exact .nil
  | cons hab _ ih =>
      exact .cons (hab.congr (fun v hv ↦ heq v (by simp [hv])))
        (ih (fun v hv ↦ heq v (by simp [hv])))

private lemma substApplies_outVar_eq {V : Type*} {σ : V → Term V} {C C' : Conclusion V}
    (h : Conclusion.SubstApplies σ C C') {z' : V} (hz' : C'.outVar? = some z') :
    ∃ z : V, C.outVar? = some z ∧ σ z = .var z' := by
  cases h with
  | falsum => cases hz'
  | atom ha =>
      cases ha with
      | add _ _ c c' hc =>
          simp only [Conclusion.outVar?_atom, Atom.outVar?_add, Option.some.injEq] at hz'
          subst hz'; exact ⟨c, rfl, hc⟩
      | mult _ _ c c' hc =>
          simp only [Conclusion.outVar?_atom, Atom.outVar?_mult, Option.some.injEq] at hz'
          subst hz'; exact ⟨c, rfl, hc⟩
      | typen _ => cases hz'
      | eqn _ _ => cases hz'
      | lt _ _ => cases hz'
      | le _ _ => cases hz'
      | trich _ _ => cases hz'

private lemma substApplies_outVar_mem {V : Type*} {σ : V → Term V} {C C' : Conclusion V}
    (h : Conclusion.SubstApplies σ C C') {w w' : V}
    (hw : C.outVar? = some w) (hsw : σ w = .var w') : w' ∈ C'.vars := by
  cases h with
  | falsum => cases hw
  | atom ha =>
      cases ha with
      | add _ _ c c' hc =>
          simp only [Conclusion.outVar?_atom, Atom.outVar?_add, Option.some.injEq] at hw
          subst hw; rw [hsw] at hc; cases hc; simp
      | mult _ _ c c' hc =>
          simp only [Conclusion.outVar?_atom, Atom.outVar?_mult, Option.some.injEq] at hw
          subst hw; rw [hsw] at hc; cases hc; simp
      | typen _ => cases hw
      | eqn _ _ => cases hw
      | lt _ _ => cases hw
      | le _ _ => cases hw
      | trich _ _ => cases hw

private lemma substApplies_inVarsIn {V : Type*} {σ : V → Term V} {Δ Δ' Γ : List (Atom V)}
    {C C' : Conclusion V}
    (hp : List.Forall₂ (Atom.SubstApplies σ) Δ Δ')
    (hsub : ∀ a ∈ Δ', a ∈ Γ)
    (hc : Conclusion.SubstApplies σ C C')
    (hclosed : C.InVarsIn Δ) : C'.InVarsIn Γ := by
  rw [Conclusion.inVarsIn_iff] at hclosed ⊢
  intro w hw
  cases hc with
  | falsum => cases hw
  | atom ha =>
      rcases ha.exists_mem_inVars hw with ⟨v, hv, hvw⟩
      rcases Program.mem_vars_iff.mp (hclosed v hv) with ⟨b, hb, hvb⟩
      rcases forall₂_mem_left hp hb with ⟨b', hb', hbb'⟩
      exact Program.mem_vars_iff.mpr ⟨b', hsub b' hb', hbb'.mem_vars_of_mem hvb hvw⟩

private lemma substApplies_det {V : Type*} {σ : V → Term V} {x y₁ y₂ : Atom V}
    (h1 : Atom.SubstApplies σ x y₁) (h2 : Atom.SubstApplies σ x y₂) : y₁ = y₂ := by
  cases h1 with
  | typen _ => cases h2; rfl
  | eqn _ _ => cases h2; rfl
  | lt _ _ => cases h2; rfl
  | add _ _ _ _ hc1 => cases h2 with | add _ _ _ _ hc2 => rw [hc1] at hc2; cases hc2; rfl
  | mult _ _ _ _ hc1 => cases h2 with | mult _ _ _ _ hc2 => rw [hc1] at hc2; cases hc2; rfl
  | le _ _ => cases h2; rfl
  | trich _ _ => cases h2; rfl

private lemma forall₂_compose_mem {V : Type*} {σ τ : V → Term V} {ps p' Γ : List (Atom V)}
    (hp₀ : List.Forall₂ (Atom.SubstApplies τ) ps p')
    (hget_mem : ∀ a ∈ p', ∃ a' ∈ Γ, Atom.SubstApplies σ a a') :
    ∃ p'' : List (Atom V),
      List.Forall₂ (Atom.SubstApplies (fun v ↦ (τ v).subst σ)) ps p'' ∧
      (∀ a ∈ p'', a ∈ Γ) := by
  induction hp₀ with
  | nil => exact ⟨[], .nil, fun _ h ↦ nomatch h⟩
  | @cons x y xs ys hxy _ ih =>
      rcases hget_mem y (by simp) with ⟨y', hy'Γ, hyy'⟩
      rcases ih (fun a ha ↦ hget_mem a (by simp [ha])) with ⟨ys', hys', hys'Γ⟩
      refine ⟨y' :: ys', .cons (hxy.comp hyy') hys', ?_⟩
      intro a ha
      simp only [List.mem_cons] at ha
      exact ha.elim (fun r ↦ r ▸ hy'Γ) (hys'Γ a)

private lemma derives_subst_aux {V : Type*} [Infinite V] {Ax : Set (IEP V)}
    {Δ : List (Atom V)} {D : Conclusion V} (d : Derives Ax Δ D) :
    ∀ {Γ Δ' : List (Atom V)} {σ : V → Term V} {D' : Conclusion V},
      List.Forall₂ (Atom.SubstApplies σ) Δ Δ' →
      (∀ a ∈ Δ', a ∈ Γ) →
      Conclusion.SubstApplies σ D D' →
      (∀ z, D.outVar? = some z → z ∉ Program.vars Δ → ∀ z', σ z = .var z' → z' ∉ Program.vars Γ) →
      Derives Ax Γ D' := by
  classical
  induction d with
  | @assump Δ a ha =>
      intro Γ Δ' σ D' hp hsub hc _
      cases hc with
      | atom ha' =>
          rcases forall₂_mem_left hp ha with ⟨a₁, ha₁, h1⟩
          rw [substApplies_det ha' h1]
          exact .assump (hsub a₁ ha₁)
  | @iot Δ a t ha ht =>
      intro Γ Δ' σ D' hp hsub hc _
      cases hc with
      | atom ha' =>
          cases ha'
          rcases forall₂_mem_left hp ha with ⟨a₁, ha₁, h1⟩
          exact .iot (hsub a₁ ha₁) (substApplies_mem_allTerms h1 ht)
  | @sr1 Δ s t a b heq ha hstep hfresh =>
      intro Γ Δ' σ D' hp hsub hc hfr
      rw [Conclusion.freshFor_iff] at hfresh
      cases hc with
      | atom hb' =>
          rcases forall₂_mem_left hp heq with ⟨eq', heq', hsub_eq⟩
          cases hsub_eq
          rcases forall₂_mem_left hp ha with ⟨a', ha', hsub_a⟩
          refine .sr1 (hsub _ heq') (hsub _ ha') (sr1Step_subst hstep hsub_a hb') ?_
          rw [Conclusion.freshFor_iff]
          intro z' hz'
          rcases substApplies_outVar_eq (.atom hb') hz' with ⟨z, hz, hsz⟩
          exact hfr z hz (hfresh z hz) z' hsz
  | @applyIEP Δ e τ p' C' he hwf hp₀ hsub₀ hc₀ hfresh₀ =>
      intro Γ Δ' σ D' hp hsub hc hfr
      rw [Conclusion.freshFor_iff] at hfresh₀
      have hget_mem : ∀ a ∈ p', ∃ a' ∈ Γ, Atom.SubstApplies σ a a' := by
        intro a ha
        rcases forall₂_mem_left hp (hsub₀ a ha) with ⟨a', ha', haa'⟩
        exact ⟨a', hsub a' ha', haa'⟩
      rcases forall₂_compose_mem hp₀ hget_mem with ⟨p'', hp'', hp''Γ⟩
      refine .applyIEP he hwf hp'' hp''Γ (hc₀.comp hc) ?_
      rw [Conclusion.freshFor_iff]
      intro z' hz'
      rcases substApplies_outVar_eq hc hz' with ⟨z, hz, hsz⟩
      exact hfr z hz (hfresh₀ z hz) z' hsz
  | @cut Δ a D ha hfresh hclosed hnext iha ihnext =>
      intro Γ Δ' σ D' hp hsub hc hfr
      rw [Conclusion.freshFor_iff] at hfresh
      have hclosed' : D'.InVarsIn Γ := substApplies_inVarsIn hp hsub hc hclosed
      cases hout : a.outVar? with
      | none =>
          rcases exists_substApplies_of_outVar_none σ hout with ⟨a', ha', ha'out⟩
          have hfa' : (Conclusion.atom a').FreshFor Γ := by
            rw [Conclusion.freshFor_iff]
            intro z hz; rw [Conclusion.outVar?_atom, ha'out] at hz; cases hz
          have hda' : Derives Ax Γ (.atom a') :=
            iha hp hsub (.atom ha') (fun z hz ↦ by
              rw [Conclusion.outVar?_atom, hout] at hz; cases hz)
          have hsub_ext : ∀ b ∈ Δ' ++ [a'], b ∈ Γ ++ [a'] := by
            intro b hb
            rw [List.mem_append, List.mem_singleton] at hb ⊢
            exact hb.elim (fun h1 ↦ Or.inl (hsub b h1)) Or.inr
          have hvars_a' : ∀ v ∈ a'.vars, v ∈ Program.vars Γ := by
            intro v hv
            have hin_a' := substApplies_inVarsIn hp hsub (.atom ha') ha.inVarsIn
            rw [Conclusion.inVarsIn_iff] at hin_a'
            have hv_in : v ∈ a'.inVars := by
              cases a' with
              | typen _ | eqn _ _ | lt _ _ | le _ _ | trich _ _ => exact hv
              | add _ _ _ => cases ha'out
              | mult _ _ _ => cases ha'out
            exact hin_a' v hv_in
          have hfr_ext : ∀ z, D.outVar? = some z → z ∉ Program.vars (Δ ++ [a]) →
              ∀ z', σ z = .var z' → z' ∉ Program.vars (Γ ++ [a']) := by
            intro z hz hznot z' hsz hz'mem
            have hzΔ : z ∉ Program.vars Δ := fun hm ↦ hznot (by simp [hm])
            rw [Program.vars_append, Program.vars_cons, Program.vars_nil, List.append_nil,
              List.mem_append] at hz'mem
            exact hz'mem.elim (hfr z hz hzΔ z' hsz)
              (fun hm ↦ hfr z hz hzΔ z' hsz (hvars_a' z' hm))
          exact .cut hda' hfa' hclosed'
            (ihnext (forall₂_append_self hp (.cons ha' .nil)) hsub_ext hc hfr_ext)
      | some z =>
          have hzΔ : z ∉ Program.vars Δ := hfresh z hout
          by_cases hDz : D.outVar? = some z
          · cases hc with
            | falsum => cases hDz
            | @atom d d' hdd' =>
                have hex : ∃ z', σ z = .var z' := by
                  cases hdd' with
                  | add _ _ c c' hsc =>
                      simp only [Conclusion.outVar?_atom, Atom.outVar?_add,
                        Option.some.injEq] at hDz
                      subst hDz; exact ⟨c', hsc⟩
                  | mult _ _ c c' hsc =>
                      simp only [Conclusion.outVar?_atom, Atom.outVar?_mult,
                        Option.some.injEq] at hDz
                      subst hDz; exact ⟨c', hsc⟩
                  | typen _ => cases hDz
                  | eqn _ _ => cases hDz
                  | lt _ _ => cases hDz
                  | le _ _ => cases hDz
                  | trich _ _ => cases hDz
                rcases hex with ⟨z', hsz⟩
                have hz'Γ : z' ∉ Program.vars Γ := hfr z hDz hzΔ z' hsz
                rcases exists_substApplies_of_outVar_some σ hout hsz with ⟨a', ha', ha'out⟩
                have hfa' : (Conclusion.atom a').FreshFor Γ := by
                  rw [Conclusion.freshFor_iff]
                  intro w hw; rw [Conclusion.outVar?_atom, ha'out] at hw; cases hw; exact hz'Γ
                have hda' : Derives Ax Γ (.atom a') :=
                  iha hp hsub (.atom ha') (fun w hw _ w' hsw ↦ by
                    rw [Conclusion.outVar?_atom, hout] at hw; cases hw
                    rw [hsz] at hsw; cases hsw; exact hz'Γ)
                have hsub_ext : ∀ b ∈ Δ' ++ [a'], b ∈ Γ ++ [a'] := by
                  intro b hb
                  rw [List.mem_append, List.mem_singleton] at hb ⊢
                  exact hb.elim (fun h1 ↦ Or.inl (hsub b h1)) Or.inr
                have hfr_ext : ∀ w, (Conclusion.atom d).outVar? = some w →
                    w ∉ Program.vars (Δ ++ [a]) → ∀ w', σ w = .var w' →
                    w' ∉ Program.vars (Γ ++ [a']) := by
                  intro w hw hwnot
                  rw [hDz] at hw; cases hw
                  exact False.elim (hwnot (by simp [Atom.mem_vars_of_outVar? hout]))
                exact .cut hda' hfa' hclosed'
                  (ihnext (forall₂_append_self hp (.cons ha' .nil)) hsub_ext
                    (.atom hdd') hfr_ext)
          · have hzD : z ∉ D.vars := by
              rw [Conclusion.inVarsIn_iff] at hclosed
              intro hmem
              cases D with
              | falsum => cases hmem
              | atom d =>
                  cases d with
                  | typen _ | eqn _ _ | lt _ _ | le _ _ | trich _ _ =>
                      exact hzΔ (hclosed z hmem)
                  | add x y c =>
                      simp only [Conclusion.vars_atom, Atom.vars_add, List.mem_append,
                        List.mem_singleton] at hmem
                      rcases hmem with (h1 | h2) | rfl
                      · exact hzΔ (hclosed z (by simp [h1]))
                      · exact hzΔ (hclosed z (by simp [h2]))
                      · exact hDz rfl
                  | mult x y c =>
                      simp only [Conclusion.vars_atom, Atom.vars_mult, List.mem_append,
                        List.mem_singleton] at hmem
                      rcases hmem with (h1 | h2) | rfl
                      · exact hzΔ (hclosed z (by simp [h1]))
                      · exact hzΔ (hclosed z (by simp [h2]))
                      · exact hDz rfl
            have hinf : ({v : V | v ∈ Program.vars Γ ++ D'.vars}).Finite :=
              (Program.vars Γ ++ D'.vars).finite_toSet
            rcases (Set.infinite_univ.sdiff hinf).nonempty with ⟨z_new, _, hz_new_mem⟩
            have hz_new_Γ : z_new ∉ Program.vars Γ := fun hm ↦ hz_new_mem (by simp [hm])
            have hz_new_D' : z_new ∉ D'.vars := fun hm ↦ hz_new_mem (by simp [hm])
            let σ' : V → Term V := Function.update σ z (.var z_new)
            have hσ'_Δ : ∀ v ∈ Program.vars Δ, σ v = σ' v := fun v hv ↦
              (Function.update_of_ne (by rintro rfl; exact hzΔ hv) _ _).symm
            have hσ'_D : ∀ v ∈ D.vars, σ v = σ' v := fun v hv ↦
              (Function.update_of_ne (by rintro rfl; exact hzD hv) _ _).symm
            have hp' := forall₂_substApplies_congr hp hσ'_Δ
            have hc' := hc.congr hσ'_D
            have hsz_new : σ' z = .var z_new := Function.update_self z (.var z_new) σ
            rcases exists_substApplies_of_outVar_some σ' hout hsz_new with ⟨a', ha', ha'out⟩
            have hfa' : (Conclusion.atom a').FreshFor Γ := by
              rw [Conclusion.freshFor_iff]
              intro w hw; rw [Conclusion.outVar?_atom, ha'out] at hw; cases hw; exact hz_new_Γ
            have hda' : Derives Ax Γ (.atom a') :=
              iha hp' hsub (.atom ha') (fun w hw _ w' hsw ↦ by
                rw [Conclusion.outVar?_atom, hout] at hw; cases hw
                rw [hsz_new] at hsw; cases hsw; exact hz_new_Γ)
            have hsub_ext : ∀ b ∈ Δ' ++ [a'], b ∈ Γ ++ [a'] := by
              intro b hb
              rw [List.mem_append, List.mem_singleton] at hb ⊢
              exact hb.elim (fun h1 ↦ Or.inl (hsub b h1)) Or.inr
            have hin_a' := substApplies_inVarsIn hp' hsub (.atom ha') ha.inVarsIn
            rw [Conclusion.inVarsIn_iff] at hin_a'
            have hfr_ext : ∀ w, D.outVar? = some w → w ∉ Program.vars (Δ ++ [a]) →
                ∀ w', σ' w = .var w' → w' ∉ Program.vars (Γ ++ [a']) := by
              intro w hw hwnot w' hsw hw'mem
              have hwΔ : w ∉ Program.vars Δ := fun hm ↦ hwnot (by simp [hm])
              have hwne : w ≠ z := fun hweq ↦ hDz (hweq ▸ hw)
              have hsw₀ : σ w = .var w' := by
                have hupd : σ' w = σ w := Function.update_of_ne hwne _ _
                exact hupd.symm.trans hsw
              have hw'Γ : w' ∉ Program.vars Γ := hfr w hw hwΔ w' hsw₀
              rw [Program.vars_append, Program.vars_cons, Program.vars_nil, List.append_nil,
                List.mem_append] at hw'mem
              rcases hw'mem with hm | hm
              · exact hw'Γ hm
              · have hw'_eq : w' ∈ a'.inVars ∨ w' = z_new := by
                  cases a' with
                  | add _ _ c =>
                      simp only [Atom.outVar?_add, Option.some.injEq] at ha'out
                      subst ha'out
                      simp only [Atom.vars_add, List.mem_append, List.mem_singleton] at hm
                      rcases hm with (h1 | h2) | rfl
                      · exact Or.inl (by simp [h1])
                      · exact Or.inl (by simp [h2])
                      · exact Or.inr rfl
                  | mult _ _ c =>
                      simp only [Atom.outVar?_mult, Option.some.injEq] at ha'out
                      subst ha'out
                      simp only [Atom.vars_mult, List.mem_append, List.mem_singleton] at hm
                      rcases hm with (h1 | h2) | rfl
                      · exact Or.inl (by simp [h1])
                      · exact Or.inl (by simp [h2])
                      · exact Or.inr rfl
                  | typen _ => cases ha'out
                  | eqn _ _ => cases ha'out
                  | lt _ _ => cases ha'out
                  | le _ _ => cases ha'out
                  | trich _ _ => cases ha'out
                rcases hw'_eq with hin | rfl
                · exact hw'Γ (hin_a' w' hin)
                · exact hz_new_D' (substApplies_outVar_mem hc' hw hsw)
            exact .cut hda' hfa' hclosed'
              (ihnext (forall₂_append_self hp' (.cons ha' .nil)) hsub_ext hc' hfr_ext)
  | @exfalso Δ D _ hclosed ihf =>
      intro Γ Δ' σ D' hp hsub hc _
      exact .exfalso (ihf hp hsub .falsum (fun _ h ↦ nomatch h))
        (substApplies_inVarsIn hp hsub hc hclosed)
  | @elim_le Δ a b D hle _ _ ih_lt ih_eq =>
      intro Γ Δ' σ D' hp hsub hc hfr
      rcases forall₂_mem_left hp hle with ⟨le', hle', hsub_le⟩
      cases hsub_le
      have hleΓ : Atom.le (a.subst σ) (b.subst σ) ∈ Γ := hsub _ hle'
      have hvars_ab : ∀ v ∈ (a.subst σ).vars ++ (b.subst σ).vars, v ∈ Program.vars Γ := fun v hv ↦
        Program.mem_vars_iff.mpr ⟨.le (a.subst σ) (b.subst σ), hleΓ, by simpa using hv⟩
      refine .elim_le hleΓ ?_ ?_
      · exact ih_lt (forall₂_append_self hp (.cons (.lt a b) .nil))
          (fun x hx ↦ by
            rw [List.mem_append, List.mem_singleton] at hx ⊢
            exact hx.elim (fun h1 ↦ Or.inl (hsub x h1)) Or.inr) hc
          (fun z hz hznot z' hsz hz'mem ↦ by
            have hzΔ : z ∉ Program.vars Δ := fun hm ↦ hznot (by simp [hm])
            rw [Program.vars_append, Program.vars_cons, Program.vars_nil, List.append_nil,
              Atom.vars_lt, List.mem_append] at hz'mem
            exact hz'mem.elim (hfr z hz hzΔ z' hsz)
              (fun hm ↦ hfr z hz hzΔ z' hsz (hvars_ab z' hm)))
      · exact ih_eq (forall₂_append_self hp (.cons (.eqn a b) .nil))
          (fun x hx ↦ by
            rw [List.mem_append, List.mem_singleton] at hx ⊢
            exact hx.elim (fun h1 ↦ Or.inl (hsub x h1)) Or.inr) hc
          (fun z hz hznot z' hsz hz'mem ↦ by
            have hzΔ : z ∉ Program.vars Δ := fun hm ↦ hznot (by simp [hm])
            rw [Program.vars_append, Program.vars_cons, Program.vars_nil, List.append_nil,
              Atom.vars_eqn, List.mem_append] at hz'mem
            exact hz'mem.elim (hfr z hz hzΔ z' hsz)
              (fun hm ↦ hfr z hz hzΔ z' hsz (hvars_ab z' hm)))
  | @elim_trich Δ a b D htr _ _ ih_lt ih_le =>
      intro Γ Δ' σ D' hp hsub hc hfr
      rcases forall₂_mem_left hp htr with ⟨tr', htr', hsub_tr⟩
      cases hsub_tr
      have htrΓ : Atom.trich (a.subst σ) (b.subst σ) ∈ Γ := hsub _ htr'
      have hvars_ab : ∀ v ∈ (a.subst σ).vars ++ (b.subst σ).vars, v ∈ Program.vars Γ := fun v hv ↦
        Program.mem_vars_iff.mpr ⟨.trich (a.subst σ) (b.subst σ), htrΓ, by simpa using hv⟩
      have hvars_ba : ∀ v ∈ (b.subst σ).vars ++ (a.subst σ).vars, v ∈ Program.vars Γ := fun v hv ↦
        hvars_ab v (by rw [List.mem_append] at hv ⊢; exact hv.symm)
      refine .elim_trich htrΓ ?_ ?_
      · exact ih_lt (forall₂_append_self hp (.cons (.lt b a) .nil))
          (fun x hx ↦ by
            rw [List.mem_append, List.mem_singleton] at hx ⊢
            exact hx.elim (fun h1 ↦ Or.inl (hsub x h1)) Or.inr) hc
          (fun z hz hznot z' hsz hz'mem ↦ by
            have hzΔ : z ∉ Program.vars Δ := fun hm ↦ hznot (by simp [hm])
            rw [Program.vars_append, Program.vars_cons, Program.vars_nil, List.append_nil,
              Atom.vars_lt, List.mem_append] at hz'mem
            exact hz'mem.elim (hfr z hz hzΔ z' hsz)
              (fun hm ↦ hfr z hz hzΔ z' hsz (hvars_ba z' hm)))
      · exact ih_le (forall₂_append_self hp (.cons (.le a b) .nil))
          (fun x hx ↦ by
            rw [List.mem_append, List.mem_singleton] at hx ⊢
            exact hx.elim (fun h1 ↦ Or.inl (hsub x h1)) Or.inr) hc
          (fun z hz hznot z' hsz hz'mem ↦ by
            have hzΔ : z ∉ Program.vars Δ := fun hm ↦ hznot (by simp [hm])
            rw [Program.vars_append, Program.vars_cons, Program.vars_nil, List.append_nil,
              Atom.vars_le, List.mem_append] at hz'mem
            exact hz'mem.elim (hfr z hz hzΔ z' hsz)
              (fun hm ↦ hfr z hz hzΔ z' hsz (hvars_ab z' hm)))

/-- **Derived-IEP admissibility (`Derives.applyDerived`)**: Over an infinite variable supply `V`,
any previously derived IEP `e` can be instantiated and reused in further PECR proofs without
extending the base axiom set `Ax`. -/
theorem Derives.applyDerived {V : Type*} [Infinite V] {Ax : Set (IEP V)}
    {Γ : List (Atom V)} {e : IEP V} {σ : V → Term V} {p' : List (Atom V)} {C' : Conclusion V}
    (hder : Derives Ax e.premise e.conclusion)
    (hp : List.Forall₂ (Atom.SubstApplies σ) e.premise p')
    (hsub : ∀ a ∈ p', a ∈ Γ)
    (hc : Conclusion.SubstApplies σ e.conclusion C')
    (hfresh : C'.FreshFor Γ) :
    Derives Ax Γ C' := by
  rw [Conclusion.freshFor_iff] at hfresh
  cases e with
  | mk eprem econc =>
      refine derives_subst_aux hder hp hsub hc ?_
      intro z hz _ z' hsz
      cases hc with
      | falsum => cases hz
      | atom ha =>
          cases ha with
          | add _ _ c c' hc' =>
              simp only [Conclusion.outVar?_atom, Atom.outVar?_add, Option.some.injEq] at hz
              subst hz; rw [hc'] at hsz; cases hsz; exact hfresh z' rfl
          | mult _ _ c c' hc' =>
              simp only [Conclusion.outVar?_atom, Atom.outVar?_mult, Option.some.injEq] at hz
              subst hz; rw [hc'] at hsz; cases hsz; exact hfresh z' rfl
          | typen _ => cases hz
          | eqn _ _ => cases hz
          | lt _ _ => cases hz
          | le _ _ => cases hz
          | trich _ _ => cases hz

/-- Disjunction contraction rule `dcr2` for `le [a b] []` (Section 8, Appendix A2): if the
`lt [a b] []` branch derives `falsum`, conclude `eqn [a b] []`. -/
theorem Derives.dcr2_le {V : Type*} {Ax : Set (IEP V)} {Γ : List (Atom V)} {a b : Term V}
    (hle : Atom.le a b ∈ Γ) (hlt : Derives Ax (Γ ++ [.lt a b]) .falsum) :
    Derives Ax Γ (.atom (.eqn a b)) := by
  have hcl : (Conclusion.atom (.eqn a b)).InVarsIn (Γ ++ [.lt a b]) := by
    rw [Conclusion.inVarsIn_iff]
    intro v hv
    exact Program.mem_vars_iff.mpr ⟨.le a b, by simp [hle], by simpa using hv⟩
  exact .elim_le hle (.exfalso hlt hcl) (.assump (by simp))

/-- Disjunction contraction rule `dcr2` for `trich [a b] []` (Section 8, Appendix A2): if the
`lt [b a] []` branch derives `falsum`, conclude `le [a b] []`. -/
theorem Derives.dcr2_trich {V : Type*} {Ax : Set (IEP V)} {Γ : List (Atom V)} {a b : Term V}
    (htr : Atom.trich a b ∈ Γ) (hlt : Derives Ax (Γ ++ [.lt b a]) .falsum) :
    Derives Ax Γ (.atom (.le a b)) := by
  have hcl : (Conclusion.atom (.le a b)).InVarsIn (Γ ++ [.lt b a]) := by
    rw [Conclusion.inVarsIn_iff]
    intro v hv
    exact Program.mem_vars_iff.mpr ⟨.trich a b, by simp [htr], by simpa using hv⟩
  exact .elim_trich htr (.exfalso hlt hcl) (.assump (by simp))

end Papers.arxiv_2405_16613
