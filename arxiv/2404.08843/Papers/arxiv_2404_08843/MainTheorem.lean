module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomasz Penza, Anna B. Romanowska, "Mal'tsev
   products of varieties, II", arXiv:2404.08843, https://arxiv.org/abs/2404.08843, DOI:
   https://doi.org/10.1007/s00012-022-00777-2. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2404_08843.TermIdempotent

import TauCeti.ModelTheory.Term.Substitution

/-!
# Main Sufficiency Theorem for Mal'tsev Products to Form a Variety

This module formalizes Section 4 (`Theorem T:newmain`, `Maltsev_II.tex:301–443`) of Penza and
Romanowska, *"Mal'tsev products of varieties, II"* (`arXiv:2404.08843`), including all seven
steps **A–G**:

- `entails_subst_congr` and `satisfies_sigmaW_of_mem_classH`: congruence of equational entailment
  under term substitution and semantic consequences of `T:thevar` for structures in
  `classH (V.maltsevProduct W)`.
- **Step A** (`replicaCong_iff_rhoZero_of_mem_classH`): for `A ∈ classH (V.maltsevProduct W)`,
  the `W`-replica congruence coincides with `rhoZero W A`.
- **Step B** (`equivClass_satisfies_fin2_of_mem_classH`): every subuniverse `W`-replica class of
  `A` satisfies all two-variable identities of `V`.
- **Steps C & D** (`chainTerm`, `chainTerm_entails_succ`, `chainTerm_entails`,
  `chainTerm_zero_isTermIdempotent`): the recursively defined terms `t_{i,j}`, their pairwise
  `W`-equivalence, and `W`-term idempotence.
- **Step E** (`exists_chain_terms_realize_of_mem_classH`): simultaneous realization of any finite
  tuple in a subuniverse replica class by pairwise `W`-equivalent `W`-term idempotents.
- **Steps F & G** (`equivClass_models_of_mem_classH`,
  `maltsevProduct_isEquationalVariety_of_terms`): every subuniverse replica class models `V`,
  hence `V.maltsevProduct W` is closed under `classH` and is therefore an equational variety.
-/

public section

universe u v w w' u'

open CategoryTheory (Bundled)
open FirstOrder
open FirstOrder.Language
open PaperLib.FirstOrder.Language
open PaperLib.FirstOrder.Language.Congruence (equivClass)

namespace Papers.arxiv_2404_08843

/-! ### Substitution Congruence and $\Sigma^{\mathcal{W}}$ Consequences -/

section Helpers

variable {L : Language.{u, v}}

/-- Substituting pointwise `V`-entailed terms into a term `t` yields `V`-entailed results. -/
theorem entails_subst_congr {V : L.Variety} {α : Type u'} {β : Type w'}
    {σ₁ σ₂ : β → L.Term α} {t : L.Term β} (hσ : ∀ i, V.Entails (σ₁ i) (σ₂ i)) :
    V.Entails (t.subst σ₁) (t.subst σ₂) := by
  rw [Variety.entails_iff]
  exact Derives.subst_congr (fun i ↦ Variety.entails_iff.mp (hσ i)) t

/-- Any structure in `classH (V.maltsevProduct W)` over an algebraic language without nullary
function symbols satisfies every substitution instance `u.subst r ≈ v.subst r` of an identity
`V.Entails u v` along pairwise `W`-equivalent `W`-term idempotents `r`. -/
theorem satisfies_sigmaW_of_mem_classH [L.IsAlgebraic] [IsEmpty (L.Functions 0)]
    {V W : L.Variety} {A : Bundled.{max u w} L.Structure}
    (hA : A ∈ classH (Variety.maltsevProduct.{u, v, max u w} V W))
    {n m : ℕ} {u v : L.Term (Fin n)} (huv : V.Entails u v) (r : Fin n → L.Term (Fin m))
    (hr_idem : ∀ i : Fin n, W.IsTermIdempotent (r i))
    (hr_eq : ∀ i j : Fin n, W.Entails (r i) (r j)) :
    SatisfiesEquation A (u.subst r) (v.subst r) := by
  let Sigma := finEquationalTheory (Variety.modelClass.{u, v, max u w} V)
  have hmod : A ∈ modelsFinEquations.{u, v, max u w} (sigmaW W Sigma) := by
    rw [← classH_maltsevProduct_eq_modelsFinEquations_sigmaW (isBasisFor_self Sigma)]
    exact hA
  have huv_mem : (⟨n, u, v⟩ : L.FinEquation) ∈ Sigma :=
    mem_finEquationalTheory_iff.mpr fun _ hB ↦
      huv.satisfiesEquation (Variety.mem_modelClass_iff.mp hB)
  have hsW : (⟨m, u.subst r, v.subst r⟩ : L.FinEquation) ∈ sigmaW W Sigma :=
    mem_sigmaW_iff.mpr ⟨n, u, v, r, huv_mem, hr_idem, hr_eq, rfl, rfl⟩
  exact mem_modelsFinEquations_iff.mp hmod ⟨m, u.subst r, v.subst r⟩ hsW

private lemma subst_vec_011 {α : Type u'} (f : L.Term (Fin 3)) (x y : L.Term α) :
    (f.subst ![Term.var 0, Term.var 1, Term.var 1] : L.Term ℕ).subst
        (fun k ↦ if k = 0 then x else y) =
      f.subst ![x, y, y] := by
  rw [Term.subst_subst]
  congr 1; funext i; fin_cases i <;> rfl

private lemma subst_vec_001 {α : Type u'} (t : L.Term (Fin 3)) (x y : L.Term α) :
    (t.subst ![Term.var 0, Term.var 0, Term.var 1] : L.Term ℕ).subst
        (fun k ↦ if k = 0 then x else y) =
      t.subst ![x, x, y] := by
  rw [Term.subst_subst]
  congr 1; funext i; fin_cases i <;> rfl

private lemma entails_011_fin2 {V : L.Variety} {f : L.Term (Fin 3)}
    (hfV : V.Entails (f.subst ![Term.var 0, Term.var 1, Term.var 1]) (Term.var 0)) :
    V.Entails (f.subst ![Term.var (0 : Fin 2), Term.var 1, Term.var 1]) (Term.var 0) := by
  have hs := hfV.subst (fun k ↦ if k = 0 then (Term.var 0 : L.Term (Fin 2)) else Term.var 1)
  rwa [subst_vec_011] at hs

private lemma entails_001_fin2 {V : L.Variety} {g : L.Term (Fin 3)}
    (hgV : V.Entails (g.subst ![Term.var 0, Term.var 0, Term.var 1]) (Term.var 1)) :
    V.Entails (g.subst ![Term.var (0 : Fin 2), Term.var 0, Term.var 1]) (Term.var 1) := by
  have hs := hgV.subst (fun k ↦ if k = 0 then (Term.var 0 : L.Term (Fin 2)) else Term.var 1)
  rwa [subst_vec_001] at hs

private lemma subst_011_eq_on_substructure {A : Type w} [L.Structure A] {C : Set A}
    (hsub : IsSubuniverse L A C) (f : L.Term (Fin 3))
    (hsat : SatisfiesEquation hsub.substructure
      (f.subst ![Term.var (0 : Fin 2), Term.var 1, Term.var 1]) (Term.var 0))
    (x y : hsub.substructure) :
    f.realize ![x.1, y.1, y.1] = x.1 := by
  have hv := congrArg Subtype.val (satisfiesEquation_iff.mp hsat ![x, y])
  change hsub.substructure.subtype.toHom
      ((f.subst ![Term.var (0 : Fin 2), Term.var 1, Term.var 1]).realize ![x, y]) =
    hsub.substructure.subtype.toHom ((Term.var (0 : Fin 2)).realize ![x, y]) at hv
  rw [← HomClass.realize_term hsub.substructure.subtype.toHom,
    ← HomClass.realize_term hsub.substructure.subtype.toHom,
    Term.realize_subst, Term.realize_var] at hv
  refine Eq.trans (congrArg f.realize ?_) hv
  funext i; fin_cases i <;> rfl

private lemma subst_001_eq_on_substructure {A : Type w} [L.Structure A] {C : Set A}
    (hsub : IsSubuniverse L A C) (g : L.Term (Fin 3))
    (hsat : SatisfiesEquation hsub.substructure
      (g.subst ![Term.var (0 : Fin 2), Term.var 0, Term.var 1]) (Term.var 1))
    (x y : hsub.substructure) :
    g.realize ![x.1, x.1, y.1] = y.1 := by
  have hv := congrArg Subtype.val (satisfiesEquation_iff.mp hsat ![x, y])
  change hsub.substructure.subtype.toHom
      ((g.subst ![Term.var (0 : Fin 2), Term.var 0, Term.var 1]).realize ![x, y]) =
    hsub.substructure.subtype.toHom ((Term.var (1 : Fin 2)).realize ![x, y]) at hv
  rw [← HomClass.realize_term hsub.substructure.subtype.toHom,
    ← HomClass.realize_term hsub.substructure.subtype.toHom,
    Term.realize_subst, Term.realize_var] at hv
  refine Eq.trans (congrArg g.realize ?_) hv
  funext i; fin_cases i <;> rfl

end Helpers

/-! ### Step A: Coincidence of $\varrho$ and $\varrho^0$ -/

section StepA

variable {L : Language.{u, v}}

private lemma rhoZero_trans_of_mem_classH [L.IsAlgebraic] [IsEmpty (L.Functions 0)]
    {V W : L.Variety} (hW : IsTermIdempotentVariety W) (f g : L.Term (Fin 3))
    (hfV : V.Entails (f.subst ![Term.var 0, Term.var 1, Term.var 1]) (Term.var 0))
    (hgV : V.Entails (g.subst ![Term.var 0, Term.var 0, Term.var 1]) (Term.var 1))
    (hfgW : W.Entails (f.subst ![Term.var 0, Term.var 0, Term.var 1])
      (g.subst ![Term.var 0, Term.var 0, Term.var 1]))
    {A : Type (max u w)} [L.Structure A]
    (hA : Bundled.of (c := L.Structure) A ∈ classH (Variety.maltsevProduct.{u, v, max u w} V W))
    {a b c : A} (hab : rhoZero W A a b) (hbc : rhoZero W A b c) :
    rhoZero W A a c := by
  by_cases hab_eq : a = b
  · exact hab_eq ▸ hbc
  by_cases hbc_eq : b = c
  · exact hbc_eq ▸ hab
  by_cases hac_eq : a = c
  · exact hac_eq ▸ rhoZero_refl W A a
  rw [rhoZero_iff] at hab hbc
  rcases hab with ⟨n₁, p₁, q₁, d₁, hpq₁, ha_eq, hb_eq₁⟩
  rcases hbc with ⟨n₂, p₂, q₂, d₂, hpq₂, hb_eq₂, hc_eq⟩
  have hpq₁_ne : p₁ ≠ q₁ := fun hEq ↦
    hab_eq (ha_eq.trans ((congrArg (fun t ↦ t.realize d₁) hEq).trans hb_eq₁.symm))
  have hpq₂_ne : p₂ ≠ q₂ := fun hEq ↦
    hbc_eq (hb_eq₂.trans ((congrArg (fun t ↦ t.realize d₂) hEq).trans hc_eq.symm))
  obtain ⟨hp₁_idem, hq₁_idem⟩ := (isTermIdempotentVariety_iff.mp hW) p₁ q₁ hpq₁_ne hpq₁
  obtain ⟨hp₂_idem, hq₂_idem⟩ := (isTermIdempotentVariety_iff.mp hW) p₂ q₂ hpq₂_ne hpq₂
  let p₁' : L.Term (Fin (n₁ + n₂)) := p₁.relabel (Fin.castAdd n₂)
  let q₁' : L.Term (Fin (n₁ + n₂)) := q₁.relabel (Fin.castAdd n₂)
  let p₂' : L.Term (Fin (n₁ + n₂)) := p₂.relabel (Fin.natAdd n₁)
  let q₂' : L.Term (Fin (n₁ + n₂)) := q₂.relabel (Fin.natAdd n₁)
  let d : Fin (n₁ + n₂) → A := fun k ↦
    if hk : k.1 < n₁ then d₁ ⟨k.1, hk⟩ else d₂ ⟨k.1 - n₁, by omega⟩
  have hd_left : ∀ i : Fin n₁, d (Fin.castAdd n₂ i) = d₁ i := fun i ↦ by
    simp [d, i.isLt]
  have hd_right : ∀ j : Fin n₂, d (Fin.natAdd n₁ j) = d₂ j := fun j ↦ by
    have hn : ¬ n₁ + j.1 < n₁ := by omega
    simp [d, hn]
  have hp₁'_real : p₁'.realize d = a := by
    rw [Term.realize_relabel]
    change p₁.realize (fun i ↦ d (Fin.castAdd n₂ i)) = a
    simp only [hd_left]
    exact ha_eq.symm
  have hq₁'_real : q₁'.realize d = b := by
    rw [Term.realize_relabel]
    change q₁.realize (fun i ↦ d (Fin.castAdd n₂ i)) = b
    simp only [hd_left]
    exact hb_eq₁.symm
  have hp₂'_real : p₂'.realize d = b := by
    rw [Term.realize_relabel]
    change p₂.realize (fun j ↦ d (Fin.natAdd n₁ j)) = b
    simp only [hd_right]
    exact hb_eq₂.symm
  have hq₂'_real : q₂'.realize d = c := by
    rw [Term.realize_relabel]
    change q₂.realize (fun j ↦ d (Fin.natAdd n₁ j)) = c
    simp only [hd_right]
    exact hc_eq.symm
  have hpq₁' : W.Entails p₁' q₁' := hpq₁.relabel (Fin.castAdd n₂)
  have hpq₂' : W.Entails p₂' q₂' := hpq₂.relabel (Fin.natAdd n₁)
  let p : L.Term (Fin (n₁ + n₂)) := f.subst ![p₁', q₁', p₂']
  let q : L.Term (Fin (n₁ + n₂)) := g.subst ![q₁', q₁', q₂']
  have hW_pq : W.Entails p q := by
    have h1 : W.Entails p (f.subst ![q₁', q₁', q₂']) := by
      refine entails_subst_congr fun i ↦ ?_
      fin_cases i
      · exact hpq₁'
      · exact Variety.Entails.refl W _
      · exact hpq₂'
    have h2 : W.Entails (f.subst ![q₁', q₁', q₂']) q := by
      have hs := hfgW.subst (fun k ↦ if k = 0 then q₁' else q₂')
      rwa [subst_vec_001 f q₁' q₂', subst_vec_001 g q₁' q₂'] at hs
    exact h1.trans h2
  have hfV₂ := entails_011_fin2 hfV
  have hgV₂ := entails_001_fin2 hgV
  have hsat_f : SatisfiesEquation A (f.subst ![p₁', q₁', q₁']) p₁' := by
    have hr_idem : ∀ i : Fin 2, W.IsTermIdempotent (![p₁', q₁'] i) := fun i ↦ by
      fin_cases i
      · exact hp₁_idem.relabel _
      · exact hq₁_idem.relabel _
    have hr_eq : ∀ i j : Fin 2, W.Entails (![p₁', q₁'] i) (![p₁', q₁'] j) := fun i j ↦ by
      fin_cases i <;> fin_cases j
      · exact Variety.Entails.refl W _
      · exact hpq₁'
      · exact hpq₁'.symm
      · exact Variety.Entails.refl W _
    have hs := satisfies_sigmaW_of_mem_classH hA hfV₂ ![p₁', q₁'] hr_idem hr_eq
    have h1 : (f.subst ![Term.var (0 : Fin 2), Term.var 1, Term.var 1]).subst ![p₁', q₁'] =
        f.subst ![p₁', q₁', q₁'] := by
      rw [Term.subst_subst]; congr 1; funext i; fin_cases i <;> rfl
    have h2 : (Term.var (0 : Fin 2)).subst ![p₁', q₁'] = p₁' := rfl
    rwa [h1, h2] at hs
  have hsat_g : SatisfiesEquation A (g.subst ![p₂', p₂', q₂']) q₂' := by
    have hr_idem : ∀ i : Fin 2, W.IsTermIdempotent (![p₂', q₂'] i) := fun i ↦ by
      fin_cases i
      · exact hp₂_idem.relabel _
      · exact hq₂_idem.relabel _
    have hr_eq : ∀ i j : Fin 2, W.Entails (![p₂', q₂'] i) (![p₂', q₂'] j) := fun i j ↦ by
      fin_cases i <;> fin_cases j
      · exact Variety.Entails.refl W _
      · exact hpq₂'
      · exact hpq₂'.symm
      · exact Variety.Entails.refl W _
    have hs := satisfies_sigmaW_of_mem_classH hA hgV₂ ![p₂', q₂'] hr_idem hr_eq
    have h1 : (g.subst ![Term.var (0 : Fin 2), Term.var 0, Term.var 1]).subst ![p₂', q₂'] =
        g.subst ![p₂', p₂', q₂'] := by
      rw [Term.subst_subst]; congr 1; funext i; fin_cases i <;> rfl
    have h2 : (Term.var (1 : Fin 2)).subst ![p₂', q₂'] = q₂' := rfl
    rwa [h1, h2] at hs
  have ha_p : a = p.realize d := by
    have hf_eval := satisfiesEquation_iff.mp hsat_f d
    rw [Term.realize_subst] at hf_eval
    have hpd : p.realize d = f.realize ![p₁'.realize d, q₁'.realize d, p₂'.realize d] := by
      rw [Term.realize_subst]
      congr 1; funext i; fin_cases i <;> rfl
    have hf_eq : f.realize ![p₁'.realize d, q₁'.realize d, q₁'.realize d] = p₁'.realize d := by
      refine Eq.trans ?_ hf_eval
      congr 1; funext i; fin_cases i <;> rfl
    rw [hpd, hp₂'_real, ← hq₁'_real, hf_eq, hp₁'_real]
  have hc_q : c = q.realize d := by
    have hg_eval := satisfiesEquation_iff.mp hsat_g d
    rw [Term.realize_subst] at hg_eval
    have hqd : q.realize d = g.realize ![q₁'.realize d, q₁'.realize d, q₂'.realize d] := by
      rw [Term.realize_subst]
      congr 1; funext i; fin_cases i <;> rfl
    have hg_eq : g.realize ![p₂'.realize d, p₂'.realize d, q₂'.realize d] = q₂'.realize d := by
      refine Eq.trans ?_ hg_eval
      congr 1; funext i; fin_cases i <;> rfl
    rw [hqd, hq₁'_real, ← hp₂'_real, hg_eq, hq₂'_real]
  exact rhoZero_iff.mpr ⟨n₁ + n₂, p, q, d, hW_pq, ha_p, hc_q⟩

/-- Step A of the main sufficiency theorem: under the term hypotheses on `W`, `f`, and `g`, for
any `A ∈ classH (V.maltsevProduct W)` the `W`-replica congruence on `A` coincides with
`rhoZero W A`. -/
theorem replicaCong_iff_rhoZero_of_mem_classH [L.IsAlgebraic] [IsEmpty (L.Functions 0)]
    {V W : L.Variety} (hW : IsTermIdempotentVariety W) (f g : L.Term (Fin 3))
    (hfV : V.Entails (f.subst ![Term.var 0, Term.var 1, Term.var 1]) (Term.var 0))
    (hgV : V.Entails (g.subst ![Term.var 0, Term.var 0, Term.var 1]) (Term.var 1))
    (hfgW : W.Entails (f.subst ![Term.var 0, Term.var 0, Term.var 1])
      (g.subst ![Term.var 0, Term.var 0, Term.var 1]))
    {A : Type (max u w)} [L.Structure A]
    (hA : Bundled.of (c := L.Structure) A ∈ classH (Variety.maltsevProduct.{u, v, max u w} V W))
    {a b : A} :
    W.replicaCong A a b ↔ rhoZero W A a b := by
  rw [replicaCong_iff_transGen_rhoZero]
  refine ⟨fun h ↦ ?_, fun h ↦ Relation.TransGen.single h⟩
  induction h with
  | single h0 => exact h0
  | tail _ h0 ih => exact rhoZero_trans_of_mem_classH hW f g hfV hgV hfgW hA ih h0

end StepA

/-! ### Step B: Two-Variable Identities on Subuniverse Replica Classes -/

section StepB

variable {L : Language.{u, v}}

/-- Step B of the main sufficiency theorem: every subuniverse congruence class `C` of
`W.replicaCong A` satisfies all two-variable identities entailed by `V`. -/
theorem equivClass_satisfies_fin2_of_mem_classH [L.IsAlgebraic] [IsEmpty (L.Functions 0)]
    {V W : L.Variety} (hW : IsTermIdempotentVariety W) (f g : L.Term (Fin 3))
    (hfV : V.Entails (f.subst ![Term.var 0, Term.var 1, Term.var 1]) (Term.var 0))
    (hgV : V.Entails (g.subst ![Term.var 0, Term.var 0, Term.var 1]) (Term.var 1))
    (hfgW : W.Entails (f.subst ![Term.var 0, Term.var 0, Term.var 1])
      (g.subst ![Term.var 0, Term.var 0, Term.var 1]))
    {A : Type (max u w)} [L.Structure A]
    (hA : Bundled.of (c := L.Structure) A ∈ classH (Variety.maltsevProduct.{u, v, max u w} V W))
    {a₀ : A} (hsub : IsSubuniverse L A (equivClass (W.replicaCong A) a₀))
    {u v : L.Term (Fin 2)} (huv : V.Entails u v) :
    SatisfiesEquation hsub.substructure u v := by
  rw [satisfiesEquation_iff]
  intro val
  rcases subsingleton_or_nontrivial hsub.substructure with _ | hnt
  · exact Subsingleton.elim _ _
  · have hmem : ∀ z : hsub.substructure, z.1 ∈ equivClass (W.replicaCong A) a₀ := fun z ↦ by
      simpa only [← SetLike.mem_coe, IsSubuniverse.coe_substructure] using z.2
    have hrel_sub : ∀ x y : hsub.substructure, W.replicaCong A x.1 y.1 := fun x y ↦
      (W.replicaCong A).trans (Congruence.mem_equivClass_iff.mp (hmem x))
        ((W.replicaCong A).symm (Congruence.mem_equivClass_iff.mp (hmem y)))
    apply Subtype.ext
    change hsub.substructure.subtype.toHom (u.realize val) =
      hsub.substructure.subtype.toHom (v.realize val)
    rw [← HomClass.realize_term hsub.substructure.subtype.toHom,
      ← HomClass.realize_term hsub.substructure.subtype.toHom]
    by_cases h01 : (val 0).1 = (val 1).1
    · obtain ⟨x, y, hxy⟩ := hnt
      have hex : ∃ b : hsub.substructure, (val 0).1 ≠ b.1 := by
        by_cases hx0 : x = val 0
        · subst hx0
          exact ⟨y, fun hEq ↦ hxy (Subtype.ext hEq)⟩
        · exact ⟨x, fun hEq ↦ hx0 (Subtype.ext hEq.symm)⟩
      obtain ⟨b, hne⟩ := hex
      have hrho : rhoZero W A (val 0).1 b.1 :=
        (replicaCong_iff_rhoZero_of_mem_classH hW f g hfV hgV hfgW hA).mp
          (hrel_sub (val 0) b)
      rw [rhoZero_iff] at hrho
      rcases hrho with ⟨m, p, q, d, hpq, ha_eq, hb_eq⟩
      have hpq_ne : p ≠ q := fun hEq ↦
        hne (ha_eq.trans ((congrArg (fun t ↦ t.realize d) hEq).trans hb_eq.symm))
      obtain ⟨hp_idem, _⟩ := (isTermIdempotentVariety_iff.mp hW) p q hpq_ne hpq
      have hsat := satisfies_sigmaW_of_mem_classH hA huv (fun _ : Fin 2 ↦ p)
        (fun _ ↦ hp_idem) (fun _ _ ↦ Variety.Entails.refl W p)
      have heval := satisfiesEquation_iff.mp hsat d
      rw [Term.realize_subst, Term.realize_subst] at heval
      have hval_eq : (fun _ : Fin 2 ↦ p.realize d) = (fun i : Fin 2 ↦ (val i).1) := by
        funext i
        fin_cases i
        · exact ha_eq.symm
        · exact ha_eq.symm.trans h01
      change u.realize (fun _ : Fin 2 ↦ p.realize d) =
        v.realize (fun _ : Fin 2 ↦ p.realize d) at heval
      rwa [hval_eq] at heval
    · have hrho : rhoZero W A (val 0).1 (val 1).1 :=
        (replicaCong_iff_rhoZero_of_mem_classH hW f g hfV hgV hfgW hA).mp
          (hrel_sub (val 0) (val 1))
      rw [rhoZero_iff] at hrho
      rcases hrho with ⟨m, p, q, d, hpq, ha_eq, hb_eq⟩
      have hpq_ne : p ≠ q := fun hEq ↦
        h01 (ha_eq.trans ((congrArg (fun t ↦ t.realize d) hEq).trans hb_eq.symm))
      obtain ⟨hp_idem, hq_idem⟩ := (isTermIdempotentVariety_iff.mp hW) p q hpq_ne hpq
      let r : Fin 2 → L.Term (Fin m) := ![p, q]
      have hr_idem : ∀ i : Fin 2, W.IsTermIdempotent (r i) := fun i ↦ by
        fin_cases i
        · exact hp_idem
        · exact hq_idem
      have hr_eq : ∀ i j : Fin 2, W.Entails (r i) (r j) := fun i j ↦ by
        fin_cases i <;> fin_cases j
        · exact Variety.Entails.refl W _
        · exact hpq
        · exact hpq.symm
        · exact Variety.Entails.refl W _
      have hsat := satisfies_sigmaW_of_mem_classH hA huv r hr_idem hr_eq
      have heval := satisfiesEquation_iff.mp hsat d
      rw [Term.realize_subst, Term.realize_subst] at heval
      have hval_eq : (fun i : Fin 2 ↦ (r i).realize d) = (fun i : Fin 2 ↦ (val i).1) := by
        funext i
        fin_cases i
        · exact ha_eq.symm
        · exact hb_eq.symm
      rwa [hval_eq] at heval

end StepB

/-! ### Steps C and D: Recursive Term Family `chainTerm` -/

section StepsCD

variable {L : Language.{u, v}}

/-- Recursive term family `chainTerm f g p q i j` (0-indexed) constructed in Step C:
`chainTerm f g p q i 0 = p 0`, and for `k < m + 1`, `chainTerm f g p q i (k + 1)` equals
`f(q k, p k, chainTerm f g p q i k)` when `k < i` and `g(q k, q k, chainTerm f g p q i k)` when
`i ≤ k`. -/
def chainTerm {γ : Type u'} {m : ℕ} (f g : L.Term (Fin 3))
    (p q : Fin (m + 1) → L.Term γ) (i : ℕ) : ℕ → L.Term γ
  | 0 => p ⟨0, Nat.zero_lt_succ m⟩
  | k + 1 =>
      if h : k < m + 1 then
        if k < i then
          f.subst ![q ⟨k, h⟩, p ⟨k, h⟩, chainTerm f g p q i k]
        else
          g.subst ![q ⟨k, h⟩, q ⟨k, h⟩, chainTerm f g p q i k]
      else
        chainTerm f g p q i k

/-- Definitional recursion equation for `chainTerm`. -/
theorem chainTerm_def {γ : Type u'} {m : ℕ} (f g : L.Term (Fin 3))
    (p q : Fin (m + 1) → L.Term γ) (i j : ℕ) :
    chainTerm f g p q i j = match j with
      | 0 => p ⟨0, Nat.zero_lt_succ m⟩
      | k + 1 =>
          if h : k < m + 1 then
            if k < i then
              f.subst ![q ⟨k, h⟩, p ⟨k, h⟩, chainTerm f g p q i k]
            else
              g.subst ![q ⟨k, h⟩, q ⟨k, h⟩, chainTerm f g p q i k]
          else
            chainTerm f g p q i k := by
  cases j <;> rfl

/-- Base case `j = 0` of `chainTerm`. -/
@[simp] theorem chainTerm_zero {γ : Type u'} {m : ℕ} (f g : L.Term (Fin 3))
    (p q : Fin (m + 1) → L.Term γ) (i : ℕ) :
    chainTerm f g p q i 0 = p ⟨0, Nat.zero_lt_succ m⟩ := by rfl

/-- Step `k + 1` of `chainTerm` when `k < m + 1` and `k < i`. -/
theorem chainTerm_succ_of_lt {γ : Type u'} {m : ℕ} (f g : L.Term (Fin 3))
    (p q : Fin (m + 1) → L.Term γ) (i : ℕ) {k : ℕ} (hk : k < m + 1) (hi : k < i) :
    chainTerm f g p q i (k + 1) =
      f.subst ![q ⟨k, hk⟩, p ⟨k, hk⟩, chainTerm f g p q i k] := by
  rw [chainTerm_def]
  dsimp only
  split_ifs
  rfl

/-- Step `k + 1` of `chainTerm` when `k < m + 1` and `i ≤ k`. -/
theorem chainTerm_succ_of_le {γ : Type u'} {m : ℕ} (f g : L.Term (Fin 3))
    (p q : Fin (m + 1) → L.Term γ) (i : ℕ) {k : ℕ} (hk : k < m + 1) (hi : i ≤ k) :
    chainTerm f g p q i (k + 1) =
      g.subst ![q ⟨k, hk⟩, q ⟨k, hk⟩, chainTerm f g p q i k] := by
  rw [chainTerm_def]
  dsimp only
  split_ifs
  · omega
  · rfl

private lemma chainTerm_entails_succ_aux {W : L.Variety} (f g : L.Term (Fin 3))
    (hfgW : W.Entails (f.subst ![Term.var 0, Term.var 0, Term.var 1])
      (g.subst ![Term.var 0, Term.var 0, Term.var 1]))
    {γ : Type u'} {m : ℕ} {p q : Fin (m + 1) → L.Term γ}
    (hpq : ∀ k : Fin (m + 1), W.Entails (p k) (q k)) {i : ℕ} :
    ∀ {j : ℕ}, j ≤ m + 1 →
      W.Entails (chainTerm f g p q i j) (chainTerm f g p q (i + 1) j)
  | 0, _ => by simp only [chainTerm_zero]; exact Variety.Entails.refl W _
  | k + 1, hk => by
      have hk_lt : k < m + 1 := hk
      have ih := chainTerm_entails_succ_aux (i := i) f g hfgW hpq (Nat.le_of_lt hk)
      rcases lt_trichotomy k i with hlt | rfl | hgt
      · have hlt' : k < i + 1 := Nat.lt_succ_of_lt hlt
        rw [chainTerm_succ_of_lt f g p q i hk_lt hlt,
          chainTerm_succ_of_lt f g p q (i + 1) hk_lt hlt']
        refine entails_subst_congr fun a ↦ ?_
        fin_cases a
        · exact Variety.Entails.refl W _
        · exact Variety.Entails.refl W _
        · exact ih
      · have hlt' : k < k + 1 := Nat.lt_succ_self k
        rw [chainTerm_succ_of_le f g p q k hk_lt le_rfl,
          chainTerm_succ_of_lt f g p q (k + 1) hk_lt hlt']
        have h1 : W.Entails
            (g.subst ![q ⟨k, hk_lt⟩, q ⟨k, hk_lt⟩, chainTerm f g p q k k])
            (f.subst ![q ⟨k, hk_lt⟩, q ⟨k, hk_lt⟩, chainTerm f g p q k k]) := by
          have hs := hfgW.symm.subst (fun a ↦ if a = 0 then q ⟨k, hk_lt⟩ else chainTerm f g p q k k)
          rwa [subst_vec_001 f, subst_vec_001 g] at hs
        have h2 : W.Entails
            (f.subst ![q ⟨k, hk_lt⟩, q ⟨k, hk_lt⟩, chainTerm f g p q k k])
            (f.subst ![q ⟨k, hk_lt⟩, p ⟨k, hk_lt⟩, chainTerm f g p q (k + 1) k]) := by
          refine entails_subst_congr fun a ↦ ?_
          fin_cases a
          · exact Variety.Entails.refl W _
          · exact (hpq ⟨k, hk_lt⟩).symm
          · exact ih
        exact h1.trans h2
      · have hge1 : i ≤ k := Nat.le_of_lt hgt
        have hge2 : i + 1 ≤ k := hgt
        rw [chainTerm_succ_of_le f g p q i hk_lt hge1,
          chainTerm_succ_of_le f g p q (i + 1) hk_lt hge2]
        refine entails_subst_congr fun a ↦ ?_
        fin_cases a
        · exact Variety.Entails.refl W _
        · exact Variety.Entails.refl W _
        · exact ih

/-- Step C (adjacent indices): whenever `W.Entails (p k) (q k)` for all `k` and `W` satisfies
`f(x, x, y) = g(x, x, y)`, adjacent `chainTerm` entries at `j = m + 1` are `W`-equivalent. -/
theorem chainTerm_entails_succ {W : L.Variety} (f g : L.Term (Fin 3))
    (hfgW : W.Entails (f.subst ![Term.var 0, Term.var 0, Term.var 1])
      (g.subst ![Term.var 0, Term.var 0, Term.var 1]))
    {γ : Type u'} {m : ℕ} {p q : Fin (m + 1) → L.Term γ}
    (hpq : ∀ k : Fin (m + 1), W.Entails (p k) (q k)) (i : ℕ) :
    W.Entails (chainTerm f g p q i (m + 1)) (chainTerm f g p q (i + 1) (m + 1)) :=
  chainTerm_entails_succ_aux f g hfgW hpq le_rfl

/-- Step C: the terms `chainTerm f g p q i.1 (m + 1)` for `i : Fin (m + 2)` are pairwise
`W`-equivalent. -/
theorem chainTerm_entails {W : L.Variety} (f g : L.Term (Fin 3))
    (hfgW : W.Entails (f.subst ![Term.var 0, Term.var 0, Term.var 1])
      (g.subst ![Term.var 0, Term.var 0, Term.var 1]))
    {γ : Type u'} {m : ℕ} {p q : Fin (m + 1) → L.Term γ}
    (hpq : ∀ k : Fin (m + 1), W.Entails (p k) (q k)) (i j : Fin (m + 2)) :
    W.Entails (chainTerm f g p q i.1 (m + 1)) (chainTerm f g p q j.1 (m + 1)) := by
  have hle : ∀ a b : ℕ, a ≤ b →
      W.Entails (chainTerm f g p q a (m + 1)) (chainTerm f g p q b (m + 1)) := by
    intro a b hab
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hab
    clear hab
    induction k with
    | zero => exact Variety.Entails.refl W _
    | succ k ih =>
        exact ih.trans (chainTerm_entails_succ f g hfgW hpq (a + k))
  rcases le_total i.1 j.1 with hij | hji
  · exact hle i.1 j.1 hij
  · exact (hle j.1 i.1 hji).symm

/-- Step D: `chainTerm f g p q 0 (m + 1)` is a substitution instance of `g(x, x, y)` and is
therefore a `W`-term idempotent. -/
theorem chainTerm_zero_isTermIdempotent {W : L.Variety} (f g : L.Term (Fin 3))
    (hfgW : W.Entails (f.subst ![Term.var 0, Term.var 0, Term.var 1])
      (g.subst ![Term.var 0, Term.var 0, Term.var 1]))
    (hfW_idem : W.IsTermIdempotent (f.subst ![Term.var 0, Term.var 0, Term.var 1]))
    {γ : Type u'} {m : ℕ} (p q : Fin (m + 1) → L.Term γ) :
    W.IsTermIdempotent (chainTerm f g p q 0 (m + 1)) := by
  have hg_idem : W.IsTermIdempotent (g.subst ![Term.var 0, Term.var 0, Term.var 1]) :=
    hfW_idem.of_entails hfgW
  have hsub := hg_idem.subst
    (fun k ↦ if k = 0 then q ⟨m, Nat.lt_succ_self m⟩ else chainTerm f g p q 0 m)
  rw [subst_vec_001] at hsub
  rwa [← chainTerm_succ_of_le f g p q 0 (Nat.lt_succ_self m) (Nat.zero_le m)] at hsub

end StepsCD

/-! ### Step E: Simultaneous Realization of Tuples by Term Idempotents -/

section StepE

variable {L : Language.{u, v}}

/-- Step E of the main sufficiency theorem: every finite tuple `a : Fin (m + 2) → hsub.substructure`
is realized at a single valuation `d : Fin N → A` by a family of pairwise `W`-equivalent
`W`-term idempotents. -/
theorem exists_chain_terms_realize_of_mem_classH [L.IsAlgebraic] [IsEmpty (L.Functions 0)]
    {V W : L.Variety} (hW : IsTermIdempotentVariety W) (f g : L.Term (Fin 3))
    (hfV : V.Entails (f.subst ![Term.var 0, Term.var 1, Term.var 1]) (Term.var 0))
    (hgV : V.Entails (g.subst ![Term.var 0, Term.var 0, Term.var 1]) (Term.var 1))
    (hfgW : W.Entails (f.subst ![Term.var 0, Term.var 0, Term.var 1])
      (g.subst ![Term.var 0, Term.var 0, Term.var 1]))
    (hfW_idem : W.IsTermIdempotent (f.subst ![Term.var 0, Term.var 0, Term.var 1]))
    {A : Type (max u w)} [L.Structure A]
    (hA : Bundled.of (c := L.Structure) A ∈ classH (Variety.maltsevProduct.{u, v, max u w} V W))
    {a₀ : A} (hsub : IsSubuniverse L A (equivClass (W.replicaCong A) a₀))
    {m : ℕ} (a : Fin (m + 2) → hsub.substructure) :
    ∃ (N : ℕ) (t : Fin (m + 2) → L.Term (Fin N)) (d : Fin N → A),
      (∀ i : Fin (m + 2), W.IsTermIdempotent (t i)) ∧
      (∀ i j : Fin (m + 2), W.Entails (t i) (t j)) ∧
      ∀ i : Fin (m + 2), (t i).realize d = (a i).1 := by
  classical
  have hmem : ∀ z : hsub.substructure, z.1 ∈ equivClass (W.replicaCong A) a₀ := fun z ↦ by
    simpa only [← SetLike.mem_coe, IsSubuniverse.coe_substructure] using z.2
  have hadj_rho : ∀ k : Fin (m + 1), rhoZero W A (a k.castSucc).1 (a k.succ).1 := fun k ↦ by
    refine (replicaCong_iff_rhoZero_of_mem_classH hW f g hfV hgV hfgW hA).mp ?_
    exact (W.replicaCong A).trans (Congruence.mem_equivClass_iff.mp (hmem (a k.castSucc)))
      ((W.replicaCong A).symm (Congruence.mem_equivClass_iff.mp (hmem (a k.succ))))
  have hadj_ex : ∀ k : Fin (m + 1),
      ∃ (len : ℕ) (p q : L.Term (Fin len)) (c : Fin len → A),
        W.Entails p q ∧ (a k.castSucc).1 = p.realize c ∧ (a k.succ).1 = q.realize c :=
    fun k ↦ rhoZero_iff.mp (hadj_rho k)
  choose len p₀ q₀ c hpq₀ ha_l ha_r using hadj_ex
  let S := Σ k : Fin (m + 1), Fin (len k)
  let N := Fintype.card S
  let e : S ≃ Fin N := Fintype.equivFin S
  let p : Fin (m + 1) → L.Term (Fin N) := fun k ↦ (p₀ k).relabel (fun r ↦ e ⟨k, r⟩)
  let q : Fin (m + 1) → L.Term (Fin N) := fun k ↦ (q₀ k).relabel (fun r ↦ e ⟨k, r⟩)
  let d : Fin N → A := fun idx ↦ c (e.symm idx).1 (e.symm idx).2
  have hpq : ∀ k : Fin (m + 1), W.Entails (p k) (q k) :=
    fun k ↦ (hpq₀ k).relabel fun r ↦ e ⟨k, r⟩
  have hp_real : ∀ k : Fin (m + 1), (p k).realize d = (a k.castSucc).1 := by
    intro k
    rw [Term.realize_relabel]
    change (p₀ k).realize (fun r ↦ d (e ⟨k, r⟩)) = (a k.castSucc).1
    have hd : (fun r ↦ d (e ⟨k, r⟩)) = c k := funext fun r ↦ by
      dsimp only [d]
      rw [Equiv.symm_apply_apply]
    rw [hd, ← ha_l k]
  have hq_real : ∀ k : Fin (m + 1), (q k).realize d = (a k.succ).1 := by
    intro k
    rw [Term.realize_relabel]
    change (q₀ k).realize (fun r ↦ d (e ⟨k, r⟩)) = (a k.succ).1
    have hd : (fun r ↦ d (e ⟨k, r⟩)) = c k := funext fun r ↦ by
      dsimp only [d]
      rw [Equiv.symm_apply_apply]
    rw [hd, ← ha_r k]
  have hf_sub : ∀ x y : hsub.substructure, f.realize ![x.1, y.1, y.1] = x.1 :=
    subst_011_eq_on_substructure hsub f
      (equivClass_satisfies_fin2_of_mem_classH hW f g hfV hgV hfgW hA hsub (entails_011_fin2 hfV))
  have hg_sub : ∀ x y : hsub.substructure, g.realize ![x.1, x.1, y.1] = y.1 :=
    subst_001_eq_on_substructure hsub g
      (equivClass_satisfies_fin2_of_mem_classH hW f g hfV hgV hfgW hA hsub (entails_001_fin2 hgV))
  have hreal_aux : ∀ (j : ℕ) (hj : j ≤ m + 1) (i : Fin (m + 2)),
      (chainTerm f g p q i.1 j).realize d =
        if i.1 ≤ j then (a i).1 else (a ⟨j, Nat.lt_succ_of_le hj⟩).1 := by
    intro j
    induction j with
    | zero =>
        intro hj i
        rw [chainTerm_zero, hp_real ⟨0, Nat.zero_lt_succ m⟩]
        split_ifs with hi
        · have hi0 : i = ⟨0, Nat.zero_lt_succ (m + 1)⟩ := Fin.ext (Nat.le_zero.mp hi)
          rw [hi0]; rfl
        · rfl
    | succ k ih =>
        intro hk i
        have hk_lt : k < m + 1 := hk
        have hk_le : k ≤ m + 1 := Nat.le_of_lt hk
        have ihk := ih hk_le i
        by_cases hki : k < i.1
        · rw [chainTerm_succ_of_lt f g p q i.1 hk_lt hki, Term.realize_subst]
          have hvec : (fun r : Fin 3 ↦
              (![q ⟨k, hk_lt⟩, p ⟨k, hk_lt⟩, chainTerm f g p q i.1 k] r).realize d) =
              ![(a ⟨k + 1, Nat.lt_succ_of_le hk⟩).1,
                (a ⟨k, Nat.lt_succ_of_le hk_le⟩).1,
                (a ⟨k, Nat.lt_succ_of_le hk_le⟩).1] := by
            funext r
            fin_cases r
            · exact hq_real ⟨k, hk_lt⟩
            · exact hp_real ⟨k, hk_lt⟩
            · change (chainTerm f g p q i.1 k).realize d =
                (a ⟨k, Nat.lt_succ_of_le hk_le⟩).1
              rw [ihk]
              split_ifs with hle
              · omega
              · rfl
          change f.realize (fun r : Fin 3 ↦
              (![q ⟨k, hk_lt⟩, p ⟨k, hk_lt⟩, chainTerm f g p q i.1 k] r).realize d) = _
          rw [hvec, hf_sub]
          split_ifs with hik
          · have hi_eq : i = ⟨k + 1, Nat.lt_succ_of_le hk⟩ := Fin.ext (by dsimp; omega)
            rw [hi_eq]
          · rfl
        · have hik : i.1 ≤ k := not_lt.mp hki
          have hik_succ : i.1 ≤ k + 1 := Nat.le_succ_of_le hik
          rw [chainTerm_succ_of_le f g p q i.1 hk_lt hik, Term.realize_subst]
          have hvec : (fun r : Fin 3 ↦
              (![q ⟨k, hk_lt⟩, q ⟨k, hk_lt⟩, chainTerm f g p q i.1 k] r).realize d) =
              ![(a ⟨k + 1, Nat.lt_succ_of_le hk⟩).1,
                (a ⟨k + 1, Nat.lt_succ_of_le hk⟩).1,
                (a i).1] := by
            funext r
            fin_cases r
            · exact hq_real ⟨k, hk_lt⟩
            · exact hq_real ⟨k, hk_lt⟩
            · change (chainTerm f g p q i.1 k).realize d = (a i).1
              rw [ihk]
              split_ifs
              rfl
          change g.realize (fun r : Fin 3 ↦
              (![q ⟨k, hk_lt⟩, q ⟨k, hk_lt⟩, chainTerm f g p q i.1 k] r).realize d) = _
          rw [hvec, hg_sub]
          split_ifs
          rfl
  let t : Fin (m + 2) → L.Term (Fin N) := fun i ↦ chainTerm f g p q i.1 (m + 1)
  have ht_eq : ∀ i j : Fin (m + 2), W.Entails (t i) (t j) :=
    chainTerm_entails f g hfgW hpq
  have ht_idem0 : W.IsTermIdempotent (t 0) :=
    chainTerm_zero_isTermIdempotent f g hfgW hfW_idem p q
  have ht_idem : ∀ i : Fin (m + 2), W.IsTermIdempotent (t i) := fun i ↦
    ht_idem0.of_entails (ht_eq 0 i)
  refine ⟨N, t, d, ht_idem, ht_eq, fun i ↦ ?_⟩
  have hr := hreal_aux (m + 1) le_rfl i
  split_ifs at hr with hi
  · exact hr
  · exact absurd (Nat.le_of_lt_succ i.isLt) hi

end StepE

/-! ### Steps F and G: Subuniverse Models and Varietyhood of $\mathcal{V} \circ \mathcal{W}$ -/

section StepsFG

variable {L : Language.{u, v}}

/-- Step F of the main sufficiency theorem: every subuniverse congruence class `C` of
`W.replicaCong A` models the variety `V`. -/
theorem equivClass_models_of_mem_classH [L.IsAlgebraic] [IsEmpty (L.Functions 0)]
    {V W : L.Variety} (hW : IsTermIdempotentVariety W) (f g : L.Term (Fin 3))
    (hfV : V.Entails (f.subst ![Term.var 0, Term.var 1, Term.var 1]) (Term.var 0))
    (hgV : V.Entails (g.subst ![Term.var 0, Term.var 0, Term.var 1]) (Term.var 1))
    (hfgW : W.Entails (f.subst ![Term.var 0, Term.var 0, Term.var 1])
      (g.subst ![Term.var 0, Term.var 0, Term.var 1]))
    (hfW_idem : W.IsTermIdempotent (f.subst ![Term.var 0, Term.var 0, Term.var 1]))
    {A : Type (max u w)} [L.Structure A]
    (hA : Bundled.of (c := L.Structure) A ∈ classH (Variety.maltsevProduct.{u, v, max u w} V W))
    {a₀ : A} (hsub : IsSubuniverse L A (equivClass (W.replicaCong A) a₀)) :
    V.Models hsub.substructure := by
  rintro ⟨n, u, v⟩ he
  have huv : V.Entails u v := Variety.entails_of_mem he
  rcases n with _ | _ | m
  · exact False.elim ((isEmpty_term_fin_zero (L := L)).false u)
  · rw [satisfiesEquation_iff]
    intro val
    let t₀ : L.Term (Fin 1) := f.subst ![Term.var 0, Term.var 0, Term.var 0]
    have ht₀_idem : W.IsTermIdempotent t₀ := by
      have hs := hfW_idem.subst (fun k ↦ if k = 0 then Term.var (0 : Fin 1) else Term.var 0)
      rwa [subst_vec_001] at hs
    have hsat := satisfies_sigmaW_of_mem_classH hA huv (fun _ : Fin 1 ↦ t₀)
      (fun _ ↦ ht₀_idem) (fun _ _ ↦ Variety.Entails.refl W t₀)
    have heval := satisfiesEquation_iff.mp hsat (fun _ : Fin 1 ↦ (val 0).1)
    rw [Term.realize_subst (t := u), Term.realize_subst (t := v)] at heval
    have hf_sub : f.realize ![(val 0).1, (val 0).1, (val 0).1] = (val 0).1 :=
      subst_011_eq_on_substructure hsub f
        (equivClass_satisfies_fin2_of_mem_classH hW f g hfV hgV hfgW hA hsub
          (entails_011_fin2 hfV))
        (val 0) (val 0)
    have ht₀_real : t₀.realize (fun _ : Fin 1 ↦ (val 0).1) = (val 0).1 := by
      dsimp only [t₀]
      rw [Term.realize_subst]
      have hvec : (fun i : Fin 3 ↦
          ((![Term.var (0 : Fin 1), Term.var 0, Term.var 0] : Fin 3 → L.Term (Fin 1)) i).realize
            (fun _ : Fin 1 ↦ (val 0).1)) = ![(val 0).1, (val 0).1, (val 0).1] := by
        funext i; fin_cases i <;> rfl
      change f.realize (fun i : Fin 3 ↦
          ((![Term.var (0 : Fin 1), Term.var 0, Term.var 0] : Fin 3 → L.Term (Fin 1)) i).realize
            (fun _ : Fin 1 ↦ (val 0).1)) = (val 0).1
      rw [hvec]
      exact hf_sub
    have hval_eq : (fun _ : Fin 1 ↦ t₀.realize (fun _ ↦ (val 0).1)) =
        fun i : Fin 1 ↦ (val i).1 := by
      funext i
      fin_cases i
      exact ht₀_real
    change u.realize (fun _ : Fin 1 ↦ t₀.realize (fun _ ↦ (val 0).1)) =
      v.realize (fun _ : Fin 1 ↦ t₀.realize (fun _ ↦ (val 0).1)) at heval
    rw [hval_eq] at heval
    apply Subtype.ext
    change hsub.substructure.subtype.toHom (u.realize val) =
      hsub.substructure.subtype.toHom (v.realize val)
    rw [← HomClass.realize_term hsub.substructure.subtype.toHom,
      ← HomClass.realize_term hsub.substructure.subtype.toHom]
    exact heval
  · rw [satisfiesEquation_iff]
    intro val
    obtain ⟨N, t, d, ht_idem, ht_eq, ht_real⟩ :=
      exists_chain_terms_realize_of_mem_classH hW f g hfV hgV hfgW hfW_idem hA hsub val
    have hsat := satisfies_sigmaW_of_mem_classH hA huv t ht_idem ht_eq
    have heval := satisfiesEquation_iff.mp hsat d
    rw [Term.realize_subst, Term.realize_subst] at heval
    have hval_eq : (fun i : Fin (m + 2) ↦ (t i).realize d) = fun i ↦ (val i).1 :=
      funext ht_real
    change u.realize (fun i ↦ (t i).realize d) = v.realize (fun i ↦ (t i).realize d) at heval
    rw [hval_eq] at heval
    apply Subtype.ext
    change hsub.substructure.subtype.toHom (u.realize val) =
      hsub.substructure.subtype.toHom (v.realize val)
    rw [← HomClass.realize_term hsub.substructure.subtype.toHom,
      ← HomClass.realize_term hsub.substructure.subtype.toHom]
    exact heval

/-- **Theorem `T:newmain`**: if `W` is a term idempotent variety over an algebraic language with no
nullary operation symbols, and there exist ternary terms `f` and `g` such that `V` entails
`f(x, y, y) = x` and `g(x, x, y) = y`, `W` entails `f(x, x, y) = g(x, x, y)`, and `f(x, x, y)` is a
term idempotent of `W`, then the Mal'tsev product `V ∘ W` is an equational variety. -/
theorem maltsevProduct_isEquationalVariety_of_terms
    {L : Language.{u, v}} [L.IsAlgebraic] [IsEmpty (L.Functions 0)]
    {V W : L.Variety} (hW : IsTermIdempotentVariety W)
    (f g : L.Term (Fin 3))
    (hfV : V.Entails (f.subst ![Term.var 0, Term.var 1, Term.var 1]) (Term.var 0))
    (hgV : V.Entails (g.subst ![Term.var 0, Term.var 0, Term.var 1]) (Term.var 1))
    (hfgW : W.Entails (f.subst ![Term.var 0, Term.var 0, Term.var 1])
      (g.subst ![Term.var 0, Term.var 0, Term.var 1]))
    (hfW_idem : W.IsTermIdempotent (f.subst ![Term.var 0, Term.var 0, Term.var 1])) :
    IsEquationalVariety (Variety.maltsevProduct.{u, v, max u w} V W) := by
  rw [Variety.isEquationalVariety_maltsevProduct_iff_classH]
  intro A hA
  rw [Variety.mem_maltsevProduct_iff]
  intro a hsub
  exact equivClass_models_of_mem_classH hW f g hfV hgV hfgW hfW_idem hA hsub

end StepsFG

end Papers.arxiv_2404_08843
