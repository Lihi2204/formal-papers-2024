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

public import Papers.arxiv_2404_08843.MainTheorem
public import Papers.arxiv_2404_08843.PurelyPolarized

import TauCeti.ModelTheory.Term.Substitution

/-!
# Purely Polarized Varieties and Mal'tsev Products (Section 6 of `arXiv:2404.08843`)

This module formalizes the remainder of Section 6 (`Maltsev_II.tex:662-748`) of Penza and
Romanowska, *"Mal'tsev products of varieties, II"* (`arXiv:2404.08843`):

- **Corollary `C:ppzero`** (`IsPurelyPolarized.isZeroTerm_of_isPolarTerm`,
  `isPolarTerm_iff_isZeroTerm_of_isPurelyPolarized`): in a purely polarized variety over a language
  without nullary operation symbols, all polar terms are zero terms.
- **Equational Base Proposition** (`polarZeroBase`, `HasPolarEqForm`,
  `isPurelyPolarized_iff_exists_polarZeroBase`,
  `isPurelyPolarized_iff_exists_polarZeroBase_modelsFinEquations`): equational characterization of
  purely polarized varieties via zero-term axioms and equations `t = p(x)`.
- **Corollary `C:5` and $\mathcal{C}_\tau$ Corollary**
  (`maltsevProduct_isEquationalVariety_of_isPurelyPolarized_of_polar_id`,
  `maltsevProduct_constAlgVariety_isEquationalVariety_of_unary_id`): applications of `T:newmain`
  when `V` satisfies `p(x) = x` for a polar term `p` of `W` (or non-variable unary `u` for
  `constAlgVariety L`).
- **Lemma `L:singlesubalg`** (`exists_pole_subuniverse_of_isPurelyPolarized`,
  `existsUnique_isSubuniverse_equivClass_of_isPurelyPolarized`): for `W` purely polarized and
  `A ∈ V ∘ W` nonempty, `W.replicaCong A` has a unique subuniverse congruence class and all other
  classes are singletons.
- **Section 6 Main Theorem** (`mem_sup_replicaCong_iff`,
  `replicaCong_quotient_eq_quotCongruence`,
  `maltsevProduct_isEquationalVariety_of_isPurelyPolarized`): if `W` is purely polarized over an
  algebraic language without nullary operation symbols, then `V ∘ W` is an equational variety for
  every variety `V`.
- **Final Corollary** (`maltsevProduct_constAlgVariety_isEquationalVariety`):
  `V ∘ constAlgVariety L` is an equational variety for every variety `V`.
-/

public section

universe u v w w' u'

open CategoryTheory (Bundled)
open FirstOrder
open FirstOrder.Language
open PaperLib.FirstOrder.Language
open PaperLib.FirstOrder.Language.Congruence (equivClass)

namespace Papers.arxiv_2404_08843

/-! ### Corollary `C:ppzero` and the Equational Base Proposition -/

section PolarZeroBase

variable {L : Language.{u, v}}

private lemma mem_varSet_of_isEmpty_zero [IsEmpty (L.Functions 0)] (t : L.Term (Fin 1)) :
    (0 : Fin 1) ∈ t.varSet := by
  induction t with
  | var a => fin_cases a; simp [Term.varSet_var]
  | func f ts ih =>
      rename_i n
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · exact isEmptyElim f
      · rw [Term.varSet_func]
        exact Set.mem_iUnion.mpr ⟨⟨0, hn⟩, ih ⟨0, hn⟩⟩

private lemma polar_relabel_zero_ne_one [IsEmpty (L.Functions 0)] (p : L.Term (Fin 1)) :
    p.relabel (fun _ : Fin 1 ↦ (0 : Fin 2)) ≠ p.relabel (fun _ : Fin 1 ↦ (1 : Fin 2)) := by
  intro hEq
  have h0 : (0 : Fin 2) ∈ (p.relabel (fun _ : Fin 1 ↦ (0 : Fin 2))).varSet := by
    rw [Term.varSet_relabel]
    exact ⟨0, mem_varSet_of_isEmpty_zero p, rfl⟩
  rw [hEq, Term.varSet_relabel] at h0
  rcases h0 with ⟨_, _, h10⟩
  dsimp only at h10
  exact absurd h10 (by decide)

private lemma entails_polar_zero_one {V : L.Variety} {p : L.Term (Fin 1)}
    (hconst : V.IsConstantTerm p) :
    V.Entails (p.relabel (fun _ : Fin 1 ↦ (0 : Fin 2)))
      (p.relabel (fun _ : Fin 1 ↦ (1 : Fin 2))) := by
  let g : Fin 1 ⊕ Fin 1 → Fin 2 := Sum.elim (fun _ ↦ 0) (fun _ ↦ 1)
  have h := (Variety.isConstantTerm_iff.mp hconst).relabel g
  have h0 : (p.relabel Sum.inl).relabel g = p.relabel (fun _ ↦ 0) := by
    rw [Term.relabel_relabel]; congr 1
  have h1 : (p.relabel Sum.inr).relabel g = p.relabel (fun _ ↦ 1) := by
    rw [Term.relabel_relabel]; congr 1
  rwa [h0, h1] at h

private lemma isConstantTerm_of_polar_zero_one {V : L.Variety} {p : L.Term (Fin 1)}
    (h01 : V.Entails (p.relabel (fun _ : Fin 1 ↦ (0 : Fin 2)))
      (p.relabel (fun _ : Fin 1 ↦ (1 : Fin 2)))) :
    V.IsConstantTerm p := by
  rw [Variety.isConstantTerm_iff]
  let g : Fin 2 → Fin 1 ⊕ Fin 1 := ![Sum.inl 0, Sum.inr 0]
  have h0 : (p.relabel (fun _ : Fin 1 ↦ (0 : Fin 2))).relabel g = p.relabel Sum.inl := by
    rw [Term.relabel_relabel]
    congr 1
    funext i
    fin_cases i
    rfl
  have h1 : (p.relabel (fun _ : Fin 1 ↦ (1 : Fin 2))).relabel g = p.relabel Sum.inr := by
    rw [Term.relabel_relabel]
    congr 1
    funext i
    fin_cases i
    rfl
  have hrel := h01.relabel g
  rwa [h0, h1] at hrel

/-- **Corollary `C:ppzero`** (`Maltsev_II.tex:662-667`): in a purely polarized variety over a
language with no nullary operation symbols, every polar term is a zero term. -/
theorem IsPurelyPolarized.isZeroTerm_of_isPolarTerm [IsEmpty (L.Functions 0)]
    {V : L.Variety} (hV : IsPurelyPolarized V) {p : L.Term (Fin 1)} (hp : IsPolarTerm V p) :
    IsZeroTerm V p := by
  let u : L.Term (Fin 2) := p.relabel (fun _ ↦ 0)
  let v : L.Term (Fin 2) := p.relabel (fun _ ↦ 1)
  have hp_const := (isPolarTerm_iff.mp hp).1
  have huv : IsPolarEquation V u v :=
    hV.isPolarEquation (polar_relabel_zero_ne_one p) (entails_polar_zero_one hp_const)
  have htfae := isZeroTerm_tfae_of_isPolarized (isPurelyPolarized_iff.mp hV).1 huv
  have h0 : ∀ (S : Set L.FinEquation), (∀ e ∈ S, IsPolarEquation V e.2.1 e.2.2) →
      ∀ {n : ℕ} (s₁ s₂ : L.Term (Fin n)), s₁ ≠ s₂ → Derives S s₁ s₂ →
        IsPolarEquation V s₁ s₂ := by
    intro S hS n s₁ s₂ hne hd
    have hent : V.Entails s₁ s₂ := Variety.entails_iff.mpr <|
      hd.cut fun e he ↦ Variety.entails_iff.mp (isPolarEquation_iff.mp (hS e he)).2.1
    exact hV.isPolarEquation hne hent
  obtain ⟨q, hq⟩ := (htfae.out 1 3).mp h0
  have hq_pol := hq.isPolarTerm
  have hpq : V.Entails p q :=
    (isPurelyPolarized_iff.mp hV).1.entails_of_isTermIdempotent
      (isPolarTerm_iff.mp hp).2 (isPolarTerm_iff.mp hq_pol).2
  refine isZeroTerm_iff.mpr ⟨hp_const, fun {n} f i ↦ ?_⟩
  have hcong : V.Entails
      (Term.func f fun j ↦
        if j = i then p.relabel (fun _ ↦ Fin.last n) else Term.var j.castSucc)
      (Term.func f fun j ↦
        if j = i then q.relabel (fun _ ↦ Fin.last n) else Term.var j.castSucc) := by
    refine Variety.Entails.func f fun j ↦ ?_
    split_ifs
    · exact hpq.relabel _
    · exact Variety.Entails.refl V _
  exact (hcong.trans ((isZeroTerm_iff.mp hq).2 f i)).trans (hpq.relabel _).symm

/-- Over a language without nullary operation symbols, polar terms and zero terms coincide in any
purely polarized variety (`Maltsev_II.tex:662-667`). -/
theorem isPolarTerm_iff_isZeroTerm_of_isPurelyPolarized [IsEmpty (L.Functions 0)]
    {V : L.Variety} (hV : IsPurelyPolarized V) {p : L.Term (Fin 1)} :
    IsPolarTerm V p ↔ IsZeroTerm V p :=
  ⟨hV.isZeroTerm_of_isPolarTerm, IsZeroTerm.isPolarTerm⟩

/-- The canonical zero-term axioms `(a)` `p(x₀) = p(x₁)` and `(b)`
`ω(x₀, ..., p(xₙ), ..., x_{n-1}) = p(xₙ)` from the Equational Base Proposition
(`Maltsev_II.tex:674-675`). -/
def polarZeroBase (p : L.Term (Fin 1)) : Set L.FinEquation :=
  {⟨2, p.relabel (fun _ ↦ 0), p.relabel (fun _ ↦ 1)⟩} ∪
    {e : L.FinEquation |
      ∃ (n : ℕ) (f : L.Functions n) (i : Fin n),
        e = ⟨n + 1,
          Term.func f fun j ↦
            if j = i then p.relabel (fun _ ↦ Fin.last n) else Term.var j.castSucc,
          p.relabel (fun _ ↦ Fin.last n)⟩}

/-- Definitional equality for `polarZeroBase`. -/
theorem polarZeroBase_def (p : L.Term (Fin 1)) :
    polarZeroBase p =
      {⟨2, p.relabel (fun _ ↦ 0), p.relabel (fun _ ↦ 1)⟩} ∪
        {e : L.FinEquation |
          ∃ (n : ℕ) (f : L.Functions n) (i : Fin n),
            e = ⟨n + 1,
              Term.func f fun j ↦
                if j = i then p.relabel (fun _ ↦ Fin.last n) else Term.var j.castSucc,
              p.relabel (fun _ ↦ Fin.last n)⟩} := by
  rfl

/-- Membership characterization for `polarZeroBase`. -/
@[simp, grind =] theorem mem_polarZeroBase_iff {p : L.Term (Fin 1)} {e : L.FinEquation} :
    e ∈ polarZeroBase p ↔
      e = ⟨2, p.relabel (fun _ ↦ 0), p.relabel (fun _ ↦ 1)⟩ ∨
      ∃ (n : ℕ) (f : L.Functions n) (i : Fin n),
        e = ⟨n + 1,
          Term.func f fun j ↦
            if j = i then p.relabel (fun _ ↦ Fin.last n) else Term.var j.castSucc,
          p.relabel (fun _ ↦ Fin.last n)⟩ := by
  rw [polarZeroBase_def]
  exact Iff.rfl

/-- Condition `(c)` of the Equational Base Proposition (`Maltsev_II.tex:676`): every equation in `C`
has the form `t = p(xₙ)` with `t` over `Fin (n + 1)`. -/
def HasPolarEqForm (p : L.Term (Fin 1)) (C : Set L.FinEquation) : Prop :=
  ∀ e ∈ C, ∃ (n : ℕ) (t : L.Term (Fin (n + 1))),
    e = ⟨n + 1, t, p.relabel (fun _ ↦ Fin.last n)⟩

/-- Definitional equality for `HasPolarEqForm`. -/
theorem hasPolarEqForm_def (p : L.Term (Fin 1)) (C : Set L.FinEquation) :
    HasPolarEqForm p C =
      ∀ e ∈ C, ∃ (n : ℕ) (t : L.Term (Fin (n + 1))),
        e = ⟨n + 1, t, p.relabel (fun _ ↦ Fin.last n)⟩ := by
  rfl

/-- Unfolding characterization for `HasPolarEqForm`. -/
@[simp, grind =] theorem hasPolarEqForm_iff {p : L.Term (Fin 1)} {C : Set L.FinEquation} :
    HasPolarEqForm p C ↔
      ∀ e ∈ C, ∃ (n : ℕ) (t : L.Term (Fin (n + 1))),
        e = ⟨n + 1, t, p.relabel (fun _ ↦ Fin.last n)⟩ := by
  rfl

/-- **Equational Base Proposition** (`Maltsev_II.tex:671-685`): over a language without nullary
operation symbols, a variety `V` is purely polarized iff its equational theory admits a basis of
the form `polarZeroBase p ∪ C` where every identity in `C` has the form `t = p(xₙ)`. -/
theorem isPurelyPolarized_iff_exists_polarZeroBase [IsEmpty (L.Functions 0)] {V : L.Variety} :
    IsPurelyPolarized V ↔
      ∃ (p : L.Term (Fin 1)) (C : Set L.FinEquation),
        HasPolarEqForm p C ∧
          IsBasisFor (polarZeroBase p ∪ C)
            (finEquationalTheory (Variety.modelClass.{u, v, max u w} V)) := by
  refine ⟨fun hV ↦ ?_, fun ⟨p, C, hC, hBasis⟩ ↦ ?_⟩
  · obtain ⟨p, hp⟩ := isPolarized_iff.mp (isPurelyPolarized_iff.mp hV).1
    have hpz := hV.isZeroTerm_of_isPolarTerm hp
    let C : Set L.FinEquation :=
      {e : L.FinEquation |
        ∃ (m : ℕ) (u v : L.Term (Fin (m + 1))),
          (⟨m + 1, u, v⟩ : L.FinEquation) ∈ V.equations ∧ u ≠ v ∧
            (e = ⟨m + 1, u, p.relabel (fun _ ↦ Fin.last m)⟩ ∨
              e = ⟨m + 1, v, p.relabel (fun _ ↦ Fin.last m)⟩)}
    refine ⟨p, C, ?_, isBasisFor_iff.mpr ⟨?_, ?_⟩⟩
    · intro e he
      rcases he with ⟨m, u, v, _, _, rfl | rfl⟩
      · exact ⟨m, u, rfl⟩
      · exact ⟨m, v, rfl⟩
    · intro e he
      have hent : V.Entails e.2.1 e.2.2 := by
        rcases he with heB | heC
        · rw [mem_polarZeroBase_iff] at heB
          rcases heB with rfl | ⟨n, f, i, rfl⟩
          · exact entails_polar_zero_one (isPolarTerm_iff.mp hp).1
          · exact (isZeroTerm_iff.mp hpz).2 f i
        · rcases heC with ⟨m, u, v, hmem, hne, rfl | rfl⟩
          · exact ((hV.entails_iff_entails_polar hp (Fin.last m) hne).mp
              (Variety.entails_of_mem hmem)).1
          · exact ((hV.entails_iff_entails_polar hp (Fin.last m) hne).mp
              (Variety.entails_of_mem hmem)).2
      exact mem_finEquationalTheory_iff.mpr fun _ hA ↦
        hent.satisfiesEquation (Variety.mem_modelClass_iff.mp hA)
    · intro e he
      rw [Variety.modelClass_def] at he
      refine (Variety.entails_iff.mp (Variety.entails_of_mem_finEquationalTheory he)).cut ?_
      rintro ⟨k, u, v⟩ hmem
      rcases Nat.eq_zero_or_pos k with rfl | _
      · exact False.elim ((isEmpty_term_fin_zero (L := L)).false u)
      · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
        by_cases huv : u = v
        · subst huv; exact Derives.refl u
        · have h1mem :
              (⟨m + 1, u, p.relabel (fun _ ↦ Fin.last m)⟩ : L.FinEquation) ∈
                polarZeroBase p ∪ C :=
            Or.inr ⟨m, u, v, hmem, huv, Or.inl rfl⟩
          have h2mem :
              (⟨m + 1, v, p.relabel (fun _ ↦ Fin.last m)⟩ : L.FinEquation) ∈
                polarZeroBase p ∪ C :=
            Or.inr ⟨m, u, v, hmem, huv, Or.inr rfl⟩
          exact (Derives.of_mem_self h1mem).trans (Derives.of_mem_self h2mem).symm
  · let S := polarZeroBase p ∪ C
    have hS_ent : ∀ e ∈ S, V.Entails e.2.1 e.2.2 := fun e he ↦ by
      have he' := (isBasisFor_iff.mp hBasis).1 he
      rw [Variety.modelClass_def] at he'
      exact Variety.entails_of_mem_finEquationalTheory he'
    have hp_const : V.IsConstantTerm p :=
      isConstantTerm_of_polar_zero_one <| hS_ent _ <| Or.inl <|
        mem_polarZeroBase_iff.mpr (Or.inl rfl)
    have hpz : IsZeroTerm V p :=
      isZeroTerm_iff.mpr ⟨hp_const, fun {n} f i ↦ hS_ent _ <| Or.inl <|
        mem_polarZeroBase_iff.mpr (Or.inr ⟨n, f, i, rfl⟩)⟩
    have hp : IsPolarTerm V p := hpz.isPolarTerm
    have hpol : IsPolarized V := isPolarized_iff.mpr ⟨p, hp⟩
    let S' : Set L.FinEquation := {e ∈ S | e.2.1 ≠ e.2.2}
    have hS'_pol : ∀ e ∈ S', IsPolarEquation V e.2.1 e.2.2 := by
      rintro e ⟨heS, hne⟩
      have hent := hS_ent e heS
      have mkPolar : ∀ {m : ℕ} {t₁ t₂ : L.Term (Fin m)}, t₁ ≠ t₂ → V.Entails t₁ t₂ →
          V.IsConstantTerm t₂ → V.IsTermIdempotent t₂ → IsPolarEquation V t₁ t₂ :=
        fun hne' hent' hc2 hi2 ↦ isPolarEquation_iff.mpr
          ⟨hne', hent', hc2.of_entails hent'.symm, hc2, hi2.of_entails hent'.symm, hi2⟩
      rcases heS with heB | heC
      · rw [mem_polarZeroBase_iff] at heB
        rcases heB with rfl | ⟨n, f, i, rfl⟩
        · exact mkPolar hne hent ((isPolarTerm_iff.mp hp).1.relabel _)
            ((isPolarTerm_iff.mp hp).2.relabel _)
        · exact mkPolar hne hent ((isPolarTerm_iff.mp hp).1.relabel _)
            ((isPolarTerm_iff.mp hp).2.relabel _)
      · obtain ⟨n, t, rfl⟩ := hC e heC
        exact mkPolar hne hent ((isPolarTerm_iff.mp hp).1.relabel _)
          ((isPolarTerm_iff.mp hp).2.relabel _)
    have huv₀ : IsPolarEquation V
        (p.relabel (fun _ : Fin 1 ↦ (0 : Fin 2)))
        (p.relabel (fun _ : Fin 1 ↦ (1 : Fin 2))) :=
      hS'_pol ⟨2, p.relabel (fun _ ↦ 0), p.relabel (fun _ ↦ 1)⟩
        ⟨Or.inl (mem_polarZeroBase_iff.mpr (Or.inl rfl)), polar_relabel_zero_ne_one p⟩
    have htfae := isZeroTerm_tfae_of_isPolarized hpol huv₀
    have h31 := htfae.out 3 1
    refine (isPurelyPolarized_iff_forall_isPolarEquation hpol).mpr fun {n} s₁ s₂ hne hent ↦ ?_
    have hdS : Derives S s₁ s₂ := (derives_iff_entails_of_isBasisFor hBasis).mpr hent
    have hdS' : Derives S' s₁ s₂ := hdS.cut fun e heS ↦ by
      by_cases heq : e.2.1 = e.2.2
      · rw [heq]; exact Derives.refl _
      · exact Derives.of_mem_self ⟨heS, heq⟩
    exact h31.mp ⟨p, hpz⟩ S' hS'_pol s₁ s₂ hne hdS'

/-- Model-class equivalence version of the Equational Base Proposition (`Maltsev_II.tex:671-685`).
-/
theorem isPurelyPolarized_iff_exists_polarZeroBase_modelsFinEquations
    [IsEmpty (L.Functions 0)] {V : L.Variety} :
    IsPurelyPolarized V ↔
      ∃ (p : L.Term (Fin 1)) (C : Set L.FinEquation),
        HasPolarEqForm p C ∧
          Variety.modelClass.{u, v, max u w} V =
            modelsFinEquations.{u, v, max u w} (polarZeroBase p ∪ C) := by
  rw [isPurelyPolarized_iff_exists_polarZeroBase.{u, v, w}]
  refine exists_congr fun p ↦ exists_congr fun C ↦ and_congr_right fun _ ↦ ?_
  rw [isBasisFor_finEquationalTheory_iff_modelsFinEquations_eq.{u, v, w},
    Variety.modelClass_def, modelsFinEquations_finEquationalTheory_modelsFinEquations, eq_comm]

end PolarZeroBase

/-! ### Corollary `C:5` and the $\mathcal{C}_\tau$ Unary-Identity Corollary -/

section CorollaryC5

variable {L : Language.{u, v}}

/-- **Corollary `C:5`** (`Maltsev_II.tex:689-691`): if `W` is purely polarized with polar term
`p(x)` and `V` satisfies `p(x) = x`, then the Mal'tsev product `V ∘ W` is an equational variety. -/
theorem maltsevProduct_isEquationalVariety_of_isPurelyPolarized_of_polar_id
    [L.IsAlgebraic] [IsEmpty (L.Functions 0)] {V W : L.Variety}
    (hW : IsPurelyPolarized W) {p : L.Term (Fin 1)} (hp : IsPolarTerm W p)
    (hpV : V.Entails p (Term.var 0)) :
    IsEquationalVariety (Variety.maltsevProduct.{u, v, max u w} V W) := by
  let f : L.Term (Fin 3) := p.relabel (fun _ ↦ 0)
  let g : L.Term (Fin 3) := p.relabel (fun _ ↦ 2)
  have hf011 : f.subst (![Term.var 0, Term.var 1, Term.var 1] : Fin 3 → L.Term ℕ) =
      p.subst (fun _ ↦ Term.var 0) := by
    dsimp only [f]; rw [Term.subst_relabel]; rfl
  have hf001 : f.subst (![Term.var 0, Term.var 0, Term.var 1] : Fin 3 → L.Term ℕ) =
      p.subst (fun _ ↦ Term.var 0) := by
    dsimp only [f]; rw [Term.subst_relabel]; rfl
  have hg001 : g.subst (![Term.var 0, Term.var 0, Term.var 1] : Fin 3 → L.Term ℕ) =
      p.subst (fun _ ↦ Term.var 1) := by
    dsimp only [g]; rw [Term.subst_relabel]; rfl
  refine maltsevProduct_isEquationalVariety_of_terms (isPurelyPolarized_iff.mp hW).2 f g
    (hf011 ▸ hpV.subst fun _ ↦ Term.var 0)
    (hg001 ▸ hpV.subst fun _ ↦ Term.var 1)
    (hf001 ▸ hg001 ▸ (isPolarTerm_iff.mp hp).1.subst _ _)
    (hf001 ▸ (isPolarTerm_iff.mp hp).2.subst _)

/-- **$\mathcal{C}_\tau$ Corollary** (`Maltsev_II.tex:695-697`): if `u(x)` is a unary non-variable
term and `V` satisfies `u(x) = x`, then `V ∘ constAlgVariety L` is an equational variety. -/
theorem maltsevProduct_constAlgVariety_isEquationalVariety_of_unary_id
    [L.IsAlgebraic] [IsEmpty (L.Functions 0)] {V : L.Variety}
    (u : L.Term (Fin 1)) (hu_nv : isVarTerm u = false) (huV : V.Entails u (Term.var 0)) :
    IsEquationalVariety (Variety.maltsevProduct.{u, v, max u w} V (constAlgVariety L)) := by
  have hfn : ∃ n : ℕ, Nonempty (L.Functions n) := by
    cases u with
    | var _ => simp at hu_nv
    | func f _ => exact ⟨_, ⟨f⟩⟩
  exact maltsevProduct_isEquationalVariety_of_isPurelyPolarized_of_polar_id
    (constAlgVariety_isPurelyPolarized hfn) (constAlgVariety_isPolarTerm_of_not_var hu_nv) huV

end CorollaryC5

/-! ### Lemma `L:singlesubalg`, Main Theorem, and Final Corollary -/

section MainPurelyPolarizedTheorem

variable {L : Language.{u, v}}

private lemma replicaCong_equivClass_pole_and_singleton {W : L.Variety} (hW : IsPurelyPolarized W)
    (A : Type w) [L.Structure A] [Nonempty A] :
    ∃ e₀ : A, ∃ _ : IsSubuniverse L A (equivClass (W.replicaCong A) e₀),
      (∀ b : A, IsSubuniverse L A (equivClass (W.replicaCong A) b) ↔ W.replicaCong A e₀ b) ∧
      (∀ b : A, ¬ W.replicaCong A e₀ b → equivClass (W.replicaCong A) b = {b}) := by
  obtain ⟨hW_pol, hW_ti⟩ := isPurelyPolarized_iff.mp hW
  obtain ⟨p, hp⟩ := isPolarized_iff.mp hW_pol
  let e₀ : A := p.realize (fun _ ↦ Classical.arbitrary A)
  have hiff : ∀ b : A,
      IsSubuniverse L A (equivClass (W.replicaCong A) b) ↔ W.replicaCong A e₀ b := by
    intro b
    rw [hp.isSubuniverse_equivClass_iff (W.replicaCong_models A) b]
    exact ⟨fun h ↦ (W.replicaCong A).symm h, fun h ↦ (W.replicaCong A).symm h⟩
  have he₀ : IsSubuniverse L A (equivClass (W.replicaCong A) e₀) :=
    (hiff e₀).mpr ((W.replicaCong A).refl e₀)
  refine ⟨e₀, he₀, hiff, fun b hnb ↦ ?_⟩
  have hnot : ¬ IsIdempotentElem L ((W.replicaCong A).quotMk b) := by
    rw [← isSubuniverse_equivClass_iff_isIdempotentElem_quotMk, hiff b]
    exact hnb
  exact hW_ti.equivClass_eq_singleton_of_not_isIdempotentElem A hnot

/-- Helper for **Lemma `L:singlesubalg`** (`Maltsev_II.tex:706-708`): if `W` is purely polarized
and `A ∈ V ∘ W` is nonempty, there is a distinguished pole `e₀ : A` whose `W`-replica class is
the unique subuniverse class (modelling `V`), while every other class is a singleton. -/
theorem exists_pole_subuniverse_of_isPurelyPolarized {V W : L.Variety} (hW : IsPurelyPolarized W)
    {A : Bundled.{w} L.Structure} [Nonempty A]
    (hA : A ∈ Variety.maltsevProduct.{u, v, w} V W) :
    ∃ e₀ : A, ∃ hsub : IsSubuniverse L A (equivClass (W.replicaCong A) e₀),
      V.Models hsub.substructure ∧
      (∀ b : A, IsSubuniverse L A (equivClass (W.replicaCong A) b) → W.replicaCong A e₀ b) ∧
      (∀ b : A, ¬ W.replicaCong A e₀ b → equivClass (W.replicaCong A) b = {b}) := by
  obtain ⟨e₀, he₀, hiff, hsing⟩ := replicaCong_equivClass_pole_and_singleton hW A
  exact ⟨e₀, he₀, (Variety.mem_maltsevProduct_iff.mp hA) e₀ he₀, fun b hb ↦ (hiff b).mp hb, hsing⟩

/-- **Lemma `L:singlesubalg`** (`Maltsev_II.tex:706-708`): if `W` is purely polarized and
`A ∈ V ∘ W` is nonempty, then `W.replicaCong A` has a unique congruence class that is a
subuniverse of `A`, and every other congruence class is a singleton. -/
theorem existsUnique_isSubuniverse_equivClass_of_isPurelyPolarized
    {V W : L.Variety} (hW : IsPurelyPolarized W) {A : Bundled.{w} L.Structure} [Nonempty A]
    (hA : A ∈ Variety.maltsevProduct.{u, v, w} V W) :
    (∃! C : Set A, (∃ a : A, C = equivClass (W.replicaCong A) a) ∧ IsSubuniverse L A C) ∧
      ∀ a b : A, IsSubuniverse L A (equivClass (W.replicaCong A) a) →
        ¬ (W.replicaCong A) a b → equivClass (W.replicaCong A) b = {b} := by
  obtain ⟨e₀, he₀, _, hsub_iff, hsing⟩ := exists_pole_subuniverse_of_isPurelyPolarized hW hA
  refine ⟨⟨equivClass (W.replicaCong A) e₀, ⟨⟨e₀, rfl⟩, he₀⟩, ?_⟩, fun a b ha hab ↦ ?_⟩
  · rintro C ⟨⟨b, rfl⟩, hb⟩
    exact Congruence.equivClass_eq_iff.mpr ((W.replicaCong A).symm (hsub_iff b hb))
  · refine hsing b fun he₀b ↦ hab ?_
    exact (W.replicaCong A).trans ((W.replicaCong A).symm (hsub_iff a ha)) he₀b

private lemma mem_saturate_iff_of_rel {M : Type w} [L.Structure M] {θ : L.Congruence M}
    {S : L.Substructure M} {x y : M} (hxy : θ x y) :
    x ∈ θ.saturate S ↔ y ∈ θ.saturate S := by
  simp only [Congruence.mem_saturate_iff]
  exact ⟨fun ⟨s, hs, hsx⟩ ↦ ⟨s, hs, θ.trans hsx hxy⟩,
    fun ⟨s, hs, hsy⟩ ↦ ⟨s, hs, θ.trans hsy (θ.symm hxy)⟩⟩

private lemma equivClass_eq_singleton_of_ne_pole {W : L.Variety} (hW : IsPurelyPolarized W)
    {A : Type w} [L.Structure A] [Nonempty A] {e₀ : A}
    (hsubE : IsSubuniverse L A (equivClass (W.replicaCong A) e₀)) {b : A}
    (hnb : ¬ W.replicaCong A e₀ b) :
    equivClass (W.replicaCong A) b = {b} := by
  obtain ⟨hW_pol, hW_ti⟩ := isPurelyPolarized_iff.mp hW
  obtain ⟨p, hp⟩ := isPolarized_iff.mp hW_pol
  have he₀_pole : W.replicaCong A e₀ (p.realize (fun _ ↦ Classical.arbitrary A)) :=
    (hp.isSubuniverse_equivClass_iff (W.replicaCong_models A) e₀).mp hsubE
  have hnot : ¬ IsIdempotentElem L ((W.replicaCong A).quotMk b) := by
    rw [← isSubuniverse_equivClass_iff_isIdempotentElem_quotMk,
      hp.isSubuniverse_equivClass_iff (W.replicaCong_models A) b]
    intro hbp
    exact hnb ((W.replicaCong A).trans he₀_pole ((W.replicaCong A).symm hbp))
  exact hW_ti.equivClass_eq_singleton_of_not_isIdempotentElem A hnot

/-- **Equation `\eqref{E:bartheta}`** (`Maltsev_II.tex:720-723`): when `W` is purely polarized and
`E = (W.replicaCong A).equivClass e₀` is a subuniverse, the congruence join
`W.replicaCong A ⊔ θ` identifies two elements iff either both meet `E` modulo `θ` (`∈ θ.saturate E`)
or neither does and they are `θ`-equivalent. -/
theorem mem_sup_replicaCong_iff {W : L.Variety} (hW : IsPurelyPolarized W)
    {A : Type w} [L.Structure A] [Nonempty A] {e₀ : A}
    (hsubE : IsSubuniverse L A (equivClass (W.replicaCong A) e₀)) (θ : L.Congruence A) (a b : A) :
    (W.replicaCong A ⊔ θ) a b ↔
      (a ∈ θ.saturate hsubE.substructure ∧ b ∈ θ.saturate hsubE.substructure) ∨
        (a ∉ θ.saturate hsubE.substructure ∧ θ a b) := by
  classical
  let ϱ := W.replicaCong A
  let E := hsubE.substructure
  let sat := θ.saturate E
  let rel : A → A → Prop := fun x y ↦ (x ∈ sat ∧ y ∈ sat) ∨ (x ∉ sat ∧ θ x y)
  have hrefl : ∀ x : A, rel x x := fun x ↦ by
    by_cases hx : x ∈ sat
    · exact Or.inl ⟨hx, hx⟩
    · exact Or.inr ⟨hx, θ.refl x⟩
  have hsymm : ∀ {x y : A}, rel x y → rel y x := by
    intro x y h
    rcases h with ⟨hx, hy⟩ | ⟨hx, hxy⟩
    · exact Or.inl ⟨hy, hx⟩
    · exact Or.inr ⟨fun hy ↦ hx ((mem_saturate_iff_of_rel hxy).mpr hy), θ.symm hxy⟩
  have htrans : ∀ {x y z : A}, rel x y → rel y z → rel x z := by
    intro x y z h1 h2
    rcases h1 with ⟨hx, hy⟩ | ⟨hx, hxy⟩
    · rcases h2 with ⟨_, hz⟩ | ⟨hny, _⟩
      · exact Or.inl ⟨hx, hz⟩
      · exact absurd hy hny
    · have hny : y ∉ sat := fun hy ↦ hx ((mem_saturate_iff_of_rel hxy).mpr hy)
      rcases h2 with ⟨hy, _⟩ | ⟨_, hyz⟩
      · exact absurd hy hny
      · exact Or.inr ⟨hx, θ.trans hxy hyz⟩
  have hfun : ∀ {n : ℕ} (f : L.Functions n) {x y : Fin n → A},
      (∀ i, rel (x i) (y i)) → rel (Structure.funMap f x) (Structure.funMap f y) := by
    intro n f x y hxy
    let x' : Fin n → A := fun i ↦
      if hx : x i ∈ sat then Classical.choose (Congruence.mem_saturate_iff.mp hx) else x i
    let y' : Fin n → A := fun i ↦
      if hx : x i ∈ sat then
        have hy : y i ∈ sat := by
          rcases hxy i with ⟨_, hy⟩ | ⟨hnx, _⟩
          · exact hy
          · exact absurd hx hnx
        Classical.choose (Congruence.mem_saturate_iff.mp hy)
      else x i
    have hx_th : ∀ i, θ (x i) (x' i) := fun i ↦ by
      dsimp only [x']
      split_ifs with hx
      · exact θ.symm (Classical.choose_spec (Congruence.mem_saturate_iff.mp hx)).2
      · exact θ.refl (x i)
    have hy_th : ∀ i, θ (y' i) (y i) := fun i ↦ by
      dsimp only [y']
      split_ifs with hx
      · have hy : y i ∈ sat := by
          rcases hxy i with ⟨_, hy⟩ | ⟨hnx, _⟩
          · exact hy
          · exact absurd hx hnx
        exact (Classical.choose_spec (Congruence.mem_saturate_iff.mp hy)).2
      · rcases hxy i with ⟨hx', _⟩ | ⟨_, hθ⟩
        · exact absurd hx' hx
        · exact hθ
    have hxy_ϱ : ∀ i, ϱ (x' i) (y' i) := fun i ↦ by
      dsimp only [x', y']
      split_ifs with hx
      · have hy : y i ∈ sat := by
          rcases hxy i with ⟨_, hy⟩ | ⟨hnx, _⟩
          · exact hy
          · exact absurd hx hnx
        have hxE : Classical.choose (Congruence.mem_saturate_iff.mp hx) ∈ equivClass ϱ e₀ := by
          have hm := (Classical.choose_spec (Congruence.mem_saturate_iff.mp hx)).1
          simpa only [E, ← SetLike.mem_coe, IsSubuniverse.coe_substructure] using hm
        have hyE : Classical.choose (Congruence.mem_saturate_iff.mp hy) ∈ equivClass ϱ e₀ := by
          have hm := (Classical.choose_spec (Congruence.mem_saturate_iff.mp hy)).1
          simpa only [E, ← SetLike.mem_coe, IsSubuniverse.coe_substructure] using hm
        exact ϱ.trans (Congruence.mem_equivClass_iff.mp hxE)
          (ϱ.symm (Congruence.mem_equivClass_iff.mp hyE))
      · exact ϱ.refl _
    have hθ_x : θ (Structure.funMap f x) (Structure.funMap f x') := θ.fun_equiv' f hx_th
    have hθ_y : θ (Structure.funMap f y') (Structure.funMap f y) := θ.fun_equiv' f hy_th
    have hϱ_xy : ϱ (Structure.funMap f x') (Structure.funMap f y') := ϱ.fun_equiv' f hxy_ϱ
    by_cases hfx' : ϱ e₀ (Structure.funMap f x')
    · have hfy' : ϱ e₀ (Structure.funMap f y') := ϱ.trans hfx' hϱ_xy
      have hfx'_mem : Structure.funMap f x' ∈ E := by
        rw [← SetLike.mem_coe, IsSubuniverse.coe_substructure, Congruence.mem_equivClass_iff]
        exact ϱ.symm hfx'
      have hfy'_mem : Structure.funMap f y' ∈ E := by
        rw [← SetLike.mem_coe, IsSubuniverse.coe_substructure, Congruence.mem_equivClass_iff]
        exact ϱ.symm hfy'
      have hx_sat : Structure.funMap f x ∈ sat :=
        Congruence.mem_saturate_iff.mpr ⟨_, hfx'_mem, θ.symm hθ_x⟩
      have hy_sat : Structure.funMap f y ∈ sat :=
        Congruence.mem_saturate_iff.mpr ⟨_, hfy'_mem, hθ_y⟩
      exact Or.inl ⟨hx_sat, hy_sat⟩
    · have hsing := equivClass_eq_singleton_of_ne_pole hW hsubE hfx'
      have hmem_fy' : Structure.funMap f y' ∈ ({Structure.funMap f x'} : Set A) := by
        rw [← hsing, Congruence.mem_equivClass_iff]
        exact ϱ.symm hϱ_xy
      rw [Set.mem_singleton_iff] at hmem_fy'
      have hθ_xy : θ (Structure.funMap f x) (Structure.funMap f y) := by
        rw [hmem_fy'] at hθ_y
        exact θ.trans hθ_x hθ_y
      by_cases hx_sat : Structure.funMap f x ∈ sat
      · exact Or.inl ⟨hx_sat, (mem_saturate_iff_of_rel hθ_xy).mp hx_sat⟩
      · exact Or.inr ⟨hx_sat, hθ_xy⟩
  let R : L.Congruence A :=
    { r := rel
      iseqv := ⟨hrefl, @hsymm, @htrans⟩
      fun_equiv' := hfun }
  have hϱR : ϱ ≤ R := by
    intro x y hxy
    by_cases hx : ϱ e₀ x
    · have hy : ϱ e₀ y := ϱ.trans hx hxy
      have hxE : x ∈ E := by
        rw [← SetLike.mem_coe, IsSubuniverse.coe_substructure, Congruence.mem_equivClass_iff]
        exact ϱ.symm hx
      have hyE : y ∈ E := by
        rw [← SetLike.mem_coe, IsSubuniverse.coe_substructure, Congruence.mem_equivClass_iff]
        exact ϱ.symm hy
      exact Or.inl ⟨θ.le_saturate E hxE, θ.le_saturate E hyE⟩
    · have hsing := equivClass_eq_singleton_of_ne_pole hW hsubE hx
      have hymem : y ∈ ({x} : Set A) := by
        rw [← hsing, Congruence.mem_equivClass_iff]
        exact ϱ.symm hxy
      rw [Set.mem_singleton_iff] at hymem
      subst hymem
      exact R.refl _
  have hθR : θ ≤ R := by
    intro x y hxy
    by_cases hx : x ∈ sat
    · exact Or.inl ⟨hx, (mem_saturate_iff_of_rel hxy).mp hx⟩
    · exact Or.inr ⟨hx, hxy⟩
  have hR_le : R ≤ ϱ ⊔ θ := by
    intro x y hxy
    rcases hxy with ⟨hx, hy⟩ | ⟨_, hθ⟩
    · obtain ⟨s, hsE, hsx⟩ := Congruence.mem_saturate_iff.mp hx
      obtain ⟨t, htE, hty⟩ := Congruence.mem_saturate_iff.mp hy
      have hsϱ : ϱ s e₀ := by
        simpa only [E, ← SetLike.mem_coe, IsSubuniverse.coe_substructure,
          Congruence.mem_equivClass_iff] using hsE
      have htϱ : ϱ t e₀ := by
        simpa only [E, ← SetLike.mem_coe, IsSubuniverse.coe_substructure,
          Congruence.mem_equivClass_iff] using htE
      have hst : (ϱ ⊔ θ) s t := (le_sup_left : ϱ ≤ ϱ ⊔ θ) (ϱ.trans hsϱ (ϱ.symm htϱ))
      have hsx' : (ϱ ⊔ θ) s x := (le_sup_right : θ ≤ ϱ ⊔ θ) hsx
      have hty' : (ϱ ⊔ θ) t y := (le_sup_right : θ ≤ ϱ ⊔ θ) hty
      exact (ϱ ⊔ θ).trans ((ϱ ⊔ θ).symm hsx') ((ϱ ⊔ θ).trans hst hty')
    · exact (le_sup_right : θ ≤ ϱ ⊔ θ) hθ
  have hEq : ϱ ⊔ θ = R := le_antisymm (sup_le hϱR hθR) hR_le
  change (ϱ ⊔ θ) a b ↔ R a b
  rw [hEq]

/-- For any congruence `θ` on `A`, the `W`-replica congruence on `θ.Quotient` equals the
quotient congruence `(W.replicaCong A ⊔ θ) / θ` (`Maltsev_II.tex:735-742`). -/
theorem replicaCong_quotient_eq_quotCongruence {W : L.Variety} (A : Type w) [L.Structure A]
    (θ : L.Congruence A) :
    W.replicaCong θ.Quotient =
      Congruence.quotCongruence (le_sup_right : θ ≤ W.replicaCong A ⊔ θ) := by
  refine le_antisymm ?_ ?_
  · rw [Variety.replicaCong_le_iff]
    have hsupW : W.Models (W.replicaCong A ⊔ θ).Quotient :=
      Variety.replicaCong_le_iff.mp (le_sup_left : W.replicaCong A ≤ W.replicaCong A ⊔ θ)
    exact hsupW.of_equiv
      (Congruence.quotientQuotientEquiv (le_sup_right : θ ≤ W.replicaCong A ⊔ θ)).symm
  · let φ : A →[L] (W.replicaCong θ.Quotient).Quotient :=
      (W.replicaCong θ.Quotient).quotMk.comp θ.quotMk
    have hϱ_le : W.replicaCong A ≤ Congruence.ker φ :=
      Variety.replicaCong_le_ker (W.replicaCong_models θ.Quotient)
    have hθ_le : θ ≤ Congruence.ker φ := fun x y hxy ↦ by
      change (W.replicaCong θ.Quotient).quotMk (θ.quotMk x) =
        (W.replicaCong θ.Quotient).quotMk (θ.quotMk y)
      rw [θ.quotMk_eq_iff.mpr hxy]
    have hsup_le : W.replicaCong A ⊔ θ ≤ Congruence.ker φ := sup_le hϱ_le hθ_le
    intro q₁ q₂ hq
    induction q₁ using Congruence.induction_on with | h x
    induction q₂ using Congruence.induction_on with | h y
    rw [Congruence.quotCongruence_toQuotient] at hq
    have hker := hsup_le hq
    rw [Congruence.ker_rel] at hker
    change (W.replicaCong θ.Quotient).quotMk (θ.toQuotient x) =
      (W.replicaCong θ.Quotient).quotMk (θ.toQuotient y) at hker
    exact (W.replicaCong θ.Quotient).quotMk_eq_iff.mp hker

/-- **Section 6 Main Theorem (`Maltsev_II.tex:710-743`)**: if `W` is a purely polarized variety over
an algebraic language `L`, then `V ∘ W` is an equational variety for every variety `V`. (Note:
the theorem holds without assuming `[IsEmpty (L.Functions 0)]`.) -/
theorem maltsevProduct_isEquationalVariety_of_isPurelyPolarized
    [L.IsAlgebraic] {V W : L.Variety} (hW : IsPurelyPolarized W) :
    IsEquationalVariety (Variety.maltsevProduct.{u, v, max u w} V W) := by
  rw [Variety.isEquationalVariety_maltsevProduct_iff_classH,
    Variety.classH_maltsevProduct_subset_iff_quotient]
  intro A hA θ
  rcases isEmpty_or_nonempty A with hEmpty | _
  · rw [Variety.mem_maltsevProduct_iff]
    intro q _
    obtain ⟨a, _⟩ := θ.quotMk_surjective q
    exact False.elim (hEmpty.false a)
  · obtain ⟨e₀, hsubE, hE_V, _, _⟩ := exists_pole_subuniverse_of_isPurelyPolarized hW hA
    obtain ⟨p, hp⟩ := isPolarized_iff.mp (isPurelyPolarized_iff.mp hW).1
    have hϱ_e₀p : W.replicaCong A e₀ (p.realize (fun _ ↦ Classical.arbitrary A)) :=
      (hp.isSubuniverse_equivClass_iff (W.replicaCong_models A) e₀).mp hsubE
    rw [Variety.mem_maltsevProduct_iff]
    intro q hq_sub
    obtain ⟨a, rfl⟩ := θ.quotMk_surjective q
    have hrep : W.replicaCong θ.Quotient (θ.quotMk e₀) (θ.quotMk a) := by
      have hqp : W.replicaCong θ.Quotient (θ.quotMk a)
          (p.realize (fun _ ↦ θ.quotMk (Classical.arbitrary A))) :=
        (hp.isSubuniverse_equivClass_iff_of_elem
          (W.replicaCong_models θ.Quotient) (θ.quotMk a)
          (θ.quotMk (Classical.arbitrary A))).mp hq_sub
      have hp_eq : p.realize (fun _ ↦ θ.quotMk (Classical.arbitrary A)) =
          θ.quotMk (p.realize (fun _ ↦ Classical.arbitrary A)) :=
        HomClass.realize_term θ.quotMk (t := p) (v := fun _ ↦ Classical.arbitrary A)
      rw [hp_eq] at hqp
      have he₀p_sup : W.replicaCong θ.Quotient (θ.quotMk e₀)
          (θ.quotMk (p.realize (fun _ ↦ Classical.arbitrary A))) := by
        rw [replicaCong_quotient_eq_quotCongruence A θ, Congruence.quotCongruence_quotMk]
        exact (le_sup_left : W.replicaCong A ≤ W.replicaCong A ⊔ θ) hϱ_e₀p
      exact (W.replicaCong θ.Quotient).trans he₀p_sup ((W.replicaCong θ.Quotient).symm hqp)
    have hsub_eq : hq_sub.substructure = hsubE.substructure.map θ.quotMk := by
      apply SetLike.ext
      intro q'
      obtain ⟨b, rfl⟩ := θ.quotMk_surjective q'
      rw [← SetLike.mem_coe, IsSubuniverse.coe_substructure, Congruence.mem_equivClass_iff]
      have hrep_iff : W.replicaCong θ.Quotient (θ.quotMk b) (θ.quotMk a) ↔
          W.replicaCong θ.Quotient (θ.quotMk e₀) (θ.quotMk b) :=
        ⟨fun hb ↦ (W.replicaCong θ.Quotient).trans hrep ((W.replicaCong θ.Quotient).symm hb),
         fun hb ↦ (W.replicaCong θ.Quotient).trans ((W.replicaCong θ.Quotient).symm hb) hrep⟩
      change W.replicaCong θ.Quotient (θ.quotMk b) (θ.quotMk a) ↔
        θ.quotMk b ∈ hsubE.substructure.map θ.quotMk
      rw [hrep_iff, replicaCong_quotient_eq_quotCongruence A θ, Congruence.quotCongruence_quotMk,
        mem_sup_replicaCong_iff hW hsubE θ e₀ b, Substructure.mem_map]
      have he₀_sat : e₀ ∈ θ.saturate hsubE.substructure :=
        θ.le_saturate hsubE.substructure <| by
          rw [← SetLike.mem_coe, IsSubuniverse.coe_substructure, Congruence.mem_equivClass_iff]
          exact (W.replicaCong A).refl e₀
      refine ⟨fun h ↦ ?_, fun ⟨x, hxE, hxb⟩ ↦ ?_⟩
      · rcases h with ⟨_, hb_sat⟩ | ⟨hne₀, _⟩
        · obtain ⟨x, hxE, hxb⟩ := Congruence.mem_saturate_iff.mp hb_sat
          exact ⟨x, hxE, θ.quotMk_eq_iff.mpr hxb⟩
        · exact absurd he₀_sat hne₀
      · left
        exact ⟨he₀_sat, Congruence.mem_saturate_iff.mpr ⟨x, hxE, θ.quotMk_eq_iff.mp hxb⟩⟩
    rw [hsub_eq]
    exact (hE_V.quotient (θ.restrict hsubE.substructure)).of_equiv
      (Congruence.secondIsoRange θ hsubE.substructure)

/-- **Final Corollary** (`Maltsev_II.tex:745-747`): for any variety `V` over an algebraic
language `L`, the Mal'tsev product `V ∘ constAlgVariety L` is an equational variety. (Note:
the corollary holds without assuming `[IsEmpty (L.Functions 0)]`.) -/
theorem maltsevProduct_constAlgVariety_isEquationalVariety
    [L.IsAlgebraic] (V : L.Variety) :
    IsEquationalVariety (Variety.maltsevProduct.{u, v, max u w} V (constAlgVariety L)) := by
  by_cases hfn : ∃ n : ℕ, Nonempty (L.Functions n)
  · exact maltsevProduct_isEquationalVariety_of_isPurelyPolarized
      (constAlgVariety_isPurelyPolarized hfn)
  · have h_univ : Variety.maltsevProduct.{u, v, max u w} V (constAlgVariety L) = Set.univ := by
      refine Set.eq_univ_iff_forall.mpr fun A ↦ Variety.mem_maltsevProduct_iff.mpr fun a hsub ↦ ?_
      have hbotW : (constAlgVariety L).Models (⊥ : L.Congruence A).Quotient := fun e he ↦ by
        rcases constAlgVariety_entails_iff.mp (Variety.entails_of_mem he) with heq | ⟨hnv, _⟩
        · intro v; rw [heq]
        · cases h : e.2.1 with
          | var _ => simp [h] at hnv
          | func f _ => exact False.elim (hfn ⟨_, ⟨f⟩⟩)
      have hle_bot : (constAlgVariety L).replicaCong A ≤ ⊥ :=
        Variety.replicaCong_le_iff.mpr hbotW
      have hss : Subsingleton hsub.substructure := ⟨fun x y ↦ by
        have hx : ((constAlgVariety L).replicaCong A) x.1 a := by
          simpa only [← SetLike.mem_coe, IsSubuniverse.coe_substructure,
            Congruence.mem_equivClass_iff] using x.2
        have hy : ((constAlgVariety L).replicaCong A) y.1 a := by
          simpa only [← SetLike.mem_coe, IsSubuniverse.coe_substructure,
            Congruence.mem_equivClass_iff] using y.2
        have hxa : x.1 = a := hle_bot hx
        have hya : y.1 = a := hle_bot hy
        exact Subtype.ext (hxa.trans hya.symm)⟩
      intro e _ v
      exact Subsingleton.elim _ _
    rw [h_univ]
    exact isEquationalVariety_univ

end MainPurelyPolarizedTheorem

end Papers.arxiv_2404_08843
