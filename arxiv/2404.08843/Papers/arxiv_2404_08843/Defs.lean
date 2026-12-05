module

public import PaperLib.ModelTheory.UniversalAlgebra.MaltsevProduct

import TauCeti.ModelTheory.Term.Substitution

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomasz Penza, Anna B. Romanowska, "Mal'tsev
   products of varieties, II", arXiv:2404.08843, https://arxiv.org/abs/2404.08843, DOI:
   https://doi.org/10.1007/s00012-022-00777-2. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

/-!
# Definitions, Base Theory $\Sigma^{\mathcal{W}}$, and Replica Congruence Decomposition

This module formalizes the foundational Section 2 and Section 3 prerequisites of Penza and
Romanowska, *"Mal'tsev products of varieties, II"* (`arXiv:2404.08843`):

- `sigmaW` (`PR21` Def. 2.1): the substituted equational set $\Sigma^{\mathcal{W}}$ obtained by
  substituting pairwise $\mathcal{W}$-equivalent $\mathcal{W}$-term idempotents for variables in
  identities of $\Sigma$.
- `classH_maltsevProduct_eq_modelsFinEquations_sigmaW` (Theorem `T:thevar`, `PR21` Lem. 2.2):
  $\mathsf{H}(\mathcal{V} \circ \mathcal{W}) = \mathrm{Mod}(\Sigma^{\mathcal{W}})$ over an
  algebraic language without nullary operation symbols.
- `maltsevProduct_eq_modelsFinEquations_sigmaW` / `isBasisFor_sigmaW_maltsevProduct`
  (unlabelled Corollary after `T:thevar`): when $\mathcal{V} \circ \mathcal{W}$ is a variety,
  $\Sigma^{\mathcal{W}}$ is an equational base for $\mathcal{V} \circ \mathcal{W}$.
- `rhoZero` (Definition `D:ro0`) and `replicaCong_iff_transGen_rhoZero` (Proposition `L:repcong`,
  `PR21` Prop. 3.2): the reflexive symmetric relation $\varrho^0$ whose transitive closure is the
  $\mathcal{W}$-replica congruence $\varrho$.
-/

public section

universe u v w w' u'

open CategoryTheory (Bundled)
open FirstOrder
open FirstOrder.Language
open PaperLib.FirstOrder.Language
open PaperLib.FirstOrder.Language.Congruence (equivClass)

namespace Papers.arxiv_2404_08843

/-! ### Equational Substitutions $\Sigma^{\mathcal{W}}$ and Theorem `T:thevar` -/

section SigmaW

variable {L : Language.{u, v}}

private def elimTermFinZero [IsEmpty (L.Functions 0)] : L.Term (Fin 0) → Empty
  | Term.var i => Fin.elim0 i
  | Term.func (l := 0) f _ => isEmptyElim f
  | Term.func (l := _ + 1) _ ts => elimTermFinZero (ts 0)

/-- Over a language with no nullary function symbols, `L.Term (Fin 0)` is empty. -/
theorem isEmpty_term_fin_zero [IsEmpty (L.Functions 0)] : IsEmpty (L.Term (Fin 0)) :=
  ⟨fun t ↦ (elimTermFinZero t).elim⟩

/-- The set $\Sigma^{\mathcal{W}}$ (`PR21` Def. 2.1) of identities `u(r₁, ..., rₙ) = v(r₁, ..., rₙ)`
obtained from `(u = v) ∈ Σ` by substituting pairwise `W`-equivalent term idempotents `r` of
`W`. -/
def sigmaW (W : L.Variety) (Sigma : Set L.FinEquation) : Set L.FinEquation :=
  {e : L.FinEquation |
    ∃ (n : ℕ) (u v : L.Term (Fin n)) (r : Fin n → L.Term (Fin e.1)),
      (⟨n, u, v⟩ : L.FinEquation) ∈ Sigma ∧
      (∀ i : Fin n, W.IsTermIdempotent (r i)) ∧
      (∀ i j : Fin n, W.Entails (r i) (r j)) ∧
      e.2.1 = u.subst r ∧ e.2.2 = v.subst r}

/-- Definitional equality for `sigmaW`. -/
theorem sigmaW_def (W : L.Variety) (Sigma : Set L.FinEquation) :
    sigmaW W Sigma =
      {e : L.FinEquation |
        ∃ (n : ℕ) (u v : L.Term (Fin n)) (r : Fin n → L.Term (Fin e.1)),
          (⟨n, u, v⟩ : L.FinEquation) ∈ Sigma ∧
          (∀ i : Fin n, W.IsTermIdempotent (r i)) ∧
          (∀ i j : Fin n, W.Entails (r i) (r j)) ∧
          e.2.1 = u.subst r ∧ e.2.2 = v.subst r} := by rfl

/-- Membership characterization of `sigmaW`. -/
@[simp, grind =] theorem mem_sigmaW_iff {W : L.Variety} {Sigma : Set L.FinEquation}
    {e : L.FinEquation} :
    e ∈ sigmaW W Sigma ↔
      ∃ (n : ℕ) (u v : L.Term (Fin n)) (r : Fin n → L.Term (Fin e.1)),
        (⟨n, u, v⟩ : L.FinEquation) ∈ Sigma ∧
        (∀ i : Fin n, W.IsTermIdempotent (r i)) ∧
        (∀ i j : Fin n, W.Entails (r i) (r j)) ∧
        e.2.1 = u.subst r ∧ e.2.2 = v.subst r := by rfl

private lemma entails_chain_of_adj {W : L.Variety} {α : Type u'} {n : ℕ}
    (r : Fin n → L.Term α)
    (hadj : ∀ (i : ℕ) (hi : i + 1 < n), W.Entails (r ⟨i, by omega⟩) (r ⟨i + 1, hi⟩)) :
    ∀ {a b : ℕ} (ha : a < n) (hb : b < n), a ≤ b → W.Entails (r ⟨a, ha⟩) (r ⟨b, hb⟩) := by
  intro a b ha hb hab
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hab
  clear hab
  induction k with
  | zero => exact Variety.Entails.refl W _
  | succ k ih =>
      have hk : a + k < n := by omega
      exact Variety.Entails.trans (ih hk) (hadj (a + k) hb)

/-- Characterization of `sigmaW` matching the adjacent-chain presentation in `Maltsev_II.tex`
(for `n > 0`: `W.Entails (r i) (r (i+1))` and `W.IsTermIdempotent (r 0)`). -/
theorem mem_sigmaW_iff_succ [IsEmpty (L.Functions 0)] {W : L.Variety}
    {Sigma : Set L.FinEquation} {e : L.FinEquation} :
    e ∈ sigmaW W Sigma ↔
      ∃ (n : ℕ) (hn : 0 < n) (u v : L.Term (Fin n)) (r : Fin n → L.Term (Fin e.1)),
        (⟨n, u, v⟩ : L.FinEquation) ∈ Sigma ∧
        (∀ (i : ℕ) (hi : i + 1 < n), W.Entails (r ⟨i, by omega⟩) (r ⟨i + 1, hi⟩)) ∧
        W.IsTermIdempotent (r ⟨0, hn⟩) ∧
        e.2.1 = u.subst r ∧ e.2.2 = v.subst r := by
  refine ⟨?_, ?_⟩
  · rintro ⟨n, u, v, r, hmem, hidem, heq, h1, h2⟩
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact False.elim ((isEmpty_term_fin_zero (L := L)).false u)
    · exact ⟨n, hn, u, v, r, hmem, fun i hi ↦ heq ⟨i, by omega⟩ ⟨i + 1, hi⟩,
        hidem ⟨0, hn⟩, h1, h2⟩
  · rintro ⟨n, hn, u, v, r, hmem, hadj, hidem0, h1, h2⟩
    have hall : ∀ i j : Fin n, W.Entails (r i) (r j) := by
      have h0 : ∀ k : Fin n, W.Entails (r ⟨0, hn⟩) (r k) := fun k ↦
        entails_chain_of_adj r hadj hn k.isLt (Nat.zero_le _)
      intro i j
      exact Variety.Entails.trans (Variety.Entails.symm (h0 i)) (h0 j)
    refine ⟨n, u, v, r, hmem, fun i ↦ hidem0.of_entails (hall ⟨0, hn⟩ i), hall, h1, h2⟩

/-- Substituting `W`-equivalent terms into a `W`-term idempotent yields a term `W`-entailed to
that idempotent. -/
private lemma entails_subst_of_isTermIdempotent {W : L.Variety} {α : Type u'} {β : Type w'}
    {a : L.Term β} (ha : W.IsTermIdempotent a) (t : L.Term α) (r : α → L.Term β)
    (hr : ∀ i, W.Entails (r i) a) :
    W.Entails (t.subst r) a := by
  induction t with
  | var i => exact hr i
  | func f ts ih =>
      simp only [Term.subst]
      exact (Variety.Entails.func f ih).trans ((Variety.isTermIdempotent_iff.mp ha) f)

/-- If `Sigma` is an equational base for `V`, then `modelsFinEquations Sigma = V.modelClass`. -/
theorem modelsFinEquations_eq_modelClass_of_isBasisFor {V : L.Variety} {Sigma : Set L.FinEquation}
    (hSigma : IsBasisFor Sigma (finEquationalTheory (Variety.modelClass.{u, v, max u w} V))) :
    modelsFinEquations.{u, v, max u w} Sigma = Variety.modelClass.{u, v, max u w} V := by
  rw [isBasisFor_finEquationalTheory_iff_modelsFinEquations_eq.{u, v, w},
    Variety.modelClass_def, modelsFinEquations_finEquationalTheory_modelsFinEquations] at hSigma
  rw [Variety.modelClass_def, hSigma]

/-- An equational base `Sigma` for `V` derives the exact same identities as `V.Entails` over
arbitrary variable types `α`. -/
theorem derives_iff_entails_of_isBasisFor {V : L.Variety} {Sigma : Set L.FinEquation}
    (hSigma : IsBasisFor Sigma (finEquationalTheory (Variety.modelClass.{u, v, max u w} V)))
    {α : Type u'} {t₁ t₂ : L.Term α} :
    Derives Sigma t₁ t₂ ↔ V.Entails t₁ t₂ := by
  have hmod : modelsFinEquations.{u, v, max u w} Sigma = Variety.modelClass.{u, v, max u w} V :=
    modelsFinEquations_eq_modelClass_of_isBasisFor hSigma
  have hS_to_V : ∀ e ∈ Sigma, Derives V.equations e.2.1 e.2.2 := by
    intro e he
    have heTh : e ∈ finEquationalTheory (modelsFinEquations.{u, v, max u w} V.equations) := by
      rw [← Variety.modelClass_def, ← hmod]
      exact subset_finEquationalTheory_modelsFinEquations Sigma he
    exact Variety.entails_iff.mp (Variety.entails_of_mem_finEquationalTheory heTh)
  have hV_to_S : ∀ e ∈ V.equations, Derives Sigma e.2.1 e.2.2 := by
    intro e he
    refine derives_fin_iff_forall_modelsFinEquations.{u, v, w}.mpr fun A hA ↦ ?_
    rw [hmod, Variety.mem_modelClass_iff] at hA
    exact hA e he
  refine ⟨fun h ↦ Variety.entails_iff.mpr (h.cut hS_to_V), fun h ↦ ?_⟩
  exact (Variety.entails_iff.mp h).cut hV_to_S

private lemma satisfies_sigmaW_of_mem_maltsevProduct [IsEmpty (L.Functions 0)]
    {V W : L.Variety} {Sigma : Set L.FinEquation}
    (hSigma : IsBasisFor Sigma (finEquationalTheory (Variety.modelClass.{u, v, max u w} V)))
    {A : Bundled.{max u w} L.Structure}
    (hA : A ∈ Variety.maltsevProduct.{u, v, max u w} V W) :
    A ∈ modelsFinEquations.{u, v, max u w} (sigmaW W Sigma) := by
  rw [mem_modelsFinEquations_iff]
  rintro ⟨m, s₁, s₂⟩ hmem_sW
  rcases hmem_sW with ⟨n, u, v, r, hmem, hidem, heq, hs₁, hs₂⟩
  change s₁ = u.subst r at hs₁
  change s₂ = v.subst r at hs₂
  change SatisfiesEquation A s₁ s₂
  rw [hs₁, hs₂, satisfiesEquation_iff]
  intro val
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact False.elim ((isEmpty_term_fin_zero (L := L)).false u)
  · let i₀ : Fin n := ⟨0, hn⟩
    let ϱ := W.replicaCong A
    let a : A := (r i₀).realize val
    have hidem_a : Language.IsIdempotentElem L (ϱ.quotMk a) := by
      have hqm : ϱ.quotMk a = (r i₀).realize (ϱ.quotMk ∘ val) := by
        simpa [a] using (HomClass.realize_term ϱ.quotMk (t := r i₀) (v := val)).symm
      rw [hqm]
      exact (hidem i₀).isIdempotentElem_realize (W.replicaCong_models A) (ϱ.quotMk ∘ val)
    have hsub : IsSubuniverse L A (equivClass ϱ a) :=
      isSubuniverse_equivClass_iff_isIdempotentElem_quotMk.mpr hidem_a
    have hV : V.Models hsub.substructure :=
      (Variety.mem_maltsevProduct_iff.mp hA) a hsub
    have hr_mem : ∀ i : Fin n, (r i).realize val ∈ equivClass ϱ a := by
      intro i
      rw [Congruence.mem_equivClass_iff, ← ϱ.quotMk_eq_iff,
        ← HomClass.realize_term ϱ.quotMk, ← HomClass.realize_term ϱ.quotMk]
      exact satisfiesEquation_iff.mp
        ((heq i i₀).satisfiesEquation (W.replicaCong_models A)) (ϱ.quotMk ∘ val)
    let valSub : Fin n → hsub.substructure := fun i ↦ ⟨(r i).realize val, by
      rw [← SetLike.mem_coe, IsSubuniverse.coe_substructure]
      exact hr_mem i⟩
    have huv : V.Entails u v :=
      (derives_iff_entails_of_isBasisFor hSigma).mp (Derives.of_mem_self hmem)
    have hsat := satisfiesEquation_iff.mp (huv.satisfiesEquation hV) valSub
    have hcoe := congrArg Subtype.val hsat
    change (hsub.substructure.subtype.toHom (u.realize valSub)) =
      (hsub.substructure.subtype.toHom (v.realize valSub)) at hcoe
    rw [← HomClass.realize_term hsub.substructure.subtype.toHom,
      ← HomClass.realize_term hsub.substructure.subtype.toHom] at hcoe
    change u.realize (fun i ↦ (r i).realize val) = v.realize (fun i ↦ (r i).realize val) at hcoe
    rw [Term.realize_subst, Term.realize_subst]
    exact hcoe

private lemma derives_sigmaW_of_mem_finEquationalTheory [IsEmpty (L.Functions 0)]
    {V W : L.Variety} {Sigma : Set L.FinEquation}
    (hSigma : IsBasisFor Sigma (finEquationalTheory (Variety.modelClass.{u, v, max u w} V)))
    {e : L.FinEquation}
    (he : e ∈ finEquationalTheory (Variety.maltsevProduct.{u, v, max u w} V W)) :
    Derives (sigmaW W Sigma) e.2.1 e.2.2 := by
  rcases e with ⟨m, s, t⟩
  let χ : L.Congruence (L.Term (Fin m)) := derivesCongruence (sigmaW W Sigma) (Fin m)
  let ϱT : L.Congruence (L.Term (Fin m)) := derivesCongruence W.equations (Fin m)
  have hle : χ ≤ ϱT := by
    intro t₁ t₂ ht
    rw [derivesCongruence_rel] at ht ⊢
    refine ht.cut ?_
    rintro ⟨k, a, b⟩ hmem_sW
    rcases hmem_sW with ⟨n, u, v, r, _, hidem, heq, ha, hb⟩
    change a = u.subst r at ha
    change b = v.subst r at hb
    change Derives W.equations a b
    rw [ha, hb]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact False.elim ((isEmpty_term_fin_zero (L := L)).false u)
    · let i₀ : Fin n := ⟨0, hn⟩
      have h1 : W.Entails (u.subst r) (r i₀) :=
        entails_subst_of_isTermIdempotent (hidem i₀) u r fun i ↦ heq i i₀
      have h2 : W.Entails (v.subst r) (r i₀) :=
        entails_subst_of_isTermIdempotent (hidem i₀) v r fun i ↦ heq i i₀
      exact Variety.entails_iff.mp (h1.trans h2.symm)
  let Q := χ.Quotient
  let U := ULift.{w} Q
  let eU : U ≃[L] Q := FirstOrder.Language.Equiv.ulift L Q
  let θ : L.Congruence Q := Congruence.quotCongruence hle
  let qEquiv : θ.Quotient ≃[L] ϱT.Quotient := Congruence.quotientQuotientEquiv hle
  let ψ : U →[L] ϱT.Quotient := qEquiv.toHom.comp (θ.quotMk.comp eU.toHom)
  let θU : L.Congruence U := Congruence.ker ψ
  have hθU_W : W.Models θU.Quotient := by
    have hϱW : W.Models ϱT.Quotient := fun eq heq ↦
      derivesCongruence_quotient_satisfies W.equations (Fin m) heq
    exact hϱW.of_injective (Congruence.kerLift ψ) (Congruence.kerLift_injective ψ)
  have hU_mem : Bundled.of (c := L.Structure) U ∈
      Variety.maltsevProduct.{u, v, max u w} V W := by
    refine Variety.mem_maltsevProduct_iff_exists_congruence.mpr ⟨θU, hθU_W, fun a hsub ↦ ?_⟩
    obtain ⟨t₀, ht₀⟩ := χ.quotMk_surjective a.down
    have hidem_t₀ : W.IsTermIdempotent t₀ := by
      have hidem_q : Language.IsIdempotentElem L (θU.quotMk a) :=
        isSubuniverse_equivClass_iff_isIdempotentElem_quotMk.mp hsub
      have hidem_ϱ : Language.IsIdempotentElem L (ψ a) := by
        have hψ : ψ a = Congruence.kerLift ψ (θU.quotMk a) := rfl
        rw [hψ]
        exact hidem_q.map (Congruence.kerLift ψ)
      have hψa : ψ a = ϱT.quotMk t₀ := by
        change qEquiv (θ.quotMk (eU a)) = ϱT.quotMk t₀
        rw [FirstOrder.Language.Equiv.ulift_apply, ← ht₀,
          Congruence.quotientQuotientEquiv_quotMk]
      rw [hψa, Language.isIdempotentElem_iff] at hidem_ϱ
      rw [Variety.isTermIdempotent_iff]
      intro k f
      rw [Variety.entails_iff, ← derivesCongruence_rel, ← ϱT.quotMk_eq_iff]
      change ϱT.quotMk (Structure.funMap f fun _ ↦ t₀) = ϱT.quotMk t₀
      rw [ϱT.quotMk.map_fun]
      exact hidem_ϱ f
    have hV_Sigma : ∀ eq ∈ Sigma, SatisfiesEquation hsub.substructure eq.2.1 eq.2.2 := by
      rintro ⟨n, u, v⟩ hmem
      rw [satisfiesEquation_iff]
      intro val
      have hs_ex : ∀ i : Fin n, ∃ s : L.Term (Fin m), χ.quotMk s = (val i).1.down :=
        fun i ↦ χ.quotMk_surjective (val i).1.down
      choose s hs using hs_ex
      have hW_rel : ∀ i : Fin n, W.Entails (s i) t₀ := fun i ↦ by
        have hmem_i : (val i).1 ∈ equivClass θU a := by
          simpa only [← SetLike.mem_coe, IsSubuniverse.coe_substructure] using (val i).2
        rw [Congruence.mem_equivClass_iff] at hmem_i
        have hψ_eq : ψ (val i).1 = ψ a := hmem_i
        change qEquiv (θ.quotMk (val i).1.down) = qEquiv (θ.quotMk a.down) at hψ_eq
        rw [← hs i, ← ht₀, Congruence.quotientQuotientEquiv_quotMk,
          Congruence.quotientQuotientEquiv_quotMk, ϱT.quotMk_eq_iff,
          derivesCongruence_rel] at hψ_eq
        exact Variety.entails_iff.mpr hψ_eq
      have hs_idem : ∀ i : Fin n, W.IsTermIdempotent (s i) := fun i ↦
        hidem_t₀.of_entails (hW_rel i).symm
      have hs_eq : ∀ i j : Fin n, W.Entails (s i) (s j) := fun i j ↦
        (hW_rel i).trans (hW_rel j).symm
      have h_in_sigmaW : (⟨m, u.subst s, v.subst s⟩ : L.FinEquation) ∈ sigmaW W Sigma :=
        ⟨n, u, v, s, hmem, hs_idem, hs_eq, rfl, rfl⟩
      have hχ_eq : χ.quotMk (u.subst s) = χ.quotMk (v.subst s) :=
        χ.quotMk_eq_iff.mpr (derivesCongruence_rel.mpr (Derives.of_mem_self h_in_sigmaW))
      have hreal_down : u.realize (fun i ↦ (val i).1.down) =
          v.realize (fun i ↦ (val i).1.down) := by
        have hcomp : (fun i ↦ (val i).1.down) = χ.quotMk ∘ s := funext fun i ↦ (hs i).symm
        rw [hcomp, HomClass.realize_term χ.quotMk, HomClass.realize_term χ.quotMk,
          Term.realize_term_eq_subst, Term.realize_term_eq_subst, hχ_eq]
      have hval_eq : u.realize (fun i ↦ (val i).1) = v.realize (fun i ↦ (val i).1) := by
        apply eU.injective
        change eU.toHom (u.realize fun i ↦ (val i).1) = eU.toHom (v.realize fun i ↦ (val i).1)
        rw [← HomClass.realize_term eU.toHom, ← HomClass.realize_term eU.toHom]
        exact hreal_down
      apply Subtype.ext
      change (hsub.substructure.subtype.toHom (u.realize val)) =
        (hsub.substructure.subtype.toHom (v.realize val))
      rw [← HomClass.realize_term hsub.substructure.subtype.toHom,
        ← HomClass.realize_term hsub.substructure.subtype.toHom]
      exact hval_eq
    have hsub_mod : Bundled.of (c := L.Structure) hsub.substructure ∈
        Variety.modelClass.{u, v, max u w} V := by
      rw [← modelsFinEquations_eq_modelClass_of_isBasisFor hSigma]
      exact mem_modelsFinEquations_iff.mpr hV_Sigma
    exact Variety.mem_modelClass_iff.mp hsub_mod
  have hsat := mem_finEquationalTheory_iff.mp he (Bundled.of (c := L.Structure) U) hU_mem
  have hv := satisfiesEquation_iff.mp hsat (fun i : Fin m ↦ ULift.up (χ.quotMk (Term.var i)))
  have hv_down := congrArg ULift.down hv
  have hs_real : ∀ t' : L.Term (Fin m),
      (t'.realize fun i ↦ ULift.up (χ.quotMk (Term.var i))).down = χ.quotMk t' := by
    intro t'
    have hsym : (fun i : Fin m ↦ ULift.up (χ.quotMk (Term.var i))) =
        eU.symm.toHom ∘ (fun i ↦ χ.quotMk (Term.var i)) := rfl
    rw [hsym, HomClass.realize_term eU.symm.toHom]
    change eU (eU.symm (t'.realize fun i ↦ χ.quotMk (Term.var i))) = χ.quotMk t'
    rw [eU.apply_symm_apply]
    have hcomp : (fun i : Fin m ↦ χ.quotMk (Term.var i)) = χ.quotMk ∘ Term.var := rfl
    rw [hcomp, HomClass.realize_term χ.quotMk, Term.realize_var_id]
  rw [hs_real s, hs_real t, χ.quotMk_eq_iff, derivesCongruence_rel] at hv_down
  exact hv_down

/-- **Theorem `T:thevar` (`PR21` Lem. 2.2)**: if `Sigma` is an equational base for `V`, then
`classH (V.maltsevProduct W) = modelsFinEquations (sigmaW W Sigma)` over any algebraic language
without nullary operation symbols. -/
theorem classH_maltsevProduct_eq_modelsFinEquations_sigmaW [L.IsAlgebraic]
    [IsEmpty (L.Functions 0)] {V W : L.Variety} {Sigma : Set L.FinEquation}
    (hSigma : IsBasisFor Sigma (finEquationalTheory (Variety.modelClass.{u, v, max u w} V))) :
    classH (Variety.maltsevProduct.{u, v, max u w} V W) =
      modelsFinEquations.{u, v, max u w} (sigmaW W Sigma) := by
  refine Set.Subset.antisymm ?_ ?_
  · exact classH_subset_modelsFinEquations fun _ hA ↦
      satisfies_sigmaW_of_mem_maltsevProduct hSigma hA
  · rw [Variety.classH_maltsevProduct_eq_classHSP,
      ← modelsFinEquations_finEquationalTheory_eq_classHSP]
    intro B hB
    rw [mem_modelsFinEquations_iff] at hB ⊢
    intro e he
    exact (derives_sigmaW_of_mem_finEquationalTheory hSigma he).sound hB

/-- **Corollary to Theorem `T:thevar`** (`Maltsev_II.tex:139-141`): if the Mal'tsev product
`V ∘ W` is an equational variety, then `V ∘ W = Mod(Σ^W)`. -/
theorem maltsevProduct_eq_modelsFinEquations_sigmaW [L.IsAlgebraic] [IsEmpty (L.Functions 0)]
    {V W : L.Variety} {Sigma : Set L.FinEquation}
    (hSigma : IsBasisFor Sigma (finEquationalTheory (Variety.modelClass.{u, v, max u w} V)))
    (hvar : IsEquationalVariety (Variety.maltsevProduct.{u, v, max u w} V W)) :
    Variety.maltsevProduct.{u, v, max u w} V W =
      modelsFinEquations.{u, v, max u w} (sigmaW W Sigma) := by
  rw [← classH_maltsevProduct_eq_modelsFinEquations_sigmaW hSigma,
    Variety.classH_maltsevProduct_eq_classHSP,
    ← isEquationalVariety_iff_eq_classHSP.mp hvar]

/-- **Corollary to Theorem `T:thevar`** (`Maltsev_II.tex:139-141`): `sigmaW W Sigma` is an
equational base for `finEquationalTheory (V ∘ W)` (and hence for `V ∘ W` whenever `V ∘ W` is
a variety). -/
theorem isBasisFor_sigmaW_maltsevProduct [L.IsAlgebraic] [IsEmpty (L.Functions 0)]
    {V W : L.Variety} {Sigma : Set L.FinEquation}
    (hSigma : IsBasisFor Sigma (finEquationalTheory (Variety.modelClass.{u, v, max u w} V))) :
    IsBasisFor (sigmaW W Sigma)
      (finEquationalTheory (Variety.maltsevProduct.{u, v, max u w} V W)) := by
  rw [isBasisFor_finEquationalTheory_iff_eq_classHSP,
    ← Variety.classH_maltsevProduct_eq_classHSP,
    classH_maltsevProduct_eq_modelsFinEquations_sigmaW hSigma]

end SigmaW

/-! ### Definition `D:ro0` and Proposition `L:repcong` -/

section ReplicaCongruence

variable {L : Language.{u, v}}

/-- Definition `D:ro0`: the binary relation $\varrho^0$ on an $L$-structure $A$, holding for
`a, b : A` iff there exist a finitary identity `p = q` entailed by `W` and elements `d` in `A`
such that `a = p.realize d` and `b = q.realize d`. -/
def rhoZero (W : L.Variety) (A : Type w) [L.Structure A] (a b : A) : Prop :=
  ∃ (n : ℕ) (p q : L.Term (Fin n)) (d : Fin n → A),
    W.Entails p q ∧ a = p.realize d ∧ b = q.realize d

/-- Definitional equality for `rhoZero`. -/
theorem rhoZero_def (W : L.Variety) (A : Type w) [L.Structure A] (a b : A) :
    rhoZero W A a b =
      (∃ (n : ℕ) (p q : L.Term (Fin n)) (d : Fin n → A),
        W.Entails p q ∧ a = p.realize d ∧ b = q.realize d) := by rfl

/-- Unfolding characterization for `rhoZero`. -/
@[simp, grind =] theorem rhoZero_iff {W : L.Variety} {A : Type w} [L.Structure A] {a b : A} :
    rhoZero W A a b ↔
      ∃ (n : ℕ) (p q : L.Term (Fin n)) (d : Fin n → A),
        W.Entails p q ∧ a = p.realize d ∧ b = q.realize d := by rfl

/-- `rhoZero W A` is reflexive. -/
theorem rhoZero_refl (W : L.Variety) (A : Type w) [L.Structure A] (a : A) :
    rhoZero W A a a :=
  ⟨1, Term.var 0, Term.var 0, fun _ ↦ a, Variety.Entails.refl W _, rfl, rfl⟩

/-- `rhoZero W A` is symmetric. -/
theorem rhoZero_symm {W : L.Variety} {A : Type w} [L.Structure A] {a b : A}
    (h : rhoZero W A a b) : rhoZero W A b a :=
  let ⟨n, p, q, d, hpq, ha, hb⟩ := h
  ⟨n, q, p, d, hpq.symm, hb, ha⟩

/-- `rhoZero W A` is compatible with all operation symbols of `L`. -/
theorem rhoZero_funMap {W : L.Variety} {A : Type w} [L.Structure A] {k : ℕ}
    (f : L.Functions k) {u v : Fin k → A} (h : ∀ i : Fin k, rhoZero W A (u i) (v i)) :
    rhoZero W A (Structure.funMap f u) (Structure.funMap f v) := by
  classical
  choose m p q d hpq hu hv using h
  let S := Σ i : Fin k, Fin (m i)
  let N := Fintype.card S
  let e : S ≃ Fin N := Fintype.equivFin S
  let p' : Fin k → L.Term (Fin N) := fun i ↦ (p i).relabel (fun j ↦ e ⟨i, j⟩)
  let q' : Fin k → L.Term (Fin N) := fun i ↦ (q i).relabel (fun j ↦ e ⟨i, j⟩)
  let d' : Fin N → A := fun idx ↦ d (e.symm idx).1 (e.symm idx).2
  refine ⟨N, Term.func f p', Term.func f q', d', Variety.Entails.func f fun i ↦ ?_, ?_, ?_⟩
  · exact (hpq i).relabel fun j ↦ e ⟨i, j⟩
  · rw [Term.realize_func]
    congr 1
    funext i
    rw [hu i, Term.realize_relabel]
    congr 1
    funext j
    dsimp only [Function.comp_def, d']
    rw [Equiv.symm_apply_apply]
  · rw [Term.realize_func]
    congr 1
    funext i
    rw [hv i, Term.realize_relabel]
    congr 1
    funext j
    dsimp only [Function.comp_def, d']
    rw [Equiv.symm_apply_apply]

/-- Compatibility of `Relation.TransGen (rhoZero W A)` with all operation symbols of `L`. -/
private lemma transGen_rhoZero_funMap {W : L.Variety} {A : Type w} [L.Structure A] {k : ℕ}
    (f : L.Functions k) {u v : Fin k → A}
    (h : ∀ i : Fin k, Relation.TransGen (rhoZero W A) (u i) (v i)) :
    Relation.TransGen (rhoZero W A) (Structure.funMap f u) (Structure.funMap f v) := by
  classical
  have step : ∀ (i : Fin k) (x : Fin k → A) {y : A},
      rhoZero W A (x i) y →
      rhoZero W A (Structure.funMap f x) (Structure.funMap f (Function.update x i y)) := by
    intro i x y hxy
    refine rhoZero_funMap f fun j ↦ ?_
    by_cases hj : j = i
    · subst hj; simpa using hxy
    · simp only [Function.update_of_ne hj]; exact rhoZero_refl W A (x j)
  have coord : ∀ (n : ℕ) (hn : n ≤ k) (w : Fin k → A),
      (∀ i : Fin k, i.1 < n → Relation.TransGen (rhoZero W A) (u i) (w i)) →
      (∀ i : Fin k, n ≤ i.1 → w i = u i) →
      Relation.TransGen (rhoZero W A) (Structure.funMap f u) (Structure.funMap f w) := by
    intro n
    induction n with
    | zero =>
        intro _ w _ heq
        have hwu : w = u := funext fun i ↦ heq i (Nat.zero_le _)
        subst hwu
        exact Relation.TransGen.single (rhoZero_refl W A _)
    | succ n ih =>
        intro hn w hlt heq
        let i₀ : Fin k := ⟨n, hn⟩
        let w' : Fin k → A := Function.update w i₀ (u i₀)
        have hprev : Relation.TransGen (rhoZero W A) (Structure.funMap f u)
            (Structure.funMap f w') := by
          refine ih (Nat.le_of_lt hn) w' (fun i hi ↦ ?_) (fun i hi ↦ ?_)
          · have hne : i ≠ i₀ := Fin.ne_of_val_ne (Nat.ne_of_lt hi)
            simp only [w', Function.update_of_ne hne]
            exact hlt i (Nat.lt_trans hi (Nat.lt_succ_self n))
          · by_cases hi0 : i = i₀
            · subst hi0; simp [w']
            · have hi_gt : n + 1 ≤ i.1 := Nat.lt_of_le_of_ne hi (fun h ↦ hi0 (Fin.ext h.symm))
              simp only [w', Function.update_of_ne hi0]
              exact heq i hi_gt
        have hstep_rel : Relation.TransGen (rhoZero W A) (u i₀) (w i₀) :=
          hlt i₀ (Nat.lt_succ_self n)
        have hwalk : ∀ z : A, Relation.TransGen (rhoZero W A) (u i₀) z →
            Relation.TransGen (rhoZero W A) (Structure.funMap f w')
              (Structure.funMap f (Function.update w' i₀ z)) := by
          intro z hz
          induction hz with
          | single hy =>
              exact Relation.TransGen.single (by
                simpa [w'] using step i₀ w' (by simpa [w'] using hy))
          | tail _ hy ihz =>
              exact ihz.tail (by
                simpa [Function.update_idem] using
                  step i₀ (Function.update w' i₀ _) (by simpa using hy))
        have hw_upd : Function.update w' i₀ (w i₀) = w := by
          ext j
          by_cases hj : j = i₀
          · subst hj; simp
          · simp [w', hj]
        exact hprev.trans (hw_upd ▸ hwalk (w i₀) hstep_rel)
  exact coord k le_rfl v (fun i _ ↦ h i) (fun i hi ↦ absurd hi (not_le_of_gt i.isLt))

private lemma transGen_rhoZero_symm {W : L.Variety} {A : Type w} [L.Structure A] {a b : A}
    (h : Relation.TransGen (rhoZero W A) a b) : Relation.TransGen (rhoZero W A) b a := by
  induction h with
  | single h0 => exact Relation.TransGen.single (rhoZero_symm h0)
  | tail _ h0 ih => exact Relation.TransGen.trans (Relation.TransGen.single (rhoZero_symm h0)) ih

/-- `Relation.TransGen (rhoZero W A)` as an `L.Congruence A`. -/
def transGenRhoZeroCong (W : L.Variety) (A : Type w) [L.Structure A] : L.Congruence A where
  r := Relation.TransGen (rhoZero W A)
  iseqv :=
    ⟨fun a ↦ Relation.TransGen.single (rhoZero_refl W A a),
     fun h ↦ transGen_rhoZero_symm h,
     fun h₁ h₂ ↦ h₁.trans h₂⟩
  fun_equiv' {_} f {_ _} h := transGen_rhoZero_funMap f h

/-- Relation unfolding lemma for `transGenRhoZeroCong`. -/
@[simp, grind =] theorem transGenRhoZeroCong_rel (W : L.Variety) (A : Type w) [L.Structure A]
    {a b : A} :
    transGenRhoZeroCong W A a b ↔ Relation.TransGen (rhoZero W A) a b := by rfl

/-- **Proposition `L:repcong`** (`PR21` Prop. 3.2): the `W`-replica congruence of `A` coincides with
the transitive closure of `rhoZero W A`. -/
theorem replicaCong_eq_transGen_rhoZero (W : L.Variety) (A : Type w) [L.Structure A] :
    W.replicaCong A = transGenRhoZeroCong W A := by
  refine le_antisymm ?_ ?_
  · rw [Variety.replicaCong_le_iff]
    intro e he
    rw [satisfiesEquation_iff]
    intro v
    choose d hd using fun i : Fin e.1 ↦ (transGenRhoZeroCong W A).quotMk_surjective (v i)
    have hvd : v = (transGenRhoZeroCong W A).quotMk ∘ d := funext fun i ↦ (hd i).symm
    rw [hvd, HomClass.realize_term (transGenRhoZeroCong W A).quotMk,
      HomClass.realize_term (transGenRhoZeroCong W A).quotMk,
      (transGenRhoZeroCong W A).quotMk_eq_iff, transGenRhoZeroCong_rel]
    exact Relation.TransGen.single ⟨e.1, e.2.1, e.2.2, d, Variety.entails_of_mem he, rfl, rfl⟩
  · intro a b hab
    rw [transGenRhoZeroCong_rel] at hab
    induction hab with
    | single h0 =>
        rcases h0 with ⟨n, p, q, d, hpq, rfl, rfl⟩
        rw [← (W.replicaCong A).quotMk_eq_iff,
          ← HomClass.realize_term (W.replicaCong A).quotMk,
          ← HomClass.realize_term (W.replicaCong A).quotMk]
        exact satisfiesEquation_iff.mp (hpq.satisfiesEquation (W.replicaCong_models A))
          ((W.replicaCong A).quotMk ∘ d)
    | tail _ h0 ih =>
        rcases h0 with ⟨n, p, q, d, hpq, rfl, rfl⟩
        refine (W.replicaCong A).trans ih ?_
        rw [← (W.replicaCong A).quotMk_eq_iff,
          ← HomClass.realize_term (W.replicaCong A).quotMk,
          ← HomClass.realize_term (W.replicaCong A).quotMk]
        exact satisfiesEquation_iff.mp (hpq.satisfiesEquation (W.replicaCong_models A))
          ((W.replicaCong A).quotMk ∘ d)

/-- Pointwise form of **Proposition `L:repcong`**: `W.replicaCong A a b` iff `a` and `b` are
connected by `Relation.TransGen (rhoZero W A)`. -/
theorem replicaCong_iff_transGen_rhoZero (W : L.Variety) (A : Type w) [L.Structure A] {a b : A} :
    W.replicaCong A a b ↔ Relation.TransGen (rhoZero W A) a b := by
  rw [replicaCong_eq_transGen_rhoZero, transGenRhoZeroCong_rel]

/-- Reflexive-transitive closure form of **Proposition `L:repcong`**. -/
theorem replicaCong_iff_reflTransGen_rhoZero (W : L.Variety) (A : Type w) [L.Structure A]
    {a b : A} :
    W.replicaCong A a b ↔ Relation.ReflTransGen (rhoZero W A) a b := by
  rw [replicaCong_iff_transGen_rhoZero]
  exact ⟨Relation.TransGen.to_reflTransGen, fun h ↦ by
    rcases Relation.reflTransGen_iff_eq_or_transGen.mp h with rfl | ht
    · exact Relation.TransGen.single (rhoZero_refl W A _)
    · exact ht⟩

end ReplicaCongruence

end Papers.arxiv_2404_08843
