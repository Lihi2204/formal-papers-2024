module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicanor Carrasco-Vargas, "On a Rice theorem
   for dynamical properties of SFTs on groups", arXiv:2401.10347,
   https://arxiv.org/abs/2401.10347, DOI: https://doi.org/10.1007/s00013-025-02125-x. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_10347.Operations

/-!
# Berger Properties and Rice-Like Undecidability Theorems for SFTs

Formalizes Berger properties (`def:Berger`), the Adian–Rabin-style undecidability theorem for
Berger properties of `G`-SFTs (`thm:adian-rabin-for-sfts`), the monotone Rice corollary for
properties preserved by topological factors or extensions (`cor:rice-for-monotone-properties`), and
the nonempty-witness criterion for "or empty" and "and nonempty" variants (`Remark criterion`).

## Main declarations

* `Papers.arxiv_2401_10347.mulSubshiftEquivProdCongr`,
  `Papers.arxiv_2401_10347.mulSubshiftEquivSumCongr`: functoriality of `MulSubshift.prod` and
  `MulSubshift.sum` under topological conjugacy.
* `Papers.arxiv_2401_10347.IsBergerProperty` (`def:Berger`): Berger dynamical property of
  `G`-SFTs.
* `Papers.arxiv_2401_10347.IsNonemptyBergerProperty`,
  `Papers.arxiv_2401_10347.IsNonemptyBergerProperty.or_empty`,
  `Papers.arxiv_2401_10347.IsNonemptyBergerProperty.and_nonempty`: nonempty-`X_pos` criterion
  (`Remark criterion`).
* `Papers.arxiv_2401_10347.dominoProblem_manyOneReducible_of_isBergerProperty`,
  `Papers.arxiv_2401_10347.not_decidableOnPresentations_of_isBergerProperty`: Adian–Rabin-type
  undecidability theorem for Berger properties (`thm:adian-rabin-for-sfts`).
* `Papers.arxiv_2401_10347.PreservedByFactors`,
  `Papers.arxiv_2401_10347.PreservedByExtensions`,
  `Papers.arxiv_2401_10347.PreservedBySFTFactors`,
  `Papers.arxiv_2401_10347.PreservedBySFTExtensions`,
  `Papers.arxiv_2401_10347.not_decidableOnPresentations_of_preservedByFactors_of_bot`,
  `Papers.arxiv_2401_10347.not_decidableOnPresentations_of_preservedByExtensions_of_not_bot`:
  monotone Rice theorem (`cor:rice-for-monotone-properties`) and necessity of the empty-subshift
  condition via `HasFixedPoint`.

## Source correspondence

* `main.tex` (`arXiv:2401.10347`):
  - `def:Berger` (lines 212–223),
  - `thm:adian-rabin-for-sfts` (lines 225–242),
  - `cor:rice-for-monotone-properties` (lines 247–253),
  - `Remark criterion` (lines 264–266).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2401_10347

open Set Function SymbolicDynamics.FullShift
open scoped Papers.arxiv_2401_10347

/-! ### 1. Conjugacy congruence for product and disjoint-union subshifts -/

section ConjugacyCombinators

/-- Product congruence of `MulSubshiftEquiv`. -/
def mulSubshiftEquivProdCongr {A₁ B₁ A₂ B₂ G : Type*}
    [TopologicalSpace A₁] [TopologicalSpace B₁] [TopologicalSpace A₂] [TopologicalSpace B₂]
    [Monoid G] {X₁ : MulSubshift A₁ G} {Y₁ : MulSubshift B₁ G}
    {X₂ : MulSubshift A₂ G} {Y₂ : MulSubshift B₂ G}
    (e₁ : MulSubshiftEquiv X₁ Y₁) (e₂ : MulSubshiftEquiv X₂ Y₂) :
    MulSubshiftEquiv (X₁.prod X₂) (Y₁.prod Y₂) :=
  let h₁ : X₁.prod X₂ ≃ₜ X₁ × X₂ := X₁.prodHomeomorph X₂
  let h₂ : Y₁.prod Y₂ ≃ₜ Y₁ × Y₂ := Y₁.prodHomeomorph Y₂
  let pEq : X₁ × X₂ ≃ₜ Y₁ × Y₂ :=
    { toFun := fun p ↦ (e₁ p.1, e₂ p.2)
      invFun := fun q ↦ (e₁.symm q.1, e₂.symm q.2)
      left_inv := fun p ↦ Prod.ext (e₁.symm_apply_apply p.1) (e₂.symm_apply_apply p.2)
      right_inv := fun q ↦ Prod.ext (e₁.apply_symm_apply q.1) (e₂.apply_symm_apply q.2)
      continuous_toFun :=
        (e₁.continuous.comp continuous_fst).prodMk (e₂.continuous.comp continuous_snd)
      continuous_invFun :=
        (e₁.symm.continuous.comp continuous_fst).prodMk
          (e₂.symm.continuous.comp continuous_snd) }
  { toHomeomorph := h₁.trans (pEq.trans h₂.symm)
    map_shift' := fun g z ↦ by
      apply h₂.injective
      change h₂ (h₂.symm (e₁ (h₁ ((X₁.prod X₂).restrictShift g z)).1,
          e₂ (h₁ ((X₁.prod X₂).restrictShift g z)).2)) =
        h₂ ((Y₁.prod Y₂).restrictShift g (h₂.symm (e₁ (h₁ z).1, e₂ (h₁ z).2)))
      dsimp only [h₁, h₂]
      rw [Homeomorph.apply_symm_apply, MulSubshift.prodHomeomorph_restrictShift,
        MulSubshift.prodHomeomorph_restrictShift, Homeomorph.apply_symm_apply]
      exact Prod.ext (e₁.map_restrictShift g ((X₁.prodHomeomorph X₂) z).1)
        (e₂.map_restrictShift g ((X₁.prodHomeomorph X₂) z).2) }

/-- Disjoint-union congruence of `MulSubshiftEquiv`. -/
def mulSubshiftEquivSumCongr {A₁ B₁ A₂ B₂ G : Type*}
    [TopologicalSpace A₁] [TopologicalSpace B₁] [TopologicalSpace A₂] [TopologicalSpace B₂]
    [Monoid G] {X₁ : MulSubshift A₁ G} {Y₁ : MulSubshift B₁ G}
    {X₂ : MulSubshift A₂ G} {Y₂ : MulSubshift B₂ G}
    (e₁ : MulSubshiftEquiv X₁ Y₁) (e₂ : MulSubshiftEquiv X₂ Y₂) :
    MulSubshiftEquiv (X₁.sum X₂) (Y₁.sum Y₂) :=
  let h₁ : X₁.sum X₂ ≃ₜ X₁ ⊕ X₂ := X₁.sumHomeomorph X₂
  let h₂ : Y₁.sum Y₂ ≃ₜ Y₁ ⊕ Y₂ := Y₁.sumHomeomorph Y₂
  let sEq : X₁ ⊕ X₂ ≃ₜ Y₁ ⊕ Y₂ :=
    { toFun := Sum.map e₁ e₂
      invFun := Sum.map e₁.symm e₂.symm
      left_inv := fun s ↦ by cases s <;> simp
      right_inv := fun s ↦ by cases s <;> simp
      continuous_toFun := continuous_sum_dom.mpr
        ⟨continuous_inl.comp e₁.continuous, continuous_inr.comp e₂.continuous⟩
      continuous_invFun := continuous_sum_dom.mpr
        ⟨continuous_inl.comp e₁.symm.continuous, continuous_inr.comp e₂.symm.continuous⟩ }
  { toHomeomorph := h₁.trans (sEq.trans h₂.symm)
    map_shift' := fun g z ↦ by
      apply h₂.injective
      change h₂ (h₂.symm (Sum.map e₁ e₂ (h₁ ((X₁.sum X₂).restrictShift g z)))) =
        h₂ ((Y₁.sum Y₂).restrictShift g (h₂.symm (Sum.map e₁ e₂ (h₁ z))))
      dsimp only [h₁, h₂]
      rw [Homeomorph.apply_symm_apply, MulSubshift.sumHomeomorph_restrictShift,
        MulSubshift.sumHomeomorph_restrictShift, Homeomorph.apply_symm_apply]
      cases hz : (X₁.sumHomeomorph X₂) z with
      | inl x => simp [e₁.map_restrictShift]
      | inr y => simp [e₂.map_restrictShift] }

theorem mulSubshift_bot_prod {A B G : Type*} [TopologicalSpace A] [TopologicalSpace B] [Monoid G]
    (Y : MulSubshift B G) :
    (⊥ : MulSubshift A G).prod Y = ⊥ :=
  MulSubshift.ext fun _ ↦
    ⟨fun hz ↦ False.elim ((MulSubshift.mem_prod_iff.mp hz).1), fun hz ↦ False.elim hz⟩

end ConjugacyCombinators

/-! ### 2. Berger properties (`def:Berger`) and criterion (`Remark criterion`) -/

/-- A dynamical property `P` of `G`-SFTs is a **Berger property** (`def:Berger`) if there exist
`G`-SFTs `X_pos` and `X_neg` such that `X_pos` satisfies `P`, every `G`-SFT factoring onto
`X_neg` fails `P`, and there exists a subshift morphism `X_pos → X_neg`. -/
def IsBergerProperty (G : Type*) [Monoid G] [IsLeftCancelMul G]
    (P : ∀ {A : Type} [TopologicalSpace A], MulSubshift A G → Prop) : Prop :=
  IsDynamicalProperty G P ∧
    ∃ (A_pos : Type) (_ : TopologicalSpace A_pos) (_ : DiscreteTopology A_pos) (_ : Finite A_pos)
      (X_pos : MulSubshift A_pos G)
      (A_neg : Type) (_ : TopologicalSpace A_neg) (_ : DiscreteTopology A_neg) (_ : Finite A_neg)
      (X_neg : MulSubshift A_neg G),
      IsSFT X_pos ∧ IsSFT X_neg ∧
        P X_pos ∧
        (∀ {B : Type} [TopologicalSpace B] [DiscreteTopology B] [Finite B]
          (Z : MulSubshift B G), IsSFT Z → (∃ Φ : Z → X_neg, Z.IsFactorMap X_neg Φ) → ¬ P Z) ∧
        ∃ Ψ : X_pos → X_neg, X_pos.IsMorphism X_neg Ψ

theorem isBergerProperty_def (G : Type*) [Monoid G] [IsLeftCancelMul G]
    (P : ∀ {A : Type} [TopologicalSpace A], MulSubshift A G → Prop) :
    IsBergerProperty G P =
      (IsDynamicalProperty G P ∧
        ∃ (A_pos : Type) (_ : TopologicalSpace A_pos) (_ : DiscreteTopology A_pos)
          (_ : Finite A_pos) (X_pos : MulSubshift A_pos G)
          (A_neg : Type) (_ : TopologicalSpace A_neg) (_ : DiscreteTopology A_neg)
          (_ : Finite A_neg) (X_neg : MulSubshift A_neg G),
          IsSFT X_pos ∧ IsSFT X_neg ∧
            P X_pos ∧
            (∀ {B : Type} [TopologicalSpace B] [DiscreteTopology B] [Finite B]
              (Z : MulSubshift B G), IsSFT Z →
                (∃ Φ : Z → X_neg, Z.IsFactorMap X_neg Φ) → ¬ P Z) ∧
            ∃ Ψ : X_pos → X_neg, X_pos.IsMorphism X_neg Ψ) := by rfl

/-- Strong Berger witness with `X_pos` nonempty, yielding `Remark criterion`. -/
def IsNonemptyBergerProperty (G : Type*) [Monoid G] [IsLeftCancelMul G]
    (P : ∀ {A : Type} [TopologicalSpace A], MulSubshift A G → Prop) : Prop :=
  IsDynamicalProperty G P ∧
    ∃ (A_pos : Type) (_ : TopologicalSpace A_pos) (_ : DiscreteTopology A_pos) (_ : Finite A_pos)
      (X_pos : MulSubshift A_pos G)
      (A_neg : Type) (_ : TopologicalSpace A_neg) (_ : DiscreteTopology A_neg) (_ : Finite A_neg)
      (X_neg : MulSubshift A_neg G),
      IsSFT X_pos ∧ IsSFT X_neg ∧
        (X_pos : Set (G → A_pos)).Nonempty ∧
        P X_pos ∧
        (∀ {B : Type} [TopologicalSpace B] [DiscreteTopology B] [Finite B]
          (Z : MulSubshift B G), IsSFT Z → (∃ Φ : Z → X_neg, Z.IsFactorMap X_neg Φ) → ¬ P Z) ∧
        ∃ Ψ : X_pos → X_neg, X_pos.IsMorphism X_neg Ψ

theorem isNonemptyBergerProperty_def (G : Type*) [Monoid G] [IsLeftCancelMul G]
    (P : ∀ {A : Type} [TopologicalSpace A], MulSubshift A G → Prop) :
    IsNonemptyBergerProperty G P =
      (IsDynamicalProperty G P ∧
        ∃ (A_pos : Type) (_ : TopologicalSpace A_pos) (_ : DiscreteTopology A_pos)
          (_ : Finite A_pos) (X_pos : MulSubshift A_pos G)
          (A_neg : Type) (_ : TopologicalSpace A_neg) (_ : DiscreteTopology A_neg)
          (_ : Finite A_neg) (X_neg : MulSubshift A_neg G),
          IsSFT X_pos ∧ IsSFT X_neg ∧
            (X_pos : Set (G → A_pos)).Nonempty ∧
            P X_pos ∧
            (∀ {B : Type} [TopologicalSpace B] [DiscreteTopology B] [Finite B]
              (Z : MulSubshift B G), IsSFT Z →
                (∃ Φ : Z → X_neg, Z.IsFactorMap X_neg Φ) → ¬ P Z) ∧
            ∃ Ψ : X_pos → X_neg, X_pos.IsMorphism X_neg Ψ) := by rfl

@[simp]
theorem isNonemptyBergerProperty_iff {G : Type*} [Monoid G] [IsLeftCancelMul G]
    {P : ∀ {A : Type} [TopologicalSpace A], MulSubshift A G → Prop} :
    IsNonemptyBergerProperty G P ↔
      IsDynamicalProperty G P ∧
        ∃ (A_pos : Type) (_ : TopologicalSpace A_pos) (_ : DiscreteTopology A_pos)
          (_ : Finite A_pos) (X_pos : MulSubshift A_pos G)
          (A_neg : Type) (_ : TopologicalSpace A_neg) (_ : DiscreteTopology A_neg)
          (_ : Finite A_neg) (X_neg : MulSubshift A_neg G),
          IsSFT X_pos ∧ IsSFT X_neg ∧
            (X_pos : Set (G → A_pos)).Nonempty ∧
            P X_pos ∧
            (∀ {B : Type} [TopologicalSpace B] [DiscreteTopology B] [Finite B]
              (Z : MulSubshift B G), IsSFT Z →
                (∃ Φ : Z → X_neg, Z.IsFactorMap X_neg Φ) → ¬ P Z) ∧
            ∃ Ψ : X_pos → X_neg, X_pos.IsMorphism X_neg Ψ := Iff.rfl

theorem IsNonemptyBergerProperty.toIsBergerProperty {G : Type*} [Monoid G] [IsLeftCancelMul G]
    {P : ∀ {A : Type} [TopologicalSpace A], MulSubshift A G → Prop}
    (hP : IsNonemptyBergerProperty G P) :
    IsBergerProperty G P := by
  rcases hP with ⟨hdyn, A₁, t₁, d₁, f₁, X₁, A₂, t₂, d₂, f₂, X₂, h₁, h₂, _, hp, hn, hm⟩
  exact ⟨hdyn, A₁, t₁, d₁, f₁, X₁, A₂, t₂, d₂, f₂, X₂, h₁, h₂, hp, hn, hm⟩

/-- Remark (`criterion`): if `P` is a Berger property witnessed by a nonempty `X_pos`, then
"`P` or empty" is also a Berger property with the same `X_pos` and `X_neg`. -/
theorem IsNonemptyBergerProperty.or_empty {G : Type*} [Monoid G] [IsLeftCancelMul G]
    {P : ∀ {A : Type} [TopologicalSpace A], MulSubshift A G → Prop}
    (hP : IsNonemptyBergerProperty G P) :
    IsBergerProperty G (fun {A} _ X ↦ P X ∨ (X : Set (G → A)) = ∅) := by
  rcases hP with ⟨hdyn, A₁, t₁, d₁, f₁, X₁, A₂, t₂, d₂, f₂, X₂, h₁, h₂, hne, hp, hn, Ψ, hΨ⟩
  refine ⟨?_, A₁, t₁, d₁, f₁, X₁, A₂, t₂, d₂, f₂, X₂, h₁, h₂, .inl hp, ?_, Ψ, hΨ⟩
  · rw [isDynamicalProperty_def]
    intro A B _ _ _ _ _ _ X Y e hX
    rcases hX with hPX | hbot
    · exact .inl ((hdyn.iff_of_equiv e).mp hPX)
    · exact .inr (Set.eq_empty_of_forall_notMem fun y hy ↦ hbot.subset (e.symm ⟨y, hy⟩).2)
  · rintro B _ _ _ Z hZ ⟨Φ, hΦ⟩ (hPZ | hZbot)
    · exact hn Z hZ ⟨Φ, hΦ⟩ hPZ
    · obtain ⟨x₀, hx₀⟩ := hne
      have hy₀ : (Ψ ⟨x₀, hx₀⟩).1 ∈ X₂ := (Ψ ⟨x₀, hx₀⟩).2
      obtain ⟨z₀, _⟩ := hΦ.2 ⟨_, hy₀⟩
      exact hZbot.subset z₀.2

/-- Remark (`criterion`): if `P` is a Berger property witnessed by a nonempty `X_pos`, then
"`P` and nonempty" is also a Berger property with the same `X_pos` and `X_neg`. -/
theorem IsNonemptyBergerProperty.and_nonempty {G : Type*} [Monoid G] [IsLeftCancelMul G]
    {P : ∀ {A : Type} [TopologicalSpace A], MulSubshift A G → Prop}
    (hP : IsNonemptyBergerProperty G P) :
    IsBergerProperty G (fun {A} _ X ↦ P X ∧ (X : Set (G → A)).Nonempty) := by
  rcases hP with ⟨hdyn, A₁, t₁, d₁, f₁, X₁, A₂, t₂, d₂, f₂, X₂, h₁, h₂, hne, hp, hn, Ψ, hΨ⟩
  refine ⟨?_, A₁, t₁, d₁, f₁, X₁, A₂, t₂, d₂, f₂, X₂, h₁, h₂, ⟨hp, hne⟩, ?_, Ψ, hΨ⟩
  · rw [isDynamicalProperty_def]
    intro A B _ _ _ _ _ _ X Y e ⟨hPX, x, hx⟩
    exact ⟨(hdyn.iff_of_equiv e).mp hPX, (e ⟨x, hx⟩).1, (e ⟨x, hx⟩).2⟩
  · rintro B _ _ _ Z hZ ⟨Φ, hΦ⟩ ⟨hPZ, _⟩
    exact hn Z hZ ⟨Φ, hΦ⟩ hPZ

/-! ### 3. Adian–Rabin-style theorem for Berger properties (`thm:adian-rabin-for-sfts`) -/

/-- Effective many-one reduction from `dominoProblem gen` to any Berger property
(`thm:adian-rabin-for-sfts`). -/
theorem dominoProblem_manyOneReducible_of_isBergerProperty {G : Type*} {ι : Type} [Group G]
    [Finite ι] [DecidableEq ι] [Primcodable ι] (gen : ι → G)
    (hgen : Group.IsSymmetricGeneratingSet (Set.range gen))
    {P : ∀ {A : Type} [TopologicalSpace A], MulSubshift A G → Prop} (hP : IsBergerProperty G P) :
    dominoProblem gen ≤₀ fun pres : SFTPresentation ι ↦ P (pres.toSubshift gen) := by
  rcases hP with ⟨hdyn, A₁, t₁, d₁, f₁, X₁, A₂, t₂, d₂, f₂, X₂, h₁, h₂, hp, hn, Ψ, hΨ⟩
  obtain ⟨P_pos, ⟨e_pos⟩⟩ := exists_sftPresentation_equiv hgen h₁
  obtain ⟨P_neg, ⟨e_neg⟩⟩ := exists_sftPresentation_equiv hgen h₂
  let f : SFTPresentation ι → SFTPresentation ι :=
    fun Q ↦ P_pos.sumPresentation (Q.prodPresentation P_neg)
  have hf_comp : Computable f :=
    (SFTPresentation.primrec₂_sumPresentation.comp (Primrec.const P_pos)
      (SFTPresentation.primrec₂_prodPresentation.comp Primrec.id
        (Primrec.const P_neg))).to_comp
  refine ⟨f, hf_comp, fun Q ↦ ?_⟩
  have e_sum : MulSubshiftEquiv ((f Q).toSubshift gen)
      ((P_pos.toSubshift gen).sum ((Q.prodPresentation P_neg).toSubshift gen)) :=
    SFTPresentation.toSubshift_sumPresentation_equiv hgen.closure_eq_top P_pos
      (Q.prodPresentation P_neg)
  have e_prod : MulSubshiftEquiv ((Q.prodPresentation P_neg).toSubshift gen)
      ((Q.toSubshift gen).prod (P_neg.toSubshift gen)) :=
    SFTPresentation.toSubshift_prodPresentation_equiv gen Q P_neg
  have e_main : MulSubshiftEquiv ((f Q).toSubshift gen)
      (X₁.sum ((Q.toSubshift gen).prod X₂)) :=
    e_sum.trans (mulSubshiftEquivSumCongr e_pos.symm
      (e_prod.trans (mulSubshiftEquivProdCongr (MulSubshiftEquiv.refl _) e_neg.symm)))
  constructor
  · intro hdp
    rw [dominoProblem_iff] at hdp
    have hbot : (Q.toSubshift gen).prod X₂ = ⊥ := by
      rw [hdp]
      exact mulSubshift_bot_prod X₂
    have e_bot : MulSubshiftEquiv ((f Q).toSubshift gen) X₁ := by
      refine e_main.trans ?_
      rw [hbot]
      exact MulSubshift.sumBotEquiv X₁
    exact (hdyn.iff_of_equiv e_bot).mpr hp
  · intro hPf
    by_contra hne
    rw [dominoProblem_def, ← Set.not_nonempty_iff_eq_empty, not_not] at hne
    have hQne : ((Q.toSubshift gen : MulSubshift (Alphabet Q.alphabet) G) :
        Set (G → Alphabet Q.alphabet)).Nonempty := hne
    have hfacProd : ((Q.toSubshift gen).prod X₂).IsFactorMap X₂
        (fun z ↦ ((Q.toSubshift gen).prodHomeomorph X₂ z).2) :=
      MulSubshift.isFactorMap_prodSnd hQne X₂
    have hfacSum : (X₁.sum ((Q.toSubshift gen).prod X₂)).IsFactorMap X₂
        (MulSubshift.sumElim Ψ (fun z ↦ ((Q.toSubshift gen).prodHomeomorph X₂ z).2)) :=
      MulSubshift.isFactorMap_sumElim_of_right hΨ hfacProd
    have hfac : ((f Q).toSubshift gen).IsFactorMap X₂
        ((MulSubshift.sumElim Ψ (fun z ↦ ((Q.toSubshift gen).prodHomeomorph X₂ z).2)) ∘ e_main) :=
      hfacSum.comp e_main.isFactorMap
    exact hn ((f Q).toSubshift gen) (SFTPresentation.toSubshift_isSFT gen (f Q)) ⟨_, hfac⟩ hPf

/-- Theorem (`thm:adian-rabin-for-sfts`): if `G` has undecidable domino problem, then every
Berger property of `G`-SFTs is undecidable from presentations along any finite symmetric
generating map. -/
theorem not_decidableOnPresentations_of_isBergerProperty {G : Type*} {ι : Type} [Group G]
    [Finite ι] [DecidableEq ι] [Primcodable ι] (gen : ι → G)
    (hgen : Group.IsSymmetricGeneratingSet (Set.range gen))
    (hG : HasUndecidableDominoProblem G)
    {P : ∀ {A : Type} [TopologicalSpace A], MulSubshift A G → Prop} (hP : IsBergerProperty G P) :
    ¬ DecidableOnPresentations gen P := by
  have _ := hG.fg
  have hdp := hasUndecidableDominoProblem_iff.mp hG gen hgen
  intro hdec
  rw [decidableOnPresentations_def] at hdec
  exact hdp (hdec.computable_of_manyOneReducible
    (dominoProblem_manyOneReducible_of_isBergerProperty gen hgen hP))

/-- Existential form of `thm:adian-rabin-for-sfts` providing a finite symmetric generating map
along which the Berger property is undecidable. -/
theorem exists_not_decidableOnPresentations_of_isBergerProperty {G : Type*} [Group G]
    (hG : HasUndecidableDominoProblem G)
    {P : ∀ {A : Type} [TopologicalSpace A], MulSubshift A G → Prop} (hP : IsBergerProperty G P) :
    ∃ (k : ℕ) (gen : Fin k → G),
      Group.IsSymmetricGeneratingSet (Set.range gen) ∧ ¬ DecidableOnPresentations gen P := by
  have _ := hG.fg
  obtain ⟨k, gen, hgen⟩ := exists_symmetric_fin_generating_map G
  exact ⟨k, gen, hgen, not_decidableOnPresentations_of_isBergerProperty gen hgen hG hP⟩

/-! ### 4. Monotone Rice theorem (`cor:rice-for-monotone-properties`) -/

/-- A subshift property is **preserved by factors** if whenever `X` factors onto `Y` and `P X`
holds, then `P Y` holds. -/
def PreservedByFactors (G : Type*) [Monoid G]
    (P : ∀ {A : Type} [TopologicalSpace A], MulSubshift A G → Prop) : Prop :=
  ∀ {A B : Type} [TopologicalSpace A] [DiscreteTopology A] [Finite A]
    [TopologicalSpace B] [DiscreteTopology B] [Finite B]
    {X : MulSubshift A G} {Y : MulSubshift B G} {Φ : X → Y},
    X.IsFactorMap Y Φ → P X → P Y

/-- A subshift property is **preserved by extensions** if whenever `X` factors onto `Y` and `P Y`
holds, then `P X` holds. -/
def PreservedByExtensions (G : Type*) [Monoid G]
    (P : ∀ {A : Type} [TopologicalSpace A], MulSubshift A G → Prop) : Prop :=
  ∀ {A B : Type} [TopologicalSpace A] [DiscreteTopology A] [Finite A]
    [TopologicalSpace B] [DiscreteTopology B] [Finite B]
    {X : MulSubshift A G} {Y : MulSubshift B G} {Φ : X → Y},
    X.IsFactorMap Y Φ → P Y → P X

/-- A subshift property `P` is **preserved by SFT factors** if whenever a `G`-SFT `X` factors
onto a `G`-SFT `Y` and `P X` holds, then `P Y` holds. -/
def PreservedBySFTFactors (G : Type*) [Monoid G] [IsLeftCancelMul G]
    (P : ∀ {A : Type} [TopologicalSpace A], MulSubshift A G → Prop) : Prop :=
  ∀ {A B : Type} [TopologicalSpace A] [DiscreteTopology A] [Finite A]
    [TopologicalSpace B] [DiscreteTopology B] [Finite B]
    {X : MulSubshift A G} {Y : MulSubshift B G} {Φ : X → Y},
    IsSFT X → IsSFT Y → X.IsFactorMap Y Φ → P X → P Y

theorem preservedBySFTFactors_def (G : Type*) [Monoid G] [IsLeftCancelMul G]
    (P : ∀ {A : Type} [TopologicalSpace A], MulSubshift A G → Prop) :
    PreservedBySFTFactors G P =
      (∀ {A B : Type} [TopologicalSpace A] [DiscreteTopology A] [Finite A]
        [TopologicalSpace B] [DiscreteTopology B] [Finite B]
        {X : MulSubshift A G} {Y : MulSubshift B G} {Φ : X → Y},
        IsSFT X → IsSFT Y → X.IsFactorMap Y Φ → P X → P Y) := by rfl

@[simp]
theorem preservedBySFTFactors_iff {G : Type*} [Monoid G] [IsLeftCancelMul G]
    {P : ∀ {A : Type} [TopologicalSpace A], MulSubshift A G → Prop} :
    PreservedBySFTFactors G P ↔
      ∀ {A B : Type} [TopologicalSpace A] [DiscreteTopology A] [Finite A]
        [TopologicalSpace B] [DiscreteTopology B] [Finite B]
        {X : MulSubshift A G} {Y : MulSubshift B G} {Φ : X → Y},
        IsSFT X → IsSFT Y → X.IsFactorMap Y Φ → P X → P Y := Iff.rfl

/-- A subshift property `P` is **preserved by SFT extensions** if whenever a `G`-SFT `X` factors
onto a `G`-SFT `Y` and `P Y` holds, then `P X` holds. -/
def PreservedBySFTExtensions (G : Type*) [Monoid G] [IsLeftCancelMul G]
    (P : ∀ {A : Type} [TopologicalSpace A], MulSubshift A G → Prop) : Prop :=
  ∀ {A B : Type} [TopologicalSpace A] [DiscreteTopology A] [Finite A]
    [TopologicalSpace B] [DiscreteTopology B] [Finite B]
    {X : MulSubshift A G} {Y : MulSubshift B G} {Φ : X → Y},
    IsSFT X → IsSFT Y → X.IsFactorMap Y Φ → P Y → P X

theorem preservedBySFTExtensions_def (G : Type*) [Monoid G] [IsLeftCancelMul G]
    (P : ∀ {A : Type} [TopologicalSpace A], MulSubshift A G → Prop) :
    PreservedBySFTExtensions G P =
      (∀ {A B : Type} [TopologicalSpace A] [DiscreteTopology A] [Finite A]
        [TopologicalSpace B] [DiscreteTopology B] [Finite B]
        {X : MulSubshift A G} {Y : MulSubshift B G} {Φ : X → Y},
        IsSFT X → IsSFT Y → X.IsFactorMap Y Φ → P Y → P X) := by rfl

@[simp]
theorem preservedBySFTExtensions_iff {G : Type*} [Monoid G] [IsLeftCancelMul G]
    {P : ∀ {A : Type} [TopologicalSpace A], MulSubshift A G → Prop} :
    PreservedBySFTExtensions G P ↔
      ∀ {A B : Type} [TopologicalSpace A] [DiscreteTopology A] [Finite A]
        [TopologicalSpace B] [DiscreteTopology B] [Finite B]
        {X : MulSubshift A G} {Y : MulSubshift B G} {Φ : X → Y},
        IsSFT X → IsSFT Y → X.IsFactorMap Y Φ → P Y → P X := Iff.rfl

theorem PreservedByFactors.isDynamicalProperty {G : Type*} [Monoid G]
    {P : ∀ {A : Type} [TopologicalSpace A], MulSubshift A G → Prop}
    (hP : PreservedByFactors G P) :
    IsDynamicalProperty G P := by
  rw [isDynamicalProperty_def]
  intro A B _ _ _ _ _ _ X Y e hX
  exact hP e.isFactorMap hX

theorem PreservedByExtensions.isDynamicalProperty {G : Type*} [Monoid G]
    {P : ∀ {A : Type} [TopologicalSpace A], MulSubshift A G → Prop}
    (hP : PreservedByExtensions G P) :
    IsDynamicalProperty G P := by
  rw [isDynamicalProperty_def]
  intro A B _ _ _ _ _ _ X Y e hX
  exact hP e.symm.isFactorMap hX

theorem PreservedByFactors.toPreservedBySFTFactors {G : Type*} [Monoid G] [IsLeftCancelMul G]
    {P : ∀ {A : Type} [TopologicalSpace A], MulSubshift A G → Prop}
    (hP : PreservedByFactors G P) :
    PreservedBySFTFactors G P :=
  fun _ _ hΦ ↦ hP hΦ

theorem PreservedByExtensions.toPreservedBySFTExtensions {G : Type*} [Monoid G] [IsLeftCancelMul G]
    {P : ∀ {A : Type} [TopologicalSpace A], MulSubshift A G → Prop}
    (hP : PreservedByExtensions G P) :
    PreservedBySFTExtensions G P :=
  fun _ _ hΦ ↦ hP hΦ

theorem preservedByExtensions_iff_preservedByFactors_not {G : Type*} [Monoid G]
    {P : ∀ {A : Type} [TopologicalSpace A], MulSubshift A G → Prop} :
    PreservedByExtensions G P ↔ PreservedByFactors G (fun {_} _ X ↦ ¬ P X) := by
  constructor
  · intro h A B _ _ _ _ _ _ X Y Φ hΦ hnPX hPY
    exact hnPX (h hΦ hPY)
  · intro h A B _ _ _ _ _ _ X Y Φ hΦ hPY
    by_contra hnPX
    exact h hΦ hnPX hPY

theorem preservedBySFTExtensions_iff_preservedBySFTFactors_not {G : Type*} [Monoid G]
    [IsLeftCancelMul G]
    {P : ∀ {A : Type} [TopologicalSpace A], MulSubshift A G → Prop} :
    PreservedBySFTExtensions G P ↔ PreservedBySFTFactors G (fun {_} _ X ↦ ¬ P X) := by
  constructor
  · intro h A B _ _ _ _ _ _ X Y Φ hX hY hΦ hnPX hPY
    exact hnPX (h hX hY hΦ hPY)
  · intro h A B _ _ _ _ _ _ X Y Φ hX hY hΦ hPY
    by_contra hnPX
    exact h hX hY hΦ hnPX hPY

/-- Factor-monotone nontrivial dynamical properties of `G`-SFTs satisfied by `⊥` are Berger
properties. -/
theorem isBergerProperty_of_preservedByFactors_of_bot {G : Type*} [Monoid G] [IsLeftCancelMul G]
    {P : ∀ {A : Type} [TopologicalSpace A], MulSubshift A G → Prop}
    (hdyn : IsDynamicalProperty G P) (hnt : IsNontrivialOnSFTs G P)
    (hfac : PreservedBySFTFactors G P) (hbot : P (⊥ : MulSubshift PUnit G)) :
    IsBergerProperty G P := by
  rw [isNontrivialOnSFTs_def] at hnt
  rcases hnt.2 with ⟨B, tB, dB, fB, Y, hYsft, hnPY⟩
  refine ⟨hdyn, PUnit, inferInstance, inferInstance, inferInstance, ⊥,
    B, tB, dB, fB, Y, isSFT_bot, hYsft, hbot, ?_, ?_⟩
  · rintro C _ _ _ Z hZsft ⟨Φ, hΦ⟩ hPZ
    exact hnPY (hfac hZsft hYsft hΦ hPZ)
  · refine ⟨fun x ↦ False.elim x.2,
      continuous_iff_continuousAt.mpr fun x ↦ False.elim x.2,
      fun _ x ↦ False.elim x.2⟩

/-- Corollary (`cor:rice-for-monotone-properties`, factor-preserved case): every nontrivial
dynamical property of `G`-SFTs preserved by SFT factors and satisfied by `⊥` is undecidable when
`G` has undecidable domino problem. -/
theorem not_decidableOnPresentations_of_preservedByFactors_of_bot {G : Type*} {ι : Type} [Group G]
    [Finite ι] [DecidableEq ι] [Primcodable ι] (gen : ι → G)
    (hgen : Group.IsSymmetricGeneratingSet (Set.range gen))
    (hG : HasUndecidableDominoProblem G)
    {P : ∀ {A : Type} [TopologicalSpace A], MulSubshift A G → Prop}
    (hdyn : IsDynamicalProperty G P) (hnt : IsNontrivialOnSFTs G P)
    (hfac : PreservedBySFTFactors G P) (hbot : P (⊥ : MulSubshift PUnit G)) :
    ¬ DecidableOnPresentations gen P :=
  not_decidableOnPresentations_of_isBergerProperty gen hgen hG
    (isBergerProperty_of_preservedByFactors_of_bot hdyn hnt hfac hbot)

/-- Corollary (`cor:rice-for-monotone-properties`, extension-preserved case): every nontrivial
dynamical property of `G`-SFTs preserved by SFT extensions and not satisfied by `⊥` is undecidable
when `G` has undecidable domino problem. -/
theorem not_decidableOnPresentations_of_preservedByExtensions_of_not_bot {G : Type*} {ι : Type}
    [Group G] [Finite ι] [DecidableEq ι] [Primcodable ι] (gen : ι → G)
    (hgen : Group.IsSymmetricGeneratingSet (Set.range gen))
    (hG : HasUndecidableDominoProblem G)
    {P : ∀ {A : Type} [TopologicalSpace A], MulSubshift A G → Prop}
    (hdyn : IsDynamicalProperty G P) (hnt : IsNontrivialOnSFTs G P)
    (hext : PreservedBySFTExtensions G P) (hnbot : ¬ P (⊥ : MulSubshift PUnit G)) :
    ¬ DecidableOnPresentations gen P := by
  have hnt' : IsNontrivialOnSFTs G (fun {_} _ X ↦ ¬ P X) := by
    rw [isNontrivialOnSFTs_def] at hnt ⊢
    rcases hnt with ⟨⟨A, tA, dA, fA, X, hXsft, hPX⟩, ⟨B, tB, dB, fB, Y, hYsft, hnPY⟩⟩
    exact ⟨⟨B, tB, dB, fB, Y, hYsft, hnPY⟩, ⟨A, tA, dA, fA, X, hXsft, not_not.mpr hPX⟩⟩
  have hnot := not_decidableOnPresentations_of_preservedByFactors_of_bot gen hgen hG hdyn.not hnt'
    (preservedBySFTExtensions_iff_preservedBySFTFactors_not.mp hext) hnbot
  rwa [decidableOnPresentations_not] at hnot

/-- Remark after `cor:rice-for-monotone-properties`: `HasFixedPoint` is preserved by factor maps
(and is decidable by `decidableOnPresentations_hasFixedPoint`), showing that the empty-subshift
assumption in `cor:rice-for-monotone-properties` is necessary. -/
theorem preservedByFactors_hasFixedPoint (G : Type*) [Monoid G] :
    PreservedByFactors G HasFixedPoint :=
  fun hΦ hX ↦ hX.of_isFactorMap hΦ

theorem preservedBySFTFactors_hasFixedPoint (G : Type*) [Monoid G] [IsLeftCancelMul G] :
    PreservedBySFTFactors G HasFixedPoint :=
  PreservedByFactors.toPreservedBySFTFactors (preservedByFactors_hasFixedPoint G)

end Papers.arxiv_2401_10347
