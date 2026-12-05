module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   José Joaquín Bernal, "Generalized Reed-Muller codes: A new construction of information sets",
   arXiv:2401.16911 (v1), https://arxiv.org/abs/2401.16911. Original paper copyright (c) 2024
   José Joaquín Bernal, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2401_16911.AbelianCode.Dimension
public import TauCeti.InformationTheory.Coding.ParityExtension
public import TauCeti.InformationTheory.Coding.EuclideanDual

/-!
# Check Positions, Information Sets, and Parity-Extension Duality

Formalization of Remark 13 (`\label{check positions union 0}`, `main.tex` lines 293–297) of
José Joaquín Bernal, *"Generalized Reed-Muller codes: A new construction of information sets"*
(`arXiv:2401.16911v1`):

* Equivalence between check-position sets of a linear code and information sets of its Euclidean
  dual (`isCheckPositions_iff_isInformationSet_euclideanDual`).
* Equivalences transferring check positions and information sets between a linear code
  $\mathcal{C}^*$ and its parity extension $\mathcal{C} = \mathrm{parityExtension}\ \mathcal{C}^*$
  (`isInformationSet_parityExtension_image_some_iff`,
  `isCheckPositions_parityExtension_insert_none_iff`,
  `isInformationSet_euclideanDual_parityExtension_insert_none_iff`).

## Main declarations

* `Papers.«arxiv-2401.16911».isCheckPositions_iff_isInformationSet_euclideanDual`,
  `Papers.«arxiv-2401.16911».isInformationSet_parityExtension_image_some_iff`,
  `Papers.«arxiv-2401.16911».isCheckPositions_parityExtension_insert_none_iff`,
  `Papers.«arxiv-2401.16911».isInformationSet_euclideanDual_parityExtension_insert_none_iff`.

## Source correspondence

* `main.tex`: Remark 13 (`\label{check positions union 0}`,
  lines 293–297).
-/

public section

namespace Papers.arxiv_2401_16911

open Finset

/-! ### 1. Check positions and parity-extension duality -/

section CheckPositionDuality

variable {F ι : Type*} [Field F]

private lemma isInformationSet_euclideanDual_of_isInformationSet_compl [Fintype ι]
    {C : TauCeti.LinearCode F ι} {Γ : Set ι} (h : TauCeti.IsInformationSet C Γᶜ) :
    TauCeti.IsInformationSet C.euclideanDual Γ := by
  classical
  let res : C.euclideanDual →ₗ[F] (Γ → F) :=
    (LinearMap.funLeft F F (Subtype.val : Γ → ι)).domRestrict C.euclideanDual
  have hinj : Function.Injective res := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro y hy
    ext j
    have hyΓ : ∀ i : ι, i ∈ Γ → (y : ι → F) i = 0 := fun i hi ↦ congrFun hy ⟨i, hi⟩
    by_cases hj : j ∈ Γ
    · exact hyΓ j hj
    · have hj' : j ∈ Γᶜ := hj
      obtain ⟨x, hx⟩ := h.surjective (Pi.single ⟨j, hj'⟩ (1 : F))
      have hdot : (x : ι → F) ⬝ᵥ (y : ι → F) = 0 :=
        Submodule.mem_euclideanDual.mp y.2 (x : ι → F) x.2
      rw [dotProduct, Finset.sum_eq_single j] at hdot
      · have hxj : (x : ι → F) j = 1 := by
          have := congrFun hx ⟨j, hj'⟩
          simpa using this
        rwa [hxj, one_mul] at hdot
      · intro i _ hij
        by_cases hi : i ∈ Γ
        · rw [hyΓ i hi, mul_zero]
        · have hi' : i ∈ Γᶜ := hi
          have hne : (⟨i, hi'⟩ : ↥(Γᶜ)) ≠ ⟨j, hj'⟩ := fun heq ↦ hij (congrArg Subtype.val heq)
          have hxi : (x : ι → F) i = 0 := by
            have := congrFun hx ⟨i, hi'⟩
            simpa [Pi.single_eq_of_ne hne] using this
          rw [hxi, zero_mul]
      · exact fun hmem ↦ absurd (Finset.mem_univ j) hmem
  have hdimC : Module.finrank F C = Fintype.card ↥(Γᶜ) := by
    rw [h.equiv.finrank_eq, Module.finrank_fintype_fun_eq_card]
  have hcard : Fintype.card Γ + Fintype.card ↥(Γᶜ) = Fintype.card ι := by
    change Fintype.card {x : ι // x ∈ Γ} + Fintype.card {x : ι // ¬x ∈ Γ} = Fintype.card ι
    rw [Fintype.card_subtype_compl, Nat.add_sub_of_le (Fintype.card_subtype_le _)]
  have hdual := Submodule.finrank_add_finrank_euclideanDual C
  have hdim_eq : Module.finrank F C.euclideanDual = Module.finrank F (Γ → F) := by
    rw [Module.finrank_fintype_fun_eq_card]
    omega
  rw [TauCeti.isInformationSet_def]
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim_eq).mp hinj⟩

/-- A subset of coordinates $\Gamma$ is a set of check positions for a linear code $C$ if and only
if $\Gamma$ is an information set for the Euclidean dual $C^\perp$. -/
theorem isCheckPositions_iff_isInformationSet_euclideanDual [Fintype ι]
    (C : TauCeti.LinearCode F ι) (Γ : Set ι) :
    IsCheckPositions C Γ ↔ TauCeti.IsInformationSet C.euclideanDual Γ := by
  rw [isCheckPositions_iff]
  refine ⟨isInformationSet_euclideanDual_of_isInformationSet_compl, fun h ↦ ?_⟩
  have h' : TauCeti.IsInformationSet C.euclideanDual (Γᶜ)ᶜ := by rwa [compl_compl]
  have h'' := isInformationSet_euclideanDual_of_isInformationSet_compl h'
  rwa [Submodule.euclideanDual_euclideanDual] at h''

/-- For any linear code $\mathcal{C}^*$ on $\iota$ and $I \subseteq \iota$, `some '' I` is an
information set for the parity extension $\mathcal{C} = \mathrm{parityExtension}\ \mathcal{C}^*$
iff $I$ is an information set for $\mathcal{C}^*$. -/
theorem isInformationSet_parityExtension_image_some_iff [Fintype ι]
    (Cstar : TauCeti.LinearCode F ι) (I : Set ι) :
    TauCeti.IsInformationSet (TauCeti.parityExtension Cstar) (some '' I) ↔
      TauCeti.IsInformationSet Cstar I := by
  rw [TauCeti.isInformationSet_def, TauCeti.isInformationSet_def]
  let eCode : Cstar ≃ TauCeti.parityExtension Cstar :=
    (TauCeti.parityExtensionEquiv Cstar).toEquiv
  let eIdx : I ≃ (some '' I) := Equiv.Set.image some I (Option.some_injective ι)
  let eFun : (some '' I → F) ≃ (I → F) := Equiv.arrowCongr eIdx.symm (Equiv.refl F)
  let resExt : TauCeti.parityExtension Cstar → (some '' I → F) :=
    fun x i ↦ (x : Option ι → F) i
  let res : Cstar → (I → F) := fun x i ↦ (x : ι → F) i
  have hcomp : eFun ∘ resExt ∘ eCode = res := by
    ext x i
    change (TauCeti.parityExtensionEquiv Cstar x : Option ι → F) (some i.1) = (x : ι → F) i
    rw [TauCeti.coe_parityExtensionEquiv_apply, TauCeti.parityExtend_some]
  change Function.Bijective resExt ↔ Function.Bijective res
  rw [← hcomp, Equiv.comp_bijective]
  exact ⟨fun h ↦ h.comp eCode.bijective,
    fun h ↦ (Function.Bijective.of_comp_iff _ eCode.bijective).mp h⟩

private lemma compl_insert_none_image_some (Γ : Set ι) :
    (insert (none : Option ι) (some '' Γ))ᶜ = some '' Γᶜ := by
  ext j
  cases j with
  | none => simp
  | some i => simp

/-- A subset $\Gamma \subseteq \iota$ is a set of check positions for $\mathcal{C}^*$ iff
$\{0\} \cup \Gamma$ (`insert none (some '' Γ)`) is a set of check positions for
$\mathcal{C} = \mathrm{parityExtension}\ \mathcal{C}^*$. -/
theorem isCheckPositions_parityExtension_insert_none_iff [Fintype ι]
    (Cstar : TauCeti.LinearCode F ι) (Γ : Set ι) :
    IsCheckPositions (TauCeti.parityExtension Cstar) (insert none (some '' Γ)) ↔
      IsCheckPositions Cstar Γ := by
  rw [isCheckPositions_iff, isCheckPositions_iff, compl_insert_none_image_some,
    isInformationSet_parityExtension_image_some_iff]

/-- A subset $\Gamma \subseteq \iota$ is a set of check positions for $\mathcal{C}^*$ iff
$\{0\} \cup \Gamma$ (`insert none (some '' Γ)`) is an information set for the Euclidean dual
$(\mathrm{parityExtension}\ \mathcal{C}^*)^\perp$. -/
theorem isInformationSet_euclideanDual_parityExtension_insert_none_iff [Fintype ι]
    (Cstar : TauCeti.LinearCode F ι) (Γ : Set ι) :
    TauCeti.IsInformationSet (TauCeti.parityExtension Cstar).euclideanDual
        (insert none (some '' Γ)) ↔
      IsCheckPositions Cstar Γ := by
  rw [← isCheckPositions_iff_isInformationSet_euclideanDual,
    isCheckPositions_parityExtension_insert_none_iff]

theorem IsCheckPositions.isInformationSet_parityExtension_compl [Fintype ι]
    {C : TauCeti.LinearCode F ι} {Γ : Set ι} (h : IsCheckPositions C Γ) :
    TauCeti.IsInformationSet (TauCeti.parityExtension C) (some '' Γᶜ) :=
  (isInformationSet_parityExtension_image_some_iff C Γᶜ).mpr (isCheckPositions_iff.mp h)

theorem IsCheckPositions.parityExtension [Fintype ι]
    {C : TauCeti.LinearCode F ι} {Γ : Set ι} (h : IsCheckPositions C Γ) :
    IsCheckPositions (TauCeti.parityExtension C) (insert none (some '' Γ)) :=
  (isCheckPositions_parityExtension_insert_none_iff C Γ).mpr h

theorem IsCheckPositions.isInformationSet_euclideanDual [Fintype ι]
    {C : TauCeti.LinearCode F ι} {Γ : Set ι} (h : IsCheckPositions C Γ) :
    TauCeti.IsInformationSet C.euclideanDual Γ := by
  classical exact (isCheckPositions_iff_isInformationSet_euclideanDual C Γ).mp h

end CheckPositionDuality

end Papers.arxiv_2401_16911
