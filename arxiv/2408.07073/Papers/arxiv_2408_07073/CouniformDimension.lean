module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sebastián Higuera, Armando Reyes, "Uniform
   and couniform dimensions of inverse polynomial modules over skew Ore polynomials",
   arXiv:2408.07073v1, https://arxiv.org/abs/2408.07073v1. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2408_07073.CouniformProperties
public import Papers.arxiv_2408_07073.UniformDimension

import Mathlib.RingTheory.Jacobson.Ideal

/-!
# Couniform Dimension of Inverse Polynomial Modules

This module formalizes Lemmas 4.3, 4.5, 4.6, Remark 4.4, Theorem 4.7, and Corollaries 4.8–4.9
from Section 4 (`\label{couniformdimension}`) of Sebastián Higuera and Armando Reyes, *Uniform and
couniform dimensions of inverse polynomial modules over skew Ore polynomials*, `arXiv:2408.07073`
(`math.RA`).

## Main declarations

- `InversePolyModule.inversePolySubmodule_eq_top_iff`, `InversePolyModule.inversePolySubmodule_sup`:
  top-reflection and binary supremum compatibility for $N[x^{-1}]_A$.
- `isSuperfluous_of_inversePolySubmodule`,
  `isSuperfluous_inversePolySubmodule_of_delta_mem_jacobson`,
  `isSuperfluous_inversePolySubmodule_of_isRightPerfect_delta_mem_jacobson`,
  `isSuperfluous_inversePolySubmodule_of_delta_eq_zero`,
  `isSuperfluous_inversePolySubmodule_of_isRightPerfect_delta_eq_zero`:
  Lemma 4.3 (`\label{AnninLemma2.8}`) and Remark 4.4 (`\label{Remarkguapo}`).
- `eq_top_of_arbitrarily_large_topDeg`, `isHollowModule_inversePolyModule_of_isSimpleModule`:
  Lemma 4.5 (`\label{Lemmaspecialcase}`), valid for arbitrary $(\sigma, \delta)$.
- `isHollowModule_of_isHollowModule_inversePolyModule`,
  `isHollowModule_inversePolyModule_of_delta_mem_jacobson`,
  `isHollowModule_inversePolyModule_of_isRightPerfect_delta_mem_jacobson`,
  `isHollowModule_inversePolyModule_of_delta_eq_zero`,
  `isHollowModule_inversePolyModule_of_isRightPerfect_delta_eq_zero`:
  Lemma 4.6 (`\label{AnninLemma2.9}`).
- `couniformDim_le_couniformDim_inversePolyModule`,
  `couniformDim_inversePolyModule_of_delta_mem_jacobson`,
  `couniformDim_inversePolyModule_of_isRightPerfect_delta_mem_jacobson`,
  `couniformDim_inversePolyModule_of_isSemisimpleRing`,
  `couniformDim_inversePolyModule_of_delta_eq_zero`,
  `couniformDim_inversePolyModule_of_isRightPerfect_delta_eq_zero`,
  `couniformDim_inversePolyModule_of_isRightPerfect_refl`: Theorem 4.7 (`\label{Annintheorem2.10}`),
  Corollary 4.8 (`\label{SkewOreTheorem2.10}`), and Corollary 4.9
  (`\cite[Theorem 2.10]{Annin2005}`).

## Formalization notes

- Lemma 4.3 (`\label{AnninLemma2.8}`), Remark 4.4 (`\label{Remarkguapo}`), Lemma 4.6
  (`\label{AnninLemma2.9}`), Theorem 4.7 (`\label{Annintheorem2.10}`), and Corollary 4.8
  (`\label{SkewOreTheorem2.10}`) are false as stated for $\delta \neq 0$ without radical
  compatibility on $\delta$ (refuted on $R = \mathbb{F}_2[\varepsilon]/(\varepsilon^2)$ in
  `Papers.«arxiv-2408.07073».DualAndErrata`; see `README.md#formalization-notes` #3). They hold
  sharply whenever $\delta(R) \subseteq J(R)$ (in particular when $\delta = 0$) or when $R$ is
  semisimple.
-/

@[expose] public section

namespace Papers.arxiv_2408_07073

open MulOpposite

universe u v w

/-! ### 1. Additional lattice properties of $N[x^{-1}]_A$ and functoriality -/

namespace InversePolyModule

section SubmoduleSupTop

variable {R : Type u} {M : Type v} [Ring R] [AddCommGroup M] [Module Rᵐᵒᵖ M]
  (σ : R ≃+* R) (δ : TauCeti.SigmaDerivation σ.toRingHom.toIntAlgHom)
  (hδ : IsLocallyNilpotent δ) (hcompat : IsSkewOreCompatible σ δ)

@[simp]
theorem inversePolySubmodule_eq_top_iff (N : Submodule Rᵐᵒᵖ M) :
    let _ := SkewOrePoly.ringInstance hδ hcompat
    let _ := moduleOpSkewOre (M := M) σ δ hδ hcompat
    inversePolySubmodule (M := M) σ δ hδ hcompat N = ⊤ ↔ N = ⊤ := by
  dsimp only
  let _ := SkewOrePoly.ringInstance hδ hcompat
  let _ := moduleOpSkewOre (M := M) σ δ hδ hcompat
  refine ⟨fun h ↦ eq_top_iff.mpr fun m _ ↦ ?_,
    fun h ↦ eq_top_iff.mpr fun f _ i ↦ h ▸ trivial⟩
  have hmon : (monomial 0 m : InversePolyModule R M) ∈
      inversePolySubmodule (M := M) σ δ hδ hcompat N := by
    rw [h]
    trivial
  exact (monomial_mem_inversePolySubmodule_iff σ δ hδ hcompat N 0 m).mp hmon

theorem inversePolySubmodule_sup (N₁ N₂ : Submodule Rᵐᵒᵖ M) :
    let _ := SkewOrePoly.ringInstance hδ hcompat
    let _ := moduleOpSkewOre (M := M) σ δ hδ hcompat
    inversePolySubmodule (M := M) σ δ hδ hcompat (N₁ ⊔ N₂) =
      inversePolySubmodule (M := M) σ δ hδ hcompat N₁ ⊔
        inversePolySubmodule (M := M) σ δ hδ hcompat N₂ := by
  dsimp only
  let _ := SkewOrePoly.ringInstance hδ hcompat
  let _ := moduleOpSkewOre (M := M) σ δ hδ hcompat
  have hmono : Monotone (inversePolySubmodule (M := M) σ δ hδ hcompat) :=
    inversePolySubmodule_mono σ δ hδ hcompat
  refine le_antisymm (fun f hf ↦ ?_) (sup_le (hmono le_sup_left) (hmono le_sup_right))
  rw [eq_sum_range_topDeg f]
  refine Submodule.sum_mem _ fun k _ ↦ ?_
  obtain ⟨m₁, hm₁, m₂, hm₂, hsum⟩ := Submodule.mem_sup.mp (hf k)
  rw [← hsum, monomial_add]
  exact Submodule.add_mem_sup
    ((monomial_mem_inversePolySubmodule_iff σ δ hδ hcompat N₁ k m₁).mpr hm₁)
    ((monomial_mem_inversePolySubmodule_iff σ δ hδ hcompat N₂ k m₂).mpr hm₂)

end SubmoduleSupTop

section MapFunctor

variable {R : Type u} {M : Type v} {N : Type w}
  [Ring R] [AddCommGroup M] [Module Rᵐᵒᵖ M] [AddCommGroup N] [Module Rᵐᵒᵖ N]
  (σ : R ≃+* R) (δ : TauCeti.SigmaDerivation σ.toRingHom.toIntAlgHom)
  (hδ : IsLocallyNilpotent δ) (hcompat : IsSkewOreCompatible σ δ)

private lemma mapRange_rsmulR (φ : M →ₗ[Rᵐᵒᵖ] N) (f : InversePolyModule R M) (r : R) :
    (⟨(rsmulR σ δ f r).toFinsupp.mapRange φ (map_zero φ)⟩ : InversePolyModule R N) =
      rsmulR σ δ ⟨f.toFinsupp.mapRange φ (map_zero φ)⟩ r := by
  rw [← sum_monomial_eq f]
  induction f.toFinsupp.support using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    have h0 : (⟨(0 : InversePolyModule R M).toFinsupp.mapRange φ (map_zero φ)⟩ :
        InversePolyModule R N) = 0 := by ext j; simp
    rw [h0, rsmulR_zero_left, rsmulR_zero_left]
    ext i
    simp
  | insert k s hk ih =>
    rw [Finset.sum_insert hk, add_rsmulR]
    have hadd1 : (⟨(rsmulR σ δ (monomial k (f.coeff k)) r +
        rsmulR σ δ (∑ x ∈ s, monomial x (f.coeff x)) r).toFinsupp.mapRange
          φ (map_zero φ)⟩ : InversePolyModule R N) =
        ⟨(rsmulR σ δ (monomial k (f.coeff k)) r).toFinsupp.mapRange φ (map_zero φ)⟩ +
        ⟨(rsmulR σ δ (∑ x ∈ s, monomial x (f.coeff x)) r).toFinsupp.mapRange
          φ (map_zero φ)⟩ := by ext i; simp
    have hadd2 : (⟨((monomial k (f.coeff k) : InversePolyModule R M) +
        ∑ x ∈ s, monomial x (f.coeff x)).toFinsupp.mapRange φ (map_zero φ)⟩ :
          InversePolyModule R N) =
        monomial k (φ (f.coeff k)) +
        ⟨(∑ x ∈ s, (monomial x (f.coeff x) : InversePolyModule R M)).toFinsupp.mapRange
          φ (map_zero φ)⟩ := by
      ext i
      by_cases hik : k = i
      · subst hik; simp [monomial_def]
      · simp [monomial_def, hik]
    rw [hadd1, ih, hadd2, add_rsmulR]
    congr 1
    rw [monomial_rsmulR, monomial_rsmulR]
    ext i
    classical
    simp only [Finsupp.mapRange_apply]
    change φ ((∑ u ∈ Finset.range (k + 1),
        (monomial u (rsmul (f.coeff k) (wordSum σ δ k u r)) : InversePolyModule R M)).coeff i) =
      (∑ u ∈ Finset.range (k + 1),
        (monomial u (rsmul (φ (f.coeff k)) (wordSum σ δ k u r)) : InversePolyModule R N)).coeff i
    simp only [coeff_sum, map_sum, coeff_monomial]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    split_ifs
    · exact φ.map_smul (op (wordSum σ δ k u r)) (f.coeff k)
    · exact map_zero φ

private lemma mapRange_rsmulXPow (φ : M →ₗ[Rᵐᵒᵖ] N) (f : InversePolyModule R M) (j : ℕ) :
    (⟨(rsmulXPow f j).toFinsupp.mapRange φ (map_zero φ)⟩ : InversePolyModule R N) =
      rsmulXPow ⟨f.toFinsupp.mapRange φ (map_zero φ)⟩ j := by
  rw [← sum_monomial_eq f]
  induction f.toFinsupp.support using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    have h0 : (⟨(0 : InversePolyModule R M).toFinsupp.mapRange φ (map_zero φ)⟩ :
        InversePolyModule R N) = 0 := by ext j; simp
    rw [h0]
    ext i
    change φ 0 = 0
    exact map_zero φ
  | insert k s hk ih =>
    rw [Finset.sum_insert hk, add_rsmulXPow]
    have hadd1 : (⟨(rsmulXPow (monomial (R := R) k (f.coeff k)) j +
        rsmulXPow (∑ x ∈ s, monomial (R := R) x (f.coeff x)) j).toFinsupp.mapRange
          φ (map_zero φ)⟩ : InversePolyModule R N) =
        ⟨(rsmulXPow (monomial (R := R) k (f.coeff k)) j).toFinsupp.mapRange φ (map_zero φ)⟩ +
        ⟨(rsmulXPow (∑ x ∈ s, monomial (R := R) x (f.coeff x)) j).toFinsupp.mapRange
          φ (map_zero φ)⟩ := by ext i; simp
    have hadd2 : (⟨((monomial (R := R) k (f.coeff k) : InversePolyModule R M) +
        ∑ x ∈ s, monomial (R := R) x (f.coeff x)).toFinsupp.mapRange φ (map_zero φ)⟩ :
          InversePolyModule R N) =
        monomial (R := R) k (φ (f.coeff k)) +
        ⟨(∑ x ∈ s, (monomial (R := R) x (f.coeff x) : InversePolyModule R M)).toFinsupp.mapRange
          φ (map_zero φ)⟩ := by
      ext i
      by_cases hik : k = i
      · subst hik; simp [monomial_def]
      · simp [monomial_def, hik]
    rw [hadd1, ih, hadd2, add_rsmulXPow]
    congr 1
    simp only [monomial_rsmulXPow]
    split_ifs
    · ext i
      by_cases hki : k - j = i
      · subst hki; simp [monomial_def]
      · simp [monomial_def, hki]
    · ext i; simp

private noncomputable def mapInversePoly (φ : M →ₗ[Rᵐᵒᵖ] N) :
    let _ := SkewOrePoly.ringInstance hδ hcompat
    let _ := moduleOpSkewOre (M := M) σ δ hδ hcompat
    let _ := moduleOpSkewOre (M := N) σ δ hδ hcompat
    InversePolyModule R M →ₗ[(SkewOrePoly R σ δ)ᵐᵒᵖ] InversePolyModule R N :=
  let _ := SkewOrePoly.ringInstance hδ hcompat
  let _ := moduleOpSkewOre (M := M) σ δ hδ hcompat
  let _ := moduleOpSkewOre (M := N) σ δ hδ hcompat
  { toFun f := ⟨f.toFinsupp.mapRange φ (map_zero φ)⟩
    map_add' _ _ := by ext i; simp
    map_smul' a f := by
      change (⟨(rsmulA σ δ f (unop a)).toFinsupp.mapRange φ (map_zero φ)⟩ :
          InversePolyModule R N) =
        rsmulA σ δ ⟨f.toFinsupp.mapRange φ (map_zero φ)⟩ (unop a)
      rw [← SkewOrePoly.sum_monomial_eq (unop a)]
      induction (unop a).toFinsupp.support using Finset.induction_on with
      | empty =>
        ext i
        simp [rsmulA_zero_right]
      | insert j s hj ih =>
        rw [Finset.sum_insert hj, rsmulA_add, rsmulA_add]
        have hadd : (⟨(rsmulA σ δ f (SkewOrePoly.monomial j ((unop a).coeff j)) +
            rsmulA σ δ f (∑ x ∈ s, SkewOrePoly.monomial x ((unop a).coeff x))).toFinsupp.mapRange
              φ (map_zero φ)⟩ : InversePolyModule R N) =
            ⟨(rsmulA σ δ f (SkewOrePoly.monomial j ((unop a).coeff j))).toFinsupp.mapRange
              φ (map_zero φ)⟩ +
            ⟨(rsmulA σ δ f (∑ x ∈ s, SkewOrePoly.monomial x ((unop a).coeff x))).toFinsupp.mapRange
              φ (map_zero φ)⟩ := by ext i; simp
        rw [hadd, ih, rsmulA_monomial, rsmulA_monomial, mapRange_rsmulXPow, mapRange_rsmulR] }

private lemma mapInversePoly_coeff (φ : M →ₗ[Rᵐᵒᵖ] N) (f : InversePolyModule R M) (i : ℕ) :
    (mapInversePoly σ δ hδ hcompat φ f).coeff i = φ (f.coeff i) := rfl

private theorem mapInversePoly_surjective {φ : M →ₗ[Rᵐᵒᵖ] N} (hφ : Function.Surjective φ) :
    let _ := SkewOrePoly.ringInstance hδ hcompat
    let _ := moduleOpSkewOre (M := M) σ δ hδ hcompat
    let _ := moduleOpSkewOre (M := N) σ δ hδ hcompat
    Function.Surjective (mapInversePoly σ δ hδ hcompat φ) := by
  dsimp only
  let _ := SkewOrePoly.ringInstance hδ hcompat
  let _ := moduleOpSkewOre (M := M) σ δ hδ hcompat
  let _ := moduleOpSkewOre (M := N) σ δ hδ hcompat
  classical
  intro g
  let liftElem (n : N) : M := if n = 0 then 0 else (hφ n).choose
  have hlift0 : liftElem 0 = 0 := by simp [liftElem]
  have hlift_spec (n : N) : φ (liftElem n) = n := by
    by_cases hn : n = 0
    · subst hn; simp [hlift0]
    · simp only [liftElem, hn, ↓reduceIte]
      exact (hφ n).choose_spec
  refine ⟨⟨g.toFinsupp.mapRange liftElem hlift0⟩, ?_⟩
  ext i
  simp [mapInversePoly, hlift_spec]

private lemma dfinsupp_sum_apply {ι : Type*} {β : ι → Type*}
    [∀ i, AddCommMonoid (β i)] {α : Type*} (s : Finset α) (g : α → Π₀ i, β i) (i : ι) :
    (∑ a ∈ s, g a) i = ∑ a ∈ s, g a i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha _ => simp [Finset.sum_insert ha]

private noncomputable def dfinsuppInversePolyEquiv {k : ℕ} (Q : Fin k → Type v)
    [∀ i, AddCommGroup (Q i)] [∀ i, Module Rᵐᵒᵖ (Q i)] :
    let _ := SkewOrePoly.ringInstance hδ hcompat
    let _ := moduleOpSkewOre (M := Π₀ i : Fin k, Q i) σ δ hδ hcompat
    let _ := fun i : Fin k ↦ moduleOpSkewOre (M := Q i) σ δ hδ hcompat
    InversePolyModule R (Π₀ i : Fin k, Q i) ≃ₗ[(SkewOrePoly R σ δ)ᵐᵒᵖ]
      (Π₀ i : Fin k, InversePolyModule R (Q i)) :=
  let _ := SkewOrePoly.ringInstance hδ hcompat
  let _ := moduleOpSkewOre (M := Π₀ i : Fin k, Q i) σ δ hδ hcompat
  let _ := fun i : Fin k ↦ moduleOpSkewOre (M := Q i) σ δ hδ hcompat
  { toFun f := ∑ i : Fin k, DFinsupp.single i
      (mapInversePoly σ δ hδ hcompat (DFinsupp.lapply i) f)
    invFun y := ∑ i : Fin k, mapInversePoly σ δ hδ hcompat (DFinsupp.lsingle i) (y i)
    left_inv f := by
      refine InversePolyModule.ext fun d ↦ DFinsupp.ext fun i ↦ ?_
      classical
      change ((∑ j : Fin k, mapInversePoly σ δ hδ hcompat (DFinsupp.lsingle j)
          ((∑ l : Fin k, DFinsupp.single l
            (mapInversePoly σ δ hδ hcompat (DFinsupp.lapply l) f)) j)).coeff d) i = f.coeff d i
      rw [coeff_sum, dfinsupp_sum_apply, Finset.sum_eq_single i]
      · simp only [mapInversePoly_coeff, DFinsupp.lsingle_apply, DFinsupp.single_apply,
          ↓reduceDIte, dfinsupp_sum_apply]
        rw [Finset.sum_eq_single i]
        · simp only [↓reduceDIte, mapInversePoly_coeff, DFinsupp.lapply_apply]
        · intro l _ hl
          simp only [hl, ↓reduceDIte]
        · intro hi
          exact absurd (Finset.mem_univ i) hi
      · intro j _ hj
        simp only [mapInversePoly_coeff, DFinsupp.lsingle_apply, DFinsupp.single_apply,
          hj, ↓reduceDIte]
      · intro hi
        exact absurd (Finset.mem_univ i) hi
    right_inv y := by
      refine DFinsupp.ext fun i ↦ InversePolyModule.ext fun d ↦ ?_
      classical
      change ((∑ j : Fin k, DFinsupp.single j
          (mapInversePoly σ δ hδ hcompat (DFinsupp.lapply j)
            (∑ l : Fin k, mapInversePoly σ δ hδ hcompat (DFinsupp.lsingle l) (y l)))) i).coeff d =
        (y i).coeff d
      rw [dfinsupp_sum_apply, Finset.sum_eq_single i]
      · simp only [DFinsupp.single_apply, ↓reduceDIte, mapInversePoly_coeff, coeff_sum,
          DFinsupp.lapply_apply, dfinsupp_sum_apply, DFinsupp.lsingle_apply]
        rw [Finset.sum_eq_single i]
        · simp only [↓reduceDIte]
        · intro l _ hl
          simp only [hl, ↓reduceDIte]
        · intro hi
          exact absurd (Finset.mem_univ i) hi
      · intro j _ hj
        simp only [DFinsupp.single_apply, hj, ↓reduceDIte]
      · intro hi
        exact absurd (Finset.mem_univ i) hi
    map_add' f g := by
      simp only [map_add, DFinsupp.single_add]
      exact Finset.sum_add_distrib
    map_smul' a f := by
      simp only [map_smul, RingHom.id_apply, DFinsupp.single_smul]
      exact Finset.smul_sum.symm }

end MapFunctor

end InversePolyModule

/-! ### 2. Lemma 4.3 (`\label{AnninLemma2.8}`) and Remark 4.4 (`\label{Remarkguapo}`) -/

section Lemma43

variable {R : Type u} {M : Type v} [Ring R] [AddCommGroup M] [Module Rᵐᵒᵖ M]

/-- Lemma 4.3 (`\label{AnninLemma2.8}`), reverse direction: if $N[x^{-1}]_A$ is superfluous in
$M[x^{-1}]_A$, then $N_R$ is superfluous in $M_R$ for arbitrary $(\sigma, \delta)$. -/
theorem isSuperfluous_of_inversePolySubmodule
    (σ : R ≃+* R) (δ : TauCeti.SigmaDerivation σ.toRingHom.toIntAlgHom)
    (hδ : IsLocallyNilpotent δ) (hcompat : IsSkewOreCompatible σ δ)
    {N : Submodule Rᵐᵒᵖ M}
    (hN :
      let _ := SkewOrePoly.ringInstance hδ hcompat
      let _ := InversePolyModule.moduleOpSkewOre (M := M) σ δ hδ hcompat
      TauCeti.IsSuperfluous (InversePolyModule.inversePolySubmodule (M := M) σ δ hδ hcompat N)) :
    TauCeti.IsSuperfluous N := by
  dsimp only at hN
  let _ := SkewOrePoly.ringInstance hδ hcompat
  let _ := InversePolyModule.moduleOpSkewOre (M := M) σ δ hδ hcompat
  refine TauCeti.isSuperfluous_iff.mpr fun L hsup ↦ ?_
  have hsupA :
      InversePolyModule.inversePolySubmodule (M := M) σ δ hδ hcompat N ⊔
        InversePolyModule.inversePolySubmodule (M := M) σ δ hδ hcompat L = ⊤ := by
    rw [← InversePolyModule.inversePolySubmodule_sup, hsup,
      (InversePolyModule.inversePolySubmodule_eq_top_iff σ δ hδ hcompat ⊤ : _ ↔ _).mpr rfl]
  exact (InversePolyModule.inversePolySubmodule_eq_top_iff σ δ hδ hcompat L : _ ↔ _).mp
    (hN.eq_top_of_sup_eq_top hsupA)

private lemma invSigma_iterate_sigma_iterate (σ : R ≃+* R) (k : ℕ) (s : R) :
    (invSigma σ)^[k] ((σ^[k]) s) = s := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply', invSigma_apply,
      σ.symm_apply_apply]
    exact ih s

/-- The zero `σ`-derivation is locally nilpotent. -/
lemma isLocallyNilpotent_zero (σ : R ≃+* R) :
    IsLocallyNilpotent (0 : TauCeti.SigmaDerivation σ.toRingHom.toIntAlgHom) :=
  fun _ ↦ ⟨1, le_refl 1, rfl⟩

private noncomputable def restrictSubmoduleAToR
    (σ : R ≃+* R) (δ : TauCeti.SigmaDerivation σ.toRingHom.toIntAlgHom)
    (hδ : IsLocallyNilpotent δ) (hcompat : IsSkewOreCompatible σ δ)
    (Q :
      let _ := SkewOrePoly.ringInstance hδ hcompat
      let _ := InversePolyModule.moduleOpSkewOre (M := M) σ δ hδ hcompat
      Submodule (SkewOrePoly R σ δ)ᵐᵒᵖ (InversePolyModule R M)) :
    let _ := InversePolyModule.moduleOpR (M := M) σ δ hcompat
    Submodule Rᵐᵒᵖ (InversePolyModule R M) :=
  let _ := SkewOrePoly.ringInstance hδ hcompat
  let _ := InversePolyModule.moduleOpSkewOre (M := M) σ δ hδ hcompat
  let _ := InversePolyModule.moduleOpR (M := M) σ δ hcompat
  { carrier := Q.carrier
    zero_mem' := Q.zero_mem'
    add_mem' := Q.add_mem'
    smul_mem' := fun r {f} hf ↦ by
      have hsmul := Q.smul_mem (op (SkewOrePoly.C (σ := σ) (δ := δ) (unop r))) hf
      change InversePolyModule.rsmulA σ δ f (SkewOrePoly.C (unop r)) ∈ Q at hsmul
      rwa [InversePolyModule.rsmulA_C] at hsmul }

private lemma ringEquiv_mem_jacobson (τ : R ≃+* R) {z : R} (hz : z ∈ Ring.jacobson R) :
    τ z ∈ Ring.jacobson R := by
  have : RingHomSurjective τ.toRingHom := ⟨τ.surjective⟩
  exact Ring.map_jacobson_le (f := τ.toRingHom) (Submodule.mem_map_of_mem hz)

private lemma ringEquiv_iterate_mem_jacobson (τ : R ≃+* R) (k : ℕ) {z : R}
    (hz : z ∈ Ring.jacobson R) :
    (τ^[k]) z ∈ Ring.jacobson R := by
  induction k generalizing z with
  | zero => exact hz
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact ringEquiv_mem_jacobson τ (ih hz)

private lemma wordSum_mem_jacobson_of_lt (σ : R ≃+* R)
    (δ : TauCeti.SigmaDerivation σ.toRingHom.toIntAlgHom)
    (hδJ : ∀ r : R, δ r ∈ Ring.jacobson R) {k i : ℕ} (hi : i < k) (r : R) :
    wordSum σ δ k i r ∈ Ring.jacobson R := by
  have hinvδ : ∀ s : R, invDelta σ δ s ∈ Ring.jacobson R := fun s ↦ by
    rw [invDelta_apply]
    exact (Ring.jacobson R).neg_mem (hδJ (σ.symm s))
  induction k generalizing i r with
  | zero => omega
  | succ k ih =>
    cases i with
    | zero =>
      rw [wordSum_succ_zero, AddMonoidHom.comp_apply]
      exact hinvδ _
    | succ i =>
      rw [wordSum_succ_succ, AddMonoidHom.add_apply, AddMonoidHom.comp_apply,
        AddMonoidHom.comp_apply]
      exact (Ring.jacobson R).add_mem
        (ringEquiv_mem_jacobson σ.symm (ih (Nat.lt_of_succ_lt_succ hi) r))
        (hinvδ _)

private lemma smul_mem_of_isCoatom_of_mem_jacobson {X : Type w} [AddCommGroup X] [Module Rᵐᵒᵖ X]
    {P : Submodule Rᵐᵒᵖ X} (hP : IsCoatom P) (x : X) {z : R} (hz : z ∈ Ring.jacobson R) :
    op z • x ∈ P := by
  by_contra hnot
  have htop : P ⊔ Submodule.span Rᵐᵒᵖ {op z • x} = ⊤ := by
    refine hP.2 _ (lt_of_le_of_ne le_sup_left fun heq ↦ hnot ?_)
    rw [heq]
    exact Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton _))
  have hx_mem : x ∈ P ⊔ Submodule.span Rᵐᵒᵖ {op z • x} := by rw [htop]; trivial
  obtain ⟨p, hpP, w, hw, hpw⟩ := Submodule.mem_sup.mp hx_mem
  obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hw
  set q : R := z * (-unop r)
  have hqJ : q ∈ Ring.jacobson R := (Ring.jacobson R).mul_mem_right (-unop r) hz
  have hring : q + 1 = 1 - z * unop r := by simp [q]; abel
  have hsmul_eq : op (q + 1) • x = p := by
    rw [hring, op_sub, sub_smul, op_one, one_smul, op_mul, op_unop, mul_smul]
    exact (eq_sub_of_add_eq hpw).symm
  obtain ⟨s, hs⟩ := Ideal.exists_mul_add_sub_mem_of_mem_jacobson q (by rwa [Ideal.jacobson_bot])
  rw [Submodule.mem_bot, sub_eq_zero] at hs
  have hs1 : s - 1 ∈ (⊥ : Ideal R).jacobson := by
    rw [Ideal.jacobson_bot]
    have hsw : s - 1 = -(s * q) := by
      have hs' : s * q + s = 1 := by simpa [mul_add, mul_one] using hs
      calc s - 1 = s - (s * q + s) := by rw [hs']
        _ = -(s * q) := by abel
    rw [hsw]
    exact (Ring.jacobson R).neg_mem ((Ring.jacobson R).mul_mem_left s hqJ)
  obtain ⟨s', hs'⟩ := Ideal.exists_mul_sub_mem_of_sub_one_mem_jacobson s hs1
  rw [Submodule.mem_bot, sub_eq_zero] at hs'
  have hright : (q + 1) * s = 1 := by
    calc (q + 1) * s = (s' * s) * ((q + 1) * s) := by rw [hs', one_mul]
      _ = s' * (s * (q + 1)) * s := by simp only [mul_assoc]
      _ = 1 := by rw [hs, mul_one, hs']
  have hxP : x ∈ P := by
    have hinv := P.smul_mem (op s) (hsmul_eq.symm ▸ hpP)
    rwa [← mul_smul, ← op_mul, hright, op_one, one_smul] at hinv
  exact hnot (P.smul_mem (op z) hxP)

private lemma monomial_rsmul_mem_of_isCoatom_of_mem_jacobson
    (σ : R ≃+* R) (δ : TauCeti.SigmaDerivation σ.toRingHom.toIntAlgHom)
    (hcompat : IsSkewOreCompatible σ δ) (hδJ : ∀ r : R, δ r ∈ Ring.jacobson R)
    {P :
      let _ := InversePolyModule.moduleOpR (M := M) σ δ hcompat
      Submodule Rᵐᵒᵖ (InversePolyModule R M)}
    (hP :
      let _ := InversePolyModule.moduleOpR (M := M) σ δ hcompat
      IsCoatom P)
    (k : ℕ) (m : M) {z : R} (hz : z ∈ Ring.jacobson R) :
    (InversePolyModule.monomial k (rsmul m z) : InversePolyModule R M) ∈ P := by
  let _ := InversePolyModule.moduleOpR (M := M) σ δ hcompat
  induction k using Nat.strong_induction_on generalizing m z with
  | ind k ih =>
    let s := (σ^[k]) z
    have hsJ : s ∈ Ring.jacobson R := ringEquiv_iterate_mem_jacobson σ k hz
    have hsmul : op s • (InversePolyModule.monomial k m : InversePolyModule R M) ∈ P :=
      smul_mem_of_isCoatom_of_mem_jacobson hP (InversePolyModule.monomial k m) hsJ
    change InversePolyModule.rsmulR σ δ (InversePolyModule.monomial k m) s ∈ P at hsmul
    rw [InversePolyModule.monomial_rsmulR, Finset.sum_range_succ, wordSum_diag] at hsmul
    have hinv : ((σ.symm : R → R)^[k]) ((σ^[k]) z) = z :=
      invSigma_iterate_sigma_iterate σ k z
    dsimp only [s] at hsmul
    rw [hinv] at hsmul
    have htail : (∑ j ∈ Finset.range k,
        (InversePolyModule.monomial j (rsmul m (wordSum σ δ k j s)) :
          InversePolyModule R M)) ∈ P :=
      P.sum_mem fun j hj ↦
        ih j (Finset.mem_range.mp hj) m
          (wordSum_mem_jacobson_of_lt σ δ hδJ (Finset.mem_range.mp hj) s)
    have hsub := P.sub_mem hsmul htail
    rwa [add_sub_cancel_left] at hsub

private noncomputable def coeffLevelSubmoduleOfCoatom
    (σ : R ≃+* R) (δ : TauCeti.SigmaDerivation σ.toRingHom.toIntAlgHom)
    (hcompat : IsSkewOreCompatible σ δ) (hδJ : ∀ r : R, δ r ∈ Ring.jacobson R)
    (P :
      let _ := InversePolyModule.moduleOpR (M := M) σ δ hcompat
      Submodule Rᵐᵒᵖ (InversePolyModule R M))
    (hP :
      let _ := InversePolyModule.moduleOpR (M := M) σ δ hcompat
      IsCoatom P)
    (k : ℕ) : Submodule Rᵐᵒᵖ M :=
  let _ := InversePolyModule.moduleOpR (M := M) σ δ hcompat
  { carrier := { m : M | (InversePolyModule.monomial k m : InversePolyModule R M) ∈ P }
    zero_mem' := by
      change (InversePolyModule.monomial k (0 : M) : InversePolyModule R M) ∈ P
      rw [InversePolyModule.monomial_zero_right]
      exact P.zero_mem
    add_mem' := fun {m₁ m₂} hm₁ hm₂ ↦ by
      change (InversePolyModule.monomial k (m₁ + m₂) : InversePolyModule R M) ∈ P
      rw [InversePolyModule.monomial_add]
      exact P.add_mem hm₁ hm₂
    smul_mem' := fun r {m} hm ↦ by
      change (InversePolyModule.monomial k (rsmul m (unop r)) : InversePolyModule R M) ∈ P
      let s := (σ^[k]) (unop r)
      have hsmul := P.smul_mem (op s) hm
      change InversePolyModule.rsmulR σ δ (InversePolyModule.monomial k m) s ∈ P at hsmul
      rw [InversePolyModule.monomial_rsmulR, Finset.sum_range_succ, wordSum_diag] at hsmul
      have hinv : ((σ.symm : R → R)^[k]) ((σ^[k]) (unop r)) = unop r :=
        invSigma_iterate_sigma_iterate σ k (unop r)
      dsimp only [s] at hsmul
      rw [hinv] at hsmul
      have htail : (∑ j ∈ Finset.range k,
          (InversePolyModule.monomial j (rsmul m (wordSum σ δ k j s)) :
            InversePolyModule R M)) ∈ P :=
        P.sum_mem fun j hj ↦
          monomial_rsmul_mem_of_isCoatom_of_mem_jacobson σ δ hcompat hδJ hP j m
            (wordSum_mem_jacobson_of_lt σ δ hδJ (Finset.mem_range.mp hj) s)
      have hsub := P.sub_mem hsmul htail
      rwa [add_sub_cancel_left] at hsub }

private lemma exists_sub_rsmul_mem_coeffLevel
    (σ : R ≃+* R) (δ : TauCeti.SigmaDerivation σ.toRingHom.toIntAlgHom)
    (hcompat : IsSkewOreCompatible σ δ) (hδJ : ∀ r : R, δ r ∈ Ring.jacobson R)
    (P :
      let _ := InversePolyModule.moduleOpR (M := M) σ δ hcompat
      Submodule Rᵐᵒᵖ (InversePolyModule R M))
    (hP :
      let _ := InversePolyModule.moduleOpR (M := M) σ δ hcompat
      IsCoatom P)
    {k : ℕ} {n : M} (hn : (InversePolyModule.monomial k n : InversePolyModule R M) ∉ P)
    (m : M) :
    ∃ u : R,
      m - rsmul n ((invSigma σ)^[k] u) ∈ coeffLevelSubmoduleOfCoatom σ δ hcompat hδJ P hP k := by
  let _ := InversePolyModule.moduleOpR (M := M) σ δ hcompat
  have hP_span : P ⊔ Submodule.span Rᵐᵒᵖ {(InversePolyModule.monomial k n :
      InversePolyModule R M)} = ⊤ := by
    refine hP.2 _ (lt_of_le_of_ne le_sup_left fun heq ↦ hn ?_)
    rw [heq]
    exact Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton _))
  have hmon : (InversePolyModule.monomial k m : InversePolyModule R M) ∈
      P ⊔ Submodule.span Rᵐᵒᵖ {(InversePolyModule.monomial k n : InversePolyModule R M)} := by
    rw [hP_span]
    trivial
  obtain ⟨p, hpP, z, hz, hpz⟩ := Submodule.mem_sup.mp hmon
  obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hz
  refine ⟨unop r, ?_⟩
  change (InversePolyModule.monomial k
    (m - rsmul n ((invSigma σ)^[k] (unop r))) : InversePolyModule R M) ∈ P
  have hsmul : r • (InversePolyModule.monomial k n : InversePolyModule R M) =
      (∑ j ∈ Finset.range k,
        (InversePolyModule.monomial j (rsmul n (wordSum σ δ k j (unop r))) :
          InversePolyModule R M)) +
      InversePolyModule.monomial k (rsmul n ((invSigma σ)^[k] (unop r))) := by
    change InversePolyModule.rsmulR σ δ (InversePolyModule.monomial k n) (unop r) = _
    rw [InversePolyModule.monomial_rsmulR, Finset.sum_range_succ, wordSum_diag]
    rfl
  have htail : (∑ j ∈ Finset.range k,
      (InversePolyModule.monomial j (rsmul n (wordSum σ δ k j (unop r))) :
        InversePolyModule R M)) ∈ P :=
    P.sum_mem fun j hj ↦
      monomial_rsmul_mem_of_isCoatom_of_mem_jacobson σ δ hcompat hδJ hP j n
        (wordSum_mem_jacobson_of_lt σ δ hδJ (Finset.mem_range.mp hj) (unop r))
  have hmon_eq : InversePolyModule.monomial k (m - rsmul n ((invSigma σ)^[k] (unop r))) =
      p + ∑ j ∈ Finset.range k,
        (InversePolyModule.monomial j (rsmul n (wordSum σ δ k j (unop r))) :
          InversePolyModule R M) := by
    rw [sub_eq_add_neg, InversePolyModule.monomial_add, InversePolyModule.monomial_neg,
      ← sub_eq_add_neg]
    have hp_sub : p = InversePolyModule.monomial k m -
        r • (InversePolyModule.monomial k n : InversePolyModule R M) :=
      eq_sub_of_add_eq hpz
    rw [hp_sub, hsmul]
    abel
  rw [hmon_eq]
  exact P.add_mem hpP htail

/-- Lemma 4.3 (`\label{AnninLemma2.8}`), sharp repaired form: if $M[x^{-1}]_R$ is a right Bass
module and $\delta(R) \subseteq J(R)$, then $N_R \subseteq_s M_R$ if and only if
$N[x^{-1}]_A \subseteq_s M[x^{-1}]_A$. -/
theorem isSuperfluous_inversePolySubmodule_of_delta_mem_jacobson
    (σ : R ≃+* R) (δ : TauCeti.SigmaDerivation σ.toRingHom.toIntAlgHom)
    (hδ : IsLocallyNilpotent δ) (hcompat : IsSkewOreCompatible σ δ)
    (hδJ : ∀ r : R, δ r ∈ Ring.jacobson R) {N : Submodule Rᵐᵒᵖ M}
    (hBass :
      let _ := InversePolyModule.moduleOpR (M := M) σ δ hcompat
      IsBassModule R (InversePolyModule R M)) :
    let _ := SkewOrePoly.ringInstance hδ hcompat
    let _ := InversePolyModule.moduleOpSkewOre (M := M) σ δ hδ hcompat
    TauCeti.IsSuperfluous N ↔
      TauCeti.IsSuperfluous (InversePolyModule.inversePolySubmodule (M := M) σ δ hδ hcompat N) := by
  dsimp only
  let _ := SkewOrePoly.ringInstance hδ hcompat
  let _ := InversePolyModule.moduleOpSkewOre (M := M) σ δ hδ hcompat
  refine ⟨fun hN ↦ ?_, isSuperfluous_of_inversePolySubmodule σ δ hδ hcompat⟩
  let _ := InversePolyModule.moduleOpR (M := M) σ δ hcompat
  refine TauCeti.isSuperfluous_iff.mpr fun Q hsup ↦ ?_
  by_contra hQ
  let QR := restrictSubmoduleAToR σ δ hδ hcompat Q
  have hQR_ne : QR ≠ ⊤ := by
    intro htop
    apply hQ
    rw [eq_top_iff]
    intro f _
    have hf : f ∈ QR := by rw [htop]; trivial
    exact hf
  obtain ⟨P, hP_coat, hQR_le_P⟩ := (hBass.eq_top_or_exists_le_coatom QR).resolve_left hQR_ne
  let NR := InversePolyModule.inversePolySubmoduleR σ δ hcompat N
  have hPNR : P ⊔ NR = ⊤ := by
    rw [eq_top_iff]
    intro f _
    have hf : f ∈ InversePolyModule.inversePolySubmodule (M := M) σ δ hδ hcompat N ⊔ Q := by
      rw [hsup]
      trivial
    obtain ⟨g, hg, q, hq, rfl⟩ := Submodule.mem_sup.mp hf
    rw [add_comm]
    exact Submodule.add_mem_sup (hQR_le_P hq) hg
  have hNR_not_le : ¬ (NR ≤ P) := by
    intro hle
    exact hP_coat.1 (by rw [← hPNR, sup_eq_left.mpr hle])
  have hex : ∃ (k : ℕ) (n : M),
      n ∈ N ∧ (InversePolyModule.monomial k n : InversePolyModule R M) ∉ P := by
    by_contra hall
    push Not at hall
    exact hNR_not_le fun g hg ↦ by
      rw [InversePolyModule.eq_sum_range_topDeg g]
      exact P.sum_mem fun k _ ↦ hall k (g.coeff k) (hg k)
  obtain ⟨k, n, hnN, hn_not_P⟩ := hex
  let Pk := coeffLevelSubmoduleOfCoatom σ δ hcompat hδJ P hP_coat k
  have hPk_ne : Pk ≠ ⊤ := fun htop ↦ hn_not_P (by rw [htop]; trivial : n ∈ Pk)
  have hPkN : Pk ⊔ N = ⊤ := by
    rw [eq_top_iff]
    intro m _
    obtain ⟨u, hu⟩ := exists_sub_rsmul_mem_coeffLevel σ δ hcompat hδJ P hP_coat hn_not_P m
    rw [← sub_add_cancel m (rsmul n ((invSigma σ)^[k] u))]
    exact Submodule.add_mem_sup hu (N.smul_mem (op ((invSigma σ)^[k] u)) hnN)
  exact hPk_ne (hN.eq_top_of_sup_eq_top ((sup_comm (a := N) (b := Pk)).trans hPkN))

/-- Remark 4.4 (`\label{Remarkguapo}`), sharp repaired form: if $R$ is right perfect and
$\delta(R) \subseteq J(R)$, then $N_R \subseteq_s M_R$ if and only if
$N[x^{-1}]_A \subseteq_s M[x^{-1}]_A$. -/
theorem isSuperfluous_inversePolySubmodule_of_isRightPerfect_delta_mem_jacobson
    (σ : R ≃+* R) (δ : TauCeti.SigmaDerivation σ.toRingHom.toIntAlgHom)
    (hδ : IsLocallyNilpotent δ) (hcompat : IsSkewOreCompatible σ δ)
    (hδJ : ∀ r : R, δ r ∈ Ring.jacobson R) {N : Submodule Rᵐᵒᵖ M} (hR : IsRightPerfectRing R) :
    let _ := SkewOrePoly.ringInstance hδ hcompat
    let _ := InversePolyModule.moduleOpSkewOre (M := M) σ δ hδ hcompat
    TauCeti.IsSuperfluous N ↔
      TauCeti.IsSuperfluous (InversePolyModule.inversePolySubmodule (M := M) σ δ hδ hcompat N) := by
  dsimp only
  let _ := InversePolyModule.moduleOpR (M := M) σ δ hcompat
  exact isSuperfluous_inversePolySubmodule_of_delta_mem_jacobson σ δ hδ hcompat hδJ hR.isBassModule

/-- Lemma 4.3 (`\label{AnninLemma2.8}`) for $\delta = 0$: if $M[x^{-1}]_R$ is a right Bass
module and $\delta = 0$, then $N_R \subseteq_s M_R$ if and only if
$N[x^{-1}]_A \subseteq_s M[x^{-1}]_A$. -/
theorem isSuperfluous_inversePolySubmodule_of_delta_eq_zero
    (σ : R ≃+* R) {N : Submodule Rᵐᵒᵖ M}
    (hBass :
      let _ := InversePolyModule.moduleOpR (M := M) σ
        (0 : TauCeti.SigmaDerivation σ.toRingHom.toIntAlgHom)
        (isSkewOreCompatible_of_delta_eq_zero σ)
      IsBassModule R (InversePolyModule R M)) :
    let hδ0 := isLocallyNilpotent_zero σ
    let hcomp0 := isSkewOreCompatible_of_delta_eq_zero σ
    let _ := SkewOrePoly.ringInstance hδ0 hcomp0
    let _ := InversePolyModule.moduleOpSkewOre (M := M) σ 0 hδ0 hcomp0
    TauCeti.IsSuperfluous N ↔
      TauCeti.IsSuperfluous (InversePolyModule.inversePolySubmodule (M := M) σ 0 hδ0 hcomp0 N) :=
  isSuperfluous_inversePolySubmodule_of_delta_mem_jacobson σ 0 (isLocallyNilpotent_zero σ)
    (isSkewOreCompatible_of_delta_eq_zero σ) (fun _ ↦ (Ring.jacobson R).zero_mem) hBass

/-- Remark 4.4 (`\label{Remarkguapo}`): if $R$ is right perfect and $\delta = 0$, then
$N_R \subseteq_s M_R$ if and only if $N[x^{-1}]_A \subseteq_s M[x^{-1}]_A$. -/
theorem isSuperfluous_inversePolySubmodule_of_isRightPerfect_delta_eq_zero
    (σ : R ≃+* R) {N : Submodule Rᵐᵒᵖ M} (hR : IsRightPerfectRing R) :
    let hδ0 : IsLocallyNilpotent (0 : TauCeti.SigmaDerivation σ.toRingHom.toIntAlgHom) :=
      fun _ ↦ ⟨1, le_refl 1, rfl⟩
    let hcomp0 := isSkewOreCompatible_of_delta_eq_zero σ
    let _ := SkewOrePoly.ringInstance hδ0 hcomp0
    let _ := InversePolyModule.moduleOpSkewOre (M := M) σ 0 hδ0 hcomp0
    TauCeti.IsSuperfluous N ↔
      TauCeti.IsSuperfluous (InversePolyModule.inversePolySubmodule (M := M) σ 0 hδ0 hcomp0 N) :=
  isSuperfluous_inversePolySubmodule_of_isRightPerfect_delta_mem_jacobson σ 0
    (isLocallyNilpotent_zero σ) (isSkewOreCompatible_of_delta_eq_zero σ)
    (fun _ ↦ (Ring.jacobson R).zero_mem) hR

end Lemma43

/-! ### 3. Lemma 4.5 (`\label{Lemmaspecialcase}`): Simple coefficient modules -/

section Lemma45

variable {R : Type u} {M : Type v} [Ring R] [AddCommGroup M] [Module Rᵐᵒᵖ M]

omit [Ring R] [Module Rᵐᵒᵖ M] in
private lemma rsmulXPow_shift_coeff {f : InversePolyModule R M} {k : ℕ} (hk : k ≤ f.topDeg) :
    InversePolyModule.rsmulXPow f (f.topDeg - k) =
      (∑ j ∈ Finset.range k,
        (InversePolyModule.monomial j (f.coeff (f.topDeg - k + j)) : InversePolyModule R M)) +
      InversePolyModule.monomial k f.leadingCoeff := by
  set l := f.topDeg
  have hsplit : l + 1 = (l - k) + (k + 1) := by omega
  have hf := InversePolyModule.eq_sum_range_topDeg f
  change f = ∑ i ∈ Finset.range (l + 1), InversePolyModule.monomial i (f.coeff i) at hf
  rw [hsplit, Finset.sum_range_add] at hf
  have hlin : ∀ (N : ℕ) (g : ℕ → InversePolyModule R M),
      InversePolyModule.rsmulXPow (∑ u ∈ Finset.range N, g u) (l - k) =
        ∑ u ∈ Finset.range N, InversePolyModule.rsmulXPow (g u) (l - k) := by
    intro N g
    induction N with
    | zero => simp [InversePolyModule.rsmulXPow_zero_left]
    | succ t iht =>
      rw [Finset.sum_range_succ, InversePolyModule.add_rsmulXPow, iht, Finset.sum_range_succ]
  have hr : InversePolyModule.rsmulXPow f (l - k) =
      InversePolyModule.rsmulXPow
        ((∑ i ∈ Finset.range (l - k),
            (InversePolyModule.monomial i (f.coeff i) : InversePolyModule R M)) +
          ∑ j ∈ Finset.range (k + 1),
            (InversePolyModule.monomial (l - k + j) (f.coeff (l - k + j)) :
              InversePolyModule R M)) (l - k) :=
    congrArg (fun g ↦ InversePolyModule.rsmulXPow g (l - k)) hf
  rw [hr, InversePolyModule.add_rsmulXPow, hlin, hlin]
  have hlow : ∑ i ∈ Finset.range (l - k),
      InversePolyModule.rsmulXPow
        (InversePolyModule.monomial i (f.coeff i) : InversePolyModule R M) (l - k) = 0 := by
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hlt : ¬ (l - k ≤ i) := by
      have := Finset.mem_range.mp hi
      omega
    simp [InversePolyModule.monomial_rsmulXPow, hlt]
  rw [hlow, zero_add]
  have hhigh : ∀ j ∈ Finset.range (k + 1),
      InversePolyModule.rsmulXPow
        (InversePolyModule.monomial (l - k + j) (f.coeff (l - k + j)) :
          InversePolyModule R M) (l - k) =
      InversePolyModule.monomial j (f.coeff (l - k + j)) := by
    intro j _
    simp [InversePolyModule.monomial_rsmulXPow]
  rw [Finset.sum_congr rfl hhigh, Finset.sum_range_succ]
  have hlk : l - k + k = l := by omega
  rw [hlk]
  rfl

/-- Lemma 4.5 (`\label{Lemmaspecialcase}`), first part: if $M_R$ is simple and $Q_A$ is a
submodule of $M[x^{-1}]_A$ containing inverse polynomials of arbitrarily large degree, then
$Q_A = M[x^{-1}]_A$. Holds for arbitrary $(\sigma, \delta)$. -/
theorem eq_top_of_arbitrarily_large_topDeg
    (σ : R ≃+* R) (δ : TauCeti.SigmaDerivation σ.toRingHom.toIntAlgHom)
    (hδ : IsLocallyNilpotent δ) (hcompat : IsSkewOreCompatible σ δ)
    [IsSimpleModule Rᵐᵒᵖ M]
    (Q :
      let _ := SkewOrePoly.ringInstance hδ hcompat
      let _ := InversePolyModule.moduleOpSkewOre (M := M) σ δ hδ hcompat
      Submodule (SkewOrePoly R σ δ)ᵐᵒᵖ (InversePolyModule R M))
    (hQ : ∀ d : ℕ, ∃ f ∈ Q, d ≤ f.topDeg) :
    Q = ⊤ := by
  let _ := SkewOrePoly.ringInstance hδ hcompat
  let _ := InversePolyModule.moduleOpSkewOre (M := M) σ δ hδ hcompat
  have hmon_all : ∀ k : ℕ, ∀ m : M,
      (InversePolyModule.monomial k m : InversePolyModule R M) ∈ Q := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      obtain ⟨f, hfQ, hfk⟩ := hQ (k + 1)
      have hf0 : f ≠ 0 := by
        intro hf
        subst hf
        simp at hfk
      have hk_le : k ≤ f.topDeg := by omega
      let g := InversePolyModule.rsmulA σ δ f
        (SkewOrePoly.monomial (σ := σ) (δ := δ) (f.topDeg - k) (1 : R))
      have hgQ : g ∈ Q :=
        Q.smul_mem (op (SkewOrePoly.monomial (σ := σ) (δ := δ) (f.topDeg - k) (1 : R))) hfQ
      have hg_eq : g = InversePolyModule.rsmulXPow f (f.topDeg - k) :=
        InversePolyModule.rsmulA_X_pow σ δ f (f.topDeg - k)
      rw [hg_eq, rsmulXPow_shift_coeff hk_le] at hgQ
      have hlowQ : (∑ j ∈ Finset.range k,
          (InversePolyModule.monomial j (f.coeff (f.topDeg - k + j)) :
            InversePolyModule R M)) ∈ Q :=
        Q.sum_mem fun j hj ↦ ih j (Finset.mem_range.mp hj) _
      have hleadQ : (InversePolyModule.monomial k f.leadingCoeff : InversePolyModule R M) ∈ Q := by
        have hsub := Q.sub_mem hgQ hlowQ
        rwa [add_sub_cancel_left] at hsub
      let L : Submodule Rᵐᵒᵖ M :=
        { carrier := { m : M | (InversePolyModule.monomial k m : InversePolyModule R M) ∈ Q }
          zero_mem' := by
            change (InversePolyModule.monomial k (0 : M) : InversePolyModule R M) ∈ Q
            rw [InversePolyModule.monomial_zero_right]
            exact Q.zero_mem
          add_mem' := fun {m₁ m₂} hm₁ hm₂ ↦ by
            change (InversePolyModule.monomial k (m₁ + m₂) : InversePolyModule R M) ∈ Q
            rw [InversePolyModule.monomial_add]
            exact Q.add_mem hm₁ hm₂
          smul_mem' := fun r {m} hm ↦ by
            change (InversePolyModule.monomial k (rsmul m (unop r)) : InversePolyModule R M) ∈ Q
            let s := (σ^[k]) (unop r)
            have hsmul := Q.smul_mem (op (SkewOrePoly.C (σ := σ) (δ := δ) s)) hm
            change InversePolyModule.rsmulA σ δ
              (InversePolyModule.monomial k m) (SkewOrePoly.C s) ∈ Q at hsmul
            rw [InversePolyModule.rsmulA_C, InversePolyModule.monomial_rsmulR,
              Finset.sum_range_succ, wordSum_diag] at hsmul
            have hinv : ((σ.symm : R → R)^[k]) ((σ^[k]) (unop r)) = unop r :=
              invSigma_iterate_sigma_iterate σ k (unop r)
            dsimp only [s] at hsmul
            rw [hinv] at hsmul
            have htailQ : (∑ i ∈ Finset.range k,
                (InversePolyModule.monomial i (rsmul m (wordSum σ δ k i s)) :
                  InversePolyModule R M)) ∈ Q :=
              Q.sum_mem fun i hi ↦ ih i (Finset.mem_range.mp hi) _
            have hres := Q.sub_mem hsmul htailQ
            rwa [add_sub_cancel_left] at hres }
      have hL_ne : L ≠ ⊥ := by
        intro hbot
        have hmem : f.leadingCoeff ∈ (⊥ : Submodule Rᵐᵒᵖ M) := hbot ▸ hleadQ
        exact InversePolyModule.leadingCoeff_ne_zero hf0 hmem
      have hL_top : L = ⊤ := (eq_bot_or_eq_top L).resolve_left hL_ne
      intro m
      have hm : m ∈ L := by rw [hL_top]; trivial
      exact hm
  rw [eq_top_iff]
  intro f _
  rw [InversePolyModule.eq_sum_range_topDeg f]
  exact Q.sum_mem fun k _ ↦ hmon_all k (f.coeff k)

/-- Lemma 4.5 (`\label{Lemmaspecialcase}`), second part: if $M_R$ is simple, then $M[x^{-1}]_A$
is a hollow right $A$-module for arbitrary $(\sigma, \delta)$. -/
theorem isHollowModule_inversePolyModule_of_isSimpleModule
    (σ : R ≃+* R) (δ : TauCeti.SigmaDerivation σ.toRingHom.toIntAlgHom)
    (hδ : IsLocallyNilpotent δ) (hcompat : IsSkewOreCompatible σ δ)
    [IsSimpleModule Rᵐᵒᵖ M] :
    let _ := SkewOrePoly.ringInstance hδ hcompat
    let _ := InversePolyModule.moduleOpSkewOre (M := M) σ δ hδ hcompat
    IsHollowModule (SkewOrePoly R σ δ) (InversePolyModule R M) := by
  dsimp only
  let _ := SkewOrePoly.ringInstance hδ hcompat
  let _ := InversePolyModule.moduleOpSkewOre (M := M) σ δ hδ hcompat
  have := IsSimpleModule.nontrivial (R := Rᵐᵒᵖ) (M := M)
  rw [isHollowModule_iff_sup_ne_top]
  obtain ⟨m₀, hm₀⟩ := exists_ne (0 : M)
  refine ⟨⟨⟨InversePolyModule.monomial 0 m₀, 0, fun h0 ↦ hm₀ ?_⟩⟩,
    fun Q₁ Q₂ hQ₁ hQ₂ hsup ↦ ?_⟩
  · simpa [InversePolyModule.coeff_monomial_self] using
      congrArg (fun g : InversePolyModule R M ↦ g.coeff 0) h0
  · have hb₁ : ∃ d₁ : ℕ, ∀ f ∈ Q₁, f.topDeg < d₁ := by
      by_contra hall
      push Not at hall
      exact hQ₁ (eq_top_of_arbitrarily_large_topDeg σ δ hδ hcompat Q₁ hall)
    have hb₂ : ∃ d₂ : ℕ, ∀ g ∈ Q₂, g.topDeg < d₂ := by
      by_contra hall
      push Not at hall
      exact hQ₂ (eq_top_of_arbitrarily_large_topDeg σ δ hδ hcompat Q₂ hall)
    obtain ⟨d₁, hd₁⟩ := hb₁
    obtain ⟨d₂, hd₂⟩ := hb₂
    let d := max d₁ d₂
    have hmem : (InversePolyModule.monomial d m₀ : InversePolyModule R M) ∈ Q₁ ⊔ Q₂ := by
      rw [hsup]
      trivial
    obtain ⟨f, hf, g, hg, hfg⟩ := Submodule.mem_sup.mp hmem
    have hcoeff := congrArg (fun p : InversePolyModule R M ↦ p.coeff d) hfg
    rw [InversePolyModule.coeff_add, InversePolyModule.coeff_monomial_self,
      InversePolyModule.coeff_eq_zero_of_topDeg_lt (lt_of_lt_of_le (hd₁ f hf) (le_max_left d₁ d₂)),
      InversePolyModule.coeff_eq_zero_of_topDeg_lt (lt_of_lt_of_le (hd₂ g hg) (le_max_right d₁ d₂)),
      add_zero] at hcoeff
    exact hm₀ hcoeff.symm

end Lemma45

/-! ### 4. Lemma 4.6 (`\label{AnninLemma2.9}`): Hollowness transfer -/

section Lemma46

variable {R : Type u} {M : Type v} [Ring R] [AddCommGroup M] [Module Rᵐᵒᵖ M]

/-- Lemma 4.6 (`\label{AnninLemma2.9}`), reverse direction: if $M[x^{-1}]_A$ is hollow, then
$M_R$ is hollow for arbitrary $(\sigma, \delta)$. -/
theorem isHollowModule_of_isHollowModule_inversePolyModule
    (σ : R ≃+* R) (δ : TauCeti.SigmaDerivation σ.toRingHom.toIntAlgHom)
    (hδ : IsLocallyNilpotent δ) (hcompat : IsSkewOreCompatible σ δ)
    (h :
      let _ := SkewOrePoly.ringInstance hδ hcompat
      let _ := InversePolyModule.moduleOpSkewOre (M := M) σ δ hδ hcompat
      IsHollowModule (SkewOrePoly R σ δ) (InversePolyModule R M)) :
    IsHollowModule R M := by
  dsimp only at h
  let _ := SkewOrePoly.ringInstance hδ hcompat
  let _ := InversePolyModule.moduleOpSkewOre (M := M) σ δ hδ hcompat
  rw [isHollowModule_iff_sup_ne_top] at h ⊢
  refine ⟨?_, fun N₁ N₂ hN₁ hN₂ hsup ↦ ?_⟩
  · have := h.1
    obtain ⟨f, hf0⟩ := exists_ne (0 : InversePolyModule R M)
    obtain ⟨i, hi⟩ := InversePolyModule.support_nonempty_of_ne_zero hf0
    exact ⟨⟨f.coeff i, 0, Finsupp.mem_support_iff.mp hi⟩⟩
  · refine h.2
      (InversePolyModule.inversePolySubmodule (M := M) σ δ hδ hcompat N₁)
      (InversePolyModule.inversePolySubmodule (M := M) σ δ hδ hcompat N₂)
      (mt (InversePolyModule.inversePolySubmodule_eq_top_iff σ δ hδ hcompat N₁ : _ ↔ _).mp hN₁)
      (mt (InversePolyModule.inversePolySubmodule_eq_top_iff σ δ hδ hcompat N₂ : _ ↔ _).mp hN₂) ?_
    rw [← InversePolyModule.inversePolySubmodule_sup, hsup,
      (InversePolyModule.inversePolySubmodule_eq_top_iff σ δ hδ hcompat ⊤ : _ ↔ _).mpr rfl]

private theorem isSimpleModule_quotient_of_isCoatom {Q : Submodule Rᵐᵒᵖ M} (hQ : IsCoatom Q) :
    IsSimpleModule Rᵐᵒᵖ (M ⧸ Q) := by
  have := Submodule.Quotient.nontrivial_iff.mpr hQ.1
  refine { exists_pair_ne := ⟨⊥, ⊤, bot_ne_top⟩, eq_bot_or_eq_top := fun L ↦ ?_ }
  by_cases hL : L = ⊥
  · exact Or.inl hL
  · right
    have hle : Q ≤ L.comap Q.mkQ := by
      intro x hx
      rw [Submodule.mem_comap, Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero Q).mpr hx]
      exact L.zero_mem
    have hlt : Q < L.comap Q.mkQ := by
      refine lt_of_le_of_ne hle fun heq ↦ hL ?_
      have hmap0 : Submodule.map Q.mkQ Q = ⊥ := by
        ext x
        simp
      rw [← Submodule.map_comap_eq_of_surjective Q.mkQ_surjective L, ← heq, hmap0]
    have hcomap_top : L.comap Q.mkQ = ⊤ := hQ.2 _ hlt
    rw [← Submodule.map_comap_eq_of_surjective Q.mkQ_surjective L, hcomap_top,
      Submodule.map_top, LinearMap.range_eq_top.mpr Q.mkQ_surjective]

private theorem isBassModule_of_surjective {M₂ : Type w} [AddCommGroup M₂] [Module Rᵐᵒᵖ M₂]
    (hM : IsBassModule R M) (f : M →ₗ[Rᵐᵒᵖ] M₂) (hf : Function.Surjective f) :
    IsBassModule R M₂ := by
  refine ⟨fun N ↦ ?_⟩
  by_cases hN : N = ⊤
  · exact Or.inl hN
  right
  have hcomap_ne : N.comap f ≠ ⊤ := by
    intro htop
    apply hN
    rw [← Submodule.map_comap_eq_of_surjective hf N, htop, Submodule.map_top,
      LinearMap.range_eq_top.mpr hf]
  obtain ⟨P, hP_coat, hle⟩ := (hM.eq_top_or_exists_le_coatom (N.comap f)).resolve_left hcomap_ne
  refine ⟨P.map f, ⟨fun htop ↦ hP_coat.1 ?_, fun K hlt ↦ ?_⟩, ?_⟩
  · rw [eq_top_iff]
    intro x _
    obtain ⟨p, hpP, hpx⟩ := (Submodule.mem_map.mp (htop ▸ trivial : f x ∈ P.map f))
    have hker : x - p ∈ N.comap f := by
      rw [Submodule.mem_comap, map_sub, hpx, sub_self]
      exact N.zero_mem
    have hsum : p + (x - p) = x := add_sub_cancel p x
    rw [← hsum]
    exact P.add_mem hpP (hle hker)
  · have hle_comap : P ≤ K.comap f := Submodule.map_le_iff_le_comap.mp hlt.le
    have hlt_comap : P < K.comap f := by
      refine lt_of_le_of_ne hle_comap fun heq ↦ hlt.not_ge ?_
      rw [← Submodule.map_comap_eq_of_surjective hf K, ← heq]
    have hcomap_top : K.comap f = ⊤ := hP_coat.2 _ hlt_comap
    rw [← Submodule.map_comap_eq_of_surjective hf K, hcomap_top, Submodule.map_top,
      LinearMap.range_eq_top.mpr hf]
  · rw [← Submodule.map_comap_eq_of_surjective hf N]
    exact Submodule.map_mono hle

private lemma isBassModule_of_delta_mem_jacobson
    (σ : R ≃+* R) (δ : TauCeti.SigmaDerivation σ.toRingHom.toIntAlgHom)
    (hcompat : IsSkewOreCompatible σ δ) (hδJ : ∀ r : R, δ r ∈ Ring.jacobson R)
    (hBass :
      let _ := InversePolyModule.moduleOpR (M := M) σ δ hcompat
      IsBassModule R (InversePolyModule R M)) :
    IsBassModule R M := by
  dsimp only at hBass
  let _ := InversePolyModule.moduleOpR (M := M) σ δ hcompat
  refine ⟨fun N ↦ ?_⟩
  by_cases hN : N = ⊤
  · exact Or.inl hN
  right
  let NR := InversePolyModule.inversePolySubmoduleR σ δ hcompat N
  have hNR_ne : NR ≠ ⊤ := by
    intro htop
    apply hN
    rw [eq_top_iff]
    intro m _
    have hm : (InversePolyModule.monomial 0 m : InversePolyModule R M) ∈ NR := by
      rw [htop]
      trivial
    simpa [InversePolyModule.coeff_monomial_self] using hm 0
  obtain ⟨P, hP_coat, hNR_le_P⟩ := (hBass.eq_top_or_exists_le_coatom NR).resolve_left hNR_ne
  have hex : ∃ (k : ℕ) (n : M),
      (InversePolyModule.monomial k n : InversePolyModule R M) ∉ P := by
    by_contra hall
    push Not at hall
    apply hP_coat.1
    rw [eq_top_iff]
    intro f _
    rw [InversePolyModule.eq_sum_range_topDeg f]
    exact P.sum_mem fun k _ ↦ hall k (f.coeff k)
  obtain ⟨k, n, hn_not_P⟩ := hex
  let Pk := coeffLevelSubmoduleOfCoatom σ δ hcompat hδJ P hP_coat k
  refine ⟨Pk, ⟨fun htop ↦ hn_not_P (by rw [htop]; trivial : n ∈ Pk), fun K hlt ↦ ?_⟩, ?_⟩
  · have hex_x : ∃ x ∈ K, x ∉ Pk := by
      by_contra hall
      push Not at hall
      exact hlt.not_ge hall
    obtain ⟨x, hxK, hx_not_Pk⟩ := hex_x
    rw [eq_top_iff]
    intro m _
    obtain ⟨u, hu⟩ := exists_sub_rsmul_mem_coeffLevel σ δ hcompat hδJ P hP_coat hx_not_Pk m
    rw [← sub_add_cancel m (rsmul x ((invSigma σ)^[k] u))]
    exact K.add_mem (hlt.le hu) (K.smul_mem (op ((invSigma σ)^[k] u)) hxK)
  · intro m hm
    refine hNR_le_P fun j ↦ ?_
    by_cases hkj : k = j
    · subst hkj
      rwa [InversePolyModule.coeff_monomial_self]
    · rw [InversePolyModule.coeff_monomial_of_ne k m hkj]
      exact N.zero_mem

private theorem isHollowModule_inversePolyModule_of_superfluousLift
    (σ : R ≃+* R) (δ : TauCeti.SigmaDerivation σ.toRingHom.toIntAlgHom)
    (hδ : IsLocallyNilpotent δ) (hcompat : IsSkewOreCompatible σ δ)
    (hBass : IsBassModule R M)
    (hLift : ∀ K : Submodule Rᵐᵒᵖ M, TauCeti.IsSuperfluous K →
      let _ := SkewOrePoly.ringInstance hδ hcompat
      let _ := InversePolyModule.moduleOpSkewOre (M := M) σ δ hδ hcompat
      TauCeti.IsSuperfluous (InversePolyModule.inversePolySubmodule (M := M) σ δ hδ hcompat K))
    (hM : IsHollowModule R M) :
    let _ := SkewOrePoly.ringInstance hδ hcompat
    let _ := InversePolyModule.moduleOpSkewOre (M := M) σ δ hδ hcompat
    IsHollowModule (SkewOrePoly R σ δ) (InversePolyModule R M) := by
  dsimp only
  let _ := SkewOrePoly.ringInstance hδ hcompat
  let _ := InversePolyModule.moduleOpSkewOre (M := M) σ δ hδ hcompat
  have := hM.1
  obtain ⟨Q, hQ_coat, _⟩ := (hBass.eq_top_or_exists_le_coatom ⊥).resolve_left bot_ne_top
  let _ := InversePolyModule.moduleOpSkewOre (M := M ⧸ Q) σ δ hδ hcompat
  have hQ_sup : TauCeti.IsSuperfluous Q := hM.2 Q hQ_coat.1
  let QA := InversePolyModule.inversePolySubmodule (M := M) σ δ hδ hcompat Q
  have hQA_sup : TauCeti.IsSuperfluous QA := hLift Q hQ_sup
  have hsimple : IsSimpleModule Rᵐᵒᵖ (M ⧸ Q) := isSimpleModule_quotient_of_isCoatom hQ_coat
  have hquot_hollow : IsHollowModule (SkewOrePoly R σ δ) (InversePolyModule R (M ⧸ Q)) :=
    isHollowModule_inversePolyModule_of_isSimpleModule σ δ hδ hcompat
  let e := InversePolyModule.quotientEquiv (M := M) σ δ hδ hcompat Q
  have hquotA_hollow : IsHollowModule (SkewOrePoly R σ δ) (InversePolyModule R M ⧸ QA) := by
    rw [isHollowModule_iff_couniformDim_eq_one] at hquot_hollow ⊢
    rwa [couniformDim_congr e]
  have := hquotA_hollow.1
  rw [isHollowModule_iff_sup_ne_top] at hquotA_hollow ⊢
  obtain ⟨q₀, hq₀⟩ := exists_ne (0 : InversePolyModule R M ⧸ QA)
  obtain ⟨f₀, rfl⟩ := Submodule.mkQ_surjective QA q₀
  refine ⟨⟨⟨f₀, 0, fun hf0 ↦ hq₀ (by simp [hf0])⟩⟩, fun N₁ N₂ hN₁ hN₂ hsup ↦ ?_⟩
  have hQN₁ : QA ⊔ N₁ ≠ ⊤ := fun htop ↦ hN₁ (hQA_sup.eq_top_of_sup_eq_top htop)
  have hQN₂ : QA ⊔ N₂ ≠ ⊤ := fun htop ↦ hN₂ (hQA_sup.eq_top_of_sup_eq_top htop)
  let L₁ := Submodule.map QA.mkQ (QA ⊔ N₁)
  let L₂ := Submodule.map QA.mkQ (QA ⊔ N₂)
  have hL₁ : L₁ ≠ ⊤ := by
    intro htop
    apply hQN₁
    have hcomap : L₁.comap QA.mkQ = ⊤ := by rw [htop, Submodule.comap_top]
    rwa [Submodule.comap_map_eq, Submodule.ker_mkQ, sup_of_le_left le_sup_left] at hcomap
  have hL₂ : L₂ ≠ ⊤ := by
    intro htop
    apply hQN₂
    have hcomap : L₂.comap QA.mkQ = ⊤ := by rw [htop, Submodule.comap_top]
    rwa [Submodule.comap_map_eq, Submodule.ker_mkQ, sup_of_le_left le_sup_left] at hcomap
  refine hquotA_hollow.2 L₁ L₂ hL₁ hL₂ ?_
  rw [← Submodule.map_sup, ← sup_assoc, sup_right_comm QA N₁ QA, sup_idem, sup_assoc, hsup,
    sup_top_eq, Submodule.map_top, LinearMap.range_eq_top.mpr QA.mkQ_surjective]

/-- Lemma 4.6 (`\label{AnninLemma2.9}`), sharp repaired form: if $M[x^{-1}]_R$ is a right Bass
module and $\delta(R) \subseteq J(R)$, then $M_R$ is hollow if and only if $M[x^{-1}]_A$ is
hollow. -/
theorem isHollowModule_inversePolyModule_of_delta_mem_jacobson
    (σ : R ≃+* R) (δ : TauCeti.SigmaDerivation σ.toRingHom.toIntAlgHom)
    (hδ : IsLocallyNilpotent δ) (hcompat : IsSkewOreCompatible σ δ)
    (hδJ : ∀ r : R, δ r ∈ Ring.jacobson R)
    (hBass :
      let _ := InversePolyModule.moduleOpR (M := M) σ δ hcompat
      IsBassModule R (InversePolyModule R M)) :
    let _ := SkewOrePoly.ringInstance hδ hcompat
    let _ := InversePolyModule.moduleOpSkewOre (M := M) σ δ hδ hcompat
    IsHollowModule R M ↔
      IsHollowModule (SkewOrePoly R σ δ) (InversePolyModule R M) := by
  dsimp only
  let _ := SkewOrePoly.ringInstance hδ hcompat
  let _ := InversePolyModule.moduleOpSkewOre (M := M) σ δ hδ hcompat
  refine ⟨fun hM ↦ isHollowModule_inversePolyModule_of_superfluousLift σ δ hδ hcompat
      (isBassModule_of_delta_mem_jacobson σ δ hcompat hδJ hBass)
      (fun _ hK ↦ (isSuperfluous_inversePolySubmodule_of_delta_mem_jacobson σ δ hδ hcompat hδJ
        hBass).mp hK) hM,
    isHollowModule_of_isHollowModule_inversePolyModule σ δ hδ hcompat⟩

/-- Remark 4.4 / Lemma 4.6 (`\label{AnninLemma2.9}`), sharp repaired form: if $R$ is right perfect
and $\delta(R) \subseteq J(R)$, then $M_R$ is hollow if and only if $M[x^{-1}]_A$ is hollow. -/
theorem isHollowModule_inversePolyModule_of_isRightPerfect_delta_mem_jacobson
    (σ : R ≃+* R) (δ : TauCeti.SigmaDerivation σ.toRingHom.toIntAlgHom)
    (hδ : IsLocallyNilpotent δ) (hcompat : IsSkewOreCompatible σ δ)
    (hδJ : ∀ r : R, δ r ∈ Ring.jacobson R) (hR : IsRightPerfectRing R) :
    let _ := SkewOrePoly.ringInstance hδ hcompat
    let _ := InversePolyModule.moduleOpSkewOre (M := M) σ δ hδ hcompat
    IsHollowModule R M ↔
      IsHollowModule (SkewOrePoly R σ δ) (InversePolyModule R M) := by
  dsimp only
  let _ := InversePolyModule.moduleOpR (M := M) σ δ hcompat
  exact isHollowModule_inversePolyModule_of_delta_mem_jacobson σ δ hδ hcompat hδJ hR.isBassModule

/-- Lemma 4.6 (`\label{AnninLemma2.9}`) for $\delta = 0$: if $M[x^{-1}]_R$ is a right Bass
module and $\delta = 0$, then $M_R$ is hollow if and only if $M[x^{-1}]_A$ is hollow. -/
theorem isHollowModule_inversePolyModule_of_delta_eq_zero
    (σ : R ≃+* R)
    (hBass :
      let _ := InversePolyModule.moduleOpR (M := M) σ
        (0 : TauCeti.SigmaDerivation σ.toRingHom.toIntAlgHom)
        (isSkewOreCompatible_of_delta_eq_zero σ)
      IsBassModule R (InversePolyModule R M)) :
    let hδ0 := isLocallyNilpotent_zero σ
    let hcomp0 := isSkewOreCompatible_of_delta_eq_zero σ
    let _ := SkewOrePoly.ringInstance hδ0 hcomp0
    let _ := InversePolyModule.moduleOpSkewOre (M := M) σ 0 hδ0 hcomp0
    IsHollowModule R M ↔
      IsHollowModule (SkewOrePoly R σ (0 : TauCeti.SigmaDerivation σ.toRingHom.toIntAlgHom))
        (InversePolyModule R M) :=
  isHollowModule_inversePolyModule_of_delta_mem_jacobson σ 0 (isLocallyNilpotent_zero σ)
    (isSkewOreCompatible_of_delta_eq_zero σ) (fun _ ↦ (Ring.jacobson R).zero_mem) hBass

/-- Remark 4.4 / Lemma 4.6 (`\label{AnninLemma2.9}`): if $R$ is right perfect and $\delta = 0$,
then $M_R$ is hollow if and only if $M[x^{-1}]_A$ is hollow. -/
theorem isHollowModule_inversePolyModule_of_isRightPerfect_delta_eq_zero
    (σ : R ≃+* R) (hR : IsRightPerfectRing R) :
    let hδ0 := isLocallyNilpotent_zero σ
    let hcomp0 := isSkewOreCompatible_of_delta_eq_zero σ
    let _ := SkewOrePoly.ringInstance hδ0 hcomp0
    let _ := InversePolyModule.moduleOpSkewOre (M := M) σ 0 hδ0 hcomp0
    IsHollowModule R M ↔
      IsHollowModule (SkewOrePoly R σ (0 : TauCeti.SigmaDerivation σ.toRingHom.toIntAlgHom))
        (InversePolyModule R M) :=
  isHollowModule_inversePolyModule_of_isRightPerfect_delta_mem_jacobson σ 0
    (isLocallyNilpotent_zero σ) (isSkewOreCompatible_of_delta_eq_zero σ)
    (fun _ ↦ (Ring.jacobson R).zero_mem) hR

end Lemma46

/-! ### 5. Theorem 4.7 (`\label{Annintheorem2.10}`) and Corollaries 4.8–4.9 -/

section Theorem47

variable {R : Type u} {M : Type v} [Ring R] [AddCommGroup M] [Module Rᵐᵒᵖ M]

private theorem hasCouniformSurj_inversePolyModule_of_hasCouniformSurj
    (σ : R ≃+* R) (δ : TauCeti.SigmaDerivation σ.toRingHom.toIntAlgHom)
    (hδ : IsLocallyNilpotent δ) (hcompat : IsSkewOreCompatible σ δ)
    {k : ℕ} (hk : HasCouniformSurj R M k) :
    let _ := SkewOrePoly.ringInstance hδ hcompat
    let _ := InversePolyModule.moduleOpSkewOre (M := M) σ δ hδ hcompat
    HasCouniformSurj (SkewOrePoly R σ δ) (InversePolyModule R M) k := by
  dsimp only
  let _ := SkewOrePoly.ringInstance hδ hcompat
  let _ := InversePolyModule.moduleOpSkewOre (M := M) σ δ hδ hcompat
  obtain ⟨K, hK, φ, hφ⟩ := hk
  let _ := InversePolyModule.moduleOpSkewOre (M := Π₀ i : Fin k, M ⧸ K i) σ δ hδ hcompat
  let _ := fun i : Fin k ↦ InversePolyModule.moduleOpSkewOre (M := M ⧸ K i) σ δ hδ hcompat
  let ψ : InversePolyModule R M →ₗ[(SkewOrePoly R σ δ)ᵐᵒᵖ]
      (Π₀ i : Fin k, InversePolyModule R (M ⧸ K i)) :=
    (InversePolyModule.dfinsuppInversePolyEquiv σ δ hδ hcompat
      (fun i ↦ M ⧸ K i)).toLinearMap.comp
      (InversePolyModule.mapInversePoly σ δ hδ hcompat φ)
  have hψ : Function.Surjective ψ :=
    (InversePolyModule.dfinsuppInversePolyEquiv σ δ hδ hcompat
      (fun i ↦ M ⧸ K i)).surjective.comp
      (InversePolyModule.mapInversePoly_surjective σ δ hδ hcompat hφ)
  refine hasCouniformSurj_iff_exists_dfinsupp.mpr
    ⟨fun i ↦ InversePolyModule R (M ⧸ K i), inferInstance, inferInstance, fun i ↦ ?_, ψ, hψ⟩
  have := Submodule.Quotient.nontrivial_iff.mpr (hK i)
  obtain ⟨q, hq⟩ := exists_ne (0 : M ⧸ K i)
  refine ⟨⟨InversePolyModule.monomial 0 q, 0, fun h0 ↦ hq ?_⟩⟩
  simpa [InversePolyModule.coeff_monomial_self] using
    congrArg (fun g : InversePolyModule R (M ⧸ K i) ↦ g.coeff 0) h0

/-- Unconditional lower bound for Theorem 4.7 (`\label{Annintheorem2.10}`): for arbitrary
$(\sigma, \delta)$ and any right $R$-module $M_R$,
${\rm corank}(M_R) \le {\rm corank}(M[x^{-1}]_A)$. -/
theorem couniformDim_le_couniformDim_inversePolyModule
    (σ : R ≃+* R) (δ : TauCeti.SigmaDerivation σ.toRingHom.toIntAlgHom)
    (hδ : IsLocallyNilpotent δ) (hcompat : IsSkewOreCompatible σ δ) :
    let _ := SkewOrePoly.ringInstance hδ hcompat
    let _ := InversePolyModule.moduleOpSkewOre (M := M) σ δ hδ hcompat
    couniformDim R M ≤ couniformDim (SkewOrePoly R σ δ) (InversePolyModule R M) := by
  dsimp only
  let _ := SkewOrePoly.ringInstance hδ hcompat
  let _ := InversePolyModule.moduleOpSkewOre (M := M) σ δ hδ hcompat
  refine sSup_le ?_
  rintro _ ⟨k, hk, rfl⟩
  exact natCast_le_couniformDim_iff.mpr
    (hasCouniformSurj_inversePolyModule_of_hasCouniformSurj σ δ hδ hcompat hk)

private noncomputable def mkQHomR (σ : R ≃+* R)
    (δ : TauCeti.SigmaDerivation σ.toRingHom.toIntAlgHom)
    (hδ : IsLocallyNilpotent δ) (hcompat : IsSkewOreCompatible σ δ)
    (N : Submodule Rᵐᵒᵖ M) :
    let _ := InversePolyModule.moduleOpR (M := M) σ δ hcompat
    let _ := InversePolyModule.moduleOpR (M := M ⧸ N) σ δ hcompat
    InversePolyModule R M →ₗ[Rᵐᵒᵖ] InversePolyModule R (M ⧸ N) :=
  let _ := SkewOrePoly.ringInstance hδ hcompat
  let _ := InversePolyModule.moduleOpSkewOre (M := M) σ δ hδ hcompat
  let _ := InversePolyModule.moduleOpSkewOre (M := M ⧸ N) σ δ hδ hcompat
  let _ := InversePolyModule.moduleOpR (M := M) σ δ hcompat
  let _ := InversePolyModule.moduleOpR (M := M ⧸ N) σ δ hcompat
  { toFun := InversePolyModule.mkQHom (M := M) σ δ hδ hcompat N
    map_add' f g := (InversePolyModule.mkQHom (M := M) σ δ hδ hcompat N).map_add f g
    map_smul' r f := by
      change InversePolyModule.mkQHom (M := M) σ δ hδ hcompat N
          (InversePolyModule.rsmulR σ δ f (unop r)) =
        InversePolyModule.rsmulR σ δ
          (InversePolyModule.mkQHom (M := M) σ δ hδ hcompat N f) (unop r)
      have h := (InversePolyModule.mkQHom (M := M) σ δ hδ hcompat N).map_smul
        (op (SkewOrePoly.C (σ := σ) (δ := δ) (unop r))) f
      change InversePolyModule.mkQHom (M := M) σ δ hδ hcompat N
          (InversePolyModule.rsmulA σ δ f (SkewOrePoly.C (unop r))) =
        InversePolyModule.rsmulA σ δ
          (InversePolyModule.mkQHom (M := M) σ δ hδ hcompat N f) (SkewOrePoly.C (unop r)) at h
      simpa only [InversePolyModule.rsmulA_C] using h }

private theorem couniformDim_inversePolyModule_of_superfluousLift
    (σ : R ≃+* R) (δ : TauCeti.SigmaDerivation σ.toRingHom.toIntAlgHom)
    (hδ : IsLocallyNilpotent δ) (hcompat : IsSkewOreCompatible σ δ)
    (hBass : IsBassModule R M)
    (hLift : ∀ (K₀ : Submodule Rᵐᵒᵖ M) (L : Submodule Rᵐᵒᵖ (M ⧸ K₀)),
      TauCeti.IsSuperfluous L →
      let _ := SkewOrePoly.ringInstance hδ hcompat
      let _ := InversePolyModule.moduleOpSkewOre (M := M ⧸ K₀) σ δ hδ hcompat
      TauCeti.IsSuperfluous
        (InversePolyModule.inversePolySubmodule (M := M ⧸ K₀) σ δ hδ hcompat L)) :
    let _ := SkewOrePoly.ringInstance hδ hcompat
    let _ := InversePolyModule.moduleOpSkewOre (M := M) σ δ hδ hcompat
    couniformDim (SkewOrePoly R σ δ) (InversePolyModule R M) = couniformDim R M := by
  dsimp only
  let _ := SkewOrePoly.ringInstance hδ hcompat
  let _ := InversePolyModule.moduleOpSkewOre (M := M) σ δ hδ hcompat
  by_cases htop : couniformDim R M = ⊤
  · rw [htop]
    exact eq_top_iff.mpr
      (htop ▸ couniformDim_le_couniformDim_inversePolyModule σ δ hδ hcompat)
  · obtain ⟨k, K, φ, hK_hollow, hφ, hker⟩ :=
      couniformDim_lt_top_iff.mp (lt_top_iff_ne_top.mpr htop)
    let _ := InversePolyModule.moduleOpSkewOre (M := Π₀ i : Fin k, M ⧸ K i) σ δ hδ hcompat
    let _ := fun i : Fin k ↦ InversePolyModule.moduleOpSkewOre (M := M ⧸ K i) σ δ hδ hcompat
    let ψ : InversePolyModule R M →ₗ[(SkewOrePoly R σ δ)ᵐᵒᵖ]
        (Π₀ i : Fin k, InversePolyModule R (M ⧸ K i)) :=
      (InversePolyModule.dfinsuppInversePolyEquiv σ δ hδ hcompat
        (fun i ↦ M ⧸ K i)).toLinearMap.comp
        (InversePolyModule.mapInversePoly σ δ hδ hcompat φ)
    have hψ : Function.Surjective ψ :=
      (InversePolyModule.dfinsuppInversePolyEquiv σ δ hδ hcompat
        (fun i ↦ M ⧸ K i)).surjective.comp
        (InversePolyModule.mapInversePoly_surjective σ δ hδ hcompat hφ)
    have hkerψ_eq : LinearMap.ker ψ =
        InversePolyModule.inversePolySubmodule (M := M) σ δ hδ hcompat (LinearMap.ker φ) := by
      ext f
      simp only [ψ, LinearMap.mem_ker, LinearMap.comp_apply, LinearEquiv.coe_coe,
        map_eq_zero_iff _ (InversePolyModule.dfinsuppInversePolyEquiv σ δ hδ hcompat
          (fun i ↦ M ⧸ K i)).injective,
        InversePolyModule.mem_inversePolySubmodule_iff, InversePolyModule.ext_iff]
      refine forall_congr' fun d ↦ ?_
      change (InversePolyModule.mapInversePoly σ δ hδ hcompat φ f).coeff d = 0 ↔ φ (f.coeff d) = 0
      rfl
    have hkerψ_sup : TauCeti.IsSuperfluous (LinearMap.ker ψ) := by
      rw [hkerψ_eq]
      let _ := InversePolyModule.moduleOpSkewOre
        (M := M ⧸ (⊥ : Submodule Rᵐᵒᵖ M)) σ δ hδ hcompat
      let e₀ : (M ⧸ (⊥ : Submodule Rᵐᵒᵖ M)) ≃ₗ[Rᵐᵒᵖ] M :=
        Submodule.quotEquivOfEqBot ⊥ rfl
      let L₀ : Submodule Rᵐᵒᵖ (M ⧸ (⊥ : Submodule Rᵐᵒᵖ M)) :=
        (LinearMap.ker φ).comap e₀.toLinearMap
      have hL₀_sup : TauCeti.IsSuperfluous L₀ := by
        have hmap_eq : L₀.map e₀.toLinearMap = LinearMap.ker φ :=
          Submodule.map_comap_eq_of_surjective e₀.surjective (LinearMap.ker φ)
        exact (TauCeti.isSuperfluous_map_equiv_iff e₀).mp (hmap_eq ▸ hker)
      have hL₀_lift : TauCeti.IsSuperfluous
          (InversePolyModule.inversePolySubmodule
            (M := M ⧸ (⊥ : Submodule Rᵐᵒᵖ M)) σ δ hδ hcompat L₀) :=
        hLift ⊥ L₀ hL₀_sup
      have hmap_lift : Submodule.map
          (InversePolyModule.mapInversePoly σ δ hδ hcompat e₀.toLinearMap)
          (InversePolyModule.inversePolySubmodule
            (M := M ⧸ (⊥ : Submodule Rᵐᵒᵖ M)) σ δ hδ hcompat L₀) =
          InversePolyModule.inversePolySubmodule (M := M) σ δ hδ hcompat (LinearMap.ker φ) := by
        ext f
        simp only [Submodule.mem_map, InversePolyModule.mem_inversePolySubmodule_iff]
        constructor
        · rintro ⟨g, hg, rfl⟩ d
          exact hg d
        · intro hf
          refine ⟨⟨f.toFinsupp.mapRange e₀.symm (map_zero e₀.symm)⟩, fun d ↦ ?_, ?_⟩
          · change e₀ (e₀.symm (f.coeff d)) ∈ LinearMap.ker φ
            rw [e₀.apply_symm_apply]
            exact hf d
          · ext d
            change e₀ (e₀.symm (f.coeff d)) = f.coeff d
            exact e₀.apply_symm_apply (f.coeff d)
      rw [← hmap_lift]
      exact hL₀_lift.map _
    have hhollowA : ∀ i : Fin k,
        IsHollowModule (SkewOrePoly R σ δ) (InversePolyModule R (M ⧸ K i)) := fun i ↦
      isHollowModule_inversePolyModule_of_superfluousLift σ δ hδ hcompat
        (isBassModule_of_surjective hBass (K i).mkQ (K i).mkQ_surjective)
        (hLift (K i)) (hK_hollow i)
    calc couniformDim (SkewOrePoly R σ δ) (InversePolyModule R M)
        = couniformDim (SkewOrePoly R σ δ) (InversePolyModule R M ⧸ LinearMap.ker ψ) :=
          couniformDim_quotient_eq_of_isSuperfluous hkerψ_sup
      _ = couniformDim (SkewOrePoly R σ δ)
            (Π₀ i : Fin k, InversePolyModule R (M ⧸ K i)) :=
          couniformDim_congr (ψ.quotKerEquivOfSurjective hψ)
      _ = ∑ i : Fin k, couniformDim (SkewOrePoly R σ δ) (InversePolyModule R (M ⧸ K i)) :=
          couniformDim_dfinsupp _
      _ = ∑ i : Fin k, (1 : ℕ∞) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          exact isHollowModule_iff_couniformDim_eq_one.mp (hhollowA i)
      _ = ∑ i : Fin k, couniformDim R (M ⧸ K i) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          exact (isHollowModule_iff_couniformDim_eq_one.mp (hK_hollow i)).symm
      _ = couniformDim R (Π₀ i : Fin k, M ⧸ K i) := (couniformDim_dfinsupp _).symm
      _ = couniformDim R (M ⧸ LinearMap.ker φ) :=
          (couniformDim_congr (φ.quotKerEquivOfSurjective hφ)).symm
      _ = couniformDim R M := (couniformDim_quotient_eq_of_isSuperfluous hker).symm

/-- Theorem 4.7 (`\label{Annintheorem2.10}`), sharp repaired form: if $M[x^{-1}]_R$ is a right Bass
module and $\delta(R) \subseteq J(R)$, then ${\rm corank}(M[x^{-1}]_A) = {\rm corank}(M_R)$. -/
theorem couniformDim_inversePolyModule_of_delta_mem_jacobson
    (σ : R ≃+* R) (δ : TauCeti.SigmaDerivation σ.toRingHom.toIntAlgHom)
    (hδ : IsLocallyNilpotent δ) (hcompat : IsSkewOreCompatible σ δ)
    (hδJ : ∀ r : R, δ r ∈ Ring.jacobson R)
    (hBass :
      let _ := InversePolyModule.moduleOpR (M := M) σ δ hcompat
      IsBassModule R (InversePolyModule R M)) :
    let _ := SkewOrePoly.ringInstance hδ hcompat
    let _ := InversePolyModule.moduleOpSkewOre (M := M) σ δ hδ hcompat
    couniformDim (SkewOrePoly R σ δ) (InversePolyModule R M) = couniformDim R M :=
  let _ := InversePolyModule.moduleOpR (M := M) σ δ hcompat
  couniformDim_inversePolyModule_of_superfluousLift σ δ hδ hcompat
    (isBassModule_of_delta_mem_jacobson σ δ hcompat hδJ hBass) fun K₀ L hL ↦ by
    let _ := SkewOrePoly.ringInstance hδ hcompat
    let _ := InversePolyModule.moduleOpR (M := M ⧸ K₀) σ δ hcompat
    let _ := InversePolyModule.moduleOpSkewOre (M := M ⧸ K₀) σ δ hδ hcompat
    have hBass_quot : IsBassModule R (InversePolyModule R (M ⧸ K₀)) :=
      isBassModule_of_surjective hBass (mkQHomR σ δ hδ hcompat K₀)
        (InversePolyModule.mkQHom_surjective (M := M) σ δ hδ hcompat K₀)
    exact (isSuperfluous_inversePolySubmodule_of_delta_mem_jacobson σ δ hδ hcompat hδJ
      hBass_quot).mp hL

/-- Corollary 4.8 (`\label{SkewOreTheorem2.10}`), sharp repaired form: if $R$ is right perfect and
$\delta(R) \subseteq J(R)$, then ${\rm corank}(M[x^{-1}]_A) = {\rm corank}(M_R)$. -/
theorem couniformDim_inversePolyModule_of_isRightPerfect_delta_mem_jacobson
    (σ : R ≃+* R) (δ : TauCeti.SigmaDerivation σ.toRingHom.toIntAlgHom)
    (hδ : IsLocallyNilpotent δ) (hcompat : IsSkewOreCompatible σ δ)
    (hδJ : ∀ r : R, δ r ∈ Ring.jacobson R) (hR : IsRightPerfectRing R) :
    let _ := SkewOrePoly.ringInstance hδ hcompat
    let _ := InversePolyModule.moduleOpSkewOre (M := M) σ δ hδ hcompat
    couniformDim (SkewOrePoly R σ δ) (InversePolyModule R M) = couniformDim R M := by
  dsimp only
  let _ := InversePolyModule.moduleOpR (M := M) σ δ hcompat
  exact couniformDim_inversePolyModule_of_delta_mem_jacobson σ δ hδ hcompat hδJ hR.isBassModule

/-- Over a semisimple ring `R` (in particular over any division ring `D`), every superfluous
submodule is `⊥` and every hollow `R`-module is simple, so
${\rm corank}(M[x^{-1}]_A) = {\rm corank}(M_R)$ holds unconditionally for arbitrary
$(\sigma, \delta)$. -/
theorem couniformDim_inversePolyModule_of_isSemisimpleRing
    [IsSemisimpleRing R]
    (σ : R ≃+* R) (δ : TauCeti.SigmaDerivation σ.toRingHom.toIntAlgHom)
    (hδ : IsLocallyNilpotent δ) (hcompat : IsSkewOreCompatible σ δ) :
    let _ := SkewOrePoly.ringInstance hδ hcompat
    let _ := InversePolyModule.moduleOpSkewOre (M := M) σ δ hδ hcompat
    couniformDim (SkewOrePoly R σ δ) (InversePolyModule R M) = couniformDim R M := by
  dsimp only
  let _ := SkewOrePoly.ringInstance hδ hcompat
  let _ := InversePolyModule.moduleOpSkewOre (M := M) σ δ hδ hcompat
  have hSop : IsSemisimpleRing Rᵐᵒᵖ := isSemisimpleRing_opposite
  have hMss : IsSemisimpleModule Rᵐᵒᵖ M :=
    @IsSemisimpleRing.isSemisimpleModule Rᵐᵒᵖ _ M _ _ hSop
  have hBass : IsBassModule R M :=
    @IsSemisimpleModule.isCoatomic_submodule Rᵐᵒᵖ _ M _ _ hMss
  refine couniformDim_inversePolyModule_of_superfluousLift σ δ hδ hcompat hBass fun K₀ L hL ↦ ?_
  let _ := InversePolyModule.moduleOpSkewOre (M := M ⧸ K₀) σ δ hδ hcompat
  have hQss : IsSemisimpleModule Rᵐᵒᵖ (M ⧸ K₀) :=
    @IsSemisimpleRing.isSemisimpleModule Rᵐᵒᵖ _ (M ⧸ K₀) _ _ hSop
  obtain ⟨C, hC⟩ := exists_isCompl L
  have hC_top : C = ⊤ := hL.eq_top_of_sup_eq_top hC.codisjoint.eq_top
  have hL_bot : L = ⊥ := by
    have hdisj : L ⊓ C = ⊥ := hC.disjoint.eq_bot
    rwa [hC_top, inf_top_eq] at hdisj
  subst hL_bot
  have hbotA :
      InversePolyModule.inversePolySubmodule (M := M ⧸ K₀) σ δ hδ hcompat ⊥ = ⊥ := by
    ext f
    simp only [InversePolyModule.mem_inversePolySubmodule_iff, Submodule.mem_bot,
      InversePolyModule.ext_iff]
    rfl
  rw [hbotA]
  exact TauCeti.isSuperfluous_iff.mpr fun S hS ↦ by simpa using hS

/-- Theorem 4.7 (`\label{Annintheorem2.10}`) for $\delta = 0$: if $M[x^{-1}]_R$ is a right Bass
module and $\delta = 0$, then ${\rm corank}(M[x^{-1}]_A) = {\rm corank}(M_R)$. -/
theorem couniformDim_inversePolyModule_of_delta_eq_zero
    (σ : R ≃+* R)
    (hBass :
      let _ := InversePolyModule.moduleOpR (M := M) σ
        (0 : TauCeti.SigmaDerivation σ.toRingHom.toIntAlgHom)
        (isSkewOreCompatible_of_delta_eq_zero σ)
      IsBassModule R (InversePolyModule R M)) :
    let hδ0 := isLocallyNilpotent_zero σ
    let hcomp0 := isSkewOreCompatible_of_delta_eq_zero σ
    let _ := SkewOrePoly.ringInstance hδ0 hcomp0
    let _ := InversePolyModule.moduleOpSkewOre (M := M) σ 0 hδ0 hcomp0
    couniformDim
        (SkewOrePoly R σ (0 : TauCeti.SigmaDerivation σ.toRingHom.toIntAlgHom))
        (InversePolyModule R M) =
      couniformDim R M :=
  couniformDim_inversePolyModule_of_delta_mem_jacobson σ 0 (isLocallyNilpotent_zero σ)
    (isSkewOreCompatible_of_delta_eq_zero σ) (fun _ ↦ (Ring.jacobson R).zero_mem) hBass

/-- Corollary 4.8 (`\label{SkewOreTheorem2.10}`): if $R$ is right perfect and $\delta = 0$, then
${\rm corank}(M[x^{-1}]_A) = {\rm corank}(M_R)$. -/
theorem couniformDim_inversePolyModule_of_isRightPerfect_delta_eq_zero
    (σ : R ≃+* R) (hR : IsRightPerfectRing R) :
    let hδ0 := isLocallyNilpotent_zero σ
    let hcomp0 := isSkewOreCompatible_of_delta_eq_zero σ
    let _ := SkewOrePoly.ringInstance hδ0 hcomp0
    let _ := InversePolyModule.moduleOpSkewOre (M := M) σ 0 hδ0 hcomp0
    couniformDim
        (SkewOrePoly R σ (0 : TauCeti.SigmaDerivation σ.toRingHom.toIntAlgHom))
        (InversePolyModule R M) =
      couniformDim R M :=
  couniformDim_inversePolyModule_of_isRightPerfect_delta_mem_jacobson σ 0
    (isLocallyNilpotent_zero σ) (isSkewOreCompatible_of_delta_eq_zero σ)
    (fun _ ↦ (Ring.jacobson R).zero_mem) hR

/-- Corollary 4.9 (`\cite[Theorem 2.10]{Annin2005}`): if $R$ is right perfect, then
${\rm corank}(M[x^{-1}]_{R[x]}) = {\rm corank}(M_R)$ for the ordinary polynomial ring
$R[x] = R(x; \mathrm{id}_R, 0)$. -/
theorem couniformDim_inversePolyModule_of_isRightPerfect_refl
    (hR : IsRightPerfectRing R) :
    let hδ0 := isLocallyNilpotent_zero (RingEquiv.refl R)
    let hcomp0 := isSkewOreCompatible_of_delta_eq_zero (RingEquiv.refl R)
    let _ := SkewOrePoly.ringInstance hδ0 hcomp0
    let _ := InversePolyModule.moduleOpSkewOre (M := M) (RingEquiv.refl R) 0 hδ0 hcomp0
    couniformDim
        (SkewOrePoly R (RingEquiv.refl R)
          (0 : TauCeti.SigmaDerivation (RingEquiv.refl R).toRingHom.toIntAlgHom))
        (InversePolyModule R M) =
      couniformDim R M :=
  couniformDim_inversePolyModule_of_isRightPerfect_delta_eq_zero (RingEquiv.refl R) hR

end Theorem47

end Papers.arxiv_2408_07073
