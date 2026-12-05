module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abror Khudoyberdiyev, Doston Jumaniyozov,
   "Local derivations and automorphisms of nilpotent Lie algebras", arXiv:2405.04209
   (https://arxiv.org/abs/2405.04209). Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.Lie.LocalMaps
public import PaperLib.Algebra.Lie.NilpotentGeneration
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.ZMod.Basic

import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Projection

/-!
# Local Derivations and Local Automorphisms of Two-Step Nilpotent Lie Algebras

This module formalizes Section 3 and Section 4 of Abror Khudoyberdiyev and Doston Jumaniyozov,
*"Local derivations and automorphisms of nilpotent Lie algebras"* (`arXiv:2405.04209`), on
canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers under standard Lean axioms:

1. **Proper local derivations of `2`-step nilpotent Lie algebras (Theorem 3.1, TeX label
`mainthm1`)**:
   `exists_isProperLocalDerivation_of_nilindex_eq_three` proves that every `2`-step nilpotent Lie
   algebra `L` (`LieAlgebra.nilindex K L = 3`) over a field `K` of characteristic `≠ 2` admits a
   proper local Lie derivation.
2. **Heisenberg Lie algebras (Example 3.2; defining bracket eq. (3.2), TeX label `heisenberg`)**:
   `HeisenbergAlg K n` constructs the `(2n + 1)`-dimensional Heisenberg Lie algebra over `K`,
   proves `LieAlgebra.nilindex K (HeisenbergAlg K n) = 3` for `1 ≤ n`, and proves that the
   central projection `heisenbergDelta` is a proper local Lie derivation
   (`isProperLocalDerivation_heisenbergDelta`,
   `isProperLocalDerivation_heisenbergDelta_complex`) while `heisenbergNabla` is a proper local
   Lie automorphism (`isProperLocalAutomorphism_heisenbergNabla`,
   `isProperLocalAutomorphism_heisenbergNabla_complex`).
3. **Twelve-dimensional characteristic-`2` counterexample (Remark 3.3 & Example 3.4; derivation
form eq. (3.3), TeX label `der=lder2`)**:
   `CharTwoTwelveAlg` constructs the `12`-dimensional `2`-step nilpotent Lie algebra over `ZMod 2`
   and proves `not_isProperLocalDerivation_charTwoTwelveAlg`, showing that every local Lie
   derivation of `CharTwoTwelveAlg` is a global Lie derivation.
4. **Proper local automorphisms of `2`-step nilpotent Lie algebras (Theorem 4.1, TeX label
`mainthm3`)**:
   `exists_isProperLocalAutomorphism_of_nilindex_eq_three` and
   `exists_isProperLocalAutomorphism_of_nilindex_eq_three_charZero` prove that every `2`-step
   nilpotent Lie algebra `L` (`LieAlgebra.nilindex K L = 3`) over a field `K` admitting a unit `ε`
   with `ε ^ 2 ≠ 1` (in particular, any field of characteristic zero) admits a proper local Lie
   automorphism.
-/

public section

namespace Papers.arxiv_2405_04209

/-! ### 1. Auxiliary decomposition and dual-functional lemmas for `2`-step nilpotent algebras -/

section TwoStepHelpers

private lemma bracket_eq_zero_of_mem_lcs1 {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
    (hlcs2 : LieModule.lowerCentralSeries R L L 2 = ⊥)
    {w : L} (hw : w ∈ LieModule.lowerCentralSeries R L L 1) (x : L) :
    ⁅x, w⁆ = 0 := by
  have hmem : ⁅x, w⁆ ∈ LieModule.lowerCentralSeries R L L 2 := by
    rw [LieModule.lowerCentralSeries_succ]
    exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top x) hw
  rwa [hlcs2, LieSubmodule.mem_bot] at hmem

private lemma bracket_eq_zero_of_mem_lcs1_left {R L : Type*} [CommRing R] [LieRing L]
    [LieAlgebra R L] (hlcs2 : LieModule.lowerCentralSeries R L L 2 = ⊥)
    {w : L} (hw : w ∈ LieModule.lowerCentralSeries R L L 1) (x : L) :
    ⁅w, x⁆ = 0 := by
  rw [← lie_skew, bracket_eq_zero_of_mem_lcs1 hlcs2 hw x, neg_zero]

private lemma exists_decomp_of_isCompl {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
    {V : Submodule R L} (hV : IsCompl V (LieModule.lowerCentralSeries R L L 1).toSubmodule)
    (x : L) :
    ∃ v ∈ V, ∃ w ∈ LieModule.lowerCentralSeries R L L 1, x = v + w := by
  have hx : x ∈ V ⊔ (LieModule.lowerCentralSeries R L L 1).toSubmodule := by
    rw [hV.sup_eq_top]
    trivial
  rcases Submodule.mem_sup.mp hx with ⟨v, hv, w, hw, rfl⟩
  exact ⟨v, hv, w, hw, rfl⟩

private lemma exists_compl_bracket_ne_zero {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L]
    {V : Submodule K L} (hV : IsCompl V (LieModule.lowerCentralSeries K L L 1).toSubmodule)
    (hlcs2 : LieModule.lowerCentralSeries K L L 2 = ⊥)
    (hlcs1_ne : LieModule.lowerCentralSeries K L L 1 ≠ ⊥) :
    ∃ v₁ ∈ V, ∃ v₂ ∈ V, ⁅v₁, v₂⁆ ≠ 0 := by
  have hex : ∃ x y : L, ⁅x, y⁆ ≠ 0 := by
    by_contra h
    push Not at h
    apply hlcs1_ne
    apply LieSubmodule.toSubmodule_injective
    rw [LieModule.lowerCentralSeries_succ, LieSubmodule.lieIdeal_oper_eq_linear_span',
      LieSubmodule.bot_toSubmodule, Submodule.span_eq_bot]
    rintro _ ⟨x, -, y, -, rfl⟩
    exact h x y
  obtain ⟨x, y, hxy⟩ := hex
  obtain ⟨v₁, hv₁, w₁, hw₁, rfl⟩ := exists_decomp_of_isCompl hV x
  obtain ⟨v₂, hv₂, w₂, hw₂, rfl⟩ := exists_decomp_of_isCompl hV y
  refine ⟨v₁, hv₁, v₂, hv₂, fun hbr ↦ hxy ?_⟩
  rw [add_lie, lie_add, lie_add, hbr,
    bracket_eq_zero_of_mem_lcs1 hlcs2 hw₂ v₁,
    bracket_eq_zero_of_mem_lcs1_left hlcs2 hw₁ v₂,
    bracket_eq_zero_of_mem_lcs1 hlcs2 hw₂ w₁]
  abel

private lemma exists_dual_eq_one_of_mem_compl {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L]
    {V : Submodule K L} (hV : IsCompl V (LieModule.lowerCentralSeries K L L 1).toSubmodule)
    {v : L} (hv : v ∈ V) (hv0 : v ≠ 0) :
    ∃ f : Module.Dual K L,
      f v = 1 ∧ ∀ u ∈ LieModule.lowerCentralSeries K L L 1, f u = 0 := by
  let W := (LieModule.lowerCentralSeries K L L 1).toSubmodule
  let v' : V := ⟨v, hv⟩
  have hv' : v' ≠ 0 := fun h ↦ hv0 (congrArg Subtype.val h)
  obtain ⟨U, hU⟩ := Submodule.exists_isCompl (K ∙ v')
  let eV := (K ∙ v').prodEquivOfIsCompl U hU
  let eSpan := LinearEquiv.toSpanNonzeroSingleton K V v' hv'
  let fV : Module.Dual K V :=
    eSpan.symm.toLinearMap ∘ₗ LinearMap.fst K (K ∙ v') U ∘ₗ eV.symm.toLinearMap
  let eL := V.prodEquivOfIsCompl W hV
  let f : Module.Dual K L := fV ∘ₗ LinearMap.fst K V W ∘ₗ eL.symm.toLinearMap
  refine ⟨f, ?_, ?_⟩
  · have hv_eq : v = ((⟨v, hv⟩ : V) : L) := rfl
    dsimp only [f, LinearMap.comp_apply, LinearEquiv.coe_coe]
    rw [hv_eq, Submodule.prodEquivOfIsCompl_symm_apply_left, LinearMap.fst_apply]
    change eSpan.symm
      (LinearMap.fst K (K ∙ v') U
        (eV.symm ((⟨v', Submodule.mem_span_singleton_self v'⟩ : K ∙ v') : V))) = 1
    rw [Submodule.prodEquivOfIsCompl_symm_apply_left]
    dsimp only [LinearMap.fst_apply]
    rw [eSpan.symm_apply_eq]
    simp [eSpan]
  · intro u hu
    have hu' : u ∈ W := hu
    have hu_eq : u = ((⟨u, hu'⟩ : W) : L) := rfl
    dsimp only [f, LinearMap.comp_apply, LinearEquiv.coe_coe]
    rw [hu_eq, Submodule.prodEquivOfIsCompl_symm_apply_right, LinearMap.fst_apply, map_zero]

end TwoStepHelpers

/-! ### 2. Proper local derivations of `2`-step nilpotent Lie algebras -/

section ProperLocalDerivations

/-- Every `2`-step nilpotent Lie algebra `L` (`LieAlgebra.nilindex K L = 3`) over a field `K` of
characteristic `≠ 2` admits a proper local Lie derivation. -/
theorem exists_isProperLocalDerivation_of_nilindex_eq_three
    {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L]
    (h2 : (2 : K) ≠ 0) (hp : LieAlgebra.nilindex K L = 3) :
    ∃ Δ : L →ₗ[K] L, LieDerivation.IsProperLocalDerivation Δ := by
  obtain ⟨hlcs2, hlcs1_ne⟩ := LieAlgebra.nilindex_eq_three_iff.mp hp
  let W := (LieModule.lowerCentralSeries K L L 1).toSubmodule
  obtain ⟨V, hV⟩ := Submodule.exists_isCompl W
  let hV' : IsCompl V W := hV.symm
  let D₁ := LieAlgebra.twoStepGradingDeriv (1 : K) V hV' hlcs2
  let Δ : L →ₗ[K] L := (D₁ : L →ₗ[K] L) - LinearMap.id
  have hΔ_left : ∀ {v : L}, v ∈ V → Δ v = 0 := by
    intro v hv
    change D₁ v - v = 0
    rw [LieAlgebra.twoStepGradingDeriv_apply_of_mem_compl (1 : K) hV' hlcs2 hv, one_smul, sub_self]
  have hΔ_right : ∀ {w : L}, w ∈ LieModule.lowerCentralSeries K L L 1 → Δ w = w := by
    intro w hw
    change D₁ w - w = w
    rw [LieAlgebra.twoStepGradingDeriv_apply_of_mem_lowerCentralSeries (1 : K) hV' hlcs2 hw,
      mul_one, two_smul, add_sub_cancel_right]
  refine ⟨Δ, LieDerivation.isProperLocalDerivation_iff.mpr
    ⟨LieDerivation.isLocalDerivation_iff.mpr fun x ↦ ?_, ?_⟩⟩
  · obtain ⟨v, hv, w, hw, rfl⟩ := exists_decomp_of_isCompl hV' x
    have hΔx : Δ (v + w) = w := by
      rw [map_add, hΔ_left hv, hΔ_right hw, zero_add]
    by_cases hv0 : v = 0
    · refine ⟨(2 : K)⁻¹ • D₁, ?_⟩
      rw [hΔx, hv0, zero_add, LieDerivation.smul_apply,
        LieAlgebra.twoStepGradingDeriv_apply_of_mem_lowerCentralSeries (1 : K) hV' hlcs2 hw,
        mul_one, smul_smul, inv_mul_cancel₀ h2, one_smul]
    · obtain ⟨f, hfv, hfW⟩ := exists_dual_eq_one_of_mem_compl hV' hv hv0
      have hw_center : w ∈ LieAlgebra.center K L :=
        LieModule.lowerCentralSeries_le_center_of_succ_eq_bot hlcs2 hw
      refine ⟨LieDerivation.rankOne f w hfW hw_center, ?_⟩
      rw [hΔx, LieDerivation.rankOne_apply, map_add, hfv, hfW w hw, add_zero, one_smul]
  · rintro ⟨D, hD⟩
    obtain ⟨v₁, hv₁, v₂, hv₂, hbr⟩ := exists_compl_bracket_ne_zero hV' hlcs2 hlcs1_ne
    have hbr_mem : ⁅v₁, v₂⁆ ∈ LieModule.lowerCentralSeries K L L 1 := by
      rw [LieModule.lowerCentralSeries_succ]
      exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top v₁) (LieSubmodule.mem_top v₂)
    have hDv₁ : D v₁ = 0 := by
      rw [← LieDerivation.coeFn_coe, hD, hΔ_left hv₁]
    have hDv₂ : D v₂ = 0 := by
      rw [← LieDerivation.coeFn_coe, hD, hΔ_left hv₂]
    have hDbr : D ⁅v₁, v₂⁆ = ⁅v₁, v₂⁆ := by
      rw [← LieDerivation.coeFn_coe, hD, hΔ_right hbr_mem]
    have hleib := D.apply_lie_eq_add v₁ v₂
    rw [hDbr, hDv₁, hDv₂, zero_lie, lie_zero, add_zero] at hleib
    exact hbr hleib

end ProperLocalDerivations

/-! ### 3. The `(2n + 1)`-dimensional Heisenberg Lie algebra -/

section Heisenberg

/-- The `(2n + 1)`-dimensional Heisenberg Lie algebra over `K`, whose standard basis
`{e_{-n}, ..., e_{-1}, e_0, e_1, ..., e_n}` is indexed by `Fin (2 * n + 1)` with `0` as the
central generator `e_0`, `1 .. n` as `e_{-i}`, and `n + 1 .. 2n` as `e_i`. -/
@[ext]
structure HeisenbergAlg (K : Type*) (n : ℕ) where
  /-- Coordinate vector in the standard basis of the `(2n + 1)`-dimensional Heisenberg algebra. -/
  coords : Fin (2 * n + 1) → K

/-- Index in `Fin (2 * n + 1)` corresponding to the negative basis generator `e_{-(i + 1)}`. -/
def heisenbergNegIdx (n : ℕ) (i : Fin n) : Fin (2 * n + 1) :=
  ⟨i.1 + 1, by omega⟩

/-- Index in `Fin (2 * n + 1)` corresponding to the positive basis generator `e_{i + 1}`. -/
def heisenbergPosIdx (n : ℕ) (i : Fin n) : Fin (2 * n + 1) :=
  ⟨n + 1 + i.1, by omega⟩

private lemma heisenbergNegIdx_ne_zero (n : ℕ) (i : Fin n) : heisenbergNegIdx n i ≠ 0 := by
  simp [heisenbergNegIdx, Fin.ext_iff]

private lemma heisenbergPosIdx_ne_zero (n : ℕ) (i : Fin n) : heisenbergPosIdx n i ≠ 0 := by
  simp [heisenbergPosIdx, Fin.ext_iff]

private lemma heisenbergNegIdx_inj (n : ℕ) : Function.Injective (heisenbergNegIdx n) := by
  intro i j h
  ext
  have := congrArg Fin.val h
  dsimp [heisenbergNegIdx] at this
  omega

private lemma heisenbergPosIdx_inj (n : ℕ) : Function.Injective (heisenbergPosIdx n) := by
  intro i j h
  ext
  have := congrArg Fin.val h
  dsimp [heisenbergPosIdx] at this
  omega

private lemma heisenbergNegIdx_ne_posIdx (n : ℕ) (i j : Fin n) :
    heisenbergNegIdx n i ≠ heisenbergPosIdx n j := by
  intro h
  have := congrArg Fin.val h
  dsimp [heisenbergNegIdx, heisenbergPosIdx] at this
  omega

instance {K : Type*} [Zero K] {n : ℕ} : Zero (HeisenbergAlg K n) := ⟨⟨0⟩⟩
instance {K : Type*} [Add K] {n : ℕ} : Add (HeisenbergAlg K n) := ⟨fun x y ↦ ⟨x.coords + y.coords⟩⟩
instance {K : Type*} [Neg K] {n : ℕ} : Neg (HeisenbergAlg K n) := ⟨fun x ↦ ⟨-x.coords⟩⟩
instance {K : Type*} [Sub K] {n : ℕ} : Sub (HeisenbergAlg K n) := ⟨fun x y ↦ ⟨x.coords - y.coords⟩⟩
instance {K : Type*} [SMul ℕ K] {n : ℕ} : SMul ℕ (HeisenbergAlg K n) := ⟨fun k x ↦ ⟨k • x.coords⟩⟩
instance {K : Type*} [SMul ℤ K] {n : ℕ} : SMul ℤ (HeisenbergAlg K n) := ⟨fun k x ↦ ⟨k • x.coords⟩⟩
instance {K : Type*} [SMul K K] {n : ℕ} : SMul K (HeisenbergAlg K n) := ⟨fun r x ↦ ⟨r • x.coords⟩⟩

instance {K : Type*} [AddCommGroup K] {n : ℕ} : AddCommGroup (HeisenbergAlg K n) :=
  Function.Injective.addCommGroup HeisenbergAlg.coords (fun _ _ h ↦ HeisenbergAlg.ext h)
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

instance {K : Type*} [CommRing K] {n : ℕ} : Module K (HeisenbergAlg K n) :=
  Function.Injective.module K ⟨⟨HeisenbergAlg.coords, rfl⟩, fun _ _ ↦ rfl⟩
    (fun _ _ h ↦ HeisenbergAlg.ext h) (fun _ _ ↦ rfl)

@[simp] private lemma zero_heisenberg_coords {K : Type*} [Zero K] {n : ℕ}
    (k : Fin (2 * n + 1)) :
    (0 : HeisenbergAlg K n).coords k = 0 := rfl

@[simp] private lemma add_heisenberg_coords {K : Type*} [Add K] {n : ℕ}
    (x y : HeisenbergAlg K n) (k : Fin (2 * n + 1)) :
    (x + y).coords k = x.coords k + y.coords k := rfl

@[simp] private lemma neg_heisenberg_coords {K : Type*} [Neg K] {n : ℕ}
    (x : HeisenbergAlg K n) (k : Fin (2 * n + 1)) :
    (-x).coords k = -x.coords k := rfl

@[simp] private lemma sub_heisenberg_coords {K : Type*} [Sub K] {n : ℕ}
    (x y : HeisenbergAlg K n) (k : Fin (2 * n + 1)) :
    (x - y).coords k = x.coords k - y.coords k := rfl

@[simp] private lemma smul_heisenberg_coords {K : Type*} [SMul K K] {n : ℕ}
    (r : K) (x : HeisenbergAlg K n) (k : Fin (2 * n + 1)) :
    (r • x).coords k = r • x.coords k := rfl

instance {K : Type*} [CommRing K] {n : ℕ} :
    Bracket (HeisenbergAlg K n) (HeisenbergAlg K n) where
  bracket x y :=
    ⟨fun k ↦
      if k = 0 then
        ∑ i : Fin n,
          (x.coords (heisenbergNegIdx n i) * y.coords (heisenbergPosIdx n i) -
            x.coords (heisenbergPosIdx n i) * y.coords (heisenbergNegIdx n i))
      else 0⟩

@[simp] private lemma bracket_heisenberg_coords_of_ne_zero {K : Type*} [CommRing K] {n : ℕ}
    (x y : HeisenbergAlg K n) {k : Fin (2 * n + 1)} (hk : k ≠ 0) :
    (⁅x, y⁆).coords k = 0 :=
  ite_eq_right_iff.mpr fun h ↦ absurd h hk

private lemma bracket_heisenberg_eq_zero_of_left {K : Type*} [CommRing K] {n : ℕ}
    {x y : HeisenbergAlg K n} (hx : ∀ k ≠ 0, x.coords k = 0) :
    ⁅x, y⁆ = 0 := by
  ext k
  dsimp [Bracket.bracket]
  split_ifs with hk
  · refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [hx _ (heisenbergNegIdx_ne_zero n i), hx _ (heisenbergPosIdx_ne_zero n i)]
    ring
  · rfl

private lemma bracket_heisenberg_eq_zero_of_right {K : Type*} [CommRing K] {n : ℕ}
    {x y : HeisenbergAlg K n} (hy : ∀ k ≠ 0, y.coords k = 0) :
    ⁅x, y⁆ = 0 := by
  ext k
  dsimp [Bracket.bracket]
  split_ifs with hk
  · refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [hy _ (heisenbergNegIdx_ne_zero n i), hy _ (heisenbergPosIdx_ne_zero n i)]
    ring
  · rfl

instance {K : Type*} [CommRing K] {n : ℕ} : LieRing (HeisenbergAlg K n) where
  add_lie x y z := by
    ext k
    dsimp [Bracket.bracket]
    split_ifs with hk
    · simp only [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    · simp
  lie_add x y z := by
    ext k
    dsimp [Bracket.bracket]
    split_ifs with hk
    · simp only [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    · simp
  lie_self x := by
    ext k
    dsimp [Bracket.bracket]
    split_ifs with hk
    · refine Finset.sum_eq_zero fun i _ ↦ ?_
      ring
    · rfl
  leibniz_lie x y z := by
    have h1 : ⁅x, ⁅y, z⁆⁆ = 0 :=
      bracket_heisenberg_eq_zero_of_right fun k hk ↦ bracket_heisenberg_coords_of_ne_zero y z hk
    have h2 : ⁅⁅x, y⁆, z⁆ = 0 :=
      bracket_heisenberg_eq_zero_of_left fun k hk ↦ bracket_heisenberg_coords_of_ne_zero x y hk
    have h3 : ⁅y, ⁅x, z⁆⁆ = 0 :=
      bracket_heisenberg_eq_zero_of_right fun k hk ↦ bracket_heisenberg_coords_of_ne_zero x z hk
    rw [h1, h2, h3, add_zero]

instance {K : Type*} [CommRing K] {n : ℕ} : LieAlgebra K (HeisenbergAlg K n) where
  lie_smul r x y := by
    ext k
    dsimp [Bracket.bracket]
    split_ifs with hk
    · simp only [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    · simp

/-- Standard basis element `e_k` of `HeisenbergAlg K n`. -/
def heisenbergBasis (K : Type*) [CommRing K] (n : ℕ) (k : Fin (2 * n + 1)) : HeisenbergAlg K n :=
  ⟨Pi.single k 1⟩

private lemma bracket_heisenbergBasis_neg_pos (K : Type*) [CommRing K] (n : ℕ) (i : Fin n) :
    ⁅heisenbergBasis K n (heisenbergNegIdx n i), heisenbergBasis K n (heisenbergPosIdx n i)⁆ =
      heisenbergBasis K n 0 := by
  ext k
  dsimp [Bracket.bracket, heisenbergBasis]
  split_ifs with hk
  · subst hk
    simp only [Pi.single_apply, ↓reduceIte]
    rw [Finset.sum_eq_single i]
    · simp [heisenbergNegIdx_ne_posIdx n i i]
    · intro j _ hji
      have hne : heisenbergNegIdx n j ≠ heisenbergNegIdx n i :=
        fun h ↦ hji (heisenbergNegIdx_inj n h)
      simp [hne, heisenbergNegIdx_ne_posIdx n j i]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  · rw [Pi.single_eq_of_ne hk]

private lemma bracket_heisenbergBasis_pos_neg (K : Type*) [CommRing K] (n : ℕ) (i : Fin n) :
    ⁅heisenbergBasis K n (heisenbergPosIdx n i), heisenbergBasis K n (heisenbergNegIdx n i)⁆ =
      -heisenbergBasis K n 0 := by
  rw [← lie_skew, bracket_heisenbergBasis_neg_pos]

private lemma mem_lcs1_heisenberg_coords_eq_zero {K : Type*} [CommRing K] {n : ℕ}
    {w : HeisenbergAlg K n}
    (hw : w ∈ LieModule.lowerCentralSeries K (HeisenbergAlg K n) (HeisenbergAlg K n) 1)
    {k : Fin (2 * n + 1)} (hk : k ≠ 0) :
    w.coords k = 0 := by
  let S : Submodule K (HeisenbergAlg K n) :=
    { carrier := {x | ∀ j ≠ 0, x.coords j = 0}
      zero_mem' := fun _ _ ↦ rfl
      add_mem' := fun hx hy j hj ↦ by simp [hx j hj, hy j hj]
      smul_mem' := fun r x hx j hj ↦ by simp [hx j hj] }
  have hle :
      (LieModule.lowerCentralSeries K (HeisenbergAlg K n) (HeisenbergAlg K n) 1).toSubmodule ≤ S :=
    by
    rw [LieModule.lowerCentralSeries_succ, LieSubmodule.lieIdeal_oper_eq_linear_span',
      Submodule.span_le]
    rintro _ ⟨x, -, y, -, rfl⟩ j hj
    exact bracket_heisenberg_coords_of_ne_zero x y hj
  exact hle hw k hk

/-- For `1 ≤ n` over any field `K`, the `(2n + 1)`-dimensional Heisenberg Lie algebra
`HeisenbergAlg K n` has nilpotency index `3` (`2`-step nilpotent). -/
theorem nilindex_heisenbergAlg (K : Type*) [Field K] {n : ℕ} (hn : 1 ≤ n) :
    LieAlgebra.nilindex K (HeisenbergAlg K n) = 3 := by
  rw [LieAlgebra.nilindex_eq_three_iff]
  refine ⟨?_, ?_⟩
  · apply LieSubmodule.toSubmodule_injective
    rw [LieModule.lowerCentralSeries_succ, LieSubmodule.lieIdeal_oper_eq_linear_span',
      LieSubmodule.bot_toSubmodule, Submodule.span_eq_bot]
    rintro _ ⟨x, -, w, hw, rfl⟩
    exact bracket_heisenberg_eq_zero_of_right fun k hk ↦ mem_lcs1_heisenberg_coords_eq_zero hw hk
  · intro hbot
    let i₀ : Fin n := ⟨0, by omega⟩
    have hmem :
        heisenbergBasis K n 0 ∈
          LieModule.lowerCentralSeries K (HeisenbergAlg K n) (HeisenbergAlg K n) 1 := by
      rw [← bracket_heisenbergBasis_neg_pos K n i₀, LieModule.lowerCentralSeries_succ]
      exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top _) (LieSubmodule.mem_top _)
    rw [hbot, LieSubmodule.mem_bot] at hmem
    have h0 := congrArg (fun x : HeisenbergAlg K n ↦ x.coords 0) hmem
    simp [heisenbergBasis] at h0

/-- The linear endomorphism `Δ` on `HeisenbergAlg K n` defined by `Δ(e_0) = e_0` and `Δ(e_i) = 0`
for `i ≠ 0`. -/
def heisenbergDelta (K : Type*) [CommRing K] (n : ℕ) :
    HeisenbergAlg K n →ₗ[K] HeisenbergAlg K n where
  toFun x := ⟨Pi.single 0 (x.coords 0)⟩
  map_add' x y := by
    ext k
    simp [Pi.single_add]
  map_smul' r x := by
    ext k
    simp [Pi.single_apply]

@[simp] theorem heisenbergDelta_apply_zero (K : Type*) [CommRing K] (n : ℕ) :
    heisenbergDelta K n (heisenbergBasis K n 0) = heisenbergBasis K n 0 := by
  ext k
  dsimp [heisenbergDelta, heisenbergBasis]
  simp

@[simp] theorem heisenbergDelta_apply_of_ne_zero (K : Type*) [CommRing K] (n : ℕ)
    {k : Fin (2 * n + 1)} (hk : k ≠ 0) :
    heisenbergDelta K n (heisenbergBasis K n k) = 0 := by
  ext j
  dsimp [heisenbergDelta, heisenbergBasis]
  rw [Pi.single_eq_of_ne hk.symm]
  simp

private def heisenbergCoordDual (K : Type*) [CommRing K] (n : ℕ) (k : Fin (2 * n + 1)) :
    Module.Dual K (HeisenbergAlg K n) where
  toFun x := x.coords k
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def heisenbergHalfGradingDeriv (K : Type*) [CommRing K] (n : ℕ) :
    LieDerivation K (HeisenbergAlg K n) (HeisenbergAlg K n) where
  toLinearMap :=
    { toFun := fun x ↦
        ⟨fun k ↦ if k = 0 ∨ ∃ i : Fin n, k = heisenbergNegIdx n i then x.coords k else 0⟩
      map_add' := fun x y ↦ by
        ext k
        dsimp
        split_ifs <;> simp
      map_smul' := fun r x ↦ by
        ext k
        dsimp
        split_ifs <;> simp }
  leibniz' x y := by
    ext k
    dsimp [Bracket.bracket]
    by_cases hk : k = 0
    · subst hk
      simp only [↓reduceIte, true_or, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hpos : ¬ (heisenbergPosIdx n i = 0 ∨
          ∃ j : Fin n, heisenbergPosIdx n i = heisenbergNegIdx n j) := by
        rintro (h | ⟨j, h⟩)
        · exact heisenbergPosIdx_ne_zero n i h
        · exact heisenbergNegIdx_ne_posIdx n j i h.symm
      simp [hpos]
      ring
    · simp [hk]

/-- For `1 ≤ n` over any field `K`, `heisenbergDelta K n` is a proper local Lie derivation of
`HeisenbergAlg K n`. -/
theorem isProperLocalDerivation_heisenbergDelta (K : Type*) [Field K] {n : ℕ} (hn : 1 ≤ n) :
    LieDerivation.IsProperLocalDerivation (heisenbergDelta K n) := by
  rw [LieDerivation.isProperLocalDerivation_iff, LieDerivation.isLocalDerivation_iff]
  refine ⟨?_, ?_⟩
  · intro x
    by_cases hex : ∃ k : Fin (2 * n + 1), k ≠ 0 ∧ x.coords k ≠ 0
    · obtain ⟨k, hk0, hxk⟩ := hex
      let f : Module.Dual K (HeisenbergAlg K n) := (x.coords k)⁻¹ • heisenbergCoordDual K n k
      let z : HeisenbergAlg K n := x.coords 0 • heisenbergBasis K n 0
      have hf :
          ∀ u ∈ LieModule.lowerCentralSeries K (HeisenbergAlg K n) (HeisenbergAlg K n) 1,
            f u = 0 := by
        intro u hu
        dsimp [f, heisenbergCoordDual]
        rw [mem_lcs1_heisenberg_coords_eq_zero hu hk0, mul_zero]
      have hz : z ∈ LieAlgebra.center K (HeisenbergAlg K n) := by
        intro y
        exact bracket_heisenberg_eq_zero_of_right fun j hj ↦ by
          simp [z, heisenbergBasis, Pi.single_eq_of_ne hj]
      refine ⟨LieDerivation.rankOne f z hf hz, ?_⟩
      rw [LieDerivation.rankOne_apply]
      have hfx : f x = 1 := inv_mul_cancel₀ hxk
      rw [hfx, one_smul]
      ext j
      dsimp [heisenbergDelta, z, heisenbergBasis]
      by_cases hj : j = 0
      · subst hj; simp
      · simp [Pi.single_eq_of_ne hj]
    · push Not at hex
      refine ⟨heisenbergHalfGradingDeriv K n, ?_⟩
      ext j
      dsimp [heisenbergDelta, heisenbergHalfGradingDeriv]
      by_cases hj0 : j = 0
      · subst hj0; simp
      · by_cases hneg : ∃ i : Fin n, j = heisenbergNegIdx n i
        · obtain ⟨i, rfl⟩ := hneg
          rw [ite_eq_left_iff.mpr fun h ↦ absurd (Or.inr ⟨i, rfl⟩) h,
            hex _ (heisenbergNegIdx_ne_zero n i), Pi.single_eq_of_ne (heisenbergNegIdx_ne_zero n i)]
        · have hor : ¬ (j = 0 ∨ ∃ i : Fin n, j = heisenbergNegIdx n i) := by
            rintro (h | h)
            · exact hj0 h
            · exact hneg h
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h hor, Pi.single_eq_of_ne hj0]
  · rintro ⟨D, hD⟩
    let i₀ : Fin n := ⟨0, by omega⟩
    let eNeg := heisenbergBasis K n (heisenbergNegIdx n i₀)
    let ePos := heisenbergBasis K n (heisenbergPosIdx n i₀)
    have hD_neg : D eNeg = 0 := by
      rw [← LieDerivation.coeFn_coe, hD,
        heisenbergDelta_apply_of_ne_zero K n (heisenbergNegIdx_ne_zero n i₀)]
    have hD_pos : D ePos = 0 := by
      rw [← LieDerivation.coeFn_coe, hD,
        heisenbergDelta_apply_of_ne_zero K n (heisenbergPosIdx_ne_zero n i₀)]
    have hD_zero : D (heisenbergBasis K n 0) = heisenbergBasis K n 0 := by
      rw [← LieDerivation.coeFn_coe, hD, heisenbergDelta_apply_zero]
    have hleib := D.apply_lie_eq_add eNeg ePos
    rw [bracket_heisenbergBasis_neg_pos, hD_zero, hD_neg, hD_pos, zero_lie, lie_zero,
      add_zero] at hleib
    have h0 := congrArg (fun y : HeisenbergAlg K n ↦ y.coords 0) hleib
    simp [heisenbergBasis] at h0

/-- Over `ℂ`, `heisenbergDelta ℂ n` is a proper local Lie derivation of the `(2n + 1)`-dimensional
complex Heisenberg algebra for `1 ≤ n`. -/
theorem isProperLocalDerivation_heisenbergDelta_complex {n : ℕ} (hn : 1 ≤ n) :
    LieDerivation.IsProperLocalDerivation (heisenbergDelta ℂ n) :=
  isProperLocalDerivation_heisenbergDelta ℂ hn

/-- The linear endomorphism `∇` on `HeisenbergAlg K n` defined by `∇(e_i) = e_i` for `i ≠ 0` and
`∇(e_0) = 2 • e_0`. -/
def heisenbergNabla (K : Type*) [CommRing K] (n : ℕ) :
    HeisenbergAlg K n →ₗ[K] HeisenbergAlg K n where
  toFun x := ⟨fun k ↦ if k = 0 then (2 : K) * x.coords 0 else x.coords k⟩
  map_add' x y := by
    ext k
    dsimp
    split_ifs <;> ring
  map_smul' r x := by
    ext k
    dsimp
    split_ifs <;> ring

@[simp] theorem heisenbergNabla_apply_zero (K : Type*) [CommRing K] (n : ℕ) :
    heisenbergNabla K n (heisenbergBasis K n 0) = (2 : K) • heisenbergBasis K n 0 := by
  ext k
  dsimp [heisenbergNabla, heisenbergBasis]
  split_ifs with hk
  · subst hk; simp
  · simp [Pi.single_eq_of_ne hk]

@[simp] theorem heisenbergNabla_apply_of_ne_zero (K : Type*) [CommRing K] (n : ℕ)
    {k : Fin (2 * n + 1)} (hk : k ≠ 0) :
    heisenbergNabla K n (heisenbergBasis K n k) = heisenbergBasis K n k := by
  ext j
  dsimp [heisenbergNabla, heisenbergBasis]
  split_ifs with hj
  · subst hj; simp [Pi.single_eq_of_ne hk.symm]
  · rfl

private def heisenbergTwoGradingAut (K : Type*) [Field K] (h2 : (2 : K) ≠ 0) (n : ℕ) :
    HeisenbergAlg K n ≃ₗ⁅K⁆ HeisenbergAlg K n where
  toFun x :=
    ⟨fun k ↦ if k = 0 ∨ ∃ i : Fin n, k = heisenbergNegIdx n i then (2 : K) * x.coords k
      else x.coords k⟩
  invFun x :=
    ⟨fun k ↦ if k = 0 ∨ ∃ i : Fin n, k = heisenbergNegIdx n i then (2 : K)⁻¹ * x.coords k
      else x.coords k⟩
  map_add' x y := by
    ext k; dsimp; split_ifs <;> ring
  map_smul' r x := by
    ext k; dsimp; split_ifs <;> ring
  left_inv x := by
    ext k; dsimp; split_ifs
    · rw [← mul_assoc, inv_mul_cancel₀ h2, one_mul]
    · rfl
  right_inv x := by
    ext k; dsimp; split_ifs
    · rw [← mul_assoc, mul_inv_cancel₀ h2, one_mul]
    · rfl
  map_lie' {x y} := by
    ext k
    dsimp [Bracket.bracket]
    by_cases hk : k = 0
    · subst hk
      rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
        ite_eq_left_iff.mpr fun h ↦ absurd (Or.inl rfl) h, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hpos : ¬ (heisenbergPosIdx n i = 0 ∨
          ∃ j : Fin n, heisenbergPosIdx n i = heisenbergNegIdx n j) := by
        rintro (h | ⟨j, h⟩)
        · exact heisenbergPosIdx_ne_zero n i h
        · exact heisenbergNegIdx_ne_posIdx n j i h.symm
      simp [hpos]
      ring
    · simp [hk]

/-- For `1 ≤ n` over a field `K` with `(2 : K) ≠ 0`, `heisenbergNabla K n` is a proper local Lie
automorphism of `HeisenbergAlg K n`. -/
theorem isProperLocalAutomorphism_heisenbergNabla (K : Type*) [Field K]
    (h2 : (2 : K) ≠ 0) {n : ℕ} (hn : 1 ≤ n) :
    LieEquiv.IsProperLocalAutomorphism (heisenbergNabla K n) := by
  rw [LieEquiv.isProperLocalAutomorphism_iff, LieEquiv.isLocalAutomorphism_iff]
  refine ⟨?_, ?_⟩
  · intro x
    by_cases hex : ∃ k : Fin (2 * n + 1), k ≠ 0 ∧ x.coords k ≠ 0
    · obtain ⟨k, hk0, hxk⟩ := hex
      let f : Module.Dual K (HeisenbergAlg K n) := (x.coords k)⁻¹ • heisenbergCoordDual K n k
      let z : HeisenbergAlg K n := x.coords 0 • heisenbergBasis K n 0
      have hf :
          ∀ u ∈ LieModule.lowerCentralSeries K (HeisenbergAlg K n) (HeisenbergAlg K n) 1,
            f u = 0 := by
        intro u hu
        dsimp [f, heisenbergCoordDual]
        rw [mem_lcs1_heisenberg_coords_eq_zero hu hk0, mul_zero]
      have hz : z ∈ LieAlgebra.center K (HeisenbergAlg K n) := by
        intro y
        exact bracket_heisenberg_eq_zero_of_right fun j hj ↦ by
          simp [z, heisenbergBasis, Pi.single_eq_of_ne hj]
      have hfz : f z = 0 := by
        dsimp [f, z, heisenbergCoordDual, heisenbergBasis]
        rw [Pi.single_eq_of_ne hk0, mul_zero, mul_zero]
      refine ⟨LieEquiv.rankOneShear f z hf hz hfz, ?_⟩
      rw [LieEquiv.rankOneShear_apply]
      have hfx : f x = 1 := inv_mul_cancel₀ hxk
      rw [hfx, one_smul]
      ext j
      dsimp [heisenbergNabla, z, heisenbergBasis]
      split_ifs with hj
      · subst hj; simp [two_mul]
      · simp [Pi.single_eq_of_ne hj]
    · push Not at hex
      refine ⟨heisenbergTwoGradingAut K h2 n, ?_⟩
      ext j
      change (if j = 0 then (2 : K) * x.coords 0 else x.coords j) =
        if j = 0 ∨ ∃ i : Fin n, j = heisenbergNegIdx n i then (2 : K) * x.coords j else x.coords j
      by_cases hj0 : j = 0
      · subst hj0; simp
      · by_cases hneg : ∃ i : Fin n, j = heisenbergNegIdx n i
        · obtain ⟨i, rfl⟩ := hneg
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h (heisenbergNegIdx_ne_zero n i),
            ite_eq_left_iff.mpr fun h ↦ absurd (Or.inr ⟨i, rfl⟩) h,
            hex _ (heisenbergNegIdx_ne_zero n i), mul_zero]
        · have hor : ¬ (j = 0 ∨ ∃ i : Fin n, j = heisenbergNegIdx n i) := by
            rintro (h | h)
            · exact hj0 h
            · exact hneg h
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h hj0,
            ite_eq_right_iff.mpr fun h ↦ absurd h hor]
  · rintro ⟨φ, hφ⟩
    let i₀ : Fin n := ⟨0, by omega⟩
    let ePos := heisenbergBasis K n (heisenbergPosIdx n i₀)
    let eNeg := heisenbergBasis K n (heisenbergNegIdx n i₀)
    have hφ_pos : φ ePos = ePos := by
      have h := LinearMap.congr_fun hφ ePos
      simpa [ePos, heisenbergNabla_apply_of_ne_zero K n (heisenbergPosIdx_ne_zero n i₀)] using h
    have hφ_neg : φ eNeg = eNeg := by
      have h := LinearMap.congr_fun hφ eNeg
      simpa [eNeg, heisenbergNabla_apply_of_ne_zero K n (heisenbergNegIdx_ne_zero n i₀)] using h
    have hφ_zero : φ (heisenbergBasis K n 0) = (2 : K) • heisenbergBasis K n 0 := by
      have h := LinearMap.congr_fun hφ (heisenbergBasis K n 0)
      simpa [heisenbergNabla_apply_zero] using h
    have hlie := φ.map_lie ePos eNeg
    rw [bracket_heisenbergBasis_pos_neg, map_neg, hφ_zero, hφ_pos, hφ_neg,
      bracket_heisenbergBasis_pos_neg] at hlie
    have h0 := congrArg (fun y : HeisenbergAlg K n ↦ y.coords 0) hlie
    simp only [neg_heisenberg_coords, smul_heisenberg_coords, smul_eq_mul, heisenbergBasis,
      Pi.single_eq_same, mul_one, neg_inj] at h0
    have h10 : (1 : K) = 0 := by
      calc
        (1 : K) = 2 - 1 := by ring
        _ = 1 - 1 := by rw [← h0]
        _ = 0 := sub_self 1
    exact one_ne_zero h10

/-- Over any field `K` of characteristic zero, `heisenbergNabla K n` is a proper local Lie
automorphism of `HeisenbergAlg K n` for `1 ≤ n`. -/
theorem isProperLocalAutomorphism_heisenbergNabla_charZero (K : Type*) [Field K] [CharZero K]
    {n : ℕ} (hn : 1 ≤ n) :
    LieEquiv.IsProperLocalAutomorphism (heisenbergNabla K n) :=
  isProperLocalAutomorphism_heisenbergNabla K two_ne_zero hn

/-- Over `ℂ`, `heisenbergNabla ℂ n` is a proper local Lie automorphism of the `(2n + 1)`-dimensional
complex Heisenberg algebra for `1 ≤ n`. -/
theorem isProperLocalAutomorphism_heisenbergNabla_complex {n : ℕ} (hn : 1 ≤ n) :
    LieEquiv.IsProperLocalAutomorphism (heisenbergNabla ℂ n) :=
  isProperLocalAutomorphism_heisenbergNabla_charZero ℂ hn

end Heisenberg

/-! ### 4. Twelve-dimensional characteristic-`2` counterexample -/

section CharTwoCounterexample

/-- The `12`-dimensional `2`-step nilpotent Lie algebra over `ZMod 2`, with standard basis
`{e_1, ..., e_{12}}` indexed by `Fin 12` (`0..6` as generators and `7..11` as central
commutators). -/
@[ext]
structure CharTwoTwelveAlg where
  /-- Coordinate vector in the standard basis `{e_1, ..., e_{12}}`. -/
  coords : Fin 12 → ZMod 2

/-- Index in `Fin 12` corresponding to the `i`-th generator `e_{i + 1}` (`0 ≤ i < 7`). -/
abbrev idxGen (i : Fin 7) : Fin 12 := i.castAdd 5

/-- Index in `Fin 12` corresponding to the `j`-th central basis element `e_{8 + j}`
(`0 ≤ j < 5`). -/
abbrev idxCent (j : Fin 5) : Fin 12 := Fin.natAdd 7 j

instance : Zero CharTwoTwelveAlg := ⟨⟨0⟩⟩
instance : Add CharTwoTwelveAlg := ⟨fun x y ↦ ⟨x.coords + y.coords⟩⟩
instance : Neg CharTwoTwelveAlg := ⟨fun x ↦ ⟨-x.coords⟩⟩
instance : Sub CharTwoTwelveAlg := ⟨fun x y ↦ ⟨x.coords - y.coords⟩⟩
instance : SMul ℕ CharTwoTwelveAlg := ⟨fun k x ↦ ⟨k • x.coords⟩⟩
instance : SMul ℤ CharTwoTwelveAlg := ⟨fun k x ↦ ⟨k • x.coords⟩⟩
instance : SMul (ZMod 2) CharTwoTwelveAlg := ⟨fun r x ↦ ⟨r • x.coords⟩⟩

instance : AddCommGroup CharTwoTwelveAlg :=
  Function.Injective.addCommGroup CharTwoTwelveAlg.coords (fun _ _ h ↦ CharTwoTwelveAlg.ext h)
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

instance : Module (ZMod 2) CharTwoTwelveAlg :=
  Function.Injective.module (ZMod 2) ⟨⟨CharTwoTwelveAlg.coords, rfl⟩, fun _ _ ↦ rfl⟩
    (fun _ _ h ↦ CharTwoTwelveAlg.ext h) (fun _ _ ↦ rfl)

@[simp] private lemma zero_charTwo_coords (k : Fin 12) :
    (0 : CharTwoTwelveAlg).coords k = 0 := rfl

@[simp] private lemma add_charTwo_coords (x y : CharTwoTwelveAlg) (k : Fin 12) :
    (x + y).coords k = x.coords k + y.coords k := rfl

@[simp] private lemma neg_charTwo_coords (x : CharTwoTwelveAlg) (k : Fin 12) :
    (-x).coords k = -x.coords k := rfl

@[simp] private lemma sub_charTwo_coords (x y : CharTwoTwelveAlg) (k : Fin 12) :
    (x - y).coords k = x.coords k - y.coords k := rfl

@[simp] private lemma smul_charTwo_coords (r : ZMod 2) (x : CharTwoTwelveAlg) (k : Fin 12) :
    (r • x).coords k = r * x.coords k := rfl

instance : Bracket CharTwoTwelveAlg CharTwoTwelveAlg where
  bracket x y :=
    ⟨![0, 0, 0, 0, 0, 0, 0,
      (x.coords 1 * y.coords 0 + x.coords 0 * y.coords 1) +
        (x.coords 0 * y.coords 5 + x.coords 5 * y.coords 0),
      (x.coords 0 * y.coords 2 + x.coords 2 * y.coords 0) +
        (x.coords 0 * y.coords 4 + x.coords 4 * y.coords 0) +
        (x.coords 4 * y.coords 5 + x.coords 5 * y.coords 4),
      (x.coords 0 * y.coords 3 + x.coords 3 * y.coords 0) +
        (x.coords 1 * y.coords 2 + x.coords 2 * y.coords 1) +
        (x.coords 0 * y.coords 6 + x.coords 6 * y.coords 0) +
        (x.coords 4 * y.coords 6 + x.coords 6 * y.coords 4),
      (x.coords 3 * y.coords 2 + x.coords 2 * y.coords 3) +
        (x.coords 6 * y.coords 5 + x.coords 5 * y.coords 6),
      (x.coords 1 * y.coords 6 + x.coords 6 * y.coords 1) +
        (x.coords 2 * y.coords 5 + x.coords 5 * y.coords 2)]⟩

private lemma bracket_charTwo_coords_of_lt_seven (x y : CharTwoTwelveAlg) (i : Fin 7) :
    (⁅x, y⁆).coords (idxGen i) = 0 := by
  fin_cases i <;> rfl

private lemma bracket_charTwo_eq_zero_of_left {x y : CharTwoTwelveAlg}
    (hx : ∀ i : Fin 7, x.coords (idxGen i) = 0) : ⁅x, y⁆ = 0 := by
  have h0 : x.coords 0 = 0 := hx 0; have h1 : x.coords 1 = 0 := hx 1
  have h2 : x.coords 2 = 0 := hx 2; have h3 : x.coords 3 = 0 := hx 3
  have h4 : x.coords 4 = 0 := hx 4; have h5 : x.coords 5 = 0 := hx 5
  have h6 : x.coords 6 = 0 := hx 6
  ext k; fin_cases k <;>
    first
    | rfl
    | (dsimp [Bracket.bracket]
       first
       | (rw [h0, h1, h5]; ring) | (rw [h0, h2, h4, h5]; ring)
       | (rw [h0, h1, h2, h3, h4, h6]; ring) | (rw [h2, h3, h5, h6]; ring)
       | (rw [h1, h2, h5, h6]; ring))

private lemma bracket_charTwo_eq_zero_of_right {x y : CharTwoTwelveAlg}
    (hy : ∀ i : Fin 7, y.coords (idxGen i) = 0) : ⁅x, y⁆ = 0 := by
  have h0 : y.coords 0 = 0 := hy 0; have h1 : y.coords 1 = 0 := hy 1
  have h2 : y.coords 2 = 0 := hy 2; have h3 : y.coords 3 = 0 := hy 3
  have h4 : y.coords 4 = 0 := hy 4; have h5 : y.coords 5 = 0 := hy 5
  have h6 : y.coords 6 = 0 := hy 6
  ext k; fin_cases k <;>
    first
    | rfl
    | (dsimp [Bracket.bracket]
       first
       | (rw [h0, h1, h5]; ring) | (rw [h0, h2, h4, h5]; ring)
       | (rw [h0, h1, h2, h3, h4, h6]; ring) | (rw [h2, h3, h5, h6]; ring)
       | (rw [h1, h2, h5, h6]; ring))

private lemma zmod2_add_self (a : ZMod 2) : a + a = 0 := by
  fin_cases a <;> rfl

instance : LieRing CharTwoTwelveAlg where
  add_lie x y z := by
    ext k; dsimp only [Bracket.bracket, add_charTwo_coords]; fin_cases k <;> simp <;> ring
  lie_add x y z := by
    ext k; dsimp only [Bracket.bracket, add_charTwo_coords]; fin_cases k <;> simp <;> ring
  lie_self x := by
    have hz (u v : ZMod 2) : u * v + v * u = 0 := by rw [mul_comm v u, zmod2_add_self]
    ext k; dsimp only [Bracket.bracket]
    fin_cases k <;> simp [hz]
  leibniz_lie x y z := by
    have h1 : ⁅x, ⁅y, z⁆⁆ = 0 :=
      bracket_charTwo_eq_zero_of_right (bracket_charTwo_coords_of_lt_seven y z)
    have h2 : ⁅⁅x, y⁆, z⁆ = 0 :=
      bracket_charTwo_eq_zero_of_left (bracket_charTwo_coords_of_lt_seven x y)
    have h3 : ⁅y, ⁅x, z⁆⁆ = 0 :=
      bracket_charTwo_eq_zero_of_right (bracket_charTwo_coords_of_lt_seven x z)
    rw [h1, h2, h3, add_zero]

instance : LieAlgebra (ZMod 2) CharTwoTwelveAlg where
  lie_smul r x y := by
    ext k; dsimp only [Bracket.bracket, smul_charTwo_coords]
    fin_cases k <;> simp <;> ring

/-- Standard basis element `e_{k + 1}` of `CharTwoTwelveAlg` (`k : Fin 12`). -/
def charTwoTwelveBasis (k : Fin 12) : CharTwoTwelveAlg :=
  ⟨Pi.single k 1⟩

private lemma mem_lcs1_charTwo_coords_eq_zero {w : CharTwoTwelveAlg}
    (hw : w ∈ LieModule.lowerCentralSeries (ZMod 2) CharTwoTwelveAlg CharTwoTwelveAlg 1)
    (i : Fin 7) :
    w.coords (idxGen i) = 0 := by
  let S : Submodule (ZMod 2) CharTwoTwelveAlg :=
    { carrier := {x | ∀ j : Fin 7, x.coords (idxGen j) = 0}
      zero_mem' := fun _ ↦ rfl
      add_mem' := fun hx hy j ↦ by simp [hx j, hy j]
      smul_mem' := fun r x hx j ↦ by simp [hx j] }
  have hle :
      (LieModule.lowerCentralSeries (ZMod 2) CharTwoTwelveAlg CharTwoTwelveAlg 1).toSubmodule ≤
        S := by
    rw [LieModule.lowerCentralSeries_succ, LieSubmodule.lieIdeal_oper_eq_linear_span',
      Submodule.span_le]
    rintro _ ⟨x, -, y, -, rfl⟩ j
    exact bracket_charTwo_coords_of_lt_seven x y j
  exact hle hw i

/-- `CharTwoTwelveAlg` has nilpotency index `3` over `ZMod 2` (`2`-step nilpotent). -/
theorem nilindex_charTwoTwelveAlg :
    LieAlgebra.nilindex (ZMod 2) CharTwoTwelveAlg = 3 := by
  rw [LieAlgebra.nilindex_eq_three_iff]
  refine ⟨?_, ?_⟩
  · apply LieSubmodule.toSubmodule_injective
    rw [LieModule.lowerCentralSeries_succ, LieSubmodule.lieIdeal_oper_eq_linear_span',
      LieSubmodule.bot_toSubmodule, Submodule.span_eq_bot]
    rintro _ ⟨x, -, w, hw, rfl⟩
    exact bracket_charTwo_eq_zero_of_right (mem_lcs1_charTwo_coords_eq_zero hw)
  · intro hbot
    have hmem :
        ⁅charTwoTwelveBasis 1, charTwoTwelveBasis 0⁆ ∈
          LieModule.lowerCentralSeries (ZMod 2) CharTwoTwelveAlg CharTwoTwelveAlg 1 := by
      rw [LieModule.lowerCentralSeries_succ]
      exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top _) (LieSubmodule.mem_top _)
    rw [hbot, LieSubmodule.mem_bot] at hmem
    have h7 := congrArg (fun x : CharTwoTwelveAlg ↦ x.coords 7) hmem
    revert h7
    decide

private lemma charTwoTwelve_mem_center_iff (x : CharTwoTwelveAlg) :
    x ∈ LieAlgebra.center (ZMod 2) CharTwoTwelveAlg ↔
      ∀ i : Fin 7, x.coords (idxGen i) = 0 := by
  constructor
  · intro hx
    have h1 := hx (charTwoTwelveBasis 1)
    have h2 := hx (charTwoTwelveBasis 2)
    have h5 := hx (charTwoTwelveBasis 5)
    have hc10 := congrArg (fun y : CharTwoTwelveAlg ↦ y.coords 7) h1
    have hc12 := congrArg (fun y : CharTwoTwelveAlg ↦ y.coords 9) h1
    have hc16 := congrArg (fun y : CharTwoTwelveAlg ↦ y.coords 11) h1
    have hc20 := congrArg (fun y : CharTwoTwelveAlg ↦ y.coords 8) h2
    have hc21 := congrArg (fun y : CharTwoTwelveAlg ↦ y.coords 9) h2
    have hc23 := congrArg (fun y : CharTwoTwelveAlg ↦ y.coords 10) h2
    have hc25 := congrArg (fun y : CharTwoTwelveAlg ↦ y.coords 11) h2
    have hc54 := congrArg (fun y : CharTwoTwelveAlg ↦ y.coords 8) h5
    simp only [Bracket.bracket, charTwoTwelveBasis, Pi.single_apply,
      zero_charTwo_coords] at hc10 hc12 hc16 hc20 hc21 hc23 hc25 hc54
    norm_num at hc10 hc12 hc16 hc20 hc21 hc23 hc25 hc54
    intro i
    fin_cases i <;> simp [idxGen, hc10, hc21, hc12, hc23, hc54, hc25, hc16]
  · intro hx y
    exact bracket_charTwo_eq_zero_of_right hx

private lemma charTwoTwelve_derivation_leibniz_coords
    (D : LieDerivation (ZMod 2) CharTwoTwelveAlg CharTwoTwelveAlg)
    (p q : Fin 7) (k : Fin 12) :
    (D ⁅charTwoTwelveBasis (idxGen p), charTwoTwelveBasis (idxGen q)⁆).coords k =
      (⁅D (charTwoTwelveBasis (idxGen p)), charTwoTwelveBasis (idxGen q)⁆ +
        ⁅charTwoTwelveBasis (idxGen p), D (charTwoTwelveBasis (idxGen q))⁆).coords k := by
  rw [D.apply_lie_eq_add, add_comm]

private lemma charTwoTwelve_bracket_basis_eq_zero_of_diag
    (D : LieDerivation (ZMod 2) CharTwoTwelveAlg CharTwoTwelveAlg) (p q : Fin 7)
    (hp : ∀ j : Fin 7, j ≠ p → (D (charTwoTwelveBasis (idxGen p))).coords (idxGen j) = 0)
    (hq : ∀ j : Fin 7, j ≠ q → (D (charTwoTwelveBasis (idxGen q))).coords (idxGen j) = 0)
    (hdiag : (D (charTwoTwelveBasis (idxGen p))).coords (idxGen p) =
      (D (charTwoTwelveBasis (idxGen q))).coords (idxGen q)) :
    D ⁅charTwoTwelveBasis (idxGen p), charTwoTwelveBasis (idxGen q)⁆ = 0 := by
  rw [D.apply_lie_eq_add]
  have hDp : D (charTwoTwelveBasis (idxGen p)) =
      (D (charTwoTwelveBasis (idxGen p))).coords (idxGen p) • charTwoTwelveBasis (idxGen p) +
        (D (charTwoTwelveBasis (idxGen p)) -
          (D (charTwoTwelveBasis (idxGen p))).coords (idxGen p) •
            charTwoTwelveBasis (idxGen p)) :=
    (add_sub_cancel _ _).symm
  have hDq : D (charTwoTwelveBasis (idxGen q)) =
      (D (charTwoTwelveBasis (idxGen q))).coords (idxGen q) • charTwoTwelveBasis (idxGen q) +
        (D (charTwoTwelveBasis (idxGen q)) -
          (D (charTwoTwelveBasis (idxGen q))).coords (idxGen q) •
            charTwoTwelveBasis (idxGen q)) :=
    (add_sub_cancel _ _).symm
  have hz1 :
      D (charTwoTwelveBasis (idxGen p)) -
        (D (charTwoTwelveBasis (idxGen p))).coords (idxGen p) •
          charTwoTwelveBasis (idxGen p) ∈
        LieAlgebra.center (ZMod 2) CharTwoTwelveAlg := by
    rw [charTwoTwelve_mem_center_iff]
    intro j
    simp only [sub_charTwo_coords, smul_charTwo_coords, charTwoTwelveBasis, Pi.single_apply]
    by_cases hjp : j = p
    · subst hjp; simp
    · have hne : idxGen j ≠ idxGen p := fun h ↦ hjp (Fin.castAdd_inj.mp h)
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne, mul_zero, sub_zero]
      exact hp j hjp
  have hz2 :
      D (charTwoTwelveBasis (idxGen q)) -
        (D (charTwoTwelveBasis (idxGen q))).coords (idxGen q) •
          charTwoTwelveBasis (idxGen q) ∈
        LieAlgebra.center (ZMod 2) CharTwoTwelveAlg := by
    rw [charTwoTwelve_mem_center_iff]
    intro j
    simp only [sub_charTwo_coords, smul_charTwo_coords, charTwoTwelveBasis, Pi.single_apply]
    by_cases hjq : j = q
    · subst hjq; simp
    · have hne : idxGen j ≠ idxGen q := fun h ↦ hjq (Fin.castAdd_inj.mp h)
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne, mul_zero, sub_zero]
      exact hq j hjq
  rw [hDp, hDq, add_lie, smul_lie,
    bracket_charTwo_eq_zero_of_left ((charTwoTwelve_mem_center_iff _).mp hz1), add_zero,
    lie_add, lie_smul,
    bracket_charTwo_eq_zero_of_right ((charTwoTwelve_mem_center_iff _).mp hz2), add_zero,
    hdiag, ← add_smul, zmod2_add_self, zero_smul]

/-- Every Lie derivation `D` of `CharTwoTwelveAlg` has the form `D(e_i) = α • e_i + z_i` with
`z_i ∈ center` for `1 ≤ i ≤ 7` and `D(e_{7 + j}) = 0` for `1 ≤ j ≤ 5`. -/
theorem charTwoTwelveAlg_derivation_spec
    (D : LieDerivation (ZMod 2) CharTwoTwelveAlg CharTwoTwelveAlg) :
    (∃ α : ZMod 2, ∀ i : Fin 7,
      ∃ z ∈ LieAlgebra.center (ZMod 2) CharTwoTwelveAlg,
        D (charTwoTwelveBasis (idxGen i)) = α • charTwoTwelveBasis (idxGen i) + z) ∧
    (∀ j : Fin 5, D (charTwoTwelveBasis (idxCent j)) = 0) := by
  let a : Fin 7 → Fin 7 → ZMod 2 :=
    fun i j ↦ (D (charTwoTwelveBasis (idxGen i))).coords (idxGen j)
  have hcomm : ∀ (p q : Fin 7),
      ⁅charTwoTwelveBasis (idxGen p), charTwoTwelveBasis (idxGen q)⁆ = 0 →
      ∀ k : Fin 12,
        (⁅D (charTwoTwelveBasis (idxGen p)), charTwoTwelveBasis (idxGen q)⁆ +
          ⁅charTwoTwelveBasis (idxGen p), D (charTwoTwelveBasis (idxGen q))⁆).coords k = 0 := by
    intro p q hpq k
    have h := (charTwoTwelve_derivation_leibniz_coords D p q k).symm
    rw [hpq, map_zero, zero_charTwo_coords] at h
    exact h
  have heq : ∀ (p₁ q₁ p₂ q₂ : Fin 7),
      ⁅charTwoTwelveBasis (idxGen p₁), charTwoTwelveBasis (idxGen q₁)⁆ =
        ⁅charTwoTwelveBasis (idxGen p₂), charTwoTwelveBasis (idxGen q₂)⁆ →
      ∀ k : Fin 12,
        (⁅D (charTwoTwelveBasis (idxGen p₁)), charTwoTwelveBasis (idxGen q₁)⁆ +
          ⁅charTwoTwelveBasis (idxGen p₁), D (charTwoTwelveBasis (idxGen q₁))⁆).coords k =
        (⁅D (charTwoTwelveBasis (idxGen p₂)), charTwoTwelveBasis (idxGen q₂)⁆ +
          ⁅charTwoTwelveBasis (idxGen p₂), D (charTwoTwelveBasis (idxGen q₂))⁆).coords k := by
    intro p₁ q₁ p₂ q₂ hpq k
    rw [← charTwoTwelve_derivation_leibniz_coords D p₁ q₁ k,
      ← charTwoTwelve_derivation_leibniz_coords D p₂ q₂ k, hpq]
  have hc13 := hcomm 1 3 (by ext k; fin_cases k <;> decide)
  have hc14 := hcomm 1 4 (by ext k; fin_cases k <;> decide)
  have hc15 := hcomm 1 5 (by ext k; fin_cases k <;> decide)
  have hc24 := hcomm 2 4 (by ext k; fin_cases k <;> decide)
  have hc26 := hcomm 2 6 (by ext k; fin_cases k <;> decide)
  have hc34 := hcomm 3 4 (by ext k; fin_cases k <;> decide)
  have hc35 := hcomm 3 5 (by ext k; fin_cases k <;> decide)
  have hc36 := hcomm 3 6 (by ext k; fin_cases k <;> decide)
  have ha30 : a 3 0 = 0 := by simpa [a, Bracket.bracket, charTwoTwelveBasis, idxGen] using hc13 7
  have ha12 : a 1 2 = 0 := by simpa [a, Bracket.bracket, charTwoTwelveBasis, idxGen] using hc13 10
  have ha36 : a 3 6 = 0 := by simpa [a, Bracket.bracket, charTwoTwelveBasis, idxGen] using hc13 11
  have ha10_32 : a 1 0 + a 3 2 = 0 := by
    simpa [a, Bracket.bracket, charTwoTwelveBasis, idxGen] using hc13 9
  have ha40 : a 4 0 = 0 := by simpa [a, Bracket.bracket, charTwoTwelveBasis, idxGen] using hc14 7
  have ha10_15 : a 1 0 + a 1 5 = 0 := by
    simpa [a, Bracket.bracket, charTwoTwelveBasis, idxGen] using hc14 8
  have ha46 : a 4 6 = 0 := by simpa [a, Bracket.bracket, charTwoTwelveBasis, idxGen] using hc14 11
  have ha14 : a 1 4 = 0 := by simpa [a, Bracket.bracket, charTwoTwelveBasis, idxGen] using hc15 8
  have ha16 : a 1 6 = 0 := by simpa [a, Bracket.bracket, charTwoTwelveBasis, idxGen] using hc15 10
  have ha12_56 : a 1 2 + a 5 6 = 0 := by
    simpa [a, Bracket.bracket, charTwoTwelveBasis, idxGen] using hc15 11
  have ha43 : a 4 3 = 0 := by simpa [a, Bracket.bracket, charTwoTwelveBasis, idxGen] using hc24 10
  have ha45 : a 4 5 = 0 := by simpa [a, Bracket.bracket, charTwoTwelveBasis, idxGen] using hc24 11
  have ha41_26 : a 2 6 + a 4 1 = 0 := by
    simpa [a, Bracket.bracket, charTwoTwelveBasis, idxGen] using hc24 9
  have ha20_24_61 : a 2 0 + a 2 4 + a 6 1 = 0 := by
    simpa [a, Bracket.bracket, charTwoTwelveBasis, idxGen] using hc26 9
  have ha25_63 : a 2 5 + a 6 3 = 0 := by
    simpa [a, Bracket.bracket, charTwoTwelveBasis, idxGen] using hc26 10
  have ha65_21 : a 2 1 + a 6 5 = 0 := by
    simpa [a, Bracket.bracket, charTwoTwelveBasis, idxGen] using hc26 11
  have ha42 : a 4 2 = 0 := by simpa [a, Bracket.bracket, charTwoTwelveBasis, idxGen] using hc34 10
  have ha34 : a 3 4 = 0 := by simpa [a, Bracket.bracket, charTwoTwelveBasis, idxGen] using hc35 8
  have ha50 : a 5 0 = 0 := by simpa [a, Bracket.bracket, charTwoTwelveBasis, idxGen] using hc35 9
  have ha32 : a 3 2 = 0 := by simpa [a, Bracket.bracket, charTwoTwelveBasis, idxGen] using hc35 11
  have ha52_36 : a 3 6 + a 5 2 = 0 := by
    simpa [a, Bracket.bracket, charTwoTwelveBasis, idxGen] using hc35 10
  have ha60_30_34 : a 3 0 + a 3 4 + a 6 0 = 0 := by
    simpa [a, Bracket.bracket, charTwoTwelveBasis, idxGen] using hc36 9
  have ha62_35 : a 3 5 + a 6 2 = 0 := by
    simpa [a, Bracket.bracket, charTwoTwelveBasis, idxGen] using hc36 10
  have ha31 : a 3 1 = 0 := by simpa [a, Bracket.bracket, charTwoTwelveBasis, idxGen] using hc36 11
  have ha10 : a 1 0 = 0 := by simpa [ha32] using ha10_32
  have ha15 : a 1 5 = 0 := by simpa [ha10] using ha10_15
  have ha56 : a 5 6 = 0 := by simpa [ha12] using ha12_56
  have ha52 : a 5 2 = 0 := by simpa [ha36] using ha52_36
  have ha60 : a 6 0 = 0 := by simpa [ha30, ha34] using ha60_30_34
  have he8 := heq 1 0 0 5 (by ext k; fin_cases k <;> decide)
  have he9a := heq 0 2 0 4 (by ext k; fin_cases k <;> decide)
  have he9b := heq 0 4 4 5 (by ext k; fin_cases k <;> decide)
  have he10a := heq 0 3 1 2 (by ext k; fin_cases k <;> decide)
  have he10b := heq 0 3 0 6 (by ext k; fin_cases k <;> decide)
  have he11 := heq 3 2 6 5 (by ext k; fin_cases k <;> decide)
  have he12 := heq 1 6 2 5 (by ext k; fin_cases k <;> decide)
  have hi0 : idxGen 0 = 0 := rfl
  have hi1 : idxGen 1 = 1 := rfl
  have hi2 : idxGen 2 = 2 := rfl
  have hi3 : idxGen 3 = 3 := rfl
  have hi4 : idxGen 4 = 4 := rfl
  have hi5 : idxGen 5 = 5 := rfl
  have hi6 : idxGen 6 = 6 := rfl
  have ha06 : a 0 6 = 0 := by
    have h := he8 10
    simpa [a, Bracket.bracket, charTwoTwelveBasis, hi0, hi1, hi5, hi6] using h.symm
  simp only [a, charTwoTwelveBasis, hi0, hi1, hi2, hi3, hi4, hi6] at ha30 ha12 ha36 ha40 ha46
  simp only [a, charTwoTwelveBasis, hi1, hi2, hi3, hi4, hi5, hi6] at ha14 ha16 ha43 ha45 ha42
  simp only [a, charTwoTwelveBasis, hi0, hi1, hi2, hi3, hi4, hi5] at ha34 ha50 ha32 ha31 ha10
  simp only [a, charTwoTwelveBasis, hi0, hi1, hi2, hi5, hi6] at ha15 ha56 ha52 ha60 ha06
  have ha02 : a 0 2 = 0 := by
    have h := he8 11
    simpa [a, Bracket.bracket, charTwoTwelveBasis, hi0, hi1, hi2, hi5, hi6, ha06] using h.symm
  simp only [a, charTwoTwelveBasis, hi0, hi2] at ha02
  have ha04_54 : a 0 4 = a 5 4 := by
    have h := he8 8
    have h0 : 0 = a 0 4 + a 5 4 := by
      simpa [a, Bracket.bracket, charTwoTwelveBasis, hi0, hi1, hi2, hi4, hi5,
        ha12, ha14, ha52] using h
    have h' : a 0 4 + a 5 4 = a 5 4 + a 5 4 := by rw [← h0, zmod2_add_self]
    exact add_right_cancel h'
  have ha03 : a 0 3 = 0 := by
    have h := he9a 10
    simpa [a, Bracket.bracket, charTwoTwelveBasis, hi0, hi2, hi3, hi4, ha42] using h
  have ha05 : a 0 5 = 0 := by
    have h := he10b 10
    simpa [a, Bracket.bracket, charTwoTwelveBasis, hi0, hi2, hi3, hi5, hi6, ha02] using h.symm
  have ha13 : a 1 3 = 0 := by
    have h := he10a 10
    simpa [a, Bracket.bracket, charTwoTwelveBasis, hi0, hi1, hi2, hi3, ha02] using h.symm
  have ha01 : a 0 1 = 0 := by
    have h := he10b 11
    simpa [a, Bracket.bracket, charTwoTwelveBasis, hi0, hi1, hi3, hi6, ha36] using h.symm
  simp only [a, charTwoTwelveBasis, hi0, hi1, hi3, hi5] at ha03 ha05 ha13 ha01
  have ha62_64 : a 6 2 = a 6 4 := by
    have h := he10b 8
    have h0 : a 6 2 + a 6 4 = 0 := by
      simpa [a, Bracket.bracket, charTwoTwelveBasis, hi0, hi2, hi3, hi4, hi6,
        ha32, ha34] using h.symm
    have h' : a 6 2 + a 6 4 = a 6 4 + a 6 4 := by rw [h0, zmod2_add_self]
    exact add_right_cancel h'
  simp only [a, charTwoTwelveBasis, hi2, hi4, hi6] at ha62_64
  have ha24 : a 2 4 = 0 := by
    have h := he12 8
    simpa [a, Bracket.bracket, charTwoTwelveBasis, hi0, hi1, hi2, hi4, hi5, hi6,
      ha10, ha14, ha62_64, zmod2_add_self, ha50] using h.symm
  have ha64 : a 6 4 = 0 := by
    have h := he11 8
    simpa [a, Bracket.bracket, charTwoTwelveBasis, hi0, hi2, hi3, hi4, hi5, hi6,
      ha30, ha34, ha24, ha60] using h.symm
  simp only [a, charTwoTwelveBasis, hi2, hi4, hi6] at ha24 ha64
  have ha62 : a 6 2 = 0 := by
    simp only [a, charTwoTwelveBasis, hi2, hi6]
    rw [ha62_64, ha64]
  have ha35 : a 3 5 = 0 := by simpa [ha62] using ha62_35
  simp only [a, charTwoTwelveBasis, hi2, hi3, hi5, hi6] at ha62 ha35
  have ha20 : a 2 0 = 0 := by
    have h := he10a 7
    simpa [a, Bracket.bracket, charTwoTwelveBasis, hi0, hi1, hi2, hi3, hi5,
      ha31, ha35] using h.symm
  have ha26 : a 2 6 = 0 := by
    have h := he10a 11
    simpa [a, Bracket.bracket, charTwoTwelveBasis, hi0, hi1, hi2, hi3, hi5, hi6,
      ha15] using h.symm
  have ha41 : a 4 1 = 0 := by simpa [ha26] using ha41_26
  simp only [a, charTwoTwelveBasis, hi0, hi1, hi2, hi4, hi6] at ha20 ha26 ha41
  have ha53 : a 5 3 = 0 := by
    have h := he12 10
    simpa [a, Bracket.bracket, charTwoTwelveBasis, hi1, hi2, hi3, hi5, hi6,
      ha15, ha26] using h.symm
  have ha23 : a 2 3 = 0 := by
    have h := he9a 9
    simpa [a, Bracket.bracket, charTwoTwelveBasis, hi0, hi1, hi2, hi3, hi4, hi6,
      ha26, ha01, ha43, ha46, ha06] using h
  have ha51 : a 5 1 = 0 := by
    have h := he12 9
    simpa [a, Bracket.bracket, charTwoTwelveBasis, hi0, hi1, hi2, hi4, hi5, hi6,
      ha62, ha10, ha14] using h.symm
  have ha54 : a 5 4 = 0 := by
    have h := he11 9
    simpa [a, Bracket.bracket, charTwoTwelveBasis, hi0, hi1, hi2, hi3, hi4, hi5, hi6,
      ha31, ha20, ha50] using h.symm
  simp only [a, charTwoTwelveBasis, hi1, hi2, hi3, hi4, hi5] at ha53 ha23 ha51 ha54
  have ha61 : a 6 1 = 0 := by
    simpa [a, charTwoTwelveBasis, hi0, hi1, hi2, hi4, hi6, ha20, ha24] using ha20_24_61
  simp only [a, charTwoTwelveBasis, hi1, hi6] at ha61
  have ha04 : a 0 4 = 0 := by
    simpa [a, charTwoTwelveBasis, hi0, hi4, hi5, ha54] using ha04_54
  simp only [a, charTwoTwelveBasis, hi0, hi4] at ha04
  have ha65 : a 6 5 = 0 := by
    have h := he10b 7
    simpa [a, Bracket.bracket, charTwoTwelveBasis, hi0, hi1, hi3, hi5, hi6,
      ha31, ha35, ha61] using h.symm
  have ha21 : a 2 1 = 0 := by simpa [ha65] using ha65_21
  simp only [a, charTwoTwelveBasis, hi1, hi2, hi5, hi6] at ha65 ha21
  have ha25 : a 2 5 = 0 := by
    have h := he9a 7
    simpa [a, Bracket.bracket, charTwoTwelveBasis, hi0, hi1, hi2, hi4, hi5,
      ha21, ha41, ha45] using h
  have ha63 : a 6 3 = 0 := by simpa [ha25] using ha25_63
  simp only [a, charTwoTwelveBasis, hi2, hi3, hi5, hi6] at ha25 ha63
  have hoffdiag : ∀ i j : Fin 7, j ≠ i → a i j = 0 := by
    intro i j hji
    fin_cases i <;> fin_cases j <;>
      first
      | exact absurd rfl hji
      | (simp only [a, charTwoTwelveBasis]; assumption)
  have hd24 : a 0 0 + a 2 2 = a 0 0 + a 4 4 := by
    have h : a 0 0 + (a 2 2 + a 2 4) = a 0 0 + a 0 5 + (a 4 2 + a 4 4) := by
      simpa [a, Bracket.bracket, charTwoTwelveBasis, idxGen] using he9a 8
    rwa [hoffdiag 2 4 (by decide), hoffdiag 0 5 (by decide), hoffdiag 4 2 (by decide),
      add_zero, add_zero, zero_add] at h
  have hd05 : a 0 0 + a 4 4 = a 4 4 + a 5 5 := by
    have h : a 0 0 + a 0 5 + (a 4 2 + a 4 4) = a 4 4 + (a 5 0 + a 5 5) := by
      simpa [a, Bracket.bracket, charTwoTwelveBasis, idxGen] using he9b 8
    rwa [hoffdiag 0 5 (by decide), hoffdiag 4 2 (by decide), hoffdiag 5 0 (by decide),
      add_zero, zero_add, zero_add] at h
  have hdiag5 : a 5 5 = a 0 0 := by
    have h1 : a 4 4 + a 0 0 = a 4 4 + a 5 5 := by rw [add_comm (a 4 4) (a 0 0), hd05]
    exact (add_left_cancel h1).symm
  have hdiag24 : a 4 4 = a 2 2 := (add_left_cancel hd24).symm
  have hDe8 : D (charTwoTwelveBasis 7) = 0 := by
    have hbr : ⁅charTwoTwelveBasis (idxGen 0), charTwoTwelveBasis (idxGen 5)⁆ =
        charTwoTwelveBasis 7 := by ext k; fin_cases k <;> decide
    rw [← hbr]
    exact charTwoTwelve_bracket_basis_eq_zero_of_diag D 0 5
      (fun j hj ↦ hoffdiag 0 j hj) (fun j hj ↦ hoffdiag 5 j hj) hdiag5.symm
  have hdiag1 : a 1 1 = a 0 0 := by
    have hbr : ⁅charTwoTwelveBasis (idxGen 1), charTwoTwelveBasis (idxGen 0)⁆ =
        charTwoTwelveBasis 7 := by ext k; fin_cases k <;> decide
    have h : 0 = a 1 1 + a 1 5 + a 0 0 := by
      have h0 := charTwoTwelve_derivation_leibniz_coords D 1 0 7
      rw [hbr, hDe8, zero_charTwo_coords] at h0
      simpa [a, Bracket.bracket, charTwoTwelveBasis, idxGen] using h0
    rw [hoffdiag 1 5 (by decide), add_zero] at h
    have h' : a 1 1 + a 0 0 = a 0 0 + a 0 0 := by rw [← h, zmod2_add_self]
    exact add_right_cancel h'
  have hd32 : a 0 0 + a 3 3 = a 1 1 + a 2 2 := by
    have h : a 0 0 + (a 3 3 + a 3 6) = a 1 1 + a 2 2 := by
      simpa [a, Bracket.bracket, charTwoTwelveBasis, idxGen] using he10a 9
    rwa [hoffdiag 3 6 (by decide), add_zero] at h
  have hd62 : a 0 0 + a 6 6 = a 1 1 + a 2 2 := by
    have h : a 1 1 + a 2 2 = a 0 0 + a 0 4 + (a 6 3 + a 6 6) := by
      have h0 := he10b 9
      rw [he10a 9] at h0
      simpa [a, Bracket.bracket, charTwoTwelveBasis, idxGen] using h0
    rw [hoffdiag 0 4 (by decide), hoffdiag 6 3 (by decide), add_zero, zero_add] at h
    exact h.symm
  have hdiag3 : a 3 3 = a 2 2 := by
    rw [hdiag1] at hd32
    exact add_left_cancel hd32
  have hdiag6 : a 6 6 = a 2 2 := by
    rw [hdiag1] at hd62
    exact add_left_cancel hd62
  have hDe10 : D (charTwoTwelveBasis 9) = 0 := by
    have hbr : ⁅charTwoTwelveBasis (idxGen 4), charTwoTwelveBasis (idxGen 6)⁆ =
        charTwoTwelveBasis 9 := by ext k; fin_cases k <;> decide
    rw [← hbr]
    exact charTwoTwelve_bracket_basis_eq_zero_of_diag D 4 6
      (fun j hj ↦ hoffdiag 4 j hj) (fun j hj ↦ hoffdiag 6 j hj) (hdiag24.trans hdiag6.symm)
  have hdiag2 : a 2 2 = a 0 0 := by
    have hbr : ⁅charTwoTwelveBasis (idxGen 1), charTwoTwelveBasis (idxGen 2)⁆ =
        charTwoTwelveBasis 9 := by ext k; fin_cases k <;> decide
    have h : 0 = a 1 1 + a 2 2 := by
      have h0 := charTwoTwelve_derivation_leibniz_coords D 1 2 9
      rw [hbr, hDe10, zero_charTwo_coords] at h0
      simpa [a, Bracket.bracket, charTwoTwelveBasis, idxGen] using h0
    rw [hdiag1] at h
    have h' : a 0 0 + a 2 2 = a 0 0 + a 0 0 := by rw [← h, zmod2_add_self]
    exact add_left_cancel h'
  have hDe9 : D (charTwoTwelveBasis 8) = 0 := by
    have hbr : ⁅charTwoTwelveBasis (idxGen 0), charTwoTwelveBasis (idxGen 2)⁆ =
        charTwoTwelveBasis 8 := by ext k; fin_cases k <;> decide
    rw [← hbr]
    exact charTwoTwelve_bracket_basis_eq_zero_of_diag D 0 2
      (fun j hj ↦ hoffdiag 0 j hj) (fun j hj ↦ hoffdiag 2 j hj) hdiag2.symm
  have hDe11 : D (charTwoTwelveBasis 10) = 0 := by
    have hbr : ⁅charTwoTwelveBasis (idxGen 3), charTwoTwelveBasis (idxGen 2)⁆ =
        charTwoTwelveBasis 10 := by ext k; fin_cases k <;> decide
    rw [← hbr]
    exact charTwoTwelve_bracket_basis_eq_zero_of_diag D 3 2
      (fun j hj ↦ hoffdiag 3 j hj) (fun j hj ↦ hoffdiag 2 j hj) hdiag3
  have hDe12 : D (charTwoTwelveBasis 11) = 0 := by
    have hbr : ⁅charTwoTwelveBasis (idxGen 1), charTwoTwelveBasis (idxGen 6)⁆ =
        charTwoTwelveBasis 11 := by ext k; fin_cases k <;> decide
    rw [← hbr]
    exact charTwoTwelve_bracket_basis_eq_zero_of_diag D 1 6
      (fun j hj ↦ hoffdiag 1 j hj) (fun j hj ↦ hoffdiag 6 j hj)
      (hdiag1.trans (hdiag6.trans hdiag2).symm)
  refine ⟨⟨a 0 0, fun i ↦ ?_⟩, fun j ↦ ?_⟩
  · refine ⟨D (charTwoTwelveBasis (idxGen i)) - a 0 0 • charTwoTwelveBasis (idxGen i), ?_, ?_⟩
    · rw [charTwoTwelve_mem_center_iff]
      intro j
      simp only [sub_charTwo_coords, smul_charTwo_coords, charTwoTwelveBasis, Pi.single_apply]
      by_cases hji : j = i
      · subst hji
        simp only [↓reduceIte, mul_one]
        change a j j - a 0 0 = 0
        fin_cases j <;> simp [hdiag1, hdiag2, hdiag3, hdiag24, hdiag5, hdiag6]
      · have hcast : idxGen j ≠ idxGen i := fun h ↦ hji (Fin.castAdd_inj.mp h)
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hcast, mul_zero, sub_zero]
        exact hoffdiag i j hji
    · exact (add_sub_cancel _ _).symm
  · fin_cases j <;> first | exact hDe8 | exact hDe9 | exact hDe10 | exact hDe11 | exact hDe12

private lemma charTwoTwelve_eq_sum_basis (x : CharTwoTwelveAlg) :
    x = (∑ i : Fin 7, x.coords (idxGen i) • charTwoTwelveBasis (idxGen i)) +
      ∑ j : Fin 5, x.coords (idxCent j) • charTwoTwelveBasis (idxCent j) := by
  ext k
  fin_cases k <;>
    simp [Fin.sum_univ_succ, charTwoTwelveBasis, idxGen, idxCent]

private lemma bracket_charTwoTwelve_sum_gen (u v : CharTwoTwelveAlg) :
    ⁅u, ∑ i : Fin 7, v.coords (idxGen i) • charTwoTwelveBasis (idxGen i)⁆ = ⁅u, v⁆ := by
  have htail :
      ⁅u, ∑ j : Fin 5, v.coords (idxCent j) • charTwoTwelveBasis (idxCent j)⁆ = 0 := by
    refine bracket_charTwo_eq_zero_of_right fun i ↦ ?_
    fin_cases i <;> simp [Fin.sum_univ_succ, charTwoTwelveBasis, idxGen, idxCent]
  conv_rhs => rw [charTwoTwelve_eq_sum_basis v]
  rw [lie_add, htail, add_zero]

private def charTwoTwelveBuildDeriv (α : ZMod 2) (z : Fin 7 → CharTwoTwelveAlg)
    (hz : ∀ i : Fin 7, z i ∈ LieAlgebra.center (ZMod 2) CharTwoTwelveAlg) :
    LieDerivation (ZMod 2) CharTwoTwelveAlg CharTwoTwelveAlg where
  toLinearMap :=
    { toFun := fun x ↦
        (∑ i : Fin 7, x.coords (idxGen i) • (α • charTwoTwelveBasis (idxGen i) + z i))
      map_add' := fun x y ↦ by
        simp only [add_charTwo_coords, add_smul, Finset.sum_add_distrib]
      map_smul' := fun r x ↦ by
        simp only [smul_charTwo_coords, RingHom.id_apply, Finset.smul_sum, smul_smul] }
  leibniz' x y := by
    have hleft :
        (∑ i : Fin 7,
          (⁅x, y⁆).coords (idxGen i) • (α • charTwoTwelveBasis (idxGen i) + z i)) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by rw [bracket_charTwo_coords_of_lt_seven x y i, zero_smul]
    have hterm (u v : CharTwoTwelveAlg) :
        ⁅u, ∑ i : Fin 7, v.coords (idxGen i) • (α • charTwoTwelveBasis (idxGen i) + z i)⁆ =
          α • ⁅u, v⁆ := by
      rw [lie_sum]
      have h1 :
          (∑ i : Fin 7, ⁅u, v.coords (idxGen i) • (α • charTwoTwelveBasis (idxGen i) + z i)⁆) =
            ∑ i : Fin 7, α • ⁅u, v.coords (idxGen i) • charTwoTwelveBasis (idxGen i)⁆ := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [lie_smul, lie_add, lie_smul,
          bracket_charTwo_eq_zero_of_right ((charTwoTwelve_mem_center_iff _).mp (hz i)),
          add_zero, smul_comm, lie_smul]
      rw [h1, ← Finset.smul_sum, ← lie_sum, bracket_charTwoTwelve_sum_gen]
    change (∑ i : Fin 7,
        (⁅x, y⁆).coords (idxGen i) • (α • charTwoTwelveBasis (idxGen i) + z i)) =
      ⁅x, ∑ i : Fin 7, y.coords (idxGen i) • (α • charTwoTwelveBasis (idxGen i) + z i)⁆ -
        ⁅y, ∑ i : Fin 7, x.coords (idxGen i) • (α • charTwoTwelveBasis (idxGen i) + z i)⁆
    rw [hleft, hterm x y, hterm y x, ← lie_skew y x, smul_neg, sub_neg_eq_add,
      ← add_smul, zmod2_add_self, zero_smul]

/-- Every local Lie derivation of the `12`-dimensional characteristic-`2` Lie algebra
`CharTwoTwelveAlg` is a global Lie derivation; hence `CharTwoTwelveAlg` admits no proper local
Lie derivations. -/
theorem not_isProperLocalDerivation_charTwoTwelveAlg
    (Δ : CharTwoTwelveAlg →ₗ[ZMod 2] CharTwoTwelveAlg) :
    ¬ LieDerivation.IsProperLocalDerivation Δ := by
  intro hprop
  obtain ⟨hloc, hnot⟩ := LieDerivation.isProperLocalDerivation_iff.mp hprop
  have hloc' := LieDerivation.isLocalDerivation_iff.mp hloc
  choose Di hDi using fun i : Fin 7 ↦ hloc' (charTwoTwelveBasis (idxGen i))
  choose Dj hDj using fun j : Fin 5 ↦ hloc' (charTwoTwelveBasis (idxCent j))
  have hi_spec : ∀ i : Fin 7,
      ∃ (β : ZMod 2) (z : CharTwoTwelveAlg),
        z ∈ LieAlgebra.center (ZMod 2) CharTwoTwelveAlg ∧
          Δ (charTwoTwelveBasis (idxGen i)) = β • charTwoTwelveBasis (idxGen i) + z := by
    intro i
    obtain ⟨⟨αi, hαi⟩, _⟩ := charTwoTwelveAlg_derivation_spec (Di i)
    obtain ⟨z, hz, hEq⟩ := hαi i
    exact ⟨αi, z, hz, (hDi i).trans hEq⟩
  choose β z hz hΔ_gen using hi_spec
  have hΔ_cent : ∀ j : Fin 5, Δ (charTwoTwelveBasis (idxCent j)) = 0 := by
    intro j
    rw [hDj j, (charTwoTwelveAlg_derivation_spec (Dj j)).2 j]
  let x₀ : CharTwoTwelveAlg := ∑ i : Fin 7, charTwoTwelveBasis (idxGen i)
  obtain ⟨Dx, hDx⟩ := hloc' x₀
  obtain ⟨⟨α, hα⟩, _⟩ := charTwoTwelveAlg_derivation_spec Dx
  choose zx hzx hDx_gen using hα
  have hβ_eq : ∀ i : Fin 7, β i = α := by
    intro i
    have h1 : Δ x₀ =
        (∑ j : Fin 7, β j • charTwoTwelveBasis (idxGen j)) + ∑ j : Fin 7, z j := by
      dsimp only [x₀]
      rw [map_sum]
      simp only [hΔ_gen, Finset.sum_add_distrib]
    have h2 : Dx x₀ =
        (∑ j : Fin 7, α • charTwoTwelveBasis (idxGen j)) + ∑ j : Fin 7, zx j := by
      dsimp only [x₀]
      rw [map_sum]
      simp only [hDx_gen, Finset.sum_add_distrib]
    have heq0 := hDx
    rw [h1, h2] at heq0
    have hc := congrArg (fun y : CharTwoTwelveAlg ↦ y.coords (idxGen i)) heq0
    have hzi : (∑ j : Fin 7, z j).coords (idxGen i) = 0 := by
      have hmem : (∑ j : Fin 7, z j) ∈ LieAlgebra.center (ZMod 2) CharTwoTwelveAlg :=
        Submodule.sum_mem _ fun j _ ↦ hz j
      exact (charTwoTwelve_mem_center_iff _).mp hmem i
    have hzxi : (∑ j : Fin 7, zx j).coords (idxGen i) = 0 := by
      have hmem : (∑ j : Fin 7, zx j) ∈ LieAlgebra.center (ZMod 2) CharTwoTwelveAlg :=
        Submodule.sum_mem _ fun j _ ↦ hzx j
      exact (charTwoTwelve_mem_center_iff _).mp hmem i
    have hsum_β :
        (∑ j : Fin 7, β j • charTwoTwelveBasis (idxGen j)).coords (idxGen i) = β i := by
      fin_cases i <;> simp [Fin.sum_univ_succ, charTwoTwelveBasis, idxGen]
    have hsum_α :
        (∑ j : Fin 7, α • charTwoTwelveBasis (idxGen j)).coords (idxGen i) = α := by
      fin_cases i <;> simp [Fin.sum_univ_succ, charTwoTwelveBasis, idxGen]
    simp only [add_charTwo_coords, hzi, hzxi, add_zero, hsum_β, hsum_α] at hc
    exact hc
  refine hnot ⟨charTwoTwelveBuildDeriv α z hz, ?_⟩
  ext x
  conv_rhs => rw [charTwoTwelve_eq_sum_basis x]
  simp only [map_add, map_sum, LinearMap.map_smul, hΔ_cent, smul_zero, Finset.sum_const_zero,
    add_zero, hΔ_gen, hβ_eq]
  rfl

end CharTwoCounterexample

/-! ### 5. Proper local automorphisms of `2`-step nilpotent Lie algebras -/

section ProperLocalAutomorphisms

/-- Every `2`-step nilpotent Lie algebra `L` (`LieAlgebra.nilindex K L = 3`) over a field `K`
admitting a unit `ε : Kˣ` with `ε ^ 2 ≠ 1` admits a proper local Lie automorphism. -/
theorem exists_isProperLocalAutomorphism_of_nilindex_eq_three
    {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L]
    (hε : ∃ ε : Kˣ, ε ^ 2 ≠ 1) (hp : LieAlgebra.nilindex K L = 3) :
    ∃ Φ : L →ₗ[K] L, LieEquiv.IsProperLocalAutomorphism Φ := by
  obtain ⟨ε, hε2⟩ := hε
  have hε2_val : (ε : K) ^ 2 ≠ 1 := by
    intro h
    apply hε2
    ext
    exact h
  obtain ⟨hlcs2, hlcs1_ne⟩ := LieAlgebra.nilindex_eq_three_iff.mp hp
  let W := (LieModule.lowerCentralSeries K L L 1).toSubmodule
  obtain ⟨V, hV⟩ := Submodule.exists_isCompl W
  let hV' : IsCompl V W := hV.symm
  let e := V.prodEquivOfIsCompl W hV'
  let Φ : L →ₗ[K] L :=
    e.toLinearMap ∘ₗ
      LinearMap.prodMap LinearMap.id (((ε : K) ^ 2) • LinearMap.id) ∘ₗ e.symm.toLinearMap
  have hΦ_left : ∀ {v : L}, v ∈ V → Φ v = v := by
    intro v hv
    dsimp only [Φ, e, LinearMap.comp_apply, LinearEquiv.coe_coe]
    change (V.prodEquivOfIsCompl W hV')
      (LinearMap.prodMap LinearMap.id (((ε : K) ^ 2) • LinearMap.id)
        ((V.prodEquivOfIsCompl W hV').symm (⟨v, hv⟩ : V))) = v
    rw [Submodule.prodEquivOfIsCompl_symm_apply_left, LinearMap.prodMap_apply,
      Submodule.coe_prodEquivOfIsCompl']
    simp
  have hΦ_right : ∀ {w : L}, w ∈ LieModule.lowerCentralSeries K L L 1 →
      Φ w = ((ε : K) ^ 2) • w := by
    intro w hw
    have hw' : w ∈ W := hw
    dsimp only [Φ, e, LinearMap.comp_apply, LinearEquiv.coe_coe]
    change (V.prodEquivOfIsCompl W hV')
      (LinearMap.prodMap LinearMap.id (((ε : K) ^ 2) • LinearMap.id)
        ((V.prodEquivOfIsCompl W hV').symm (⟨w, hw'⟩ : W))) = ((ε : K) ^ 2) • w
    rw [Submodule.prodEquivOfIsCompl_symm_apply_right, LinearMap.prodMap_apply,
      Submodule.coe_prodEquivOfIsCompl']
    simp
  refine ⟨Φ, LieEquiv.isProperLocalAutomorphism_iff.mpr
    ⟨LieEquiv.isLocalAutomorphism_iff.mpr fun x ↦ ?_, ?_⟩⟩
  · obtain ⟨v, hv, w, hw, rfl⟩ := exists_decomp_of_isCompl hV' x
    have hΦx : Φ (v + w) = v + ((ε : K) ^ 2) • w := by
      rw [map_add, hΦ_left hv, hΦ_right hw]
    by_cases hv0 : v = 0
    · refine ⟨LieAlgebra.twoStepGradingAut ε V hV' hlcs2, ?_⟩
      rw [hΦx, hv0, zero_add, zero_add,
        LieAlgebra.twoStepGradingAut_apply_of_mem_lowerCentralSeries ε hV' hlcs2 hw]
    · obtain ⟨f, hfv, hfW⟩ := exists_dual_eq_one_of_mem_compl hV' hv hv0
      let z : L := ((ε : K) ^ 2 - 1) • w
      have hz_lcs1 : z ∈ LieModule.lowerCentralSeries K L L 1 :=
        (LieModule.lowerCentralSeries K L L 1).smul_mem _ hw
      have hz : z ∈ LieAlgebra.center K L :=
        LieModule.lowerCentralSeries_le_center_of_succ_eq_bot hlcs2 hz_lcs1
      have hfz : f z = 0 := hfW z hz_lcs1
      refine ⟨LieEquiv.rankOneShear f z hfW hz hfz, ?_⟩
      rw [hΦx, LieEquiv.rankOneShear_apply, map_add, hfv, hfW w hw, add_zero, one_smul]
      dsimp only [z]
      rw [sub_smul, one_smul, add_assoc, add_sub_cancel]
  · rintro ⟨φ, hφ⟩
    obtain ⟨v₁, hv₁, v₂, hv₂, hbr⟩ := exists_compl_bracket_ne_zero hV' hlcs2 hlcs1_ne
    have hbr_mem : ⁅v₁, v₂⁆ ∈ LieModule.lowerCentralSeries K L L 1 := by
      rw [LieModule.lowerCentralSeries_succ]
      exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top v₁) (LieSubmodule.mem_top v₂)
    have hφv₁ : φ v₁ = v₁ := by
      have h := LinearMap.congr_fun hφ v₁
      simpa [hΦ_left hv₁] using h
    have hφv₂ : φ v₂ = v₂ := by
      have h := LinearMap.congr_fun hφ v₂
      simpa [hΦ_left hv₂] using h
    have hφbr : φ ⁅v₁, v₂⁆ = ((ε : K) ^ 2) • ⁅v₁, v₂⁆ := by
      have h := LinearMap.congr_fun hφ ⁅v₁, v₂⁆
      simpa [hΦ_right hbr_mem] using h
    have hlie := φ.map_lie v₁ v₂
    rw [hφbr, hφv₁, hφv₂] at hlie
    have hsub : ((ε : K) ^ 2 - 1) • (⁅v₁, v₂⁆ : L) = 0 := by
      rw [sub_smul, one_smul, hlie, sub_self]
    rcases smul_eq_zero.mp hsub with hε0 | hbr0
    · exact hε2_val (sub_eq_zero.mp hε0)
    · exact hbr hbr0

/-- Every `2`-step nilpotent Lie algebra `L` (`LieAlgebra.nilindex K L = 3`) over a field `K` of
characteristic zero admits a proper local Lie automorphism. -/
theorem exists_isProperLocalAutomorphism_of_nilindex_eq_three_charZero
    {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L] [CharZero K]
    (hp : LieAlgebra.nilindex K L = 3) :
    ∃ Φ : L →ₗ[K] L, LieEquiv.IsProperLocalAutomorphism Φ := by
  refine exists_isProperLocalAutomorphism_of_nilindex_eq_three ?_ hp
  refine ⟨Units.mk0 (2 : K) two_ne_zero, ?_⟩
  intro h
  have hval := congrArg Units.val h
  simp only [Units.val_pow_eq_pow_val, Units.val_mk0, Units.val_one] at hval
  exact three_ne_zero (by linear_combination hval : (3 : K) = 0)

end ProperLocalAutomorphisms

end Papers.arxiv_2405_04209
