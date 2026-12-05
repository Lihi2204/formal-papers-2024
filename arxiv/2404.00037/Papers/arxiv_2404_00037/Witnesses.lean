module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Samuel Ssekajja,
"On the structure vector field in lightlike hypersurfaces",
arXiv:2404.00037 (v1), https://arxiv.org/abs/2404.00037v1.
Original paper copyright (c) 2024 Samuel Ssekajja, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(Section 5; see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2404_00037.ProperInascreen

import Mathlib.Algebra.Module.Pi
import Mathlib.Tactic.FinCases

/-!
# Concrete Hypersurface Witnesses and Statement-Discrepancy Counterexamples

This module constructs explicit smooth lightlike hypersurface witnesses inside the canonical flat
indefinite almost contact metric models `flatPseudoAlmostContact p q` (`Fin 5 → ℝ` of signature
`(3, 2)` and `Fin 7 → ℝ` of signature `(3, 4)`), verifying joint satisfiability of every main
theorem in `arXiv:2404.00037v1` and exhibiting compiling counterexamples to the auxiliary
`2 a b ≠ 1` and arbitrary-screen claims recorded in `README.md#formalization-notes` (see also
`DisconnectedWitness.lean` for the disconnected `φ`-invariant `D'` counterexample).

## Main declarations

* **General null-pair hyperplane family (`Papers.arxiv_2404_00037`)**:
  `nullHyperplane`, `nullScreen`, `nullPairHypersurface`, `nullPairHypersurface_normalSubspace`,
  `nullPairHypersurface_transversalVec`, `nullPairHypersurface_isScreenPhiAdapted_iff`,
  `nullPairHypersurface_reebAB`, `nullPairHypersurface_reebScreenVec`.
* **Non-vacuity witnesses (`Papers.arxiv_2404_00037`)**:
  `properInascreenHypersurface5D`, `isProperInascreen_properInascreenHypersurface5D`,
  `properInascreen5D_section_four_witness`, `ascreenHypersurface5D`,
  `isAscreen_ascreenHypersurface5D`.
* **Source-discrepancy counterexamples (`Papers.arxiv_2404_00037`)**:
  `tangentialNonAlignedHypersurface5D`, `isTangential_tangentialNonAlignedHypersurface5D`,
  `isInascreen_tangentialNonAlignedHypersurface5D`,
  `reebNormalVec_ne_zero_tangentialNonAlignedHypersurface5D`,
  `properInascreenTwoABEqOneHypersurface7D`,
  `isProperInascreen_properInascreenTwoABEqOneHypersurface7D`,
  `two_mul_reebAB_eq_one_properInascreenTwoABEqOneHypersurface7D`,
  `reebScreenVec_ne_zero_and_null_properInascreenTwoABEqOneHypersurface7D`,
  `not_disjoint_phiRadTransSubspace_dPrimeSubspace_twoABEqOne`,
  `not_nondegenerate_restrict_dPrimeSubspace_twoABEqOne`.

## Source correspondence

* Anti-vacuity witness for Sections 3--4 of `arXiv:2404.00037v1`:
  `properInascreenHypersurface5D`, `properInascreen5D_section_four_witness`,
  `ascreenHypersurface5D`.
* Discrepancy counterexamples for `README.md#formalization-notes`:
  - `main.tex:126` & `main.tex:249` (arbitrary screen on a tangential hypersurface need not yield
    `a = 0` or `ζ ∈ S(TM)`): `tangentialNonAlignedHypersurface5D`.
  - `main.tex:210-211` (`\ref{c8}` Case `(1)`, claiming `2 a b = 1 ⇒ W' = 0` via nondegeneracy of
    `D'`), `(\ref{p13})`, and `main.tex:285` (`\ref{c17}(2)` proof step `2 a b ≠ 1`):
    `properInascreenTwoABEqOneHypersurface7D`.

## Formalization Notes

* All counterexamples live on genuine smooth `LightlikeHypersurface` immersions into
  `flatPseudoAlmostContact 1 1` and `flatPseudoAlmostContact 1 2` and satisfy all standing
  hypotheses of `arXiv:2404.00037v1`.
-/

public section

noncomputable section

open Bundle ContactGeometry FiberBundle Filter Function Manifold Module PseudoRiemannian
  Topology
open scoped ContDiff Manifold

namespace Papers.arxiv_2404_00037

/-! ### 1. Linear Null-Pair Hyperplane Constructor on Flat Models -/

private lemma flatPseudoAlmostContact_metric_eq_zero (p q : ℕ)
    (x : Fin (2 * q + 2 * p + 1) → ℝ) :
    (((flatPseudoAlmostContact p q).metric x).toBilinForm :
        LinearMap.BilinForm ℝ (Fin (2 * q + 2 * p + 1) → ℝ)) =
      ((flatPseudoAlmostContact p q).metric
        (0 : Fin (2 * q + 2 * p + 1) → ℝ)).toBilinForm := by
  ext u v
  let u' : TangentSpace 𝓘(ℝ, Fin (2 * q + 2 * p + 1) → ℝ) x := u
  let v' : TangentSpace 𝓘(ℝ, Fin (2 * q + 2 * p + 1) → ℝ) x := v
  let u₀ : TangentSpace 𝓘(ℝ, Fin (2 * q + 2 * p + 1) → ℝ)
      (0 : Fin (2 * q + 2 * p + 1) → ℝ) := u
  let v₀ : TangentSpace 𝓘(ℝ, Fin (2 * q + 2 * p + 1) → ℝ)
      (0 : Fin (2 * q + 2 * p + 1) → ℝ) := v
  exact (flatPseudoAlmostContact_metric_apply p q x u' v').trans
    (flatPseudoAlmostContact_metric_apply p q (0 : Fin (2 * q + 2 * p + 1) → ℝ) u₀ v₀).symm

/-- The hyperplane `(ξ₀)^⊥` inside `Fin (2 * q + 2 * p + 1) → ℝ` with respect to the flat metric
`flatPseudoAlmostContact p q`. -/
def nullHyperplane (p q : ℕ) (ξ₀ : Fin (2 * q + 2 * p + 1) → ℝ) :
    Submodule ℝ (Fin (2 * q + 2 * p + 1) → ℝ) :=
  LinearMap.ker
    (((flatPseudoAlmostContact p q).metric (0 : Fin (2 * q + 2 * p + 1) → ℝ)).toBilinForm ξ₀)

/-- Explicit unfolding of `nullHyperplane`. -/
theorem nullHyperplane_def (p q : ℕ) (ξ₀ : Fin (2 * q + 2 * p + 1) → ℝ) :
    nullHyperplane p q ξ₀ =
      LinearMap.ker
        (((flatPseudoAlmostContact p q).metric (0 : Fin (2 * q + 2 * p + 1) → ℝ)).toBilinForm
          ξ₀) := by
  rfl

@[simp, grind =]
theorem mem_nullHyperplane_iff (p q : ℕ) (ξ₀ u : Fin (2 * q + 2 * p + 1) → ℝ) :
    u ∈ nullHyperplane p q ξ₀ ↔
      (flatPseudoAlmostContact p q).metric (0 : Fin (2 * q + 2 * p + 1) → ℝ) ξ₀ u = 0 :=
  Iff.rfl

/-- The canonical ambient screen subspace `(ξ₀)^⊥ ∩ (N₀)^⊥` inside `nullHyperplane p q ξ₀`. -/
def nullScreenAmbient (p q : ℕ) (ξ₀ N₀ : Fin (2 * q + 2 * p + 1) → ℝ) :
    Submodule ℝ (Fin (2 * q + 2 * p + 1) → ℝ) :=
  nullHyperplane p q ξ₀ ⊓
    LinearMap.ker
      (((flatPseudoAlmostContact p q).metric (0 : Fin (2 * q + 2 * p + 1) → ℝ)).toBilinForm N₀)

/-- Explicit unfolding of `nullScreenAmbient`. -/
theorem nullScreenAmbient_def (p q : ℕ) (ξ₀ N₀ : Fin (2 * q + 2 * p + 1) → ℝ) :
    nullScreenAmbient p q ξ₀ N₀ =
      nullHyperplane p q ξ₀ ⊓
        LinearMap.ker
          (((flatPseudoAlmostContact p q).metric (0 : Fin (2 * q + 2 * p + 1) → ℝ)).toBilinForm
            N₀) := by
  rfl

@[simp, grind =]
theorem mem_nullScreenAmbient_iff (p q : ℕ) (ξ₀ N₀ u : Fin (2 * q + 2 * p + 1) → ℝ) :
    u ∈ nullScreenAmbient p q ξ₀ N₀ ↔
      (flatPseudoAlmostContact p q).metric (0 : Fin (2 * q + 2 * p + 1) → ℝ) ξ₀ u = 0 ∧
        (flatPseudoAlmostContact p q).metric (0 : Fin (2 * q + 2 * p + 1) → ℝ) N₀ u = 0 :=
  Iff.rfl

/-- The intrinsic screen subspace of `nullHyperplane p q ξ₀` corresponding to `N₀`. -/
def nullScreen (p q : ℕ) (ξ₀ N₀ : Fin (2 * q + 2 * p + 1) → ℝ) :
    Submodule ℝ (nullHyperplane p q ξ₀) :=
  (nullScreenAmbient p q ξ₀ N₀).comap (nullHyperplane p q ξ₀).subtype

/-- Explicit unfolding of `nullScreen`. -/
theorem nullScreen_def (p q : ℕ) (ξ₀ N₀ : Fin (2 * q + 2 * p + 1) → ℝ) :
    nullScreen p q ξ₀ N₀ =
      (nullScreenAmbient p q ξ₀ N₀).comap (nullHyperplane p q ξ₀).subtype := by
  rfl

private theorem map_nullScreen (p q : ℕ) (ξ₀ N₀ : Fin (2 * q + 2 * p + 1) → ℝ) :
    (nullScreen p q ξ₀ N₀).map (nullHyperplane p q ξ₀).subtype = nullScreenAmbient p q ξ₀ N₀ :=
  Submodule.map_comap_eq_self ((nullHyperplane p q ξ₀).range_subtype.symm ▸ inf_le_left)

private theorem orthogonal_nullHyperplane_eq_span (p q : ℕ)
    {ξ₀ N₀ : Fin (2 * q + 2 * p + 1) → ℝ}
    (_hξξ : (flatPseudoAlmostContact p q).metric (0 : Fin (2 * q + 2 * p + 1) → ℝ) ξ₀ ξ₀ = 0)
    (hξN : (flatPseudoAlmostContact p q).metric (0 : Fin (2 * q + 2 * p + 1) → ℝ) ξ₀ N₀ = 1) :
    ((flatPseudoAlmostContact p q).metric
        (0 : Fin (2 * q + 2 * p + 1) → ℝ)).toBilinForm.orthogonal (nullHyperplane p q ξ₀) =
      ℝ ∙ ξ₀ := by
  let S := flatPseudoAlmostContact p q
  let B : LinearMap.BilinForm ℝ (Fin (2 * q + 2 * p + 1) → ℝ) :=
    (S.metric (0 : Fin (2 * q + 2 * p + 1) → ℝ)).toBilinForm
  have hSymm : B.IsSymm := S.metric.symm (0 : Fin (2 * q + 2 * p + 1) → ℝ)
  have hNd : B.Nondegenerate := S.metric.nondegenerate (0 : Fin (2 * q + 2 * p + 1) → ℝ)
  have hξ0 : ξ₀ ≠ 0 := fun h0 ↦ by
    have h1 : B ξ₀ N₀ = 1 := hξN
    rw [h0, map_zero, LinearMap.zero_apply] at h1
    exact zero_ne_one h1
  have hspan_le : ℝ ∙ ξ₀ ≤ B.orthogonal (nullHyperplane p q ξ₀) := by
    refine Submodule.span_le.mpr (Set.singleton_subset_iff.mpr ?_)
    rw [SetLike.mem_coe, LinearMap.BilinForm.mem_orthogonal_iff]
    intro w hw
    rw [hSymm.eq]
    exact (mem_nullHyperplane_iff p q ξ₀ w).mp hw
  have hrange : LinearMap.range (B ξ₀) = ⊤ := by
    rw [Submodule.eq_top_iff']
    intro r
    refine ⟨r • N₀, ?_⟩
    simp only [map_smul, smul_eq_mul]
    rw [show B ξ₀ N₀ = 1 from hξN, mul_one]
  have hrank : Module.finrank ℝ (nullHyperplane p q ξ₀) + 1 =
      Module.finrank ℝ (Fin (2 * q + 2 * p + 1) → ℝ) := by
    have hker := LinearMap.finrank_range_add_finrank_ker (B ξ₀)
    rw [hrange, finrank_top, Module.finrank_self] at hker
    change 1 + Module.finrank ℝ (nullHyperplane p q ξ₀) = _ at hker
    omega
  have hdim_orth : Module.finrank ℝ (B.orthogonal (nullHyperplane p q ξ₀)) = 1 := by
    have ho := B.finrank_orthogonal hNd (nullHyperplane p q ξ₀)
    omega
  refine (Submodule.eq_of_le_of_finrank_eq hspan_le ?_).symm
  rw [finrank_span_singleton hξ0, hdim_orth]

private theorem isScreenSubspace_nullPair (p q : ℕ)
    {ξ₀ N₀ : Fin (2 * q + 2 * p + 1) → ℝ}
    (hξξ : (flatPseudoAlmostContact p q).metric (0 : Fin (2 * q + 2 * p + 1) → ℝ) ξ₀ ξ₀ = 0)
    (_ : (flatPseudoAlmostContact p q).metric (0 : Fin (2 * q + 2 * p + 1) → ℝ) N₀ N₀ = 0)
    (hξN : (flatPseudoAlmostContact p q).metric (0 : Fin (2 * q + 2 * p + 1) → ℝ) ξ₀ N₀ = 1)
    (y : nullHyperplane p q ξ₀) :
    ((flatPseudoAlmostContact p q).metric
        (y : Fin (2 * q + 2 * p + 1) → ℝ)).toBilinForm.IsScreenSubspace
      (nullHyperplane p q ξ₀)
      ((nullScreen p q ξ₀ N₀).map (nullHyperplane p q ξ₀).subtype) := by
  let By : LinearMap.BilinForm ℝ (Fin (2 * q + 2 * p + 1) → ℝ) :=
    ((flatPseudoAlmostContact p q).metric (y : Fin (2 * q + 2 * p + 1) → ℝ)).toBilinForm
  let B0 : LinearMap.BilinForm ℝ (Fin (2 * q + 2 * p + 1) → ℝ) :=
    ((flatPseudoAlmostContact p q).metric (0 : Fin (2 * q + 2 * p + 1) → ℝ)).toBilinForm
  change By.IsScreenSubspace (nullHyperplane p q ξ₀)
    ((nullScreen p q ξ₀ N₀).map (nullHyperplane p q ξ₀).subtype)
  rw [show By = B0 from flatPseudoAlmostContact_metric_eq_zero p q (y : Fin _ → ℝ), map_nullScreen]
  let S := flatPseudoAlmostContact p q
  let H := nullHyperplane p q ξ₀
  let S_amb := nullScreenAmbient p q ξ₀ N₀
  have hSymm : B0.IsSymm := S.metric.symm (0 : Fin (2 * q + 2 * p + 1) → ℝ)
  have hNd : B0.Nondegenerate := S.metric.nondegenerate (0 : Fin (2 * q + 2 * p + 1) → ℝ)
  have horth : B0.orthogonal H = ℝ ∙ ξ₀ := orthogonal_nullHyperplane_eq_span p q hξξ hξN
  have hξH : ξ₀ ∈ H := (mem_nullHyperplane_iff p q ξ₀ ξ₀).mpr hξξ
  have hrange : LinearMap.range (B0 ξ₀) = ⊤ := by
    rw [Submodule.eq_top_iff']
    intro r
    refine ⟨r • N₀, ?_⟩
    simp only [map_smul, smul_eq_mul]
    rw [show B0 ξ₀ N₀ = 1 from hξN, mul_one]
  have hrank : Module.finrank ℝ H + 1 = Module.finrank ℝ (Fin (2 * q + 2 * p + 1) → ℝ) := by
    have hker := LinearMap.finrank_range_add_finrank_ker (B0 ξ₀)
    rw [hrange, finrank_top, Module.finrank_self] at hker
    change 1 + Module.finrank ℝ H = _ at hker
    omega
  have hH : B0.IsLightlikeHyperplane H := by
    rw [LinearMap.BilinForm.isLightlikeHyperplane_iff]
    refine ⟨hSymm, hNd, hrank, ?_⟩
    rw [horth, Submodule.span_le, Set.singleton_subset_iff]
    exact hξH
  rw [LinearMap.BilinForm.isScreenSubspace_iff]
  refine ⟨hH, inf_le_left, ?_, ?_⟩
  · rw [horth, Submodule.disjoint_def]
    intro u huS huO
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp huO
    have huN : B0 N₀ (c • ξ₀) = 0 := ((mem_nullScreenAmbient_iff p q ξ₀ N₀ (c • ξ₀)).mp huS).2
    have hNξ : B0 N₀ ξ₀ = 1 := (hSymm.eq N₀ ξ₀).trans hξN
    rw [map_smul, smul_eq_mul, hNξ, mul_one] at huN
    rw [huN, zero_smul]
  · apply le_antisymm
    · exact sup_le inf_le_left hH.orthogonal_le
    · intro u huH
      let c : ℝ := B0 N₀ u
      let s : Fin (2 * q + 2 * p + 1) → ℝ := u - c • ξ₀
      have hsH : B0 ξ₀ s = 0 := by
        dsimp only [s]
        rw [map_sub, map_smul, smul_eq_mul,
          show B0 ξ₀ u = 0 from (mem_nullHyperplane_iff p q ξ₀ u).mp huH,
          show B0 ξ₀ ξ₀ = 0 from hξξ, mul_zero, sub_zero]
      have hsN : B0 N₀ s = 0 := by
        dsimp only [s, c]
        rw [map_sub, map_smul, smul_eq_mul, (hSymm.eq N₀ ξ₀).trans hξN, mul_one, sub_self]
      have hs_mem : s ∈ S_amb := ⟨hsH, hsN⟩
      have hc_mem : c • ξ₀ ∈ B0.orthogonal H := by
        rw [horth]
        exact Submodule.smul_mem _ c (Submodule.mem_span_singleton_self _)
      have hsum : u = s + c • ξ₀ := by simp [s]
      rw [hsum]
      exact Submodule.add_mem_sup hs_mem hc_mem

/-- Canonical smooth `LightlikeHypersurface` defined by the null hyperplane `ξ₀^⊥` and screen
subspace `ξ₀^⊥ ∩ N₀^⊥` in `(Fin (2 * q + 2 * p + 1) → ℝ, flatPseudoAlmostContact p q)`. -/
def nullPairHypersurface (p q : ℕ) (ξ₀ N₀ : Fin (2 * q + 2 * p + 1) → ℝ)
    (hξξ : (flatPseudoAlmostContact p q).metric (0 : Fin (2 * q + 2 * p + 1) → ℝ) ξ₀ ξ₀ = 0)
    (hNN : (flatPseudoAlmostContact p q).metric (0 : Fin (2 * q + 2 * p + 1) → ℝ) N₀ N₀ = 0)
    (hξN : (flatPseudoAlmostContact p q).metric (0 : Fin (2 * q + 2 * p + 1) → ℝ) ξ₀ N₀ = 1) :
    LightlikeHypersurface 𝓘(ℝ, nullHyperplane p q ξ₀) 𝓘(ℝ, Fin (2 * q + 2 * p + 1) → ℝ)
      (flatPseudoAlmostContact p q).metric (nullHyperplane p q ξ₀) :=
  LightlikeHypersurface.ofHyperplane (flatPseudoAlmostContact p q).metric
    (nullHyperplane p q ξ₀) (nullScreen p q ξ₀ N₀) (isScreenSubspace_nullPair p q hξξ hNN hξN)

private lemma nullPairHypersurface_ξ_ne_zero (p q : ℕ) {ξ₀ N₀ : Fin (2 * q + 2 * p + 1) → ℝ}
    (hξN : (flatPseudoAlmostContact p q).metric (0 : Fin (2 * q + 2 * p + 1) → ℝ) ξ₀ N₀ = 1) :
    ξ₀ ≠ 0 := by
  intro h0
  have h1 := (flatPseudoAlmostContact_metric_apply p q
    (0 : Fin (2 * q + 2 * p + 1) → ℝ) ξ₀ N₀).symm.trans hξN
  rw [h0] at h1
  simp at h1

/-- Evaluation of the normal radical of `nullPairHypersurface`. -/
theorem nullPairHypersurface_normalSubspace (p q : ℕ) {ξ₀ N₀ : Fin (2 * q + 2 * p + 1) → ℝ}
    (hξξ : (flatPseudoAlmostContact p q).metric (0 : Fin (2 * q + 2 * p + 1) → ℝ) ξ₀ ξ₀ = 0)
    (hNN : (flatPseudoAlmostContact p q).metric (0 : Fin (2 * q + 2 * p + 1) → ℝ) N₀ N₀ = 0)
    (hξN : (flatPseudoAlmostContact p q).metric (0 : Fin (2 * q + 2 * p + 1) → ℝ) ξ₀ N₀ = 1)
    (y : nullHyperplane p q ξ₀) :
    (nullPairHypersurface p q ξ₀ N₀ hξξ hNN hξN).normalSubspace y =
      (ℝ ∙ (ξ₀ : TangentSpace 𝓘(ℝ, Fin (2 * q + 2 * p + 1) → ℝ)
        ((nullPairHypersurface p q ξ₀ N₀ hξξ hNN hξN).immersion y))) := by
  rw [nullPairHypersurface, LightlikeHypersurface.ofHyperplane_normalSubspace,
    LightlikeHypersurface.ofHyperplane_immersion]
  let By : LinearMap.BilinForm ℝ (Fin (2 * q + 2 * p + 1) → ℝ) :=
    ((flatPseudoAlmostContact p q).metric (y : Fin (2 * q + 2 * p + 1) → ℝ)).toBilinForm
  change By.orthogonal (nullHyperplane p q ξ₀) =
    (ℝ ∙ ξ₀ : Submodule ℝ (Fin (2 * q + 2 * p + 1) → ℝ))
  rw [show By = ((flatPseudoAlmostContact p q).metric
      (0 : Fin (2 * q + 2 * p + 1) → ℝ)).toBilinForm from
    flatPseudoAlmostContact_metric_eq_zero p q (y : Fin (2 * q + 2 * p + 1) → ℝ)]
  exact orthogonal_nullHyperplane_eq_span p q hξξ hξN

/-- Explicit evaluation of `transversalVec` of `nullPairHypersurface` at `ξ₀`. -/
theorem nullPairHypersurface_transversalVec (p q : ℕ) {ξ₀ N₀ : Fin (2 * q + 2 * p + 1) → ℝ}
    (hξξ : (flatPseudoAlmostContact p q).metric (0 : Fin (2 * q + 2 * p + 1) → ℝ) ξ₀ ξ₀ = 0)
    (hNN : (flatPseudoAlmostContact p q).metric (0 : Fin (2 * q + 2 * p + 1) → ℝ) N₀ N₀ = 0)
    (hξN : (flatPseudoAlmostContact p q).metric (0 : Fin (2 * q + 2 * p + 1) → ℝ) ξ₀ N₀ = 1)
    (y : nullHyperplane p q ξ₀) :
    (nullPairHypersurface p q ξ₀ N₀ hξξ hNN hξN).transversalVec y ξ₀ = N₀ := by
  let L := nullPairHypersurface p q ξ₀ N₀ hξξ hNN hξN
  change L.transversalVec y ξ₀ = N₀
  refine (L.transversalVec_def y ξ₀).trans (Eq.symm ?_)
  refine (L.isScreenSubspace y).eq_lightlikeTransversalVec_of_spec ?_
      (nullPairHypersurface_ξ_ne_zero p q hξN) ?_ ?_ ?_
  · have hnorm : (L.normalSubspace y : Submodule ℝ (Fin (2 * q + 2 * p + 1) → ℝ)) = ℝ ∙ ξ₀ :=
      nullPairHypersurface_normalSubspace p q hξξ hNN hξN y
    have hmem : ξ₀ ∈ (L.normalSubspace y : Submodule ℝ (Fin (2 * q + 2 * p + 1) → ℝ)) := by
      rw [hnorm]
      exact Submodule.mem_span_singleton_self ξ₀
    exact (L.normalSubspace_def y) ▸ hmem
  · have h1 : (flatPseudoAlmostContact p q).metric (L.immersion y) ξ₀ N₀ =
        (flatPseudoAlmostContact p q).metric (0 : Fin (2 * q + 2 * p + 1) → ℝ) ξ₀ N₀ :=
      congrArg (fun B : LinearMap.BilinForm ℝ (Fin (2 * q + 2 * p + 1) → ℝ) ↦ B ξ₀ N₀)
        (flatPseudoAlmostContact_metric_eq_zero p q (L.immersion y))
    exact h1.trans hξN
  · have h2 : (flatPseudoAlmostContact p q).metric (L.immersion y) N₀ N₀ =
        (flatPseudoAlmostContact p q).metric (0 : Fin (2 * q + 2 * p + 1) → ℝ) N₀ N₀ :=
      congrArg (fun B : LinearMap.BilinForm ℝ (Fin (2 * q + 2 * p + 1) → ℝ) ↦ B N₀ N₀)
        (flatPseudoAlmostContact_metric_eq_zero p q (L.immersion y))
    exact h2.trans hNN
  · intro z hz
    rw [show L = nullPairHypersurface p q ξ₀ N₀ hξξ hNN hξN from rfl, nullPairHypersurface,
      LightlikeHypersurface.ofHyperplane_ambientScreenSubspace] at hz
    have hz0 : (z : Fin (2 * q + 2 * p + 1) → ℝ) ∈
        (nullScreen p q ξ₀ N₀).map (nullHyperplane p q ξ₀).subtype := hz
    rw [map_nullScreen] at hz0
    have hzn := ((mem_nullScreenAmbient_iff p q ξ₀ N₀ (z : Fin _ → ℝ)).mp hz0).2
    have h3 : (flatPseudoAlmostContact p q).metric (L.immersion y) N₀ z =
        (flatPseudoAlmostContact p q).metric (0 : Fin (2 * q + 2 * p + 1) → ℝ) N₀
          (z : Fin (2 * q + 2 * p + 1) → ℝ) :=
      congrArg
        (fun B : LinearMap.BilinForm ℝ (Fin (2 * q + 2 * p + 1) → ℝ) ↦ B N₀ (z : Fin _ → ℝ))
        (flatPseudoAlmostContact_metric_eq_zero p q (L.immersion y))
    exact h3.trans hzn

/-- Criterion for `IsScreenPhiAdapted` on `nullPairHypersurface`: `g(N₀, φ ξ₀) = 0`. -/
theorem nullPairHypersurface_isScreenPhiAdapted_iff (p q : ℕ) {ξ₀ N₀ : Fin (2 * q + 2 * p + 1) → ℝ}
    (hξξ : (flatPseudoAlmostContact p q).metric (0 : Fin (2 * q + 2 * p + 1) → ℝ) ξ₀ ξ₀ = 0)
    (hNN : (flatPseudoAlmostContact p q).metric (0 : Fin (2 * q + 2 * p + 1) → ℝ) N₀ N₀ = 0)
    (hξN : (flatPseudoAlmostContact p q).metric (0 : Fin (2 * q + 2 * p + 1) → ℝ) ξ₀ N₀ = 1) :
    IsScreenPhiAdapted (flatPseudoAlmostContact p q)
        (nullPairHypersurface p q ξ₀ N₀ hξξ hNN hξN) ↔
      (flatPseudoAlmostContact p q).metric (0 : Fin (2 * q + 2 * p + 1) → ℝ) N₀
        ((flatPseudoAlmostContact p q).φ (0 : Fin (2 * q + 2 * p + 1) → ℝ) ξ₀) = 0 := by
  let S := flatPseudoAlmostContact p q
  let L := nullPairHypersurface p q ξ₀ N₀ hξξ hNN hξN
  rw [isScreenPhiAdapted_iff]
  constructor
  · intro hφ
    have hnorm0 : (L.normalSubspace 0 : Submodule ℝ (Fin (2 * q + 2 * p + 1) → ℝ)) = ℝ ∙ ξ₀ :=
      nullPairHypersurface_normalSubspace p q hξξ hNN hξN 0
    have hξ0_mem : (ξ₀ : TangentSpace 𝓘(ℝ, Fin (2 * q + 2 * p + 1) → ℝ) (L.immersion 0)) ∈
        L.normalSubspace 0 := by
      rw [hnorm0]
      exact Submodule.mem_span_singleton_self ξ₀
    have hmem : S.φ (L.immersion 0) ξ₀ ∈ L.ambientScreenSubspace 0 :=
      hφ 0 (Submodule.mem_map_of_mem hξ0_mem)
    rw [show L = nullPairHypersurface p q ξ₀ N₀ hξξ hNN hξN from rfl, nullPairHypersurface,
      LightlikeHypersurface.ofHyperplane_ambientScreenSubspace] at hmem
    have hmem0 : (S.φ (L.immersion 0) ξ₀ : Fin (2 * q + 2 * p + 1) → ℝ) ∈
        (nullScreen p q ξ₀ N₀).map (nullHyperplane p q ξ₀).subtype := hmem
    rw [map_nullScreen] at hmem0
    have hNφ := ((mem_nullScreenAmbient_iff p q ξ₀ N₀ _).mp hmem0).2
    have hφ_eq : (S.φ (L.immersion 0) ξ₀ : Fin (2 * q + 2 * p + 1) → ℝ) =
        (S.φ (0 : Fin (2 * q + 2 * p + 1) → ℝ) ξ₀ : Fin (2 * q + 2 * p + 1) → ℝ) := by
      funext i
      exact (flatPseudoAlmostContact_φ_apply p q (L.immersion 0) ξ₀ i).trans
        (flatPseudoAlmostContact_φ_apply p q (0 : Fin (2 * q + 2 * p + 1) → ℝ) ξ₀ i).symm
    rw [hφ_eq] at hNφ
    exact hNφ
  · intro hNφ y w hw
    obtain ⟨v, hv, rfl⟩ := Submodule.mem_map.mp hw
    have hnorm : (L.normalSubspace y : Submodule ℝ (Fin (2 * q + 2 * p + 1) → ℝ)) = ℝ ∙ ξ₀ :=
      nullPairHypersurface_normalSubspace p q hξξ hNN hξN y
    have hv' : (v : Fin (2 * q + 2 * p + 1) → ℝ) ∈
        (ℝ ∙ ξ₀ : Submodule ℝ (Fin (2 * q + 2 * p + 1) → ℝ)) := hnorm ▸ hv
    obtain ⟨c, hc⟩ :=
      (Submodule.mem_span_singleton (R := ℝ) (M := Fin (2 * q + 2 * p + 1) → ℝ)).mp hv'
    have hv_eq : v = c • (ξ₀ : TangentSpace 𝓘(ℝ, Fin (2 * q + 2 * p + 1) → ℝ)
        (L.immersion y)) := hc.symm
    have hφv : (S.φ (L.immersion y) v : Fin (2 * q + 2 * p + 1) → ℝ) =
        c • (S.φ (L.immersion y) ξ₀ : Fin (2 * q + 2 * p + 1) → ℝ) := by
      have hmap := (S.φ (L.immersion y)).map_smul c
        (ξ₀ : TangentSpace 𝓘(ℝ, Fin (2 * q + 2 * p + 1) → ℝ) (L.immersion y))
      change (S.φ (L.immersion y) v : Fin (2 * q + 2 * p + 1) → ℝ) =
        ((c • (S.φ (L.immersion y))
          (ξ₀ : TangentSpace 𝓘(ℝ, Fin (2 * q + 2 * p + 1) → ℝ) (L.immersion y)) :
            TangentSpace 𝓘(ℝ, Fin (2 * q + 2 * p + 1) → ℝ) (L.immersion y)) :
          Fin (2 * q + 2 * p + 1) → ℝ)
      rw [← hmap]
      exact congrArg (fun z : Fin (2 * q + 2 * p + 1) → ℝ ↦
        (S.φ (L.immersion y) (z : TangentSpace 𝓘(ℝ, Fin (2 * q + 2 * p + 1) → ℝ)
          (L.immersion y)) : Fin (2 * q + 2 * p + 1) → ℝ)) hc.symm
    rw [hφv]
    refine (L.ambientScreenSubspace y).smul_mem c ?_
    rw [show L = nullPairHypersurface p q ξ₀ N₀ hξξ hNN hξN from rfl, nullPairHypersurface,
      LightlikeHypersurface.ofHyperplane_ambientScreenSubspace]
    change (S.φ (L.immersion y) ξ₀ : Fin (2 * q + 2 * p + 1) → ℝ) ∈
      (nullScreen p q ξ₀ N₀).map (nullHyperplane p q ξ₀).subtype
    rw [map_nullScreen]
    have hφ_eq : (S.φ (L.immersion y) ξ₀ : Fin (2 * q + 2 * p + 1) → ℝ) =
        (S.φ (0 : Fin (2 * q + 2 * p + 1) → ℝ) ξ₀ : Fin (2 * q + 2 * p + 1) → ℝ) := by
      funext i
      exact (flatPseudoAlmostContact_φ_apply p q (L.immersion y) ξ₀ i).trans
        (flatPseudoAlmostContact_φ_apply p q (0 : Fin (2 * q + 2 * p + 1) → ℝ) ξ₀ i).symm
    have h1 : S.metric (0 : Fin (2 * q + 2 * p + 1) → ℝ) ξ₀
        (S.φ (L.immersion y) ξ₀ : Fin (2 * q + 2 * p + 1) → ℝ) = 0 := by
      rw [hφ_eq]
      exact S.metric_self_φ (0 : Fin (2 * q + 2 * p + 1) → ℝ) ξ₀
    have h2 : S.metric (0 : Fin (2 * q + 2 * p + 1) → ℝ) N₀
        (S.φ (L.immersion y) ξ₀ : Fin (2 * q + 2 * p + 1) → ℝ) = 0 := by
      rw [hφ_eq]
      exact hNφ
    exact ⟨h1, h2⟩

/-- Evaluation of `reebAB` on `nullPairHypersurface`. -/
theorem nullPairHypersurface_reebAB (p q : ℕ) {ξ₀ N₀ : Fin (2 * q + 2 * p + 1) → ℝ}
    (hξξ : (flatPseudoAlmostContact p q).metric (0 : Fin (2 * q + 2 * p + 1) → ℝ) ξ₀ ξ₀ = 0)
    (hNN : (flatPseudoAlmostContact p q).metric (0 : Fin (2 * q + 2 * p + 1) → ℝ) N₀ N₀ = 0)
    (hξN : (flatPseudoAlmostContact p q).metric (0 : Fin (2 * q + 2 * p + 1) → ℝ) ξ₀ N₀ = 1)
    (y : nullHyperplane p q ξ₀) :
    reebAB (flatPseudoAlmostContact p q) (nullPairHypersurface p q ξ₀ N₀ hξξ hNN hξN) y =
      N₀ (Fin.last (2 * q + 2 * p)) * ξ₀ (Fin.last (2 * q + 2 * p)) := by
  let L := nullPairHypersurface p q ξ₀ N₀ hξξ hNN hξN
  have hnorm : (L.normalSubspace y : Submodule ℝ (Fin (2 * q + 2 * p + 1) → ℝ)) = ℝ ∙ ξ₀ :=
    nullPairHypersurface_normalSubspace p q hξξ hNN hξN y
  have hξ_mem : (ξ₀ : TangentSpace 𝓘(ℝ, Fin (2 * q + 2 * p + 1) → ℝ) (L.immersion y)) ∈
      L.normalSubspace y := by
    rw [hnorm]
    exact Submodule.mem_span_singleton_self ξ₀
  rw [reebAB_eq_mul (flatPseudoAlmostContact p q) L y hξ_mem
      (nullPairHypersurface_ξ_ne_zero p q hξN),
    nullPairHypersurface_transversalVec]
  exact congrArg₂ (· * ·)
    (flatPseudoAlmostContact_η_apply p q (L.immersion y) _)
    (flatPseudoAlmostContact_η_apply p q (L.immersion y) _)

/-- Coordinate evaluation of `reebScreenVec` on `nullPairHypersurface`. -/
theorem nullPairHypersurface_reebScreenVec (p q : ℕ) {ξ₀ N₀ : Fin (2 * q + 2 * p + 1) → ℝ}
    (hξξ : (flatPseudoAlmostContact p q).metric (0 : Fin (2 * q + 2 * p + 1) → ℝ) ξ₀ ξ₀ = 0)
    (hNN : (flatPseudoAlmostContact p q).metric (0 : Fin (2 * q + 2 * p + 1) → ℝ) N₀ N₀ = 0)
    (hξN : (flatPseudoAlmostContact p q).metric (0 : Fin (2 * q + 2 * p + 1) → ℝ) ξ₀ N₀ = 1)
    (y : nullHyperplane p q ξ₀) :
    (reebScreenVec (flatPseudoAlmostContact p q)
        (nullPairHypersurface p q ξ₀ N₀ hξξ hNN hξN) y : Fin (2 * q + 2 * p + 1) → ℝ) =
      Pi.single (M := fun _ ↦ ℝ) (Fin.last (2 * q + 2 * p)) 1 -
        N₀ (Fin.last (2 * q + 2 * p)) • ξ₀ - ξ₀ (Fin.last (2 * q + 2 * p)) • N₀ := by
  let S := flatPseudoAlmostContact p q
  let L := nullPairHypersurface p q ξ₀ N₀ hξξ hNN hξN
  have hnorm : (L.normalSubspace y : Submodule ℝ (Fin (2 * q + 2 * p + 1) → ℝ)) = ℝ ∙ ξ₀ :=
    nullPairHypersurface_normalSubspace p q hξξ hNN hξN y
  have hξ_mem : (ξ₀ : TangentSpace 𝓘(ℝ, Fin (2 * q + 2 * p + 1) → ℝ) (L.immersion y)) ∈
      L.normalSubspace y := by
    rw [hnorm]
    exact Submodule.mem_span_singleton_self ξ₀
  have hW : reebScreenVec S L y =
      S.ξ (L.immersion y) - reebNormalVec S L y - reebTransversalVec S L y := by
    rw [reeb_eq_add S L y]; abel
  rw [hW, reebNormalVec_eq_smul S L y hξ_mem (nullPairHypersurface_ξ_ne_zero p q hξN),
    reebTransversalVec_eq_smul S L y hξ_mem (nullPairHypersurface_ξ_ne_zero p q hξN),
    nullPairHypersurface_transversalVec]
  have hξ := flatPseudoAlmostContact_ξ p q (L.immersion y)
  have hηN : S.η (L.immersion y) N₀ = N₀ (Fin.last (2 * q + 2 * p)) :=
    flatPseudoAlmostContact_η_apply p q (L.immersion y) _
  have hηξ : S.η (L.immersion y) ξ₀ = ξ₀ (Fin.last (2 * q + 2 * p)) :=
    flatPseudoAlmostContact_η_apply p q (L.immersion y) _
  funext i
  dsimp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  rw [← hξ, hηN, hηξ]
  rfl

/-! ### 2. Concrete Proper Inascreen and Ascreen Witnesses (`Fin 5 → ℝ`, Signature `(3, 2)`) -/

/-- Concrete `4`-dimensional proper inascreen lightlike hypersurface in the `5`-dimensional flat
indefinite almost contact metric space `flatPseudoAlmostContact 1 1` (signature `(3, 2)`), with
`ξ₀ = ![1, 0, 0, 0, 1]`, `N₀ = ![-1, 0, 1, 0, 0]`, `a = 0`, `b = 1`, and `W = ![1, 0, -1, 0, 1]`.
-/
def properInascreenHypersurface5D :
    LightlikeHypersurface 𝓘(ℝ, nullHyperplane 1 1 ![1, 0, 0, 0, 1]) 𝓘(ℝ, Fin 5 → ℝ)
      (flatPseudoAlmostContact 1 1).metric (nullHyperplane 1 1 ![1, 0, 0, 0, 1]) :=
  nullPairHypersurface 1 1 ![1, 0, 0, 0, 1] ![-1, 0, 1, 0, 0]
    ((flatPseudoAlmostContact_one_one_metric_apply (0 : Fin 5 → ℝ) _ _).trans (by norm_num))
    ((flatPseudoAlmostContact_one_one_metric_apply (0 : Fin 5 → ℝ) _ _).trans (by norm_num))
    ((flatPseudoAlmostContact_one_one_metric_apply (0 : Fin 5 → ℝ) _ _).trans (by norm_num))

/-- Explicit definition of `properInascreenHypersurface5D`. -/
theorem properInascreenHypersurface5D_def
    (hξξ : (flatPseudoAlmostContact 1 1).metric (0 : Fin 5 → ℝ)
      (![1, 0, 0, 0, 1] : Fin 5 → ℝ) ![1, 0, 0, 0, 1] = 0)
    (hNN : (flatPseudoAlmostContact 1 1).metric (0 : Fin 5 → ℝ)
      (![-1, 0, 1, 0, 0] : Fin 5 → ℝ) ![-1, 0, 1, 0, 0] = 0)
    (hξN : (flatPseudoAlmostContact 1 1).metric (0 : Fin 5 → ℝ)
      (![1, 0, 0, 0, 1] : Fin 5 → ℝ) ![-1, 0, 1, 0, 0] = 1) :
    properInascreenHypersurface5D =
      nullPairHypersurface 1 1 ![1, 0, 0, 0, 1] ![-1, 0, 1, 0, 0] hξξ hNN hξN := by
  rfl

private lemma proper5D_ξ_null :
    (flatPseudoAlmostContact 1 1).metric (0 : Fin 5 → ℝ)
      (![1, 0, 0, 0, 1] : Fin 5 → ℝ) ![1, 0, 0, 0, 1] = 0 :=
  (flatPseudoAlmostContact_one_one_metric_apply (0 : Fin 5 → ℝ) _ _).trans (by norm_num)

private lemma proper5D_N_null :
    (flatPseudoAlmostContact 1 1).metric (0 : Fin 5 → ℝ)
      (![-1, 0, 1, 0, 0] : Fin 5 → ℝ) ![-1, 0, 1, 0, 0] = 0 :=
  (flatPseudoAlmostContact_one_one_metric_apply (0 : Fin 5 → ℝ) _ _).trans (by norm_num)

private lemma proper5D_ξ_N :
    (flatPseudoAlmostContact 1 1).metric (0 : Fin 5 → ℝ)
      (![1, 0, 0, 0, 1] : Fin 5 → ℝ) ![-1, 0, 1, 0, 0] = 1 :=
  (flatPseudoAlmostContact_one_one_metric_apply (0 : Fin 5 → ℝ) _ _).trans (by norm_num)

/-- `properInascreenHypersurface5D` satisfies `IsProperInascreen` jointly on every fibre. -/
theorem isProperInascreen_properInascreenHypersurface5D :
    IsProperInascreen (flatPseudoAlmostContact 1 1) properInascreenHypersurface5D := by
  let ξ₀ : Fin 5 → ℝ := ![1, 0, 0, 0, 1]
  rw [isProperInascreen_iff, isInascreen_iff]
  refine ⟨⟨?_, fun y hW0 ↦ ?_⟩, fun y hζ ↦ ?_⟩
  · rw [properInascreenHypersurface5D_def proper5D_ξ_null proper5D_N_null proper5D_ξ_N,
      nullPairHypersurface_isScreenPhiAdapted_iff]
    refine (flatPseudoAlmostContact_one_one_metric_apply (0 : Fin 5 → ℝ) _ _).trans ?_
    have hφξ : ((flatPseudoAlmostContact 1 1).φ (0 : Fin 5 → ℝ) ξ₀ : Fin 5 → ℝ) =
        ![0, 1, 0, 0, 0] := by
      funext i
      refine (flatPseudoAlmostContact_φ_apply 1 1 (0 : Fin 5 → ℝ) _ i).trans ?_
      fin_cases i <;> simp [ξ₀]
    rw [hφξ]
    norm_num
  · have hW_vec := nullPairHypersurface_reebScreenVec 1 1 proper5D_ξ_null proper5D_N_null
      proper5D_ξ_N y
    have hW0_vec : (reebScreenVec (flatPseudoAlmostContact 1 1)
        properInascreenHypersurface5D y : Fin 5 → ℝ) = 0 :=
      congrArg (fun w : TangentSpace 𝓘(ℝ, Fin 5 → ℝ) (properInascreenHypersurface5D.immersion y) ↦
        (w : Fin 5 → ℝ)) hW0
    rw [← properInascreenHypersurface5D_def proper5D_ξ_null proper5D_N_null proper5D_ξ_N,
      hW0_vec] at hW_vec
    have hW := congrArg (fun v : Fin 5 → ℝ ↦ v 0) hW_vec
    dsimp only [Pi.zero_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hW
    simp only [Pi.single_apply, Fin.last] at hW
    change (0 : ℝ) = _ at hW
    norm_num at hW
  · have hnorm : (properInascreenHypersurface5D.normalSubspace y : Submodule ℝ (Fin 5 → ℝ)) =
        ℝ ∙ ξ₀ := by
      rw [properInascreenHypersurface5D_def proper5D_ξ_null proper5D_N_null proper5D_ξ_N]
      exact nullPairHypersurface_normalSubspace 1 1 proper5D_ξ_null proper5D_N_null
        proper5D_ξ_N y
    have hξ_mem : (ξ₀ : TangentSpace 𝓘(ℝ, Fin 5 → ℝ)
        (properInascreenHypersurface5D.immersion y)) ∈
        properInascreenHypersurface5D.normalSubspace y := by
      rw [hnorm]
      exact Submodule.mem_span_singleton_self ξ₀
    have hη0 := (reeb_mem_tangentSubspace_iff_η_eq_zero (flatPseudoAlmostContact 1 1)
      properInascreenHypersurface5D y hξ_mem
      (nullPairHypersurface_ξ_ne_zero 1 1 proper5D_ξ_N)).mp hζ
    have hη1 := (flatPseudoAlmostContact_η_apply 1 1
      (properInascreenHypersurface5D.immersion y) _).symm.trans hη0
    simp only [Fin.last] at hη1
    norm_num [ξ₀] at hη1

/-- Joint non-vacuity check instantiating every proper-inascreen structural, dimension, and
induced-metric theorem on `properInascreenHypersurface5D`. -/
theorem properInascreen5D_section_four_witness :
    let S := flatPseudoAlmostContact 1 1
    let L := properInascreenHypersurface5D
    IsProperInascreen S L ∧
      ¬ ((dPrimeSubspace S L 0).map (S.φ (L.immersion 0)) ≤ dPrimeSubspace S L 0) ∧
      LinearIndependent ℝ ![S.φ (L.immersion 0) (L.transversalVec 0 ![1, 0, 0, 0, 1]),
        S.φ (L.immersion 0) ![1, 0, 0, 0, 1]] ∧
      (4 ≤ Module.finrank ℝ (nullHyperplane 1 1 ![1, 0, 0, 0, 1]) ∧
        5 ≤ Module.finrank ℝ (Fin 5 → ℝ)) ∧
      ¬ IsInvariant S L (isProperInascreen_properInascreenHypersurface5D.notMem_tangentSubspace) ∧
      ((¬ ∀ x u v, L.inducedMetric x
          (inducedAlmostComplex S L
            isProperInascreen_properInascreenHypersurface5D.notMem_tangentSubspace x u)
          (inducedAlmostComplex S L
            isProperInascreen_properInascreenHypersurface5D.notMem_tangentSubspace x v) =
          L.inducedMetric x u v) ∧
        (¬ ∀ x u v, L.inducedMetric x
          (inducedAlmostComplex S L
            isProperInascreen_properInascreenHypersurface5D.notMem_tangentSubspace x u) v =
          -L.inducedMetric x u
            (inducedAlmostComplex S L
              isProperInascreen_properInascreenHypersurface5D.notMem_tangentSubspace x v))) ∧
      ¬ (tildeMetric S L
          isProperInascreen_properInascreenHypersurface5D.notMem_tangentSubspace
            0).toBilinForm.Nondegenerate := by
  let ξ₀ : Fin 5 → ℝ := ![1, 0, 0, 0, 1]
  have hP := isProperInascreen_properInascreenHypersurface5D
  have hnorm : (properInascreenHypersurface5D.normalSubspace 0 : Submodule ℝ (Fin 5 → ℝ)) =
      ℝ ∙ ξ₀ := by
    rw [properInascreenHypersurface5D_def proper5D_ξ_null proper5D_N_null proper5D_ξ_N]
    exact nullPairHypersurface_normalSubspace 1 1 proper5D_ξ_null proper5D_N_null
      proper5D_ξ_N 0
  have hξ_mem : (ξ₀ : TangentSpace 𝓘(ℝ, Fin 5 → ℝ)
      (properInascreenHypersurface5D.immersion 0)) ∈
      properInascreenHypersurface5D.normalSubspace 0 := by
    rw [hnorm]
    exact Submodule.mem_span_singleton_self ξ₀
  exact ⟨hP, hP.not_dPrimeSubspace_φ_invariant 0,
    hP.linearIndependent_φ_transversalVec_φ_rad 0 hξ_mem
      (nullPairHypersurface_ξ_ne_zero 1 1 proper5D_ξ_N),
    hP.four_le_finrank_and_five_le_ambient_finrank,
    hP.not_isInvariant,
    hP.not_inducedMetric_compatible_and_not_skew,
    not_nondegenerate_tildeMetric (flatPseudoAlmostContact 1 1)
      properInascreenHypersurface5D hP.notMem_tangentSubspace 0⟩

/-- Concrete `4`-dimensional ascreen lightlike hypersurface in `flatPseudoAlmostContact 1 1`
with `ξ₀ = ![1, 0, 0, 0, 1]`, `N₀ = ![-1 / 2, 0, 0, 0, 1 / 2]`, `a = 1 / 2`, `b = 1`, and
`W = 0`. -/
def ascreenHypersurface5D :
    LightlikeHypersurface 𝓘(ℝ, nullHyperplane 1 1 ![1, 0, 0, 0, 1]) 𝓘(ℝ, Fin 5 → ℝ)
      (flatPseudoAlmostContact 1 1).metric (nullHyperplane 1 1 ![1, 0, 0, 0, 1]) :=
  nullPairHypersurface 1 1 ![1, 0, 0, 0, 1] ![-1 / 2, 0, 0, 0, 1 / 2]
    ((flatPseudoAlmostContact_one_one_metric_apply (0 : Fin 5 → ℝ) _ _).trans (by norm_num))
    ((flatPseudoAlmostContact_one_one_metric_apply (0 : Fin 5 → ℝ) _ _).trans (by norm_num))
    ((flatPseudoAlmostContact_one_one_metric_apply (0 : Fin 5 → ℝ) _ _).trans (by norm_num))

/-- Explicit definition of `ascreenHypersurface5D`. -/
theorem ascreenHypersurface5D_def
    (hξξ : (flatPseudoAlmostContact 1 1).metric (0 : Fin 5 → ℝ)
      (![1, 0, 0, 0, 1] : Fin 5 → ℝ) ![1, 0, 0, 0, 1] = 0)
    (hNN : (flatPseudoAlmostContact 1 1).metric (0 : Fin 5 → ℝ)
      (![-1 / 2, 0, 0, 0, 1 / 2] : Fin 5 → ℝ) ![-1 / 2, 0, 0, 0, 1 / 2] = 0)
    (hξN : (flatPseudoAlmostContact 1 1).metric (0 : Fin 5 → ℝ)
      (![1, 0, 0, 0, 1] : Fin 5 → ℝ) ![-1 / 2, 0, 0, 0, 1 / 2] = 1) :
    ascreenHypersurface5D =
      nullPairHypersurface 1 1 ![1, 0, 0, 0, 1] ![-1 / 2, 0, 0, 0, 1 / 2] hξξ hNN hξN := by
  rfl

private lemma ascreen5D_ξ_null :
    (flatPseudoAlmostContact 1 1).metric (0 : Fin 5 → ℝ)
      (![1, 0, 0, 0, 1] : Fin 5 → ℝ) ![1, 0, 0, 0, 1] = 0 :=
  (flatPseudoAlmostContact_one_one_metric_apply (0 : Fin 5 → ℝ) _ _).trans (by norm_num)

private lemma ascreen5D_N_null :
    (flatPseudoAlmostContact 1 1).metric (0 : Fin 5 → ℝ)
      (![-1 / 2, 0, 0, 0, 1 / 2] : Fin 5 → ℝ) ![-1 / 2, 0, 0, 0, 1 / 2] = 0 :=
  (flatPseudoAlmostContact_one_one_metric_apply (0 : Fin 5 → ℝ) _ _).trans (by norm_num)

private lemma ascreen5D_ξ_N :
    (flatPseudoAlmostContact 1 1).metric (0 : Fin 5 → ℝ)
      (![1, 0, 0, 0, 1] : Fin 5 → ℝ) ![-1 / 2, 0, 0, 0, 1 / 2] = 1 :=
  (flatPseudoAlmostContact_one_one_metric_apply (0 : Fin 5 → ℝ) _ _).trans (by norm_num)

/-- `ascreenHypersurface5D` is ascreen (`reebScreenVec = 0` everywhere, `2 * reebAB = 1`). -/
theorem isAscreen_ascreenHypersurface5D :
    IsAscreen (flatPseudoAlmostContact 1 1) ascreenHypersurface5D := by
  rw [isAscreen_iff_reebScreenVec_eq_zero]
  intro y
  have hW0 : (reebScreenVec (flatPseudoAlmostContact 1 1) ascreenHypersurface5D y : Fin 5 → ℝ) =
      (0 : Fin 5 → ℝ) := by
    rw [ascreenHypersurface5D_def ascreen5D_ξ_null ascreen5D_N_null ascreen5D_ξ_N,
      nullPairHypersurface_reebScreenVec]
    funext i
    dsimp only [Pi.zero_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    simp only [Pi.single_apply, Fin.last]
    fin_cases i <;> norm_num
  exact hW0

/-! ### 3. Source-Discrepancy Counterexamples (`README.md#formalization-notes`) -/

/-- Concrete `4`-dimensional tangential lightlike hypersurface in `flatPseudoAlmostContact 1 1`
with `ξ₀ = ![1, 0, 1, 0, 0]` and non-aligned `φ`-adapted transversal `N₀ = ![-1, 0, 0, 0, 1]`
satisfying `b = η(ξ₀) = 0`, `a = η(N₀) = 1 ≠ 0`, and `S.ξ ∉ S(TM)`. -/
def tangentialNonAlignedHypersurface5D :
    LightlikeHypersurface 𝓘(ℝ, nullHyperplane 1 1 ![1, 0, 1, 0, 0]) 𝓘(ℝ, Fin 5 → ℝ)
      (flatPseudoAlmostContact 1 1).metric (nullHyperplane 1 1 ![1, 0, 1, 0, 0]) :=
  nullPairHypersurface 1 1 ![1, 0, 1, 0, 0] ![-1, 0, 0, 0, 1]
    ((flatPseudoAlmostContact_one_one_metric_apply (0 : Fin 5 → ℝ) _ _).trans (by norm_num))
    ((flatPseudoAlmostContact_one_one_metric_apply (0 : Fin 5 → ℝ) _ _).trans (by norm_num))
    ((flatPseudoAlmostContact_one_one_metric_apply (0 : Fin 5 → ℝ) _ _).trans (by norm_num))

/-- Explicit definition of `tangentialNonAlignedHypersurface5D`. -/
theorem tangentialNonAlignedHypersurface5D_def
    (hξξ : (flatPseudoAlmostContact 1 1).metric (0 : Fin 5 → ℝ)
      (![1, 0, 1, 0, 0] : Fin 5 → ℝ) ![1, 0, 1, 0, 0] = 0)
    (hNN : (flatPseudoAlmostContact 1 1).metric (0 : Fin 5 → ℝ)
      (![-1, 0, 0, 0, 1] : Fin 5 → ℝ) ![-1, 0, 0, 0, 1] = 0)
    (hξN : (flatPseudoAlmostContact 1 1).metric (0 : Fin 5 → ℝ)
      (![1, 0, 1, 0, 0] : Fin 5 → ℝ) ![-1, 0, 0, 0, 1] = 1) :
    tangentialNonAlignedHypersurface5D =
      nullPairHypersurface 1 1 ![1, 0, 1, 0, 0] ![-1, 0, 0, 0, 1] hξξ hNN hξN := by
  rfl

private lemma tangential5D_ξ_null :
    (flatPseudoAlmostContact 1 1).metric (0 : Fin 5 → ℝ)
      (![1, 0, 1, 0, 0] : Fin 5 → ℝ) ![1, 0, 1, 0, 0] = 0 :=
  (flatPseudoAlmostContact_one_one_metric_apply (0 : Fin 5 → ℝ) _ _).trans (by norm_num)

private lemma tangential5D_N_null :
    (flatPseudoAlmostContact 1 1).metric (0 : Fin 5 → ℝ)
      (![-1, 0, 0, 0, 1] : Fin 5 → ℝ) ![-1, 0, 0, 0, 1] = 0 :=
  (flatPseudoAlmostContact_one_one_metric_apply (0 : Fin 5 → ℝ) _ _).trans (by norm_num)

private lemma tangential5D_ξ_N :
    (flatPseudoAlmostContact 1 1).metric (0 : Fin 5 → ℝ)
      (![1, 0, 1, 0, 0] : Fin 5 → ℝ) ![-1, 0, 0, 0, 1] = 1 :=
  (flatPseudoAlmostContact_one_one_metric_apply (0 : Fin 5 → ℝ) _ _).trans (by norm_num)

/-- `tangentialNonAlignedHypersurface5D` is tangential (`b = η(ξ₀) = 0`). -/
theorem isTangential_tangentialNonAlignedHypersurface5D :
    IsTangential (flatPseudoAlmostContact 1 1) tangentialNonAlignedHypersurface5D := by
  let ξ₀ : Fin 5 → ℝ := ![1, 0, 1, 0, 0]
  rw [isTangential_iff]
  intro y
  have hnorm : (tangentialNonAlignedHypersurface5D.normalSubspace y : Submodule ℝ (Fin 5 → ℝ)) =
      ℝ ∙ ξ₀ := by
    rw [tangentialNonAlignedHypersurface5D_def tangential5D_ξ_null tangential5D_N_null
      tangential5D_ξ_N]
    exact nullPairHypersurface_normalSubspace 1 1 tangential5D_ξ_null tangential5D_N_null
      tangential5D_ξ_N y
  have hξ_mem : (ξ₀ : TangentSpace 𝓘(ℝ, Fin 5 → ℝ)
      (tangentialNonAlignedHypersurface5D.immersion y)) ∈
      tangentialNonAlignedHypersurface5D.normalSubspace y := by
    rw [hnorm]
    exact Submodule.mem_span_singleton_self ξ₀
  rw [reeb_mem_tangentSubspace_iff_η_eq_zero (flatPseudoAlmostContact 1 1)
    tangentialNonAlignedHypersurface5D y hξ_mem
    (nullPairHypersurface_ξ_ne_zero 1 1 tangential5D_ξ_N)]
  exact (flatPseudoAlmostContact_η_apply 1 1
    (tangentialNonAlignedHypersurface5D.immersion y) _).trans rfl

/-- `tangentialNonAlignedHypersurface5D` is inascreen (with a `φ`-adapted screen distribution). -/
theorem isInascreen_tangentialNonAlignedHypersurface5D :
    IsInascreen (flatPseudoAlmostContact 1 1) tangentialNonAlignedHypersurface5D := by
  let ξ₀ : Fin 5 → ℝ := ![1, 0, 1, 0, 0]
  refine isTangential_tangentialNonAlignedHypersurface5D.isInascreen ?_
  rw [tangentialNonAlignedHypersurface5D_def tangential5D_ξ_null tangential5D_N_null
    tangential5D_ξ_N, nullPairHypersurface_isScreenPhiAdapted_iff]
  refine (flatPseudoAlmostContact_one_one_metric_apply (0 : Fin 5 → ℝ) _ _).trans ?_
  have hφξ : ((flatPseudoAlmostContact 1 1).φ (0 : Fin 5 → ℝ) ξ₀ : Fin 5 → ℝ) =
      ![0, 1, 0, 1, 0] := by
    funext i
    refine (flatPseudoAlmostContact_φ_apply 1 1 (0 : Fin 5 → ℝ) _ i).trans ?_
    fin_cases i <;> simp [ξ₀]
  rw [hφξ]
  norm_num

/-- Although `tangentialNonAlignedHypersurface5D` is tangential (`b = 0`) and `φ`-screen-adapted,
its normal Reeb component is nonzero (`a = 1`) and `S.ξ` does not lie in its chosen screen
distribution `S(TM)`. -/
theorem reebNormalVec_ne_zero_tangentialNonAlignedHypersurface5D :
    reebNormalVec (flatPseudoAlmostContact 1 1) tangentialNonAlignedHypersurface5D 0 ≠ 0 ∧
      (flatPseudoAlmostContact 1 1).ξ (tangentialNonAlignedHypersurface5D.immersion 0) ∉
        tangentialNonAlignedHypersurface5D.ambientScreenSubspace 0 := by
  let ξ₀ : Fin 5 → ℝ := ![1, 0, 1, 0, 0]
  let N₀ : Fin 5 → ℝ := ![-1, 0, 0, 0, 1]
  have hnorm : (tangentialNonAlignedHypersurface5D.normalSubspace 0 : Submodule ℝ (Fin 5 → ℝ)) =
      ℝ ∙ ξ₀ := by
    rw [tangentialNonAlignedHypersurface5D_def tangential5D_ξ_null tangential5D_N_null
      tangential5D_ξ_N]
    exact nullPairHypersurface_normalSubspace 1 1 tangential5D_ξ_null tangential5D_N_null
      tangential5D_ξ_N 0
  have hξ_mem : (ξ₀ : TangentSpace 𝓘(ℝ, Fin 5 → ℝ)
      (tangentialNonAlignedHypersurface5D.immersion 0)) ∈
      tangentialNonAlignedHypersurface5D.normalSubspace 0 := by
    rw [hnorm]
    exact Submodule.mem_span_singleton_self ξ₀
  have hn_ne :
      reebNormalVec (flatPseudoAlmostContact 1 1) tangentialNonAlignedHypersurface5D 0 ≠ 0 := by
    intro hn0
    rw [reebNormalVec_eq_smul (flatPseudoAlmostContact 1 1) tangentialNonAlignedHypersurface5D 0
        hξ_mem (nullPairHypersurface_ξ_ne_zero 1 1 tangential5D_ξ_N),
      tangentialNonAlignedHypersurface5D_def tangential5D_ξ_null tangential5D_N_null
        tangential5D_ξ_N,
      nullPairHypersurface_transversalVec] at hn0
    have hηN : (flatPseudoAlmostContact 1 1).η ((nullPairHypersurface 1 1 ξ₀ N₀
        tangential5D_ξ_null tangential5D_N_null tangential5D_ξ_N).immersion 0) N₀ = 1 := by
      refine (flatPseudoAlmostContact_η_apply 1 1 _ _).trans ?_
      simp only [Fin.last]
      norm_num [N₀]
    have h0 := congrArg (fun v : TangentSpace 𝓘(ℝ, Fin 5 → ℝ)
      ((nullPairHypersurface 1 1 ξ₀ N₀ tangential5D_ξ_null tangential5D_N_null
        tangential5D_ξ_N).immersion 0) ↦ (v : Fin 5 → ℝ) 0) hn0
    rw [hηN] at h0
    change (1 : ℝ) * ξ₀ 0 = 0 at h0
    norm_num [ξ₀] at h0
  exact ⟨hn_ne, fun hmem ↦ hn_ne
    ((isTangential_tangentialNonAlignedHypersurface5D.reebNormalVec_eq_zero_iff 0).mpr hmem)⟩

/-- Concrete `6`-dimensional proper inascreen lightlike hypersurface in
`flatPseudoAlmostContact 1 2` (`Fin 7 → ℝ`, signature `(3, 4)`) with `ξ₀ = ![1, 0, 0, 0, 0, 0, 1]`,
`N₀ = ![-1 / 2, 0, 1, 0, 1, 0, 1 / 2]`, `a = 1 / 2`, `b = 1`, `2 a b = 1`, and
`W = ![0, 0, -1, 0, -1, 0, 0] ≠ 0`. -/
def properInascreenTwoABEqOneHypersurface7D :
    LightlikeHypersurface 𝓘(ℝ, nullHyperplane 1 2 ![1, 0, 0, 0, 0, 0, 1]) 𝓘(ℝ, Fin 7 → ℝ)
      (flatPseudoAlmostContact 1 2).metric (nullHyperplane 1 2 ![1, 0, 0, 0, 0, 0, 1]) :=
  nullPairHypersurface 1 2 ![1, 0, 0, 0, 0, 0, 1] ![-1 / 2, 0, 1, 0, 1, 0, 1 / 2]
    ((flatPseudoAlmostContact_one_two_metric_apply (0 : Fin 7 → ℝ) _ _).trans (by norm_num))
    ((flatPseudoAlmostContact_one_two_metric_apply (0 : Fin 7 → ℝ) _ _).trans (by norm_num))
    ((flatPseudoAlmostContact_one_two_metric_apply (0 : Fin 7 → ℝ) _ _).trans (by norm_num))

/-- Explicit definition of `properInascreenTwoABEqOneHypersurface7D`. -/
theorem properInascreenTwoABEqOneHypersurface7D_def
    (hξξ : (flatPseudoAlmostContact 1 2).metric (0 : Fin 7 → ℝ)
      (![1, 0, 0, 0, 0, 0, 1] : Fin 7 → ℝ) ![1, 0, 0, 0, 0, 0, 1] = 0)
    (hNN : (flatPseudoAlmostContact 1 2).metric (0 : Fin 7 → ℝ)
      (![-1 / 2, 0, 1, 0, 1, 0, 1 / 2] : Fin 7 → ℝ) ![-1 / 2, 0, 1, 0, 1, 0, 1 / 2] = 0)
    (hξN : (flatPseudoAlmostContact 1 2).metric (0 : Fin 7 → ℝ)
      (![1, 0, 0, 0, 0, 0, 1] : Fin 7 → ℝ) ![-1 / 2, 0, 1, 0, 1, 0, 1 / 2] = 1) :
    properInascreenTwoABEqOneHypersurface7D =
      nullPairHypersurface 1 2 ![1, 0, 0, 0, 0, 0, 1] ![-1 / 2, 0, 1, 0, 1, 0, 1 / 2]
        hξξ hNN hξN := by
  rfl

private lemma twoABEqOne7D_ξ_null :
    (flatPseudoAlmostContact 1 2).metric (0 : Fin 7 → ℝ)
      (![1, 0, 0, 0, 0, 0, 1] : Fin 7 → ℝ) ![1, 0, 0, 0, 0, 0, 1] = 0 :=
  (flatPseudoAlmostContact_one_two_metric_apply (0 : Fin 7 → ℝ) _ _).trans (by norm_num)

private lemma twoABEqOne7D_N_null :
    (flatPseudoAlmostContact 1 2).metric (0 : Fin 7 → ℝ)
      (![-1 / 2, 0, 1, 0, 1, 0, 1 / 2] : Fin 7 → ℝ) ![-1 / 2, 0, 1, 0, 1, 0, 1 / 2] = 0 :=
  (flatPseudoAlmostContact_one_two_metric_apply (0 : Fin 7 → ℝ) _ _).trans (by norm_num)

private lemma twoABEqOne7D_ξ_N :
    (flatPseudoAlmostContact 1 2).metric (0 : Fin 7 → ℝ)
      (![1, 0, 0, 0, 0, 0, 1] : Fin 7 → ℝ) ![-1 / 2, 0, 1, 0, 1, 0, 1 / 2] = 1 :=
  (flatPseudoAlmostContact_one_two_metric_apply (0 : Fin 7 → ℝ) _ _).trans (by norm_num)

/-- `properInascreenTwoABEqOneHypersurface7D` is proper inascreen while satisfying `2 a b = 1`
everywhere. -/
theorem isProperInascreen_properInascreenTwoABEqOneHypersurface7D :
    IsProperInascreen (flatPseudoAlmostContact 1 2) properInascreenTwoABEqOneHypersurface7D := by
  let ξ₀ : Fin 7 → ℝ := ![1, 0, 0, 0, 0, 0, 1]
  rw [isProperInascreen_iff, isInascreen_iff]
  refine ⟨⟨?_, fun y hW0 ↦ ?_⟩, fun y hζ ↦ ?_⟩
  · rw [properInascreenTwoABEqOneHypersurface7D_def twoABEqOne7D_ξ_null twoABEqOne7D_N_null
      twoABEqOne7D_ξ_N, nullPairHypersurface_isScreenPhiAdapted_iff]
    refine (flatPseudoAlmostContact_one_two_metric_apply (0 : Fin 7 → ℝ) _ _).trans ?_
    have hφξ : ((flatPseudoAlmostContact 1 2).φ (0 : Fin 7 → ℝ) ξ₀ : Fin 7 → ℝ) =
        ![0, 1, 0, 0, 0, 0, 0] := by
      funext i
      refine (flatPseudoAlmostContact_φ_apply 1 2 (0 : Fin 7 → ℝ) _ i).trans ?_
      fin_cases i <;> simp [ξ₀]
    rw [hφξ]
    norm_num
  · have hW_vec := nullPairHypersurface_reebScreenVec 1 2 twoABEqOne7D_ξ_null twoABEqOne7D_N_null
      twoABEqOne7D_ξ_N y
    have hW0_vec : (reebScreenVec (flatPseudoAlmostContact 1 2)
        properInascreenTwoABEqOneHypersurface7D y : Fin 7 → ℝ) = 0 :=
      congrArg (fun w : TangentSpace 𝓘(ℝ, Fin 7 → ℝ)
        (properInascreenTwoABEqOneHypersurface7D.immersion y) ↦ (w : Fin 7 → ℝ)) hW0
    rw [← properInascreenTwoABEqOneHypersurface7D_def twoABEqOne7D_ξ_null twoABEqOne7D_N_null
      twoABEqOne7D_ξ_N, hW0_vec] at hW_vec
    have hW := congrArg (fun v : Fin 7 → ℝ ↦ v 2) hW_vec
    dsimp only [Pi.zero_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hW
    simp only [Pi.single_apply, Fin.last] at hW
    change (0 : ℝ) = _ at hW
    norm_num at hW
  · have hnorm : (properInascreenTwoABEqOneHypersurface7D.normalSubspace y :
        Submodule ℝ (Fin 7 → ℝ)) = ℝ ∙ ξ₀ := by
      rw [properInascreenTwoABEqOneHypersurface7D_def twoABEqOne7D_ξ_null twoABEqOne7D_N_null
        twoABEqOne7D_ξ_N]
      exact nullPairHypersurface_normalSubspace 1 2 twoABEqOne7D_ξ_null twoABEqOne7D_N_null
        twoABEqOne7D_ξ_N y
    have hξ_mem : (ξ₀ : TangentSpace 𝓘(ℝ, Fin 7 → ℝ)
        (properInascreenTwoABEqOneHypersurface7D.immersion y)) ∈
        properInascreenTwoABEqOneHypersurface7D.normalSubspace y := by
      rw [hnorm]
      exact Submodule.mem_span_singleton_self ξ₀
    have hη0 := (reeb_mem_tangentSubspace_iff_η_eq_zero (flatPseudoAlmostContact 1 2)
      properInascreenTwoABEqOneHypersurface7D y hξ_mem
      (nullPairHypersurface_ξ_ne_zero 1 2 twoABEqOne7D_ξ_N)).mp hζ
    have hη1 := (flatPseudoAlmostContact_η_apply 1 2
      (properInascreenTwoABEqOneHypersurface7D.immersion y) _).symm.trans hη0
    simp only [Fin.last] at hη1
    norm_num [ξ₀] at hη1

/-- On `properInascreenTwoABEqOneHypersurface7D`, `2 * reebAB = 1` at every point. -/
theorem two_mul_reebAB_eq_one_properInascreenTwoABEqOneHypersurface7D
    (y : nullHyperplane 1 2 ![1, 0, 0, 0, 0, 0, 1]) :
    2 * reebAB (flatPseudoAlmostContact 1 2) properInascreenTwoABEqOneHypersurface7D y = 1 := by
  rw [properInascreenTwoABEqOneHypersurface7D_def twoABEqOne7D_ξ_null twoABEqOne7D_N_null
    twoABEqOne7D_ξ_N, nullPairHypersurface_reebAB]
  simp only [Fin.last]
  norm_num

/-- On `properInascreenTwoABEqOneHypersurface7D`, where `2 a b = 1`, the screen Reeb component
`reebScreenVec` is nonzero and null (`g(W', W') = 0`). -/
theorem reebScreenVec_ne_zero_and_null_properInascreenTwoABEqOneHypersurface7D
    (y : nullHyperplane 1 2 ![1, 0, 0, 0, 0, 0, 1]) :
    reebScreenVec (flatPseudoAlmostContact 1 2) properInascreenTwoABEqOneHypersurface7D y ≠ 0 ∧
      (flatPseudoAlmostContact 1 2).metric (properInascreenTwoABEqOneHypersurface7D.immersion y)
        (reebScreenVec (flatPseudoAlmostContact 1 2) properInascreenTwoABEqOneHypersurface7D y)
        (reebScreenVec (flatPseudoAlmostContact 1 2) properInascreenTwoABEqOneHypersurface7D y) =
        0 := by
  refine
    ⟨isProperInascreen_properInascreenTwoABEqOneHypersurface7D.isInascreen.reebScreenVec_ne_zero
      y, ?_⟩
  have h2ab := two_mul_reebAB_eq_one_properInascreenTwoABEqOneHypersurface7D y
  linarith [metric_reebScreenVec_self_add_two_mul_reebAB (flatPseudoAlmostContact 1 2)
    properInascreenTwoABEqOneHypersurface7D y]

private lemma mem_phiRadTransSubspace_and_dPrimeSubspace_of_combo
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (S : PseudoAlmostContactMetricStructure 𝓘(ℝ, Fin 7 → ℝ) (Fin 7 → ℝ))
    (L : LightlikeHypersurface 𝓘(ℝ, H) 𝓘(ℝ, Fin 7 → ℝ) S.metric H)
    (y : H) (ξ₀ N₀ : Fin 7 → ℝ)
    (v₀ : TangentSpace 𝓘(ℝ, Fin 7 → ℝ) (L.immersion y))
    (hnorm : (L.normalSubspace y : Submodule ℝ (Fin 7 → ℝ)) = ℝ ∙ ξ₀)
    (hξ₀_ne : ξ₀ ≠ 0)
    (hN_eq : L.transversalVec y ξ₀ = N₀)
    (hv_eq : v₀ = (1 / 2 : ℝ) • S.φ (L.immersion y) ξ₀ + S.φ (L.immersion y) N₀)
    (h1 : S.metric (L.immersion y) (S.φ (L.immersion y) ξ₀) v₀ = 0)
    (h2 : S.metric (L.immersion y) (S.φ (L.immersion y) N₀) v₀ = 0)
    (hv_amb : v₀ ∈ L.ambientScreenSubspace y) :
    v₀ ∈ phiRadTransSubspace S L y ∧ v₀ ∈ dPrimeSubspace S L y := by
  have hξ_mem : (ξ₀ : TangentSpace 𝓘(ℝ, Fin 7 → ℝ) (L.immersion y)) ∈ L.normalSubspace y := by
    rw [hnorm]
    exact Submodule.mem_span_singleton_self ξ₀
  have hspan_eq : phiRadTransSubspace S L y =
      (ℝ ∙ S.φ (L.immersion y) ξ₀) ⊔ (ℝ ∙ S.φ (L.immersion y) (L.transversalVec y ξ₀)) :=
    phiRadTransSubspace_eq_sup_span S L y hξ_mem hξ₀_ne
  have hv_rad : v₀ ∈ phiRadTransSubspace S L y := by
    rw [hspan_eq, hN_eq, hv_eq]
    exact Submodule.add_mem_sup
      (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))
      (Submodule.mem_span_singleton_self _)
  have hv_dPrime : v₀ ∈ dPrimeSubspace S L y := by
    rw [mem_dPrimeSubspace_iff]
    refine ⟨fun u hu ↦ ?_, hv_amb⟩
    rw [hspan_eq, hN_eq] at hu
    obtain ⟨u₁, hu₁, u₂, hu₂, rfl⟩ := Submodule.mem_sup.mp hu
    obtain ⟨c₁, rfl⟩ := Submodule.mem_span_singleton.mp hu₁
    obtain ⟨c₂, rfl⟩ := Submodule.mem_span_singleton.mp hu₂
    simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, h1, h2, mul_zero, add_zero]
  exact ⟨hv_rad, hv_dPrime⟩

private lemma twoABEqOne_witness_props :
    ((![0, 0, 0, 1, 0, 1, 0] : Fin 7 → ℝ) :
        TangentSpace 𝓘(ℝ, Fin 7 → ℝ) (properInascreenTwoABEqOneHypersurface7D.immersion 0)) ∈
      phiRadTransSubspace (flatPseudoAlmostContact 1 2)
        properInascreenTwoABEqOneHypersurface7D 0 ∧
    ((![0, 0, 0, 1, 0, 1, 0] : Fin 7 → ℝ) :
        TangentSpace 𝓘(ℝ, Fin 7 → ℝ) (properInascreenTwoABEqOneHypersurface7D.immersion 0)) ∈
      dPrimeSubspace (flatPseudoAlmostContact 1 2)
        properInascreenTwoABEqOneHypersurface7D 0 := by
  let ξ₀ : Fin 7 → ℝ := ![1, 0, 0, 0, 0, 0, 1]
  let N₀ : Fin 7 → ℝ := ![-1 / 2, 0, 1, 0, 1, 0, 1 / 2]
  have hφξ_vec : ((flatPseudoAlmostContact 1 2).φ
      (properInascreenTwoABEqOneHypersurface7D.immersion 0) ξ₀ : Fin 7 → ℝ) =
      ![0, 1, 0, 0, 0, 0, 0] := by
    funext i
    refine (flatPseudoAlmostContact_φ_apply 1 2
      (properInascreenTwoABEqOneHypersurface7D.immersion 0) _ i).trans ?_
    fin_cases i <;> simp [ξ₀]
  have hφN_vec : ((flatPseudoAlmostContact 1 2).φ
      (properInascreenTwoABEqOneHypersurface7D.immersion 0) N₀ : Fin 7 → ℝ) =
      ![0, -1 / 2, 0, 1, 0, 1, 0] := by
    funext i
    refine (flatPseudoAlmostContact_φ_apply 1 2
      (properInascreenTwoABEqOneHypersurface7D.immersion 0) _ i).trans ?_
    fin_cases i <;> simp [N₀]
  refine mem_phiRadTransSubspace_and_dPrimeSubspace_of_combo
    (flatPseudoAlmostContact 1 2) properInascreenTwoABEqOneHypersurface7D 0 ξ₀ N₀
    ((![0, 0, 0, 1, 0, 1, 0] : Fin 7 → ℝ) :
      TangentSpace 𝓘(ℝ, Fin 7 → ℝ) (properInascreenTwoABEqOneHypersurface7D.immersion 0))
    ?_ (nullPairHypersurface_ξ_ne_zero 1 2 twoABEqOne7D_ξ_N) ?_ ?_ ?_ ?_ ?_
  · rw [properInascreenTwoABEqOneHypersurface7D_def twoABEqOne7D_ξ_null twoABEqOne7D_N_null
      twoABEqOne7D_ξ_N]
    exact nullPairHypersurface_normalSubspace 1 2 twoABEqOne7D_ξ_null twoABEqOne7D_N_null
      twoABEqOne7D_ξ_N 0
  · rw [properInascreenTwoABEqOneHypersurface7D_def twoABEqOne7D_ξ_null twoABEqOne7D_N_null
      twoABEqOne7D_ξ_N, nullPairHypersurface_transversalVec]
  · change (![0, 0, 0, 1, 0, 1, 0] : Fin 7 → ℝ) =
      (1 / 2 : ℝ) • ((flatPseudoAlmostContact 1 2).φ
        (properInascreenTwoABEqOneHypersurface7D.immersion 0) ξ₀ : Fin 7 → ℝ) +
      ((flatPseudoAlmostContact 1 2).φ
        (properInascreenTwoABEqOneHypersurface7D.immersion 0) N₀ : Fin 7 → ℝ)
    rw [hφξ_vec, hφN_vec]
    funext i
    change (![0, 0, 0, 1, 0, 1, 0] : Fin 7 → ℝ) i =
      (1 / 2 : ℝ) * (![0, 1, 0, 0, 0, 0, 0] : Fin 7 → ℝ) i +
        (![0, -1 / 2, 0, 1, 0, 1, 0] : Fin 7 → ℝ) i
    fin_cases i <;> simp; norm_num
  · refine (flatPseudoAlmostContact_one_two_metric_apply
      (properInascreenTwoABEqOneHypersurface7D.immersion 0) _ _).trans ?_
    rw [hφξ_vec]
    norm_num
  · refine (flatPseudoAlmostContact_one_two_metric_apply
      (properInascreenTwoABEqOneHypersurface7D.immersion 0) _ _).trans ?_
    rw [hφN_vec]
    norm_num
  · have hv_amb : (![0, 0, 0, 1, 0, 1, 0] : Fin 7 → ℝ) ∈
        (nullPairHypersurface 1 2 ![1, 0, 0, 0, 0, 0, 1] ![-1 / 2, 0, 1, 0, 1, 0, 1 / 2]
          twoABEqOne7D_ξ_null twoABEqOne7D_N_null
          twoABEqOne7D_ξ_N).ambientScreenSubspace 0 := by
      rw [nullPairHypersurface, LightlikeHypersurface.ofHyperplane_ambientScreenSubspace]
      change (![0, 0, 0, 1, 0, 1, 0] : Fin 7 → ℝ) ∈
        (nullScreen 1 2 ![1, 0, 0, 0, 0, 0, 1] ![-1 / 2, 0, 1, 0, 1, 0, 1 / 2]).map
          (nullHyperplane 1 2 ![1, 0, 0, 0, 0, 0, 1]).subtype
      rw [map_nullScreen]
      refine ⟨?_, ?_⟩
      · exact (flatPseudoAlmostContact_one_two_metric_apply (0 : Fin 7 → ℝ) _ _).trans
          (by norm_num)
      · exact (flatPseudoAlmostContact_one_two_metric_apply (0 : Fin 7 → ℝ) _ _).trans
          (by norm_num)
    change (![0, 0, 0, 1, 0, 1, 0] : Fin 7 → ℝ) ∈
      properInascreenTwoABEqOneHypersurface7D.ambientScreenSubspace 0
    rw [properInascreenTwoABEqOneHypersurface7D_def twoABEqOne7D_ξ_null twoABEqOne7D_N_null
      twoABEqOne7D_ξ_N]
    exact hv_amb

/-- On `properInascreenTwoABEqOneHypersurface7D`, where `2 a b = 1`, `e₃ + e₅` is a nonzero vector
lying in both `phiRadTransSubspace` and `dPrimeSubspace`, so the two subspaces fail to be
disjoint. -/
theorem not_disjoint_phiRadTransSubspace_dPrimeSubspace_twoABEqOne :
    ¬ Disjoint
      (phiRadTransSubspace (flatPseudoAlmostContact 1 2)
        properInascreenTwoABEqOneHypersurface7D 0)
      (dPrimeSubspace (flatPseudoAlmostContact 1 2)
        properInascreenTwoABEqOneHypersurface7D 0) := by
  obtain ⟨hv_rad, hv_dPrime⟩ := twoABEqOne_witness_props
  intro hdisj
  have hv0 : ((![0, 0, 0, 1, 0, 1, 0] : Fin 7 → ℝ) :
      TangentSpace 𝓘(ℝ, Fin 7 → ℝ) (properInascreenTwoABEqOneHypersurface7D.immersion 0)) = 0 :=
    Submodule.disjoint_def.mp hdisj _ hv_rad hv_dPrime
  have hv3 := congrArg (fun v : TangentSpace 𝓘(ℝ, Fin 7 → ℝ)
    (properInascreenTwoABEqOneHypersurface7D.immersion 0) ↦ (v : Fin 7 → ℝ) 3) hv0
  change (![0, 0, 0, 1, 0, 1, 0] : Fin 7 → ℝ) 3 = (0 : ℝ) at hv3
  norm_num at hv3

/-- On `properInascreenTwoABEqOneHypersurface7D`, where `2 a b = 1`, the restriction of the ambient
metric to `D'` is degenerate (`¬ Nondegenerate`). -/
theorem not_nondegenerate_restrict_dPrimeSubspace_twoABEqOne :
    ¬ ((((flatPseudoAlmostContact 1 2).metric
        (properInascreenTwoABEqOneHypersurface7D.immersion 0)).toBilinForm).restrict
      (dPrimeSubspace (flatPseudoAlmostContact 1 2)
        properInascreenTwoABEqOneHypersurface7D 0)).Nondegenerate := by
  obtain ⟨hv_rad, hv_dPrime⟩ := twoABEqOne_witness_props
  intro hnd
  have hv0 : (⟨((![0, 0, 0, 1, 0, 1, 0] : Fin 7 → ℝ) :
        TangentSpace 𝓘(ℝ, Fin 7 → ℝ) (properInascreenTwoABEqOneHypersurface7D.immersion 0)),
      hv_dPrime⟩ :
      dPrimeSubspace (flatPseudoAlmostContact 1 2)
        properInascreenTwoABEqOneHypersurface7D 0) = 0 := by
    refine hnd.1 _ fun ⟨w, hw⟩ ↦ ?_
    exact ((mem_dPrimeSubspace_iff (flatPseudoAlmostContact 1 2)
      properInascreenTwoABEqOneHypersurface7D 0).mp hw).1 _ hv_rad
  have hv3 := congrArg (fun z : dPrimeSubspace (flatPseudoAlmostContact 1 2)
      properInascreenTwoABEqOneHypersurface7D 0 ↦ (z.1 : Fin 7 → ℝ) 3) hv0
  change (![0, 0, 0, 1, 0, 1, 0] : Fin 7 → ℝ) 3 = (0 : ℝ) at hv3
  norm_num at hv3

end Papers.arxiv_2404_00037

end
