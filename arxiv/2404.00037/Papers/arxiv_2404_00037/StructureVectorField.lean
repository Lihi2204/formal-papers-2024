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

public import Papers.arxiv_2404_00037.Decomposition

import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import TauCeti.Analysis.Normed.Module.FiniteDimension
import TauCeti.Geometry.Manifold.VectorBundle.Hom
import TauCeti.LinearAlgebra.BilinearForm.Orthogonal
import TauCeti.LinearAlgebra.QuadraticForm.Signature

/-!
# Classification of Structure Vector Fields on Lightlike Hypersurfaces

This module formalizes the `φ`-invariance criterion for `D'`, Jin's ascreen characterization, the
canonical ascreen/inascreen dichotomy of the structure vector field, index-`2` rigidity at
`2 * reebAB = 1`, topological openness of the non-ascreen and non-tangential loci, and the
classification of tangential and inascreen lightlike hypersurfaces.

## Main declarations

* **Invariance of `D'` (`Papers.arxiv_2404_00037`)**:
  `map_dPrimeSubspace_φ_le_ambientScreenSubspace`, `dPrimeSubspace_φ_invariant_iff`,
  `dPrimeSubspace_φ_invariant_iff_η`.
* **Ascreen hypersurfaces and dichotomy (`Papers.arxiv_2404_00037`)**:
  `IsAscreen`, `isAscreen_def`, `isAscreen_iff`,
  `reeb_mem_normal_sup_transversal_iff_reebScreenVec_eq_zero`,
  `isAscreen_iff_reebScreenVec_eq_zero`, `IsAscreen.two_mul_reebAB_eq_one`,
  `IsAscreen.reebNormalVec_ne_zero_and_reebTransversalVec_ne_zero`,
  `IsAscreen.isScreenPhiAdapted`, `IsAscreen.dPrimeSubspace_φ_invariant`,
  `isAscreen_iff_map_normalSubspace_φ_eq_map_transversalSubspace_φ`,
  `reeb_dichotomy_at`, `reeb_dichotomy_at_rad`, `isAscreen_xor_reebScreenVec_ne_zero`,
  `reebScreenVec_eq_zero_of_signature_snd_eq_two_of_two_mul_reebAB_eq_one`.
* **Tangential and inascreen classes (`Papers.arxiv_2404_00037`)**:
  `IsTangential`, `reeb_mem_tangentSubspace_iff_reebTransversalVec_eq_zero`,
  `reeb_notMem_tangentSubspace_iff_reebTransversalVec_ne_zero`,
  `reeb_mem_tangentSubspace_iff_η_eq_zero`, `isTangential_iff_reebTransversalVec_eq_zero`,
  `IsInascreen`, `IsProperInascreen`, `isOpen_reebScreenVec_ne_zero`,
  `isOpen_reeb_notMem_tangentSubspace`, `dPrimeSubspace_φ_invariant_at_or`,
  `isAscreen_or_isTangential_of_dPrimeSubspace_φ_invariant`,
  `IsTangential.isInascreen`, `IsTangential.reebNormalVec_eq_zero_iff`,
  `IsTangential.reebNormalVec_eq_zero_iff_mem_dPrimeSubspace`,
  `IsInascreen.isTangential_of_dPrimeSubspace_φ_invariant`.

## Source correspondence

* Section 3 of `arXiv:2404.00037v1`:
  - : `map_dPrimeSubspace_φ_le_ambientScreenSubspace`.
  - , , : `dPrimeSubspace_φ_invariant_iff`,
    `dPrimeSubspace_φ_invariant_iff_η`.
  - : `IsAscreen`, `isAscreen_iff_map_normalSubspace_φ_eq_map_transversalSubspace_φ`.
  - : `reeb_dichotomy_at`, `reeb_dichotomy_at_rad`,
    `isAscreen_xor_reebScreenVec_ne_zero`,
    `reebScreenVec_eq_zero_of_signature_snd_eq_two_of_two_mul_reebAB_eq_one`.
  -  and remaining Section 3 classification results:
    `dPrimeSubspace_φ_invariant_at_or`, `isAscreen_or_isTangential_of_dPrimeSubspace_φ_invariant`,
    `IsTangential`, `IsInascreen`, `IsProperInascreen`, `IsTangential.isInascreen`,
    `IsTangential.reebNormalVec_eq_zero_iff`,
    `IsInascreen.isTangential_of_dPrimeSubspace_φ_invariant`.

## Formalization Notes

* In `arXiv:2404.00037v1`, the proof of , Case `(1)` (`2 a b = 1`), deduces
  `W' = 0` from `g(W', W') = 0` by assuming `D'` is non-degenerate; when the ambient negative
  inertia index is at least `4`, `D'` can degenerate at `2 a b = 1` and admit a nonzero null `W'`.
  Nevertheless, `reebScreenVec` always lies directly in `D'` (`f₁ = f₂ = 0` identically) for all
  values of `2 a b`, so the dichotomy  and  hold unconditionally without
  restricting `2 a b`, and `2 a b = 1` forces `W' = 0` whenever the ambient metric has negative
  inertia index `2`.
* For tangential lightlike hypersurfaces (`η(ξ) = 0`), the transversal pairing `a = η(N)` vanishes
  if and only if the chosen screen distribution contains the Reeb field (`ζ ∈ S(TM)`). While such
  a `φ`-adapted screen always exists fiberwise when `ζ` is tangent, for an arbitrary `φ`-adapted
  screen `L` is still inascreen with `a = 0 ↔ ζ ∈ S(TM)` (`↔ ζ ∈ D'`).
* The Section 3 corollary classifying hypersurfaces with `φ`-invariant `D'` holds pointwise at
  every `x : M` (`dPrimeSubspace_φ_invariant_at_or`), and holds globally on connected hypersurfaces
  (`isAscreen_or_isTangential_of_dPrimeSubspace_φ_invariant`); a disconnected hypersurface can be
  ascreen on one component and tangential with `ζ ∈ D'` on another.
-/

public section

noncomputable section

open Bundle ContactGeometry FiberBundle Filter Function Manifold Module PseudoRiemannian
  Set TauCeti.AlmostContactStructure TauCeti.Manifold Topology
open scoped ContDiff Manifold

namespace Papers.arxiv_2404_00037

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H_M : Type*} [TopologicalSpace H_M] {I : ModelWithCorners ℝ E H_M}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H_M' : Type*} [TopologicalSpace H_M'] {I' : ModelWithCorners ℝ E' H_M'}
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace H_M' M'] [IsManifold I' ∞ M']
  {M : Type*} [TopologicalSpace M] [ChartedSpace H_M M] [IsManifold I ∞ M]

/-! ### 1. Invariance of `D'` -/

/-- For every `x : M`, `φ(D'_x)` lies inside `L.ambientScreenSubspace x`. -/
theorem map_dPrimeSubspace_φ_le_ambientScreenSubspace
    (S : PseudoAlmostContactMetricStructure I' M')
    (L : LightlikeHypersurface I I' S.metric M) (x : M) :
    (dPrimeSubspace S L x).map (S.φ (L.immersion x)) ≤ L.ambientScreenSubspace x := by
  have := VectorBundle.finiteDimensional ℝ E' (TangentSpace I') (L.immersion x)
  rintro _ ⟨X', hX', rfl⟩
  obtain ⟨hX'_orth, _⟩ := (mem_dPrimeSubspace_iff S L x).mp hX'
  suffices hmem : S.φ (L.immersion x) X' ∈
      (S.metric (L.immersion x)).toBilinForm.orthogonal
        ((S.metric (L.immersion x)).toBilinForm.orthogonal (L.ambientScreenSubspace x)) by
    rwa [(S.metric (L.immersion x)).toBilinForm.orthogonal_orthogonal
      (S.metric.nondegenerate _) (S.metric.symm _).isRefl] at hmem
  rw [← (L.isScreenSubspace x).sup_normal_transversal_eq_orthogonal_screen,
    ← L.normalSubspace_def, ← L.transversalSubspace_def, LinearMap.BilinForm.mem_orthogonal_iff]
  intro y hy
  obtain ⟨n, hn, t, ht, rfl⟩ := Submodule.mem_sup.mp hy
  have hn_φ : S.metric (L.immersion x) n (S.φ (L.immersion x) X') = 0 := by
    rw [S.metric_φ_right]
    refine neg_eq_zero.mpr (hX'_orth _ ?_)
    rw [phiRadTransSubspace_def]
    exact Submodule.mem_sup_left (Submodule.mem_map_of_mem hn)
  have ht_φ : S.metric (L.immersion x) t (S.φ (L.immersion x) X') = 0 := by
    rw [S.metric_φ_right]
    refine neg_eq_zero.mpr (hX'_orth _ ?_)
    rw [phiRadTransSubspace_def]
    exact Submodule.mem_sup_right (Submodule.mem_map_of_mem ht)
  change S.metric (L.immersion x) (n + t) (S.φ (L.immersion x) X') = 0
  rw [map_add, add_apply, hn_φ, ht_φ, add_zero]

/-- Pointwise characterization of `φ`-invariance of `D'_x`: under `IsScreenPhiAdapted S L`,
`φ(D'_x) ≤ D'_x` if and only if either `reebNormalVec = 0 ∧ reebTransversalVec = 0` or
`reebScreenVec = 0`. -/
theorem dPrimeSubspace_φ_invariant_iff
    {S : PseudoAlmostContactMetricStructure I' M'}
    {L : LightlikeHypersurface I I' S.metric M} (hφS : IsScreenPhiAdapted S L) (x : M) :
    (dPrimeSubspace S L x).map (S.φ (L.immersion x)) ≤ dPrimeSubspace S L x ↔
      (reebNormalVec S L x = 0 ∧ reebTransversalVec S L x = 0) ∨ reebScreenVec S L x = 0 := by
  have := VectorBundle.finiteDimensional ℝ E' (TangentSpace I') (L.immersion x)
  obtain ⟨ξ, hξ', hξ0⟩ := (L.isLightlikeHyperplane x).exists_ne_zero_mem_orthogonal
  have hξ : ξ ∈ L.normalSubspace x := by rwa [L.normalSubspace_def]
  have hN0 : L.transversalVec x ξ ≠ 0 := by
    rw [L.transversalVec_def]
    exact (L.isScreenSubspace x).lightlikeTransversalVec_ne_zero hξ' hξ0
  have hnorm_eq := reebNormalVec_eq_smul S L x hξ hξ0
  have htrans_eq := reebTransversalVec_eq_smul S L x hξ hξ0
  have hφξ_rad : S.φ (L.immersion x) ξ ∈ phiRadTransSubspace S L x := by
    rw [phiRadTransSubspace_eq_sup_span S L x hξ hξ0]
    exact Submodule.mem_sup_left (Submodule.mem_span_singleton_self _)
  have hφN_rad : S.φ (L.immersion x) (L.transversalVec x ξ) ∈ phiRadTransSubspace S L x := by
    rw [phiRadTransSubspace_eq_sup_span S L x hξ hξ0]
    exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
  have hpair_N : ∀ X' ∈ dPrimeSubspace S L x,
      S.metric (L.immersion x) (S.φ (L.immersion x) (L.transversalVec x ξ))
        (S.φ (L.immersion x) X') =
      -S.η (L.immersion x) (L.transversalVec x ξ) * S.η (L.immersion x) X' := by
    intro X' hX'
    have hX'N : S.metric (L.immersion x) (L.transversalVec x ξ) X' = 0 := by
      rw [L.transversalVec_def]
      exact ((L.isScreenSubspace x).lightlikeTransversalVec_spec hξ' hξ0).2.2 X'
        ((mem_dPrimeSubspace_iff S L x).mp hX').2
    rw [S.metric_φ_φ', hX'N, zero_sub, neg_mul]
  have hpair_ξ : ∀ X' ∈ dPrimeSubspace S L x,
      S.metric (L.immersion x) (S.φ (L.immersion x) ξ) (S.φ (L.immersion x) X') =
        -S.η (L.immersion x) ξ * S.η (L.immersion x) X' := by
    intro X' hX'
    have hX'ξ : S.metric (L.immersion x) ξ X' = 0 :=
      (L.isScreenSubspace x).apply_eq_zero_of_mem_orthogonal_of_mem_screen hξ'
        ((mem_dPrimeSubspace_iff S L x).mp hX').2
    rw [S.metric_φ_φ', hX'ξ, zero_sub, neg_mul]
  constructor
  · intro hInv
    by_cases hab0 : S.η (L.immersion x) (L.transversalVec x ξ) = 0 ∧ S.η (L.immersion x) ξ = 0
    · left
      rw [hnorm_eq, htrans_eq, hab0.1, hab0.2, zero_smul, zero_smul]
      exact ⟨rfl, rfl⟩
    · right
      have hab_or : S.η (L.immersion x) (L.transversalVec x ξ) ≠ 0 ∨ S.η (L.immersion x) ξ ≠ 0 :=
        by tauto
      have hηX' : ∀ X' ∈ dPrimeSubspace S L x, S.η (L.immersion x) X' = 0 := by
        intro X' hX'
        have hφX' := (mem_dPrimeSubspace_iff S L x).mp (hInv (Submodule.mem_map_of_mem hX'))
        rcases hab_or with ha0 | hb0
        · exact (mul_eq_zero.mp ((hpair_N X' hX').symm.trans (hφX'.1 _ hφN_rad))).resolve_left
            (neg_ne_zero.mpr ha0)
        · exact (mul_eq_zero.mp ((hpair_ξ X' hX').symm.trans (hφX'.1 _ hφξ_rad))).resolve_left
            (neg_ne_zero.mpr hb0)
      let S_sub := L.ambientScreenSubspace x
      let B_S : LinearMap.BilinForm ℝ S_sub :=
        (S.metric (L.immersion x)).toBilinForm.restrict S_sub
      have hB_S_symm : B_S.IsSymm := ⟨fun u v ↦ S.metric.apply_comm (L.immersion x) u v⟩
      let L_S : Submodule ℝ S_sub := (phiRadTransSubspace S L x).comap S_sub.subtype
      let W_S : S_sub := ⟨reebScreenVec S L x, reebScreenVec_mem_ambientScreenSubspace S L x⟩
      have hW_double_orth : W_S ∈ B_S.orthogonal (B_S.orthogonal L_S) := by
        rw [LinearMap.BilinForm.mem_orthogonal_iff]
        intro ⟨z, hzS⟩ hz_orth
        have hz_dPrime : z ∈ dPrimeSubspace S L x := by
          rw [mem_dPrimeSubspace_iff]
          refine ⟨fun u hu ↦ ?_, hzS⟩
          exact LinearMap.BilinForm.mem_orthogonal_iff.mp hz_orth
            ⟨u, phiRadTransSubspace_le_ambientScreenSubspace hφS x hu⟩ hu
        change S.metric (L.immersion x) z (reebScreenVec S L x) = 0
        rw [← η_eq_metric_reebScreenVec_of_mem_ambientScreenSubspace S L x hzS]
        exact hηX' z hz_dPrime
      rw [B_S.orthogonal_orthogonal (L.isScreenSubspace x).nondegenerate_restrict_screen
        hB_S_symm.isRefl L_S] at hW_double_orth
      have hW_in_rad : reebScreenVec S L x ∈ phiRadTransSubspace S L x := hW_double_orth
      rw [phiRadTransSubspace_eq_sup_span S L x hξ hξ0] at hW_in_rad
      obtain ⟨u₁, hu₁, u₂, hu₂, hW_eq⟩ := Submodule.mem_sup.mp hW_in_rad
      obtain ⟨c₁, rfl⟩ := Submodule.mem_span_singleton.mp hu₁
      obtain ⟨c₂, rfl⟩ := Submodule.mem_span_singleton.mp hu₂
      have hW_dPrime := (mem_dPrimeSubspace_iff S L x).mp (reebScreenVec_mem_dPrimeSubspace hφS x)
      have hp₁ : S.metric (L.immersion x)
          (c₁ • S.φ (L.immersion x) ξ + c₂ • S.φ (L.immersion x) (L.transversalVec x ξ))
          (S.φ (L.immersion x) ξ) = 0 := by
        rw [hW_eq, S.metric.apply_comm]; exact hW_dPrime.1 _ hφξ_rad
      have hp₂ : S.metric (L.immersion x)
          (c₁ • S.φ (L.immersion x) ξ + c₂ • S.φ (L.immersion x) (L.transversalVec x ξ))
          (S.φ (L.immersion x) (L.transversalVec x ξ)) = 0 := by
        rw [hW_eq, S.metric.apply_comm]; exact hW_dPrime.1 _ hφN_rad
      by_cases h2ab : 2 * reebAB S L x ≠ 1
      · obtain ⟨hc₁0, hc₂0⟩ := coeff_eq_zero_of_phiRadTrans_pairings S L x h2ab hξ hξ0 hp₁ hp₂
        rw [← hW_eq, hc₁0, hc₂0, zero_smul, zero_smul, add_zero]
      · push Not at h2ab
        let a := S.η (L.immersion x) (L.transversalVec x ξ)
        let b := S.η (L.immersion x) ξ
        have hab2 : 2 * a * b = 1 := by
          have hmul := reebAB_eq_mul S L x hξ hξ0
          dsimp only [a, b]; linarith
        have ha_ne : a ≠ 0 := fun ha0 ↦ by rw [ha0, mul_zero, zero_mul] at hab2; norm_num at hab2
        have hself_ξ : S.metric (L.immersion x) (S.φ (L.immersion x) ξ)
            (S.φ (L.immersion x) ξ) = -b ^ 2 := metric_φ_rad_self S L x hξ
        have hcross : S.metric (L.immersion x) (S.φ (L.immersion x) (L.transversalVec x ξ))
            (S.φ (L.immersion x) ξ) = 1 - a * b := by
          rw [S.metric.apply_comm, metric_φ_rad_φ_transversalVec S L x hξ hξ0,
            reebAB_eq_mul S L x hξ hξ0]
        simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, hself_ξ, hcross] at hp₁
        have h1ab : 1 - a * b = 1 / 2 := by linarith
        rw [h1ab] at hp₁
        have hbc : c₂ = 2 * b ^ 2 * c₁ := by linear_combination 2 * hp₁
        have hc₂_eq : c₂ = (c₁ / a) * b := by
          apply mul_left_cancel₀ ha_ne
          calc
            a * c₂ = (2 * a * b) * b * c₁ := by rw [hbc]; ring
            _ = c₁ * b := by rw [hab2]; ring
            _ = a * ((c₁ / a) * b) := by field_simp [ha_ne]
        have hW_smul : reebScreenVec S L x =
            (c₁ / a) • (a • S.φ (L.immersion x) ξ +
              b • S.φ (L.immersion x) (L.transversalVec x ξ)) := by
          rw [← hW_eq, hc₂_eq, smul_add, smul_smul, smul_smul, div_mul_cancel₀ c₁ ha_ne]
        have hφζ : S.φ (L.immersion x) (reebScreenVec S L x) +
            (a • S.φ (L.immersion x) ξ + b • S.φ (L.immersion x) (L.transversalVec x ξ)) = 0 := by
          have h0 : S.φ (L.immersion x) (S.ξ (L.immersion x)) = 0 := S.φ_ξ _
          rw [reeb_eq_add S L x, hnorm_eq, htrans_eq, map_add, map_add, map_smul, map_smul] at h0
          simpa [a, b, add_assoc] using h0
        have hW_rel : reebScreenVec S L x +
            (c₁ / a) • S.φ (L.immersion x) (reebScreenVec S L x) = 0 := by
          have hneg : a • S.φ (L.immersion x) ξ +
              b • S.φ (L.immersion x) (L.transversalVec x ξ) =
              -S.φ (L.immersion x) (reebScreenVec S L x) :=
            eq_neg_of_add_eq_zero_right hφζ
          calc
            reebScreenVec S L x + (c₁ / a) • S.φ (L.immersion x) (reebScreenVec S L x) =
                (c₁ / a) • (a • S.φ (L.immersion x) ξ +
                  b • S.φ (L.immersion x) (L.transversalVec x ξ)) +
                  (c₁ / a) • S.φ (L.immersion x) (reebScreenVec S L x) := by rw [hW_smul]
            _ = -((c₁ / a) • S.φ (L.immersion x) (reebScreenVec S L x)) +
                  (c₁ / a) • S.φ (L.immersion x) (reebScreenVec S L x) := by
              rw [hneg, smul_neg]
            _ = 0 := neg_add_cancel _
        have hlin_dep : (1 : ℝ) • reebScreenVec S L x +
            (c₁ / a) • S.φ (L.immersion x) (reebScreenVec S L x) = 0 := by
          rwa [one_smul]
        have hW_null : S.metric (L.immersion x) (reebScreenVec S L x) (reebScreenVec S L x) = 0 :=
          by linarith [metric_reebScreenVec_self_add_two_mul_reebAB S L x]
        by_contra hW_ne
        have hli := (S.isPseudoMetric (L.immersion x)).linearIndependent_pair_φ_of_null
          hW_ne hW_null
        have h10 : (1 : ℝ) = 0 := by
          simpa using Fintype.linearIndependent_iff.mp hli ![1, c₁ / a]
            (by simpa [Fin.sum_univ_two, S.φ_def] using hlin_dep) 0
        exact one_ne_zero h10
  · intro hOr
    rintro _ ⟨X', hX', rfl⟩
    rw [mem_dPrimeSubspace_iff]
    refine ⟨fun u hu ↦ ?_,
      map_dPrimeSubspace_φ_le_ambientScreenSubspace S L x (Submodule.mem_map_of_mem hX')⟩
    rw [phiRadTransSubspace_eq_sup_span S L x hξ hξ0] at hu
    obtain ⟨u₁, hu₁, u₂, hu₂, rfl⟩ := Submodule.mem_sup.mp hu
    obtain ⟨d₁, rfl⟩ := Submodule.mem_span_singleton.mp hu₁
    obtain ⟨d₂, rfl⟩ := Submodule.mem_span_singleton.mp hu₂
    have hX'mem : X' ∈ dPrimeSubspace S L x := hX'
    rcases hOr with ⟨hn0, ht0⟩ | hW0
    · have ha0 : S.η (L.immersion x) (L.transversalVec x ξ) = 0 :=
        (smul_eq_zero.mp (hnorm_eq.symm.trans hn0)).resolve_right hξ0
      have hb0 : S.η (L.immersion x) ξ = 0 :=
        (smul_eq_zero.mp (htrans_eq.symm.trans ht0)).resolve_right hN0
      simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul,
        hpair_ξ X' hX'mem, hpair_N X' hX'mem, ha0, hb0, neg_zero, zero_mul, mul_zero, add_zero]
    · have hη0 : S.η (L.immersion x) X' = 0 := by
        rw [η_eq_metric_reebScreenVec_of_mem_ambientScreenSubspace S L x
          ((mem_dPrimeSubspace_iff S L x).mp hX'mem).2, hW0, map_zero]
      simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul,
        hpair_ξ X' hX'mem, hpair_N X' hX'mem, hη0, mul_zero, add_zero]

/-- Coordinate `ξ`-frame form of `dPrimeSubspace_φ_invariant_iff` in terms of `η(N)` and `η(ξ)`. -/
theorem dPrimeSubspace_φ_invariant_iff_η
    {S : PseudoAlmostContactMetricStructure I' M'}
    {L : LightlikeHypersurface I I' S.metric M} (hφS : IsScreenPhiAdapted S L) (x : M)
    {ξ : TangentSpace I' (L.immersion x)} (hξ : ξ ∈ L.normalSubspace x) (hξ0 : ξ ≠ 0) :
    (dPrimeSubspace S L x).map (S.φ (L.immersion x)) ≤ dPrimeSubspace S L x ↔
      (S.η (L.immersion x) (L.transversalVec x ξ) = 0 ∧ S.η (L.immersion x) ξ = 0) ∨
        reebScreenVec S L x = 0 := by
  have := VectorBundle.finiteDimensional ℝ E' (TangentSpace I') (L.immersion x)
  have hξ' : ξ ∈ (S.metric (L.immersion x)).toBilinForm.orthogonal (L.tangentSubspace x) := by
    rwa [← L.normalSubspace_def]
  have hN0 : L.transversalVec x ξ ≠ 0 := by
    rw [L.transversalVec_def]
    exact (L.isScreenSubspace x).lightlikeTransversalVec_ne_zero hξ' hξ0
  rw [dPrimeSubspace_φ_invariant_iff hφS x, reebNormalVec_eq_smul S L x hξ hξ0,
    reebTransversalVec_eq_smul S L x hξ hξ0, smul_eq_zero_iff_left hξ0, smul_eq_zero_iff_left hN0]

/-! ### 2. Ascreen Hypersurfaces and the Structure-Vector Dichotomy -/

/-- A lightlike hypersurface `L` is **ascreen** with respect to `S` if the ambient structure vector
field `S.ξ` lies in `TM⊥ ⊕ tr(TM)` at every point `x : M`. -/
def IsAscreen (S : PseudoAlmostContactMetricStructure I' M')
    (L : LightlikeHypersurface I I' S.metric M) : Prop :=
  ∀ x : M, S.ξ (L.immersion x) ∈ L.normalSubspace x ⊔ L.transversalSubspace x

/-- Explicit unfolding of `IsAscreen`. -/
theorem isAscreen_def (S : PseudoAlmostContactMetricStructure I' M')
    (L : LightlikeHypersurface I I' S.metric M) :
    IsAscreen S L ↔
      ∀ x : M, S.ξ (L.immersion x) ∈ L.normalSubspace x ⊔ L.transversalSubspace x :=
  Iff.rfl

@[simp, grind =]
theorem isAscreen_iff (S : PseudoAlmostContactMetricStructure I' M')
    (L : LightlikeHypersurface I I' S.metric M) :
    IsAscreen S L ↔
      ∀ x : M, S.ξ (L.immersion x) ∈ L.normalSubspace x ⊔ L.transversalSubspace x :=
  Iff.rfl

/-- Pointwise equivalence: `S.ξ (L.immersion x) ∈ TM⊥ ⊕ tr(TM)` if and only if
`reebScreenVec S L x = 0`. -/
theorem reeb_mem_normal_sup_transversal_iff_reebScreenVec_eq_zero
    (S : PseudoAlmostContactMetricStructure I' M')
    (L : LightlikeHypersurface I I' S.metric M) (x : M) :
    S.ξ (L.immersion x) ∈ L.normalSubspace x ⊔ L.transversalSubspace x ↔
      reebScreenVec S L x = 0 := by
  have := VectorBundle.finiteDimensional ℝ E' (TangentSpace I') (L.immersion x)
  rw [L.normalSubspace_def, L.transversalSubspace_def,
    (L.isScreenSubspace x).sup_normal_transversal_eq_orthogonal_screen, reebScreenVec_def,
    Submodule.projection_apply_eq_zero_iff]

/-- `L` is ascreen if and only if `reebScreenVec S L x = 0` at every point `x : M`. -/
theorem isAscreen_iff_reebScreenVec_eq_zero (S : PseudoAlmostContactMetricStructure I' M')
    (L : LightlikeHypersurface I I' S.metric M) :
    IsAscreen S L ↔ ∀ x : M, reebScreenVec S L x = 0 :=
  forall_congr' (reeb_mem_normal_sup_transversal_iff_reebScreenVec_eq_zero S L)

/-- On any ascreen lightlike hypersurface, `2 * reebAB S L x = 1` at every point `x : M`. -/
theorem IsAscreen.two_mul_reebAB_eq_one {S : PseudoAlmostContactMetricStructure I' M'}
    {L : LightlikeHypersurface I I' S.metric M} (hA : IsAscreen S L) (x : M) :
    2 * reebAB S L x = 1 :=
  two_mul_reebAB_eq_one_of_reebScreenVec_eq_zero S L x
    ((isAscreen_iff_reebScreenVec_eq_zero S L).mp hA x)

/-- On any ascreen lightlike hypersurface, both `reebNormalVec` and `reebTransversalVec` are
nowhere zero. -/
theorem IsAscreen.reebNormalVec_ne_zero_and_reebTransversalVec_ne_zero
    {S : PseudoAlmostContactMetricStructure I' M'}
    {L : LightlikeHypersurface I I' S.metric M} (hA : IsAscreen S L) (x : M) :
    reebNormalVec S L x ≠ 0 ∧ reebTransversalVec S L x ≠ 0 := by
  have h2ab := hA.two_mul_reebAB_eq_one x
  refine ⟨fun hn0 ↦ ?_, fun ht0 ↦ ?_⟩
  · rw [reebAB_def, hn0, map_zero, zero_apply, mul_zero] at h2ab; exact zero_ne_one h2ab
  · rw [reebAB_def, ht0, map_zero, mul_zero] at h2ab; exact zero_ne_one h2ab

/-- Every ascreen lightlike hypersurface automatically has a `φ`-adapted screen distribution. -/
theorem IsAscreen.isScreenPhiAdapted {S : PseudoAlmostContactMetricStructure I' M'}
    {L : LightlikeHypersurface I I' S.metric M} (hA : IsAscreen S L) :
    IsScreenPhiAdapted S L := by
  rw [isScreenPhiAdapted_iff]
  intro x
  have := VectorBundle.finiteDimensional ℝ E' (TangentSpace I') (L.immersion x)
  rintro _ ⟨n, hn, rfl⟩
  suffices hmem : S.φ (L.immersion x) n ∈
      (S.metric (L.immersion x)).toBilinForm.orthogonal
        ((S.metric (L.immersion x)).toBilinForm.orthogonal (L.ambientScreenSubspace x)) by
    rwa [(S.metric (L.immersion x)).toBilinForm.orthogonal_orthogonal
      (S.metric.nondegenerate _) (S.metric.symm _).isRefl] at hmem
  have hW0 : reebScreenVec S L x = 0 := (isAscreen_iff_reebScreenVec_eq_zero S L).mp hA x
  have hζ_eq : S.ξ (L.immersion x) = reebNormalVec S L x + reebTransversalVec S L x := by
    simpa [hW0] using reeb_eq_add S L x
  obtain ⟨ξ, hξ', hξ0⟩ := (L.isLightlikeHyperplane x).exists_ne_zero_mem_orthogonal
  have hξ : ξ ∈ L.normalSubspace x := by rwa [L.normalSubspace_def]
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp
    (((L.isLightlikeHyperplane x).orthogonal_eq_span_singleton hξ' hξ0) ▸
      (by rwa [← L.normalSubspace_def] :
        n ∈ (S.metric (L.immersion x)).toBilinForm.orthogonal (L.tangentSubspace x)))
  have h2ab := hA.two_mul_reebAB_eq_one x
  have hb_ne : S.η (L.immersion x) ξ ≠ 0 := fun hb0 ↦ by
    rw [reebAB_eq_mul S L x hξ hξ0, hb0, mul_zero, mul_zero] at h2ab; exact zero_ne_one h2ab
  rw [← (L.isScreenSubspace x).sup_normal_transversal_eq_orthogonal_screen,
    (L.isLightlikeHyperplane x).orthogonal_eq_span_singleton hξ' hξ0,
    (L.isScreenSubspace x).lightlikeTransversalSubspace_eq_span hξ' hξ0,
    LinearMap.BilinForm.mem_orthogonal_iff]
  intro y hy
  obtain ⟨u₁, hu₁, u₂, hu₂, rfl⟩ := Submodule.mem_sup.mp hy
  obtain ⟨d₁, rfl⟩ := Submodule.mem_span_singleton.mp hu₁
  obtain ⟨d₂, rfl⟩ := Submodule.mem_span_singleton.mp hu₂
  have hξ_φξ : S.metric (L.immersion x) ξ (S.φ (L.immersion x) ξ) = 0 := S.metric_self_φ _ ξ
  have hN_φξ : S.metric (L.immersion x) ((L.isScreenSubspace x).lightlikeTransversalVec ξ)
      (S.φ (L.immersion x) ξ) = 0 := by
    have h0 : S.metric (L.immersion x) (S.ξ (L.immersion x)) (S.φ (L.immersion x) ξ) = 0 := by
      rw [S.metric_ξ_apply, S.η_φ]
    rw [hζ_eq, reebNormalVec_eq_smul S L x hξ hξ0, reebTransversalVec_eq_smul S L x hξ hξ0,
      L.transversalVec_def, map_add, map_smul, map_smul, add_apply, smul_apply, smul_apply,
      smul_eq_mul, smul_eq_mul, hξ_φξ, mul_zero, zero_add] at h0
    exact (mul_eq_zero.mp h0).resolve_left hb_ne
  change S.metric (L.immersion x)
    (d₁ • ξ + d₂ • (L.isScreenSubspace x).lightlikeTransversalVec ξ)
    (S.φ (L.immersion x) (c • ξ)) = 0
  simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, hξ_φξ, hN_φξ, mul_zero,
    add_zero]

/-- On any ascreen lightlike hypersurface, `D'` is `φ`-invariant at every point `x : M`. -/
theorem IsAscreen.dPrimeSubspace_φ_invariant {S : PseudoAlmostContactMetricStructure I' M'}
    {L : LightlikeHypersurface I I' S.metric M} (hA : IsAscreen S L) (x : M) :
    (dPrimeSubspace S L x).map (S.φ (L.immersion x)) ≤ dPrimeSubspace S L x :=
  (dPrimeSubspace_φ_invariant_iff hA.isScreenPhiAdapted x).mpr
    (Or.inr ((isAscreen_iff_reebScreenVec_eq_zero S L).mp hA x))

/-- Characterization of ascreen lightlike hypersurfaces (Jin): `L` is ascreen if and only if
`φ(TM⊥) = φ(tr(TM))` at every point `x : M` (valid unconditionally without assuming
`IsScreenPhiAdapted`). -/
theorem isAscreen_iff_map_normalSubspace_φ_eq_map_transversalSubspace_φ
    (S : PseudoAlmostContactMetricStructure I' M')
    (L : LightlikeHypersurface I I' S.metric M) :
    IsAscreen S L ↔
      ∀ x : M, (L.normalSubspace x).map (S.φ (L.immersion x)) =
        (L.transversalSubspace x).map (S.φ (L.immersion x)) := by
  rw [isAscreen_iff_reebScreenVec_eq_zero S L]
  refine forall_congr' fun x ↦ ?_
  have := VectorBundle.finiteDimensional ℝ E' (TangentSpace I') (L.immersion x)
  obtain ⟨ξ, hξ', hξ0⟩ := (L.isLightlikeHyperplane x).exists_ne_zero_mem_orthogonal
  have hξ : ξ ∈ L.normalSubspace x := by rwa [L.normalSubspace_def]
  have hspan_ξ : (L.normalSubspace x).map (S.φ (L.immersion x)) = ℝ ∙ S.φ (L.immersion x) ξ := by
    rw [L.normalSubspace_def, (L.isLightlikeHyperplane x).orthogonal_eq_span_singleton hξ' hξ0,
      Submodule.map_span, Set.image_singleton]
  have hspan_N : (L.transversalSubspace x).map (S.φ (L.immersion x)) =
      ℝ ∙ S.φ (L.immersion x) (L.transversalVec x ξ) := by
    rw [L.transversalSubspace_def,
      (L.isScreenSubspace x).lightlikeTransversalSubspace_eq_span hξ' hξ0,
      ← L.transversalVec_def x ξ, Submodule.map_span, Set.image_singleton]
  constructor
  · intro hW0
    have h2ab := two_mul_reebAB_eq_one_of_reebScreenVec_eq_zero S L x hW0
    have ha_ne : S.η (L.immersion x) (L.transversalVec x ξ) ≠ 0 := fun ha0 ↦ by
      rw [reebAB_eq_mul S L x hξ hξ0, ha0, zero_mul, mul_zero] at h2ab; exact zero_ne_one h2ab
    have h0 : S.φ (L.immersion x) (S.ξ (L.immersion x)) = 0 := S.φ_ξ _
    rw [reeb_eq_reebScreenVec_add_smul S L x hξ hξ0, hW0, zero_add, map_add, map_smul, map_smul]
      at h0
    have hφξ_eq : S.φ (L.immersion x) ξ =
        (-(S.η (L.immersion x) ξ / S.η (L.immersion x) (L.transversalVec x ξ))) •
          S.φ (L.immersion x) (L.transversalVec x ξ) := by
      have h1 : S.η (L.immersion x) (L.transversalVec x ξ) • S.φ (L.immersion x) ξ =
          (-S.η (L.immersion x) ξ) • S.φ (L.immersion x) (L.transversalVec x ξ) := by
        rw [neg_smul]; exact eq_neg_of_add_eq_zero_left h0
      calc
        S.φ (L.immersion x) ξ =
            (S.η (L.immersion x) (L.transversalVec x ξ))⁻¹ •
              (S.η (L.immersion x) (L.transversalVec x ξ) • S.φ (L.immersion x) ξ) := by
          rw [smul_smul, inv_mul_cancel₀ ha_ne, one_smul]
        _ = (S.η (L.immersion x) (L.transversalVec x ξ))⁻¹ •
              ((-S.η (L.immersion x) ξ) • S.φ (L.immersion x) (L.transversalVec x ξ)) := by rw [h1]
        _ = (-(S.η (L.immersion x) ξ / S.η (L.immersion x) (L.transversalVec x ξ))) •
              S.φ (L.immersion x) (L.transversalVec x ξ) := by rw [smul_smul]; ring_nf
    have hle : (L.normalSubspace x).map (S.φ (L.immersion x)) ≤
        (L.transversalSubspace x).map (S.φ (L.immersion x)) := by
      rw [hspan_ξ, hspan_N, Submodule.span_le, Set.singleton_subset_iff, hφξ_eq]
      exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
    exact Submodule.eq_of_le_of_finrank_eq hle
      ((finrank_map_normalSubspace_φ S L x).trans (finrank_map_transversalSubspace_φ S L x).symm)
  · intro heq
    have hφξ_in : S.φ (L.immersion x) ξ ∈ ℝ ∙ S.φ (L.immersion x) (L.transversalVec x ξ) := by
      rw [← hspan_N, ← heq, hspan_ξ]; exact Submodule.mem_span_singleton_self _
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hφξ_in
    have hφ2 := congrArg (S.φ (L.immersion x)) hc.symm
    simp only [map_smul, S.φ_apply_φ, smul_add, smul_neg, smul_smul] at hφ2
    let r₀ : ℝ := c * S.η (L.immersion x) (L.transversalVec x ξ) - S.η (L.immersion x) ξ
    have hcomb : r₀ • S.ξ (L.immersion x) =
        (-(1 : ℝ)) • ξ + c • L.transversalVec x ξ := by
      dsimp only [r₀]
      calc
        (c * S.η (L.immersion x) (L.transversalVec x ξ) - S.η (L.immersion x) ξ) •
            S.ξ (L.immersion x) =
          (-(c • L.transversalVec x ξ) +
              (c * S.η (L.immersion x) (L.transversalVec x ξ)) • S.ξ (L.immersion x)) -
            (-ξ + S.η (L.immersion x) ξ • S.ξ (L.immersion x)) +
            ((-(1 : ℝ)) • ξ + c • L.transversalVec x ξ) := by module
        _ = (-ξ + S.η (L.immersion x) ξ • S.ξ (L.immersion x)) -
            (-ξ + S.η (L.immersion x) ξ • S.ξ (L.immersion x)) +
            ((-(1 : ℝ)) • ξ + c • L.transversalVec x ξ) := by rw [← hφ2]
        _ = (-(1 : ℝ)) • ξ + c • L.transversalVec x ξ := by abel
    have hr_ne : r₀ ≠ 0 := by
      intro hr0
      have h0 : (-(1 : ℝ)) • ξ + c • L.transversalVec x ξ = 0 := by simpa [hr0] using hcomb.symm
      have hn_mem : (-(1 : ℝ)) • ξ ∈ L.normalSubspace x := (L.normalSubspace x).smul_mem _ hξ
      have ht_mem : -(c • L.transversalVec x ξ) ∈ L.transversalSubspace x := by
        rw [L.transversalSubspace_def,
          (L.isScreenSubspace x).lightlikeTransversalSubspace_eq_span hξ' hξ0,
          ← L.transversalVec_def x ξ]
        exact (ℝ ∙ L.transversalVec x ξ).neg_mem
          (Submodule.smul_mem _ c (Submodule.mem_span_singleton_self _))
      have heq_nt : (-(1 : ℝ)) • ξ = -(c • L.transversalVec x ξ) := eq_neg_of_add_eq_zero_left h0
      have hdisj := (L.isScreenSubspace x).disjoint_normal_transversal
      rw [← L.normalSubspace_def, ← L.transversalSubspace_def] at hdisj
      have hξ_zero : (-(1 : ℝ)) • ξ = 0 :=
        Submodule.disjoint_def.mp hdisj _ hn_mem (heq_nt ▸ ht_mem)
      exact hξ0 ((smul_eq_zero.mp hξ_zero).resolve_left (by norm_num))
    have hζ_mem : S.ξ (L.immersion x) ∈ L.normalSubspace x ⊔ L.transversalSubspace x := by
      have hsmul_mem : r₀ • S.ξ (L.immersion x) ∈ L.normalSubspace x ⊔ L.transversalSubspace x := by
        rw [hcomb]
        refine Submodule.add_mem_sup ((L.normalSubspace x).smul_mem _ hξ) ?_
        rw [L.transversalSubspace_def,
          (L.isScreenSubspace x).lightlikeTransversalSubspace_eq_span hξ' hξ0,
          ← L.transversalVec_def x ξ]
        exact Submodule.smul_mem _ c (Submodule.mem_span_singleton_self _)
      have hinv := (L.normalSubspace x ⊔ L.transversalSubspace x).smul_mem r₀⁻¹ hsmul_mem
      rwa [inv_smul_smul₀ hr_ne] at hinv
    exact (reeb_mem_normal_sup_transversal_iff_reebScreenVec_eq_zero S L x).mp hζ_mem

/-- Pointwise structure-vector-field dichotomy at `x : M`: under `IsScreenPhiAdapted S L`,
`S.ξ (L.immersion x)` satisfies exclusively either
`ζ = reebNormalVec + reebTransversalVec` with `reebScreenVec = 0`, or
`ζ = reebScreenVec + reebNormalVec + reebTransversalVec` with `0 ≠ reebScreenVec ∈ D'_x`. -/
theorem reeb_dichotomy_at {S : PseudoAlmostContactMetricStructure I' M'}
    {L : LightlikeHypersurface I I' S.metric M} (hφS : IsScreenPhiAdapted S L) (x : M) :
    Xor
      (S.ξ (L.immersion x) = reebNormalVec S L x + reebTransversalVec S L x ∧
        reebScreenVec S L x = 0)
      (S.ξ (L.immersion x) =
          reebScreenVec S L x + reebNormalVec S L x + reebTransversalVec S L x ∧
        reebScreenVec S L x ∈ dPrimeSubspace S L x ∧
        reebScreenVec S L x ≠ 0) := by
  by_cases h0 : reebScreenVec S L x = 0
  · exact Or.inl ⟨⟨by simpa [h0] using reeb_eq_add S L x, h0⟩, fun ⟨_, _, hne⟩ ↦ hne h0⟩
  · exact Or.inr ⟨⟨reeb_eq_add S L x, reebScreenVec_mem_dPrimeSubspace hφS x, h0⟩,
      fun ⟨_, hzero⟩ ↦ h0 hzero⟩

/-- Coordinate `ξ`-frame form of `reeb_dichotomy_at`. -/
theorem reeb_dichotomy_at_rad {S : PseudoAlmostContactMetricStructure I' M'}
    {L : LightlikeHypersurface I I' S.metric M} (hφS : IsScreenPhiAdapted S L) (x : M)
    {ξ : TangentSpace I' (L.immersion x)} (hξ : ξ ∈ L.normalSubspace x) (hξ0 : ξ ≠ 0) :
    Xor
      (S.ξ (L.immersion x) =
          S.η (L.immersion x) (L.transversalVec x ξ) • ξ +
            S.η (L.immersion x) ξ • L.transversalVec x ξ ∧
        reebScreenVec S L x = 0)
      (S.ξ (L.immersion x) =
          reebScreenVec S L x + S.η (L.immersion x) (L.transversalVec x ξ) • ξ +
            S.η (L.immersion x) ξ • L.transversalVec x ξ ∧
        reebScreenVec S L x ∈ dPrimeSubspace S L x ∧
        reebScreenVec S L x ≠ 0) := by
  rw [← reebNormalVec_eq_smul S L x hξ hξ0, ← reebTransversalVec_eq_smul S L x hξ hξ0]
  exact reeb_dichotomy_at hφS x

/-- Global section dichotomy of `S.ξ ∘ L.immersion`: under `IsScreenPhiAdapted S L`, either `L` is
ascreen (`reebScreenVec` vanishes identically) or the section `x ↦ reebScreenVec S L x` is a
nonvanishing section valued in `D'`. -/
theorem isAscreen_xor_reebScreenVec_ne_zero {S : PseudoAlmostContactMetricStructure I' M'}
    {L : LightlikeHypersurface I I' S.metric M} (hφS : IsScreenPhiAdapted S L) :
    Xor (IsAscreen S L)
      ((fun x ↦ reebScreenVec S L x) ≠ 0 ∧
        ∀ x : M, reebScreenVec S L x ∈ dPrimeSubspace S L x ∧
          S.ξ (L.immersion x) =
            reebScreenVec S L x + reebNormalVec S L x + reebTransversalVec S L x) := by
  by_cases hA : IsAscreen S L
  · exact Or.inl ⟨hA, fun ⟨hne, _⟩ ↦
      hne (funext fun x ↦ (isAscreen_iff_reebScreenVec_eq_zero S L).mp hA x)⟩
  · exact Or.inr ⟨⟨fun hfun0 ↦
      hA ((isAscreen_iff_reebScreenVec_eq_zero S L).mpr fun x ↦ congrFun hfun0 x),
      fun x ↦ ⟨reebScreenVec_mem_dPrimeSubspace hφS x, reeb_eq_add S L x⟩⟩, hA⟩

/-- Index-`2` rigidity: when the ambient semi-Riemannian metric has negative inertia index `2` at
`L.immersion x` (for example on any `5`-dimensional indefinite almost contact metric manifold),
`2 * reebAB S L x = 1` forces `reebScreenVec S L x = 0`. -/
theorem reebScreenVec_eq_zero_of_signature_snd_eq_two_of_two_mul_reebAB_eq_one
    {S : PseudoAlmostContactMetricStructure I' M'}
    {L : LightlikeHypersurface I I' S.metric M} (hφS : IsScreenPhiAdapted S L) (x : M)
    (hsig : (S.metric.signature (L.immersion x)).2 = 2)
    (h2ab : 2 * reebAB S L x = 1) :
    reebScreenVec S L x = 0 := by
  have := VectorBundle.finiteDimensional ℝ E' (TangentSpace I') (L.immersion x)
  let S_sub := L.ambientScreenSubspace x
  let B_S : LinearMap.BilinForm ℝ S_sub := (S.metric (L.immersion x)).toBilinForm.restrict S_sub
  have hsig_screen : sigNeg B_S.toQuadraticMap = 1 := by
    have hshift : (S.metric.signature (L.immersion x)).2 = sigNeg B_S.toQuadraticMap + 1 := by
      rw [ContMDiffNondegenerateMetric.signature_snd]
      exact (L.isScreenSubspace x).sigNeg_toQuadraticMap
    omega
  obtain ⟨ξ, hξ', hξ0⟩ := (L.isLightlikeHyperplane x).exists_ne_zero_mem_orthogonal
  have hξ : ξ ∈ L.normalSubspace x := by rwa [L.normalSubspace_def]
  have hb_ne : S.η (L.immersion x) ξ ≠ 0 := fun hb0 ↦ by
    rw [reebAB_eq_mul S L x hξ hξ0, hb0, mul_zero, mul_zero] at h2ab; exact zero_ne_one h2ab
  let u₀ : S_sub := ⟨S.φ (L.immersion x) ξ,
    (isScreenPhiAdapted_iff S L).mp hφS x (Submodule.mem_map_of_mem hξ)⟩
  have hu₀_neg : B_S u₀ u₀ < 0 := by
    change S.metric (L.immersion x) (S.φ (L.immersion x) ξ) (S.φ (L.immersion x) ξ) < 0
    rw [metric_φ_rad_self S L x hξ]
    exact neg_lt_zero.mpr (sq_pos_of_ne_zero hb_ne)
  have hB_S_symm : B_S.IsSymm := ⟨fun u v ↦ S.metric.apply_comm (L.immersion x) u v⟩
  let U₀ : Submodule ℝ S_sub := ℝ ∙ u₀
  let K₀ : Submodule ℝ S_sub := B_S.orthogonal U₀
  have hCompl : IsCompl U₀ K₀ := B_S.isCompl_span_singleton_orthogonal hu₀_neg.ne
  have hK₀_nd : (B_S.restrict K₀).Nondegenerate :=
    B_S.nondegenerate_restrict_orthogonal_of_isCompl hB_S_symm.isRefl
      (L.isScreenSubspace x).nondegenerate_restrict_screen hCompl
  have hisom : QuadraticMap.Equivalent
      ((B_S.restrict U₀).toQuadraticMap.prod (B_S.restrict K₀).toQuadraticMap)
      B_S.toQuadraticMap := by
    refine ⟨{
      toLinearEquiv := Submodule.prodEquivOfIsCompl U₀ K₀ hCompl
      map_app' := fun ⟨u, v⟩ ↦ ?_ }⟩
    have huv : B_S u v = 0 := LinearMap.BilinForm.mem_orthogonal_iff.mp v.2 u u.2
    have hvu : B_S v u = 0 := hB_S_symm.isRefl.eq_zero huv
    change B_S ((u : S_sub) + (v : S_sub)) ((u : S_sub) + (v : S_sub)) = B_S u u + B_S v v
    simp only [map_add, LinearMap.add_apply, huv, hvu]; ring
  have hU₀_neg : 1 ≤ sigNeg (B_S.restrict U₀).toQuadraticMap := by
    simpa using (B_S.restrict U₀).card_le_sigNeg_toQuadraticMap_of_iIsOrtho
      (v := fun _ : Fin 1 ↦ (⟨u₀, Submodule.mem_span_singleton_self u₀⟩ : U₀))
      (LinearMap.BilinForm.iIsOrtho_def.mpr fun i j hij ↦ absurd (Subsingleton.elim i j) hij)
      (fun _ ↦ hu₀_neg)
  have hK₀_sigNeg : sigNeg (B_S.restrict K₀).toQuadraticMap = 0 := by
    have hprod := hisom.sigNeg_eq
    rw [QuadraticForm.sigNeg_prod, hsig_screen] at hprod; omega
  have hK₀_rad : (B_S.restrict K₀).toQuadraticMap.radical = ⊥ :=
    QuadraticMap.nondegenerate_iff_radical_eq_bot.mp
      (hK₀_nd.toQuadraticMap (LinearMap.BilinForm.isSymm_iff_flip.mp
        ⟨fun u v ↦ S.metric.apply_comm (L.immersion x) u v⟩))
  have hK₀_posDef : (B_S.restrict K₀).toQuadraticMap.PosDef :=
    (QuadraticForm.posDef_iff_sigNeg_eq_zero_and_radical_eq_bot _).mpr ⟨hK₀_sigNeg, hK₀_rad⟩
  have hW_dPrime := (mem_dPrimeSubspace_iff S L x).mp (reebScreenVec_mem_dPrimeSubspace hφS x)
  let wS : S_sub := ⟨reebScreenVec S L x, hW_dPrime.2⟩
  have hwK₀ : wS ∈ K₀ := by
    rw [LinearMap.BilinForm.mem_orthogonal_iff]
    intro y hy
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hy
    change S.metric (L.immersion x) (c • S.φ (L.immersion x) ξ) (reebScreenVec S L x) = 0
    rw [map_smul, smul_apply, smul_eq_mul]
    have hφξ_rad : S.φ (L.immersion x) ξ ∈ phiRadTransSubspace S L x := by
      rw [phiRadTransSubspace_def]
      exact Submodule.mem_sup_left (Submodule.mem_map_of_mem hξ)
    rw [hW_dPrime.1 _ hφξ_rad, mul_zero]
  have hw_null : (B_S.restrict K₀).toQuadraticMap ⟨wS, hwK₀⟩ = 0 := by
    change S.metric (L.immersion x) (reebScreenVec S L x) (reebScreenVec S L x) = 0
    linarith [metric_reebScreenVec_self_add_two_mul_reebAB S L x]
  by_contra hw_ne
  exact (hK₀_posDef ⟨wS, hwK₀⟩
    (fun h0 ↦ hw_ne (congrArg (fun z : K₀ ↦ (z : TangentSpace I' (L.immersion x))) h0))).ne'
    hw_null

/-! ### 3. Tangential and Inascreen Lightlike Hypersurfaces -/

/-- A lightlike hypersurface `L` is **tangential** to the structure vector field `S.ξ` if
`S.ξ (L.immersion x)` lies in `L.tangentSubspace x` at every point `x : M`. -/
def IsTangential (S : PseudoAlmostContactMetricStructure I' M')
    (L : LightlikeHypersurface I I' S.metric M) : Prop :=
  ∀ x : M, S.ξ (L.immersion x) ∈ L.tangentSubspace x

/-- Explicit unfolding of `IsTangential`. -/
theorem isTangential_def (S : PseudoAlmostContactMetricStructure I' M')
    (L : LightlikeHypersurface I I' S.metric M) :
    IsTangential S L ↔ ∀ x : M, S.ξ (L.immersion x) ∈ L.tangentSubspace x :=
  Iff.rfl

@[simp, grind =]
theorem isTangential_iff (S : PseudoAlmostContactMetricStructure I' M')
    (L : LightlikeHypersurface I I' S.metric M) :
    IsTangential S L ↔ ∀ x : M, S.ξ (L.immersion x) ∈ L.tangentSubspace x :=
  Iff.rfl

/-- Pointwise tangency criterion: `S.ξ (L.immersion x) ∈ L.tangentSubspace x` if and only if
`reebTransversalVec S L x = 0`. -/
theorem reeb_mem_tangentSubspace_iff_reebTransversalVec_eq_zero
    (S : PseudoAlmostContactMetricStructure I' M')
    (L : LightlikeHypersurface I I' S.metric M) (x : M) :
    S.ξ (L.immersion x) ∈ L.tangentSubspace x ↔ reebTransversalVec S L x = 0 := by
  rw [reebTransversalVec_def, Submodule.projection_apply_eq_zero_iff]

/-- Negated pointwise tangency criterion: `S.ξ (L.immersion x) ∉ L.tangentSubspace x` if and only
if `reebTransversalVec S L x ≠ 0`. -/
theorem reeb_notMem_tangentSubspace_iff_reebTransversalVec_ne_zero
    (S : PseudoAlmostContactMetricStructure I' M')
    (L : LightlikeHypersurface I I' S.metric M) (x : M) :
    S.ξ (L.immersion x) ∉ L.tangentSubspace x ↔ reebTransversalVec S L x ≠ 0 :=
  (reeb_mem_tangentSubspace_iff_reebTransversalVec_eq_zero S L x).not

/-- Coordinate `ξ`-frame tangency criterion: for `ξ ∈ L.normalSubspace x \ {0}`,
`S.ξ (L.immersion x) ∈ L.tangentSubspace x` if and only if `S.η (L.immersion x) ξ = 0`. -/
theorem reeb_mem_tangentSubspace_iff_η_eq_zero (S : PseudoAlmostContactMetricStructure I' M')
    (L : LightlikeHypersurface I I' S.metric M) (x : M)
    {ξ : TangentSpace I' (L.immersion x)} (hξ : ξ ∈ L.normalSubspace x) (hξ0 : ξ ≠ 0) :
    S.ξ (L.immersion x) ∈ L.tangentSubspace x ↔ S.η (L.immersion x) ξ = 0 := by
  have := VectorBundle.finiteDimensional ℝ E' (TangentSpace I') (L.immersion x)
  have hξ' : ξ ∈ (S.metric (L.immersion x)).toBilinForm.orthogonal (L.tangentSubspace x) := by
    rwa [← L.normalSubspace_def]
  rw [(L.isLightlikeHyperplane x).mem_iff_apply_eq_zero hξ' hξ0,
    ContinuousLinearMap.toBilinForm_apply, S.metric_ξ_apply]

/-- `L` is tangential if and only if `reebTransversalVec S L x = 0` for all `x : M`. -/
theorem isTangential_iff_reebTransversalVec_eq_zero
    (S : PseudoAlmostContactMetricStructure I' M')
    (L : LightlikeHypersurface I I' S.metric M) :
    IsTangential S L ↔ ∀ x : M, reebTransversalVec S L x = 0 :=
  forall_congr' (reeb_mem_tangentSubspace_iff_reebTransversalVec_eq_zero S L)

/-- A lightlike hypersurface `L` is **inascreen** with respect to `S` if its screen distribution
is `φ`-adapted and `reebScreenVec S L x ≠ 0` at every point `x : M`. -/
def IsInascreen (S : PseudoAlmostContactMetricStructure I' M')
    (L : LightlikeHypersurface I I' S.metric M) : Prop :=
  IsScreenPhiAdapted S L ∧ ∀ x : M, reebScreenVec S L x ≠ 0

/-- Explicit unfolding of `IsInascreen`. -/
theorem isInascreen_def (S : PseudoAlmostContactMetricStructure I' M')
    (L : LightlikeHypersurface I I' S.metric M) :
    IsInascreen S L ↔ IsScreenPhiAdapted S L ∧ ∀ x : M, reebScreenVec S L x ≠ 0 :=
  Iff.rfl

@[simp, grind =]
theorem isInascreen_iff (S : PseudoAlmostContactMetricStructure I' M')
    (L : LightlikeHypersurface I I' S.metric M) :
    IsInascreen S L ↔ IsScreenPhiAdapted S L ∧ ∀ x : M, reebScreenVec S L x ≠ 0 :=
  Iff.rfl

/-- A lightlike hypersurface `L` is **proper inascreen** with respect to `S` if `L` is inascreen
and the structure vector field `S.ξ` is nowhere tangent to `L`. -/
def IsProperInascreen (S : PseudoAlmostContactMetricStructure I' M')
    (L : LightlikeHypersurface I I' S.metric M) : Prop :=
  IsInascreen S L ∧ ∀ x : M, S.ξ (L.immersion x) ∉ L.tangentSubspace x

/-- Explicit unfolding of `IsProperInascreen`. -/
theorem isProperInascreen_def (S : PseudoAlmostContactMetricStructure I' M')
    (L : LightlikeHypersurface I I' S.metric M) :
    IsProperInascreen S L ↔ IsInascreen S L ∧ ∀ x : M, S.ξ (L.immersion x) ∉ L.tangentSubspace x :=
  Iff.rfl

@[simp, grind =]
theorem isProperInascreen_iff (S : PseudoAlmostContactMetricStructure I' M')
    (L : LightlikeHypersurface I I' S.metric M) :
    IsProperInascreen S L ↔ IsInascreen S L ∧ ∀ x : M, S.ξ (L.immersion x) ∉ L.tangentSubspace x :=
  Iff.rfl

/-- The locus `{x : M | reebScreenVec S L x ≠ 0}` is open in `M`. -/
theorem isOpen_reebScreenVec_ne_zero (S : PseudoAlmostContactMetricStructure I' M')
    (L : LightlikeHypersurface I I' S.metric M) :
    IsOpen {x : M | reebScreenVec S L x ≠ 0} := by
  rw [isOpen_iff_mem_nhds]
  intro x₀ hx₀
  have := VectorBundle.finiteDimensional ℝ E' (TangentSpace I') (L.immersion x₀)
  have hex : ∃ z₀ ∈ L.ambientScreenSubspace x₀, S.η (L.immersion x₀) z₀ ≠ 0 := by
    by_contra! hall
    have hnd := (L.isScreenSubspace x₀).nondegenerate_restrict_screen
    let w₀ : L.ambientScreenSubspace x₀ :=
      ⟨reebScreenVec S L x₀, reebScreenVec_mem_ambientScreenSubspace S L x₀⟩
    have hw₀0 : w₀ = 0 := hnd.2 w₀ fun ⟨z, hz⟩ ↦ by
      change S.metric (L.immersion x₀) z (reebScreenVec S L x₀) = 0
      rw [← η_eq_metric_reebScreenVec_of_mem_ambientScreenSubspace S L x₀ hz]
      exact hall z hz
    exact hx₀ (congrArg Subtype.val hw₀0)
  obtain ⟨z₀, hz₀, hηz₀⟩ := hex
  rw [L.ambientScreenSubspace_def] at hz₀
  obtain ⟨u₀, hu₀, rfl⟩ := Submodule.mem_map.mp hz₀
  obtain ⟨U, hUopen, hx₀U, V, hV_smooth, hV_mem, hVx₀⟩ :=
    L.isContMDiffDistribution_screen.exists_contMDiffOn_apply_eq ⟨u₀, hu₀⟩
  let φ_fn : M → ℝ := fun y ↦ S.η (L.immersion y) (mfderiv I I' L.immersion y (V y))
  have hφ_contOn : ContinuousOn φ_fn U := by
    have hTV : ContinuousOn (fun y : M ↦
        TotalSpace.mk' E' (L.immersion y) (mfderiv I I' L.immersion y (V y))) U :=
      (L.contMDiff_immersion.continuous_tangentMap (by simp)).comp_continuousOn
        hV_smooth.continuousOn
    have hη_pull : ContMDiff I (I'.prod 𝓘(ℝ, E' →L[ℝ] ℝ)) ∞
        (fun y : M ↦ TotalSpace.mk' (E' →L[ℝ] ℝ)
          (E := fun q : M' ↦ TangentSpace I' q →L[ℝ] ℝ) (L.immersion y)
          (S.ηCLM (L.immersion y))) :=
      S.contMDiff_ηCLM.comp L.contMDiff_immersion
    intro y hy
    have h1 : ContinuousWithinAt
        (fun m : M ↦ TotalSpace.mk' ℝ (E := fun _ : M' ↦ ℝ) (L.immersion m)
          (S.ηCLM (L.immersion m) (mfderiv I I' L.immersion m (V m)))) U y :=
      (hη_pull.continuous.continuousWithinAt).clm_bundle_apply (hTV y hy)
    simpa [φ_fn, S.ηCLM_apply] using (FiberBundle.continuousWithinAt_totalSpace _ _).mp h1 |>.2
  have hφ_contAt : ContinuousAt φ_fn x₀ := hφ_contOn.continuousAt (hUopen.mem_nhds hx₀U)
  have hφ_x₀ : φ_fn x₀ ≠ 0 := by simpa [φ_fn, hVx₀] using hηz₀
  filter_upwards [hUopen.mem_nhds hx₀U, hφ_contAt.eventually_ne hφ_x₀] with y hyU hφy hWy0
  have hdVy : mfderiv I I' L.immersion y (V y) ∈ L.ambientScreenSubspace y := by
    rw [L.ambientScreenSubspace_def]; exact Submodule.mem_map_of_mem (hV_mem y hyU)
  exact hφy (by dsimp only [φ_fn]; rw [
    η_eq_metric_reebScreenVec_of_mem_ambientScreenSubspace S L y hdVy, hWy0, map_zero])

/-- The non-tangential locus `{x : M | S.ξ (L.immersion x) ∉ L.tangentSubspace x}` is open in
`M`. -/
theorem isOpen_reeb_notMem_tangentSubspace (S : PseudoAlmostContactMetricStructure I' M')
    (L : LightlikeHypersurface I I' S.metric M) :
    IsOpen {x : M | S.ξ (L.immersion x) ∉ L.tangentSubspace x} := by
  rw [isOpen_iff_mem_nhds]
  intro x₀ hx₀
  have : FiniteDimensional ℝ E := by
    by_contra hinf
    have h0 : Module.finrank ℝ E = 0 := Module.finrank_of_not_finite hinf
    have hdimE' : 1 = Module.finrank ℝ E' := by rw [← L.codim_one, h0, zero_add]
    have := VectorBundle.finiteDimensional ℝ E' (TangentSpace I') (L.immersion x₀)
    have eM' := (trivializationAt E' (TangentSpace I') (L.immersion x₀)).continuousLinearEquivAt ℝ
      (L.immersion x₀) (mem_baseSet_trivializationAt E' (TangentSpace I') (L.immersion x₀))
    have h1 : Module.finrank ℝ (L.tangentSubspace x₀) + 1 = Module.finrank ℝ E' := by
      rw [← eM'.toLinearEquiv.finrank_eq]
      exact (L.isLightlikeHyperplane x₀).finrank_add_one
    have hge : 1 ≤ Module.finrank ℝ (L.tangentSubspace x₀) :=
      (L.isLightlikeHyperplane x₀).one_le_finrank
    omega
  have : CompleteSpace (E × ℝ) := FiniteDimensional.completeSpace ℝ (E × ℝ)
  let eM := trivializationAt E (TangentSpace I) x₀
  let eM' := trivializationAt E' (TangentSpace I') (L.immersion x₀)
  let a : M → E →L[ℝ] E' := inTangentCoordinates I I' id L.immersion (mfderiv I I' L.immersion) x₀
  let ζ_coord : M → E' := fun y ↦ (eM' ⟨L.immersion y, S.ξ (L.immersion y)⟩).2
  let Φ : M → (E × ℝ) →L[ℝ] E' := fun y ↦
    (a y).coprod ((ContinuousLinearMap.id ℝ ℝ).smulRight (ζ_coord y))
  have ha_cont : ContinuousAt a x₀ :=
    ((L.contMDiff_immersion x₀).mfderiv_const (by simp : (∞ : WithTop ℕ∞) + 1 ≤ ∞)).continuousAt
  have hζ_sec : Continuous
      (fun y : M ↦ (⟨L.immersion y, S.ξ (L.immersion y)⟩ : TangentBundle I' M')) :=
    S.contMDiff_ξ.continuous.comp L.contMDiff_immersion.continuous
  have hx₀M' : L.immersion x₀ ∈ eM'.baseSet :=
    mem_baseSet_trivializationAt E' (TangentSpace I') (L.immersion x₀)
  have hζ_cont : ContinuousAt ζ_coord x₀ := by
    have hsrc : (⟨L.immersion x₀, S.ξ (L.immersion x₀)⟩ : TangentBundle I' M') ∈ eM'.source :=
      eM'.mem_source.mpr hx₀M'
    let f_sec : M → TangentBundle I' M' := fun y ↦ ⟨L.immersion y, S.ξ (L.immersion y)⟩
    have hf : ContinuousAt f_sec x₀ := hζ_sec.continuousAt
    have he : ContinuousAt (fun p : TangentBundle I' M' ↦ (eM' p).2) (f_sec x₀) :=
      continuous_snd.continuousAt.comp
        (eM'.continuousOn.continuousAt (eM'.open_source.mem_nhds hsrc))
    exact he.comp hf
  have hsmul_cont : ContinuousAt
      (fun y : M ↦ (ContinuousLinearMap.id ℝ ℝ).smulRight (ζ_coord y)) x₀ :=
    ((ContinuousLinearMap.smulRightL ℝ ℝ E' (ContinuousLinearMap.id ℝ ℝ)).continuous.continuousAt)
      |>.comp hζ_cont
  have hΦ_cont : ContinuousAt Φ x₀ :=
    (Continuous.continuousLinearMapCoprod continuous_fst continuous_snd).continuousAt.comp
      (ha_cont.prodMk hsmul_cont)
  have hx₀M : x₀ ∈ eM.baseSet := mem_baseSet_trivializationAt E (TangentSpace I) x₀
  have hΦ_eq : ∀ {y : M} (hyM : y ∈ eM.baseSet) (hyM' : L.immersion y ∈ eM'.baseSet)
      (p : E × ℝ),
      Φ y p = eM'.continuousLinearEquivAt ℝ (L.immersion y) hyM'
        (mfderiv I I' L.immersion y ((eM.continuousLinearEquivAt ℝ y hyM).symm p.1) +
          p.2 • S.ξ (L.immersion y)) := by
    intro y hyM hyM' ⟨u, t⟩
    dsimp only [Φ, a, ζ_coord, inTangentCoordinates, id_eq]
    rw [ContinuousLinearMap.coprod_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.id_apply, ContinuousLinearMap.inCoordinates_eq hyM hyM',
      map_add, map_smul, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
    simp only [Trivialization.continuousLinearEquivAt_apply]
    rfl
  have hinj_x₀ : Function.Injective (Φ x₀) := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨u, t⟩ hut
    rw [hΦ_eq hx₀M hx₀M'] at hut
    have hsum0 : mfderiv I I' L.immersion x₀
        ((eM.continuousLinearEquivAt ℝ x₀ hx₀M).symm u) + t • S.ξ (L.immersion x₀) = 0 :=
      (eM'.continuousLinearEquivAt ℝ (L.immersion x₀) hx₀M').injective
        (hut.trans (map_zero _).symm)
    have ht0 : t = 0 := by
      by_contra htn
      apply hx₀
      rw [L.tangentSubspace_def]
      refine ⟨(-t⁻¹) • (eM.continuousLinearEquivAt ℝ x₀ hx₀M).symm u, ?_⟩
      have hts : t • S.ξ (L.immersion x₀) =
          -(mfderiv I I' L.immersion x₀ ((eM.continuousLinearEquivAt ℝ x₀ hx₀M).symm u)) :=
        eq_neg_of_add_eq_zero_right hsum0
      calc
        mfderiv I I' L.immersion x₀ ((-t⁻¹) • (eM.continuousLinearEquivAt ℝ x₀ hx₀M).symm u) =
            t⁻¹ • -(mfderiv I I' L.immersion x₀
              ((eM.continuousLinearEquivAt ℝ x₀ hx₀M).symm u)) := by
          rw [map_smul, neg_smul, smul_neg]
        _ = t⁻¹ • (t • S.ξ (L.immersion x₀)) := by rw [← hts]
        _ = S.ξ (L.immersion x₀) := inv_smul_smul₀ htn _
    subst ht0
    rw [zero_smul, add_zero] at hsum0
    have hmf0 : mfderiv I I' L.immersion x₀ ((eM.continuousLinearEquivAt ℝ x₀ hx₀M).symm u) =
        mfderiv I I' L.immersion x₀ 0 := by
      rw [hsum0, map_zero]
    have hsymm0 : (eM.continuousLinearEquivAt ℝ x₀ hx₀M).symm u =
        (eM.continuousLinearEquivAt ℝ x₀ hx₀M).symm 0 := by
      rw [L.injective_mfderiv x₀ hmf0, map_zero]
    have hu0 : u = 0 := (eM.continuousLinearEquivAt ℝ x₀ hx₀M).symm.injective hsymm0
    simp [hu0]
  have hdim_eq : Module.finrank ℝ (E × ℝ) = Module.finrank ℝ E' := by
    rw [Module.finrank_prod, Module.finrank_self, L.codim_one]
  have hsurj_x₀ : Function.Surjective (Φ x₀) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim_eq).mp hinj_x₀
  have hinv_x₀ : (Φ x₀).IsInvertible :=
    ⟨(LinearEquiv.ofBijective (Φ x₀).toLinearMap ⟨hinj_x₀, hsurj_x₀⟩).toContinuousLinearEquiv,
      ContinuousLinearMap.ext fun p ↦ rfl⟩
  filter_upwards [eM.open_baseSet.mem_nhds hx₀M,
      L.contMDiff_immersion.continuous.continuousAt.preimage_mem_nhds
        (eM'.open_baseSet.mem_nhds hx₀M'),
      hΦ_cont.eventually hinv_x₀.eventually_nhds] with y hyM hyM' ⟨e_y, he_y⟩
  rw [L.tangentSubspace_def]
  rintro ⟨v, hv⟩
  let u_y : E := eM.continuousLinearEquivAt ℝ y hyM v
  have h0 : Φ y (u_y, -1) = 0 := by
    rw [hΦ_eq hyM hyM', ContinuousLinearEquiv.symm_apply_apply, neg_one_smul, ← hv]
    change (eM'.continuousLinearEquivAt ℝ (L.immersion y) hyM')
      (mfderiv I I' L.immersion y v + -mfderiv I I' L.immersion y v) = 0
    rw [add_neg_cancel, map_zero]
  have hpair0 : (u_y, (-1 : ℝ)) = 0 := e_y.injective
    (by rw [← ContinuousLinearEquiv.coe_coe, he_y, h0, map_zero])
  exact absurd (congrArg Prod.snd hpair0) (by norm_num)

/-- Pointwise classification at `x : M` when `D'_x` is `φ`-invariant (without connectedness):
either `S.ξ (L.immersion x)` lies in `TM⊥ ⊕ tr(TM)` (`reebScreenVec S L x = 0`) or
`S.ξ (L.immersion x)` is tangent to `L` and lies in `D'_x`. -/
theorem dPrimeSubspace_φ_invariant_at_or
    {S : PseudoAlmostContactMetricStructure I' M'}
    {L : LightlikeHypersurface I I' S.metric M} (hφS : IsScreenPhiAdapted S L) (x : M)
    (hInv : (dPrimeSubspace S L x).map (S.φ (L.immersion x)) ≤ dPrimeSubspace S L x) :
    S.ξ (L.immersion x) ∈ L.normalSubspace x ⊔ L.transversalSubspace x ∨
      (S.ξ (L.immersion x) ∈ L.tangentSubspace x ∧
        S.ξ (L.immersion x) ∈ dPrimeSubspace S L x) := by
  rcases (dPrimeSubspace_φ_invariant_iff hφS x).mp hInv with ⟨hn0, ht0⟩ | hW0
  · right
    have hζ_eq : S.ξ (L.immersion x) = reebScreenVec S L x := by
      simpa [hn0, ht0] using reeb_eq_add S L x
    refine ⟨(reeb_mem_tangentSubspace_iff_reebTransversalVec_eq_zero S L x).mpr ht0, ?_⟩
    rw [hζ_eq]
    exact reebScreenVec_mem_dPrimeSubspace hφS x
  · left
    exact (reeb_mem_normal_sup_transversal_iff_reebScreenVec_eq_zero S L x).mpr hW0

/-- Global classification on a connected lightlike hypersurface when `D'` is `φ`-invariant:
`L` is either ascreen or tangential with `S.ξ` valued in `D'` at every point. -/
theorem isAscreen_or_isTangential_of_dPrimeSubspace_φ_invariant [ConnectedSpace M]
    {S : PseudoAlmostContactMetricStructure I' M'}
    {L : LightlikeHypersurface I I' S.metric M} (hφS : IsScreenPhiAdapted S L)
    (hInv : ∀ x : M, (dPrimeSubspace S L x).map (S.φ (L.immersion x)) ≤ dPrimeSubspace S L x) :
    IsAscreen S L ∨ (IsTangential S L ∧ ∀ x : M, S.ξ (L.immersion x) ∈ dPrimeSubspace S L x) := by
  let U₁ : Set M := {x : M | reebScreenVec S L x ≠ 0}
  let U₂ : Set M := {x : M | S.ξ (L.immersion x) ∉ L.tangentSubspace x}
  have hdisj : Disjoint U₁ U₂ := by
    rw [Set.disjoint_left]
    intro x hx₁ hx₂
    rcases (dPrimeSubspace_φ_invariant_iff hφS x).mp (hInv x) with ⟨_, ht0⟩ | hW0
    · exact (reeb_notMem_tangentSubspace_iff_reebTransversalVec_ne_zero S L x).mp hx₂ ht0
    · exact hx₁ hW0
  have huniv : Set.univ ⊆ U₁ ∪ U₂ := by
    intro x _
    by_cases hW0 : reebScreenVec S L x = 0
    · right
      rw [Set.mem_ofPred_eq, reeb_notMem_tangentSubspace_iff_reebTransversalVec_ne_zero]
      intro ht0
      have h2ab := two_mul_reebAB_eq_one_of_reebScreenVec_eq_zero S L x hW0
      rw [reebAB_def, ht0, map_zero, mul_zero] at h2ab
      exact zero_ne_one h2ab
    · exact Or.inl hW0
  rcases isPreconnected_univ.subset_or_subset
      (isOpen_reebScreenVec_ne_zero S L) (isOpen_reeb_notMem_tangentSubspace S L) hdisj huniv with
    hsub₁ | hsub₂
  · right
    have hTang : IsTangential S L := fun x ↦ by
      by_contra hx₂; exact Set.disjoint_left.mp hdisj (hsub₁ (Set.mem_univ x)) hx₂
    refine ⟨hTang, fun x ↦ ?_⟩
    have hx₁ : reebScreenVec S L x ≠ 0 := hsub₁ (Set.mem_univ x)
    rcases (dPrimeSubspace_φ_invariant_iff hφS x).mp (hInv x) with ⟨hn0, ht0⟩ | hW0
    · have hζ_eq : S.ξ (L.immersion x) = reebScreenVec S L x := by
        simpa [hn0, ht0] using reeb_eq_add S L x
      rw [hζ_eq]; exact reebScreenVec_mem_dPrimeSubspace hφS x
    · exact absurd hW0 hx₁
  · left
    rw [isAscreen_iff_reebScreenVec_eq_zero S L]
    intro x; by_contra hx₁
    exact Set.disjoint_left.mp hdisj hx₁ (hsub₂ (Set.mem_univ x))

/-- Every tangential lightlike hypersurface with a `φ`-adapted screen distribution is inascreen. -/
theorem IsTangential.isInascreen {S : PseudoAlmostContactMetricStructure I' M'}
    {L : LightlikeHypersurface I I' S.metric M} (hφS : IsScreenPhiAdapted S L)
    (hT : IsTangential S L) : IsInascreen S L := by
  refine ⟨hφS, fun x hW0 ↦ ?_⟩
  have ht0 : reebTransversalVec S L x = 0 :=
    (isTangential_iff_reebTransversalVec_eq_zero S L).mp hT x
  have h2ab := two_mul_reebAB_eq_one_of_reebScreenVec_eq_zero S L x hW0
  rw [reebAB_def, ht0, map_zero, mul_zero] at h2ab
  exact zero_ne_one h2ab

/-- On a tangential lightlike hypersurface, `reebNormalVec S L x = 0` if and only if
`S.ξ (L.immersion x)` belongs to `L.ambientScreenSubspace x`. -/
theorem IsTangential.reebNormalVec_eq_zero_iff {S : PseudoAlmostContactMetricStructure I' M'}
    {L : LightlikeHypersurface I I' S.metric M} (hT : IsTangential S L) (x : M) :
    reebNormalVec S L x = 0 ↔ S.ξ (L.immersion x) ∈ L.ambientScreenSubspace x := by
  have := VectorBundle.finiteDimensional ℝ E' (TangentSpace I') (L.immersion x)
  have ht0 : reebTransversalVec S L x = 0 :=
    (isTangential_iff_reebTransversalVec_eq_zero S L).mp hT x
  have hζ_eq : S.ξ (L.immersion x) = reebScreenVec S L x + reebNormalVec S L x := by
    simpa [ht0] using reeb_eq_add S L x
  constructor
  · intro hn0
    rw [hζ_eq, hn0, add_zero]; exact reebScreenVec_mem_ambientScreenSubspace S L x
  · intro hmem
    have hn_scr : reebNormalVec S L x ∈ L.ambientScreenSubspace x := by
      simpa [hζ_eq] using (L.ambientScreenSubspace x).sub_mem hmem
        (reebScreenVec_mem_ambientScreenSubspace S L x)
    have hn_orth : reebNormalVec S L x ∈
        (S.metric (L.immersion x)).toBilinForm.orthogonal (L.tangentSubspace x) := by
      rw [← L.normalSubspace_def]; exact reebNormalVec_mem_normalSubspace S L x
    exact Submodule.disjoint_def.mp (L.isScreenSubspace x).disjoint _ hn_scr hn_orth

/-- On a `φ`-screen-adapted tangential lightlike hypersurface, `reebNormalVec S L x = 0` if and
only if `S.ξ (L.immersion x)` belongs to `dPrimeSubspace S L x`. -/
theorem IsTangential.reebNormalVec_eq_zero_iff_mem_dPrimeSubspace
    {S : PseudoAlmostContactMetricStructure I' M'}
    {L : LightlikeHypersurface I I' S.metric M} (hφS : IsScreenPhiAdapted S L)
    (hT : IsTangential S L) (x : M) :
    reebNormalVec S L x = 0 ↔ S.ξ (L.immersion x) ∈ dPrimeSubspace S L x := by
  rw [hT.reebNormalVec_eq_zero_iff x]
  refine ⟨fun hmem ↦ ?_, fun hmem ↦ dPrimeSubspace_le_ambientScreenSubspace S L x hmem⟩
  have hn0 : reebNormalVec S L x = 0 := (hT.reebNormalVec_eq_zero_iff x).mpr hmem
  have ht0 : reebTransversalVec S L x = 0 :=
    (isTangential_iff_reebTransversalVec_eq_zero S L).mp hT x
  have hζ_eq : S.ξ (L.immersion x) = reebScreenVec S L x := by
    simpa [hn0, ht0] using reeb_eq_add S L x
  rw [hζ_eq]; exact reebScreenVec_mem_dPrimeSubspace hφS x

/-- Every inascreen lightlike hypersurface with `φ`-invariant `D'` is tangential, with vanishing
normal component and `S.ξ` valued in `D'` at every point `x : M`. -/
theorem IsInascreen.isTangential_of_dPrimeSubspace_φ_invariant
    {S : PseudoAlmostContactMetricStructure I' M'}
    {L : LightlikeHypersurface I I' S.metric M} (hIna : IsInascreen S L)
    (hInv : ∀ x : M, (dPrimeSubspace S L x).map (S.φ (L.immersion x)) ≤ dPrimeSubspace S L x) :
    IsTangential S L ∧
      ∀ x : M, reebNormalVec S L x = 0 ∧ S.ξ (L.immersion x) ∈ dPrimeSubspace S L x := by
  have hboth : ∀ x : M, reebNormalVec S L x = 0 ∧ reebTransversalVec S L x = 0 := fun x ↦
    ((dPrimeSubspace_φ_invariant_iff hIna.1 x).mp (hInv x)).resolve_right (hIna.2 x)
  have hTang : IsTangential S L :=
    (isTangential_iff_reebTransversalVec_eq_zero S L).mpr fun x ↦ (hboth x).2
  exact ⟨hTang, fun x ↦ ⟨(hboth x).1,
    (hTang.reebNormalVec_eq_zero_iff_mem_dPrimeSubspace hIna.1 x).mp (hboth x).1⟩⟩

end Papers.arxiv_2404_00037

end
