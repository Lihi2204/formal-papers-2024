module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Krzysztof Stempak, "Genuinely sharp
   estimates for heat kernels on some planar cones being Weyl chambers", arXiv:2401.03957,
   https://arxiv.org/abs/2401.03957, DOI: https://doi.org/10.1016/j.jde.2024.05.052. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2401.03957/README.md.
-/

public import PaperLib.Analysis.PDE.WeylChamber.StandardSystems
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Heat Kernel Estimates for the Orthogonal Root System Case

Formalizes Proposition 1.1 and Section 3 of `arXiv:2401.03957v1` for the orthogonal root systems
`R_k = {±e_{d-k+1}, ..., ±e_d} ⊆ ℝ^d` (`k ≤ d`) and Weyl chambers `ℝ_{+,k} = ℝ^{d-k} × (0, ∞)^k`.

## Main declarations

* `Papers.«arxiv-2401.03957».orthogonalDirichletIndexSet`, `mem_weylFacet_orthogonal_iff`:
  Dirichlet facet index set `J_η`, factored kernel formulas, facet characterizations, facet
  vanishing (`j ∈ J_η`), and facet-interior positivity (`j ∉ J_η`).
* `Papers.«arxiv-2401.03957».isUniformlyComparableOn_orthogonalHeatKernel`: global comparability on
  `ℝ_{+,k} × ℝ_{+,k} × (0, ∞)` for all `k ≤ d` and `η : Fin k → ZMod 2`.
* `Papers.«arxiv-2401.03957».orthogonalHarmonicProfile`,
  `Papers.«arxiv-2401.03957».orthogonalVolumeProfile`,
  `Papers.«arxiv-2401.03957».isUniformlyComparableOn_orthogonalVolumeProfile`: harmonic profile
  `h(y) = ∏ j, y_{d-k+j}` and genuine integral proof of `V_{h^2}(x, r) ≃ r^d ∏ j, (x_j^2 + r^2)`.
* `Papers.«arxiv-2401.03957».add_one_mul_le_mul_add_one_exp`,
  `Papers.«arxiv-2401.03957».orthogonalDet_gaussian_lower_bound`,
  `Papers.«arxiv-2401.03957».orthogonalDet_gaussian_upper_bound`,
  `Papers.«arxiv-2401.03957».isQualitativelySharpGaussianOn_orthogonal_det`: Neumann consistency
  (`η = 0`), Gaussian absorption, and qualitative Gaussian bounds for `η = det` (`c₁ = 1/4`, any
  `c₂ < 1/4`).
* `Papers.«arxiv-2401.03957».isUniformlyComparableOn_orthogonalHeatKernel_longTime`: long-time
  decay `t ^ (-d/2 - #J_η)` on `[1, ∞)`.
* `Papers.«arxiv-2401.03957».isUniformlyComparableOn_orthogonalHalfSpace_dirichlet`,
  `Papers.«arxiv-2401.03957».not_isUniformlyComparableOn_orthogonalHalfSpace_saloffCoste`:
  half-space case (`k = 1`, `η = det`) and refutation of the Saloff-Coste equivalence.

## Source correspondence

* `main.tex` (`arXiv:2401.03957v1`): Proposition 1.1
  (`\label{prop:1}`, `\eqref{orto}`, lines 136–147) and Section 3 (`\label{sec:ort}`,
  `\eqref{ort1}`, Remark 3.1, `\eqref{ort2}`, `\eqref{convex2}`, Remark 3.2/`\label{long}`,
  `\eqref{ort3}`, `\eqref{ort4}`, lines 290–378).
-/

public section

namespace Papers.arxiv_2401_03957

open WeylChamber
open scoped MeasureTheory

/-! ### Dirichlet index set, factored kernel formula, and facet boundary behavior -/

section KernelAndBoundary

/-- The Dirichlet boundary index set `J_η = {j : Fin k | η j = 1}` for `η : Fin k → ZMod 2`. -/
@[expose] def orthogonalDirichletIndexSet {k : ℕ} (η : Fin k → ZMod 2) : Finset (Fin k) :=
  Finset.univ.filter (fun j ↦ η j = 1)

theorem orthogonalDirichletIndexSet_def {k : ℕ} (η : Fin k → ZMod 2) :
    orthogonalDirichletIndexSet η = Finset.univ.filter (fun j ↦ η j = 1) := rfl

@[simp, grind =] theorem mem_orthogonalDirichletIndexSet_iff {k : ℕ} {η : Fin k → ZMod 2}
    {j : Fin k} : j ∈ orthogonalDirichletIndexSet η ↔ η j = 1 := by
  simp [orthogonalDirichletIndexSet_def]

@[simp] theorem orthogonalDirichletIndexSet_zero {k : ℕ} :
    orthogonalDirichletIndexSet (0 : Fin k → ZMod 2) = ∅ := by ext j; simp

@[simp] theorem orthogonalDirichletIndexSet_one {k : ℕ} :
    orthogonalDirichletIndexSet (fun _ : Fin k ↦ (1 : ZMod 2)) = Finset.univ := by ext j; simp

private lemma zmod_two_eq_zero_or_one (z : ZMod 2) : z = 0 ∨ z = 1 := by
  fin_cases z <;> [exact Or.inl rfl; exact Or.inr rfl]

private lemma neg_one_rpow_zmod_eq_ite {k : ℕ} (η : Fin k → ZMod 2) (j : Fin k) :
    (-1 : ℝ) ^ (η j).val = if j ∈ orthogonalDirichletIndexSet η then (-1 : ℝ) else 1 := by
  rcases zmod_two_eq_zero_or_one (η j) with h | h <;> simp [h, ZMod.val_one]

/-- On the `j`-th coordinate reflection, `orthogonalSignChar hk η` equals `-1` iff `j ∈ J_η`. -/
theorem orthogonalSignChar_reflection_eq_ite {d k : ℕ} (hk : k ≤ d) (η : Fin k → ZMod 2)
    (j : Fin k) :
    orthogonalSignChar hk η
      ⟨weylReflection (EuclideanSpace.single ⟨d - k + j.1, by omega⟩ (1 : ℝ)),
        weylReflection_mem_weylGroup (single_mem_orthogonalRootSystem (by simp))⟩ =
      if j ∈ orthogonalDirichletIndexSet η then (-1 : ℤˣ) else 1 := by
  rw [orthogonalSignChar_weylReflection]
  rcases zmod_two_eq_zero_or_one (η j) with h | h <;> simp [h, ZMod.val_one]

/-- Explicit 1D `TauCeti.heatKernel` product formula for `orthogonalRootSystem d k`. -/
theorem weylEtaHeatKernel_orthogonal_eq_prod_dirichlet {d k : ℕ} (hk : k ≤ d)
    (η : Fin k → ZMod 2) {t : ℝ} (ht : 0 < t) (x y : EuclideanSpace ℝ (Fin d)) :
    weylEtaHeatKernel (orthogonalRootSystem d k) (orthogonalSignChar hk η) t x y =
      (∏ i : Fin (d - k), TauCeti.heatKernel t
        (EuclideanSpace.single (0 : Fin 1) (x ⟨i.1, by omega⟩ - y ⟨i.1, by omega⟩))) *
      ∏ j : Fin k, (TauCeti.heatKernel t (EuclideanSpace.single (0 : Fin 1)
          (x ⟨d - k + j.1, by omega⟩ - y ⟨d - k + j.1, by omega⟩)) +
        (if j ∈ orthogonalDirichletIndexSet η then (-1 : ℝ) else 1) *
          TauCeti.heatKernel t (EuclideanSpace.single (0 : Fin 1)
            (x ⟨d - k + j.1, by omega⟩ + y ⟨d - k + j.1, by omega⟩))) := by
  rw [weylEtaHeatKernel_orthogonal_eq_prod hk η ht x y]
  congr 1; exact Finset.prod_congr rfl fun j _ ↦ by rw [neg_one_rpow_zmod_eq_ite]

/-- Factored Gaussian form split into Dirichlet (`1 - exp`) and Neumann (`1 + exp`) factors. -/
theorem weylEtaHeatKernel_orthogonal_eq_mul_heatKernel_split {d k : ℕ} (hk : k ≤ d)
    (η : Fin k → ZMod 2) {t : ℝ} (ht : 0 < t) (x y : EuclideanSpace ℝ (Fin d)) :
    weylEtaHeatKernel (orthogonalRootSystem d k) (orthogonalSignChar hk η) t x y =
      TauCeti.heatKernel t (x - y) *
        (∏ j ∈ orthogonalDirichletIndexSet η,
          (1 - Real.exp (-(x ⟨d - k + j.1, by omega⟩ * y ⟨d - k + j.1, by omega⟩) / t))) *
        (∏ j ∈ Finset.univ \ orthogonalDirichletIndexSet η,
          (1 + Real.exp (-(x ⟨d - k + j.1, by omega⟩ * y ⟨d - k + j.1, by omega⟩) / t))) := by
  rw [weylEtaHeatKernel_orthogonal_eq_mul_heatKernel hk η ht x y, mul_assoc]
  congr 1; rw [← Finset.prod_sdiff (Finset.subset_univ (orthogonalDirichletIndexSet η)), mul_comm]
  congr 1
  · exact Finset.prod_congr rfl fun j hj ↦ by
      rw [neg_one_rpow_zmod_eq_ite]; simp only [hj, ↓reduceIte]; ring
  · exact Finset.prod_congr rfl fun j hj ↦ by
      rw [neg_one_rpow_zmod_eq_ite]; simp only [(Finset.mem_sdiff.mp hj).2, ↓reduceIte]; ring

/-- Characterization of the `j`-th facet of `orthogonalChamber d k`. -/
theorem mem_weylFacet_orthogonal_iff {d k : ℕ} (hk : k ≤ d) (j : Fin k)
    {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ weylFacet (orthogonalRootSystem d k) (orthogonalSeparatingVec d k)
        (EuclideanSpace.single ⟨d - k + j.1, by omega⟩ (1 : ℝ)) ↔
      x ∈ closure (orthogonalChamber d k) ∧ x ⟨d - k + j.1, by omega⟩ = 0 := by
  rw [mem_weylFacet_iff, weylChamber_orthogonalRootSystem, EuclideanSpace.inner_single_right]; simp

/-- Characterization of the `(d - 1)`-dimensional relative interior of the `j`-th facet. -/
theorem mem_weylFacetInterior_orthogonal_iff {d k : ℕ} (hk : k ≤ d) (j : Fin k)
    {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ weylFacetInterior (orthogonalRootSystem d k) (orthogonalSeparatingVec d k)
        (EuclideanSpace.single ⟨d - k + j.1, by omega⟩ (1 : ℝ)) ↔
      x ⟨d - k + j.1, by omega⟩ = 0 ∧
        ∀ i : Fin k, i ≠ j → 0 < x ⟨d - k + i.1, by omega⟩ := by
  rw [mem_weylFacetInterior_iff, weylSimpleRoots_orthogonalRootSystem,
    posRoots_orthogonalRootSystem, EuclideanSpace.inner_single_right]
  simp only [one_mul, conj_trivial, Set.mem_ofPred_eq]
  refine and_congr_right fun _ ↦ ⟨fun h i hij ↦ ?_, fun h β ⟨l, hl, hβ⟩ hne ↦ ?_⟩
  · have hi := h (EuclideanSpace.single ⟨d - k + i.1, by omega⟩ (1 : ℝ))
      ⟨⟨d - k + i.1, by omega⟩, by simp, rfl⟩ fun heq ↦ hij <| Fin.ext <| by
        have hv := congr_fun (congr_arg WithLp.ofLp heq) ⟨d - k + i.1, by omega⟩
        by_cases hidx : (⟨d - k + i.1, by omega⟩ : Fin d) = ⟨d - k + j.1, by omega⟩
        · have := congr_arg Fin.val hidx; dsimp at this; omega
        · simp [EuclideanSpace.single, hidx] at hv
    rw [EuclideanSpace.inner_single_right] at hi; simpa using hi
  · subst hβ; let i : Fin k := ⟨l.1 - (d - k), by omega⟩
    have hl_eq : (⟨d - k + i.1, by omega⟩ : Fin d) = l := Fin.ext (by dsimp [i]; omega)
    have hpos := h i fun heq ↦ hne <|
      congr_arg (EuclideanSpace.single · (1 : ℝ)) (hl_eq.symm.trans (Fin.ext (by simp [heq])))
    rw [hl_eq] at hpos; rw [EuclideanSpace.inner_single_right]; simpa using hpos

/-- For `j ∈ J_η`, the `η`-heat kernel vanishes identically on the `j`-th facet of `ℝ_{+,k}`
whenever `t > 0`. -/
theorem weylEtaHeatKernel_orthogonal_eq_zero_of_mem_facet {d k : ℕ} (hk : k ≤ d)
    (η : Fin k → ZMod 2) {j : Fin k} (hj : j ∈ orthogonalDirichletIndexSet η) {t : ℝ}
    (ht : 0 < t) {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ {z ∈ closure (orthogonalChamber d k) | z ⟨d - k + j.1, by omega⟩ = 0})
    (y : EuclideanSpace ℝ (Fin d)) :
    weylEtaHeatKernel (orthogonalRootSystem d k) (orthogonalSignChar hk η) t x y = 0 := by
  rw [weylEtaHeatKernel_orthogonal_eq_mul_heatKernel_split hk η ht x y]
  have hfac :
      1 - Real.exp (-(x ⟨d - k + j.1, by omega⟩ * y ⟨d - k + j.1, by omega⟩) / t) = 0 := by
    simp [hx.2]
  rw [Finset.prod_eq_zero hj hfac, mul_zero, zero_mul]

/-- For `j ∉ J_η`, the `η`-heat kernel is strictly positive on the `(d - 1)`-dimensional facet
interior whenever `y ∈ orthogonalChamber d k` and `t > 0`. -/
theorem weylEtaHeatKernel_orthogonal_pos_of_mem_facetInterior {d k : ℕ} (hk : k ≤ d)
    (η : Fin k → ZMod 2) {j : Fin k} (hj : j ∉ orthogonalDirichletIndexSet η) {t : ℝ}
    (ht : 0 < t) {x y : EuclideanSpace ℝ (Fin d)}
    (hx : x ⟨d - k + j.1, by omega⟩ = 0 ∧ ∀ i : Fin k, i ≠ j → 0 < x ⟨d - k + i.1, by omega⟩)
    (hy : y ∈ orthogonalChamber d k) :
    0 < weylEtaHeatKernel (orthogonalRootSystem d k) (orthogonalSignChar hk η) t x y := by
  rw [weylEtaHeatKernel_orthogonal_eq_mul_heatKernel_split hk η ht x y]
  refine mul_pos (mul_pos (TauCeti.heatKernel_pos ht (x - y))
    (Finset.prod_pos fun i hi ↦ sub_pos.mpr (Real.exp_lt_one_iff.mpr
      (div_neg_of_neg_of_pos (neg_lt_zero.mpr (mul_pos (hx.2 i fun h ↦ hj (h ▸ hi))
        ((mem_orthogonalChamber_iff.mp hy) _ (by simp)))) ht))))
    (Finset.prod_pos fun _ _ ↦ add_pos zero_lt_one (Real.exp_pos _))

/-- `weylFacetInterior` form of strict positivity on non-Dirichlet facets (`j ∉ J_η`). -/
theorem weylEtaHeatKernel_orthogonal_pos_of_mem_weylFacetInterior {d k : ℕ} (hk : k ≤ d)
    (η : Fin k → ZMod 2) {j : Fin k} (hj : j ∉ orthogonalDirichletIndexSet η) {t : ℝ}
    (ht : 0 < t) {x y : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ weylFacetInterior (orthogonalRootSystem d k) (orthogonalSeparatingVec d k)
      (EuclideanSpace.single ⟨d - k + j.1, by omega⟩ (1 : ℝ)))
    (hy : y ∈ orthogonalChamber d k) :
    0 < weylEtaHeatKernel (orthogonalRootSystem d k) (orthogonalSignChar hk η) t x y :=
  weylEtaHeatKernel_orthogonal_pos_of_mem_facetInterior hk η hj ht
    ((mem_weylFacetInterior_orthogonal_iff hk j).mp hx) hy

end KernelAndBoundary

/-! ### Global uniform comparability on `orthogonalChamber d k` -/

section GlobalComparability

/-- Global uniform two-sided heat-kernel comparability on `orthogonalChamber d k` for all `k ≤ d`
(including `k = 0` and `1 ≤ k ≤ d`) and every boundary character `η : Fin k → ZMod 2`. -/
theorem isUniformlyComparableOn_orthogonalHeatKernel {d k : ℕ} (hk : k ≤ d)
    (η : Fin k → ZMod 2) :
    IsUniformlyComparableOn
      {p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) × ℝ |
        p.1 ∈ orthogonalChamber d k ∧ p.2.1 ∈ orthogonalChamber d k ∧ 0 < p.2.2}
      (fun p ↦ weylEtaHeatKernel (orthogonalRootSystem d k) (orthogonalSignChar hk η)
        p.2.2 p.1 p.2.1)
      (fun p ↦ TauCeti.heatKernel p.2.2 (p.1 - p.2.1) *
        ∏ j ∈ orthogonalDirichletIndexSet η,
          (p.1 ⟨d - k + j.1, by omega⟩ * p.2.1 ⟨d - k + j.1, by omega⟩) /
            (p.1 ⟨d - k + j.1, by omega⟩ * p.2.1 ⟨d - k + j.1, by omega⟩ + p.2.2)) := by
  let S : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) × ℝ) :=
    {p | p.1 ∈ orthogonalChamber d k ∧ p.2.1 ∈ orthogonalChamber d k ∧ 0 < p.2.2}
  let ι : Fin k → Fin d := fun j ↦ ⟨d - k + j.1, by omega⟩
  have hgauss : IsUniformlyComparableOn S (fun p ↦ TauCeti.heatKernel p.2.2 (p.1 - p.2.1))
      (fun p ↦ TauCeti.heatKernel p.2.2 (p.1 - p.2.1)) :=
    IsUniformlyComparableOn.refl fun p hp ↦ TauCeti.heatKernel_pos hp.2.2 (p.1 - p.2.1)
  have hdir : IsUniformlyComparableOn S
      (fun p ↦ ∏ j ∈ orthogonalDirichletIndexSet η,
        (1 - Real.exp (-(p.1 (ι j) * p.2.1 (ι j)) / p.2.2)))
      (fun p ↦ ∏ j ∈ orthogonalDirichletIndexSet η,
        (p.1 (ι j) * p.2.1 (ι j)) / (p.1 (ι j) * p.2.1 (ι j) + p.2.2)) :=
    IsUniformlyComparableOn.finset_prod fun j _ ↦ by
      have hcomp := isUniformlyComparableOn_one_sub_exp_neg.comp_mapsTo
        (f := fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) × ℝ ↦
          (p.1 (ι j) * p.2.1 (ι j)) / p.2.2) (T := S) fun p hp ↦ div_pos (mul_pos
            ((mem_orthogonalChamber_iff.mp hp.1) (ι j) (by simp [ι]))
            ((mem_orthogonalChamber_iff.mp hp.2.1) (ι j) (by simp [ι]))) hp.2.2
      refine (IsUniformlyComparableOn.congr (fun _ _ ↦ by dsimp only; congr 2; ring)
        (fun p hp ↦ by dsimp only; have ht := hp.2.2.ne'; field_simp)).mp hcomp
  have hneu : IsUniformlyComparableOn S
      (fun p ↦ ∏ j ∈ Finset.univ \ orthogonalDirichletIndexSet η,
        (1 + Real.exp (-(p.1 (ι j) * p.2.1 (ι j)) / p.2.2)))
      (fun _ ↦ ∏ _j ∈ Finset.univ \ orthogonalDirichletIndexSet η, 1) :=
    IsUniformlyComparableOn.finset_prod fun j _ ↦ ⟨2, by norm_num, fun p hp ↦ by
      have hneg : -(p.1 (ι j) * p.2.1 (ι j)) / p.2.2 < 0 := div_neg_of_neg_of_pos (neg_lt_zero.mpr
        (mul_pos ((mem_orthogonalChamber_iff.mp hp.1) (ι j) (by simp [ι]))
          ((mem_orthogonalChamber_iff.mp hp.2.1) (ι j) (by simp [ι])))) hp.2.2
      have := Real.exp_pos (-(p.1 (ι j) * p.2.1 (ι j)) / p.2.2)
      have := Real.exp_lt_one_iff.mpr hneg
      refine ⟨zero_lt_one, ?_, ?_⟩ <;> linarith⟩
  refine (IsUniformlyComparableOn.congr (fun p hp ↦ ?_) (fun _ _ ↦ ?_)).mp
    ((hgauss.mul hdir).mul hneu)
  · exact (weylEtaHeatKernel_orthogonal_eq_mul_heatKernel_split hk η hp.2.2 p.1 p.2.1).symm
  · dsimp only [ι]; simp [Finset.prod_const_one]

/-- Strict interior positivity of the orthogonal `η`-heat kernel on `orthogonalChamber d k`. -/
theorem weylEtaHeatKernel_orthogonal_pos {d k : ℕ} (hk : k ≤ d) (η : Fin k → ZMod 2)
    {t : ℝ} (ht : 0 < t) {x y : EuclideanSpace ℝ (Fin d)} (hx : x ∈ orthogonalChamber d k)
    (hy : y ∈ orthogonalChamber d k) :
    0 < weylEtaHeatKernel (orthogonalRootSystem d k) (orthogonalSignChar hk η) t x y :=
  (isUniformlyComparableOn_orthogonalHeatKernel hk η).pos_left (x, y, t) ⟨hx, hy, ht⟩

end GlobalComparability

/-! ### Neumann consistency, harmonic profile, volume profile, and Gaussian bounds -/

section HarmonicProfileAndGaussianBounds

/-- Consistency of the orthogonal comparability theorem at `η = 0` with the Neumann case. -/
theorem isUniformlyComparableOn_orthogonalHeatKernel_zero_consistent {d k : ℕ} (hk : k ≤ d) :
    let S : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) × ℝ) :=
      {p | p.1 ∈ orthogonalChamber d k ∧ p.2.1 ∈ orthogonalChamber d k ∧ 0 < p.2.2}
    IsUniformlyComparableOn S
      (fun p ↦ weylEtaHeatKernel (orthogonalRootSystem d k)
        (orthogonalSignChar hk (0 : Fin k → ZMod 2)) p.2.2 p.1 p.2.1)
      (fun p ↦ TauCeti.heatKernel p.2.2 (p.1 - p.2.1)) ∧
    ((fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) × ℝ ↦
        weylEtaHeatKernel (orthogonalRootSystem d k)
          (orthogonalSignChar hk (0 : Fin k → ZMod 2)) p.2.2 p.1 p.2.1) =
      fun p ↦ weylEtaHeatKernel (orthogonalRootSystem d k)
        (weylSignTriv (orthogonalRootSystem d k)) p.2.2 p.1 p.2.1) :=
  ⟨(IsUniformlyComparableOn.congr (fun _ _ ↦ rfl) fun _ _ ↦ by simp).mp
      (isUniformlyComparableOn_orthogonalHeatKernel hk (0 : Fin k → ZMod 2)),
    by simp [orthogonalSignChar_zero]⟩

/-- The harmonic profile `h(y) = ∏ j, y_{d-k+j}` on `orthogonalChamber d k`. -/
@[expose] noncomputable def orthogonalHarmonicProfile (d k : ℕ) (hk : k ≤ d)
    (y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∏ j : Fin k, y ⟨d - k + j.1, by omega⟩

theorem orthogonalHarmonicProfile_def (d k : ℕ) (hk : k ≤ d) (y : EuclideanSpace ℝ (Fin d)) :
    orthogonalHarmonicProfile d k hk y = ∏ j : Fin k, y ⟨d - k + j.1, by omega⟩ := rfl

/-- On `orthogonalChamber d k`, `orthogonalHarmonicProfile` is strictly positive. -/
theorem orthogonalHarmonicProfile_pos {d k : ℕ} (hk : k ≤ d) {y : EuclideanSpace ℝ (Fin d)}
    (hy : y ∈ orthogonalChamber d k) : 0 < orthogonalHarmonicProfile d k hk y := by
  rw [orthogonalHarmonicProfile_def]
  exact Finset.prod_pos fun _ _ ↦ (mem_orthogonalChamber_iff.mp hy) _ (by simp)

/-- Continuity of `orthogonalHarmonicProfile d k hk` on `EuclideanSpace ℝ (Fin d)`. -/
theorem continuous_orthogonalHarmonicProfile (d k : ℕ) (hk : k ≤ d) :
    Continuous (orthogonalHarmonicProfile d k hk) := by
  rw [show orthogonalHarmonicProfile d k hk = fun y ↦ ∏ j : Fin k, y ⟨d - k + j.1, by omega⟩
    from funext fun y ↦ orthogonalHarmonicProfile_def d k hk y]
  exact continuous_finsetProd Finset.univ fun _ _ ↦ PiLp.continuous_apply 2 _ _

/-- The weighted chamber ball volume `V_{h^2}(x, r) = ∫ y in B(x, r) ∩ ℝ_{+,k}, h(y)^2`. -/
@[expose] noncomputable def orthogonalVolumeProfile (d k : ℕ) (hk : k ≤ d)
    (x : EuclideanSpace ℝ (Fin d)) (r : ℝ) : ℝ :=
  ∫ y in Metric.ball x r ∩ orthogonalChamber d k, (orthogonalHarmonicProfile d k hk y) ^ 2

theorem orthogonalVolumeProfile_def (d k : ℕ) (hk : k ≤ d) (x : EuclideanSpace ℝ (Fin d))
    (r : ℝ) :
    orthogonalVolumeProfile d k hk x r =
      ∫ y in Metric.ball x r ∩ orthogonalChamber d k,
        (orthogonalHarmonicProfile d k hk y) ^ 2 := rfl

/-- Integrability of `h(y)^2` on `Metric.ball x r ∩ orthogonalChamber d k`. -/
theorem integrableOn_orthogonalHarmonicProfile_sq (d k : ℕ) (hk : k ≤ d)
    (x : EuclideanSpace ℝ (Fin d)) (r : ℝ) :
    MeasureTheory.IntegrableOn (fun y ↦ (orthogonalHarmonicProfile d k hk y) ^ 2)
      (Metric.ball x r ∩ orthogonalChamber d k) MeasureTheory.volume :=
  (((continuous_orthogonalHarmonicProfile d k hk).pow 2).continuousOn.integrableOn_compact
    (isCompact_closedBall x r)).mono_set (Set.inter_subset_left.trans Metric.ball_subset_closedBall)

private lemma euclideanSpace_norm_sq {d : ℕ} (z : EuclideanSpace ℝ (Fin d)) :
    ‖z‖ ^ 2 = ∑ i : Fin d, z i ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp [sq]

private lemma volume_unitBall_pos (d : ℕ) :
    0 < (MeasureTheory.volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)).toReal :=
  ENNReal.toReal_pos
    (Metric.isOpen_ball.measure_pos MeasureTheory.volume (Metric.nonempty_ball.mpr zero_lt_one)).ne'
    (MeasureTheory.measure_ball_lt_top (μ := MeasureTheory.volume)
      (x := (0 : EuclideanSpace ℝ (Fin d))) (r := 1)).ne

open MeasureTheory in
private lemma orthogonalVolumeProfile_upper {d k : ℕ} (hk : k ≤ d)
    (x : EuclideanSpace ℝ (Fin d)) {r : ℝ} (hr : 0 < r) :
    orthogonalVolumeProfile d k hk x r ≤
      (2 ^ k * (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)).toReal) *
        (r ^ d * ∏ j : Fin k, (x ⟨d - k + j.1, by omega⟩ ^ 2 + r ^ 2)) := by
  let ι : Fin k → Fin d := fun j ↦ ⟨d - k + j.1, by omega⟩
  let S : Set (EuclideanSpace ℝ (Fin d)) := Metric.ball x r ∩ orthogonalChamber d k
  let M : ℝ := 2 ^ k * ∏ j : Fin k, (x (ι j) ^ 2 + r ^ 2)
  have hopen : IsOpen (orthogonalChamber d k) := by
    rw [← weylChamber_orthogonalRootSystem d k]
    exact isOpen_weylChamber (isFiniteEuclideanRootSystem_orthogonalRootSystem d k).finite _
  have hbound : ∀ y ∈ S, (orthogonalHarmonicProfile d k hk y) ^ 2 ≤ M := fun y hy ↦ by
    have hdist : ‖y - x‖ < r := by simpa [Metric.mem_ball, dist_eq_norm] using hy.1
    rw [orthogonalHarmonicProfile_def, ← Finset.prod_pow]
    calc ∏ j : Fin k, y (ι j) ^ 2 ≤ ∏ j : Fin k, (2 * (x (ι j) ^ 2 + r ^ 2)) :=
          Finset.prod_le_prod₀ (fun _ _ ↦ sq_nonneg _) fun j _ ↦ by
            have hle := PiLp.norm_apply_le (y - x) (ι j)
            rw [Real.norm_eq_abs, PiLp.sub_apply] at hle
            have hsq : (y (ι j) - x (ι j)) ^ 2 ≤ r ^ 2 := by
              rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hle.trans hdist.le) 2
            linarith [sq_nonneg (y (ι j) - 2 * x (ι j))]
      _ = M := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hvol_le : volume.real S ≤
      (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)).toReal * r ^ d := by
    have h1 := ENNReal.toReal_mono (measure_ball_lt_top (μ := volume) (x := x) (r := r)).ne
      (measure_mono (Set.inter_subset_left (t := orthogonalChamber d k)))
    rwa [Measure.addHaar_ball_of_pos volume x hr, finrank_euclideanSpace_fin, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (pow_nonneg hr.le _), mul_comm] at h1
  calc orthogonalVolumeProfile d k hk x r
      ≤ ∫ _ in S, M := setIntegral_mono_on (integrableOn_orthogonalHarmonicProfile_sq d k hk x r)
          (integrableOn_const ((measure_mono Set.inter_subset_left).trans_lt
            (measure_ball_lt_top (μ := volume) (x := x) (r := r))).ne)
          (measurableSet_ball.inter hopen.measurableSet) hbound
    _ = volume.real S * M := by rw [setIntegral_const, smul_eq_mul]
    _ ≤ ((volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)).toReal * r ^ d) * M :=
        mul_le_mul_of_nonneg_right hvol_le
          (mul_nonneg (by positivity) (Finset.prod_nonneg fun _ _ ↦ by positivity))
    _ = _ := by dsimp only [M, ι]; ring

open MeasureTheory in
private lemma orthogonalVolumeProfile_lower {d k : ℕ} (hk : k ≤ d)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ orthogonalChamber d k) {r : ℝ} (hr : 0 < r) :
    (1 / (4 * ((d : ℝ) + 1))) ^ d * (1 / (4 * ((d : ℝ) + 1)) ^ 2) ^ k *
        (r ^ d * ∏ j : Fin k, (x ⟨d - k + j.1, by omega⟩ ^ 2 + r ^ 2)) ≤
      orthogonalVolumeProfile d k hk x r := by
  let ι : Fin k → Fin d := fun j ↦ ⟨d - k + j.1, by omega⟩
  let K : ℝ := 4 * ((d : ℝ) + 1)
  have hK1 : 1 ≤ K := by dsimp only [K]; linarith [Nat.cast_nonneg (α := ℝ) d]
  have hK0 : 0 < K := by positivity
  let δ : ℝ := r / K; have hδ : 0 < δ := div_pos hr hK0
  let a : Fin d → ℝ := fun i ↦ if i.1 < d - k then x i - δ else x i + δ
  let b : Fin d → ℝ := fun i ↦ if i.1 < d - k then x i + δ else x i + 2 * δ
  let B : Set (EuclideanSpace ℝ (Fin d)) :=
    (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm ⁻¹' Set.Icc a b
  have hab : a ≤ b := fun i ↦ by dsimp only [a, b]; split_ifs <;> linarith
  have hB_sub : B ⊆ Metric.ball x r ∩ orthogonalChamber d k := fun y hy ↦ by
    refine ⟨?_, mem_orthogonalChamber_iff.mpr fun j hj ↦ ?_⟩
    · rw [Metric.mem_ball, dist_eq_norm]
      have hsq_lt : ‖y - x‖ ^ 2 < r ^ 2 := by
        rw [euclideanSpace_norm_sq]
        calc ∑ i : Fin d, (y - x) i ^ 2 ≤ ∑ _i : Fin d, (2 * δ) ^ 2 := Finset.sum_le_sum fun i _ ↦
              by have hlo : a i ≤ y i := hy.1 i; have hhi : y i ≤ b i := hy.2 i
                 dsimp only [a, b] at hlo hhi; rw [PiLp.sub_apply, ← sq_abs]
                 exact pow_le_pow_left₀ (abs_nonneg _)
                   (abs_le.mpr (by split_ifs at hlo hhi <;> constructor <;> linarith)) 2
          _ = ((4 * (d : ℝ)) / K ^ 2) * r ^ 2 := by
              simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, δ]
              rw [mul_pow, div_pow]; ring
          _ < 1 * r ^ 2 := mul_lt_mul_of_pos_right
              ((div_lt_one (sq_pos_of_pos hK0)).mpr (by dsimp only [K]; nlinarith))
              (sq_pos_of_pos hr)
          _ = r ^ 2 := one_mul _
      nlinarith [norm_nonneg (y - x)]
    · have hlo : a j ≤ y j := hy.1 j; dsimp only [a] at hlo
      simp only [Nat.not_lt.mpr hj, ↓reduceIte] at hlo
      linarith [(mem_orthogonalChamber_iff.mp hx) j hj]
  have hB_vol : (1 / K) ^ d * r ^ d ≤ volume.real B := by
    have hpre := (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d))
      |>.measure_preimage (measurableSet_Icc (a := a) (b := b)).nullMeasurableSet
    change volume B = volume (Set.Icc a b) at hpre
    rw [measureReal_def, hpre, Real.volume_Icc_pi_toReal hab]
    calc (1 / K) ^ d * r ^ d = ∏ _i : Fin d, δ := by
          simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, δ, div_pow]; ring
      _ ≤ ∏ i : Fin d, (b i - a i) := Finset.prod_le_prod₀ (fun _ _ ↦ hδ.le) fun i _ ↦ by
          dsimp only [a, b]; split_ifs <;> linarith
  have hB_val : ∀ y ∈ B, (1 / K ^ 2) ^ k * ∏ j : Fin k, (x (ι j) ^ 2 + r ^ 2) ≤
      (orthogonalHarmonicProfile d k hk y) ^ 2 := fun y hy ↦ by
    rw [orthogonalHarmonicProfile_def, ← Finset.prod_pow]
    calc _ = ∏ j : Fin k, ((1 / K ^ 2) * (x (ι j) ^ 2 + r ^ 2)) := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      _ ≤ ∏ j : Fin k, y (ι j) ^ 2 :=
          Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun j _ ↦ by
            have hlo : a (ι j) ≤ y (ι j) := hy.1 _; dsimp only [a] at hlo
            simp only [show ¬ (ι j).1 < d - k by dsimp [ι]; omega, ↓reduceIte] at hlo
            have hxj : 0 < x (ι j) := (mem_orthogonalChamber_iff.mp hx) (ι j) (by simp [ι])
            have hy_sq := pow_le_pow_left₀ (add_pos hxj hδ).le hlo 2
            have hx_sq : (1 / K ^ 2) * x (ι j) ^ 2 ≤ x (ι j) ^ 2 := mul_le_of_le_one_left
              (sq_nonneg _) ((div_le_one (sq_pos_of_pos hK0)).mpr (by nlinarith))
            have hδ_sq : (1 / K ^ 2) * r ^ 2 = δ ^ 2 := by dsimp only [δ]; rw [div_pow]; ring
            nlinarith [mul_pos hxj hδ]
  have hge := setIntegral_ge_of_const_le_real
    (measurableSet_Icc.preimage (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm.measurable)
    ((measure_mono (hB_sub.trans Set.inter_subset_left)).trans_lt
      (measure_ball_lt_top (μ := volume) (x := x) (r := r))).ne
    hB_val ((integrableOn_orthogonalHarmonicProfile_sq d k hk x r).mono_set hB_sub)
  have hmono : ∫ y in B, (orthogonalHarmonicProfile d k hk y) ^ 2 ≤
      orthogonalVolumeProfile d k hk x r :=
    setIntegral_mono_set (integrableOn_orthogonalHarmonicProfile_sq d k hk x r)
      (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
      (ae_subset.mpr (by simp [Set.sdiff_eq_empty.mpr hB_sub]))
  calc (1 / K) ^ d * (1 / K ^ 2) ^ k * (r ^ d * ∏ j : Fin k, (x (ι j) ^ 2 + r ^ 2))
      = ((1 / K ^ 2) ^ k * ∏ j : Fin k, (x (ι j) ^ 2 + r ^ 2)) * ((1 / K) ^ d * r ^ d) := by ring
    _ ≤ ((1 / K ^ 2) ^ k * ∏ j : Fin k, (x (ι j) ^ 2 + r ^ 2)) * volume.real B :=
        mul_le_mul_of_nonneg_left hB_vol
          (mul_nonneg (by positivity) (Finset.prod_nonneg fun _ _ ↦ by positivity))
    _ ≤ orthogonalVolumeProfile d k hk x r := hge.trans hmono

/-- Uniform volume-profile comparability `V_{h^2}(x, r) ≃ r^d ∏ j, (x_{d-k+j}^2 + r^2)`. -/
theorem isUniformlyComparableOn_orthogonalVolumeProfile {d k : ℕ} (hk : k ≤ d) :
    IsUniformlyComparableOn
      {p : EuclideanSpace ℝ (Fin d) × ℝ | p.1 ∈ orthogonalChamber d k ∧ 0 < p.2}
      (fun p ↦ orthogonalVolumeProfile d k hk p.1 p.2)
      (fun p ↦ p.2 ^ d * ∏ j : Fin k, (p.1 ⟨d - k + j.1, by omega⟩ ^ 2 + p.2 ^ 2)) := by
  rw [isUniformlyComparableOn_iff_exists_pos]
  refine ⟨(1 / (4 * ((d : ℝ) + 1))) ^ d * (1 / (4 * ((d : ℝ) + 1)) ^ 2) ^ k,
    2 ^ k * (MeasureTheory.volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)).toReal,
    by positivity, mul_pos (by positivity) (volume_unitBall_pos d), fun ⟨x, r⟩ ⟨hx, hr⟩ ↦
      ⟨mul_pos (pow_pos hr _) (Finset.prod_pos fun _ _ ↦ by positivity),
        orthogonalVolumeProfile_lower hk hx hr, orthogonalVolumeProfile_upper hk x hr⟩⟩

/-- Parabolic-radius specialization `r = √t` of
`isUniformlyComparableOn_orthogonalVolumeProfile`. -/
theorem isUniformlyComparableOn_orthogonalVolumeProfile_sqrt {d k : ℕ} (hk : k ≤ d) :
    IsUniformlyComparableOn
      {p : EuclideanSpace ℝ (Fin d) × ℝ | p.1 ∈ orthogonalChamber d k ∧ 0 < p.2}
      (fun p ↦ orthogonalVolumeProfile d k hk p.1 (Real.sqrt p.2))
      (fun p ↦ p.2 ^ ((d : ℝ) / 2) *
        ∏ j : Fin k, (p.1 ⟨d - k + j.1, by omega⟩ ^ 2 + p.2)) := by
  have hpull := (isUniformlyComparableOn_orthogonalVolumeProfile hk).comp_mapsTo
    (f := fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ (p.1, Real.sqrt p.2))
    (T := {p : EuclideanSpace ℝ (Fin d) × ℝ | p.1 ∈ orthogonalChamber d k ∧ 0 < p.2})
    fun p hp ↦ ⟨hp.1, Real.sqrt_pos.mpr hp.2⟩
  refine (IsUniformlyComparableOn.congr (fun _ _ ↦ rfl) fun p hp ↦ ?_).mp hpull
  have ht : 0 < p.2 := hp.2; dsimp only
  rw [Real.sq_sqrt ht.le, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul ht.le]
  congr 2; ring

/-- Gaussian absorption inequality `(a + 1)(b + 1) ≤ C (a b + 1) exp(ε (a - b)^2)`. -/
theorem add_one_mul_le_mul_add_one_exp {ε : ℝ} (hε : 0 < ε) :
    ∃ C > 0, ∀ a > 0, ∀ b > 0,
      (a + 1) * (b + 1) ≤ C * (a * b + 1) * Real.exp (ε * (a - b) ^ 2) :=
  exists_add_one_mul_le_mul_add_one_exp hε

/-- Parabolically rescaled Gaussian absorption inequality for `x, y, t > 0`. -/
theorem mul_add_sqrt_le_mul_add_exp {ε : ℝ} (hε : 0 < ε) :
    ∃ C > 0, ∀ x > 0, ∀ y > 0, ∀ t > 0,
      (x + Real.sqrt t) * (y + Real.sqrt t) ≤
        C * (x * y + t) * Real.exp (ε * (x - y) ^ 2 / t) := by
  obtain ⟨C, hC, h⟩ := add_one_mul_le_mul_add_one_exp hε
  refine ⟨C, hC, fun x hx y hy t ht ↦ ?_⟩
  have hst0 : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht).ne'
  have hsq : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht.le
  have h1 := h (x / Real.sqrt t) (div_pos hx (Real.sqrt_pos.mpr ht))
    (y / Real.sqrt t) (div_pos hy (Real.sqrt_pos.mpr ht))
  rw [show ε * (x / Real.sqrt t - y / Real.sqrt t) ^ 2 = ε * (x - y) ^ 2 / t by
    rw [← sub_div, div_pow, hsq]; ring] at h1
  calc (x + Real.sqrt t) * (y + Real.sqrt t)
      = (x / Real.sqrt t + 1) * (y / Real.sqrt t + 1) * t := by field_simp; rw [hsq]
    _ ≤ C * (x / Real.sqrt t * (y / Real.sqrt t) + 1) * Real.exp (ε * (x - y) ^ 2 / t) * t :=
        mul_le_mul_of_nonneg_right h1 ht.le
    _ = C * (x * y + t) * Real.exp (ε * (x - y) ^ 2 / t) := by field_simp; rw [hsq]; ring

private lemma isUniformlyComparableOn_sqrt {α : Type*} {S : Set α} {X Y : α → ℝ}
    (h : IsUniformlyComparableOn S X Y) :
    IsUniformlyComparableOn S (fun ω ↦ Real.sqrt (X ω)) (fun ω ↦ Real.sqrt (Y ω)) := by
  obtain ⟨C, hC, hω⟩ := h; have hC0 : 0 < C := zero_lt_one.trans_le hC
  refine ⟨Real.sqrt C, Real.le_sqrt_of_sq_le (by nlinarith), fun ω hm ↦ ?_⟩
  obtain ⟨hY, hlo, hhi⟩ := hω ω hm
  refine ⟨Real.sqrt_pos.mpr hY, ?_, ?_⟩
  · rw [← Real.sqrt_inv, ← Real.sqrt_mul (inv_nonneg.mpr hC0.le)]; exact Real.sqrt_le_sqrt hlo
  · rw [← Real.sqrt_mul hC0.le]; exact Real.sqrt_le_sqrt hhi

private lemma dirichlet_profile_ratio_comparable {d k : ℕ} (hk : k ≤ d) :
    IsUniformlyComparableOn
      {p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) × ℝ |
        p.1 ∈ orthogonalChamber d k ∧ p.2.1 ∈ orthogonalChamber d k ∧ 0 < p.2.2}
      (fun p ↦ orthogonalHarmonicProfile d k hk p.1 * orthogonalHarmonicProfile d k hk p.2.1 /
        Real.sqrt (orthogonalVolumeProfile d k hk p.1 (Real.sqrt p.2.2) *
          orthogonalVolumeProfile d k hk p.2.1 (Real.sqrt p.2.2)))
      (fun p ↦ p.2.2 ^ (-(d : ℝ) / 2) * ∏ j : Fin k,
        (p.1 ⟨d - k + j.1, by omega⟩ * p.2.1 ⟨d - k + j.1, by omega⟩) /
          Real.sqrt ((p.1 ⟨d - k + j.1, by omega⟩ ^ 2 + p.2.2) *
            (p.2.1 ⟨d - k + j.1, by omega⟩ ^ 2 + p.2.2))) := by
  let S : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) × ℝ) :=
    {p | p.1 ∈ orthogonalChamber d k ∧ p.2.1 ∈ orthogonalChamber d k ∧ 0 < p.2.2}
  let ι : Fin k → Fin d := fun j ↦ ⟨d - k + j.1, by omega⟩
  have hVx := (isUniformlyComparableOn_orthogonalVolumeProfile_sqrt hk).comp_mapsTo
    (f := fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) × ℝ ↦ (p.1, p.2.2))
    (T := S) fun _ hp ↦ ⟨hp.1, hp.2.2⟩
  have hVy := (isUniformlyComparableOn_orthogonalVolumeProfile_sqrt hk).comp_mapsTo
    (f := fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) × ℝ ↦ (p.2.1, p.2.2))
    (T := S) fun _ hp ↦ ⟨hp.2.1, hp.2.2⟩
  have hnum : IsUniformlyComparableOn S
      (fun p ↦ orthogonalHarmonicProfile d k hk p.1 * orthogonalHarmonicProfile d k hk p.2.1)
      (fun p ↦ orthogonalHarmonicProfile d k hk p.1 * orthogonalHarmonicProfile d k hk p.2.1) :=
    IsUniformlyComparableOn.refl fun _ hp ↦
      mul_pos (orthogonalHarmonicProfile_pos hk hp.1) (orthogonalHarmonicProfile_pos hk hp.2.1)
  refine (IsUniformlyComparableOn.congr (fun _ _ ↦ rfl) fun p hp ↦ ?_).mp
    (hnum.div (isUniformlyComparableOn_sqrt (hVx.mul hVy)))
  have ht : 0 < p.2.2 := hp.2.2; have htd : 0 < p.2.2 ^ ((d : ℝ) / 2) := Real.rpow_pos_of_pos ht _
  dsimp only
  rw [orthogonalHarmonicProfile_def, orthogonalHarmonicProfile_def, ← Finset.prod_mul_distrib,
    show (p.2.2 ^ ((d : ℝ) / 2) * ∏ j : Fin k, (p.1 (ι j) ^ 2 + p.2.2)) *
        (p.2.2 ^ ((d : ℝ) / 2) * ∏ j : Fin k, (p.2.1 (ι j) ^ 2 + p.2.2)) =
        (p.2.2 ^ ((d : ℝ) / 2)) ^ 2 * ∏ j : Fin k,
          ((p.1 (ι j) ^ 2 + p.2.2) * (p.2.1 (ι j) ^ 2 + p.2.2)) by
      rw [Finset.prod_mul_distrib]; ring,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq htd.le,
    Real.sqrt_prod Finset.univ fun _ _ ↦ by positivity,
    Finset.prod_div_distrib, show -(d : ℝ) / 2 = -((d : ℝ) / 2) by ring, Real.rpow_neg ht.le]
  ring

private lemma ort_factor_le_dirichlet {a b t : ℝ} (ha : 0 < a) (hb : 0 < b) (ht : 0 < t) :
    a * b / Real.sqrt ((a ^ 2 + t) * (b ^ 2 + t)) ≤ a * b / (a * b + t) :=
  div_le_div_of_nonneg_left (mul_pos ha hb).le (by positivity)
    (Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg (a - b)]))

private lemma ort_dirichlet_le_factor {a b t ε C : ℝ} (ha : 0 < a) (hb : 0 < b) (ht : 0 < t)
    (habs : (a + Real.sqrt t) * (b + Real.sqrt t) ≤
      C * (a * b + t) * Real.exp (ε * (a - b) ^ 2 / t)) :
    a * b / (a * b + t) ≤
      C * (a * b / Real.sqrt ((a ^ 2 + t) * (b ^ 2 + t))) * Real.exp (ε * (a - b) ^ 2 / t) := by
  have hsq : ∀ {z : ℝ}, 0 < z → z ^ 2 + t ≤ (z + Real.sqrt t) ^ 2 := fun hz ↦ by
    rw [add_sq, Real.sq_sqrt ht.le]
    linarith [mul_nonneg (mul_nonneg zero_le_two hz.le) (Real.sqrt_nonneg t)]
  have hs_pos : 0 < Real.sqrt ((a ^ 2 + t) * (b ^ 2 + t)) := Real.sqrt_pos.mpr (by positivity)
  have hs_le : Real.sqrt ((a ^ 2 + t) * (b ^ 2 + t)) ≤
      C * (a * b + t) * Real.exp (ε * (a - b) ^ 2 / t) :=
    (Real.sqrt_le_iff.mpr ⟨mul_nonneg (add_nonneg ha.le (Real.sqrt_nonneg _))
        (add_nonneg hb.le (Real.sqrt_nonneg _)), by
      rw [mul_pow]; exact mul_le_mul (hsq ha) (hsq hb) (by positivity) (sq_nonneg _)⟩).trans habs
  refine (div_le_iff₀ (by positivity)).mpr ?_
  calc a * b = (a * b / Real.sqrt ((a ^ 2 + t) * (b ^ 2 + t))) *
          Real.sqrt ((a ^ 2 + t) * (b ^ 2 + t)) := (div_mul_cancel₀ _ hs_pos.ne').symm
    _ ≤ (a * b / Real.sqrt ((a ^ 2 + t) * (b ^ 2 + t))) *
          (C * (a * b + t) * Real.exp (ε * (a - b) ^ 2 / t)) :=
        mul_le_mul_of_nonneg_left hs_le (div_nonneg (mul_pos ha hb).le hs_pos.le)
    _ = _ := by ring

private lemma sum_ort_sq_le_norm_sq {d k : ℕ} (hk : k ≤ d) (x y : EuclideanSpace ℝ (Fin d)) :
    ∑ j : Fin k, (x ⟨d - k + j.1, by omega⟩ - y ⟨d - k + j.1, by omega⟩) ^ 2 ≤ ‖x - y‖ ^ 2 := by
  rw [euclideanSpace_norm_sq]
  let f : Fin k ↪ Fin d := ⟨fun j ↦ ⟨d - k + j.1, by omega⟩, fun a b hab ↦ Fin.ext <| by
    have := congr_arg Fin.val hab; dsimp at this; omega⟩
  rw [show ∑ j : Fin k, (x ⟨d - k + j.1, by omega⟩ - y ⟨d - k + j.1, by omega⟩) ^ 2 =
      ∑ i ∈ Finset.univ.map f, (x - y) i ^ 2 by rw [Finset.sum_map]; rfl]
  exact Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _

/-- Explicit Gaussian lower bound (`c₁ = 1 / 4`) for the Dirichlet orthogonal heat kernel. -/
theorem orthogonalDet_gaussian_lower_bound {d k : ℕ} (hk : k ≤ d) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ x ∈ orthogonalChamber d k, ∀ y ∈ orthogonalChamber d k, ∀ t > 0,
      C⁻¹ * (orthogonalHarmonicProfile d k hk x * orthogonalHarmonicProfile d k hk y /
          Real.sqrt (orthogonalVolumeProfile d k hk x (Real.sqrt t) *
            orthogonalVolumeProfile d k hk y (Real.sqrt t))) *
        Real.exp (-(1 / 4 : ℝ) * (‖x - y‖ ^ 2 / t)) ≤
      weylEtaHeatKernel (orthogonalRootSystem d k) (orthogonalSignChar hk (fun _ ↦ 1)) t x y := by
  let η : Fin k → ZMod 2 := fun _ ↦ 1; let ι : Fin k → Fin d := fun j ↦ ⟨d - k + j.1, by omega⟩
  obtain ⟨C₁, hC₁, hker⟩ := isUniformlyComparableOn_orthogonalHeatKernel hk η
  obtain ⟨C₂, hC₂, hprof⟩ := dirichlet_profile_ratio_comparable hk
  refine ⟨max 1 (C₁ * C₂ * (4 * Real.pi) ^ ((d : ℝ) / 2)), le_max_left _ _,
    fun x hx y hy t ht ↦ ?_⟩
  obtain ⟨_, hlo_k, _⟩ := hker (x, y, t) ⟨hx, hy, ht⟩
  obtain ⟨_, _, hhi_p⟩ := hprof (x, y, t) ⟨hx, hy, ht⟩; dsimp only at hlo_k hhi_p
  have hxj : ∀ j, 0 < x (ι j) := fun j ↦ (mem_orthogonalChamber_iff.mp hx) (ι j) (by simp [ι])
  have hyj : ∀ j, 0 < y (ι j) := fun j ↦ (mem_orthogonalChamber_iff.mp hy) (ι j) (by simp [ι])
  set P : ℝ := orthogonalHarmonicProfile d k hk x * orthogonalHarmonicProfile d k hk y /
    Real.sqrt (orthogonalVolumeProfile d k hk x (Real.sqrt t) *
      orthogonalVolumeProfile d k hk y (Real.sqrt t))
  set Q : ℝ := ∏ j : Fin k, (x (ι j) * y (ι j)) / Real.sqrt ((x (ι j) ^ 2 + t) * (y (ι j) ^ 2 + t))
  set R : ℝ := ∏ j ∈ orthogonalDirichletIndexSet η, (x (ι j) * y (ι j)) / (x (ι j) * y (ι j) + t)
  have hprod : Q ≤ R := by
    dsimp only [Q, R]
    rw [show orthogonalDirichletIndexSet η = Finset.univ from orthogonalDirichletIndexSet_one]
    exact Finset.prod_le_prod₀ (fun j _ ↦ div_nonneg (mul_nonneg (hxj j).le (hyj j).le)
      (Real.sqrt_nonneg _)) fun j _ ↦ ort_factor_le_dirichlet (hxj j) (hyj j) ht
  have hC1 : 0 < C₁ := zero_lt_one.trans_le hC₁; have hC2 : 0 < C₂ := zero_lt_one.trans_le hC₂
  have hc_pos : 0 < (4 * Real.pi) ^ (-(d : ℝ) / 2) := by positivity
  have hCinv : (max 1 (C₁ * C₂ * (4 * Real.pi) ^ ((d : ℝ) / 2)))⁻¹ ≤
      C₁⁻¹ * (4 * Real.pi) ^ (-(d : ℝ) / 2) * C₂⁻¹ := by
    rw [show C₁⁻¹ * (4 * Real.pi) ^ (-(d : ℝ) / 2) * C₂⁻¹ =
        (C₁ * C₂ * (4 * Real.pi) ^ ((d : ℝ) / 2))⁻¹ by
      rw [show -(d : ℝ) / 2 = -((d : ℝ) / 2) by ring, Real.rpow_neg (by positivity)]; ring]
    exact inv_anti₀ (by positivity) (le_max_right _ _)
  have h1 : (max 1 (C₁ * C₂ * (4 * Real.pi) ^ ((d : ℝ) / 2)))⁻¹ * P ≤
      C₁⁻¹ * ((4 * Real.pi) ^ (-(d : ℝ) / 2) * t ^ (-(d : ℝ) / 2) * R) :=
    (mul_le_mul_of_nonneg_right hCinv (div_nonneg (mul_pos (orthogonalHarmonicProfile_pos hk hx)
      (orthogonalHarmonicProfile_pos hk hy)).le (Real.sqrt_nonneg _))).trans <|
      (by rw [mul_assoc _ C₂⁻¹, mul_le_mul_iff_right₀ (mul_pos (inv_pos.mpr hC1) hc_pos)]
          exact (inv_mul_le_iff₀ hC2).mpr (by linarith) : _ ≤
        C₁⁻¹ * (4 * Real.pi) ^ (-(d : ℝ) / 2) * (t ^ (-(d : ℝ) / 2) * Q)).trans <|
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hprod
        (Real.rpow_pos_of_pos ht (-(d : ℝ) / 2)).le)
        (mul_pos (inv_pos.mpr hC1) hc_pos).le).trans_eq (by ring)
  rw [TauCeti.heatKernel_apply, finrank_euclideanSpace_fin, Real.mul_rpow (by positivity) ht.le,
    show -‖x - y‖ ^ 2 / (4 * t) = -(1 / 4 : ℝ) * (‖x - y‖ ^ 2 / t) by ring] at hlo_k
  exact ((mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le).trans_eq (by ring)).trans hlo_k

/-- Explicit Gaussian upper bound for any `c₂ < 1 / 4` (in particular any `0 < c₂ < 1 / 4`) on the
Dirichlet orthogonal heat kernel. -/
theorem orthogonalDet_gaussian_upper_bound {d k : ℕ} (hk : k ≤ d) {c₂ : ℝ} (hc₂4 : c₂ < 1 / 4) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ x ∈ orthogonalChamber d k, ∀ y ∈ orthogonalChamber d k, ∀ t > 0,
      weylEtaHeatKernel (orthogonalRootSystem d k) (orthogonalSignChar hk (fun _ ↦ 1)) t x y ≤
        C * (orthogonalHarmonicProfile d k hk x * orthogonalHarmonicProfile d k hk y /
            Real.sqrt (orthogonalVolumeProfile d k hk x (Real.sqrt t) *
              orthogonalVolumeProfile d k hk y (Real.sqrt t))) *
          Real.exp (-c₂ * (‖x - y‖ ^ 2 / t)) := by
  let η : Fin k → ZMod 2 := fun _ ↦ 1; let ι : Fin k → Fin d := fun j ↦ ⟨d - k + j.1, by omega⟩
  let ε : ℝ := 1 / 4 - c₂; have hε : 0 < ε := sub_pos.mpr hc₂4
  obtain ⟨C₁, hC₁, hker⟩ := isUniformlyComparableOn_orthogonalHeatKernel hk η
  obtain ⟨C₂, hC₂, hprof⟩ := dirichlet_profile_ratio_comparable hk
  obtain ⟨C_ε, hCε, habs⟩ := mul_add_sqrt_le_mul_add_exp hε
  refine ⟨max 1 (C₁ * (4 * Real.pi) ^ (-(d : ℝ) / 2) * C_ε ^ k * C₂), le_max_left _ _,
    fun x hx y hy t ht ↦ ?_⟩
  obtain ⟨_, _, hhi_k⟩ := hker (x, y, t) ⟨hx, hy, ht⟩
  obtain ⟨_, hlo_p, _⟩ := hprof (x, y, t) ⟨hx, hy, ht⟩; dsimp only at hhi_k hlo_p
  have hxj : ∀ j, 0 < x (ι j) := fun j ↦ (mem_orthogonalChamber_iff.mp hx) (ι j) (by simp [ι])
  have hyj : ∀ j, 0 < y (ι j) := fun j ↦ (mem_orthogonalChamber_iff.mp hy) (ι j) (by simp [ι])
  set P : ℝ := orthogonalHarmonicProfile d k hk x * orthogonalHarmonicProfile d k hk y /
    Real.sqrt (orthogonalVolumeProfile d k hk x (Real.sqrt t) *
      orthogonalVolumeProfile d k hk y (Real.sqrt t))
  set Q : ℝ := ∏ j : Fin k, (x (ι j) * y (ι j)) / Real.sqrt ((x (ι j) ^ 2 + t) * (y (ι j) ^ 2 + t))
  set R : ℝ := ∏ j ∈ orthogonalDirichletIndexSet η, (x (ι j) * y (ι j)) / (x (ι j) * y (ι j) + t)
  have hprod : R ≤ C_ε ^ k * Q * Real.exp (ε * (‖x - y‖ ^ 2 / t)) := by
    dsimp only [Q, R]
    rw [show orthogonalDirichletIndexSet η = Finset.univ from orthogonalDirichletIndexSet_one]
    calc ∏ j : Fin k, _
        ≤ ∏ j : Fin k, (C_ε * ((x (ι j) * y (ι j)) /
            Real.sqrt ((x (ι j) ^ 2 + t) * (y (ι j) ^ 2 + t))) *
            Real.exp (ε * (x (ι j) - y (ι j)) ^ 2 / t)) :=
          Finset.prod_le_prod₀ (fun j _ ↦ div_nonneg (mul_nonneg (hxj j).le (hyj j).le)
            (add_nonneg (mul_nonneg (hxj j).le (hyj j).le) ht.le)) fun j _ ↦
              ort_dirichlet_le_factor (hxj j) (hyj j) ht (habs _ (hxj j) _ (hyj j) t ht)
      _ = C_ε ^ k * (∏ j : Fin k, (x (ι j) * y (ι j)) /
            Real.sqrt ((x (ι j) ^ 2 + t) * (y (ι j) ^ 2 + t))) *
            Real.exp (ε * (∑ j : Fin k, (x (ι j) - y (ι j)) ^ 2) / t) := by
          simp_rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
            ← Real.exp_sum, ← Finset.sum_div, ← Finset.mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by
          rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left
            (div_le_div_of_nonneg_right (sum_ort_sq_le_norm_sq hk x y) ht.le) hε.le))
          (mul_nonneg (by positivity) (Finset.prod_nonneg fun j _ ↦
            div_nonneg (mul_nonneg (hxj j).le (hyj j).le) (Real.sqrt_nonneg _)))
  have hmid : C₁ * (4 * Real.pi) ^ (-(d : ℝ) / 2) * C_ε ^ k * (t ^ (-(d : ℝ) / 2) * Q) ≤
      max 1 (C₁ * (4 * Real.pi) ^ (-(d : ℝ) / 2) * C_ε ^ k * C₂) * P :=
    (mul_le_mul_of_nonneg_left ((inv_mul_le_iff₀ (zero_lt_one.trans_le hC₂)).mp hlo_p)
      (by positivity)).trans (by
        rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (le_max_right _ _) (div_nonneg (mul_pos
          (orthogonalHarmonicProfile_pos hk hx) (orthogonalHarmonicProfile_pos hk hy)).le
          (Real.sqrt_nonneg _)))
  refine (hhi_k.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hprod
    (TauCeti.heatKernel_pos ht _).le) (zero_lt_one.trans_le hC₁).le)).trans ?_
  rw [TauCeti.heatKernel_apply, finrank_euclideanSpace_fin, Real.mul_rpow (by positivity) ht.le]
  calc _ = C₁ * (4 * Real.pi) ^ (-(d : ℝ) / 2) * C_ε ^ k * (t ^ (-(d : ℝ) / 2) * Q) *
          Real.exp (-c₂ * (‖x - y‖ ^ 2 / t)) := by
        rw [show Real.exp (-c₂ * (‖x - y‖ ^ 2 / t)) =
          Real.exp (-‖x - y‖ ^ 2 / (4 * t)) * Real.exp (ε * (‖x - y‖ ^ 2 / t)) by
          rw [← Real.exp_add]; congr 1; dsimp only [ε]; ring]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hmid (Real.exp_pos _).le

/-- Qualitatively sharp Gaussian bound for the Dirichlet orthogonal heat kernel (`η = det`). -/
theorem isQualitativelySharpGaussianOn_orthogonal_det {d k : ℕ} (hk : k ≤ d) :
    IsQualitativelySharpGaussianOn
      {p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) × ℝ |
        p.1 ∈ orthogonalChamber d k ∧ p.2.1 ∈ orthogonalChamber d k ∧ 0 < p.2.2}
      (fun p ↦ weylEtaHeatKernel (orthogonalRootSystem d k)
        (orthogonalSignChar hk (fun _ ↦ 1)) p.2.2 p.1 p.2.1)
      (fun p ↦ orthogonalHarmonicProfile d k hk p.1 * orthogonalHarmonicProfile d k hk p.2.1 /
        Real.sqrt (orthogonalVolumeProfile d k hk p.1 (Real.sqrt p.2.2) *
          orthogonalVolumeProfile d k hk p.2.1 (Real.sqrt p.2.2)))
      (fun p ↦ ‖p.1 - p.2.1‖ ^ 2 / p.2.2) := by
  obtain ⟨C₁, hC₁, hlo⟩ := orthogonalDet_gaussian_lower_bound hk
  obtain ⟨C₂, hC₂, hhi⟩ := orthogonalDet_gaussian_upper_bound hk (c₂ := (1 / 8 : ℝ)) (by norm_num)
  obtain ⟨C₃, hC₃, hprof⟩ := dirichlet_profile_ratio_comparable hk
  refine ⟨max C₁ C₂, 1 / 4, 1 / 8, hC₁.trans (le_max_left _ _), by norm_num, by norm_num, ?_⟩
  rintro ⟨x, y, t⟩ ⟨hx, hy, ht⟩
  obtain ⟨hpos_r, hV_lo, _⟩ := hprof (x, y, t) ⟨hx, hy, ht⟩
  have hV_pos := (mul_pos (inv_pos.mpr (zero_lt_one.trans_le hC₃)) hpos_r).trans_le hV_lo
  refine ⟨hV_pos, div_nonneg (sq_nonneg _) ht.le,
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (inv_anti₀ (zero_lt_one.trans_le hC₁) (le_max_left _ _)) hV_pos.le)
      (Real.exp_pos _).le).trans (hlo x hx y hy t ht),
    (hhi x hx y hy t ht).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hV_pos.le) (Real.exp_pos _).le)⟩

end HarmonicProfileAndGaussianBounds

/-! ### Long-time decay and half-space Saloff-Coste refutation -/

section LongTimeAndHalfSpace

/-- Long-time decay for fixed `x, y ∈ orthogonalChamber d k`: on `[1, ∞)`, the orthogonal `η`-heat
kernel is uniformly comparable to `t ^ (-d / 2 - #J_η)`. -/
theorem isUniformlyComparableOn_orthogonalHeatKernel_longTime {d k : ℕ} (hk : k ≤ d)
    (η : Fin k → ZMod 2) {x y : EuclideanSpace ℝ (Fin d)} (hx : x ∈ orthogonalChamber d k)
    (hy : y ∈ orthogonalChamber d k) :
    IsUniformlyComparableOn (Set.Ici (1 : ℝ))
      (fun t ↦ weylEtaHeatKernel (orthogonalRootSystem d k) (orthogonalSignChar hk η) t x y)
      (fun t ↦ t ^ (-(d : ℝ) / 2 - (orthogonalDirichletIndexSet η).card)) := by
  have hpull := (isUniformlyComparableOn_orthogonalHeatKernel hk η).comp_mapsTo
    (f := fun t : ℝ ↦ (x, y, t)) (T := Set.Ici (1 : ℝ))
    fun t (ht : 1 ≤ t) ↦ ⟨hx, hy, zero_lt_one.trans_le ht⟩
  have hgauss : IsUniformlyComparableOn (Set.Ici (1 : ℝ))
      (fun t ↦ TauCeti.heatKernel t (x - y)) (fun t ↦ t ^ (-(d : ℝ) / 2)) := by
    rw [isUniformlyComparableOn_iff_exists_pos]
    refine ⟨(4 * Real.pi) ^ (-(d : ℝ) / 2) * Real.exp (-‖x - y‖ ^ 2 / 4),
      (4 * Real.pi) ^ (-(d : ℝ) / 2), by positivity, by positivity, fun t (ht : 1 ≤ t) ↦ ?_⟩
    have ht0 : 0 < t := zero_lt_one.trans_le ht
    rw [TauCeti.heatKernel_apply, finrank_euclideanSpace_fin, Real.mul_rpow (by positivity) ht0.le]
    have hexp_lo : Real.exp (-‖x - y‖ ^ 2 / 4) ≤ Real.exp (-‖x - y‖ ^ 2 / (4 * t)) :=
      Real.exp_le_exp.mpr <| by
        rw [neg_div, neg_div, neg_le_neg_iff]
        exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith)
    have hexp_hi : Real.exp (-‖x - y‖ ^ 2 / (4 * t)) ≤ 1 := Real.exp_le_one_iff.mpr
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))
    refine ⟨Real.rpow_pos_of_pos ht0 _,
      by rw [mul_right_comm]; exact mul_le_mul_of_nonneg_left hexp_lo (by positivity),
      (mul_le_mul_of_nonneg_left hexp_hi (by positivity)).trans_eq (mul_one _)⟩
  have hfac : ∀ j ∈ orthogonalDirichletIndexSet η, IsUniformlyComparableOn (Set.Ici (1 : ℝ))
      (fun t ↦ (x ⟨d - k + j.1, by omega⟩ * y ⟨d - k + j.1, by omega⟩) /
        (x ⟨d - k + j.1, by omega⟩ * y ⟨d - k + j.1, by omega⟩ + t))
      (fun t ↦ t⁻¹) := fun j _ ↦ by
    set a : ℝ := x ⟨d - k + j.1, by omega⟩ * y ⟨d - k + j.1, by omega⟩
    have ha : 0 < a := mul_pos ((mem_orthogonalChamber_iff.mp hx) _ (by simp))
      ((mem_orthogonalChamber_iff.mp hy) _ (by simp))
    rw [isUniformlyComparableOn_iff_exists_pos]
    refine ⟨a / (a + 1), a, div_pos ha (by linarith), ha, fun t (ht : 1 ≤ t) ↦
      ⟨inv_pos.mpr (zero_lt_one.trans_le ht), by
        rw [← div_eq_mul_inv, div_div]
        exact div_le_div_of_nonneg_left ha.le (by positivity) (by nlinarith),
        by rw [← div_eq_mul_inv]
           exact div_le_div_of_nonneg_left ha.le (zero_lt_one.trans_le ht) (by linarith)⟩⟩
  refine (IsUniformlyComparableOn.congr (fun _ _ ↦ rfl) fun t ht ↦ ?_).mp
    (hpull.trans (hgauss.mul (IsUniformlyComparableOn.finset_prod hfac)))
  have ht0 : 0 < t := zero_lt_one.trans_le (Set.mem_Ici.mp ht)
  rw [Finset.prod_const, inv_pow, ← Real.rpow_natCast, ← Real.rpow_neg ht0.le,
    ← Real.rpow_add ht0, sub_eq_add_neg]

/-- Half-space Dirichlet heat-kernel comparability (`k = 1`, `η = fun _ ↦ 1`) for `1 ≤ d`. -/
theorem isUniformlyComparableOn_orthogonalHalfSpace_dirichlet {d : ℕ} (hd : 1 ≤ d) :
    IsUniformlyComparableOn
      {p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) × ℝ |
        p.1 ∈ orthogonalChamber d 1 ∧ p.2.1 ∈ orthogonalChamber d 1 ∧ 0 < p.2.2}
      (fun p ↦ weylEtaHeatKernel (orthogonalRootSystem d 1)
        (orthogonalSignChar hd (fun _ ↦ 1)) p.2.2 p.1 p.2.1)
      (fun p ↦ (p.1 ⟨d - 1, by omega⟩ * p.2.1 ⟨d - 1, by omega⟩) /
        (p.1 ⟨d - 1, by omega⟩ * p.2.1 ⟨d - 1, by omega⟩ + p.2.2) *
        TauCeti.heatKernel p.2.2 (p.1 - p.2.1)) := by
  refine (IsUniformlyComparableOn.congr (fun _ _ ↦ rfl) fun p _ ↦ ?_).mp
    (isUniformlyComparableOn_orthogonalHeatKernel hd (fun _ : Fin 1 ↦ (1 : ZMod 2)))
  dsimp only; rw [orthogonalDirichletIndexSet_one, Fin.prod_univ_one]; simp [mul_comm]

/-- Explicit refutation of the Saloff-Coste half-space equivalence on `orthogonalChamber d 1`
for every `1 ≤ d`. -/
theorem not_isUniformlyComparableOn_orthogonalHalfSpace_saloffCoste {d : ℕ} (hd : 1 ≤ d) :
    ¬ IsUniformlyComparableOn
      {p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) × ℝ |
        p.1 ∈ orthogonalChamber d 1 ∧ p.2.1 ∈ orthogonalChamber d 1 ∧ 0 < p.2.2}
      (fun p ↦ weylEtaHeatKernel (orthogonalRootSystem d 1)
        (orthogonalSignChar hd (fun _ ↦ 1)) p.2.2 p.1 p.2.1)
      (fun p ↦ (p.1 ⟨d - 1, by omega⟩ * p.2.1 ⟨d - 1, by omega⟩ /
        ((p.1 ⟨d - 1, by omega⟩ + Real.sqrt p.2.2) *
          (p.2.1 ⟨d - 1, by omega⟩ + Real.sqrt p.2.2))) *
        TauCeti.heatKernel p.2.2 (p.1 - p.2.1)) := by
  intro hSC; let e : Fin d := ⟨d - 1, by omega⟩
  have hmem : ∀ {a : ℝ}, 0 < a → EuclideanSpace.single e a ∈ orthogonalChamber d 1 := fun ha ↦
    mem_orthogonalChamber_iff.mpr fun j hj ↦ by
      have : j = e := Fin.ext (by dsimp [e]; omega); subst this; simpa using ha
  obtain ⟨C, hC, hq⟩ := (hSC.symm.trans (isUniformlyComparableOn_orthogonalHalfSpace_dirichlet hd))
    |>.comp_mapsTo (f := fun q : ℝ × ℝ ↦ (EuclideanSpace.single e q.1,
      EuclideanSpace.single e q.2, (1 : ℝ))) (T := {q : ℝ × ℝ | 0 < q.1 ∧ 0 < q.2})
      fun _ hq ↦ ⟨hmem hq.1, hmem hq.2, zero_lt_one⟩
  have hC0 : 0 < C := zero_lt_one.trans_le hC; have h2C : 0 < 2 * C := by positivity
  obtain ⟨_, hlo, _⟩ := hq (2 * C, (2 * C)⁻¹) ⟨h2C, inv_pos.mpr h2C⟩; dsimp only at hlo
  have hs : ∀ a : ℝ, (EuclideanSpace.single e a) e = a := fun a ↦ by simp
  rw [hs, hs, Real.sqrt_one, mul_inv_cancel₀ h2C.ne', ← mul_assoc] at hlo
  have hdiv : C⁻¹ * (1 / 2 : ℝ) ≤ 1 / ((2 * C + 1) * ((2 * C)⁻¹ + 1)) := by
    have h := le_of_mul_le_mul_right hlo (TauCeti.heatKernel_pos zero_lt_one _)
    rwa [show (1 : ℝ) + 1 = 2 by norm_num] at h
  have hprod_pos : 0 < (2 * C + 1) * ((2 * C)⁻¹ + 1) := by positivity
  have h1 := mul_le_mul_of_nonneg_right hdiv (mul_pos h2C hprod_pos).le
  rw [show C⁻¹ * (1 / 2 : ℝ) * (2 * C * ((2 * C + 1) * ((2 * C)⁻¹ + 1))) =
      2 * C + 2 + (2 * C)⁻¹ by field_simp; ring,
    show 1 / ((2 * C + 1) * ((2 * C)⁻¹ + 1)) * (2 * C * ((2 * C + 1) * ((2 * C)⁻¹ + 1))) =
      2 * C by field_simp] at h1
  linarith [inv_pos.mpr h2C]

end LongTimeAndHalfSpace

end Papers.arxiv_2401_03957
