module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adam Bobrowski, Elżbieta Ratajczyk, "From
   snapping-out Brownian motions to Walsh’s spider processes on star-like graphs",
   arXiv:2406.16800, https://arxiv.org/abs/2406.16800, DOI: https://doi.org/10.4171/dm/1020.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Semigroups.SubspaceApproximation
public import Papers.arxiv_2406_16800.Generators

import TauCeti.LinearAlgebra.LinearPMap.Basic

/-!
# Small-$\varepsilon$ Resolvent and Semigroup Convergence to Walsh's Sticky Spider Process

Formalization of eq. `\eqref{intro:2}`, Proposition 3.1 (`\label{tmt:prop1}`), and Theorem 3.2
(`\label{conv}`) of Bobrowski–Ratajczyk (`arXiv:2406.16800`):

1. **Positive zero filter & scaled permeabilities**: `posZeroFilter` on `Set.Ioi (0 : ℝ)` encoding
   $\varepsilon \to 0^+$, and positivity/nonnegativity of $\varepsilon^{-1} c$.
2. **Limiting Walsh parameters `\eqref{intro:2}`**: normalizing constant `limitWalshNormConst`,
   weights `limitWalshAlpha`, stickiness `limitWalshBeta`, normalization $\beta + \sum_i \alpha_i
   = 1$, and the non-sticky specialization `\eqref{coo:3}` recovering `walshWeights`.
3. **Proposition 3.1 (`\label{tmt:prop1}`)**: strong resolvent convergence on $\mathfrak{F}_k$ and
   $C(S_k)$ to `limitResolventFk` / `limitResolventOnRay`, identification with Walsh's resolvent
   on $\mathfrak{F}_k^0$ and $C(K_{1,k})$, range closure equal to $\mathfrak{F}_k^0$ (resp.
   `starGraphSubmodule k`), and the continuous-orbit regularity-space characterization.
4. **Theorem 3.2 (`\label{conv}`)**: uniform convergence on compact subsets of $[0, \infty)$ of
   the snapping-out semigroups to Walsh's sticky spider semigroup on $\mathfrak{F}_k^0$ and on
   $C(K_{1,k}) \hookrightarrow C(S_k)$.
5. **Non-vacuity witness**: explicit asymmetric 3-ray sticky snapping-out system with computed
   limiting Walsh parameters and strict state-space collapse.

## Main declarations

All declarations live in `namespace Papers.«arxiv-2406.16800»`:

* `posZeroFilter`, `posZeroFilter_neBot`, `map_coe_posZeroFilter`,
  `tendsto_posZeroFilter_comp_coe_iff`, `tendsto_posZeroFilter_iff`,
  `scaledPermeability_pos`, `scaledPermeability_nonneg`.
* `limitWalshNormConst`, `limitWalshAlpha`, `limitWalshBeta`, `limitWalshNormConst_pos`,
  `limitWalshAlpha_pos`, `limitWalshAlpha_nonneg`, `limitWalshBeta_nonneg`,
  `limitWalshBeta_add_sum_limitWalshAlpha`, `limitWalshBeta_nonSticky`,
  `limitWalshAlpha_nonSticky`.
* `limitResolventFk`, `limitResolventOnRay`, `limitResolventFk_mem_F0Submodule`,
  `limitResolventOnRay_mem_starGraphSubmodule`, `limitResolventFk_eq_resolvent_walshGenerator`,
  `limitResolventOnRay_starGraphToRayContinuous`, `tendsto_resolvent_snappingOutGenerator`,
  `tendsto_resolvent_snappingOutGeneratorOnRay`, `closure_range_limitResolventFk`,
  `closure_range_limitResolventOnRay`, `mem_F0Submodule_iff_exists_continuous_tendsto`.
* `tendstoUniformlyOn_snappingOutFkSemigroup_of_isCompact`,
  `tendstoUniformlyOn_snappingOutSemigroup_of_isCompact`,
  `exists_semigroupConvergence_witness_fin_three`.

## Source correspondence

`fromsotows.tex` (`arXiv:2406.16800`):
* Eq. `\eqref{intro:2}` (lines 409–410) & `\eqref{coo:3}` (line 580): `limitWalshNormConst`,
  `limitWalshAlpha`, `limitWalshBeta`, `limitWalshBeta_add_sum_limitWalshAlpha`,
  `limitWalshBeta_nonSticky`, `limitWalshAlpha_nonSticky`.
* Proposition `\label{tmt:prop1}` (lines 526–543): `limitResolventFk`, `limitResolventOnRay`,
  `limitResolventFk_mem_F0Submodule`, `limitResolventFk_eq_resolvent_walshGenerator`,
  `limitResolventOnRay_starGraphToRayContinuous`, `tendsto_resolvent_snappingOutGenerator`,
  `tendsto_resolvent_snappingOutGeneratorOnRay`, `closure_range_limitResolventFk`,
  `closure_range_limitResolventOnRay`, `mem_F0Submodule_iff_exists_continuous_tendsto`.
* Theorem `\label{conv}` (lines 560–563): `tendstoUniformlyOn_snappingOutFkSemigroup_of_isCompact`,
  `tendstoUniformlyOn_snappingOutSemigroup_of_isCompact`.

-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal NNReal Topology Papers.arxiv_2406_16800
open Filter Finset Semigroups Set TauCeti TauCeti.Semigroups

namespace Papers.arxiv_2406_16800

/-! ### 1. Positive zero filter $\varepsilon \to 0^+$ and scaled permeabilities -/

section PositiveZeroFilter

/-- The filter $\varepsilon \to 0^+$ on the positive half-line `Set.Ioi (0 : ℝ)`. -/
abbrev posZeroFilter : Filter (Set.Ioi (0 : ℝ)) :=
  Filter.comap ((↑) : Set.Ioi (0 : ℝ) → ℝ) (𝓝 (0 : ℝ))

/-- `posZeroFilter` is nontrivial. -/
theorem posZeroFilter_neBot : posZeroFilter.NeBot := by
  rw [posZeroFilter, Filter.comap_neBot_iff]
  intro s hs
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hs
  refine ⟨⟨δ / 2, half_pos hδ⟩, hball ?_⟩
  rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hδ)]
  linarith

/-- Pushing `posZeroFilter` forward along `Subtype.val` recovers `𝓝[>] (0 : ℝ)`. -/
theorem map_coe_posZeroFilter :
    Filter.map ((↑) : Set.Ioi (0 : ℝ) → ℝ) posZeroFilter = 𝓝[>] (0 : ℝ) := by
  rw [posZeroFilter, Filter.map_comap, Subtype.range_coe_subtype]; rfl

/-- Convergence along `posZeroFilter` for a map factored through `Subtype.val` equals
right-hand convergence along `𝓝[>] (0 : ℝ)`. -/
theorem tendsto_posZeroFilter_comp_coe_iff {X : Type*} {f : ℝ → X} {l : Filter X} :
    Tendsto (fun ε : Set.Ioi (0 : ℝ) ↦ f (ε : ℝ)) posZeroFilter l ↔
      Tendsto f (𝓝[>] (0 : ℝ)) l := by
  rw [← map_coe_posZeroFilter, Filter.tendsto_map'_iff]; rfl

/-- Metric $\varepsilon$–$\delta$ characterization of convergence along `posZeroFilter`. -/
theorem tendsto_posZeroFilter_iff {X : Type*} [PseudoMetricSpace X] {f : Set.Ioi (0 : ℝ) → X}
    {l : X} :
    Tendsto f posZeroFilter (𝓝 l) ↔
      ∀ ε > 0, ∃ δ > 0, ∀ (r : ℝ) (hr : 0 < r), r < δ → dist (f ⟨r, hr⟩) l < ε := by
  rw [Metric.tendsto_nhds]
  refine forall₂_congr fun ε _ ↦ ?_
  rw [Filter.eventually_comap, Metric.eventually_nhds_iff]
  constructor
  · rintro ⟨δ, hδ, h⟩
    refine ⟨δ, hδ, fun r hr hlt ↦ h ?_ ⟨r, hr⟩ rfl⟩
    rw [Real.dist_eq, sub_zero, abs_of_pos hr]; exact hlt
  · rintro ⟨δ, hδ, h⟩
    refine ⟨δ, hδ, fun b hb ⟨r, hr⟩ hrb ↦ ?_⟩
    dsimp only at hrb; subst hrb
    rw [Real.dist_eq, sub_zero, abs_of_pos hr] at hb; exact h r hr hb

/-- Strict positivity of $\varepsilon^{-1} c_i$ when $c_i > 0$ and $\varepsilon > 0$. -/
theorem scaledPermeability_pos {k : ℕ} {c : Fin k → ℝ} (hc : ∀ i, 0 < c i) {ε : ℝ}
    (hε : 0 < ε) : ∀ i, 0 < ((ε⁻¹ • c) i) :=
  fun i ↦ mul_pos (inv_pos.mpr hε) (hc i)

/-- Nonnegativity of $\varepsilon^{-1} c_i$ when $c_i > 0$ and $\varepsilon > 0$. -/
theorem scaledPermeability_nonneg {k : ℕ} {c : Fin k → ℝ} (hc : ∀ i, 0 < c i) {ε : ℝ}
    (hε : 0 < ε) : ∀ i, 0 ≤ ((ε⁻¹ • c) i) :=
  fun i ↦ (scaledPermeability_pos hc hε i).le

end PositiveZeroFilter

/-! ### 2. Limiting Walsh spider parameters `\eqref{intro:2}` -/

section LimitWalshParams

variable {k : ℕ}

/-- Normalizing constant $d = \bigl(\sum_j (a_j + b_j) c_j^{-1}\bigr)^{-1}$ in `\eqref{intro:2}`.
-/
def limitWalshNormConst (a b c : Fin k → ℝ) : ℝ :=
  (∑ j : Fin k, (a j + b j) * (c j)⁻¹)⁻¹

/-- Definitional expansion of `limitWalshNormConst`. -/
theorem limitWalshNormConst_def (a b c : Fin k → ℝ) :
    limitWalshNormConst a b c = (∑ j : Fin k, (a j + b j) * (c j)⁻¹)⁻¹ := rfl

/-- Limiting Walsh edge weights $\alpha_i = d b_i c_i^{-1}$ in `\eqref{intro:2}`. -/
def limitWalshAlpha (a b c : Fin k → ℝ) (i : Fin k) : ℝ :=
  limitWalshNormConst a b c * (b i * (c i)⁻¹)

/-- Definitional expansion of `limitWalshAlpha`. -/
theorem limitWalshAlpha_def (a b c : Fin k → ℝ) :
    limitWalshAlpha a b c = fun i ↦ limitWalshNormConst a b c * (b i * (c i)⁻¹) := rfl

/-- Coordinate evaluation of `limitWalshAlpha`. -/
@[simp, grind =]
theorem limitWalshAlpha_apply (a b c : Fin k → ℝ) (i : Fin k) :
    limitWalshAlpha a b c i = limitWalshNormConst a b c * (b i * (c i)⁻¹) := rfl

/-- Limiting Walsh stickiness parameter $\beta = d \sum_j a_j c_j^{-1}$ in `\eqref{intro:2}`. -/
def limitWalshBeta (a b c : Fin k → ℝ) : ℝ :=
  limitWalshNormConst a b c * ∑ j : Fin k, a j * (c j)⁻¹

/-- Definitional expansion of `limitWalshBeta`. -/
theorem limitWalshBeta_def (a b c : Fin k → ℝ) :
    limitWalshBeta a b c = limitWalshNormConst a b c * ∑ j : Fin k, a j * (c j)⁻¹ := rfl

private lemma limitWalshDenom_pos {a b c : Fin k → ℝ} (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 < b i)
    (hc : ∀ i, 0 < c i) (i₀ : Fin k) :
    0 < ∑ j : Fin k, (a j + b j) * (c j)⁻¹ :=
  Finset.sum_pos (fun j _ ↦ mul_pos (add_pos_of_nonneg_of_pos (ha j) (hb j)) (inv_pos.mpr (hc j)))
    ⟨i₀, Finset.mem_univ i₀⟩

/-- Strict positivity of `limitWalshNormConst` for $k \ge 2$, $a_i \ge 0$, $b_i > 0$, $c_i > 0$. -/
theorem limitWalshNormConst_pos (hk : 2 ≤ k) {a b c : Fin k → ℝ}
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 < b i) (hc : ∀ i, 0 < c i) :
    0 < limitWalshNormConst a b c :=
  inv_pos.mpr (limitWalshDenom_pos ha hb hc ⟨0, by omega⟩)

/-- Strict positivity of each limiting Walsh edge weight $\alpha_i$. -/
theorem limitWalshAlpha_pos {a b c : Fin k → ℝ} (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 < b i)
    (hc : ∀ i, 0 < c i) (i : Fin k) : 0 < limitWalshAlpha a b c i :=
  mul_pos (inv_pos.mpr (limitWalshDenom_pos ha hb hc i)) (mul_pos (hb i) (inv_pos.mpr (hc i)))

/-- Nonnegativity of each limiting Walsh edge weight $\alpha_i$. -/
theorem limitWalshAlpha_nonneg {a b c : Fin k → ℝ} (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 < b i)
    (hc : ∀ i, 0 < c i) : ∀ i, 0 ≤ limitWalshAlpha a b c i :=
  fun i ↦ (limitWalshAlpha_pos ha hb hc i).le

/-- Nonnegativity of the limiting Walsh stickiness parameter $\beta$. -/
theorem limitWalshBeta_nonneg {a b c : Fin k → ℝ} (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 < b i)
    (hc : ∀ i, 0 < c i) : 0 ≤ limitWalshBeta a b c :=
  mul_nonneg
    (inv_nonneg.mpr (Finset.sum_nonneg fun j _ ↦
      mul_nonneg (add_nonneg (ha j) (hb j).le) (inv_nonneg.mpr (hc j).le)))
    (Finset.sum_nonneg fun j _ ↦ mul_nonneg (ha j) (inv_nonneg.mpr (hc j).le))

/-- Normalization identity $\beta + \sum_{i} \alpha_i = 1$ for `\eqref{intro:2}`. -/
theorem limitWalshBeta_add_sum_limitWalshAlpha (hk : 2 ≤ k) {a b c : Fin k → ℝ}
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 < b i) (hc : ∀ i, 0 < c i) :
    limitWalshBeta a b c + ∑ i : Fin k, limitWalshAlpha a b c i = 1 := by
  have hden := limitWalshDenom_pos ha hb hc ⟨0, by omega⟩
  rw [limitWalshBeta_def]
  simp_rw [limitWalshAlpha_apply]
  rw [← Finset.mul_sum, ← mul_add, ← Finset.sum_add_distrib,
    Finset.sum_congr rfl (fun j _ ↦ (add_mul (a j) (b j) (c j)⁻¹).symm),
    limitWalshNormConst_def, inv_mul_cancel₀ hden.ne']

/-- Non-sticky specialization (`\eqref{coo:3}`): for $a = 0$ and $b = 1$, $\beta = 0$. -/
theorem limitWalshBeta_nonSticky (c : Fin k → ℝ) : limitWalshBeta 0 (fun _ ↦ 1) c = 0 := by
  rw [limitWalshBeta_def]; simp

/-- Non-sticky specialization (`\eqref{coo:3}`): for $a = 0$ and $b = 1$,
$\alpha = \mathrm{walshWeights}(c)$. -/
theorem limitWalshAlpha_nonSticky (c : Fin k → ℝ) :
    limitWalshAlpha 0 (fun _ ↦ 1) c = walshWeights c := by
  ext i
  rw [limitWalshAlpha_apply, limitWalshNormConst_def, walshWeights_apply, mul_inv, mul_comm]
  simp

end LimitWalshParams

/-! ### 3. Limit resolvent $R_\lambda$ and Proposition 3.1 (`\label{tmt:prop1}`) -/

section Proposition31

/-- The strong $\varepsilon \to 0^+$ limit resolvent $R_\lambda$ on $\mathfrak{F}_k$, defined
coordinatewise via `resolventSystemLimit` and `halfLineResolventFun`. -/
def limitResolventFk {k : ℕ} (a b c : Fin k → ℝ) {lam : ℝ} (hlam : 0 < lam)
    (g : FkSpace k) : FkSpace k :=
  let C : Fin k → ℝ := fun j ↦ halfLineResolventConst lam (g j)
  let A : Fin k → ℝ := fun j ↦ b j * (c j)⁻¹ * Real.sqrt lam + lam * a j * (c j)⁻¹
  let B : Fin k → ℝ := fun j ↦
    (b j * (c j)⁻¹ * Real.sqrt lam - lam * a j * (c j)⁻¹) * C j + a j * (c j)⁻¹ * g j 0
  fun i ↦ halfLineResolventFun hlam (g i) (resolventSystemLimit A B C i)

/-- Coordinate evaluation of `limitResolventFk`. -/
theorem limitResolventFk_apply {k : ℕ} (a b c : Fin k → ℝ) {lam : ℝ} (hlam : 0 < lam)
    (g : FkSpace k) (i : Fin k) :
    limitResolventFk a b c hlam g i =
      halfLineResolventFun hlam (g i)
        (resolventSystemLimit
          (fun j ↦ b j * (c j)⁻¹ * Real.sqrt lam + lam * a j * (c j)⁻¹)
          (fun j ↦
            (b j * (c j)⁻¹ * Real.sqrt lam - lam * a j * (c j)⁻¹) *
                halfLineResolventConst lam (g j) + a j * (c j)⁻¹ * g j 0)
          (fun j ↦ halfLineResolventConst lam (g j)) i) := rfl

/-- The strong $\varepsilon \to 0^+$ limit resolvent $R_\lambda$ realized on $C(S_k)$ via
`rayContinuousEquivFk`. -/
def limitResolventOnRay {k : ℕ} (a b c : Fin k → ℝ) {lam : ℝ} (hlam : 0 < lam)
    (g : C(RayUnion k, ℝ)) : C(RayUnion k, ℝ) :=
  (rayContinuousEquivFk k).symm (limitResolventFk a b c hlam (rayContinuousEquivFk k g))

/-- Definitional expansion of `limitResolventOnRay`. -/
theorem limitResolventOnRay_def {k : ℕ} (a b c : Fin k → ℝ) {lam : ℝ} (hlam : 0 < lam)
    (g : C(RayUnion k, ℝ)) :
    limitResolventOnRay a b c hlam g =
      (rayContinuousEquivFk k).symm (limitResolventFk a b c hlam (rayContinuousEquivFk k g)) :=
  rfl

/-- Action of `rayContinuousEquivFk` on `limitResolventOnRay`. -/
@[simp, grind =]
theorem rayContinuousEquivFk_limitResolventOnRay {k : ℕ} (a b c : Fin k → ℝ) {lam : ℝ}
    (hlam : 0 < lam) (g : C(RayUnion k, ℝ)) :
    rayContinuousEquivFk k (limitResolventOnRay a b c hlam g) =
      limitResolventFk a b c hlam (rayContinuousEquivFk k g) :=
  (rayContinuousEquivFk k).apply_symm_apply _

/-- Pointwise evaluation of `limitResolventOnRay` on $S_k$. -/
@[simp, grind =]
theorem limitResolventOnRay_apply {k : ℕ} (a b c : Fin k → ℝ) {lam : ℝ} (hlam : 0 < lam)
    (g : C(RayUnion k, ℝ)) (i : Fin k) (x : ℝ≥0∞) :
    limitResolventOnRay a b c hlam g (i, x) =
      limitResolventFk a b c hlam (rayContinuousEquivFk k g) i x := rfl

private lemma snappingOutResolventFun_apply {k : ℕ} (hk : 2 ≤ k) {a b c : Fin k → ℝ}
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 < b i) (hc : ∀ i, 0 ≤ c i)
    {lam : ℝ} (hlam : 0 < lam) (g : FkSpace k) (i : Fin k) :
    snappingOutResolventFun hk ha hb hc hlam g i =
      halfLineResolventFun hlam (g i)
        (boundarySystemSol hk ha hb hc hlam (fun j ↦ halfLineResolventConst lam (g j))
          (fun j ↦ g j 0) i) := rfl

private lemma gammaPlus_pos {k : ℕ} {a b c : Fin k → ℝ}
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 < b i) (hc : ∀ i, 0 < c i)
    {lam : ℝ} (hlam : 0 < lam) (i : Fin k) :
    0 < b i * (c i)⁻¹ * Real.sqrt lam + lam * a i * (c i)⁻¹ :=
  add_pos_of_pos_of_nonneg
    (mul_pos (mul_pos (hb i) (inv_pos.mpr (hc i))) (Real.sqrt_pos.mpr hlam))
    (mul_nonneg (mul_nonneg hlam.le (ha i)) (inv_nonneg.mpr (hc i).le))

/-- The limit resolvent `limitResolventFk` maps all of $\mathfrak{F}_k$ into $\mathfrak{F}_k^0$
(eq. `\eqref{tmt:3}`). -/
theorem limitResolventFk_mem_F0Submodule {k : ℕ} (a b c : Fin k → ℝ) {lam : ℝ} (hlam : 0 < lam)
    (g : FkSpace k) : limitResolventFk a b c hlam g ∈ F0Submodule k := fun i j ↦ by
  simp only [limitResolventFk_apply, halfLineResolventFun_zero, resolventSystemLimit_apply,
    add_sub_cancel]

/-- The limit resolvent `limitResolventOnRay` maps all of $C(S_k)$ into `starGraphSubmodule k`. -/
theorem limitResolventOnRay_mem_starGraphSubmodule {k : ℕ} (a b c : Fin k → ℝ) {lam : ℝ}
    (hlam : 0 < lam) (g : C(RayUnion k, ℝ)) :
    limitResolventOnRay a b c hlam g ∈ starGraphSubmodule k := by
  rw [← rayContinuousEquivFk_mem_F0Submodule_iff, rayContinuousEquivFk_limitResolventOnRay]
  exact limitResolventFk_mem_F0Submodule a b c hlam (rayContinuousEquivFk k g)

/-- **Proposition 3.1 (`\label{tmt:prop1}`), part 2**: on $\mathfrak{F}_k^0$, `limitResolventFk`
coincides with the resolvent of `walshGenerator k (limitWalshBeta a b c) (limitWalshAlpha a b c)`.
-/
theorem limitResolventFk_eq_resolvent_walshGenerator {k : ℕ} (hk : 2 ≤ k) {a b c : Fin k → ℝ}
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 < b i) (hc : ∀ i, 0 < c i)
    {lam : ℝ} (hlam : 0 < lam) (g : F0Submodule k) :
    limitResolventFk a b c hlam (g : FkSpace k) =
      (LinearPMap.resolvent (walshGenerator k (limitWalshBeta a b c) (limitWalshAlpha a b c))
        lam g : FkSpace k) := by
  let β := limitWalshBeta a b c
  let α := limitWalshAlpha a b c
  let C : Fin k → ℝ := fun j ↦ halfLineResolventConst lam (g.1 j)
  let A : Fin k → ℝ := fun j ↦ b j * (c j)⁻¹ * Real.sqrt lam + lam * a j * (c j)⁻¹
  let B : Fin k → ℝ := fun j ↦
    (b j * (c j)⁻¹ * Real.sqrt lam - lam * a j * (c j)⁻¹) * C j + a j * (c j)⁻¹ * g.1 j 0
  let D0 := resolventSystemLimit A B C
  let f : F0Submodule k :=
    ⟨limitResolventFk a b c hlam (g : FkSpace k),
      limitResolventFk_mem_F0Submodule a b c hlam (g : FkSpace k)⟩
  have hf_c2 : ∀ i, IsHalfLineC2 (f.1 i) := fun i ↦ isHalfLineC2_halfLineResolventFun hlam _ _
  have hf0 : ∀ i, f.1 i 0 = C i + D0 i := fun i ↦ halfLineResolventFun_zero hlam (g.1 i) (D0 i)
  have hd1 : ∀ i, halfLineDeriv (f.1 i) 0 = Real.sqrt lam * (C i - D0 i) := fun i ↦
    halfLineDeriv_halfLineResolventFun_zero hlam (g.1 i) (D0 i)
  have hd2 : ∀ i, halfLineSecondDeriv (f.1 i) 0 = lam * f.1 i 0 - g.1 i 0 := fun i ↦ by
    have hlap := congrArg (fun φ : C(ℝ≥0∞, ℝ) ↦ φ 0)
      (halfLineLaplacian_halfLineResolventFun hlam (g.1 i) (D0 i))
    have h0 := halfLineLaplacian_ofReal (isHalfLineC2_halfLineResolventFun hlam (g.1 i) (D0 i))
      le_rfl
    simp only [ENNReal.ofReal_zero] at h0
    change halfLineSecondDeriv (halfLineResolventFun hlam (g.1 i) (D0 i)) 0 = _
    rw [← h0, hlap, ContinuousMap.sub_apply, ContinuousMap.smul_apply, smul_eq_mul]; rfl
  have hf_dom : f ∈ (walshGenerator k β α).domain := by
    rw [walshGenerator_domain, mem_walshDomain_iff]
    refine ⟨hf_c2, fun i j ↦ by rw [hd2 i, hd2 j, f.2 i j, g.2 i j], fun i ↦ ?_⟩
    have hcons := sum_mul_resolventSystemLimit hk (gammaPlus_pos ha hb hc hlam) B C
    have hrearr :
        (∑ j : Fin k, a j * (c j)⁻¹) * (lam * f.1 i 0 - g.1 i 0) =
          ∑ j : Fin k, b j * (c j)⁻¹ * halfLineDeriv (f.1 j) 0 := by
      have hlhs : (∑ j : Fin k, a j * (c j)⁻¹) * (lam * f.1 i 0 - g.1 i 0) =
          ∑ j : Fin k, a j * (c j)⁻¹ * (lam * (C j + D0 j) - g.1 j 0) := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun j _ ↦ by rw [← hf0 j, f.2 j i, g.2 j i]
      have hdiff : (∑ j : Fin k, a j * (c j)⁻¹ * (lam * (C j + D0 j) - g.1 j 0)) -
            ∑ j : Fin k, b j * (c j)⁻¹ * halfLineDeriv (f.1 j) 0 =
            ∑ j : Fin k, (A j * D0 j - B j) := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun j _ ↦ by rw [hd1 j]; dsimp only [A, B]; ring
      rw [Finset.sum_sub_distrib, hcons, sub_self] at hdiff; linarith
    have hmul := congrArg (limitWalshNormConst a b c * ·) hrearr
    rw [← mul_assoc] at hmul
    rw [hd2 i, show β = limitWalshNormConst a b c * ∑ j : Fin k, a j * (c j)⁻¹ from rfl,
      hmul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by simp only [α, limitWalshAlpha_apply]; ring
  have hsol : lam • f - walshGenerator k β α ⟨f, hf_dom⟩ = g := by
    ext i x
    change (lam • f.1 i - halfLineLaplacian (hf_dom.1 i)) x = g.1 i x
    have hlap : halfLineLaplacian (hf_dom.1 i) =
        lam • halfLineResolventFun hlam (g.1 i) (D0 i) - g.1 i :=
      halfLineLaplacian_halfLineResolventFun hlam (g.1 i) (D0 i)
    rw [hlap, ContinuousMap.sub_apply, ContinuousMap.sub_apply, ContinuousMap.smul_apply,
      ContinuousMap.smul_apply, smul_eq_mul, smul_eq_mul]
    change lam * halfLineResolventFun hlam (g.1 i) (D0 i) x -
      (lam * halfLineResolventFun hlam (g.1 i) (D0 i) x - g.1 i x) = g.1 i x; ring
  have : CompleteSpace (F0Submodule k) := (isClosed_F0Submodule k).completeSpace_coe
  let S := walshF0Semigroup (by omega : 1 ≤ k) (limitWalshBeta_nonneg ha hb hc)
    (limitWalshAlpha_nonneg ha hb hc) (limitWalshBeta_add_sum_limitWalshAlpha hk ha hb hc)
  have hres : lam ∈ LinearPMap.resolventSet (walshGenerator k β α) := by
    rw [← walshF0Semigroup_generator_eq (by omega : 1 ≤ k) (limitWalshBeta_nonneg ha hb hc)
      (limitWalshAlpha_nonneg ha hb hc) (limitWalshBeta_add_sum_limitWalshAlpha hk ha hb hc)]
    exact S.toStronglyContinuousSemigroup.mem_resolventSet_generator S.hasGrowthBound hlam
  exact (congrArg Subtype.val
    (show LinearPMap.resolvent (walshGenerator k β α) lam g = f by
      rw [← hsol, LinearPMap.resolvent_smul_sub_apply hres ⟨f, hf_dom⟩])).symm

private lemma rayContinuousEquivFk_starGraphToRayContinuous {k : ℕ} (hk : 1 ≤ k)
    (f : C(StarGraph k, ℝ)) :
    rayContinuousEquivFk k (starGraphToRayContinuous hk f) =
      (starGraphContinuousEquivF0 hk f : FkSpace k) := by
  ext i x; simp

/-- **Proposition 3.1 (`\label{tmt:prop1}`), part 2 on $C(S_k)$ / $C(K_{1,k})$**: on $C(K_{1,k})$
(embedded into $C(S_k)$ via `starGraphToRayContinuous`), `limitResolventOnRay` coincides with the
resolvent of `walshGeneratorOnStarGraph`. -/
theorem limitResolventOnRay_starGraphToRayContinuous {k : ℕ} (hk : 2 ≤ k) {a b c : Fin k → ℝ}
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 < b i) (hc : ∀ i, 0 < c i)
    {lam : ℝ} (hlam : 0 < lam) (g : C(StarGraph k, ℝ)) :
    limitResolventOnRay a b c hlam (starGraphToRayContinuous (by omega : 1 ≤ k) g) =
      starGraphToRayContinuous (by omega : 1 ≤ k)
        (LinearPMap.resolvent
          (walshGeneratorOnStarGraph (by omega : 1 ≤ k) (limitWalshBeta a b c)
            (limitWalshAlpha a b c)) lam g) := by
  have hk1 : 1 ≤ k := by omega
  let e := starGraphContinuousEquivF0 hk1
  let β := limitWalshBeta a b c
  let α := limitWalshAlpha a b c
  have : CompleteSpace (F0Submodule k) := (isClosed_F0Submodule k).completeSpace_coe
  let SF0 := walshF0Semigroup hk1 (limitWalshBeta_nonneg ha hb hc)
    (limitWalshAlpha_nonneg ha hb hc) (limitWalshBeta_add_sum_limitWalshAlpha hk ha hb hc)
  let S := walshSemigroup hk1 (limitWalshBeta_nonneg ha hb hc)
    (limitWalshAlpha_nonneg ha hb hc) (limitWalshBeta_add_sum_limitWalshAlpha hk ha hb hc)
  have hresF0 : lam ∈ LinearPMap.resolventSet (walshGenerator k β α) := by
    rw [← walshF0Semigroup_generator_eq hk1 (limitWalshBeta_nonneg ha hb hc)
      (limitWalshAlpha_nonneg ha hb hc) (limitWalshBeta_add_sum_limitWalshAlpha hk ha hb hc)]
    exact SF0.toStronglyContinuousSemigroup.mem_resolventSet_generator SF0.hasGrowthBound hlam
  have hresS : lam ∈ LinearPMap.resolventSet (walshGeneratorOnStarGraph hk1 β α) := by
    rw [← walshSemigroup_generator_eq hk1 (limitWalshBeta_nonneg ha hb hc)
      (limitWalshAlpha_nonneg ha hb hc) (limitWalshBeta_add_sum_limitWalshAlpha hk ha hb hc)]
    exact S.toStronglyContinuousSemigroup.mem_resolventSet_generator S.hasGrowthBound hlam
  let fF0 := LinearPMap.resolvent (walshGenerator k β α) lam (e g)
  have hfF0 : fF0 ∈ (walshGenerator k β α).domain := LinearPMap.resolvent_mem_domain hresF0 (e g)
  have hf : e.symm fF0 ∈ (walshGeneratorOnStarGraph hk1 β α).domain := by
    rw [mem_walshGeneratorOnStarGraph_domain_iff]; simpa [e] using hfF0
  have hsol : lam • e.symm fF0 - walshGeneratorOnStarGraph hk1 β α ⟨e.symm fF0, hf⟩ = g := by
    apply e.injective
    rw [map_sub, map_smul, e.apply_symm_apply]
    have hA : e (walshGeneratorOnStarGraph hk1 β α ⟨e.symm fF0, hf⟩) =
        walshGenerator k β α ⟨fF0, hfF0⟩ := by
      change e (e.symm (walshGenerator k β α ⟨e (e.symm fF0), hf⟩)) = _
      rw [e.apply_symm_apply]
      exact congrArg (walshGenerator k β α) (Subtype.ext (e.apply_symm_apply fF0))
    rw [hA]
    exact LinearPMap.smul_sub_apply_resolvent hresF0 (e g)
  have hresEq : LinearPMap.resolvent (walshGeneratorOnStarGraph hk1 β α) lam g = e.symm fF0 := by
    rw [← hsol, LinearPMap.resolvent_smul_sub_apply hresS ⟨e.symm fF0, hf⟩]
  apply (rayContinuousEquivFk k).injective
  rw [rayContinuousEquivFk_limitResolventOnRay, hresEq,
    rayContinuousEquivFk_starGraphToRayContinuous hk1 g,
    rayContinuousEquivFk_starGraphToRayContinuous hk1 (e.symm fF0), e.apply_symm_apply]
  exact limitResolventFk_eq_resolvent_walshGenerator hk ha hb hc hlam (e g)

/-- **Proposition 3.1 (`\label{tmt:prop1}`), part 1 on $\mathfrak{F}_k$**: for all
$g \in \mathfrak{F}_k$ and $\lambda > 0$,
$(\lambda - A^{\mathrm{s\text{-}o}}_{p(\varepsilon)})^{-1} g \to R_\lambda g$ as
$\varepsilon \to 0^+$. -/
theorem tendsto_resolvent_snappingOutGenerator {k : ℕ} (hk : 2 ≤ k) {a b c : Fin k → ℝ}
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 < b i) (hc : ∀ i, 0 < c i)
    {lam : ℝ} (hlam : 0 < lam) (g : FkSpace k) :
    Tendsto
      (fun ε : Set.Ioi (0 : ℝ) ↦
        LinearPMap.resolvent (snappingOutGenerator k a b ((ε : ℝ)⁻¹ • c)) lam g)
      posZeroFilter (𝓝 (limitResolventFk a b c hlam g)) := by
  let C : Fin k → ℝ := fun j ↦ halfLineResolventConst lam (g j)
  let A : Fin k → ℝ := fun j ↦ b j * (c j)⁻¹ * Real.sqrt lam + lam * a j * (c j)⁻¹
  let B : Fin k → ℝ := fun j ↦
    (b j * (c j)⁻¹ * Real.sqrt lam - lam * a j * (c j)⁻¹) * C j + a j * (c j)⁻¹ * g j 0
  have hA : ∀ i, 0 < A i := gammaPlus_pos ha hb hc hlam
  rw [tendsto_pi_nhds]; intro i; rw [tendsto_iff_norm_sub_tendsto_zero]
  have hD_tend : Tendsto
      (fun ε : Set.Ioi (0 : ℝ) ↦ |resolventSystemSol hk hA B C (ε : ℝ) i -
        resolventSystemLimit A B C i|) posZeroFilter (𝓝 0) := by
    have hD := (tendsto_posZeroFilter_comp_coe_iff (l := 𝓝 (resolventSystemLimit A B C i))).mpr
      (tendsto_resolventSystemSol hk hA B C i)
    simpa only [Real.norm_eq_abs] using tendsto_iff_norm_sub_tendsto_zero.mp hD
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun ε ↦ ?_) hD_tend
  rw [resolvent_snappingOutGenerator_eq hk ha hb (scaledPermeability_nonneg hc ε.2) hlam g,
    snappingOutResolventFun_apply, limitResolventFk_apply,
    boundarySystemSol_eq_resolventSystemSol hk ha hb hc hlam C (fun j ↦ g j 0) ε.2]
  exact norm_halfLineResolventFun_sub_le hlam (g i) _ _

/-- **Proposition 3.1 (`\label{tmt:prop1}`), part 1 on $C(S_k)$**: for all $g \in C(S_k)$ and
$\lambda > 0$, $(\lambda - A^{\mathrm{s\text{-}o}}_{p(\varepsilon)})^{-1} g \to R_\lambda g$ in
$C(S_k)$ as $\varepsilon \to 0^+$. -/
theorem tendsto_resolvent_snappingOutGeneratorOnRay {k : ℕ} (hk : 2 ≤ k) {a b c : Fin k → ℝ}
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 < b i) (hc : ∀ i, 0 < c i)
    {lam : ℝ} (hlam : 0 < lam) (g : C(RayUnion k, ℝ)) :
    Tendsto
      (fun ε : Set.Ioi (0 : ℝ) ↦
        LinearPMap.resolvent (snappingOutGeneratorOnRay k a b ((ε : ℝ)⁻¹ • c)) lam g)
      posZeroFilter (𝓝 (limitResolventOnRay a b c hlam g)) := by
  have hcomp := ((rayContinuousEquivFk k).symm.continuous.tendsto _).comp
    (tendsto_resolvent_snappingOutGenerator hk ha hb hc hlam (rayContinuousEquivFk k g))
  refine hcomp.congr fun ε ↦ ?_
  dsimp only [Function.comp_apply]
  rw [resolvent_snappingOutGeneratorOnRay_eq hk ha hb (scaledPermeability_nonneg hc ε.2) hlam g,
    resolvent_snappingOutGenerator_eq hk ha hb (scaledPermeability_nonneg hc ε.2) hlam]

/-- **Proposition 3.1 (`\label{tmt:prop1}`), part 3 on $\mathfrak{F}_k$**: the regularity space
$\overline{\mathrm{ran}(R_\lambda)}$ coincides with $\mathfrak{F}_k^0$. -/
theorem closure_range_limitResolventFk {k : ℕ} (hk : 2 ≤ k) {a b c : Fin k → ℝ}
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 < b i) (hc : ∀ i, 0 < c i)
    {lam : ℝ} (hlam : 0 < lam) :
    closure (Set.range (limitResolventFk a b c hlam)) = (F0Submodule k : Set (FkSpace k)) := by
  have : CompleteSpace (F0Submodule k) := (isClosed_F0Submodule k).completeSpace_coe
  let S := walshF0Semigroup (by omega : 1 ≤ k) (limitWalshBeta_nonneg ha hb hc)
    (limitWalshAlpha_nonneg ha hb hc) (limitWalshBeta_add_sum_limitWalshAlpha hk ha hb hc)
  have hgen := walshF0Semigroup_generator_eq (by omega : 1 ≤ k) (limitWalshBeta_nonneg ha hb hc)
    (limitWalshAlpha_nonneg ha hb hc) (limitWalshBeta_add_sum_limitWalshAlpha hk ha hb hc)
  refine Semigroups.closure_range_eq_of_mapsTo_of_eq_resolvent (isClosed_F0Submodule k)
    S.toStronglyContinuousSemigroup
    (S.toStronglyContinuousSemigroup.mem_resolventSet_generator S.hasGrowthBound hlam)
    (limitResolventFk_mem_F0Submodule a b c hlam) fun y ↦ ?_
  rw [hgen]; exact limitResolventFk_eq_resolvent_walshGenerator hk ha hb hc hlam y

/-- **Proposition 3.1 (`\label{tmt:prop1}`), part 3 on $C(S_k)$**: the regularity space
$\overline{\mathrm{ran}(R_\lambda)}$ in $C(S_k)$ coincides with $C(K_{1,k})$
(`starGraphSubmodule k`). -/
theorem closure_range_limitResolventOnRay {k : ℕ} (hk : 2 ≤ k) {a b c : Fin k → ℝ}
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 < b i) (hc : ∀ i, 0 < c i)
    {lam : ℝ} (hlam : 0 < lam) :
    closure (Set.range (limitResolventOnRay a b c hlam)) =
      (starGraphSubmodule k : Set C(RayUnion k, ℝ)) := by
  have hrange : Set.range (limitResolventOnRay a b c hlam) =
      (rayContinuousEquivFk k).symm.toHomeomorph '' Set.range (limitResolventFk a b c hlam) := by
    ext y; constructor
    · rintro ⟨g, rfl⟩
      exact ⟨limitResolventFk a b c hlam (rayContinuousEquivFk k g), ⟨_, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨g, rfl⟩, rfl⟩
      refine ⟨(rayContinuousEquivFk k).symm g, ?_⟩
      rw [limitResolventOnRay_def, (rayContinuousEquivFk k).apply_symm_apply]; rfl
  rw [hrange, ← Homeomorph.image_closure, closure_range_limitResolventFk hk ha hb hc hlam]
  ext f; constructor
  · rintro ⟨y, hy, rfl⟩
    rw [SetLike.mem_coe, ← rayContinuousEquivFk_mem_F0Submodule_iff]
    change rayContinuousEquivFk k ((rayContinuousEquivFk k).symm y) ∈ F0Submodule k
    rwa [(rayContinuousEquivFk k).apply_symm_apply]
  · intro hf
    exact ⟨rayContinuousEquivFk k f, (rayContinuousEquivFk_mem_F0Submodule_iff f).mpr hf,
      (rayContinuousEquivFk k).symm_apply_apply f⟩

private lemma tendsto_resolvent_snappingOutFkSemigroup_on_F0 {k : ℕ} (hk : 2 ≤ k)
    {a b c : Fin k → ℝ} (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 < b i) (hc : ∀ i, 0 < c i)
    {lam : ℝ} (hlam : 0 < lam) (y : F0Submodule k) :
    Tendsto
      (fun ε : Set.Ioi (0 : ℝ) ↦
        LinearPMap.resolvent
          (snappingOutFkSemigroup hk ha hb (scaledPermeability_nonneg hc ε.2)
            ).toStronglyContinuousSemigroup.generator lam (y : FkSpace k))
      posZeroFilter
      (𝓝 ((LinearPMap.resolvent
        (walshF0Semigroup (by omega : 1 ≤ k) (limitWalshBeta_nonneg ha hb hc)
          (limitWalshAlpha_nonneg ha hb hc)
          (limitWalshBeta_add_sum_limitWalshAlpha hk ha hb hc)
        ).toStronglyContinuousSemigroup.generator lam y : F0Submodule k) : FkSpace k)) := by
  simp_rw [fun ε : Set.Ioi (0 : ℝ) ↦
    snappingOutFkSemigroup_generator_eq hk ha hb (scaledPermeability_nonneg hc ε.2),
    walshF0Semigroup_generator_eq (by omega : 1 ≤ k) (limitWalshBeta_nonneg ha hb hc)
      (limitWalshAlpha_nonneg ha hb hc) (limitWalshBeta_add_sum_limitWalshAlpha hk ha hb hc)]
  rw [← limitResolventFk_eq_resolvent_walshGenerator hk ha hb hc hlam y]
  exact tendsto_resolvent_snappingOutGenerator hk ha hb hc hlam (y : FkSpace k)

/-- **Regularity-space characterization (Section 3.1 & Proposition 3.1)**: an initial datum
$f \in \mathfrak{F}_k$ lies in $\mathfrak{F}_k^0$ if and only if
$e^{t A^{\mathrm{s\text{-}o}}_{p(\varepsilon)}} f$ converges pointwise for all $t \ge 0$ to a
continuous trajectory $u : \mathbb{R} \to \mathfrak{F}_k$ with $u(0) = f$. -/
theorem mem_F0Submodule_iff_exists_continuous_tendsto {k : ℕ} (hk : 2 ≤ k) {a b c : Fin k → ℝ}
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 < b i) (hc : ∀ i, 0 < c i) (f : FkSpace k) :
    f ∈ F0Submodule k ↔
      ∃ u : ℝ → FkSpace k, Continuous u ∧ u 0 = f ∧
        ∀ t : ℝ, 0 ≤ t →
          Tendsto
            (fun ε : Set.Ioi (0 : ℝ) ↦
              (snappingOutFkSemigroup hk ha hb (scaledPermeability_nonneg hc ε.2)
                ).toStronglyContinuousSemigroup.realOperator t f)
            posZeroFilter (𝓝 (u t)) := by
  have : posZeroFilter.NeBot := posZeroFilter_neBot
  let S := walshF0Semigroup (by omega : 1 ≤ k) (limitWalshBeta_nonneg ha hb hc)
    (limitWalshAlpha_nonneg ha hb hc) (limitWalshBeta_add_sum_limitWalshAlpha hk ha hb hc)
  refine Semigroups.mem_subspace_iff_exists_continuous_tendsto
    (l := posZeroFilter) S.toStronglyContinuousSemigroup (isClosed_F0Submodule k)
    (T := fun ε : Set.Ioi (0 : ℝ) ↦
      (snappingOutFkSemigroup hk ha hb (scaledPermeability_nonneg hc ε.2)
        ).toStronglyContinuousSemigroup)
    S.hasGrowthBound (fun ε ↦ (snappingOutFkSemigroup hk ha hb _).hasGrowthBound)
    zero_lt_one (tendsto_resolvent_snappingOutFkSemigroup_on_F0 hk ha hb hc one_pos)
    fun mu hmu ↦ ?_
  have hmu' : 0 < mu := by simpa using hmu
  refine ⟨limitResolventFk a b c hmu' f, limitResolventFk_mem_F0Submodule a b c hmu' f, ?_⟩
  simp_rw [fun ε : Set.Ioi (0 : ℝ) ↦
    snappingOutFkSemigroup_generator_eq hk ha hb (scaledPermeability_nonneg hc ε.2)]
  exact tendsto_resolvent_snappingOutGenerator hk ha hb hc hmu' f

end Proposition31

/-! ### 4. Theorem 3.2 (`\label{conv}`): uniform semigroup convergence on compact time sets -/

section Theorem32

private lemma similarIsometry_realOperator_apply {X Y : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (S : ContractionSemigroup X) (e : X ≃ₗᵢ[ℝ] Y) (t : ℝ) (x : X) :
    (S.similarIsometry e).toStronglyContinuousSemigroup.realOperator t (e x) =
      e (S.toStronglyContinuousSemigroup.realOperator t x) := by
  rw [StronglyContinuousSemigroup.realOperator_def, StronglyContinuousSemigroup.realOperator_def,
    ContractionSemigroup.toStronglyContinuousSemigroup_apply,
    ContractionSemigroup.toStronglyContinuousSemigroup_apply,
    ContractionSemigroup.similarIsometry_apply_apply, e.symm_apply_apply]

private lemma snappingOutFkSemigroup_realOperator_apply {k : ℕ} (hk : 2 ≤ k) {a b c : Fin k → ℝ}
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 < b i) (hc : ∀ i, 0 ≤ c i) (t : ℝ) (g : C(RayUnion k, ℝ)) :
    (snappingOutFkSemigroup hk ha hb hc).toStronglyContinuousSemigroup.realOperator t
        (rayContinuousEquivFk k g) =
      rayContinuousEquivFk k
        ((snappingOutSemigroup hk ha hb hc).toStronglyContinuousSemigroup.realOperator t g) :=
  similarIsometry_realOperator_apply (snappingOutSemigroup hk ha hb hc)
    (rayContinuousEquivFk k) t g

private lemma walshF0Semigroup_realOperator_apply {k : ℕ} (hk : 1 ≤ k) {β : ℝ} {α : Fin k → ℝ}
    (hβ : 0 ≤ β) (hα : ∀ i, 0 ≤ α i) (hsum : β + ∑ i, α i = 1) (t : ℝ) (f : C(StarGraph k, ℝ)) :
    (walshF0Semigroup hk hβ hα hsum).toStronglyContinuousSemigroup.realOperator t
        (starGraphContinuousEquivF0 hk f) =
      starGraphContinuousEquivF0 hk
        ((walshSemigroup hk hβ hα hsum).toStronglyContinuousSemigroup.realOperator t f) :=
  similarIsometry_realOperator_apply (walshSemigroup hk hβ hα hsum)
    (starGraphContinuousEquivF0 hk) t f

/-- **Theorem 3.2 (`\label{conv}`) on $\mathfrak{F}_k$ / $\mathfrak{F}_k^0$**: for every
$f \in \mathfrak{F}_k^0$ and every compact $K \subseteq [0, \infty)$,
$e^{t A^{\mathrm{s\text{-}o}}_{p(\varepsilon)}} f \to e^{t A^{\mathrm{sp}}_{q(p)}} f$ uniformly
for $t \in K$ as $\varepsilon \to 0^+$. -/
theorem tendstoUniformlyOn_snappingOutFkSemigroup_of_isCompact {k : ℕ} (hk : 2 ≤ k)
    {a b c : Fin k → ℝ} (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 < b i) (hc : ∀ i, 0 < c i)
    (f : F0Submodule k) {K : Set ℝ} (hK : IsCompact K) (hK0 : K ⊆ Set.Ici (0 : ℝ)) :
    TendstoUniformlyOn
      (fun (ε : Set.Ioi (0 : ℝ)) (t : ℝ) ↦
        (snappingOutFkSemigroup hk ha hb (scaledPermeability_nonneg hc ε.2)
          ).toStronglyContinuousSemigroup.realOperator t (f : FkSpace k))
      (fun t : ℝ ↦
        ((walshF0Semigroup (by omega : 1 ≤ k) (limitWalshBeta_nonneg ha hb hc)
            (limitWalshAlpha_nonneg ha hb hc)
            (limitWalshBeta_add_sum_limitWalshAlpha hk ha hb hc)
          ).toStronglyContinuousSemigroup.realOperator t f : FkSpace k))
      posZeroFilter K := by
  let S := walshF0Semigroup (by omega : 1 ≤ k) (limitWalshBeta_nonneg ha hb hc)
    (limitWalshAlpha_nonneg ha hb hc) (limitWalshBeta_add_sum_limitWalshAlpha hk ha hb hc)
  exact S.toStronglyContinuousSemigroup.tendstoUniformlyOn_realOperator_subspace_of_isCompact
    (l := posZeroFilter) (isClosed_F0Submodule k)
    (T := fun ε : Set.Ioi (0 : ℝ) ↦
      (snappingOutFkSemigroup hk ha hb (scaledPermeability_nonneg hc ε.2)
        ).toStronglyContinuousSemigroup)
    S.hasGrowthBound (fun ε ↦ (snappingOutFkSemigroup hk ha hb _).hasGrowthBound)
    zero_lt_one (tendsto_resolvent_snappingOutFkSemigroup_on_F0 hk ha hb hc one_pos) f hK hK0

/-- **Theorem 3.2 (`\label{conv}`) on $C(S_k)$ / $C(K_{1,k})$**: for every $f \in C(K_{1,k})$
(embedded into $C(S_k)$ via `starGraphToRayContinuous`) and every compact $K \subseteq [0, \infty)$,
$e^{t A^{\mathrm{s\text{-}o}}_{p(\varepsilon)}} f \to e^{t A^{\mathrm{sp}}_{q(p)}} f$ in $C(S_k)$
uniformly for $t \in K$ as $\varepsilon \to 0^+$. -/
theorem tendstoUniformlyOn_snappingOutSemigroup_of_isCompact {k : ℕ} (hk : 2 ≤ k)
    {a b c : Fin k → ℝ} (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 < b i) (hc : ∀ i, 0 < c i)
    (f : C(StarGraph k, ℝ)) {K : Set ℝ} (hK : IsCompact K) (hK0 : K ⊆ Set.Ici (0 : ℝ)) :
    TendstoUniformlyOn
      (fun (ε : Set.Ioi (0 : ℝ)) (t : ℝ) ↦
        (snappingOutSemigroup hk ha hb (scaledPermeability_nonneg hc ε.2)
          ).toStronglyContinuousSemigroup.realOperator t
            (starGraphToRayContinuous (by omega : 1 ≤ k) f))
      (fun t : ℝ ↦
        starGraphToRayContinuous (by omega : 1 ≤ k)
          ((walshSemigroup (by omega : 1 ≤ k) (limitWalshBeta_nonneg ha hb hc)
              (limitWalshAlpha_nonneg ha hb hc)
              (limitWalshBeta_add_sum_limitWalshAlpha hk ha hb hc)
            ).toStronglyContinuousSemigroup.realOperator t f))
      posZeroFilter K := by
  have hFk := tendstoUniformlyOn_snappingOutFkSemigroup_of_isCompact hk ha hb hc
    (starGraphContinuousEquivF0 (by omega : 1 ≤ k) f) hK hK0
  rw [Metric.tendstoUniformlyOn_iff] at hFk ⊢
  intro δ hδ
  filter_upwards [hFk δ hδ] with ε hε t ht
  have hstep := hε t ht
  rw [← rayContinuousEquivFk_starGraphToRayContinuous (by omega : 1 ≤ k) f,
    snappingOutFkSemigroup_realOperator_apply, walshF0Semigroup_realOperator_apply,
    ← rayContinuousEquivFk_starGraphToRayContinuous (by omega : 1 ≤ k),
    dist_eq_norm, ← map_sub, (rayContinuousEquivFk k).norm_map, ← dist_eq_norm] at hstep
  exact hstep

end Theorem32

/-! ### 5. Concrete non-vacuity witness on $k = 3$ rays -/

section Witness

/-- Non-vacuity and state-space-collapse witness on $k = 3$ rays with asymmetric parameters
$a = (0, 1, 2)$, $b = (1, 2, 1)$, $c = (1, 3, 2)$: the limiting Walsh parameters are
$d = 2/7$, $\beta = 8/21$, $\alpha = (2/7, 4/21, 1/7)$, Proposition 3.1 and Theorem 3.2 hold
nontrivially, and $g_0 \in \mathfrak{F}_3 \setminus \mathfrak{F}_3^0$ admits no continuous limit
orbit starting at $g_0$. -/
theorem exists_semigroupConvergence_witness_fin_three :
    ∃ (a b c : Fin 3 → ℝ) (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 < b i) (hc : ∀ i, 0 < c i)
      (g₀ : FkSpace 3),
      limitWalshNormConst a b c = 2 / 7 ∧
      limitWalshBeta a b c = 8 / 21 ∧
      limitWalshAlpha a b c = ![2 / 7, 4 / 21, 1 / 7] ∧
      closure (Set.range (limitResolventFk a b c one_pos)) = (F0Submodule 3 : Set (FkSpace 3)) ∧
      (∀ (f : C(StarGraph 3, ℝ)) {K : Set ℝ}, IsCompact K → K ⊆ Set.Ici (0 : ℝ) →
        TendstoUniformlyOn
          (fun (ε : Set.Ioi (0 : ℝ)) (t : ℝ) ↦
            (snappingOutSemigroup (by omega) ha hb (scaledPermeability_nonneg hc ε.2)
              ).toStronglyContinuousSemigroup.realOperator t
                (starGraphToRayContinuous (by omega) f))
          (fun t : ℝ ↦
            starGraphToRayContinuous (by omega)
              ((walshSemigroup (by omega) (limitWalshBeta_nonneg ha hb hc)
                  (limitWalshAlpha_nonneg ha hb hc)
                  (limitWalshBeta_add_sum_limitWalshAlpha (by omega) ha hb hc)
                ).toStronglyContinuousSemigroup.realOperator t f))
          posZeroFilter K) ∧
      g₀ ∉ F0Submodule 3 ∧
      ¬ ∃ u : ℝ → FkSpace 3, Continuous u ∧ u 0 = g₀ ∧
        ∀ t : ℝ, 0 ≤ t →
          Tendsto
            (fun ε : Set.Ioi (0 : ℝ) ↦
              (snappingOutFkSemigroup (by omega) ha hb (scaledPermeability_nonneg hc ε.2)
                ).toStronglyContinuousSemigroup.realOperator t g₀)
            posZeroFilter (𝓝 (u t)) := by
  let a : Fin 3 → ℝ := ![0, 1, 2]
  let b : Fin 3 → ℝ := ![1, 2, 1]
  let c : Fin 3 → ℝ := ![1, 3, 2]
  have ha : ∀ i, 0 ≤ a i := fun i ↦ by fin_cases i <;> norm_num [a]
  have hb : ∀ i, 0 < b i := fun i ↦ by fin_cases i <;> norm_num [b]
  have hc : ∀ i, 0 < c i := fun i ↦ by fin_cases i <;> norm_num [c]
  have hd : limitWalshNormConst a b c = 2 / 7 := by
    rw [limitWalshNormConst_def, Fin.sum_univ_three]; norm_num [a, b, c]
  have hβ : limitWalshBeta a b c = 8 / 21 := by
    rw [limitWalshBeta_def, hd, Fin.sum_univ_three]; norm_num [a, c]
  have hα : limitWalshAlpha a b c = ![2 / 7, 4 / 21, 1 / 7] := by
    ext i; rw [limitWalshAlpha_apply, hd]; fin_cases i <;> norm_num [b, c]
  let g₀ : FkSpace 3 := fun i ↦ ContinuousMap.const ℝ≥0∞ (i : ℝ)
  have hg₀ : g₀ ∉ F0Submodule 3 := fun hmem ↦ by
    have h01 := (mem_F0Submodule_iff g₀).mp hmem 0 1; norm_num [g₀] at h01
  exact ⟨a, b, c, ha, hb, hc, g₀, hd, hβ, hα,
    closure_range_limitResolventFk (by omega) ha hb hc one_pos,
    fun f {_} hK hK0 ↦ tendstoUniformlyOn_snappingOutSemigroup_of_isCompact (by omega) ha hb hc
      f hK hK0,
    hg₀,
    fun h ↦ hg₀ ((mem_F0Submodule_iff_exists_continuous_tendsto (by omega) ha hb hc g₀).mpr h)⟩

end Witness

end Papers.arxiv_2406_16800
