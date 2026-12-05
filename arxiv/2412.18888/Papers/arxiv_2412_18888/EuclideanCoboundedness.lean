module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. O. Ivanov, I. N. Mikhailov, A. A.
   Tuzhilin, "Gromov-Hausdorff Geometry of Metric Trees", arXiv:2412.18888v1,
   https://arxiv.org/abs/2412.18888. Original paper copyright (c) 2024 A. O. Ivanov,
   I. N. Mikhailov, A. A. Tuzhilin, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Topology.MetricSpace.Correspondence
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Subsets of Finite-Dimensional Euclidean Space at Finite Gromov–Hausdorff Distance

This module formalizes the characterization of subsets of finite-dimensional Euclidean space
$\mathbb{R}^n$ that lie at finite Gromov–Hausdorff distance from the ambient space, proved
completely under standard Lean axioms across all dimensions $n : \mathbb{N}$ and arbitrary
(possibly empty) subsets $X \subseteq \mathbb{R}^n$.

For any subset $X$ of a finite-dimensional real inner product space $E$ (and in particular
$E = \mathbb{R}^n$ or $E = \mathbb{R}$), the following three conditions are equivalent:
1. the correspondence Gromov–Hausdorff distance $\mathrm{ed}_{\mathrm{GH}}^{\mathrm{corr}}(X, E)$
   is finite;
2. $X$ is an $\varepsilon$-cover (`Metric.IsCover ε Set.univ X`) of $E$ for some finite
   $\varepsilon \in \mathbb{R}_{\ge 0}$;
3. the Hausdorff extended distance $\mathrm{ed}_{\mathrm{H}}(X, E)$ is finite.

Equivalently, $\mathrm{ed}_{\mathrm{GH}}^{\mathrm{corr}}(E, A) = \infty$ if and only if
$\mathrm{ed}_{\mathrm{H}}(E, A) = \infty$.

The nontrivial implication $\mathrm{ed}_{\mathrm{GH}}^{\mathrm{corr}}(X, E) < \infty \implies
\exists \varepsilon,\, \mathrm{IsCover}\,\varepsilon\,\mathrm{univ}\,X$ is established by
extracting a bounded-distortion right inverse $g : E \to E$ with image in $X$, rescaling around
hypothetical metric holes of diverging radii $r_k = \mathrm{infDist}(z_k, g(E)) \to \infty$,
passing to a subsequential limit on a countable dense subset via Tychonoff compactness on closed
balls, extending by Cauchy completeness to a global isometry $H : E \to E$, and invoking
surjectivity of isometries on finite-dimensional real inner product spaces (proved via real
polarization and finite-dimensional linear injectivity-implies-surjectivity).

## Main declarations

- `Papers.arxiv_2412_18888.exists_isCover_univ_iff_hausdorffEDist_lt_top`: on any extended
  pseudometric space $M$, a subset $X \subseteq M$ is an $\varepsilon$-cover of `Set.univ` for some
  finite $\varepsilon \in \mathbb{R}_{\ge 0}$ if and only if
  `Metric.hausdorffEDist X Set.univ < ⊤`.
- `Papers.arxiv_2412_18888.correspondenceEGHDist_lt_top_iff_exists_isCover`,
  `Papers.arxiv_2412_18888.correspondenceEGHDist_lt_top_iff_hausdorffEDist_lt_top`,
  `Papers.arxiv_2412_18888.correspondenceEGHDist_eq_top_iff_hausdorffEDist_eq_top`: coboundedness
  equivalences on any finite-dimensional real inner product space $E$.
- `Papers.arxiv_2412_18888.correspondenceEGHDist_euclideanSpace_lt_top_iff_exists_isCover`,
  `Papers.arxiv_2412_18888.exists_isCover_euclideanSpace_iff_hausdorffEDist_lt_top`,
  `Papers.arxiv_2412_18888.correspondenceEGHDist_euclideanSpace_lt_top_iff_hausdorffEDist_lt_top`,
  `correspondenceEGHDist_euclideanSpace_left_lt_top_iff_hausdorffEDist_lt_top`,
  `Papers.arxiv_2412_18888.correspondenceEGHDist_euclideanSpace_eq_top_iff_hausdorffEDist_eq_top`:
  Euclidean space $\mathbb{R}^n$ (`EuclideanSpace ℝ (Fin n)`) equivalences in finite and infinite
  form.
- `Papers.arxiv_2412_18888.correspondenceEGHDist_real_lt_top_iff_exists_isCover`,
  `Papers.arxiv_2412_18888.exists_isCover_real_iff_hausdorffEDist_lt_top`,
  `Papers.arxiv_2412_18888.correspondenceEGHDist_real_lt_top_iff_hausdorffEDist_lt_top`,
  `Papers.arxiv_2412_18888.correspondenceEGHDist_real_subset_eq_top_iff_hausdorffEDist_eq_top`,
  `Papers.arxiv_2412_18888.correspondenceEGHDist_real_eq_top_iff_hausdorffEDist_eq_top`:
  one-dimensional specializations to subsets $X \subseteq \mathbb{R}$.
- `Papers.arxiv_2412_18888.intLatticeEuclideanTwo`,
  `Papers.arxiv_2412_18888.xAxisEuclideanTwo`,
  `Papers.arxiv_2412_18888.rightHalfPlaneEuclideanTwo`: concrete planar subsets
  $\mathbb{Z}^2 \subseteq \mathbb{R}^2$, $\mathbb{R} \times \{0\} \subseteq \mathbb{R}^2$, and
  $[0, \infty) \times \mathbb{R} \subseteq \mathbb{R}^2$ witnessing both the finite and infinite
  regimes of the characterization.

## Source correspondence

From `main.tex`, Section 3 (`Subsets of Euclidean space at a finite
Gromov--Hausdorff distance`, lines 337–348):
- Theorem 3.1 (`\label{thm:SUbsetRnFiniteGH}`, lines 343–345):
  `correspondenceEGHDist_euclideanSpace_lt_top_iff_exists_isCover`,
  `exists_isCover_euclideanSpace_iff_hausdorffEDist_lt_top`,
  `correspondenceEGHDist_euclideanSpace_lt_top_iff_hausdorffEDist_lt_top`,
  `correspondenceEGHDist_euclideanSpace_left_lt_top_iff_hausdorffEDist_lt_top`,
  `correspondenceEGHDist_lt_top_iff_exists_isCover`,
  `correspondenceEGHDist_lt_top_iff_hausdorffEDist_lt_top`,
  `correspondenceEGHDist_real_lt_top_iff_hausdorffEDist_lt_top`.
- Infinite-distance reformulation (line 347, $d_{\mathrm{GH}}(\mathbb{R}^n, A) = \infty
  \Longleftrightarrow d_{\mathrm{H}}(\mathbb{R}^n, A) = \infty$):
  `correspondenceEGHDist_euclideanSpace_eq_top_iff_hausdorffEDist_eq_top`,
  `correspondenceEGHDist_eq_top_iff_hausdorffEDist_eq_top`,
  `correspondenceEGHDist_real_subset_eq_top_iff_hausdorffEDist_eq_top`,
  `correspondenceEGHDist_real_eq_top_iff_hausdorffEDist_eq_top`.
-/

public section

open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2412_18888

/-! ### Metric Covers, Hausdorff Distance, and Upper Gromov–Hausdorff Bounds -/

section CoverAndHausdorff

/-- If a subset $X \subseteq M$ is an $\varepsilon$-cover of `Set.univ` in an extended pseudometric
space $M$, then the Hausdorff extended distance between $X$ and `Set.univ` is at most
$\varepsilon$. -/
theorem hausdorffEDist_univ_le_of_isCover {M : Type*} [PseudoEMetricSpace M] {ε : ℝ≥0} {X : Set M}
    (hX : Metric.IsCover ε Set.univ X) :
    Metric.hausdorffEDist X (Set.univ : Set M) ≤ (ε : ℝ≥0∞) := by
  rw [Metric.isCover_iff_subset_iUnion_closedEBall] at hX
  refine Metric.hausdorffEDist_le_of_mem_edist (fun x _ ↦ ⟨x, Set.mem_univ x, by simp⟩) ?_
  intro y hy
  have hy' := hX hy
  simp only [Set.mem_iUnion, Metric.mem_closedEBall, exists_prop] at hy'
  obtain ⟨x, hxX, hyx⟩ := hy'
  exact ⟨x, hxX, hyx⟩

/-- On any extended pseudometric space $M$, a subset $X \subseteq M$ is an $\varepsilon$-cover of
`Set.univ` for some finite $\varepsilon \in \mathbb{R}_{\ge 0}$ if and only if the Hausdorff
extended distance between $X$ and `Set.univ` is finite. -/
theorem exists_isCover_univ_iff_hausdorffEDist_lt_top {M : Type*} [PseudoEMetricSpace M]
    (X : Set M) :
    (∃ ε : ℝ≥0, Metric.IsCover ε Set.univ X) ↔
      Metric.hausdorffEDist X (Set.univ : Set M) < ⊤ := by
  constructor
  · rintro ⟨ε, hε⟩
    exact (hausdorffEDist_univ_le_of_isCover hε).trans_lt ENNReal.coe_lt_top
  · intro hfin
    let ε : ℝ≥0 := (Metric.hausdorffEDist X (Set.univ : Set M)).toNNReal + 1
    have hlt : Metric.hausdorffEDist (Set.univ : Set M) X < (ε : ℝ≥0∞) := by
      rw [Metric.hausdorffEDist_comm, ← ENNReal.coe_toNNReal hfin.ne]
      exact ENNReal.coe_lt_coe.mpr (lt_add_one _)
    refine ⟨ε, Metric.isCover_iff_subset_iUnion_closedEBall.mpr fun y hy ↦ ?_⟩
    obtain ⟨x, hxX, hyx⟩ := Metric.exists_edist_lt_of_hausdorffEDist_lt hy hlt
    simp only [Set.mem_iUnion, Metric.mem_closedEBall, exists_prop]
    exact ⟨x, hxX, hyx.le⟩

/-- On any pseudometric space $M$, if $X \subseteq M$ is an $\varepsilon$-cover of `Set.univ` for
some $\varepsilon \in \mathbb{R}_{\ge 0}$, then the correspondence Gromov–Hausdorff distance between
$X$ and $M$ is finite. -/
theorem correspondenceEGHDist_lt_top_of_exists_isCover {M : Type*} [PseudoMetricSpace M]
    {X : Set M} (hX : ∃ ε : ℝ≥0, Metric.IsCover ε Set.univ X) :
    Metric.correspondenceEGHDist X M < ⊤ := by
  obtain ⟨ε, hε⟩ := hX
  exact hε.correspondenceEGHDist_subtype_le.trans_lt ENNReal.coe_lt_top

/-- The correspondence Gromov–Hausdorff distance between a nonempty pseudometric space $M$ and an
empty pseudometric space $Y$ is `⊤`. -/
theorem correspondenceEGHDist_empty_right_eq_top (M Y : Type*) [PseudoMetricSpace M]
    [PseudoMetricSpace Y] [Nonempty M] [IsEmpty Y] :
    Metric.correspondenceEGHDist M Y = ⊤ := by
  rw [Metric.correspondenceEGHDist_def]
  have hInf : (⨅ (R : Set (M × Y)) (_ : Metric.IsCorrespondence R), Metric.edistortion R) = ⊤ := by
    refine iInf_eq_top.mpr fun R ↦ iInf_eq_top.mpr fun hR ↦ ?_
    obtain ⟨x₀⟩ := ‹Nonempty M›
    obtain ⟨y₀, -⟩ := hR.exists_right x₀
    exact isEmptyElim y₀
  rw [hInf, ENNReal.top_div_of_ne_top ENNReal.ofNat_ne_top]

end CoverAndHausdorff

/-! ### Surjectivity of Isometries on Finite-Dimensional Real Inner Product Spaces -/

section HilbertIsometrySurjectivity

/-- Any origin-preserving isometry $T : E \to E$ on a real inner product space $E$ is a linear
isometry `E →ₗᵢ[ℝ] E`, proved directly via real inner-product polarization. -/
private noncomputable def linearIsometryOfIsometryMapZero {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {T : E → E} (hT : Isometry T) (hT0 : T 0 = 0) : E →ₗᵢ[ℝ] E := by
  have hnorm_sub : ∀ u v : E, ‖T u - T v‖ = ‖u - v‖ := fun u v ↦ by
    simpa only [dist_eq_norm] using hT.dist_eq u v
  have hnorm : ∀ u : E, ‖T u‖ = ‖u‖ := fun u ↦ by
    simpa only [hT0, sub_zero] using hnorm_sub u 0
  have hinner : ∀ u v : E, ⟪T u, T v⟫ = ⟪u, v⟫ := fun u v ↦ by
    have hsq : ‖T u - T v‖ ^ 2 = ‖u - v‖ ^ 2 := by rw [hnorm_sub]
    have hp₁ := norm_sub_sq_real (T u) (T v)
    have hp₂ := norm_sub_sq_real u v
    rw [hnorm u, hnorm v] at hp₁
    linarith
  have hlin : ∀ (c : ℝ) (u v : E), T (c • u + v) = c • T u + T v := fun c u v ↦ by
    have hzero : ⟪T (c • u + v) - (c • T u + T v), T (c • u + v) - (c • T u + T v)⟫ = 0 := by
      simp only [inner_sub_left, inner_sub_right, inner_add_left, inner_add_right,
        real_inner_smul_left, real_inner_smul_right, hinner]
      ring
    exact sub_eq_zero.mp (inner_self_eq_zero.mp hzero)
  exact
    { toFun := T
      map_add' := fun u v ↦ by simpa only [one_smul] using hlin 1 u v
      map_smul' := fun c u ↦ by simpa only [add_zero, hT0, RingHom.id_apply] using hlin c u 0
      norm_map' := hnorm }

/-- Every isometry $H : E \to E$ on a finite-dimensional real inner product space $E$ is
surjective. -/
private theorem surjective_of_isometry {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {H : E → E} (hH : Isometry H) : Function.Surjective H := by
  let T : E → E := fun u ↦ H u - H 0
  have hT_iso : Isometry T := Isometry.of_dist_eq fun u v ↦ by
    simp only [T, dist_eq_norm, sub_sub_sub_cancel_right]
    simpa only [dist_eq_norm] using hH.dist_eq u v
  let L : E →ₗᵢ[ℝ] E := linearIsometryOfIsometryMapZero hT_iso (sub_self (H 0))
  have hL_surj : Function.Surjective L.toLinearMap :=
    LinearMap.surjective_of_injective L.injective
  intro y
  obtain ⟨u, hu⟩ := hL_surj (y - H 0)
  have hu' : H u - H 0 = y - H 0 := hu
  exact ⟨u, sub_left_inj.mp hu'⟩

end HilbertIsometrySurjectivity

/-! ### Rescaling Quasi-Isometric Right Inverses Around Diverging Metric Holes -/

section RescaledQuasiIsometryLimit

/-- From `Metric.correspondenceEGHDist X E < ⊤`, extract a map $g : E \to E$ with `Set.range g ⊆ X`
and bounded additive distance distortion $\sigma \ge 0$. -/
private lemma exists_quasiIsometry_of_correspondenceEGHDist_lt_top {E : Type*}
    [NormedAddCommGroup E] {X : Set E} (hGH : Metric.correspondenceEGHDist X E < ⊤) :
    ∃ (g : E → E) (σ : ℝ), 0 ≤ σ ∧ Set.range g ⊆ X ∧
      ∀ u v : E, |‖g u - g v‖ - ‖u - v‖| ≤ σ := by
  have hInf : (⨅ (R : Set (X × E)) (_ : Metric.IsCorrespondence R), Metric.edistortion R) < ⊤ := by
    rw [lt_top_iff_ne_top]
    intro htop
    rw [Metric.correspondenceEGHDist_def, htop,
      ENNReal.top_div_of_ne_top ENNReal.ofNat_ne_top] at hGH
    exact lt_irrefl ⊤ hGH
  have hex : ∃ R : Set (X × E), Metric.IsCorrespondence R ∧ Metric.edistortion R < ⊤ := by
    simpa only [iInf_lt_iff, exists_prop] using hInf
  obtain ⟨R, hR_corr, hR_edist⟩ := hex
  let g₀ : E → X := fun y ↦ (hR_corr.exists_left y).choose
  have hg₀ : ∀ y : E, (g₀ y, y) ∈ R := fun y ↦ (hR_corr.exists_left y).choose_spec
  refine ⟨fun y ↦ (g₀ y : E), Metric.distortion R, Metric.distortion_nonneg R, ?_, ?_⟩
  · rintro _ ⟨y, rfl⟩
    exact (g₀ y).2
  · intro u v
    have habs := Metric.abs_dist_sub_le_distortion hR_edist.ne (hg₀ u) (hg₀ v)
    simpa only [Subtype.dist_eq, dist_eq_norm] using habs

/-- If $X \subseteq E$ fails to be an $\varepsilon$-cover of `Set.univ` for every finite
$\varepsilon \in \mathbb{R}_{\ge 0}$, there is a sequence of centers $z_k \in E$ whose open balls
of radius $k + 1$ miss $X$. -/
private lemma exists_hole_seq_of_not_exists_isCover {E : Type*} [NormedAddCommGroup E] {X : Set E}
    (hnot : ¬ ∃ ε : ℝ≥0, Metric.IsCover ε Set.univ X) :
    ∃ z : ℕ → E, ∀ k : ℕ, ∀ x ∈ X, (k : ℝ) + 1 < ‖z k - x‖ := by
  have hforall : ∀ k : ℕ, ∃ z : E, ∀ x ∈ X, (k : ℝ) + 1 < ‖z - x‖ := fun k ↦ by
    have hnk : ¬ Metric.IsCover (k + 1 : ℝ≥0) Set.univ X := fun hk ↦ hnot ⟨k + 1, hk⟩
    rw [Metric.isCover_iff_subset_iUnion_closedBall, Set.not_subset] at hnk
    obtain ⟨z, -, hz⟩ := hnk
    simp only [Set.mem_iUnion, Metric.mem_closedBall, exists_prop, not_exists, not_and,
      not_le, dist_eq_norm, NNReal.coe_add, NNReal.coe_natCast, NNReal.coe_one] at hz
    exact ⟨z, hz⟩
  choose z hz using hforall
  exact ⟨z, hz⟩

/-- Rescale a $\sigma$-quasi-isometry $g : E \to E$ around near-minimizers $u_k$ of the hole radii
$r_k = \mathrm{infDist}(z_k, g(E)) \ge k + 1$, producing bounded basepoints $w_k \in \bar B(0, 2)$
and maps $h_k : E \to E$ with distortion $\le \sigma / (k + 1)$ whose images miss the open unit
ball around $-w_k$. -/
private lemma exists_rescaled_family {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : E → E} {σ : ℝ} (hσ : 0 ≤ σ)
    (hg_dist : ∀ u v : E, |‖g u - g v‖ - ‖u - v‖| ≤ σ)
    {z : ℕ → E} (hz_g : ∀ k : ℕ, ∀ u : E, (k : ℝ) + 1 ≤ ‖g u - z k‖) :
    ∃ (w : ℕ → E) (h : ℕ → E → E),
      (∀ k : ℕ, w k ∈ Metric.closedBall (0 : E) 2) ∧
      (∀ k : ℕ, ∀ v : E, h k v ∈ Metric.closedBall (0 : E) (‖v‖ + σ)) ∧
      (∀ k : ℕ, ∀ v₁ v₂ : E, |‖h k v₁ - h k v₂‖ - ‖v₁ - v₂‖| ≤ σ / ((k : ℝ) + 1)) ∧
      (∀ k : ℕ, ∀ v : E, 1 ≤ ‖h k v + w k‖) := by
  let S : Set E := Set.range g
  have hS_ne : S.Nonempty := Set.range_nonempty g
  let r : ℕ → ℝ := fun k ↦ Metric.infDist (z k) S
  have hr_ge : ∀ k : ℕ, (k : ℝ) + 1 ≤ r k := fun k ↦ by
    refine (Metric.le_infDist hS_ne).mpr ?_
    rintro _ ⟨u, rfl⟩
    rw [dist_comm, dist_eq_norm]
    exact hz_g k u
  have hr_one : ∀ k : ℕ, 1 ≤ r k := fun k ↦ by
    linarith [hr_ge k, (Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  have hr_pos : ∀ k : ℕ, 0 < r k := fun k ↦ zero_lt_one.trans_le (hr_one k)
  have hr_le : ∀ k : ℕ, ∀ u : E, r k ≤ ‖g u - z k‖ := fun k u ↦ by
    have hmem : r k ≤ dist (z k) (g u) :=
      Metric.infDist_le_dist_of_mem (Set.mem_range_self (f := g) u)
    rwa [dist_comm, dist_eq_norm] at hmem
  have hex_u : ∀ k : ℕ, ∃ u : E, ‖g u - z k‖ < r k + 1 := fun k ↦ by
    obtain ⟨_, ⟨u, rfl⟩, hu⟩ := (Metric.infDist_lt_iff hS_ne).mp (lt_add_one (r k))
    rw [dist_comm, dist_eq_norm] at hu
    exact ⟨u, hu⟩
  choose u hu using hex_u
  let w : ℕ → E := fun k ↦ (r k)⁻¹ • (g (u k) - z k)
  let h : ℕ → E → E := fun k v ↦ (r k)⁻¹ • (g (u k + r k • v) - g (u k))
  have hh_dist : ∀ k : ℕ, ∀ v₁ v₂ : E,
      |‖h k v₁ - h k v₂‖ - ‖v₁ - v₂‖| ≤ σ / ((k : ℝ) + 1) := fun k v₁ v₂ ↦ by
    have hrk_pos : 0 < r k := hr_pos k
    have hk_pos : 0 < (k : ℝ) + 1 := by positivity
    have hdiff : h k v₁ - h k v₂ = (r k)⁻¹ • (g (u k + r k • v₁) - g (u k + r k • v₂)) := by
      simp only [h, ← smul_sub, sub_sub_sub_cancel_right]
    have hdom : ‖(u k + r k • v₁) - (u k + r k • v₂)‖ = r k * ‖v₁ - v₂‖ := by
      rw [add_sub_add_left_eq_sub, ← smul_sub, norm_smul, Real.norm_of_nonneg hrk_pos.le]
    have hnorm_h : ‖h k v₁ - h k v₂‖ =
        (r k)⁻¹ * ‖g (u k + r k • v₁) - g (u k + r k • v₂)‖ := by
      rw [hdiff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hrk_pos.le)]
    have hsub : ‖h k v₁ - h k v₂‖ - ‖v₁ - v₂‖ =
        (r k)⁻¹ * (‖g (u k + r k • v₁) - g (u k + r k • v₂)‖ -
          ‖(u k + r k • v₁) - (u k + r k • v₂)‖) := by
      rw [hnorm_h, hdom, mul_sub, inv_mul_cancel_left₀ hrk_pos.ne']
    calc
      |‖h k v₁ - h k v₂‖ - ‖v₁ - v₂‖|
        = (r k)⁻¹ * |‖g (u k + r k • v₁) - g (u k + r k • v₂)‖ -
            ‖(u k + r k • v₁) - (u k + r k • v₂)‖| := by
            rw [hsub, abs_mul, abs_of_nonneg (inv_nonneg.mpr hrk_pos.le)]
      _ ≤ (r k)⁻¹ * σ := by
            gcongr
            exact hg_dist (u k + r k • v₁) (u k + r k • v₂)
      _ ≤ ((k : ℝ) + 1)⁻¹ * σ := by
            gcongr
            exact hr_ge k
      _ = σ / ((k : ℝ) + 1) := by ring
  refine ⟨w, h, ?_, ?_, hh_dist, ?_⟩
  · intro k
    rw [mem_closedBall_zero_iff]
    have hrk_pos : 0 < r k := hr_pos k
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hrk_pos.le)]
    have hle2 : ‖g (u k) - z k‖ ≤ 2 * r k := by linarith [hu k, hr_one k]
    calc
      (r k)⁻¹ * ‖g (u k) - z k‖ ≤ (r k)⁻¹ * (2 * r k) := by gcongr
      _ = 2 := by field_simp [hrk_pos.ne']
  · intro k v
    rw [mem_closedBall_zero_iff]
    have hh0 : h k 0 = 0 := by simp [h]
    have hd := hh_dist k v 0
    rw [hh0, sub_zero, sub_zero] at hd
    have hdiv_le : σ / ((k : ℝ) + 1) ≤ σ := by
      have hk1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
      exact div_le_self hσ hk1
    linarith [(abs_le.mp hd).2]
  · intro k v
    have hrk_pos : 0 < r k := hr_pos k
    have hsum : h k v + w k = (r k)⁻¹ • (g (u k + r k • v) - z k) := by
      simp only [h, w, ← smul_add, sub_add_sub_cancel]
    rw [hsum, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hrk_pos.le)]
    calc
      (1 : ℝ) = (r k)⁻¹ * r k := (inv_mul_cancel₀ hrk_pos.ne').symm
      _ ≤ (r k)⁻¹ * ‖g (u k + r k • v) - z k‖ := by
            gcongr
            exact hr_le k (u k + r k • v)

/-- Pass to a subsequential limit of $(w_k, h_k)$ on a countable dense subset of a
finite-dimensional real inner product space $E$, extend by Cauchy completeness to an isometry
$H : E \to E$, and derive a contradiction from surjectivity of $H$ at $-w_0$. -/
private lemma false_of_rescaled_family {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {σ : ℝ} (hσ : 0 ≤ σ) {w : ℕ → E} {h : ℕ → E → E}
    (hw_mem : ∀ k : ℕ, w k ∈ Metric.closedBall (0 : E) 2)
    (hh_mem : ∀ k : ℕ, ∀ v : E, h k v ∈ Metric.closedBall (0 : E) (‖v‖ + σ))
    (hh_dist : ∀ k : ℕ, ∀ v₁ v₂ : E, |‖h k v₁ - h k v₂‖ - ‖v₁ - v₂‖| ≤ σ / ((k : ℝ) + 1))
    (hh_hole : ∀ k : ℕ, ∀ v : E, 1 ≤ ‖h k v + w k‖) : False := by
  obtain ⟨d, hd_dense⟩ := TopologicalSpace.exists_dense_seq E
  let K : Set (E × (ℕ → E)) :=
    Metric.closedBall (0 : E) 2 ×ˢ
      Set.pi Set.univ (fun m : ℕ ↦ Metric.closedBall (0 : E) (‖d m‖ + σ))
  have hK_comp : IsCompact K :=
    (isCompact_closedBall (0 : E) 2).prod
      (isCompact_univ_pi fun m ↦ isCompact_closedBall (0 : E) (‖d m‖ + σ))
  let seq : ℕ → E × (ℕ → E) := fun k ↦ (w k, fun m ↦ h k (d m))
  have hseq_mem : ∀ k : ℕ, seq k ∈ K := fun k ↦ ⟨hw_mem k, fun m _ ↦ hh_mem k (d m)⟩
  obtain ⟨p, -, φ, hφ_mono, hp_tendsto⟩ := hK_comp.tendsto_subseq hseq_mem
  have hw_tendsto : Filter.Tendsto (fun j ↦ w (φ j)) Filter.atTop (𝓝 p.1) :=
    (Prod.tendsto_iff _ _).mp hp_tendsto |>.1
  have hd_tendsto : ∀ m : ℕ, Filter.Tendsto (fun j ↦ h (φ j) (d m)) Filter.atTop (𝓝 (p.2 m)) :=
    tendsto_pi_nhds.mp ((Prod.tendsto_iff _ _).mp hp_tendsto |>.2)
  have herr_tendsto : Filter.Tendsto (fun j : ℕ ↦ σ / ((φ j : ℝ) + 1)) Filter.atTop (𝓝 0) := by
    refine squeeze_zero (g := fun j : ℕ ↦ σ / ((j : ℝ) + 1)) (fun j ↦ by positivity)
      (fun j ↦ ?_) ?_
    · have hj : (j : ℝ) + 1 ≤ (φ j : ℝ) + 1 := by
        exact_mod_cast Nat.add_le_add_right (hφ_mono.id_le j) 1
      have hj_pos : (0 : ℝ) < (j : ℝ) + 1 := by positivity
      exact div_le_div_of_nonneg_left hσ hj_pos hj
    · simpa only [div_zero] using
        Filter.Tendsto.div_atTop tendsto_const_nhds
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hcauchy : ∀ v : E, CauchySeq (fun j ↦ h (φ j) v) := fun v ↦ by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    have hε5 : 0 < ε / 5 := by linarith
    obtain ⟨_, ⟨m, rfl⟩, hm⟩ := Metric.mem_closure_iff.mp (hd_dense v) (ε / 5) hε5
    rw [dist_eq_norm] at hm
    obtain ⟨N₁, hN₁⟩ := (Metric.tendsto_atTop.mp herr_tendsto) (ε / 5) hε5
    obtain ⟨N₂, hN₂⟩ := (Metric.cauchySeq_iff.mp (hd_tendsto m).cauchySeq) (ε / 5) hε5
    refine ⟨max N₁ N₂, fun j₁ hj₁ j₂ hj₂ ↦ ?_⟩
    have hj₁_err : σ / ((φ j₁ : ℝ) + 1) < ε / 5 := by
      have h1 := hN₁ j₁ ((le_max_left N₁ N₂).trans hj₁)
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h1
    have hj₂_err : σ / ((φ j₂ : ℝ) + 1) < ε / 5 := by
      have h1 := hN₁ j₂ ((le_max_left N₁ N₂).trans hj₂)
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h1
    have hmid : ‖h (φ j₁) (d m) - h (φ j₂) (d m)‖ < ε / 5 := by
      simpa only [dist_eq_norm] using
        hN₂ j₁ ((le_max_right N₁ N₂).trans hj₁) j₂ ((le_max_right N₁ N₂).trans hj₂)
    have hleft : ‖h (φ j₁) v - h (φ j₁) (d m)‖ ≤ ‖v - d m‖ + σ / ((φ j₁ : ℝ) + 1) := by
      linarith [(abs_le.mp (hh_dist (φ j₁) v (d m))).2]
    have hright : ‖h (φ j₂) (d m) - h (φ j₂) v‖ ≤ ‖v - d m‖ + σ / ((φ j₂ : ℝ) + 1) := by
      have hd₂ := (abs_le.mp (hh_dist (φ j₂) (d m) v)).2
      rw [norm_sub_rev (d m) v] at hd₂
      linarith
    rw [dist_eq_norm]
    have htri : ‖h (φ j₁) v - h (φ j₂) v‖ ≤
        ‖h (φ j₁) v - h (φ j₁) (d m)‖ + ‖h (φ j₁) (d m) - h (φ j₂) (d m)‖ +
          ‖h (φ j₂) (d m) - h (φ j₂) v‖ := by
      calc
        ‖h (φ j₁) v - h (φ j₂) v‖
          ≤ ‖h (φ j₁) v - h (φ j₁) (d m)‖ + ‖h (φ j₁) (d m) - h (φ j₂) v‖ :=
            norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ ≤ ‖h (φ j₁) v - h (φ j₁) (d m)‖ +
            (‖h (φ j₁) (d m) - h (φ j₂) (d m)‖ + ‖h (φ j₂) (d m) - h (φ j₂) v‖) := by
            gcongr
            exact norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ = _ := by ring
    linarith
  let H : E → E := fun v ↦ (cauchySeq_tendsto_of_complete (hcauchy v)).choose
  have hH_tendsto : ∀ v : E, Filter.Tendsto (fun j ↦ h (φ j) v) Filter.atTop (𝓝 (H v)) :=
    fun v ↦ (cauchySeq_tendsto_of_complete (hcauchy v)).choose_spec
  have hH_iso : Isometry H := Isometry.of_dist_eq fun v₁ v₂ ↦ by
    rw [dist_eq_norm, dist_eq_norm]
    have ht₁ : Filter.Tendsto (fun j ↦ ‖h (φ j) v₁ - h (φ j) v₂‖) Filter.atTop
        (𝓝 ‖H v₁ - H v₂‖) :=
      ((hH_tendsto v₁).sub (hH_tendsto v₂)).norm
    have ht₂ : Filter.Tendsto (fun j ↦ ‖h (φ j) v₁ - h (φ j) v₂‖) Filter.atTop
        (𝓝 ‖v₁ - v₂‖) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      filter_upwards [(Metric.tendsto_nhds.mp herr_tendsto) ε hε] with j hj
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hj
      rw [Real.dist_eq]
      exact (hh_dist (φ j) v₁ v₂).trans_lt hj
    exact tendsto_nhds_unique ht₁ ht₂
  obtain ⟨v₀, hv₀⟩ := surjective_of_isometry hH_iso (-p.1)
  have hzero_tendsto : Filter.Tendsto (fun j ↦ ‖h (φ j) v₀ + w (φ j)‖) Filter.atTop (𝓝 0) := by
    have hsum := ((hH_tendsto v₀).add hw_tendsto).norm
    simpa only [hv₀, neg_add_cancel, norm_zero] using hsum
  have hone_le_zero : (1 : ℝ) ≤ 0 :=
    ge_of_tendsto' hzero_tendsto fun j ↦ hh_hole (φ j) v₀
  linarith

end RescaledQuasiIsometryLimit

/-! ### Coboundedness Equivalences on Finite-Dimensional Real Inner Product Spaces -/

section FiniteDimensionalHilbertCoboundedness

/-- On any finite-dimensional real inner product space $E$, a subset $X \subseteq E$ lies at finite
correspondence Gromov–Hausdorff distance from $E$ if and only if $X$ is an $\varepsilon$-cover of
`Set.univ` for some finite $\varepsilon \in \mathbb{R}_{\ge 0}$. -/
theorem correspondenceEGHDist_lt_top_iff_exists_isCover {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (X : Set E) :
    Metric.correspondenceEGHDist X E < ⊤ ↔ ∃ ε : ℝ≥0, Metric.IsCover ε Set.univ X := by
  refine ⟨fun hGH ↦ ?_, correspondenceEGHDist_lt_top_of_exists_isCover⟩
  by_contra hnot
  obtain ⟨g, σ, hσ, hg_range, hg_dist⟩ := exists_quasiIsometry_of_correspondenceEGHDist_lt_top hGH
  obtain ⟨z, hz⟩ := exists_hole_seq_of_not_exists_isCover hnot
  have hz_g : ∀ k : ℕ, ∀ u : E, (k : ℝ) + 1 ≤ ‖g u - z k‖ := fun k u ↦ by
    rw [norm_sub_rev]
    exact (hz k (g u) (hg_range (Set.mem_range_self u))).le
  obtain ⟨w, h, hw_mem, hh_mem, hh_dist, hh_hole⟩ := exists_rescaled_family hσ hg_dist hz_g
  exact false_of_rescaled_family hσ hw_mem hh_mem hh_dist hh_hole

/-- On any finite-dimensional real inner product space $E$, a subset $X \subseteq E$ lies at finite
correspondence Gromov–Hausdorff distance from $E$ if and only if the Hausdorff extended distance
between $X$ and `Set.univ` is finite. -/
theorem correspondenceEGHDist_lt_top_iff_hausdorffEDist_lt_top {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (X : Set E) :
    Metric.correspondenceEGHDist X E < ⊤ ↔ Metric.hausdorffEDist X (Set.univ : Set E) < ⊤ :=
  (correspondenceEGHDist_lt_top_iff_exists_isCover X).trans
    (exists_isCover_univ_iff_hausdorffEDist_lt_top X)

/-- On any finite-dimensional real inner product space $E$, a subset $A \subseteq E$ has infinite
correspondence Gromov–Hausdorff distance from $E$ if and only if its Hausdorff extended distance
from `Set.univ` is infinite. -/
theorem correspondenceEGHDist_eq_top_iff_hausdorffEDist_eq_top {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (A : Set E) :
    Metric.correspondenceEGHDist E A = ⊤ ↔ Metric.hausdorffEDist (Set.univ : Set E) A = ⊤ := by
  rw [Metric.correspondenceEGHDist_comm E A,
    Metric.hausdorffEDist_comm (s := (Set.univ : Set E)) (t := A)]
  have hiff := correspondenceEGHDist_lt_top_iff_hausdorffEDist_lt_top A
  simp only [lt_top_iff_ne_top] at hiff
  exact not_iff_not.mp hiff

end FiniteDimensionalHilbertCoboundedness

/-! ### Euclidean Space $\mathbb{R}^n$ and Real Line $\mathbb{R}$ Characterizations -/

section EuclideanAndRealCoboundedness

/-- A subset $X$ of finite-dimensional Euclidean space $\mathbb{R}^n$ lies at finite correspondence
Gromov–Hausdorff distance from $\mathbb{R}^n$ if and only if $X$ is an $\varepsilon$-cover of
`Set.univ` for some finite $\varepsilon \in \mathbb{R}_{\ge 0}$. -/
theorem correspondenceEGHDist_euclideanSpace_lt_top_iff_exists_isCover {n : ℕ}
    (X : Set (EuclideanSpace ℝ (Fin n))) :
    Metric.correspondenceEGHDist X (EuclideanSpace ℝ (Fin n)) < ⊤ ↔
      ∃ ε : ℝ≥0, Metric.IsCover ε Set.univ X :=
  correspondenceEGHDist_lt_top_iff_exists_isCover X

/-- A subset $X$ of finite-dimensional Euclidean space $\mathbb{R}^n$ is an $\varepsilon$-cover of
`Set.univ` for some finite $\varepsilon \in \mathbb{R}_{\ge 0}$ if and only if the Hausdorff
extended distance between $X$ and `Set.univ` is finite. -/
theorem exists_isCover_euclideanSpace_iff_hausdorffEDist_lt_top {n : ℕ}
    (X : Set (EuclideanSpace ℝ (Fin n))) :
    (∃ ε : ℝ≥0, Metric.IsCover ε Set.univ X) ↔
      Metric.hausdorffEDist X (Set.univ : Set (EuclideanSpace ℝ (Fin n))) < ⊤ :=
  exists_isCover_univ_iff_hausdorffEDist_lt_top X

/-- Combined Euclidean coboundedness characterization: a subset $X \subseteq \mathbb{R}^n$ lies at
finite correspondence Gromov–Hausdorff distance from $\mathbb{R}^n$ if and only if the Hausdorff
extended distance between $X$ and $\mathbb{R}^n$ is finite. -/
theorem correspondenceEGHDist_euclideanSpace_lt_top_iff_hausdorffEDist_lt_top {n : ℕ}
    (X : Set (EuclideanSpace ℝ (Fin n))) :
    Metric.correspondenceEGHDist X (EuclideanSpace ℝ (Fin n)) < ⊤ ↔
      Metric.hausdorffEDist X (Set.univ : Set (EuclideanSpace ℝ (Fin n))) < ⊤ :=
  correspondenceEGHDist_lt_top_iff_hausdorffEDist_lt_top X

/-- Symmetric Euclidean coboundedness characterization with $\mathbb{R}^n$ in the first argument:
for any subset $X \subseteq \mathbb{R}^n$,
$\mathrm{ed}_{\mathrm{GH}}^{\mathrm{corr}}(\mathbb{R}^n, X) < \infty$ if and only if
$\mathrm{ed}_{\mathrm{H}}(\mathbb{R}^n, X) < \infty$. -/
theorem correspondenceEGHDist_euclideanSpace_left_lt_top_iff_hausdorffEDist_lt_top {n : ℕ}
    (X : Set (EuclideanSpace ℝ (Fin n))) :
    Metric.correspondenceEGHDist (EuclideanSpace ℝ (Fin n)) X < ⊤ ↔
      Metric.hausdorffEDist (Set.univ : Set (EuclideanSpace ℝ (Fin n))) X < ⊤ := by
  rw [Metric.correspondenceEGHDist_comm,
    Metric.hausdorffEDist_comm (s := (Set.univ : Set (EuclideanSpace ℝ (Fin n)))) (t := X)]
  exact correspondenceEGHDist_euclideanSpace_lt_top_iff_hausdorffEDist_lt_top X

/-- Infinite-distance Euclidean characterization: for any subset $A \subseteq \mathbb{R}^n$,
$\mathrm{ed}_{\mathrm{GH}}^{\mathrm{corr}}(\mathbb{R}^n, A) = \infty$ if and only if
$\mathrm{ed}_{\mathrm{H}}(\mathbb{R}^n, A) = \infty$. -/
theorem correspondenceEGHDist_euclideanSpace_eq_top_iff_hausdorffEDist_eq_top {n : ℕ}
    (A : Set (EuclideanSpace ℝ (Fin n))) :
    Metric.correspondenceEGHDist (EuclideanSpace ℝ (Fin n)) A = ⊤ ↔
      Metric.hausdorffEDist (Set.univ : Set (EuclideanSpace ℝ (Fin n))) A = ⊤ :=
  correspondenceEGHDist_eq_top_iff_hausdorffEDist_eq_top A

/-- A subset $X \subseteq \mathbb{R}$ lies at finite correspondence Gromov–Hausdorff distance from
$\mathbb{R}$ if and only if $X$ is an $\varepsilon$-cover of `Set.univ` for some finite
$\varepsilon \in \mathbb{R}_{\ge 0}$. -/
theorem correspondenceEGHDist_real_lt_top_iff_exists_isCover (X : Set ℝ) :
    Metric.correspondenceEGHDist X ℝ < ⊤ ↔ ∃ ε : ℝ≥0, Metric.IsCover ε Set.univ X :=
  correspondenceEGHDist_lt_top_iff_exists_isCover X

/-- A subset $X \subseteq \mathbb{R}$ is an $\varepsilon$-cover of `Set.univ` for some finite
$\varepsilon \in \mathbb{R}_{\ge 0}$ if and only if the Hausdorff extended distance between $X$ and
`Set.univ` is finite. -/
theorem exists_isCover_real_iff_hausdorffEDist_lt_top (X : Set ℝ) :
    (∃ ε : ℝ≥0, Metric.IsCover ε Set.univ X) ↔
      Metric.hausdorffEDist X (Set.univ : Set ℝ) < ⊤ :=
  exists_isCover_univ_iff_hausdorffEDist_lt_top X

/-- A subset $X \subseteq \mathbb{R}$ lies at finite correspondence Gromov–Hausdorff distance from
$\mathbb{R}$ if and only if the Hausdorff extended distance between $X$ and $\mathbb{R}$ is
finite. -/
theorem correspondenceEGHDist_real_lt_top_iff_hausdorffEDist_lt_top (X : Set ℝ) :
    Metric.correspondenceEGHDist X ℝ < ⊤ ↔ Metric.hausdorffEDist X (Set.univ : Set ℝ) < ⊤ :=
  correspondenceEGHDist_lt_top_iff_hausdorffEDist_lt_top X

/-- For any subset $X \subseteq \mathbb{R}$,
$\mathrm{ed}_{\mathrm{GH}}^{\mathrm{corr}}(X, \mathbb{R}) = \infty$ if and only if
$\mathrm{ed}_{\mathrm{H}}(X, \mathbb{R}) = \infty$. -/
theorem correspondenceEGHDist_real_subset_eq_top_iff_hausdorffEDist_eq_top (X : Set ℝ) :
    Metric.correspondenceEGHDist X ℝ = ⊤ ↔ Metric.hausdorffEDist X (Set.univ : Set ℝ) = ⊤ := by
  rw [Metric.correspondenceEGHDist_comm X ℝ,
    Metric.hausdorffEDist_comm (s := X) (t := (Set.univ : Set ℝ))]
  exact correspondenceEGHDist_eq_top_iff_hausdorffEDist_eq_top X

/-- For any subset $A \subseteq \mathbb{R}$,
$\mathrm{ed}_{\mathrm{GH}}^{\mathrm{corr}}(\mathbb{R}, A) = \infty$ if and only if
$\mathrm{ed}_{\mathrm{H}}(\mathbb{R}, A) = \infty$. -/
theorem correspondenceEGHDist_real_eq_top_iff_hausdorffEDist_eq_top (A : Set ℝ) :
    Metric.correspondenceEGHDist ℝ A = ⊤ ↔ Metric.hausdorffEDist (Set.univ : Set ℝ) A = ⊤ :=
  correspondenceEGHDist_eq_top_iff_hausdorffEDist_eq_top A

end EuclideanAndRealCoboundedness

/-! ### Planar ($\mathbb{R}^2$) and Empty-Set Non-Vacuity Benchmarks -/

section PlanarNonVacuityExamples

/-- The planar integer lattice $\mathbb{Z}^2 \subseteq \mathbb{R}^2$, realized inside
`EuclideanSpace ℝ (Fin 2)`. -/
@[expose] def intLatticeEuclideanTwo : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p | ∀ i : Fin 2, ∃ m : ℤ, p i = m}

/-- Equational unfolding of `intLatticeEuclideanTwo`. -/
theorem intLatticeEuclideanTwo_def :
    intLatticeEuclideanTwo = {p : EuclideanSpace ℝ (Fin 2) | ∀ i : Fin 2, ∃ m : ℤ, p i = m} :=
  rfl

/-- Membership characterization for `intLatticeEuclideanTwo`. -/
@[simp, grind =]
theorem mem_intLatticeEuclideanTwo_iff {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ intLatticeEuclideanTwo ↔ ∀ i : Fin 2, ∃ m : ℤ, p i = m :=
  Iff.rfl

/-- The $x$-axis $\{(x, 0) : x \in \mathbb{R}\} \subseteq \mathbb{R}^2$, realized inside
`EuclideanSpace ℝ (Fin 2)`. -/
@[expose] def xAxisEuclideanTwo : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p | p 1 = 0}

/-- Equational unfolding of `xAxisEuclideanTwo`. -/
theorem xAxisEuclideanTwo_def :
    xAxisEuclideanTwo = {p : EuclideanSpace ℝ (Fin 2) | p 1 = 0} :=
  rfl

/-- Membership characterization for `xAxisEuclideanTwo`. -/
@[simp, grind =]
theorem mem_xAxisEuclideanTwo_iff {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ xAxisEuclideanTwo ↔ p 1 = 0 :=
  Iff.rfl

/-- The closed right half-plane $[0, \infty) \times \mathbb{R} \subseteq \mathbb{R}^2$, realized
inside `EuclideanSpace ℝ (Fin 2)`. -/
@[expose] def rightHalfPlaneEuclideanTwo : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p | 0 ≤ p 0}

/-- Equational unfolding of `rightHalfPlaneEuclideanTwo`. -/
theorem rightHalfPlaneEuclideanTwo_def :
    rightHalfPlaneEuclideanTwo = {p : EuclideanSpace ℝ (Fin 2) | 0 ≤ p 0} :=
  rfl

/-- Membership characterization for `rightHalfPlaneEuclideanTwo`. -/
@[simp, grind =]
theorem mem_rightHalfPlaneEuclideanTwo_iff {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ rightHalfPlaneEuclideanTwo ↔ 0 ≤ p 0 :=
  Iff.rfl

/-- The integer lattice $\mathbb{Z}^2$ is a $2$-cover of the Euclidean plane $\mathbb{R}^2$. -/
theorem isCover_intLatticeEuclideanTwo :
    Metric.IsCover 2 Set.univ intLatticeEuclideanTwo := by
  rw [Metric.isCover_iff_subset_iUnion_closedBall]
  intro p _
  let q : EuclideanSpace ℝ (Fin 2) := !₂[(⌊p 0⌋ : ℝ), (⌊p 1⌋ : ℝ)]
  have hq : q ∈ intLatticeEuclideanTwo := by
    rw [mem_intLatticeEuclideanTwo_iff]
    intro i
    fin_cases i
    · exact ⟨⌊p 0⌋, rfl⟩
    · exact ⟨⌊p 1⌋, rfl⟩
  simp only [Set.mem_iUnion, Metric.mem_closedBall, exists_prop]
  refine ⟨q, hq, ?_⟩
  rw [dist_eq_norm, NNReal.coe_ofNat, ← sq_le_sq₀ (norm_nonneg _) (by positivity),
    EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  have h0_lo : (0 : ℝ) ≤ p 0 - (⌊p 0⌋ : ℝ) := sub_nonneg.mpr (Int.floor_le (p 0))
  have h0_hi : p 0 - (⌊p 0⌋ : ℝ) ≤ 1 := by linarith [Int.lt_floor_add_one (p 0)]
  have h1_lo : (0 : ℝ) ≤ p 1 - (⌊p 1⌋ : ℝ) := sub_nonneg.mpr (Int.floor_le (p 1))
  have h1_hi : p 1 - (⌊p 1⌋ : ℝ) ≤ 1 := by linarith [Int.lt_floor_add_one (p 1)]
  change (p 0 - (⌊p 0⌋ : ℝ)) ^ 2 + (p 1 - (⌊p 1⌋ : ℝ)) ^ 2 ≤ 2 ^ 2
  nlinarith

/-- The planar integer lattice $\mathbb{Z}^2$ has finite Hausdorff extended distance from
$\mathbb{R}^2$. -/
theorem hausdorffEDist_intLatticeEuclideanTwo_lt_top :
    Metric.hausdorffEDist intLatticeEuclideanTwo
      (Set.univ : Set (EuclideanSpace ℝ (Fin 2))) < ⊤ :=
  (exists_isCover_euclideanSpace_iff_hausdorffEDist_lt_top intLatticeEuclideanTwo).mp
    ⟨2, isCover_intLatticeEuclideanTwo⟩

/-- The planar integer lattice $\mathbb{Z}^2$ has finite correspondence Gromov–Hausdorff distance
from $\mathbb{R}^2$. -/
theorem correspondenceEGHDist_intLatticeEuclideanTwo_lt_top :
    Metric.correspondenceEGHDist intLatticeEuclideanTwo (EuclideanSpace ℝ (Fin 2)) < ⊤ :=
  (correspondenceEGHDist_euclideanSpace_lt_top_iff_exists_isCover intLatticeEuclideanTwo).mpr
    ⟨2, isCover_intLatticeEuclideanTwo⟩

/-- The $x$-axis $\mathbb{R} \times \{0\} \subseteq \mathbb{R}^2$ has infinite Hausdorff extended
distance from $\mathbb{R}^2$. -/
theorem hausdorffEDist_xAxisEuclideanTwo_eq_top :
    Metric.hausdorffEDist (Set.univ : Set (EuclideanSpace ℝ (Fin 2))) xAxisEuclideanTwo = ⊤ := by
  rw [eq_top_iff]
  refine le_of_forall_lt fun c hc ↦ ?_
  let M : ℝ := c.toReal
  have hM_nonneg : 0 ≤ M := ENNReal.toReal_nonneg
  let p : EuclideanSpace ℝ (Fin 2) := !₂[0, M + 1]
  have hp_inf : ENNReal.ofReal (M + 1) ≤ Metric.infEDist p xAxisEuclideanTwo := by
    refine Metric.le_infEDist.mpr fun q hq ↦ ?_
    rw [mem_xAxisEuclideanTwo_iff] at hq
    rw [edist_dist, dist_eq_norm]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [← sq_le_sq₀ (by positivity) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
      Fin.sum_univ_two]
    have hp1 : (p - q) 1 = M + 1 := by simp [p, hq]
    nlinarith [sq_nonneg ((p - q) 0)]
  have hle := hp_inf.trans (Metric.infEDist_le_hausdorffEDist_of_mem (Set.mem_univ p))
  have hc_lt : c < ENNReal.ofReal (M + 1) := by
    rw [← ENNReal.ofReal_toReal hc.ne]
    exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (lt_add_one M)
  exact hc_lt.trans_le hle

/-- The $x$-axis $\mathbb{R} \times \{0\} \subseteq \mathbb{R}^2$ has infinite correspondence
Gromov–Hausdorff distance from $\mathbb{R}^2$. -/
theorem correspondenceEGHDist_xAxisEuclideanTwo_eq_top :
    Metric.correspondenceEGHDist (EuclideanSpace ℝ (Fin 2)) xAxisEuclideanTwo = ⊤ :=
  (correspondenceEGHDist_euclideanSpace_eq_top_iff_hausdorffEDist_eq_top xAxisEuclideanTwo).mpr
    hausdorffEDist_xAxisEuclideanTwo_eq_top

/-- The closed right half-plane $[0, \infty) \times \mathbb{R} \subseteq \mathbb{R}^2$ has infinite
Hausdorff extended distance from $\mathbb{R}^2$. -/
theorem hausdorffEDist_rightHalfPlaneEuclideanTwo_eq_top :
    Metric.hausdorffEDist (Set.univ : Set (EuclideanSpace ℝ (Fin 2)))
      rightHalfPlaneEuclideanTwo = ⊤ := by
  rw [eq_top_iff]
  refine le_of_forall_lt fun c hc ↦ ?_
  let M : ℝ := c.toReal
  have hM_nonneg : 0 ≤ M := ENNReal.toReal_nonneg
  let p : EuclideanSpace ℝ (Fin 2) := !₂[-(M + 1), 0]
  have hp_inf : ENNReal.ofReal (M + 1) ≤ Metric.infEDist p rightHalfPlaneEuclideanTwo := by
    refine Metric.le_infEDist.mpr fun q hq ↦ ?_
    rw [mem_rightHalfPlaneEuclideanTwo_iff] at hq
    rw [edist_dist, dist_eq_norm]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [← sq_le_sq₀ (by positivity) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
      Fin.sum_univ_two]
    have hp0 : (p - q) 0 = -(M + 1) - q 0 := by simp [p]
    nlinarith [sq_nonneg ((p - q) 1)]
  have hle := hp_inf.trans (Metric.infEDist_le_hausdorffEDist_of_mem (Set.mem_univ p))
  have hc_lt : c < ENNReal.ofReal (M + 1) := by
    rw [← ENNReal.ofReal_toReal hc.ne]
    exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (lt_add_one M)
  exact hc_lt.trans_le hle

/-- The closed right half-plane $[0, \infty) \times \mathbb{R} \subseteq \mathbb{R}^2$ has infinite
correspondence Gromov–Hausdorff distance from $\mathbb{R}^2$. -/
theorem correspondenceEGHDist_rightHalfPlaneEuclideanTwo_eq_top :
    Metric.correspondenceEGHDist (EuclideanSpace ℝ (Fin 2)) rightHalfPlaneEuclideanTwo = ⊤ :=
  (correspondenceEGHDist_euclideanSpace_eq_top_iff_hausdorffEDist_eq_top
    rightHalfPlaneEuclideanTwo).mpr hausdorffEDist_rightHalfPlaneEuclideanTwo_eq_top

/-- In every dimension $n : \mathbb{N}$ (including $n = 0$), the empty subset
$\emptyset \subseteq \mathbb{R}^n$ has infinite correspondence Gromov–Hausdorff distance from
$\mathbb{R}^n$. -/
theorem correspondenceEGHDist_euclideanSpace_empty_eq_top (n : ℕ) :
    Metric.correspondenceEGHDist (EuclideanSpace ℝ (Fin n))
      (∅ : Set (EuclideanSpace ℝ (Fin n))) = ⊤ :=
  (correspondenceEGHDist_euclideanSpace_eq_top_iff_hausdorffEDist_eq_top ∅).mpr
    (Metric.hausdorffEDist_empty ⟨0, Set.mem_univ 0⟩)

end PlanarNonVacuityExamples

end Papers.arxiv_2412_18888
