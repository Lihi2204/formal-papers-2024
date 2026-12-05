module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shu-Yu Hsu, "A note on the radially
   symmetry in the moving plane method", arXiv:2409.10834, https://arxiv.org/abs/2409.10834.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Shu-Yu Hsu, "A note on the radially symmetry in
the moving plane method", arXiv:2409.10834 (v1), https://arxiv.org/abs/2409.10834. Original paper
copyright (c) 2024 Shu-Yu Hsu, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied. See
Papers/arxiv_2409_10834/README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Papers.arxiv_2409_10834.Defs

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# Whole-Space Radial Symmetry via the Moving Plane Method

Under standard Lean axioms, this module proves the two whole-space radial symmetry theorems on
$\mathbb{R}^n$ (`EuclideanSpace ℝ (Fin n)`):

1. **Strict moving-plane radial symmetry (`Papers.arxiv_2409_10834.radially_symmetric_univ`)**:
   if $u \in C^2(\mathbb{R}^n)$ satisfies strict cap monotonicity $\partial_\nu u > 0$ on
   $\Sigma_{\lambda_\nu}^\nu$, $\partial_\nu u < 0$ on $\widetilde{\Sigma}_{\lambda_\nu}^\nu$, and
   reflection symmetry $u(x) = u(x^\ast)$ on $\Sigma_{\lambda_\nu}^\nu$ for every unit direction
   $\nu \in S^{n-1}$, then $u$ attains its global maximum at the coordinate hyperplane intersection
   $x_0 = (\lambda_{e_1}, \dots, \lambda_{e_n})$, every hyperplane $T_{\lambda_\nu}^\nu$ passes
   through $x_0$, and $u$ is radially symmetric about $x_0$.
2. **Weak-monotonicity semilinear PDE radial symmetry
   (`Papers.arxiv_2409_10834.radially_symmetric_univ_of_semilinear_pde`)**: if
   $u \in C^2(\mathbb{R}^n)$ solves $\Delta u + f(u) = 0$ with $u > 0$ on $\mathbb{R}^n$ where
   $f(s) > 0$ for all $s > 0$, satisfies weak cap monotonicity $\partial_\nu u \ge 0$ on
   $\Sigma_{g(\nu)}^\nu$, $\partial_\nu u \le 0$ on $\widetilde{\Sigma}_{g(\nu)}^\nu$, and
   reflection symmetry $u(x) = u(x^\ast)$ for a continuous map $g : S^{n-1} \to \mathbb{R}$, then
   $u$ is radially symmetric about $x_0 = (g(e_1), \dots, g(e_n))$ (generalizing the source's
   $0 \le f \in C^1([0, \infty))$ and $n \ge 2$ assumptions to arbitrary $f$ positive on
   $(0, \infty)$ and arbitrary $n \in \mathbb{N}$).

## Main declarations

* `Papers.arxiv_2409_10834.radially_symmetric_univ`: whole-space radial symmetry under strict
  directional monotonicity.
* `Papers.arxiv_2409_10834.radially_symmetric_univ_of_semilinear_pde`: whole-space radial
  symmetry for positive solutions of $\Delta u + f(u) = 0$ under weak directional monotonicity and
  continuous hyperplane offsets.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2409.10834v1`), Section 1 and
Section 2:
* `\label{radially-symmetric-thm}` (`main.tex:172–174`) —
  `Papers.arxiv_2409_10834.radially_symmetric_univ`.
* `\label{radially-symmetric-thm2}` (`main.tex:153–168`, proof in `main.tex:228–299`) —
  `Papers.arxiv_2409_10834.radially_symmetric_univ_of_semilinear_pde`.

## Formalization Notes

None in this module.
-/

public section

noncomputable section

namespace Papers.arxiv_2409_10834

open Filter InnerProductSpace Laplacian Metric Set
open scoped ContDiff RealInnerProductSpace Topology

section Helpers

variable {n : ℕ}

private def coordPrefix (x₀ x : EuclideanSpace ℝ (Fin n)) (k : ℕ) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun j : Fin n ↦ if j.1 < k then x₀ j else x j

private lemma coordPrefix_zero (x₀ x : EuclideanSpace ℝ (Fin n)) :
    coordPrefix x₀ x 0 = x := by
  ext j
  simp [coordPrefix]

private lemma coordPrefix_all (x₀ x : EuclideanSpace ℝ (Fin n)) :
    coordPrefix x₀ x n = x₀ := by
  ext j
  simp [coordPrefix]

private lemma coordPrefix_step_eq {x₀ x : EuclideanSpace ℝ (Fin n)} {k : ℕ} (hk : k < n) :
    coordPrefix x₀ x (k + 1) =
      coordPrefix x₀ x k + (x₀ ⟨k, hk⟩ - x ⟨k, hk⟩) • EuclideanSpace.single ⟨k, hk⟩ (1 : ℝ) := by
  ext j
  simp only [coordPrefix, PiLp.add_apply, PiLp.toLp_apply, PiLp.smul_apply,
    PiLp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
  by_cases hj : j.1 = k
  · have hjeq : j = ⟨k, hk⟩ := Fin.ext hj
    subst hjeq
    simp
  · have hne : j ≠ ⟨k, hk⟩ := fun h ↦ hj (congrArg Fin.val h)
    have hlt_iff : j.1 < k + 1 ↔ j.1 < k := by omega
    simp [hne, hlt_iff]

private lemma inner_single_one {n : ℕ} (y : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    ⟪y, EuclideanSpace.single i (1 : ℝ)⟫ = y i := by
  rw [EuclideanSpace.inner_single_right]
  simp

/-- Coordinatewise monotonicity relative to $x_0$ implies $u(x) \le u(x_0)$ for every
$x \in \mathbb{R}^n$. -/
private lemma le_at_coord_center_of_fderiv_sign {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : Differentiable ℝ u) (x₀ : EuclideanSpace ℝ (Fin n))
    (hpos : ∀ (i : Fin n) (y : EuclideanSpace ℝ (Fin n)),
      y i < x₀ i → 0 ≤ fderiv ℝ u y (EuclideanSpace.single i 1))
    (hneg : ∀ (i : Fin n) (y : EuclideanSpace ℝ (Fin n)),
      x₀ i < y i → fderiv ℝ u y (EuclideanSpace.single i 1) ≤ 0)
    (x : EuclideanSpace ℝ (Fin n)) :
    u x ≤ u x₀ := by
  suffices hstep : ∀ k ≤ n, u x ≤ u (coordPrefix x₀ x k) by
    simpa only [coordPrefix_all] using hstep n le_rfl
  intro k hk
  induction k with
  | zero => simp [coordPrefix_zero]
  | succ k ih =>
    have hkn : k < n := Nat.lt_of_succ_le hk
    let i : Fin n := ⟨k, hkn⟩
    let z : EuclideanSpace ℝ (Fin n) := coordPrefix x₀ x k
    have hzi : z i = x i := by simp [z, coordPrefix, i]
    let γ : ℝ → EuclideanSpace ℝ (Fin n) :=
      fun t ↦ z + (t - x i) • EuclideanSpace.single i (1 : ℝ)
    have hγ_coord : ∀ t : ℝ, γ t i = t := fun t ↦ by simp [γ, hzi]
    have hγ_deriv : ∀ t : ℝ,
        HasDerivAt (u ∘ γ) (fderiv ℝ u (γ t) (EuclideanSpace.single i 1)) t := fun t ↦ by
      have hlin : HasDerivAt γ (EuclideanSpace.single i (1 : ℝ)) t := by
        have hsub : HasDerivAt (fun s : ℝ ↦ s - x i) 1 t := (hasDerivAt_id' t).sub_const (x i)
        convert (hsub.smul_const (EuclideanSpace.single i (1 : ℝ))).const_add z using 1
        simp
      exact (hu (γ t)).hasFDerivAt.comp_hasDerivAt t hlin
    have hcomp_le : u (γ (x i)) ≤ u (γ (x₀ i)) := by
      rcases le_total (x i) (x₀ i) with hle | hge
      · have hmono : MonotoneOn (u ∘ γ) (Icc (x i) (x₀ i)) :=
          monotoneOn_of_deriv_nonneg (convex_Icc _ _)
            (fun t _ ↦ (hγ_deriv t).continuousAt.continuousWithinAt)
            (fun t _ ↦ (hγ_deriv t).differentiableAt.differentiableWithinAt)
            fun t ht ↦ by
              rw [interior_Icc] at ht
              rw [(hγ_deriv t).deriv]
              exact hpos i (γ t) (by rw [hγ_coord]; exact ht.2)
        exact hmono (left_mem_Icc.mpr hle) (right_mem_Icc.mpr hle) hle
      · have hanti : AntitoneOn (u ∘ γ) (Icc (x₀ i) (x i)) :=
          antitoneOn_of_deriv_nonpos (convex_Icc _ _)
            (fun t _ ↦ (hγ_deriv t).continuousAt.continuousWithinAt)
            (fun t _ ↦ (hγ_deriv t).differentiableAt.differentiableWithinAt)
            fun t ht ↦ by
              rw [interior_Icc] at ht
              rw [(hγ_deriv t).deriv]
              exact hneg i (γ t) (by rw [hγ_coord]; exact ht.1)
        exact hanti (left_mem_Icc.mpr hge) (right_mem_Icc.mpr hge) hge
    have hγ_start : γ (x i) = z := by simp [γ]
    have hγ_end : γ (x₀ i) = coordPrefix x₀ x (k + 1) := (coordPrefix_step_eq hkn).symm
    exact (ih (Nat.le_of_succ_le hk)).trans (by rwa [hγ_start, hγ_end] at hcomp_le)

/-- Density on the unit sphere $S^{n-1}$ of unit vectors with all coordinates nonzero: if two
continuous functions on $S^{n-1}$ agree at every $\nu \in S^{n-1}$ satisfying $\forall i, \nu_i \ne
0$, then they agree everywhere on $S^{n-1}$. -/
private lemma eq_on_unitSphere_of_forall_coord_ne_zero
    {g₁ g₂ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ}
    (hg₁ : Continuous g₁) (hg₂ : Continuous g₂)
    (heq : ∀ ν : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      (∀ i : Fin n, ν.1 i ≠ 0) → g₁ ν = g₂ ν) :
    ∀ ν : sphere (0 : EuclideanSpace ℝ (Fin n)) 1, g₁ ν = g₂ ν := by
  intro ν
  have hν_norm : ‖ν.1‖ = 1 := mem_sphere_zero_iff_norm.mp ν.2
  let w : ℝ → EuclideanSpace ℝ (Fin n) :=
    fun δ ↦ WithLp.toLp 2 fun i : Fin n ↦ if ν.1 i = 0 then δ else ν.1 i
  have hw_ge : ∀ δ : ℝ, 1 ≤ ‖w δ‖ := fun δ ↦ by
    have hsq : 1 ≤ ‖w δ‖ ^ 2 := by
      calc (1 : ℝ) = ‖ν.1‖ ^ 2 := by rw [hν_norm, one_pow]
        _ = ∑ i : Fin n, ‖ν.1 i‖ ^ 2 := EuclideanSpace.norm_sq_eq ν.1
        _ ≤ ∑ i : Fin n, ‖w δ i‖ ^ 2 := Finset.sum_le_sum fun i _ ↦ by
            simp only [w]
            split_ifs with hi
            · rw [hi, norm_zero, zero_pow two_ne_zero]
              exact sq_nonneg _
            · exact le_rfl
        _ = ‖w δ‖ ^ 2 := (EuclideanSpace.norm_sq_eq (w δ)).symm
    nlinarith [norm_nonneg (w δ)]
  let ν' : ℝ → sphere (0 : EuclideanSpace ℝ (Fin n)) 1 := fun δ ↦
    ⟨‖w δ‖⁻¹ • w δ, mem_sphere_zero_iff_norm.mpr <| by
      have hw0 : 0 < ‖w δ‖ := lt_of_lt_of_le zero_lt_one (hw_ge δ)
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hw0.le), inv_mul_cancel₀ hw0.ne']⟩
  have hw_cont : Continuous w := by
    have hpi : Continuous (fun δ : ℝ ↦ fun i : Fin n ↦ if ν.1 i = 0 then δ else ν.1 i) :=
      continuous_pi fun i ↦ by
        split_ifs
        · exact continuous_id
        · exact continuous_const
    exact (EuclideanSpace.equiv (Fin n) ℝ).symm.continuous.comp hpi
  have hw0 : w 0 = ν.1 := by
    ext i
    simp only [w]
    split_ifs with hi
    · exact hi.symm
    · rfl
  have hν'_cont : Continuous ν' := by
    refine Continuous.subtype_mk ?_ _
    exact (hw_cont.norm.inv₀ fun δ ↦ (lt_of_lt_of_le zero_lt_one (hw_ge δ)).ne').smul hw_cont
  have hν'0 : ν' 0 = ν := by
    ext1
    change ‖w 0‖⁻¹ • w 0 = ν.1
    rw [hw0, hν_norm, inv_one, one_smul]
  have h_ev : (g₁ ∘ ν') =ᶠ[𝓝[>] (0 : ℝ)] (g₂ ∘ ν') := by
    filter_upwards [self_mem_nhdsWithin] with δ hδ
    have hδ_pos : 0 < δ := hδ
    refine heq (ν' δ) fun i ↦ ?_
    have hw_pos : 0 < ‖w δ‖ := lt_of_lt_of_le zero_lt_one (hw_ge δ)
    change ‖w δ‖⁻¹ * (if ν.1 i = 0 then δ else ν.1 i) ≠ 0
    refine mul_ne_zero (inv_ne_zero hw_pos.ne') ?_
    split_ifs with hi
    · exact hδ_pos.ne'
    · exact hi
  have ht₁ : Tendsto (g₁ ∘ ν') (𝓝[>] (0 : ℝ)) (𝓝 (g₁ ν)) := by
    rw [← hν'0]
    exact (hg₁.comp hν'_cont).continuousWithinAt
  have ht₂ : Tendsto (g₂ ∘ ν') (𝓝[>] (0 : ℝ)) (𝓝 (g₂ ν)) := by
    rw [← hν'0]
    exact (hg₂.comp hν'_cont).continuousWithinAt
  exact tendsto_nhds_unique (ht₁.congr' h_ev) ht₂

end Helpers

section MainTheorems

variable {n : ℕ}

/-- Whole-space radial symmetry under strict moving-plane monotonicity: if $u \in C^2(\mathbb{R}^n)$
satisfies $\partial_\nu u > 0$ on $\Sigma_{\lambda_\nu}^\nu$, $\partial_\nu u < 0$ on
$\widetilde{\Sigma}_{\lambda_\nu}^\nu$, and $u(x) = u(x^\ast)$ on $\Sigma_{\lambda_\nu}^\nu$ for
every unit vector $\nu \in S^{n-1}$, then $u$ is radially symmetric about some point
$x_0 \in \mathbb{R}^n$. -/
theorem radially_symmetric_univ {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : ContDiff ℝ 2 u)
    (hmp : ∀ ν ∈ sphere (0 : EuclideanSpace ℝ (Fin n)) 1, ∃ l : ℝ,
      (∀ x ∈ movingCap ν l univ, 0 < fderiv ℝ u x ν) ∧
      (∀ x ∈ reflectedCap ν l univ, fderiv ℝ u x ν < 0) ∧
      IsPlaneSymmetricFunOn ν l univ u) :
    ∃ x₀ : EuclideanSpace ℝ (Fin n), IsRadiallySymmetric x₀ u := by
  have hudiff : Differentiable ℝ u := hu.differentiable (by norm_num)
  let e : Fin n → EuclideanSpace ℝ (Fin n) := fun i ↦ EuclideanSpace.single i 1
  have he_norm : ∀ i : Fin n, ‖e i‖ = 1 := fun i ↦ by simp [e]
  choose l_coord hl_coord using fun i : Fin n ↦ hmp (e i) (mem_sphere_zero_iff_norm.mpr (he_norm i))
  let x₀ : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 l_coord
  have hmax : ∀ x : EuclideanSpace ℝ (Fin n), u x ≤ u x₀ :=
    le_at_coord_center_of_fderiv_sign hudiff x₀
      (fun i y hy ↦ ((hl_coord i).1 y (mem_movingCap_iff.mpr
        ⟨mem_univ y, by rwa [inner_single_one]⟩)).le)
      (fun i y hy ↦ ((hl_coord i).2.1 y
        ((mem_reflectedCap_univ_iff (he_norm i)).mpr (by rwa [inner_single_one]))).le)
  have hfderiv_zero : fderiv ℝ u x₀ = 0 :=
    IsLocalMax.fderiv_eq_zero (Eventually.of_forall hmax)
  refine ⟨x₀, isRadiallySymmetric_of_forall_unit_plane fun ν hν ↦ ?_⟩
  obtain ⟨l, hpos, hneg, hsym⟩ := hmp ν hν
  have hν_norm : ‖ν‖ = 1 := mem_sphere_zero_iff_norm.mp hν
  have hl_eq : l = ⟪x₀, ν⟫ := by
    rcases lt_trichotomy ⟪x₀, ν⟫ l with hlt | heq | hgt
    · exfalso
      have h1 := hpos x₀ (mem_movingCap_iff.mpr ⟨mem_univ x₀, hlt⟩)
      rw [hfderiv_zero, zero_apply] at h1
      exact lt_irrefl 0 h1
    · exact heq.symm
    · exfalso
      have h1 := hneg x₀ ((mem_reflectedCap_univ_iff hν_norm).mpr hgt)
      rw [hfderiv_zero, zero_apply] at h1
      exact lt_irrefl 0 h1
  rwa [← hl_eq]

/-- Whole-space radial symmetry for positive $C^2$ solutions of $\Delta u + f(u) = 0$ under weak
moving-plane monotonicity and continuous hyperplane offsets $g : S^{n-1} \to \mathbb{R}$. -/
theorem radially_symmetric_univ_of_semilinear_pde {f : ℝ → ℝ}
    {u : EuclideanSpace ℝ (Fin n) → ℝ}
    {g : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ}
    (hf : ∀ s > 0, 0 < f s)
    (hu : ContDiff ℝ 2 u)
    (hpde : ∀ x : EuclideanSpace ℝ (Fin n), Δ u x + f (u x) = 0)
    (hupos : ∀ x : EuclideanSpace ℝ (Fin n), 0 < u x)
    (hpos : ∀ ν : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      ∀ x ∈ movingCap ν.1 (g ν) univ, 0 ≤ fderiv ℝ u x ν.1)
    (hneg : ∀ ν : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      ∀ x ∈ reflectedCap ν.1 (g ν) univ, fderiv ℝ u x ν.1 ≤ 0)
    (hsym : ∀ ν : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      IsPlaneSymmetricFunOn ν.1 (g ν) univ u)
    (hg : Continuous g) :
    ∃ x₀ : EuclideanSpace ℝ (Fin n), IsRadiallySymmetric x₀ u := by
  have hudiff : Differentiable ℝ u := hu.differentiable (by norm_num)
  let eSph : Fin n → sphere (0 : EuclideanSpace ℝ (Fin n)) 1 := fun i ↦
    ⟨EuclideanSpace.single i 1, mem_sphere_zero_iff_norm.mpr (by simp)⟩
  let x₀ : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun i : Fin n ↦ g (eSph i)
  have he_pos : ∀ (i : Fin n) (y : EuclideanSpace ℝ (Fin n)),
      y i < x₀ i → 0 ≤ fderiv ℝ u y (EuclideanSpace.single i 1) := fun i y hy ↦
    hpos (eSph i) y (mem_movingCap_iff.mpr ⟨mem_univ y, by
      change ⟪y, EuclideanSpace.single i 1⟫ < g (eSph i)
      rwa [inner_single_one]⟩)
  have he_neg : ∀ (i : Fin n) (y : EuclideanSpace ℝ (Fin n)),
      x₀ i < y i → fderiv ℝ u y (EuclideanSpace.single i 1) ≤ 0 := fun i y hy ↦
    hneg (eSph i) y ((mem_reflectedCap_univ_iff (by simp)).mpr (by
      change g (eSph i) < ⟪y, EuclideanSpace.single i 1⟫
      rwa [inner_single_one]))
  have hmax : ∀ x : EuclideanSpace ℝ (Fin n), u x ≤ u x₀ :=
    le_at_coord_center_of_fderiv_sign hudiff x₀ he_pos he_neg
  have hg_nz : ∀ ν : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      (∀ i : Fin n, ν.1 i ≠ 0) → g ν = ⟪x₀, ν.1⟫ := by
    intro ν hnz
    by_contra hne
    have hν_norm : ‖ν.1‖ = 1 := mem_sphere_zero_iff_norm.mp ν.2
    let μ : ℝ := g ν - ⟪x₀, ν.1⟫
    have hμ : μ ≠ 0 := sub_ne_zero.mpr hne
    let a : EuclideanSpace ℝ (Fin n) := μ • ν.1
    have ha_nz : ∀ i : Fin n, a i ≠ 0 := fun i ↦ mul_ne_zero hμ (hnz i)
    let P₀ : EuclideanSpace ℝ (Fin n) := x₀ + a
    -- Step 1: Along the segment `s ↦ x₀ + s • a`, `u` is nondecreasing, so `u P₀ = u x₀`.
    have huP₀ : u P₀ = u x₀ := by
      let σ : ℝ → EuclideanSpace ℝ (Fin n) := fun s ↦ x₀ + s • a
      have hσ_deriv : ∀ s : ℝ, HasDerivAt (u ∘ σ) (μ * fderiv ℝ u (σ s) ν.1) s := fun s ↦ by
        have hlin : HasDerivAt σ a s := by
          convert ((hasDerivAt_id' s).smul_const a).const_add x₀ using 1
          simp
        have hc := (hudiff (σ s)).hasFDerivAt.comp_hasDerivAt s hlin
        refine hc.congr_deriv ?_
        simp [a, map_smul, smul_eq_mul]
      have hmono : MonotoneOn (u ∘ σ) (Icc 0 1) :=
        monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
          (fun s _ ↦ (hσ_deriv s).continuousAt.continuousWithinAt)
          (fun s _ ↦ (hσ_deriv s).differentiableAt.differentiableWithinAt)
          fun s hs ↦ by
            rw [interior_Icc] at hs
            rw [(hσ_deriv s).deriv]
            have hin : ⟪σ s, ν.1⟫ = ⟪x₀, ν.1⟫ + s * μ := by
              simp only [σ, a, smul_smul, inner_add_left, real_inner_smul_left,
                real_inner_self_eq_norm_sq, hν_norm, one_pow, mul_one]
            rcases lt_or_gt_of_ne hμ with hμ_neg | hμ_pos
            · have hgt : g ν < ⟪σ s, ν.1⟫ := by
                rw [hin]
                have : s * μ > μ := by nlinarith [hs.1, hs.2]
                dsimp only [μ] at this ⊢
                linarith
              exact mul_nonneg_of_nonpos_of_nonpos hμ_neg.le
                (hneg ν (σ s) ((mem_reflectedCap_univ_iff hν_norm).mpr hgt))
            · have hlt : ⟪σ s, ν.1⟫ < g ν := by
                rw [hin]
                have : s * μ < μ := by nlinarith [hs.1, hs.2]
                dsimp only [μ] at this ⊢
                linarith
              exact mul_nonneg hμ_pos.le (hpos ν (σ s) (mem_movingCap_iff.mpr ⟨mem_univ _, hlt⟩))
      have hge : u x₀ ≤ u P₀ := by
        have h01 := hmono (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) zero_le_one
        simpa [σ, P₀] using h01
      exact le_antisymm (hmax P₀) hge
    -- Step 2: Every point in the coordinate box between `x₀` and `P₀` has `u y = u x₀`.
    have hbox_eq : ∀ y : EuclideanSpace ℝ (Fin n),
        (∀ i : Fin n, (y i - x₀ i) / a i ∈ Icc (0 : ℝ) 1) → u y = u x₀ := by
      intro y hy_box
      have hstep_box : ∀ k ≤ n, u (coordPrefix P₀ y k) ≤ u y := by
        intro k hk
        induction k with
        | zero => simp [coordPrefix_zero]
        | succ k ih =>
          have hkn : k < n := Nat.lt_of_succ_le hk
          let i : Fin n := ⟨k, hkn⟩
          let z : EuclideanSpace ℝ (Fin n) := coordPrefix P₀ y k
          have hzi : z i = y i := by simp [z, coordPrefix, i]
          let ti : ℝ := (y i - x₀ i) / a i
          have hti : ti ∈ Icc (0 : ℝ) 1 := hy_box i
          have hyi_eq : y i = x₀ i + ti * a i := by
            dsimp only [ti]
            rw [div_mul_cancel₀ _ (ha_nz i), add_sub_cancel]
          let τ : ℝ → EuclideanSpace ℝ (Fin n) :=
            fun s ↦ z + ((s - ti) * a i) • EuclideanSpace.single i (1 : ℝ)
          have hτ_coord : ∀ s : ℝ, τ s i = x₀ i + s * a i := fun s ↦ by
            simp only [τ, PiLp.add_apply, PiLp.smul_apply, PiLp.single_apply,
              ↓reduceIte, smul_eq_mul, mul_one, hzi, hyi_eq]
            ring
          have hτ_deriv : ∀ s : ℝ,
              HasDerivAt (u ∘ τ) (a i * fderiv ℝ u (τ s) (EuclideanSpace.single i 1)) s :=
            fun s ↦ by
              have hlin : HasDerivAt τ (a i • EuclideanSpace.single i (1 : ℝ)) s := by
                have h1 : HasDerivAt (fun r : ℝ ↦ (r - ti) * a i) (a i) s := by
                  convert ((hasDerivAt_id' s).sub_const ti).mul_const (a i) using 1
                  ring
                simpa only [zero_add] using
                  (h1.smul_const (EuclideanSpace.single i (1 : ℝ))).const_add z
              have hc := (hudiff (τ s)).hasFDerivAt.comp_hasDerivAt s hlin
              refine hc.congr_deriv ?_
              simp [map_smul, smul_eq_mul]
          have hanti : AntitoneOn (u ∘ τ) (Icc ti 1) :=
            antitoneOn_of_deriv_nonpos (convex_Icc ti 1)
              (fun s _ ↦ (hτ_deriv s).continuousAt.continuousWithinAt)
              (fun s _ ↦ (hτ_deriv s).differentiableAt.differentiableWithinAt)
              fun s hs ↦ by
                rw [interior_Icc] at hs
                rw [(hτ_deriv s).deriv]
                have hs_pos : 0 < s := lt_of_le_of_lt hti.1 hs.1
                rcases lt_or_gt_of_ne (ha_nz i) with hai_neg | hai_pos
                · have hlt : τ s i < x₀ i := by
                    rw [hτ_coord]
                    nlinarith
                  exact mul_nonpos_of_nonpos_of_nonneg hai_neg.le (he_pos i (τ s) hlt)
                · have hgt : x₀ i < τ s i := by
                    rw [hτ_coord]
                    nlinarith
                  exact mul_nonpos_of_nonneg_of_nonpos hai_pos.le (he_neg i (τ s) hgt)
          have hle_step : u (τ 1) ≤ u (τ ti) :=
            hanti (left_mem_Icc.mpr hti.2) (right_mem_Icc.mpr hti.2) hti.2
          have hτ_start : τ ti = z := by simp [τ]
          have hτ_end : τ 1 = coordPrefix P₀ y (k + 1) := by
            rw [coordPrefix_step_eq hkn]
            dsimp only [τ, z]
            congr 2
            change (1 - ti) * a i = P₀ i - y i
            rw [show P₀ i = x₀ i + a i from rfl, hyi_eq]
            ring
          rw [hτ_start, hτ_end] at hle_step
          exact hle_step.trans (ih (Nat.le_of_succ_le hk))
      have hge : u x₀ ≤ u y := by
        have hn_step := hstep_box n le_rfl
        rwa [coordPrefix_all, huP₀] at hn_step
      exact le_antisymm (hmax y) hge
    -- Step 3: On the nonempty open interior of the box around `x₀ + 2⁻¹ • a`, `Δ u = 0`,
    -- contradicting `Δ u + f(u) = 0` with `f(u) > 0`.
    let U : Set (EuclideanSpace ℝ (Fin n)) :=
      ⋂ i ∈ (Finset.univ : Finset (Fin n)),
        (fun y : EuclideanSpace ℝ (Fin n) ↦ (y i - x₀ i) / a i) ⁻¹' Ioo 0 1
    have hU_open : IsOpen U :=
      isOpen_biInter_finset fun i _ ↦ isOpen_Ioo.preimage <|
        (((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).continuous.sub
          continuous_const).div_const (a i))
    let m : EuclideanSpace ℝ (Fin n) := x₀ + (2 : ℝ)⁻¹ • a
    have hmU : m ∈ U := by
      rw [mem_iInter₂]
      intro i _
      simp only [mem_preimage, m, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        add_sub_cancel_left, mul_div_cancel_right₀ _ (ha_nz i), mem_Ioo]
      norm_num
    have hu_const : u =ᶠ[𝓝 m] fun _ ↦ u x₀ := by
      filter_upwards [hU_open.mem_nhds hmU] with y hy
      refine hbox_eq y fun i ↦ ?_
      have hyi : (y i - x₀ i) / a i ∈ Ioo (0 : ℝ) 1 := (mem_iInter₂.mp hy) i (Finset.mem_univ i)
      exact ⟨hyi.1.le, hyi.2.le⟩
    have hlap0 : Δ u m = 0 := by
      rw [(laplacian_congr_nhds hu_const).eq_of_nhds, laplacian_const, Pi.zero_apply]
    have hfm0 : f (u m) = 0 := by linarith [hpde m]
    exact (hf (u m) (hupos m)).ne' hfm0
  have hg_all : ∀ ν : sphere (0 : EuclideanSpace ℝ (Fin n)) 1, g ν = ⟪x₀, ν.1⟫ :=
    eq_on_unitSphere_of_forall_coord_ne_zero hg
      ((innerSL ℝ x₀).continuous.comp continuous_subtype_val) hg_nz
  refine ⟨x₀, isRadiallySymmetric_of_forall_unit_plane fun ν hν ↦ ?_⟩
  have hspec := hsym ⟨ν, hν⟩
  rwa [hg_all ⟨ν, hν⟩] at hspec

end MainTheorems

end Papers.arxiv_2409_10834
