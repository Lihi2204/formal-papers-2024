module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matias Raja, "Covering $B_X$ by finitely
   many convex sets", arXiv:2406.17373, https://arxiv.org/abs/2406.17373. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Matias Raja,
"Covering $B_X$ by finitely many convex sets", arXiv:2406.17373,
https://arxiv.org/abs/2406.17373. Original paper copyright (c) 2025 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See Papers/arxiv_2406_17373/README.md.
-/

public import PaperLib.Analysis.BanachLocalTheory.SphericalConcentration
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2406_17373.Defs

import PaperLib.Analysis.BanachLocalTheory.Dvoretzky
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.Topology.MetricSpace.HausdorffDistance
import TauCeti.Analysis.Normed.Lp.Basic

/-!
# Arbitrarily High-Dimensional Balls and the Asymptotic Inradius

Formalization of Section 3 of Matias Raja, *Covering $B_X$ by finitely many convex sets*,
`arXiv:2406.17373` (`main.tex`, lines 145–248).

Using Milman's spherical Lipschitz concentration theorem and quantitative finite-dimensional
Dvoretzky embeddings, we prove that finite closed coverings of high-dimensional Euclidean and
normed spheres admit arbitrarily high-dimensional subspaces whose unit sphere lies inside an
$\varepsilon$-neighborhood of a single piece of the cover. From this we deduce that in any real
normed space of sufficiently large (in particular, infinite) dimension, every finite covering of
$B_X$ by closed convex sets has a piece containing an $n$-dimensional ball of radius $r < 1$. We
then introduce the asymptotic inradius $\rho(A)$, prove its normalization, monotonicity, positive
homogeneity, and conservation under finite closed convex decompositions, and analyze the positive
unit-ball cone in $\ell_1(\mathbb{N})$ demonstrating failure of subadditivity under Minkowski
addition. All results are proved under standard Lean axioms.

## Main declarations

- **Spherical Lipschitz concentration and finite sphere coverings** (`Papers.arxiv_2406_17373`):
  - `milman_spherical_concentration`, `exists_subspace_dim_ge_milman_spherical_concentration`,
    `erratumLemma31_fin_one_counterexample`.
  - `exists_dim_euclidean_sphere_two_cover`, `exists_dim_euclidean_sphere_fin_cover`.
  - `exists_dim_normed_sphere_fin_cover`,
    `exists_dim_containsDimBall_of_closedBall_subset_iUnion`.
- **Asymptotic inradius and finite convex decompositions**:
  - `asymptoticInradius`, `asymptoticInradius_def`, `asymptoticInradius_nonneg`,
    `asymptoticInradius_bddAbove_of_isBounded`, `le_asymptoticInradius`,
    `containsDimBall_of_lt_asymptoticInradius`, `asymptoticInradius_neg`,
    `asymptoticInradius_vadd`.
  - `asymptoticInradius_closedBall_one`, `asymptoticInradius_mono`, `asymptoticInradius_smul`,
    `exists_asymptoticInradius_le_of_subset_iUnion`,
    `asymptoticInradius_le_sup'_of_subset_iUnion`,
    `asymptoticInradius_le_ciSup_of_subset_iUnion`,
    `exists_asymptoticInradius_eq_of_eq_iUnion`.
- **Failure of subadditivity in $\ell_1(\mathbb{N})$**:
  - `lpOnePosBall`, `lpOnePosBall_def`, `mem_lpOnePosBall_iff`, `convex_lpOnePosBall`,
    `isClosed_lpOnePosBall`, `isBounded_lpOnePosBall`.
  - `asymptoticInradius_lpOnePosBall`, `asymptoticInradius_neg_lpOnePosBall`,
    `closedBall_subset_lpOnePosBall_add_neg`, `one_le_asymptoticInradius_lpOnePosBall_add_neg`,
    `erratumExample38_not_subset_closedBall`.

## Source correspondence

- Section 3, Lemma 3.1 (`\label{lema_BL}`, `main.tex`, lines 149–154):
  `milman_spherical_concentration`, `exists_subspace_dim_ge_milman_spherical_concentration`.
- Section 3, Lemma 3.2 (`\label{lema_1}`, lines 161–175):
  `exists_dim_euclidean_sphere_two_cover`.
- Section 3, Lemma 3.3 (`\label{lema_2}`, lines 179–193):
  `exists_dim_euclidean_sphere_fin_cover`.
- Section 3, Theorem 3.4 (`\label{main_teo}`, lines 196–205):
  `exists_dim_normed_sphere_fin_cover`.
- Section 3, Corollary 3.5 (`\label{main_coro}`, lines 209–211):
  `exists_dim_containsDimBall_of_closedBall_subset_iUnion`.
- Section 3, Proposition 3.6 (`\label{rules}`, lines 215–233):
  `asymptoticInradius`, `asymptoticInradius_closedBall_one`, `asymptoticInradius_mono`,
  `asymptoticInradius_smul`, `exists_asymptoticInradius_le_of_subset_iUnion`,
  `asymptoticInradius_le_sup'_of_subset_iUnion`, `asymptoticInradius_le_ciSup_of_subset_iUnion`.
- Section 3, Corollary 3.7 (lines 237–239): `exists_asymptoticInradius_eq_of_eq_iUnion`.
- Section 3, Example 3.8 (lines 243–247): `lpOnePosBall`, `asymptoticInradius_lpOnePosBall`,
  `asymptoticInradius_neg_lpOnePosBall`, `closedBall_subset_lpOnePosBall_add_neg`,
  `one_le_asymptoticInradius_lpOnePosBall_add_neg`.

## Formalization Notes

- In Lemma 3.1 (`\label{lema_BL}`, `main.tex`, lines 149–154), ambient dimension $N \ge 2$ is
  omitted. For $N = 1$, $\mathbb{S}^0 = \{-1, 1\}$ is disconnected, any positive constant $C > 0$
  forces $n \ge 1$ (hence $n = 1$ and $F = \mathbb{R}^1$), and $f(x) = \tau x_0$ admits no
  concentration within $\varepsilon < \tau / 2$, as proved in
  `erratumLemma31_fin_one_counterexample`.
- In Example 3.8 (`main.tex`, line 246), the positive unit-ball cone
  $A = \{x \in B_{\ell_1} : x_n \ge 0\}$ is stated to satisfy $A + (-A) = B_{\ell_1}$. In fact
  $B_{\ell_1} \subsetneq A + (-A)$: while $B_{\ell_1} \subseteq A + (-A)$ holds (yielding
  $\rho(A + (-A)) \ge 1$ and establishing failure of subadditivity), the vector
  $e_0 - e_1 \in A + (-A)$ has $\ell_1$-norm $2 > 1$, as witnessed by
  `erratumExample38_not_subset_closedBall`.
-/

public section

open scoped Pointwise ENNReal NNReal

namespace Papers.arxiv_2406_17373

universe u

/-! ### Milman's spherical Lipschitz concentration and $N = 1$ obstruction -/

/-- For $N \ge 2$, $\tau > 0$, $0 < \varepsilon < \tau / 2$, and every real-valued function $f$
that is $\tau$-Lipschitz on the Euclidean unit sphere $\mathbb{S}^{N-1}$, any target dimension $n$
with $n \le C N \varepsilon^2 / (|\log(\varepsilon / \tau)| \tau^2)$ is realized by an
$n$-dimensional subspace $F \le \mathbb{R}^N$ and a level $\lambda_0 \in \mathbb{R}$ satisfying
$\lambda_0 - \varepsilon \le f(x) \le \lambda_0 + \varepsilon$ on $F \cap \mathbb{S}^{N-1}$. -/
theorem milman_spherical_concentration {N : ℕ} (hN : 2 ≤ N)
    {f : EuclideanSpace ℝ (Fin N) → ℝ} {τ : ℝ≥0} (hτ : 0 < τ)
    (hf : LipschitzOnWith τ f (Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1))
    {ε : ℝ} (hε₀ : 0 < ε) (hετ : ε < (τ : ℝ) / 2) {n : ℕ}
    (hn : (n : ℝ) ≤ EuclideanSpace.milmanSphereSpectrumConst * (N : ℝ) * ε ^ 2 /
      (|Real.log (ε / (τ : ℝ))| * (τ : ℝ) ^ 2)) :
    ∃ (F : Submodule ℝ (EuclideanSpace ℝ (Fin N))) (c₀ : ℝ),
      Module.finrank ℝ F = n ∧
        ∀ x ∈ (F : Set (EuclideanSpace ℝ (Fin N))) ∩
          Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1,
            c₀ - ε ≤ f x ∧ f x ≤ c₀ + ε := by
  obtain ⟨F, c₀, hF_dim, hF_conc⟩ :=
    EuclideanSpace.exists_subspace_abs_sub_le_of_lipschitzOn_sphere hN hτ hf hε₀ hετ hn
  refine ⟨F, c₀, hF_dim, fun x hx ↦ ?_⟩
  have habs := hF_conc x hx.1 hx.2
  rw [abs_sub_le_iff] at habs
  exact ⟨by linarith [habs.2], by linarith [habs.1]⟩

/-- Intrinsic-sphere existential-dimension form of Milman's spherical concentration: for $N \ge 2$,
$\tau > 0$, $0 < \varepsilon < \tau / 2$, and every $\tau$-Lipschitz map
$f : \mathbb{S}^{N-1} \to \mathbb{R}$, there exist $n \ge 1$ satisfying
$n \ge (C / 2) N \varepsilon^2 / (|\log(\varepsilon / \tau)| \tau^2)$, an $n$-dimensional subspace
$F \le \mathbb{R}^N$, and $c_0 \in \mathbb{R}$ with
$c_0 - \varepsilon \le f(x) \le c_0 + \varepsilon$ for all $x \in \mathbb{S}^{N-1}$
lying in $F$. -/
theorem exists_subspace_dim_ge_milman_spherical_concentration {N : ℕ} (hN : 2 ≤ N)
    {f : Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1 → ℝ} {τ : ℝ≥0} (hτ : 0 < τ)
    (hf : LipschitzWith τ f) {ε : ℝ} (hε₀ : 0 < ε) (hετ : ε < (τ : ℝ) / 2) :
    ∃ (n : ℕ) (F : Submodule ℝ (EuclideanSpace ℝ (Fin N))) (c₀ : ℝ),
      1 ≤ n ∧
        (EuclideanSpace.milmanSphereSpectrumConst / 2) * (N : ℝ) * ε ^ 2 /
          (|Real.log (ε / (τ : ℝ))| * (τ : ℝ) ^ 2) ≤ (n : ℝ) ∧
        Module.finrank ℝ F = n ∧
        ∀ x : Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1,
          x.1 ∈ F → c₀ - ε ≤ f x ∧ f x ≤ c₀ + ε := by
  classical
  set B : ℝ := EuclideanSpace.milmanSphereSpectrumConst * (N : ℝ) * ε ^ 2 /
    (|Real.log (ε / (τ : ℝ))| * (τ : ℝ) ^ 2)
  rcases lt_or_ge B 1 with hB_lt | hB_ge
  · let s := Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1
    let f₀ : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦ if hx : x ∈ s then f ⟨x, hx⟩ else 0
    have hf₀_lip : LipschitzOnWith τ f₀ s :=
      LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ by
        simp only [f₀, hx, hy, ↓reduceDIte]
        exact hf.dist_le_mul ⟨x, hx⟩ ⟨y, hy⟩
    obtain ⟨F, c₀, hF_dim, hF_eq⟩ :=
      EuclideanSpace.exists_subspace_finrank_one_eq_of_continuousOn_sphere hN hf₀_lip.continuousOn
    have hhalf_le :
        (EuclideanSpace.milmanSphereSpectrumConst / 2) * (N : ℝ) * ε ^ 2 /
          (|Real.log (ε / (τ : ℝ))| * (τ : ℝ) ^ 2) ≤ ((1 : ℕ) : ℝ) := by
      have heq : (EuclideanSpace.milmanSphereSpectrumConst / 2) * (N : ℝ) * ε ^ 2 /
          (|Real.log (ε / (τ : ℝ))| * (τ : ℝ) ^ 2) = B / 2 := by dsimp [B]; ring
      norm_num
      linarith
    refine ⟨1, F, c₀, le_rfl, hhalf_le, hF_dim, fun x hxF ↦ ?_⟩
    have hfx : f₀ x.1 = f x := by simp [f₀, show x.1 ∈ s from x.2]
    have heq := hF_eq x.1 hxF x.2
    rw [hfx] at heq
    exact ⟨by linarith, by linarith⟩
  · let n : ℕ := ⌊B⌋₊
    have hn_le : (n : ℝ) ≤ B := Nat.floor_le (by linarith)
    have hlt_succ : B < (n : ℝ) + 1 := Nat.lt_floor_add_one B
    have hn_ge_one : 1 ≤ n := (Nat.one_le_floor_iff B).mpr hB_ge
    have hhalf_le :
        (EuclideanSpace.milmanSphereSpectrumConst / 2) * (N : ℝ) * ε ^ 2 /
          (|Real.log (ε / (τ : ℝ))| * (τ : ℝ) ^ 2) ≤ (n : ℝ) := by
      have heq : (EuclideanSpace.milmanSphereSpectrumConst / 2) * (N : ℝ) * ε ^ 2 /
          (|Real.log (ε / (τ : ℝ))| * (τ : ℝ) ^ 2) = B / 2 := by dsimp [B]; ring
      have hn_cast : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_ge_one
      linarith
    obtain ⟨F, c₀, hF_dim, hF_conc⟩ :=
      EuclideanSpace.exists_subspace_abs_sub_le_of_lipschitz_sphere hN hτ hf hε₀ hετ hn_le
    refine ⟨n, F, c₀, hn_ge_one, hhalf_le, hF_dim, fun x hxF ↦ ?_⟩
    have habs := abs_sub_le_iff.mp (hF_conc x hxF)
    exact ⟨by linarith [habs.2], by linarith [habs.1]⟩

/-- In ambient dimension $N = 1$, for every positive constant $C > 0$, every $\tau > 0$, and every
$0 < \varepsilon < \tau / 2$, there exists a $\tau$-Lipschitz function on $\mathbb{S}^0 \subset
\mathbb{R}^1$ admitting no subspace $F \le \mathbb{R}^1$ of dimension
$n \ge C \cdot 1 \cdot \varepsilon^2 / (|\log(\varepsilon / \tau)| \tau^2)$ on whose unit sphere
$f$ is concentrated in an interval $[c_0 - \varepsilon, c_0 + \varepsilon]$. -/
theorem erratumLemma31_fin_one_counterexample {C : ℝ} (hC : 0 < C) {τ : ℝ≥0} (hτ : 0 < τ)
    {ε : ℝ} (hε₀ : 0 < ε) (hετ : ε < (τ : ℝ) / 2) :
    ∃ f : EuclideanSpace ℝ (Fin 1) → ℝ,
      LipschitzOnWith τ f (Metric.sphere (0 : EuclideanSpace ℝ (Fin 1)) 1) ∧
        ¬ ∃ (n : ℕ) (F : Submodule ℝ (EuclideanSpace ℝ (Fin 1))) (c₀ : ℝ),
          C * (1 : ℝ) * ε ^ 2 / (|Real.log (ε / (τ : ℝ))| * (τ : ℝ) ^ 2) ≤ (n : ℝ) ∧
            Module.finrank ℝ F = n ∧
            ∀ x ∈ (F : Set (EuclideanSpace ℝ (Fin 1))) ∩
              Metric.sphere (0 : EuclideanSpace ℝ (Fin 1)) 1,
                c₀ - ε ≤ f x ∧ f x ≤ c₀ + ε := by
  have hτ_pos : (0 : ℝ) < τ := NNReal.coe_pos.mpr hτ
  obtain ⟨f, hf_lip, hf_not⟩ :=
    EuclideanSpace.exists_lipschitzOn_sphere_fin_one_not_concentrated (τ := τ) (ε := ε)
      (by linarith)
  refine ⟨f, hf_lip, ?_⟩
  rintro ⟨n, F, c₀, hn_low, hF_dim, hF_conc⟩
  have hlog_neg : Real.log (ε / (τ : ℝ)) < 0 := by
    refine Real.log_neg (div_pos hε₀ hτ_pos) ?_
    rw [div_lt_one hτ_pos]
    linarith
  have habs_pos : 0 < |Real.log (ε / (τ : ℝ))| := abs_pos.mpr hlog_neg.ne
  have hpos_low : 0 < C * (1 : ℝ) * ε ^ 2 / (|Real.log (ε / (τ : ℝ))| * (τ : ℝ) ^ 2) := by
    positivity
  have hn_pos : (0 : ℝ) < (n : ℝ) := hpos_low.trans_le hn_low
  have hn_ge_one : 1 ≤ n := by
    have : 0 < n := Nat.cast_pos.mp hn_pos
    omega
  have hn_le_one : n ≤ 1 := by
    have hle := Submodule.finrank_le F
    rw [hF_dim, finrank_euclideanSpace_fin] at hle
    exact hle
  have hn_eq_one : n = 1 := le_antisymm hn_le_one hn_ge_one
  refine hf_not ⟨F, c₀, hF_dim.trans hn_eq_one, fun x hxF hxS ↦ ?_⟩
  have hbounds := hF_conc x ⟨hxF, hxS⟩
  exact abs_sub_le_iff.mpr ⟨by linarith [hbounds.2], by linarith [hbounds.1]⟩

/-! ### Private geometric and topological helpers -/

private lemma exists_submodule_finrank_eq_of_le_rank' {M : Type u} [AddCommGroup M] [Module ℝ M]
    {n : ℕ} (hn : (n : Cardinal.{u}) ≤ Module.rank ℝ M) :
    ∃ Z : Submodule ℝ M, FiniteDimensional ℝ Z ∧ Module.finrank ℝ Z = n := by
  obtain ⟨f, hf⟩ := Module.le_rank_iff_exists_linearMap.mp hn
  let e : (Fin n → ℝ) ≃ₗ[ℝ] LinearMap.range f := LinearEquiv.ofInjective f hf
  refine ⟨LinearMap.range f, Module.Finite.equiv e, ?_⟩
  simpa using e.symm.finrank_eq

private lemma self_subset_add_smul_closedBall {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] (S : Set E) (ε : ℝ) :
    S ⊆ S + ε • Metric.closedBall (0 : E) 1 := by
  intro x hx
  refine ⟨x, hx, 0, ⟨0, Metric.mem_closedBall_self zero_le_one, smul_zero ε⟩, add_zero x⟩

private lemma smul_closedBall_mono {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {δ ε : ℝ} (hδ : 0 ≤ δ) (hδε : δ ≤ ε) :
    δ • Metric.closedBall (0 : E) 1 ⊆ ε • Metric.closedBall (0 : E) 1 := by
  rcases eq_or_lt_of_le (hδ.trans hδε) with hε0 | hε_pos
  · have hδ0 : δ = 0 := le_antisymm (hδε.trans hε0.symm.le) hδ
    rw [hδ0, ← hε0]
  · rintro _ ⟨b, hb, rfl⟩
    have hb_norm : ‖b‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hb
    refine ⟨(δ / ε) • b, ?_, ?_⟩
    · rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (div_nonneg hδ hε_pos.le)]
      calc (δ / ε) * ‖b‖ ≤ (δ / ε) * 1 :=
            mul_le_mul_of_nonneg_left hb_norm (div_nonneg hδ hε_pos.le)
        _ = δ / ε := mul_one _
        _ ≤ 1 := (div_le_one hε_pos).mpr hδε
    · dsimp only
      rw [smul_smul, mul_div_cancel₀ _ hε_pos.ne']

private lemma isClosed_add_of_isClosed_of_isCompact {E : Type*} [NormedAddCommGroup E]
    {S K : Set E} (hS : IsClosed S) (hK : IsCompact K) : IsClosed (S + K) := by
  refine IsSeqClosed.isClosed fun u x hu hux ↦ ?_
  choose s hs c hc hsc using fun m ↦ Set.mem_add.mp (hu m)
  obtain ⟨c₀, hc₀K, φ, hφ_mono, hc_lim⟩ := hK.tendsto_subseq hc
  have hu_sub : Filter.Tendsto (u ∘ φ) Filter.atTop (nhds x) :=
    hux.comp hφ_mono.tendsto_atTop
  have hs_eq : (fun m ↦ s (φ m)) = fun m ↦ u (φ m) - c (φ m) := by
    ext m
    exact eq_sub_of_add_eq (hsc (φ m))
  have hs_lim : Filter.Tendsto (fun m ↦ s (φ m)) Filter.atTop (nhds (x - c₀)) := by
    rw [hs_eq]
    exact hu_sub.sub hc_lim
  have hx_sub_mem : x - c₀ ∈ S :=
    hS.mem_of_tendsto hs_lim (Filter.Eventually.of_forall fun m ↦ hs (φ m))
  exact ⟨x - c₀, hx_sub_mem, c₀, hc₀K, sub_add_cancel x c₀⟩

private lemma norm_mul_norm_inv_smul_sub_le' {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x y : E} (hx : x ≠ 0) (hy : y ≠ 0) :
    ‖x‖ * ‖‖x‖⁻¹ • x - ‖y‖⁻¹ • y‖ ≤ 2 * ‖x - y‖ := by
  have hxn : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hyn : 0 < ‖y‖ := norm_pos_iff.mpr hy
  have hx_eq : ‖x‖ • (‖x‖⁻¹ • x) = x := by simp [smul_smul, mul_inv_cancel₀ hxn.ne']
  have hy_eq : ‖y‖ • (‖y‖⁻¹ • y) = y := by simp [smul_smul, mul_inv_cancel₀ hyn.ne']
  have hv_norm : ‖‖y‖⁻¹ • y‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hyn), inv_mul_cancel₀ hyn.ne']
  have hdecomp : ‖x‖ • (‖x‖⁻¹ • x - ‖y‖⁻¹ • y) =
      (x - y) + (‖y‖ - ‖x‖) • (‖y‖⁻¹ • y) := by
    rw [smul_sub, hx_eq, sub_smul, hy_eq]
    abel
  calc ‖x‖ * ‖‖x‖⁻¹ • x - ‖y‖⁻¹ • y‖
      = ‖‖x‖ • (‖x‖⁻¹ • x - ‖y‖⁻¹ • y)‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hxn]
    _ = ‖(x - y) + (‖y‖ - ‖x‖) • (‖y‖⁻¹ • y)‖ := by rw [hdecomp]
    _ ≤ ‖x - y‖ + ‖(‖y‖ - ‖x‖) • (‖y‖⁻¹ • y)‖ := norm_add_le _ _
    _ = ‖x - y‖ + |‖x‖ - ‖y‖| := by
        rw [norm_smul, Real.norm_eq_abs, hv_norm, mul_one, abs_sub_comm]
    _ ≤ ‖x - y‖ + ‖x - y‖ := add_le_add_right (abs_norm_sub_norm_le x y) _
    _ = 2 * ‖x - y‖ := by ring

/-! ### Finite closed coverings of Euclidean spheres -/

/-- For every $n \in \mathbb{N}$ and $\varepsilon \in (0, 1/2)$, there exists $N_0 \in \mathbb{N}$
such that for all $N \ge N_0$ and every covering of $\mathbb{S}^{N-1}$ by two closed sets
$A_1, A_2 \subseteq \mathbb{R}^N$, some $n$-dimensional subspace $F \le \mathbb{R}^N$ satisfies
$F \cap \mathbb{S}^{N-1} \subseteq A_1 + \varepsilon B_{\mathbb{R}^N}$ or
$F \cap \mathbb{S}^{N-1} \subseteq A_2 + \varepsilon B_{\mathbb{R}^N}$. -/
theorem exists_dim_euclidean_sphere_two_cover (n : ℕ) {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1 / 2) :
    ∃ N₀ : ℕ, ∀ (N : ℕ), N₀ ≤ N →
      ∀ (A₁ A₂ : Set (EuclideanSpace ℝ (Fin N))),
        IsClosed A₁ → IsClosed A₂ →
        Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1 ⊆ A₁ ∪ A₂ →
        ∃ F : Submodule ℝ (EuclideanSpace ℝ (Fin N)),
          Module.finrank ℝ F = n ∧
            ((F : Set (EuclideanSpace ℝ (Fin N))) ∩
                Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1 ⊆
                A₁ + ε • Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) 1 ∨
              (F : Set (EuclideanSpace ℝ (Fin N))) ∩
                Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1 ⊆
                A₂ + ε • Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) 1) := by
  let η : ℝ := ε / 3
  have hη₀ : 0 < η := by dsimp [η]; positivity
  have hη_lt_half : η < 1 / 2 := by dsimp [η]; linarith
  have hlog_neg : Real.log η < 0 := Real.log_neg hη₀ (by linarith)
  have habs_log_pos : 0 < |Real.log η| := abs_pos.mpr hlog_neg.ne
  have hC_pos : 0 < EuclideanSpace.milmanSphereSpectrumConst :=
    EuclideanSpace.milmanSphereSpectrumConst_pos
  let D : ℝ := EuclideanSpace.milmanSphereSpectrumConst * η ^ 2 / |Real.log η|
  have hD_pos : 0 < D := by dsimp [D]; positivity
  let N₀ : ℕ := max 2 (max n ⌈(n : ℝ) / D⌉₊)
  refine ⟨N₀, fun N hN A₁ A₂ _ _ hcov ↦ ?_⟩
  have hN2 : 2 ≤ N := (le_max_left _ _).trans hN
  have hnN : n ≤ N := (le_max_left _ _).trans ((le_max_right _ _).trans hN)
  have hceilN : ⌈(n : ℝ) / D⌉₊ ≤ N := (le_max_right _ _).trans ((le_max_right _ _).trans hN)
  rcases A₁.eq_empty_or_nonempty with rfl | hA₁_ne
  · have hrank : (n : Cardinal) ≤ Module.rank ℝ (EuclideanSpace ℝ (Fin N)) := by
      rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
      exact Nat.cast_le.mpr hnN
    obtain ⟨F, _, hF_dim⟩ := exists_submodule_finrank_eq_of_le_rank' hrank
    refine ⟨F, hF_dim, Or.inr fun x hx ↦ ?_⟩
    have hxA₂ : x ∈ A₂ := by
      rcases hcov hx.2 with hx1 | hx2
      · exact False.elim hx1
      · exact hx2
    exact self_subset_add_smul_closedBall A₂ ε hxA₂
  · have hn_bound :
        (n : ℝ) ≤ EuclideanSpace.milmanSphereSpectrumConst * (N : ℝ) * η ^ 2 /
          (|Real.log (η / ((1 : ℝ≥0) : ℝ))| * ((1 : ℝ≥0) : ℝ) ^ 2) := by
      have hdiv_le : (n : ℝ) / D ≤ (N : ℝ) :=
        (Nat.le_ceil _).trans (Nat.cast_le.mpr hceilN)
      have hmul : (n : ℝ) ≤ (N : ℝ) * D := (div_le_iff₀ hD_pos).mp hdiv_le
      simp only [NNReal.coe_one, div_one, one_pow, mul_one]
      calc (n : ℝ) ≤ (N : ℝ) * D := hmul
        _ = EuclideanSpace.milmanSphereSpectrumConst * (N : ℝ) * η ^ 2 / |Real.log η| := by
            dsimp [D]; ring
    have hf_lip : LipschitzOnWith 1 (fun x : EuclideanSpace ℝ (Fin N) ↦ Metric.infDist x A₁)
        (Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1) :=
      (Metric.lipschitz_infDist_pt A₁).lipschitzOnWith
    obtain ⟨F, c₀, hF_dim, hF_conc⟩ :=
      milman_spherical_concentration hN2 one_pos hf_lip hη₀ (by simpa using hη_lt_half) hn_bound
    rcases le_or_gt c₀ η with hc_le | hc_gt
    · refine ⟨F, hF_dim, Or.inl fun x hx ↦ ?_⟩
      have hdist_le : Metric.infDist x A₁ ≤ 2 * η := by linarith [(hF_conc x hx).2]
      have hdist_lt : Metric.infDist x A₁ < ε := by dsimp [η] at hdist_le; linarith
      obtain ⟨a, haA₁, hxa⟩ := (Metric.infDist_lt_iff hA₁_ne).mp hdist_lt
      refine ⟨a, haA₁, x - a, ⟨ε⁻¹ • (x - a), ?_, ?_⟩, add_sub_cancel a x⟩
      · rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
          abs_of_pos (inv_pos.mpr hε₀), ← dist_eq_norm]
        exact (inv_mul_le_one₀ hε₀).mpr hxa.le
      · dsimp only; rw [smul_smul, mul_inv_cancel₀ hε₀.ne', one_smul]
    · refine ⟨F, hF_dim, Or.inr fun x hx ↦ ?_⟩
      have hdist_pos : 0 < Metric.infDist x A₁ := by linarith [(hF_conc x hx).1]
      have hx_not_A₁ : x ∉ A₁ :=
        fun hxA₁ ↦ hdist_pos.ne' (Metric.infDist_zero_of_mem hxA₁)
      rcases hcov hx.2 with hx1 | hx2
      · exact (hx_not_A₁ hx1).elim
      · exact self_subset_add_smul_closedBall A₂ ε hx2

/-- For every $n, k \in \mathbb{N}$ and $\varepsilon \in (0, 1/2)$, there exists
$N_0 \in \mathbb{N}$ such that for all $N \ge N_0$ and every covering of $\mathbb{S}^{N-1}$ by
closed sets $(A_i)_{i < k}$ in $\mathbb{R}^N$, there exist an $n$-dimensional subspace
$F \le \mathbb{R}^N$ and an index $i \in \mathrm{Fin}\,k$ satisfying
$F \cap \mathbb{S}^{N-1} \subseteq A_i + \varepsilon B_{\mathbb{R}^N}$. -/
theorem exists_dim_euclidean_sphere_fin_cover (n : ℕ) :
    ∀ (k : ℕ) {ε : ℝ}, 0 < ε → ε < 1 / 2 →
      ∃ N₀ : ℕ, ∀ (N : ℕ), N₀ ≤ N →
        ∀ (A : Fin k → Set (EuclideanSpace ℝ (Fin N))),
          (∀ i : Fin k, IsClosed (A i)) →
          Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1 ⊆ ⋃ i : Fin k, A i →
          ∃ (F : Submodule ℝ (EuclideanSpace ℝ (Fin N))) (i : Fin k),
            Module.finrank ℝ F = n ∧
              (F : Set (EuclideanSpace ℝ (Fin N))) ∩
                Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1 ⊆
                A i + ε • Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) 1
  | 0, ε, _, _ => by
    refine ⟨1, fun N hN A _ hcov ↦ ?_⟩
    let e₀ : EuclideanSpace ℝ (Fin N) := EuclideanSpace.single ⟨0, by omega⟩ 1
    have he₀ : e₀ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1 := by simp [e₀]
    have hmem := hcov he₀
    simp at hmem
  | 1, ε, _, _ => by
    refine ⟨n, fun N hN A _ hcov ↦ ?_⟩
    have hrank : (n : Cardinal) ≤ Module.rank ℝ (EuclideanSpace ℝ (Fin N)) := by
      rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
      exact Nat.cast_le.mpr hN
    obtain ⟨F, _, hF_dim⟩ := exists_submodule_finrank_eq_of_le_rank' hrank
    refine ⟨F, 0, hF_dim, fun x hx ↦ ?_⟩
    rcases Set.mem_iUnion.mp (hcov hx.2) with ⟨i, hxi⟩
    rw [Subsingleton.elim i 0] at hxi
    exact self_subset_add_smul_closedBall (A 0) ε hxi
  | k + 2, ε, hε₀, hε₁ => by
    have hε2_pos : 0 < ε / 2 := half_pos hε₀
    have hε2_lt : ε / 2 < 1 / 2 := by linarith
    obtain ⟨M, hM⟩ := exists_dim_euclidean_sphere_fin_cover n (k + 1) hε2_pos hε2_lt
    let M' : ℕ := max M n
    obtain ⟨N₀, hN₀⟩ := exists_dim_euclidean_sphere_two_cover M' hε2_pos hε2_lt
    refine ⟨N₀, fun N hN A hA_closed hcov ↦ ?_⟩
    let A₂ : Set (EuclideanSpace ℝ (Fin N)) := ⋃ j : Fin (k + 1), A j.succ
    have hA₂_closed : IsClosed A₂ := isClosed_iUnion_of_finite fun j ↦ hA_closed j.succ
    have hcov2 : Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1 ⊆ A 0 ∪ A₂ := by
      intro x hx
      rcases Set.mem_iUnion.mp (hcov hx) with ⟨i, hxi⟩
      refine Fin.cases ?_ (fun j ↦ ?_) i hxi
      · exact Or.inl
      · intro hxj
        exact Or.inr (Set.mem_iUnion.mpr ⟨j, hxj⟩)
    obtain ⟨E, hE_dim, hE_sub⟩ := hN₀ N hN (A 0) A₂ (hA_closed 0) hA₂_closed hcov2
    rcases hE_sub with hE₁ | hE₂
    · have hrankE : (n : Cardinal) ≤ Module.rank ℝ E := by
        rw [← Module.finrank_eq_rank, hE_dim]
        exact Nat.cast_le.mpr (le_max_right M n)
      obtain ⟨Z, _, hZ_dim⟩ := exists_submodule_finrank_eq_of_le_rank' hrankE
      let eZ : Z ≃ₗ[ℝ] Z.map E.subtype := Z.equivMapOfInjective E.subtype E.injective_subtype
      refine ⟨Z.map E.subtype, 0, by rw [← eZ.finrank_eq, hZ_dim], fun x hx ↦ ?_⟩
      have hxE : x ∈ (E : Set (EuclideanSpace ℝ (Fin N))) ∩
          Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1 :=
        ⟨Submodule.map_subtype_le E Z hx.1, hx.2⟩
      have hx_thick := hE₁ hxE
      exact Set.add_subset_add_left (smul_closedBall_mono hε2_pos.le (half_le_self hε₀.le)) hx_thick
    · let bE : OrthonormalBasis (Fin M') ℝ E :=
        (stdOrthonormalBasis ℝ E).reindex (finCongr hE_dim)
      let J : EuclideanSpace ℝ (Fin M') →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin N) :=
        E.subtypeₗᵢ.comp bE.repr.symm.toLinearIsometry
      let K_ball : Set (EuclideanSpace ℝ (Fin N)) :=
        (ε / 2) • Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) 1
      have hK_compact : IsCompact K_ball :=
        (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin N)) 1).image (continuous_const_smul _)
      let B : Fin (k + 1) → Set (EuclideanSpace ℝ (Fin M')) :=
        fun j ↦ J ⁻¹' (A j.succ + K_ball)
      have hB_closed : ∀ j : Fin (k + 1), IsClosed (B j) := fun j ↦
        (isClosed_add_of_isClosed_of_isCompact (hA_closed j.succ) hK_compact).preimage J.continuous
      have hB_cov : Metric.sphere (0 : EuclideanSpace ℝ (Fin M')) 1 ⊆ ⋃ j : Fin (k + 1), B j := by
        intro u hu
        have hJu_mem : J u ∈ (E : Set (EuclideanSpace ℝ (Fin N))) ∩
            Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1 := by
          refine ⟨(bE.repr.symm u).2, ?_⟩
          rw [mem_sphere_zero_iff_norm, J.norm_map]
          exact mem_sphere_zero_iff_norm.mp hu
        rcases hE₂ hJu_mem with ⟨y, hy, z, hz, hyz⟩
        rcases Set.mem_iUnion.mp hy with ⟨j, hyj⟩
        exact Set.mem_iUnion.mpr ⟨j, ⟨y, hyj, z, hz, hyz⟩⟩
      obtain ⟨G, j, hG_dim, hG_sub⟩ := hM M' (le_max_left M n) B hB_closed hB_cov
      let F : Submodule ℝ (EuclideanSpace ℝ (Fin N)) := G.map J.toLinearMap
      let eG : G ≃ₗ[ℝ] F := G.equivMapOfInjective J.toLinearMap J.injective
      refine ⟨F, j.succ, by rw [← eG.finrank_eq, hG_dim], fun x hx ↦ ?_⟩
      rcases hx.1 with ⟨u, huG, rfl⟩
      have hu_sphere : u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin M')) 1 := by
        rw [mem_sphere_zero_iff_norm, ← J.norm_map]
        exact mem_sphere_zero_iff_norm.mp hx.2
      rcases hG_sub ⟨huG, hu_sphere⟩ with ⟨b, hbB, _, ⟨v, hv_ball, rfl⟩, rfl⟩
      rcases hbB with ⟨a, haA, _, ⟨w, hw_ball, rfl⟩, hJb⟩
      have hv_norm : ‖v‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hv_ball
      have hw_norm : ‖w‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hw_ball
      let z : EuclideanSpace ℝ (Fin N) := (1 / 2 : ℝ) • w + (1 / 2 : ℝ) • J v
      have hz_ball : z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) 1 := by
        rw [Metric.mem_closedBall, dist_zero_right]
        calc ‖(1 / 2 : ℝ) • w + (1 / 2 : ℝ) • J v‖
            ≤ ‖(1 / 2 : ℝ) • w‖ + ‖(1 / 2 : ℝ) • J v‖ := norm_add_le _ _
          _ = (1 / 2 : ℝ) * ‖w‖ + (1 / 2 : ℝ) * ‖v‖ := by
              rw [norm_smul, norm_smul, J.norm_map, Real.norm_eq_abs, abs_of_pos (by norm_num)]
          _ ≤ (1 / 2 : ℝ) * 1 + (1 / 2 : ℝ) * 1 := by gcongr
          _ = 1 := by norm_num
      refine ⟨a, haA, ε • z, ⟨z, hz_ball, rfl⟩, ?_⟩
      change a + ε • ((1 / 2 : ℝ) • w + (1 / 2 : ℝ) • J v) = J (b + (ε / 2) • v)
      have hmap : J (b + (ε / 2) • v) = J b + (ε / 2) • J v := by
        rw [map_add, map_smul]
      rw [hmap, ← hJb, smul_add, smul_smul, smul_smul]
      have hhalf_mul : ε * (1 / 2 : ℝ) = ε / 2 := by ring
      rw [hhalf_mul, add_assoc]

/-! ### High-dimensional spheres and balls in general real normed spaces -/

/-- For every $n, k \in \mathbb{N}$ and $\varepsilon \in (0, 1/2)$, there exists
$\mathcal{N} \in \mathbb{N}$ such that in every real normed space $X$ of dimension at least
$\mathcal{N}$ and every covering of the unit sphere $S_X$ by closed sets $(A_i)_{i < k}$, there
exist an $n$-dimensional subspace $F \le X$ and an index $i \in \mathrm{Fin}\,k$ satisfying
$F \cap S_X \subseteq A_i + \varepsilon B_X$. -/
theorem exists_dim_normed_sphere_fin_cover (n k : ℕ) {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1 / 2) :
    ∃ 𝒩 : ℕ, ∀ (X : Type u) [NormedAddCommGroup X] [NormedSpace ℝ X],
      (𝒩 : Cardinal.{u}) ≤ Module.rank ℝ X →
      ∀ (A : Fin k → Set X),
        (∀ i : Fin k, IsClosed (A i)) →
        Metric.sphere (0 : X) 1 ⊆ ⋃ i : Fin k, A i →
        ∃ (F : Submodule ℝ X) (i : Fin k),
          FiniteDimensional ℝ F ∧ Module.finrank ℝ F = n ∧
            (F : Set X) ∩ Metric.sphere (0 : X) 1 ⊆ A i + ε • Metric.closedBall (0 : X) 1 := by
  have hε4_pos : 0 < ε / 4 := by positivity
  have hε4_lt : ε / 4 < 1 / 2 := by linarith
  obtain ⟨M, hM⟩ := exists_dim_euclidean_sphere_fin_cover n k hε4_pos hε4_lt
  let 𝒩 : ℕ := TauCeti.dvoretzkyDimBound M (1 / 3)
  refine ⟨𝒩, fun X _ _ hX_rank A hA_closed hcov ↦ ?_⟩
  obtain ⟨E₀, hE₀_fin, hE₀_dim⟩ := exists_submodule_finrank_eq_of_le_rank' hX_rank
  let _ : FiniteDimensional ℝ E₀ := hE₀_fin
  obtain ⟨T₀, hT₀⟩ := TauCeti.exists_almost_euclidean_embedding_of_le_finrank (F := E₀) M
    (ε := 1 / 3) (by norm_num) (by rw [hE₀_dim])
  let T : EuclideanSpace ℝ (Fin M) →L[ℝ] X := E₀.subtypeL.comp T₀
  have hT_low : ∀ a : EuclideanSpace ℝ (Fin M), (2 / 3 : ℝ) * ‖a‖ ≤ ‖T a‖ := fun a ↦ by
    have h := (hT₀ a).1
    have hnorm : ‖T a‖ = ‖T₀ a‖ := rfl
    linarith
  have hT_up : ∀ a : EuclideanSpace ℝ (Fin M), ‖T a‖ ≤ (4 / 3 : ℝ) * ‖a‖ := fun a ↦ by
    have h := (hT₀ a).2
    have hnorm : ‖T a‖ = ‖T₀ a‖ := rfl
    linarith
  let S_M : Set (EuclideanSpace ℝ (Fin M)) := Metric.sphere (0 : EuclideanSpace ℝ (Fin M)) 1
  let φ : EuclideanSpace ℝ (Fin M) → X := fun a ↦ ‖T a‖⁻¹ • T a
  have hφ_cont : ContinuousOn φ S_M := by
    refine ContinuousOn.smul ?_ T.continuous.continuousOn
    refine ((continuous_norm.comp T.continuous).continuousOn).inv₀ fun a ha ↦ ?_
    have ha1 : ‖a‖ = 1 := mem_sphere_zero_iff_norm.mp ha
    have hpos : (2 / 3 : ℝ) ≤ ‖T a‖ := by simpa [ha1] using hT_low a
    change ‖T a‖ ≠ 0
    linarith
  let B : Fin k → Set (EuclideanSpace ℝ (Fin M)) := fun i ↦ S_M ∩ φ ⁻¹' A i
  have hB_closed : ∀ i : Fin k, IsClosed (B i) := fun i ↦
    hφ_cont.preimage_isClosed_of_isClosed Metric.isClosed_sphere (hA_closed i)
  have hB_cov : S_M ⊆ ⋃ i : Fin k, B i := by
    intro a ha
    have ha1 : ‖a‖ = 1 := mem_sphere_zero_iff_norm.mp ha
    have hTa_pos : 0 < ‖T a‖ :=
      lt_of_lt_of_le (by norm_num : (0 : ℝ) < 2 / 3) (by simpa [ha1] using hT_low a)
    have hφa_sphere : φ a ∈ Metric.sphere (0 : X) 1 := by
      rw [mem_sphere_zero_iff_norm]
      dsimp [φ]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hTa_pos),
        inv_mul_cancel₀ hTa_pos.ne']
    rcases Set.mem_iUnion.mp (hcov hφa_sphere) with ⟨i, hi⟩
    exact Set.mem_iUnion.mpr ⟨i, ⟨ha, hi⟩⟩
  obtain ⟨G, i, hG_dim, hG_sub⟩ := hM M le_rfl B hB_closed hB_cov
  have hT_inj : Function.Injective T.toLinearMap := fun u v huv ↦ by
    have hle := hT_low (u - v)
    have h0 : T (u - v) = 0 := by simpa [map_sub, sub_eq_zero] using huv
    rw [h0, norm_zero] at hle
    exact sub_eq_zero.mp (norm_le_zero_iff.mp (by linarith [norm_nonneg (u - v)]))
  let F : Submodule ℝ X := G.map T.toLinearMap
  let eG : G ≃ₗ[ℝ] F := G.equivMapOfInjective T.toLinearMap hT_inj
  refine ⟨F, i, Module.Finite.equiv eG, by rw [← eG.finrank_eq, hG_dim], fun x hx ↦ ?_⟩
  rcases hx.1 with ⟨b, hbG, rfl⟩
  have hx_norm : ‖T b‖ = 1 := mem_sphere_zero_iff_norm.mp hx.2
  have hb_ne : b ≠ 0 := fun hb0 ↦ by simp [hb0] at hx_norm
  have hb_pos : 0 < ‖b‖ := norm_pos_iff.mpr hb_ne
  let w : EuclideanSpace ℝ (Fin M) := ‖b‖⁻¹ • b
  have hw_norm : ‖w‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hb_pos), inv_mul_cancel₀ hb_pos.ne']
  have hw_mem : w ∈ (G : Set (EuclideanSpace ℝ (Fin M))) ∩ S_M :=
    ⟨G.smul_mem _ hbG, mem_sphere_zero_iff_norm.mpr hw_norm⟩
  rcases hG_sub hw_mem with ⟨a, ⟨ha_sphere, ha_φ⟩, _, ⟨v, hv_ball, rfl⟩, hwa_eq⟩
  have ha_norm : ‖a‖ = 1 := mem_sphere_zero_iff_norm.mp ha_sphere
  have hv_norm : ‖v‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hv_ball
  have hwa_dist : ‖w - a‖ ≤ ε / 4 := by
    have hsub : w - a = (ε / 4) • v := sub_eq_of_eq_add' hwa_eq.symm
    rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_pos hε4_pos]
    calc (ε / 4) * ‖v‖ ≤ (ε / 4) * 1 := mul_le_mul_of_nonneg_left hv_norm hε4_pos.le
      _ = ε / 4 := mul_one _
  have hTw_ge : (2 / 3 : ℝ) ≤ ‖T w‖ := by simpa [hw_norm] using hT_low w
  have hTa_ge : (2 / 3 : ℝ) ≤ ‖T a‖ := by simpa [ha_norm] using hT_low a
  have hTw_ne : T w ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) hTw_ge)
  have hTa_ne : T a ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) hTa_ge)
  have hTw_unit : ‖T w‖⁻¹ • T w = T b := by
    have hTw_eq : T w = ‖b‖⁻¹ • T b := T.map_smul ‖b‖⁻¹ b
    have hTw_n : ‖T w‖ = ‖b‖⁻¹ := by
      rw [hTw_eq, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hb_pos), hx_norm, mul_one]
    rw [hTw_n, hTw_eq, inv_inv, smul_smul, mul_inv_cancel₀ hb_pos.ne', one_smul]
  have hdiff_le : ‖T b - φ a‖ ≤ ε := by
    have h1 : (2 / 3 : ℝ) * ‖T b - φ a‖ ≤ 2 * ‖T w - T a‖ := by
      calc (2 / 3 : ℝ) * ‖T b - φ a‖
          ≤ ‖T w‖ * ‖T b - φ a‖ := mul_le_mul_of_nonneg_right hTw_ge (norm_nonneg _)
        _ = ‖T w‖ * ‖‖T w‖⁻¹ • T w - ‖T a‖⁻¹ • T a‖ := by rw [hTw_unit]
        _ ≤ 2 * ‖T w - T a‖ := norm_mul_norm_inv_smul_sub_le' hTw_ne hTa_ne
    have h2 : ‖T w - T a‖ ≤ (4 / 3 : ℝ) * (ε / 4) := by
      calc ‖T w - T a‖ = ‖T (w - a)‖ := by rw [map_sub]
        _ ≤ (4 / 3 : ℝ) * ‖w - a‖ := hT_up (w - a)
        _ ≤ (4 / 3 : ℝ) * (ε / 4) := mul_le_mul_of_nonneg_left hwa_dist (by norm_num)
    linarith
  refine ⟨φ a, ha_φ, T b - φ a, ⟨ε⁻¹ • (T b - φ a), ?_, ?_⟩, add_sub_cancel (φ a) (T b)⟩
  · rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hε₀)]
    exact (inv_mul_le_one₀ hε₀).mpr hdiff_le
  · dsimp only
    rw [smul_smul, mul_inv_cancel₀ hε₀.ne', one_smul]

private lemma exists_unit_apply_gt_half_norm {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {f : StrongDual ℝ X} (hf : f ≠ 0) :
    ∃ u : X, ‖u‖ = 1 ∧ (1 / 2 : ℝ) * ‖f‖ < f u := by
  have hf_pos : 0 < ‖f‖ := norm_pos_iff.mpr hf
  have hex : ∃ x : X, ((1 / 2 : ℝ) * ‖f‖) * ‖x‖ < ‖f x‖ := by
    by_contra! hle
    have hbound := ContinuousLinearMap.opNorm_le_bound f (by positivity) hle
    linarith
  obtain ⟨x, hx⟩ := hex
  have hx_ne : x ≠ 0 := by
    rintro rfl
    simp at hx
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx_ne
  let u₀ : X := ‖x‖⁻¹ • x
  have hu₀_norm : ‖u₀‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hx_pos), inv_mul_cancel₀ hx_pos.ne']
  have hfu₀ : (1 / 2 : ℝ) * ‖f‖ < |f u₀| := by
    have heq : |f u₀| = ‖x‖⁻¹ * ‖f x‖ := by
      rw [← Real.norm_eq_abs, map_smul, norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hx_pos)]
    rw [heq, lt_inv_mul_iff₀ hx_pos, mul_comm ‖x‖]
    exact hx
  rcases le_or_gt 0 (f u₀) with hnonneg | hneg
  · exact ⟨u₀, hu₀_norm, by rwa [abs_of_nonneg hnonneg] at hfu₀⟩
  · refine ⟨-u₀, by rw [norm_neg, hu₀_norm], ?_⟩
    rw [map_neg]
    rwa [abs_of_neg hneg] at hfu₀

private lemma le_rank_ker_of_succ_le_rank {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {f : StrongDual ℝ X} {u : X} (hfu : f u ≠ 0) {N : ℕ}
    (hX : ((N + 1 : ℕ) : Cardinal.{u}) ≤ Module.rank ℝ X) :
    (N : Cardinal.{u}) ≤ Module.rank ℝ (LinearMap.ker f.toLinearMap) := by
  let H : Submodule ℝ X := LinearMap.ker f.toLinearMap
  have hsum : Module.rank ℝ (X ⧸ H) + Module.rank ℝ H = Module.rank ℝ X :=
    rank_quotient_add_rank_of_divisionRing H
  have htop_span : (⊤ : Submodule ℝ (X ⧸ H)) ≤
      Submodule.span ℝ ({Submodule.Quotient.mk u} : Set (X ⧸ H)) := by
    intro q _
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective H q
    rw [Submodule.mem_span_singleton]
    refine ⟨f x / f u, ?_⟩
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.eq, LinearMap.mem_ker]
    change f ((f x / f u) • u - x) = 0
    rw [map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ hfu, sub_self]
  have hquot_le_one : Module.rank ℝ (X ⧸ H) ≤ 1 := by
    rw [← rank_top]
    exact (Submodule.rank_mono htop_span).trans ((rank_span_le _).trans (by simp))
  by_contra! hlt
  obtain ⟨m, hm⟩ :=
    Cardinal.lt_aleph0.mp (hlt.trans (Cardinal.natCast_lt_aleph0 (n := N)))
  obtain ⟨q, hq⟩ := Cardinal.lt_aleph0.mp (hquot_le_one.trans_lt (by simp))
  have hm_lt : m < N := Nat.cast_lt.mp (hm ▸ hlt)
  have hq_le : q ≤ 1 := by rw [hq] at hquot_le_one; exact_mod_cast hquot_le_one
  have hle_sum : ((N + 1 : ℕ) : Cardinal.{u}) ≤ ((q + m : ℕ) : Cardinal.{u}) := by
    calc ((N + 1 : ℕ) : Cardinal.{u}) ≤ Module.rank ℝ X := hX
      _ = Module.rank ℝ (X ⧸ H) + Module.rank ℝ H := hsum.symm
      _ = ((q + m : ℕ) : Cardinal.{u}) := by rw [hq, hm, Nat.cast_add]
  have hnat : N + 1 ≤ q + m := Nat.cast_le.mp hle_sum
  omega

private lemma exists_dim_containsDimBall_pos (n : ℕ) :
    ∀ (m : ℕ) {r : ℝ}, 0 < r → r < 1 →
      ∃ 𝒩 : ℕ, ∀ (X : Type u) [NormedAddCommGroup X] [NormedSpace ℝ X],
        (𝒩 : Cardinal.{u}) ≤ Module.rank ℝ X →
        ∀ (A : Fin (m + 1) → Set X),
          (∀ i : Fin (m + 1), Convex ℝ (A i)) →
          (∀ i : Fin (m + 1), IsClosed (A i)) →
          Metric.closedBall (0 : X) 1 ⊆ ⋃ i : Fin (m + 1), A i →
          ∃ i : Fin (m + 1), ContainsDimBall n r (A i)
  | 0, r, hr₀, hr₁ => by
    refine ⟨n, fun X _ _ hX A _ _ hcov ↦ ?_⟩
    refine ⟨0, (containsDimBall_closedBall_one hX hr₀.le hr₁.le).mono ?_⟩
    intro x hx
    rcases Set.mem_iUnion.mp (hcov hx) with ⟨i, hxi⟩
    have hi0 : i = 0 := Fin.ext (by omega)
    rwa [hi0] at hxi
  | m + 1, r, hr₀, hr₁ => by
    let ρ : ℝ := (1 - r) / 4
    have hρ_pos : 0 < ρ := by dsimp [ρ]; linarith
    let s : ℝ := 1 - 2 * ρ
    have hs_eq : s = (1 + r) / 2 := by dsimp [s, ρ]; ring
    have hs_gt_r : r < s := by linarith
    have hs_pos : 0 < s := hr₀.trans hs_gt_r
    let r' : ℝ := r / s
    have hr'₀ : 0 < r' := div_pos hr₀ hs_pos
    have hr'₁ : r' < 1 := (div_lt_one hs_pos).mpr hs_gt_r
    have hr_le_r' : r ≤ r' := by
      dsimp [r']; rw [le_div_iff₀ hs_pos]; nlinarith
    let δ : ℝ := min (1 / 4) (((1 - r) / r) * ρ)
    have hδ₀ : 0 < δ := lt_min (by norm_num) (mul_pos (div_pos (by linarith) hr₀) hρ_pos)
    have hδ₁ : δ < 1 / 2 := (min_le_left _ _).trans_lt (by norm_num)
    obtain ⟨N₁, hN₁⟩ := exists_dim_normed_sphere_fin_cover.{u} n (m + 2) hδ₀ hδ₁
    obtain ⟨N₂, hN₂⟩ := exists_dim_containsDimBall_pos n m hr'₀ hr'₁
    let 𝒩 : ℕ := max N₁ (N₂ + 1)
    refine ⟨𝒩, fun X _ _ hX_rank A hA_conv hA_closed hcov ↦ ?_⟩
    let C : Fin (m + 2) → Set X := fun i ↦ A i ∩ Metric.closedBall (0 : X) 1
    have hC_conv : ∀ i : Fin (m + 2), Convex ℝ (C i) := fun i ↦
      (hA_conv i).inter (convex_closedBall (0 : X) 1)
    have hC_closed : ∀ i : Fin (m + 2), IsClosed (C i) := fun i ↦
      (hA_closed i).inter Metric.isClosed_closedBall
    have hC_cov : Metric.closedBall (0 : X) 1 ⊆ ⋃ i : Fin (m + 2), C i := fun x hx ↦ by
      rcases Set.mem_iUnion.mp (hcov hx) with ⟨i, hxi⟩
      exact Set.mem_iUnion.mpr ⟨i, ⟨hxi, hx⟩⟩
    by_cases hball : ∀ i : Fin (m + 2), Metric.closedBall (0 : X) ρ ⊆ C i
    · have hN₁_rank : (N₁ : Cardinal.{u}) ≤ Module.rank ℝ X :=
        (Nat.cast_le.mpr (le_max_left N₁ (N₂ + 1))).trans hX_rank
      obtain ⟨F, i, hF_fin, hF_dim, hF_sub⟩ :=
        hN₁ X hN₁_rank C hC_closed (Metric.sphere_subset_closedBall.trans hC_cov)
      have h0_mem : (0 : X) ∈ C i := hball i (Metric.mem_closedBall_self hρ_pos.le)
      have hr_mul_mem : ∀ x ∈ C i + δ • Metric.closedBall (0 : X) 1, r • x ∈ C i := by
        rintro _ ⟨a, ha, _, ⟨b, hb, rfl⟩, rfl⟩
        have hb_norm : ‖b‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hb
        have h1r_pos : 0 < 1 - r := sub_pos.mpr hr₁
        let c_b : ℝ := (r / (1 - r)) * δ
        have hcb_pos : 0 < c_b := by dsimp [c_b]; positivity
        have hcb_le_ρ : c_b ≤ ρ := by
          calc (r / (1 - r)) * δ
              ≤ (r / (1 - r)) * (((1 - r) / r) * ρ) :=
                mul_le_mul_of_nonneg_left (min_le_right _ _) (div_nonneg hr₀.le h1r_pos.le)
            _ = ρ := by field_simp [hr₀.ne', h1r_pos.ne']
        have hwb_mem : c_b • b ∈ C i := by
          apply hball i
          rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
            abs_of_pos hcb_pos]
          calc c_b * ‖b‖ ≤ c_b * 1 := mul_le_mul_of_nonneg_left hb_norm hcb_pos.le
            _ ≤ ρ := by linarith
        have hconv_mem := (hC_conv i) ha hwb_mem hr₀.le h1r_pos.le (add_sub_cancel r 1)
        have hcomb : r • a + (1 - r) • (c_b • b) = r • (a + δ • b) := by
          dsimp [c_b]; rw [smul_add, smul_smul, smul_smul]; congr 2; field_simp [h1r_pos.ne']
        rwa [← hcomb]
      refine ⟨i, ?_⟩
      rw [containsDimBall_def]
      refine ⟨0, h0_mem.1, F, hF_fin, hF_dim, fun y hy ↦ ?_⟩
      rw [zero_add]
      rcases mem_subspaceUnitBall_iff.mp hy with ⟨hy_norm, hyF⟩
      rcases eq_or_ne y 0 with rfl | hy_ne
      · simpa using h0_mem.1
      · have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy_ne
        let u : X := ‖y‖⁻¹ • y
        have hu_sphere : u ∈ Metric.sphere (0 : X) 1 := by
          rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs,
            abs_of_pos (inv_pos.mpr hy_pos), inv_mul_cancel₀ hy_pos.ne']
        have hru_mem : r • u ∈ C i := hr_mul_mem u (hF_sub ⟨F.smul_mem _ hyF, hu_sphere⟩)
        have hconv_y := (hC_conv i) h0_mem hru_mem (sub_nonneg.mpr hy_norm) hy_pos.le
          (sub_add_cancel 1 ‖y‖)
        have heq_y : (1 - ‖y‖) • (0 : X) + ‖y‖ • (r • u) = r • y := by
          dsimp [u]; rw [smul_zero, zero_add, smul_smul, smul_smul]; congr 1
          field_simp [hy_pos.ne']
        rw [heq_y] at hconv_y
        exact hconv_y.1
    · push Not at hball
      obtain ⟨j, hj_not_sub⟩ := hball
      obtain ⟨z, hz_ball, hz_not_mem⟩ := Set.not_subset.mp hj_not_sub
      rcases (C j).eq_empty_or_nonempty with hCj_emp | ⟨a₀, ha₀⟩
      · have hN₂_rank : (N₂ : Cardinal.{u}) ≤ Module.rank ℝ X :=
          (Nat.cast_le.mpr (Nat.le_of_succ_le (le_max_right N₁ (N₂ + 1)))).trans hX_rank
        let C' : Fin (m + 1) → Set X := fun l ↦ C (j.succAbove l)
        have hC'_cov : Metric.closedBall (0 : X) 1 ⊆ ⋃ l : Fin (m + 1), C' l := by
          intro x hx
          rcases Set.mem_iUnion.mp (hC_cov hx) with ⟨i, hxi⟩
          have hij : i ≠ j := by rintro rfl; rw [hCj_emp] at hxi; exact hxi
          obtain ⟨l, rfl⟩ := Fin.exists_succAbove_eq hij
          exact Set.mem_iUnion.mpr ⟨l, hxi⟩
        obtain ⟨l, hl⟩ := hN₂ X hN₂_rank C' (fun l ↦ hC_conv _) (fun l ↦ hC_closed _) hC'_cov
        exact ⟨j.succAbove l, (hl.of_radius_le hr₀.le hr_le_r').mono Set.inter_subset_left⟩
      · obtain ⟨f, t, hft_lt, htz⟩ :=
          geometric_hahn_banach_closed_point (hC_conv j) (hC_closed j) hz_not_mem
        have hf_ne : f ≠ 0 := by
          rintro rfl; have h1 := hft_lt a₀ ha₀; simp at h1 htz; linarith
        obtain ⟨u, hu_norm, hfu_gt⟩ := exists_unit_apply_gt_half_norm hf_ne
        have hf_pos : 0 < ‖f‖ := norm_pos_iff.mpr hf_ne
        have hfu_pos : 0 < f u := lt_trans (by positivity) hfu_gt
        let H : Submodule ℝ X := LinearMap.ker f.toLinearMap
        have hN₂_succ : ((N₂ + 1 : ℕ) : Cardinal.{u}) ≤ Module.rank ℝ X :=
          (Nat.cast_le.mpr (le_max_right N₁ (N₂ + 1))).trans hX_rank
        have hH_rank : (N₂ : Cardinal.{u}) ≤ Module.rank ℝ H :=
          le_rank_ker_of_succ_le_rank hfu_pos.ne' hN₂_succ
        let c : X := (2 * ρ) • u
        have hc_norm : ‖c‖ = 2 * ρ := by
          dsimp [c]; rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), hu_norm, mul_one]
        have hz_norm : ‖z‖ ≤ ρ := by simpa [Metric.mem_closedBall, dist_zero_right] using hz_ball
        have hfc_gt_t : t < f c := by
          have hfz_le : f z ≤ ‖f‖ * ρ :=
            (le_abs_self _).trans ((Real.norm_eq_abs _) ▸ (f.le_opNorm z).trans
              (mul_le_mul_of_nonneg_left hz_norm hf_pos.le))
          have hfc_gt : ‖f‖ * ρ < f c := by
            have hfc_eq : f c = (2 * ρ) * f u := by dsimp [c]; rw [map_smul, smul_eq_mul]
            nlinarith
          exact htz.trans (hfz_le.trans_lt hfc_gt)
        let φH : H → X := fun h ↦ c + s • (h : X)
        have hφH_cont : Continuous φH :=
          continuous_const.add (continuous_const.smul continuous_subtype_val)
        let D : Fin (m + 1) → Set H := fun l ↦ φH ⁻¹' C (j.succAbove l)
        have hD_closed : ∀ l : Fin (m + 1), IsClosed (D l) := fun l ↦
          (hC_closed _).preimage hφH_cont
        have hD_conv : ∀ l : Fin (m + 1), Convex ℝ (D l) := by
          intro l h₁ hh₁ h₂ hh₂ a b ha hb hab
          change c + s • (((a • h₁ + b • h₂ : H) : X)) ∈ C (j.succAbove l)
          have hcomb : c + s • (((a • h₁ + b • h₂ : H) : X)) =
              a • (c + s • (h₁ : X)) + b • (c + s • (h₂ : X)) := by
            push_cast
            rw [smul_add, smul_add, smul_add, smul_smul s a, smul_smul s b, mul_comm s a,
              mul_comm s b, ← smul_smul a s, ← smul_smul b s]
            have hc_ab : c = a • c + b • c := by rw [← add_smul, hab, one_smul]
            conv_lhs => rw [hc_ab]
            abel
          rw [hcomb]
          exact (hC_conv _) hh₁ hh₂ ha hb hab
        have hD_cov : Metric.closedBall (0 : H) 1 ⊆ ⋃ l : Fin (m + 1), D l := by
          intro h hh
          have hh_norm : ‖(h : X)‖ ≤ 1 := by
            simpa [Metric.mem_closedBall, dist_zero_right] using hh
          have hφ_ball : φH h ∈ Metric.closedBall (0 : X) 1 := by
            rw [Metric.mem_closedBall, dist_zero_right]
            calc ‖c + s • (h : X)‖
                ≤ ‖c‖ + ‖s • (h : X)‖ := norm_add_le _ _
              _ = 2 * ρ + s * ‖(h : X)‖ := by
                  rw [hc_norm, norm_smul, Real.norm_eq_abs, abs_of_pos hs_pos]
              _ ≤ 2 * ρ + s * 1 := by gcongr
              _ = 1 := by dsimp [s]; ring
          rcases Set.mem_iUnion.mp (hC_cov hφ_ball) with ⟨i, hxi⟩
          have hij : i ≠ j := by
            rintro rfl
            have hfh : f (h : X) = 0 := h.2
            have hfφ : f (φH h) = f c := by
              change f (c + s • (h : X)) = f c
              rw [map_add, f.map_smul s, smul_eq_mul, hfh, mul_zero, add_zero]
            linarith [hft_lt (φH h) hxi]
          obtain ⟨l, rfl⟩ := Fin.exists_succAbove_eq hij
          exact Set.mem_iUnion.mpr ⟨l, hxi⟩
        obtain ⟨l, hlD⟩ := hN₂ H hH_rank D hD_conv hD_closed hD_cov
        rw [containsDimBall_def] at hlD
        obtain ⟨h₀, hh₀, W, hW_fin, hW_dim, hW_sub⟩ := hlD
        let Y : Submodule ℝ X := W.map H.subtype
        let eW : W ≃ₗ[ℝ] Y := W.equivMapOfInjective H.subtype H.injective_subtype
        refine ⟨j.succAbove l, ?_⟩
        rw [containsDimBall_def]
        refine ⟨φH h₀, hh₀.1, Y, Module.Finite.equiv eW,
          by rw [← eW.finrank_eq, hW_dim], fun y hy ↦ ?_⟩
        rcases mem_subspaceUnitBall_iff.mp hy with ⟨hy_norm, ⟨w, hwW, rfl⟩⟩
        have hmem_D : h₀ + r' • w ∈ D l :=
          hW_sub w (mem_subspaceUnitBall_iff.mpr ⟨hy_norm, hwW⟩)
        have heq_φ : φH (h₀ + r' • w) = φH h₀ + r • (w : X) := by
          dsimp [φH, r']
          rw [smul_add, smul_smul, mul_div_cancel₀ _ hs_pos.ne', add_assoc]
        change φH h₀ + r • (w : X) ∈ A (j.succAbove l)
        rw [← heq_φ]
        exact hmem_D.1

/-- For every $n, k \in \mathbb{N}$ and $0 \le r < 1$, there exists $\mathcal{N} \in \mathbb{N}$
such that in every real normed space $X$ of dimension at least $\mathcal{N}$ and every covering of
the closed unit ball $B_X$ by closed convex sets $(A_i)_{i < k}$, at least one piece $A_i$ contains
an $n$-dimensional ball of radius $r$. -/
theorem exists_dim_containsDimBall_of_closedBall_subset_iUnion (n k : ℕ) {r : ℝ}
    (hr₀ : 0 ≤ r) (hr₁ : r < 1) :
    ∃ 𝒩 : ℕ, ∀ (X : Type u) [NormedAddCommGroup X] [NormedSpace ℝ X],
      (𝒩 : Cardinal.{u}) ≤ Module.rank ℝ X →
      ∀ (A : Fin k → Set X),
        (∀ i : Fin k, Convex ℝ (A i)) →
        (∀ i : Fin k, IsClosed (A i)) →
        Metric.closedBall (0 : X) 1 ⊆ ⋃ i : Fin k, A i →
        ∃ i : Fin k, ContainsDimBall n r (A i) := by
  rcases k with _ | m
  · refine ⟨0, fun X _ _ _ A _ _ hcov ↦ ?_⟩
    have h0 := hcov (Metric.mem_closedBall_self zero_le_one)
    simp at h0
  · rcases eq_or_lt_of_le hr₀ with rfl | hr_pos
    · refine ⟨n, fun X _ _ hX A _ _ hcov ↦ ?_⟩
      rcases Set.mem_iUnion.mp (hcov (Metric.mem_closedBall_self zero_le_one)) with ⟨i, hi⟩
      obtain ⟨Y, hY_fin, hY_dim⟩ := exists_submodule_finrank_eq_of_le_rank' hX
      refine ⟨i, ?_⟩
      rw [containsDimBall_def]
      exact ⟨0, hi, Y, hY_fin, hY_dim, fun y _ ↦ by simpa using hi⟩
    · exact exists_dim_containsDimBall_pos n m hr_pos hr₁

/-! ### Asymptotic inradius and conservation under finite convex decompositions -/

section AsymptoticInradiusSeminormed

variable {X : Type u} [SeminormedAddCommGroup X] [NormedSpace ℝ X]

/-- The asymptotic inradius $\rho(A)$ of a subset $A \subseteq X$, defined as the supremum of
positive radii $r > 0$ such that $A$ contains an $n$-dimensional ball of radius $r$ for every
$n \in \mathbb{N}$. -/
noncomputable def asymptoticInradius (A : Set X) : ℝ :=
  sSup {r : ℝ | 0 < r ∧ ∀ n : ℕ, ContainsDimBall n r A}

theorem asymptoticInradius_def (A : Set X) :
    asymptoticInradius A = sSup {r : ℝ | 0 < r ∧ ∀ n : ℕ, ContainsDimBall n r A} := by
  rfl

/-- The asymptotic inradius of any set is nonnegative. -/
theorem asymptoticInradius_nonneg (A : Set X) : 0 ≤ asymptoticInradius A :=
  Real.sSup_nonneg fun _ hr ↦ hr.1.le

/-- Any radius strictly smaller than $\rho(A)$ (and nonnegative) is realized by $n$-dimensional
balls inside $A$ for every $n \in \mathbb{N}$. -/
theorem containsDimBall_of_lt_asymptoticInradius {A : Set X} {r : ℝ} (hr₀ : 0 ≤ r)
    (hr : r < asymptoticInradius A) (n : ℕ) : ContainsDimBall n r A := by
  rw [asymptoticInradius_def] at hr
  set S : Set ℝ := {s : ℝ | 0 < s ∧ ∀ m : ℕ, ContainsDimBall m s A}
  have hS_ne : S.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    rw [hemp, Real.sSup_empty] at hr
    linarith
  obtain ⟨s, hsS, hrs⟩ := exists_lt_of_lt_csSup hS_ne hr
  exact (hsS.2 n).of_radius_le hr₀ hrs.le

@[simp]
theorem asymptoticInradius_neg (A : Set X) :
    asymptoticInradius (-A) = asymptoticInradius A := by
  simp [asymptoticInradius_def]

@[simp]
theorem asymptoticInradius_vadd (v : X) (A : Set X) :
    asymptoticInradius (v +ᵥ A) = asymptoticInradius A := by
  simp [asymptoticInradius_def]

end AsymptoticInradiusSeminormed

section AsymptoticInradiusNormed

variable {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]

private lemma radius_le_of_containsDimBall_one_subset_closedBall {A : Set X} {R r : ℝ}
    (hr : 0 ≤ r) (hsub : A ⊆ Metric.closedBall (0 : X) R) (h : ContainsDimBall 1 r A) :
    r ≤ R := by
  rw [containsDimBall_def] at h
  rcases h with ⟨x, _, Y, _, hY_dim, hY_sub⟩
  have h1 : 1 ≤ Module.finrank ℝ Y := hY_dim.symm.le
  have hY_ne : Y ≠ ⊥ := (Submodule.one_le_finrank_iff (S := Y)).mp h1
  obtain ⟨v, hvY, hv_ne⟩ := (Submodule.ne_bot_iff Y).mp hY_ne
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
  let u : X := ‖v‖⁻¹ • v
  have hu_norm : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hv_pos), inv_mul_cancel₀ hv_pos.ne']
  have hu_mem : u ∈ subspaceUnitBall Y :=
    mem_subspaceUnitBall_iff.mpr ⟨hu_norm.le, Y.smul_mem _ hvY⟩
  have hplus : ‖x + r • u‖ ≤ R := by
    simpa [Metric.mem_closedBall, dist_zero_right] using hsub (hY_sub u hu_mem)
  have hminus : ‖x + r • (-u)‖ ≤ R := by
    simpa [Metric.mem_closedBall, dist_zero_right] using
      hsub (hY_sub (-u) (neg_mem_subspaceUnitBall hu_mem))
  have hdiff : (x + r • u) - (x + r • (-u)) = (2 * r) • u := by
    rw [smul_neg, two_mul, add_smul]
    abel
  have h2r : 2 * r ≤ 2 * R := by
    calc 2 * r = ‖(2 * r) • u‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), hu_norm, mul_one]
      _ = ‖(x + r • u) - (x + r • (-u))‖ := by rw [hdiff]
      _ ≤ ‖x + r • u‖ + ‖x + r • (-u)‖ := norm_sub_le _ _
      _ ≤ 2 * R := by linarith
  linarith

/-- For every metrically bounded subset $A \subseteq X$, the set of radii of arbitrarily
high-dimensional balls contained in $A$ is bounded above. -/
theorem asymptoticInradius_bddAbove_of_isBounded {A : Set X} (hA : Bornology.IsBounded A) :
    BddAbove {r : ℝ | 0 < r ∧ ∀ n : ℕ, ContainsDimBall n r A} := by
  obtain ⟨R, _, hsub⟩ := hA.subset_closedBall_lt 0 (0 : X)
  exact ⟨R, fun r hr ↦ radius_le_of_containsDimBall_one_subset_closedBall hr.1.le hsub (hr.2 1)⟩

/-- If $A \subseteq X$ is bounded, $r \ge 0$, and $A$ contains an $n$-dimensional ball of radius
$r$ for every $n \in \mathbb{N}$, then $r \le \rho(A)$. -/
theorem le_asymptoticInradius {A : Set X} {r : ℝ} (hA : Bornology.IsBounded A) (hr : 0 ≤ r)
    (h : ∀ n : ℕ, ContainsDimBall n r A) : r ≤ asymptoticInradius A := by
  rcases eq_or_lt_of_le hr with rfl | hr_pos
  · exact asymptoticInradius_nonneg A
  · exact le_csSup (asymptoticInradius_bddAbove_of_isBounded hA) ⟨hr_pos, h⟩

/-- In any infinite-dimensional real normed space $X$, the closed unit ball $B_X$ has asymptotic
inradius $\rho(B_X) = 1$. -/
theorem asymptoticInradius_closedBall_one (hX : ¬ FiniteDimensional ℝ X) :
    asymptoticInradius (Metric.closedBall (0 : X) 1) = 1 := by
  apply le_antisymm
  · refine Real.sSup_le (fun r hr ↦ ?_) zero_le_one
    exact le_one_of_containsDimBall_closedBall_one le_rfl hr.1.le (hr.2 1)
  · refine le_asymptoticInradius Metric.isBounded_closedBall zero_le_one fun n ↦ ?_
    have hrank : (n : Cardinal.{u}) ≤ Module.rank ℝ X := by
      refine (Cardinal.natCast_lt_aleph0 (n := n)).le.trans ?_
      rw [← not_lt]
      intro hlt
      obtain ⟨m, hm⟩ := Cardinal.lt_aleph0.mp hlt
      exact hX (Module.finite_of_rank_eq_nat hm)
    exact containsDimBall_closedBall_one hrank zero_le_one le_rfl

/-- Monotonicity of the asymptotic inradius with respect to set inclusion into a bounded set. -/
theorem asymptoticInradius_mono {A B : Set X} (hAB : A ⊆ B) (hB : Bornology.IsBounded B) :
    asymptoticInradius A ≤ asymptoticInradius B := by
  rw [asymptoticInradius_def, asymptoticInradius_def]
  set SA : Set ℝ := {r : ℝ | 0 < r ∧ ∀ n : ℕ, ContainsDimBall n r A}
  rcases SA.eq_empty_or_nonempty with hemp | hne
  · rw [hemp, Real.sSup_empty]
    exact Real.sSup_nonneg fun _ hr ↦ hr.1.le
  · exact csSup_le_csSup (asymptoticInradius_bddAbove_of_isBounded hB) hne
      fun r hr ↦ ⟨hr.1, fun n ↦ (hr.2 n).mono hAB⟩

/-- Nonnegative scalar homogeneity $\rho(c A) = c \, \rho(A)$ of the asymptotic inradius on bounded
sets. -/
theorem asymptoticInradius_smul {c : ℝ} (hc : 0 ≤ c) {A : Set X} (hA : Bornology.IsBounded A) :
    asymptoticInradius (c • A) = c * asymptoticInradius A := by
  rcases eq_or_lt_of_le hc with rfl | hc_pos
  · rw [zero_mul]
    apply le_antisymm _ (asymptoticInradius_nonneg _)
    refine Real.sSup_le (fun r hr ↦ ?_) le_rfl
    have hsub : ((0 : ℝ) • A) ⊆ Metric.closedBall (0 : X) 0 := by rintro _ ⟨a, _, rfl⟩; simp
    linarith [hr.1, radius_le_of_containsDimBall_one_subset_closedBall hr.1.le hsub (hr.2 1)]
  · apply le_antisymm
    · refine Real.sSup_le (fun s hs ↦ ?_)
        (mul_nonneg hc_pos.le (asymptoticInradius_nonneg A))
      have hA_r : ∀ n : ℕ, ContainsDimBall n (c⁻¹ * s) A := fun n ↦ by
        refine (containsDimBall_smul_iff (A := A) hc_pos).mp ?_
        rw [mul_inv_cancel_left₀ hc_pos.ne']
        exact hs.2 n
      have hle := le_asymptoticInradius hA (mul_nonneg (inv_nonneg.mpr hc_pos.le) hs.1.le) hA_r
      calc s = c * (c⁻¹ * s) := (mul_inv_cancel_left₀ hc_pos.ne' s).symm
        _ ≤ c * asymptoticInradius A := mul_le_mul_of_nonneg_left hle hc_pos.le
    · rw [← le_inv_mul_iff₀ hc_pos]
      refine Real.sSup_le (fun r hr ↦ ?_)
        (mul_nonneg (inv_nonneg.mpr hc_pos.le) (asymptoticInradius_nonneg _))
      have hcA : ∀ n : ℕ, ContainsDimBall n (c * r) (c • A) := fun n ↦
        (containsDimBall_smul_iff hc_pos).mpr (hr.2 n)
      have hle := le_asymptoticInradius (hA.smul₀ c) (mul_nonneg hc_pos.le hr.1.le) hcA
      calc r = c⁻¹ * (c * r) := (inv_mul_cancel_left₀ hc_pos.ne' r).symm
        _ ≤ c⁻¹ * asymptoticInradius (c • A) :=
          mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hc_pos.le)

/-- If a subset $A \subseteq X$ is covered by a nonempty finite family $(B_j)_{j < k}$ ($k \ge 1$)
of closed convex bounded sets, then $\rho(A) \le \rho(B_j)$ for some $j \in \mathrm{Fin}\,k$. -/
theorem exists_asymptoticInradius_le_of_subset_iUnion {k : ℕ} (hk : 1 ≤ k) {A : Set X}
    {B : Fin k → Set X} (hB_conv : ∀ j : Fin k, Convex ℝ (B j))
    (hB_closed : ∀ j : Fin k, IsClosed (B j))
    (hB_bdd : ∀ j : Fin k, Bornology.IsBounded (B j))
    (hcov : A ⊆ ⋃ j : Fin k, B j) :
    ∃ j : Fin k, asymptoticInradius A ≤ asymptoticInradius (B j) := by
  have hne : (Finset.univ : Finset (Fin k)).Nonempty :=
    Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hk)
  by_contra! hlt
  let M : ℝ := Finset.univ.sup' hne fun j ↦ asymptoticInradius (B j)
  have hM_lt : M < asymptoticInradius A := (Finset.sup'_lt_iff hne).mpr fun j _ ↦ hlt j
  have hM_nonneg : 0 ≤ M :=
    (asymptoticInradius_nonneg (B ⟨0, hk⟩)).trans
      (Finset.le_sup' (f := fun j ↦ asymptoticInradius (B j)) (Finset.mem_univ ⟨0, hk⟩))
  let r_A : ℝ := (M + asymptoticInradius A) / 2
  let r : ℝ := (M + r_A) / 2
  have hr_gt_M : M < r := by dsimp [r, r_A]; linarith
  have hr_pos : 0 < r := hM_nonneg.trans_lt hr_gt_M
  have hr_lt_rA : r < r_A := by dsimp [r, r_A]; linarith
  have hrA_lt : r_A < asymptoticInradius A := by dsimp [r_A]; linarith
  have hrA_pos : 0 < r_A := hr_pos.trans hr_lt_rA
  have hnot_all : ∀ j : Fin k, ∃ n : ℕ, ¬ ContainsDimBall n r (B j) := by
    intro j
    by_contra! hall
    have hle : r ≤ asymptoticInradius (B j) := le_asymptoticInradius (hB_bdd j) hr_pos.le hall
    have hj_le_M : asymptoticInradius (B j) ≤ M :=
      Finset.le_sup' (f := fun i ↦ asymptoticInradius (B i)) (Finset.mem_univ j)
    linarith
  choose n_bad hn_bad using hnot_all
  let N_max : ℕ := Finset.univ.sup n_bad
  let lam : ℝ := r / r_A
  have hlam₀ : 0 ≤ lam := div_nonneg hr_pos.le hrA_pos.le
  have hlam₁ : lam < 1 := (div_lt_one hrA_pos).mpr hr_lt_rA
  obtain ⟨𝒩, h𝒩⟩ :=
    exists_dim_containsDimBall_of_closedBall_subset_iUnion.{u} N_max k hlam₀ hlam₁
  have hcont_A := containsDimBall_of_lt_asymptoticInradius hrA_pos.le hrA_lt 𝒩
  rw [containsDimBall_def] at hcont_A
  obtain ⟨x₀, _, Z, hZ_fin, hZ_dim, hZ_sub⟩ := hcont_A
  let _ : FiniteDimensional ℝ Z := hZ_fin
  have hZ_rank : (𝒩 : Cardinal.{u}) ≤ Module.rank ℝ Z := by
    rw [← Module.finrank_eq_rank, hZ_dim]
  let φZ : Z → X := fun z ↦ x₀ + r_A • (z : X)
  have hφZ_cont : Continuous φZ :=
    continuous_const.add (continuous_const.smul continuous_subtype_val)
  let D : Fin k → Set Z := fun j ↦ φZ ⁻¹' B j
  have hD_closed : ∀ j : Fin k, IsClosed (D j) := fun j ↦ (hB_closed j).preimage hφZ_cont
  have hD_conv : ∀ j : Fin k, Convex ℝ (D j) := by
    intro j z₁ hz₁ z₂ hz₂ a b ha hb hab
    change x₀ + r_A • (((a • z₁ + b • z₂ : Z) : X)) ∈ B j
    have hcomb : x₀ + r_A • (((a • z₁ + b • z₂ : Z) : X)) =
        a • (x₀ + r_A • (z₁ : X)) + b • (x₀ + r_A • (z₂ : X)) := by
      push_cast
      rw [smul_add, smul_add, smul_add, smul_smul r_A a, smul_smul r_A b, mul_comm r_A a,
        mul_comm r_A b, ← smul_smul a r_A, ← smul_smul b r_A]
      have hx₀_ab : x₀ = a • x₀ + b • x₀ := by rw [← add_smul, hab, one_smul]
      conv_lhs => rw [hx₀_ab]
      abel
    rw [hcomb]
    exact (hB_conv j) hz₁ hz₂ ha hb hab
  have hD_cov : Metric.closedBall (0 : Z) 1 ⊆ ⋃ j : Fin k, D j := by
    intro z hz
    have hz_norm : ‖(z : X)‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
    have hφ_in_A : φZ z ∈ A := hZ_sub (z : X) (mem_subspaceUnitBall_iff.mpr ⟨hz_norm, z.2⟩)
    rcases Set.mem_iUnion.mp (hcov hφ_in_A) with ⟨j, hj⟩
    exact Set.mem_iUnion.mpr ⟨j, hj⟩
  obtain ⟨j₀, hj₀D⟩ := h𝒩 Z hZ_rank D hD_conv hD_closed hD_cov
  rw [containsDimBall_def] at hj₀D
  obtain ⟨z₀, hz₀, W, hW_fin, hW_dim, hW_sub⟩ := hj₀D
  let Y : Submodule ℝ X := W.map Z.subtype
  let eW : W ≃ₗ[ℝ] Y := W.equivMapOfInjective Z.subtype Z.injective_subtype
  have hcontains_max : ContainsDimBall N_max r (B j₀) := by
    rw [containsDimBall_def]
    refine ⟨φZ z₀, hz₀, Y, Module.Finite.equiv eW, by rw [← eW.finrank_eq, hW_dim], fun y hy ↦ ?_⟩
    rcases mem_subspaceUnitBall_iff.mp hy with ⟨hy_norm, ⟨w, hwW, rfl⟩⟩
    have hmem_D : z₀ + lam • w ∈ D j₀ := hW_sub w (mem_subspaceUnitBall_iff.mpr ⟨hy_norm, hwW⟩)
    have heq_φ : φZ (z₀ + lam • w) = φZ z₀ + r • (w : X) := by
      dsimp [φZ, lam]
      rw [smul_add, smul_smul, mul_div_cancel₀ _ hrA_pos.ne', add_assoc]
    change φZ z₀ + r • (w : X) ∈ B j₀
    rwa [← heq_φ]
  have hn_le_max : n_bad j₀ ≤ N_max := Finset.le_sup (f := n_bad) (Finset.mem_univ j₀)
  exact hn_bad j₀ (hcontains_max.of_dim_le hn_le_max)

/-- Finite-supremum formulation $\rho(A) \le \max_{j < k} \rho(B_j)$ ($k \ge 1$) for coverings by
closed convex bounded sets. -/
theorem asymptoticInradius_le_sup'_of_subset_iUnion {k : ℕ} (hk : 1 ≤ k) {A : Set X}
    {B : Fin k → Set X} (hB_conv : ∀ j : Fin k, Convex ℝ (B j))
    (hB_closed : ∀ j : Fin k, IsClosed (B j))
    (hB_bdd : ∀ j : Fin k, Bornology.IsBounded (B j))
    (hcov : A ⊆ ⋃ j : Fin k, B j) :
    asymptoticInradius A ≤
      (Finset.univ : Finset (Fin k)).sup'
        (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hk))
        (fun j ↦ asymptoticInradius (B j)) := by
  obtain ⟨j, hj⟩ := exists_asymptoticInradius_le_of_subset_iUnion hk hB_conv hB_closed hB_bdd hcov
  exact hj.trans (Finset.le_sup' (f := fun i ↦ asymptoticInradius (B i)) (Finset.mem_univ j))

/-- Indexed-supremum formulation $\rho(A) \le \bigsqcup_{j < k} \rho(B_j)$ (valid for all
$k \in \mathbb{N}$, including $k = 0$) for coverings by closed convex bounded sets. -/
theorem asymptoticInradius_le_ciSup_of_subset_iUnion {k : ℕ} {A : Set X}
    {B : Fin k → Set X} (hB_conv : ∀ j : Fin k, Convex ℝ (B j))
    (hB_closed : ∀ j : Fin k, IsClosed (B j))
    (hB_bdd : ∀ j : Fin k, Bornology.IsBounded (B j))
    (hcov : A ⊆ ⋃ j : Fin k, B j) :
    asymptoticInradius A ≤ ⨆ j : Fin k, asymptoticInradius (B j) := by
  rcases eq_or_ne k 0 with rfl | hk0
  · have hA_emp : A = ∅ := Set.eq_empty_of_subset hcov (by simp)
    subst hA_emp
    have h0 : asymptoticInradius (∅ : Set X) = 0 := by
      apply le_antisymm _ (asymptoticInradius_nonneg _)
      refine Real.sSup_le (fun r hr ↦ ?_) le_rfl
      have h0_ball := hr.2 0
      rw [containsDimBall_def] at h0_ball
      rcases h0_ball with ⟨x, hx, _⟩
      exact hx.elim
    rw [h0]
    simp [iSup]
  · obtain ⟨j, hj⟩ := exists_asymptoticInradius_le_of_subset_iUnion
      (Nat.one_le_iff_ne_zero.mpr hk0) hB_conv hB_closed hB_bdd hcov
    exact hj.trans (le_ciSup (f := fun i : Fin k ↦ asymptoticInradius (B i))
      (Finite.bddAbove_range _) j)

/-- Principle of conservation of the asymptotic inradius: if $A = \bigcup_{j < k} B_j$ ($k \ge 1$)
is a decomposition into closed convex bounded sets, then $\rho(B_j) = \rho(A)$ for some
$j \in \mathrm{Fin}\,k$. -/
theorem exists_asymptoticInradius_eq_of_eq_iUnion {k : ℕ} (hk : 1 ≤ k) {A : Set X}
    {B : Fin k → Set X} (hB_conv : ∀ j : Fin k, Convex ℝ (B j))
    (hB_closed : ∀ j : Fin k, IsClosed (B j))
    (hB_bdd : ∀ j : Fin k, Bornology.IsBounded (B j))
    (heq : A = ⋃ j : Fin k, B j) :
    ∃ j : Fin k, asymptoticInradius (B j) = asymptoticInradius A := by
  obtain ⟨j, hj_ge⟩ :=
    exists_asymptoticInradius_le_of_subset_iUnion hk hB_conv hB_closed hB_bdd heq.subset
  have hA_bdd : Bornology.IsBounded A := heq ▸ Bornology.isBounded_iUnion.mpr hB_bdd
  have hj_le : asymptoticInradius (B j) ≤ asymptoticInradius A :=
    asymptoticInradius_mono (heq ▸ Set.subset_iUnion B j) hA_bdd
  exact ⟨j, le_antisymm hj_le hj_ge⟩

end AsymptoticInradiusNormed

/-! ### Failure of subadditivity of the asymptotic inradius in $\ell_1(\mathbb{N})$ -/

/-- The positive cone inside the closed unit ball of $\ell_1(\mathbb{N})$,
$A = \{x \in B_{\ell_1} : \forall n \in \mathbb{N},\ 0 \le x_n\}$. -/
noncomputable def lpOnePosBall : Set (lp (fun _ : ℕ ↦ ℝ) 1) :=
  {x ∈ Metric.closedBall (0 : lp (fun _ : ℕ ↦ ℝ) 1) 1 | ∀ n : ℕ, 0 ≤ x n}

theorem lpOnePosBall_def :
    lpOnePosBall = {x ∈ Metric.closedBall (0 : lp (fun _ : ℕ ↦ ℝ) 1) 1 | ∀ n : ℕ, 0 ≤ x n} := by
  rfl

@[simp, grind =]
theorem mem_lpOnePosBall_iff {x : lp (fun _ : ℕ ↦ ℝ) 1} :
    x ∈ lpOnePosBall ↔ ‖x‖ ≤ 1 ∧ ∀ n : ℕ, 0 ≤ x n := by
  simp [lpOnePosBall, Metric.mem_closedBall, dist_zero_right]

/-- The positive unit-ball cone `lpOnePosBall` in $\ell_1(\mathbb{N})$ is convex. -/
theorem convex_lpOnePosBall : Convex ℝ lpOnePosBall := by
  intro x hx y hy a b ha hb hab
  rcases mem_lpOnePosBall_iff.mp hx with ⟨hx_norm, hx_pos⟩
  rcases mem_lpOnePosBall_iff.mp hy with ⟨hy_norm, hy_pos⟩
  refine mem_lpOnePosBall_iff.mpr ⟨?_, fun n ↦ ?_⟩
  · have hconv := convex_closedBall (0 : lp (fun _ : ℕ ↦ ℝ) 1) 1
      (by simpa [Metric.mem_closedBall, dist_zero_right] using hx_norm)
      (by simpa [Metric.mem_closedBall, dist_zero_right] using hy_norm) ha hb hab
    simpa [Metric.mem_closedBall, dist_zero_right] using hconv
  · simp only [lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact add_nonneg (mul_nonneg ha (hx_pos n)) (mul_nonneg hb (hy_pos n))

/-- The positive unit-ball cone `lpOnePosBall` in $\ell_1(\mathbb{N})$ is closed. -/
theorem isClosed_lpOnePosBall : IsClosed lpOnePosBall := by
  have heq : lpOnePosBall =
      Metric.closedBall (0 : lp (fun _ : ℕ ↦ ℝ) 1) 1 ∩
        ⋂ n : ℕ, {x : lp (fun _ : ℕ ↦ ℝ) 1 | 0 ≤ x n} := by ext x; simp [lpOnePosBall]
  rw [heq]
  exact Metric.isClosed_closedBall.inter (isClosed_iInter fun n ↦
    isClosed_le continuous_const (lp.evalCLM ℝ (fun _ : ℕ ↦ ℝ) 1 n).continuous)

/-- The positive unit-ball cone `lpOnePosBall` in $\ell_1(\mathbb{N})$ is bounded. -/
theorem isBounded_lpOnePosBall : Bornology.IsBounded lpOnePosBall :=
  Metric.isBounded_closedBall.subset fun _ hx ↦ hx.1

/-- The positive unit-ball cone `lpOnePosBall` in $\ell_1(\mathbb{N})$ has asymptotic inradius $0$.
-/
theorem asymptoticInradius_lpOnePosBall : asymptoticInradius lpOnePosBall = 0 := by
  apply le_antisymm _ (asymptoticInradius_nonneg _)
  refine Real.sSup_le (fun r hr ↦ ?_) le_rfl
  exfalso
  rcases hr with ⟨hr_pos, hall⟩
  let k : ℕ := ⌈9 / r ^ 2⌉₊ + 1
  have hk_gt : 9 / r ^ 2 < (k : ℝ) := by
    have h1 : 9 / r ^ 2 ≤ (⌈9 / r ^ 2⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : (k : ℝ) = (⌈9 / r ^ 2⌉₊ : ℝ) + 1 := by push_cast [k]; ring
    linarith
  let m : ℕ := TauCeti.dvoretzkyDimBound k (1 / 2)
  have hm_ball := hall m
  rw [containsDimBall_def] at hm_ball
  obtain ⟨x, hx, Y, hY_fin, hY_dim, hY_sub⟩ := hm_ball
  rcases mem_lpOnePosBall_iff.mp hx with ⟨hx_norm, hx_nonneg⟩
  let _ : FiniteDimensional ℝ Y := hY_fin
  obtain ⟨T, hT⟩ := TauCeti.exists_almost_euclidean_embedding_of_le_finrank (F := Y) k
    (ε := 1 / 2) (by norm_num) (by rw [hY_dim])
  let v : Fin k → lp (fun _ : ℕ ↦ ℝ) 1 :=
    fun j ↦ ((T (EuclideanSpace.single j (1 : ℝ)) : Y) : lp (fun _ : ℕ ↦ ℝ) 1)
  have hv_norm : ∀ j : Fin k, (1 / 2 : ℝ) ≤ ‖v j‖ := fun j ↦ by
    have h := (hT (EuclideanSpace.single j (1 : ℝ))).1
    have hej : ‖EuclideanSpace.single j (1 : ℝ)‖ = 1 := by simp
    rw [hej, mul_one] at h
    change (1 / 2 : ℝ) ≤ ‖T (EuclideanSpace.single j (1 : ℝ))‖
    linarith
  have hk_cast_pos : 0 < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsqrt_pos : 0 < Real.sqrt k := Real.sqrt_pos.mpr hk_cast_pos
  let c : ℝ := 2 * r / (3 * Real.sqrt k)
  have hc_pos : 0 < c := by dsimp [c]; positivity
  have hcoord_bound : ∀ i : ℕ, c * (∑ j : Fin k, |v j i|) ≤ x i := by
    intro i
    classical
    let w : EuclideanSpace ℝ (Fin k) :=
      WithLp.toLp 2 fun j : Fin k ↦
        if 0 ≤ v j i then (1 / Real.sqrt k : ℝ) else -(1 / Real.sqrt k : ℝ)
    have hw_norm_sq : ‖w‖ ^ 2 = 1 := by
      rw [PiLp.norm_sq_eq_of_L2]
      have hterm : ∀ j : Fin k, ‖w j‖ ^ 2 = (1 / (k : ℝ)) := fun j ↦ by
        change ‖(if 0 ≤ v j i then (1 / Real.sqrt k : ℝ) else -(1 / Real.sqrt k : ℝ))‖ ^ 2 = _
        split_ifs
        · rw [Real.norm_eq_abs, sq_abs, div_pow, one_pow, Real.sq_sqrt hk_cast_pos.le]
        · rw [norm_neg, Real.norm_eq_abs, sq_abs, div_pow, one_pow, Real.sq_sqrt hk_cast_pos.le]
      simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      exact mul_one_div_cancel hk_cast_pos.ne'
    have hw_norm : ‖w‖ = 1 := by nlinarith [norm_nonneg w]
    have hw_sum : w = ∑ j : Fin k, w j • EuclideanSpace.single j (1 : ℝ) := by
      ext j
      simp [Finset.sum_apply, Pi.single_apply]
    have hTw_coe : ((T w : Y) : lp (fun _ : ℕ ↦ ℝ) 1) = ∑ j : Fin k, w j • v j := by
      conv_lhs => rw [hw_sum, map_sum]
      push_cast
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [map_smul, SetLike.val_smul]
    have hTw_norm : ‖T w‖ ≤ 3 / 2 := by
      have h := (hT w).2
      rw [hw_norm] at h
      linarith
    let y : lp (fun _ : ℕ ↦ ℝ) 1 := (2 / 3 : ℝ) • ((T w : Y) : lp (fun _ : ℕ ↦ ℝ) 1)
    have hy_mem : y ∈ subspaceUnitBall Y := by
      refine mem_subspaceUnitBall_iff.mpr ⟨?_, Y.smul_mem _ (T w).2⟩
      dsimp [y]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num), Submodule.norm_coe]
      linarith
    have hminus_mem := hY_sub (-y) (neg_mem_subspaceUnitBall hy_mem)
    have hcoord_nonneg := (mem_lpOnePosBall_iff.mp hminus_mem).2 i
    simp only [smul_neg, lp.coeFn_add, lp.coeFn_neg, lp.coeFn_smul, Pi.add_apply, Pi.neg_apply,
      Pi.smul_apply, smul_eq_mul] at hcoord_nonneg
    have hry_le : r * y i ≤ x i := by linarith
    have hyi_eq : y i = (2 / (3 * Real.sqrt k)) * ∑ j : Fin k, |v j i| := by
      dsimp [y]
      rw [hTw_coe]
      simp only [lp.coeFn_smul, lp.coeFn_sum, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
      have hsum_abs : ∑ j : Fin k, w j * v j i = (1 / Real.sqrt k) * ∑ j : Fin k, |v j i| := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        change (if 0 ≤ v j i then (1 / Real.sqrt k : ℝ) else -(1 / Real.sqrt k : ℝ)) * v j i = _
        split_ifs with hv_sign
        · rw [abs_of_nonneg hv_sign]
        · push Not at hv_sign; rw [abs_of_neg hv_sign]; ring
      rw [hsum_abs]
      ring
    calc c * ∑ j : Fin k, |v j i| = r * y i := by rw [hyi_eq]; dsimp [c]; ring
      _ ≤ x i := hry_le
  have hsum_x : HasSum (fun i : ℕ ↦ x i) ‖x‖ :=
    (lp.hasSum_norm_one x).congr_fun fun i ↦ by rw [Real.norm_eq_abs, abs_of_nonneg (hx_nonneg i)]
  have hsum_v : HasSum (fun i : ℕ ↦ c * ∑ j : Fin k, |v j i|) (c * ∑ j : Fin k, ‖v j‖) :=
    HasSum.mul_left c (hasSum_sum fun j _ ↦
      (lp.hasSum_norm_one (v j)).congr_fun fun i ↦ Real.norm_eq_abs _)
  have htsum_le : c * (∑ j : Fin k, ‖v j‖) ≤ ‖x‖ := hasSum_le hcoord_bound hsum_v hsum_x
  have hsum_ge : (k : ℝ) / 2 ≤ ∑ j : Fin k, ‖v j‖ := by
    calc (k : ℝ) / 2 = ∑ _j : Fin k, (1 / 2 : ℝ) := by
          simp [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ ∑ j : Fin k, ‖v j‖ := Finset.sum_le_sum fun j _ ↦ hv_norm j
  have hprod_le_one : r * Real.sqrt k / 3 ≤ 1 := by
    calc r * Real.sqrt k / 3
        = c * ((k : ℝ) / 2) := by
          dsimp [c]
          have hsq : Real.sqrt k ^ 2 = (k : ℝ) := Real.sq_sqrt hk_cast_pos.le
          field_simp [hsqrt_pos.ne']
          rw [hsq]
      _ ≤ c * ∑ j : Fin k, ‖v j‖ := mul_le_mul_of_nonneg_left hsum_ge hc_pos.le
      _ ≤ 1 := htsum_le.trans hx_norm
  have hr_sqrt_le : r * Real.sqrt k ≤ 3 := by linarith
  have hsq_le : r ^ 2 * (k : ℝ) ≤ 9 := by
    calc r ^ 2 * (k : ℝ) = (r * Real.sqrt k) ^ 2 := by rw [mul_pow, Real.sq_sqrt hk_cast_pos.le]
      _ ≤ 3 ^ 2 := sq_le_sq' (by linarith [mul_nonneg hr_pos.le hsqrt_pos.le]) hr_sqrt_le
      _ = 9 := by norm_num
  have h9_lt : 9 < (k : ℝ) * r ^ 2 := (div_lt_iff₀ (sq_pos_of_pos hr_pos)).mp hk_gt
  linarith

/-- Negation invariance gives $\rho(-\mathrm{lpOnePosBall}) = 0$. -/
theorem asymptoticInradius_neg_lpOnePosBall : asymptoticInradius (-lpOnePosBall) = 0 := by
  rw [asymptoticInradius_neg, asymptoticInradius_lpOnePosBall]

/-- Every vector in the closed unit ball $B_{\ell_1}$ decomposes into $x^+ - x^- \in
\mathrm{lpOnePosBall} + (-\mathrm{lpOnePosBall})$. -/
theorem closedBall_subset_lpOnePosBall_add_neg :
    Metric.closedBall (0 : lp (fun _ : ℕ ↦ ℝ) 1) 1 ⊆ lpOnePosBall + (-lpOnePosBall) := by
  intro x hx
  have hx_norm : ‖x‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hx
  have hsum_x : Summable fun i : ℕ ↦ ‖x i‖ := (lp.hasSum_norm_one x).summable
  have hmem_pos : Memℓp (fun i : ℕ ↦ max (x i) 0) 1 := by
    refine memℓp_gen ?_
    simp only [ENNReal.toReal_one, Real.rpow_one]
    refine Summable.of_nonneg_of_le (fun i ↦ norm_nonneg _) (fun i ↦ ?_) hsum_x
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
    exact max_le (le_abs_self _) (abs_nonneg _)
  have hmem_neg : Memℓp (fun i : ℕ ↦ max (-x i) 0) 1 := by
    refine memℓp_gen ?_
    simp only [ENNReal.toReal_one, Real.rpow_one]
    refine Summable.of_nonneg_of_le (fun i ↦ norm_nonneg _) (fun i ↦ ?_) hsum_x
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
    exact max_le (neg_le_abs _) (abs_nonneg _)
  let xp : lp (fun _ : ℕ ↦ ℝ) 1 := ⟨fun i ↦ max (x i) 0, hmem_pos⟩
  let xm : lp (fun _ : ℕ ↦ ℝ) 1 := ⟨fun i ↦ max (-x i) 0, hmem_neg⟩
  have hxp_mem : xp ∈ lpOnePosBall := by
    refine mem_lpOnePosBall_iff.mpr ⟨?_, fun n ↦ le_max_right _ _⟩
    refine lp.norm_le_of_forall_sum_le (by simp) zero_le_one fun s ↦ ?_
    simp only [ENNReal.toReal_one, Real.rpow_one]
    calc ∑ i ∈ s, ‖xp i‖ ≤ ∑ i ∈ s, ‖x i‖ := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          change ‖max (x i) 0‖ ≤ ‖x i‖
          rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
          exact max_le (le_abs_self _) (abs_nonneg _)
      _ ≤ ‖x‖ := by
          simpa using lp.sum_rpow_le_norm_rpow (p := 1) (by simp) x s
      _ ≤ 1 := hx_norm
  have hxm_mem : xm ∈ lpOnePosBall := by
    refine mem_lpOnePosBall_iff.mpr ⟨?_, fun n ↦ le_max_right _ _⟩
    refine lp.norm_le_of_forall_sum_le (by simp) zero_le_one fun s ↦ ?_
    simp only [ENNReal.toReal_one, Real.rpow_one]
    calc ∑ i ∈ s, ‖xm i‖ ≤ ∑ i ∈ s, ‖x i‖ := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          change ‖max (-x i) 0‖ ≤ ‖x i‖
          rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
          exact max_le (neg_le_abs _) (abs_nonneg _)
      _ ≤ ‖x‖ := by
          simpa using lp.sum_rpow_le_norm_rpow (p := 1) (by simp) x s
      _ ≤ 1 := hx_norm
  refine ⟨xp, hxp_mem, -xm, Set.neg_mem_neg.mpr hxm_mem, ?_⟩
  ext i
  change max (x i) 0 + -(max (-x i) 0) = x i
  rcases le_total (x i) 0 with hxi | hxi
  · rw [max_eq_right hxi, max_eq_left (neg_nonneg.mpr hxi)]
    ring
  · rw [max_eq_left hxi, max_eq_right (neg_nonpos.mpr hxi)]
    ring

/-- The Minkowski difference $\mathrm{lpOnePosBall} + (-\mathrm{lpOnePosBall})$ has asymptotic
inradius at least $1$, demonstrating failure of subadditivity
$\rho(A + B) \le \rho(A) + \rho(B)$. -/
theorem one_le_asymptoticInradius_lpOnePosBall_add_neg :
    1 ≤ asymptoticInradius (lpOnePosBall + (-lpOnePosBall)) := by
  have hinf : ¬ FiniteDimensional ℝ (lp (fun _ : ℕ ↦ ℝ) 1) := by
    intro hfin
    have hlt :=
      (lp.linearIndependent_single_one (𝕜 := ℝ) (ι := ℕ) (p := 1)).lt_aleph0_of_finiteDimensional
    simp at hlt
  have hbdd : Bornology.IsBounded (lpOnePosBall + (-lpOnePosBall)) :=
    isBounded_lpOnePosBall.add isBounded_lpOnePosBall.neg
  rw [← asymptoticInradius_closedBall_one hinf]
  exact asymptoticInradius_mono closedBall_subset_lpOnePosBall_add_neg hbdd

/-- The Minkowski difference $\mathrm{lpOnePosBall} + (-\mathrm{lpOnePosBall})$ is strictly larger
than $B_{\ell_1}$: $e_0 - e_1 \in \mathrm{lpOnePosBall} + (-\mathrm{lpOnePosBall})$ has
$\ell_1$-norm $2 > 1$. -/
theorem erratumExample38_not_subset_closedBall :
    ¬ (lpOnePosBall + (-lpOnePosBall) ⊆
      Metric.closedBall (0 : lp (fun _ : ℕ ↦ ℝ) 1) 1) := by
  intro hsub
  let e₀ : lp (fun _ : ℕ ↦ ℝ) 1 := lp.single 1 0 (1 : ℝ)
  let e₁ : lp (fun _ : ℕ ↦ ℝ) 1 := lp.single 1 1 (1 : ℝ)
  have he₀_mem : e₀ ∈ lpOnePosBall := by
    refine mem_lpOnePosBall_iff.mpr ⟨?_, fun n ↦ ?_⟩
    · simp [e₀, lp.norm_single (E := fun _ : ℕ ↦ ℝ) (p := 1) one_pos 0 (1 : ℝ)]
    · simp only [e₀, lp.coeFn_single, Pi.single_apply]
      split_ifs <;> norm_num
  have he₁_mem : e₁ ∈ lpOnePosBall := by
    refine mem_lpOnePosBall_iff.mpr ⟨?_, fun n ↦ ?_⟩
    · simp [e₁, lp.norm_single (E := fun _ : ℕ ↦ ℝ) (p := 1) one_pos 1 (1 : ℝ)]
    · simp only [e₁, lp.coeFn_single, Pi.single_apply]
      split_ifs <;> norm_num
  have hdiff_mem : e₀ + (-e₁) ∈ lpOnePosBall + (-lpOnePosBall) :=
    ⟨e₀, he₀_mem, -e₁, Set.neg_mem_neg.mpr he₁_mem, rfl⟩
  have hnorm_le : ‖e₀ + (-e₁)‖ ≤ 1 := by
    simpa [Metric.mem_closedBall, dist_zero_right] using hsub hdiff_mem
  have hsum := lp.hasSum_norm_one (e₀ + (-e₁))
  have hge_two : (2 : ℝ) ≤ ‖e₀ + (-e₁)‖ := by
    have hfin := hsum.summable.sum_le_tsum ({0, 1} : Finset ℕ) fun i _ ↦ norm_nonneg _
    rw [hsum.tsum_eq] at hfin
    have h0 : ‖(e₀ + (-e₁)) 0‖ = 1 := by simp [e₀, e₁]
    have h1 : ‖(e₀ + (-e₁)) 1‖ = 1 := by simp [e₀, e₁]
    rw [Finset.sum_pair (by decide : (0 : ℕ) ≠ 1), h0, h1] at hfin
    linarith
  linarith

end Papers.arxiv_2406_17373
