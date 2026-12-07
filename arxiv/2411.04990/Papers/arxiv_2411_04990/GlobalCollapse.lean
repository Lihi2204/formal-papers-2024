module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikita Karagodin, Yury Polyanskiy, Philippe
   Rigollet, "Clustering in Causal Attention Masking", arXiv:2411.04990 (v2),
   https://arxiv.org/abs/2411.04990. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.Hyperbolic.CenterStableBasin
public import Papers.arxiv_2411_04990.Defs
public import TauCeti.Probability.Distributions.Uniform.Sphere.Basic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Measure.Prod
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff

/-!
# Global Collapse for Causal Attention with Identity Value Matrix

Formalizes the almost-sure single-cluster collapse theorem for continuous-time causal
self-attention dynamics on $(\mathbb{S}^{d-1})^n$ when the value matrix is the identity ($V = I_d$)
and $Q, K \in \mathbb{R}^{d \times d}$, $\beta \in \mathbb{R}$ are arbitrary (Theorem 4.1
of Karagodin, Polyanskiy, and Rigollet, `arXiv:2411.04990v2`), together with a concrete $d = 1$
counterexample showing sharpness of the standing dimension bound $2 \le d$.

## Main declarations

- `Papers.«arxiv-2411.04990».causalAttention_identity_value_ae_clustering`: for $2 \le d$,
  $1 \le n$, $\beta \in \mathbb{R}$, and arbitrary $Q, K \in \mathbb{R}^{d \times d}$, for almost
  every initial configuration $x_0 \in (\mathbb{S}^{d-1})^n$ with respect to the product uniform
  spherical measure, every global solution of the causal attention ODE with $V = I_d$ and initial
  value $x_0$ converges to $x_0(0)$ across all tokens $k$.
- `Papers.«arxiv-2411.04990».thm1_dim_one_counterexample`: for $d = 1$ and $n = 2$, the constant
  trajectory $x(t) = x_0$ solves the causal attention ODE for every $x_0$, the antipodal event
  $\{x_0 \mid x_0(1) \ne x_0(0)\}$ has product uniform spherical measure $1/2$, and almost-sure
  clustering fails.

## Source correspondence

Corresponds to `main_arxiv.tex` (`arXiv:2411.04990v2`):
- Theorem 4.1 (Section 4, lines 435–440; proof in Appendix B.2, lines
  1259–1431): `causalAttention_identity_value_ae_clustering`.
- Sharpness of $2 \le d$: `thm1_dim_one_counterexample`.

## Formalization notes

The standing dimension bound $2 \le d$ (necessary because $\mathbb{S}^0$ has zero-dimensional
tangent spaces; see `thm1_dim_one_counterexample`) and $1 \le n$ are made explicit in
`causalAttention_identity_value_ae_clustering`.
-/

public section

noncomputable section

namespace Papers.arxiv_2411_04990

open MeasureTheory Metric Real Set Topology
open scoped BigOperators ContDiff ENNReal InnerProductSpace Matrix NNReal

private abbrev Vec (d : ℕ) := EuclideanSpace ℝ (Fin d)
private abbrev Sph (d : ℕ) := Metric.sphere (0 : Vec d) 1

private def consVec {d s : ℕ} (u : Vec d) (y : Fin s → Vec d) : Fin (s + 1) → Vec d :=
  Fin.cons (α := fun _ ↦ Vec d) u y

@[simp]
private lemma consVec_zero {d s : ℕ} (u : Vec d) (y : Fin s → Vec d) :
    consVec u y 0 = u := rfl

@[simp]
private lemma consVec_succ {d s : ℕ} (u : Vec d) (y : Fin s → Vec d) (i : Fin s) :
    consVec u y i.succ = y i := rfl

/-! ### Inner Product Alignment and 1D ODE Barrier Lemmas -/

section ScalarAlignment

private lemma inner_mul_inner_le_of_norm_one {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {x y z : E} {c : ℝ} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (hcz : |⟪y, z⟫_ℝ| ≤ c) :
    ⟪x, y⟫_ℝ * ⟪y, z⟫_ℝ ≤ c := by
  calc
    ⟪x, y⟫_ℝ * ⟪y, z⟫_ℝ ≤ |⟪x, y⟫_ℝ * ⟪y, z⟫_ℝ| := le_abs_self _
    _ = |⟪x, y⟫_ℝ| * |⟪y, z⟫_ℝ| := abs_mul _ _
    _ ≤ 1 * |⟪y, z⟫_ℝ| := by
      gcongr
      simpa [hx, hy] using abs_real_inner_le_norm x y
    _ = |⟪y, z⟫_ℝ| := one_mul _
    _ ≤ c := hcz

private lemma tendsto_sphere_of_tendsto_inner_one {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {x : ℝ → Metric.sphere (0 : E) 1} {ξ : Metric.sphere (0 : E) 1}
    (h : Filter.Tendsto (fun t : ℝ ↦ ⟪(x t : E), (ξ : E)⟫_ℝ) Filter.atTop (𝓝 1)) :
    Filter.Tendsto x Filter.atTop (𝓝 ξ) := by
  refine tendsto_subtype_rng.mpr ?_
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hsq : Filter.Tendsto (fun t : ℝ ↦ ‖(x t : E) - (ξ : E)‖ ^ 2) Filter.atTop (𝓝 0) := by
    have heq : (fun t : ℝ ↦ ‖(x t : E) - (ξ : E)‖ ^ 2) =
        fun t : ℝ ↦ 2 - 2 * ⟪(x t : E), (ξ : E)⟫_ℝ := by
      funext t
      rw [norm_sub_sq_real, norm_eq_of_mem_sphere (x t), norm_eq_of_mem_sphere ξ]
      ring
    rw [heq]
    simpa using (tendsto_const_nhds (x := (2 : ℝ))).sub (h.const_mul 2)
  have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq
  simpa [Real.sqrt_zero, Function.comp_def, Real.sqrt_sq (norm_nonneg _)] using hsqrt

private lemma tendsto_neg_sphere_of_tendsto_inner_neg_one {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {x : ℝ → Metric.sphere (0 : E) 1} {ξ : Metric.sphere (0 : E) 1}
    (h : Filter.Tendsto (fun t : ℝ ↦ ⟪(x t : E), (ξ : E)⟫_ℝ) Filter.atTop (𝓝 (-1))) :
    Filter.Tendsto x Filter.atTop (𝓝 (-ξ)) := by
  refine tendsto_sphere_of_tendsto_inner_one ?_
  have heq : (fun t : ℝ ↦ ⟪(x t : E), ((-ξ : Metric.sphere (0 : E) 1) : E)⟫_ℝ) =
      fun t : ℝ ↦ -⟪(x t : E), (ξ : E)⟫_ℝ := by
    funext t; simp [inner_neg_right]
  rw [heq]
  simpa using h.neg

private lemma barrier_ge_of_deriv_pos {g : ℝ → ℝ} (hg : ∀ t : ℝ, DifferentiableAt ℝ g t)
    {u₀ m : ℝ} (hm : m ≤ g u₀) (hderiv : ∀ t : ℝ, u₀ ≤ t → g t = m → 0 < deriv g t) :
    ∀ t : ℝ, u₀ ≤ t → m ≤ g t := by
  intro t ht
  by_contra hlt
  push Not at hlt
  have hus : u₀ < t := by
    by_contra hle
    have heq : t = u₀ := le_antisymm (not_lt.mp hle) ht
    subst heq; linarith
  let S : Set ℝ := {r ∈ Set.Icc u₀ t | m ≤ g r}
  have hg_cont : Continuous g := continuous_iff_continuousAt.mpr fun r ↦ (hg r).continuousAt
  have hS_closed : IsClosed S := isClosed_Icc.inter (isClosed_le continuous_const hg_cont)
  have hS_cpt : IsCompact S := isCompact_Icc.of_isClosed_subset hS_closed fun _ hx ↦ hx.1
  have hS_ne : S.Nonempty := ⟨u₀, ⟨le_rfl, hus.le⟩, hm⟩
  obtain ⟨r₀, hr₀_mem, hr₀_max⟩ := hS_cpt.exists_isMaxOn hS_ne continuousOn_id
  have hr₀_ge : u₀ ≤ r₀ := hr₀_mem.1.1
  have hr₀_lt : r₀ < t := by
    refine lt_of_le_of_ne hr₀_mem.1.2 fun heq ↦ ?_
    subst heq; linarith [hr₀_mem.2]
  have hlt_right : ∀ r ∈ Set.Ioc r₀ t, g r < m := fun r hr ↦ by
    by_contra hge
    push Not at hge
    exact (hr₀_max ⟨⟨hr₀_ge.trans hr.1.le, hr.2⟩, hge⟩).not_gt hr.1
  have hr₀_le : g r₀ ≤ m := by
    have hev : ∀ᶠ r in 𝓝[>] r₀, g r ≤ m := by
      filter_upwards [Ioc_mem_nhdsGT hr₀_lt] with r hr
      exact (hlt_right r hr).le
    exact le_of_tendsto (hg_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) hev
  have hr₀_eq : g r₀ = m := le_antisymm hr₀_le hr₀_mem.2
  have hslope := (hg r₀).hasDerivAt.tendsto_slope
  have hpos_ev : ∀ᶠ r in 𝓝[>] r₀, 0 < slope g r₀ r :=
    (hslope.mono_left (nhdsWithin_mono r₀ fun _ h ↦ ne_of_gt h)).eventually
      (lt_mem_nhds (hderiv r₀ hr₀_ge hr₀_eq))
  have hIoc_ev : ∀ᶠ r in 𝓝[>] r₀, r ∈ Set.Ioc r₀ t := Ioc_mem_nhdsGT hr₀_lt
  obtain ⟨r, hr_Ioc, hr_slope⟩ := (hIoc_ev.and hpos_ev).exists
  have hr_sub_pos : 0 < r - r₀ := sub_pos.mpr hr_Ioc.1
  rw [slope_def_field, div_pos_iff_of_pos_right hr_sub_pos] at hr_slope
  linarith [hlt_right r hr_Ioc]

private lemma exists_forall_ge_of_hasDerivAt_pos_on_Icc {g : ℝ → ℝ}
    (hg : ∀ t : ℝ, DifferentiableAt ℝ g t) {a b c T₀ : ℝ} (hab : a < b) (hc : 0 < c)
    (hderiv : ∀ t : ℝ, T₀ ≤ t → g t ∈ Set.Icc a b → c ≤ deriv g t)
    (ht₁ : ∃ t₁ : ℝ, T₀ ≤ t₁ ∧ a ≤ g t₁) :
    ∃ t₂ : ℝ, T₀ ≤ t₂ ∧ ∀ t : ℝ, t₂ ≤ t → b ≤ g t := by
  obtain ⟨t₁, ht₁_ge, ha_le⟩ := ht₁
  have ha_always : ∀ t : ℝ, t₁ ≤ t → a ≤ g t :=
    barrier_ge_of_deriv_pos hg ha_le fun t ht hgt ↦
      lt_of_lt_of_le hc (hderiv t (ht₁_ge.trans ht) (by rw [hgt]; exact ⟨le_rfl, hab.le⟩))
  have hb_reach : ∃ t₂ : ℝ, t₁ ≤ t₂ ∧ b ≤ g t₂ := by
    by_contra hno
    push Not at hno
    let t₂ : ℝ := t₁ + (b - a + 1) / c
    have ht₁₂ : t₁ < t₂ := by
      dsimp only [t₂]; linarith [div_pos (by linarith : 0 < b - a + 1) hc]
    have hg_cont : ContinuousOn g (Set.Icc t₁ t₂) :=
      (continuous_iff_continuousAt.mpr fun r ↦ (hg r).continuousAt).continuousOn
    obtain ⟨ξ, hξ_mem, hξ_slope⟩ :=
      exists_hasDerivAt_eq_slope g (fun r ↦ deriv g r) ht₁₂ hg_cont fun r _ ↦ (hg r).hasDerivAt
    have hξ_in : g ξ ∈ Set.Icc a b := ⟨ha_always ξ hξ_mem.1.le, (hno ξ hξ_mem.1.le).le⟩
    have hc_le : c ≤ (g t₂ - g t₁) / (t₂ - t₁) := by
      rw [← hξ_slope]; exact hderiv ξ (ht₁_ge.trans hξ_mem.1.le) hξ_in
    have hmul : c * (t₂ - t₁) ≤ g t₂ - g t₁ := (le_div_iff₀ (sub_pos.mpr ht₁₂)).mp hc_le
    have hval : c * (t₂ - t₁) = b - a + 1 := by dsimp only [t₂]; field_simp [hc.ne']; ring
    linarith [ha_always t₁ le_rfl, hno t₂ ht₁₂.le]
  obtain ⟨t₂, ht₂_ge, hb_le⟩ := hb_reach
  refine ⟨t₂, ht₁_ge.trans ht₂_ge, barrier_ge_of_deriv_pos hg hb_le fun t ht hgt ↦ ?_⟩
  exact lt_of_lt_of_le hc (hderiv t ((ht₁_ge.trans ht₂_ge).trans ht)
    (by rw [hgt]; exact ⟨hab.le, le_rfl⟩))

private lemma tendsto_of_prefix_tendsto_of_not_tendsto_neg {d n : ℕ} (hn : 1 ≤ n)
    (β : ℝ) (Q K : Matrix (Fin d) (Fin d) ℝ) {k : Fin n} (hk : 1 ≤ k.val)
    {ξ : Sph d} {x : ℝ → Fin n → Sph d} (hx : IsCausalAttentionSolution β Q K 1 x)
    (hprev : ∀ j : Fin n, j.val < k.val → Filter.Tendsto (fun t : ℝ ↦ x t j) Filter.atTop (𝓝 ξ))
    (hnot : ¬ Filter.Tendsto (fun t : ℝ ↦ x t k) Filter.atTop (𝓝 (-ξ))) :
    Filter.Tendsto (fun t : ℝ ↦ x t k) Filter.atTop (𝓝 ξ) := by
  let g : ℝ → ℝ := fun t ↦ ⟪(x t k : Vec d), (ξ : Vec d)⟫_ℝ
  have hg_deriv : ∀ t : ℝ, HasDerivAt g
      ((causalAttentionZ β Q K (fun i ↦ (x t i : Vec d)) k)⁻¹ *
        ∑ j ∈ Finset.Iio k,
          Real.exp (β * ⟪matrixToCLM Q (x t k : Vec d), matrixToCLM K (x t j : Vec d)⟫_ℝ) *
          (⟪(x t j : Vec d), (ξ : Vec d)⟫_ℝ - ⟪(x t j : Vec d), (x t k : Vec d)⟫_ℝ * g t)) t := by
    intro t
    have hxk := (isCausalAttentionSolution_iff β Q K 1 x).mp hx t k
    refine (hxk.inner ℝ (hasDerivAt_const t (ξ : Vec d))).congr_deriv ?_
    rw [inner_zero_right, zero_add, causalAttentionField_def]
    let Z : ℝ := causalAttentionZ β Q K (fun i ↦ (x t i : Vec d)) k
    have hnorm_k : ‖(x t k : Vec d)‖ = 1 := norm_eq_of_mem_sphere (x t k)
    rw [tangentProj_of_norm_eq_one hnorm_k]
    simp only [matrixToCLM_one, ContinuousLinearMap.id_apply, inner_sub_left, inner_smul_left,
      RCLike.conj_to_real, sum_inner, inner_sum, inner_smul_right]
    have hsub_sum :
        Z⁻¹ * (∑ j ∈ Finset.Iic k,
            Real.exp (β * ⟪matrixToCLM Q (x t k : Vec d), matrixToCLM K (x t j : Vec d)⟫_ℝ) *
              ⟪(x t j : Vec d), (ξ : Vec d)⟫_ℝ) -
          Z⁻¹ * (∑ j ∈ Finset.Iic k,
            Real.exp (β * ⟪matrixToCLM Q (x t k : Vec d), matrixToCLM K (x t j : Vec d)⟫_ℝ) *
              ⟪(x t k : Vec d), (x t j : Vec d)⟫_ℝ) * g t =
        Z⁻¹ * ∑ j ∈ Finset.Iic k,
          Real.exp (β * ⟪matrixToCLM Q (x t k : Vec d), matrixToCLM K (x t j : Vec d)⟫_ℝ) *
            (⟪(x t j : Vec d), (ξ : Vec d)⟫_ℝ - ⟪(x t j : Vec d), (x t k : Vec d)⟫_ℝ * g t) := by
      rw [mul_assoc Z⁻¹, ← mul_sub, Finset.sum_mul, ← Finset.sum_sub_distrib]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [real_inner_comm (x t k : Vec d) (x t j : Vec d)]
      ring
    rw [hsub_sum]
    congr 1
    have hIic : Finset.Iic k = insert k (Finset.Iio k) := by
      ext j; simp only [Finset.mem_Iic, Finset.mem_insert, Finset.mem_Iio]; exact le_iff_eq_or_lt
    rw [hIic, Finset.sum_insert Finset.notMem_Iio_self]
    have hk_term :
        Real.exp (β * ⟪matrixToCLM Q (x t k : Vec d), matrixToCLM K (x t k : Vec d)⟫_ℝ) *
          (⟪(x t k : Vec d), (ξ : Vec d)⟫_ℝ - ⟪(x t k : Vec d), (x t k : Vec d)⟫_ℝ * g t) = 0 := by
      rw [real_inner_self_eq_norm_sq, hnorm_k, one_pow, one_mul]; simp [g]
    rw [hk_term, zero_add]
  have hg_diff : ∀ t : ℝ, DifferentiableAt ℝ g t := fun t ↦ (hg_deriv t).differentiableAt
  have hg_bounds : ∀ t : ℝ, g t ∈ Set.Icc (-1 : ℝ) 1 := fun t ↦ abs_le.mp (by
    simpa [g, norm_eq_of_mem_sphere (x t k), norm_eq_of_mem_sphere ξ] using
      abs_real_inner_le_norm (x t k : Vec d) (ξ : Vec d))
  have hnot_g : ¬ Filter.Tendsto g Filter.atTop (𝓝 (-1)) :=
    fun h ↦ hnot (tendsto_neg_sphere_of_tendsto_inner_neg_one h)
  rw [Metric.tendsto_atTop] at hnot_g
  push Not at hnot_g
  obtain ⟨δ, hδ_pos, hδ_freq⟩ := hnot_g
  have hg_tend : Filter.Tendsto g Filter.atTop (𝓝 1) := by
    rw [Metric.tendsto_atTop]
    intro ε hε_pos
    let ε' : ℝ := min (min (ε / 2) δ) (1 / 2)
    have hε'_pos : 0 < ε' := lt_min (lt_min (half_pos hε_pos) hδ_pos) (by norm_num)
    have hε'_eps : ε' < ε := lt_of_le_of_lt ((min_le_left _ _).trans (min_le_left _ _))
      (half_lt_self hε_pos)
    have hε'_delta : ε' ≤ δ := (min_le_left _ _).trans (min_le_right _ _)
    let a : ℝ := -1 + ε'
    let b : ℝ := 1 - ε'
    have hab : a < b := by
      have : ε' ≤ 1 / 2 := min_le_right _ _
      dsimp only [a, b]; linarith
    have hprev_inner : ∀ j ∈ Finset.Iio k,
        ∀ᶠ t : ℝ in Filter.atTop, 1 - ε' / 2 ≤ ⟪(x t j : Vec d), (ξ : Vec d)⟫_ℝ := fun j hj ↦ by
      have hj_lt : j.val < k.val := Fin.lt_def.mp (Finset.mem_Iio.mp hj)
      have hj_tend :
          Filter.Tendsto (fun t : ℝ ↦ ⟪(x t j : Vec d), (ξ : Vec d)⟫_ℝ) Filter.atTop (𝓝 1) := by
        have hcoe : Filter.Tendsto (fun t : ℝ ↦ (x t j : Vec d)) Filter.atTop (𝓝 (ξ : Vec d)) :=
          continuous_subtype_val.continuousAt.tendsto.comp (hprev j hj_lt)
        simpa [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere ξ] using
          Filter.Tendsto.inner (𝕜 := ℝ) hcoe (tendsto_const_nhds (x := (ξ : Vec d)))
      exact hj_tend.eventually ((lt_mem_nhds (by linarith : 1 - ε' / 2 < 1)).mono fun _ h ↦ h.le)
    obtain ⟨T₀, hT₀⟩ := Filter.eventually_atTop.mp ((Finset.Iio k).eventually_all.mpr hprev_inner)
    let M : ℝ := |β| * ‖matrixToCLM Q‖ * ‖matrixToCLM K‖
    have hexp_bounds : ∀ u v : Sph d,
        Real.exp (-M) ≤ Real.exp (β * ⟪matrixToCLM Q (u : Vec d), matrixToCLM K (v : Vec d)⟫_ℝ) ∧
        Real.exp (β * ⟪matrixToCLM Q (u : Vec d), matrixToCLM K (v : Vec d)⟫_ℝ) ≤ Real.exp M := by
      intro u v
      have habs : |β * ⟪matrixToCLM Q (u : Vec d), matrixToCLM K (v : Vec d)⟫_ℝ| ≤ M := by
        rw [abs_mul]
        calc
          |β| * |⟪matrixToCLM Q (u : Vec d), matrixToCLM K (v : Vec d)⟫_ℝ|
              ≤ |β| * (‖matrixToCLM Q (u : Vec d)‖ * ‖matrixToCLM K (v : Vec d)‖) := by
                gcongr; exact abs_real_inner_le_norm _ _
          _ ≤ |β| * ((‖matrixToCLM Q‖ * ‖(u : Vec d)‖) * (‖matrixToCLM K‖ * ‖(v : Vec d)‖)) := by
                gcongr <;> exact ContinuousLinearMap.le_opNorm _ _
          _ = M := by
                rw [norm_eq_of_mem_sphere u, norm_eq_of_mem_sphere v, mul_one, mul_one, ← mul_assoc]
      exact ⟨Real.exp_le_exp.mpr (abs_le.mp habs).1, Real.exp_le_exp.mpr (abs_le.mp habs).2⟩
    let c : ℝ := (Real.exp (-M) / ((n : ℝ) * Real.exp M)) * (ε' / 2)
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hc_pos : 0 < c := by positivity
    have hderiv_ge : ∀ t : ℝ, T₀ ≤ t → g t ∈ Set.Icc a b → c ≤ deriv g t := by
      intro t ht hgt
      rw [(hg_deriv t).deriv]
      have hgt_abs : |g t| ≤ 1 - ε' := abs_le.mpr ⟨by linarith [hgt.1], by linarith [hgt.2]⟩
      have hterm_ge : ∀ j ∈ Finset.Iio k,
          Real.exp (-M) * (ε' / 2) ≤
            Real.exp (β * ⟪matrixToCLM Q (x t k : Vec d), matrixToCLM K (x t j : Vec d)⟫_ℝ) *
              (⟪(x t j : Vec d), (ξ : Vec d)⟫_ℝ - ⟪(x t j : Vec d), (x t k : Vec d)⟫_ℝ * g t) := by
        intro j hj
        have hmul_le := inner_mul_inner_le_of_norm_one (norm_eq_of_mem_sphere (x t j))
          (norm_eq_of_mem_sphere (x t k)) hgt_abs
        exact mul_le_mul (hexp_bounds (x t k) (x t j)).1 (by linarith [hT₀ t ht j hj])
          (by positivity) (Real.exp_pos _).le
      have hzero_mem : (⟨0, hn⟩ : Fin n) ∈ Finset.Iio k := Finset.mem_Iio.mpr hk
      have hnonneg : ∀ j ∈ Finset.Iio k,
          0 ≤ Real.exp (β * ⟪matrixToCLM Q (x t k : Vec d), matrixToCLM K (x t j : Vec d)⟫_ℝ) *
            (⟪(x t j : Vec d), (ξ : Vec d)⟫_ℝ - ⟪(x t j : Vec d), (x t k : Vec d)⟫_ℝ * g t) :=
        fun j hj ↦ le_trans (by positivity) (hterm_ge j hj)
      have hsum_ge := (hterm_ge ⟨0, hn⟩ hzero_mem).trans (Finset.single_le_sum hnonneg hzero_mem)
      have hZ_pos := causalAttentionZ_pos β Q K (fun i ↦ (x t i : Vec d)) k
      have hZ_le : causalAttentionZ β Q K (fun i ↦ (x t i : Vec d)) k ≤ (n : ℝ) * Real.exp M := by
        rw [causalAttentionZ_def]
        calc
          ∑ j ∈ Finset.Iic k,
              Real.exp (β * ⟪matrixToCLM Q (x t k : Vec d), matrixToCLM K (x t j : Vec d)⟫_ℝ)
              ≤ ∑ _j ∈ Finset.Iic k, Real.exp M :=
                Finset.sum_le_sum fun j _ ↦ (hexp_bounds (x t k) (x t j)).2
          _ = ((Finset.Iic k).card : ℝ) * Real.exp M := by simp [nsmul_eq_mul]
          _ ≤ (n : ℝ) * Real.exp M := by gcongr; simp
      have hinv_ge := inv_anti₀ hZ_pos hZ_le
      calc
        c = ((n : ℝ) * Real.exp M)⁻¹ * (Real.exp (-M) * (ε' / 2)) := by dsimp only [c]; ring
        _ ≤ (causalAttentionZ β Q K (fun i ↦ (x t i : Vec d)) k)⁻¹ * _ :=
              mul_le_mul hinv_ge hsum_ge (by positivity) (inv_nonneg.mpr hZ_pos.le)
    have ht₁ : ∃ t₁ : ℝ, T₀ ≤ t₁ ∧ a ≤ g t₁ := by
      obtain ⟨t₁, ht₁_ge, hdist⟩ := hδ_freq T₀
      refine ⟨t₁, ht₁_ge, ?_⟩
      rw [Real.dist_eq, abs_of_nonneg (by linarith [(hg_bounds t₁).1])] at hdist
      dsimp only [a]; linarith
    obtain ⟨t₂, _, ht₂⟩ :=
      exists_forall_ge_of_hasDerivAt_pos_on_Icc hg_diff hab hc_pos hderiv_ge ht₁
    refine ⟨t₂, fun t ht ↦ ?_⟩
    rw [Real.dist_eq, abs_lt]
    have h1 : b ≤ g t := ht₂ t ht
    have h2 : g t ≤ 1 := (hg_bounds t).2
    dsimp only [b] at h1
    constructor <;> linarith
  exact tendsto_sphere_of_tendsto_inner_one hg_tend

end ScalarAlignment

/-! ### Smooth Cutoff Causal Vector Field, Global Flow, and Unstable Linearization -/

section CutoffFieldAndLinearization

private def unitSphereCutoff (d : ℕ) : Vec d → ℝ :=
  Classical.choose
    (TauCeti.exists_contDiff_cutoff_annulus (E := Vec d) (r := (1 / 2 : ℝ)) (by norm_num) (2 : ℝ))

private lemma unitSphereCutoff_spec (d : ℕ) :
    ContDiff ℝ ∞ (unitSphereCutoff d) ∧
      HasCompactSupport (unitSphereCutoff d) ∧
      (∀ ξ : Vec d, ‖ξ‖ < (1 / 2 : ℝ) / 2 → unitSphereCutoff d ξ = 0) ∧
      ∀ ξ : Vec d, (1 / 2 : ℝ) ≤ ‖ξ‖ → ‖ξ‖ ≤ 2 → unitSphereCutoff d ξ = 1 := by
  have h := Classical.choose_spec
    (TauCeti.exists_contDiff_cutoff_annulus (E := Vec d) (r := (1 / 2 : ℝ)) (by norm_num) (2 : ℝ))
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.2⟩

private lemma tsupport_unitSphereCutoff_subset_compl_zero (d : ℕ) :
    tsupport (unitSphereCutoff d) ⊆ ({0}ᶜ : Set (Vec d)) := by
  intro x hx h0
  rw [mem_singleton_iff] at h0
  subst h0
  have hev : unitSphereCutoff d =ᶠ[𝓝 (0 : Vec d)] 0 := by
    filter_upwards [Metric.ball_mem_nhds (0 : Vec d) (by norm_num : (0 : ℝ) < 1 / 4)] with y hy
    rw [Metric.mem_ball, dist_zero_right] at hy
    exact (unitSphereCutoff_spec d).2.2.1 y (by linarith)
  exact (notMem_tsupport_iff_eventuallyEq.mpr hev) hx

private def cutoffCausalField {d : ℕ} (β : ℝ) (Q K : Matrix (Fin d) (Fin d) ℝ)
    (s : ℕ) (z : Fin (s + 1) → Vec d) : Fin (s + 1) → Vec d :=
  Fin.cons (α := fun _ ↦ Vec d) 0 fun i : Fin s ↦
    (∏ j : Fin (s + 1), unitSphereCutoff d (z j)) • causalAttentionField β Q K 1 z i.succ

@[simp]
private lemma cutoffCausalField_zero {d : ℕ} (β : ℝ) (Q K : Matrix (Fin d) (Fin d) ℝ)
    (s : ℕ) (z : Fin (s + 1) → Vec d) : cutoffCausalField β Q K s z 0 = 0 :=
  Fin.cons_zero _ _

@[simp]
private lemma cutoffCausalField_succ {d : ℕ} (β : ℝ) (Q K : Matrix (Fin d) (Fin d) ℝ)
    (s : ℕ) (z : Fin (s + 1) → Vec d) (i : Fin s) :
    cutoffCausalField β Q K s z i.succ =
      (∏ j : Fin (s + 1), unitSphereCutoff d (z j)) • causalAttentionField β Q K 1 z i.succ :=
  Fin.cons_succ _ _ i

private lemma contDiffOn_causalAttentionField {d m : ℕ} (β : ℝ)
    (Q K : Matrix (Fin d) (Fin d) ℝ) (k : Fin m) :
    ContDiffOn ℝ 1 (fun z : Fin m → Vec d ↦ causalAttentionField β Q K 1 z k)
      (Set.univ.pi fun _ : Fin m ↦ ({0}ᶜ : Set (Vec d))) := by
  let U : Set (Fin m → Vec d) := Set.univ.pi fun _ : Fin m ↦ ({0}ᶜ : Set (Vec d))
  have hcoord : ∀ j : Fin m, ContDiff ℝ 1 (fun z : Fin m → Vec d ↦ z j) :=
    fun j ↦ contDiff_pi.mp contDiff_id j
  have hexp : ∀ j : Fin m, ContDiff ℝ 1 (fun z : Fin m → Vec d ↦
      Real.exp (β * ⟪matrixToCLM Q (z k), matrixToCLM K (z j)⟫_ℝ)) := fun j ↦
    Real.contDiff_exp.comp (contDiff_const.mul
      (((matrixToCLM Q).contDiff.comp (hcoord k)).inner ℝ
        ((matrixToCLM K).contDiff.comp (hcoord j))))
  have hZ : ContDiff ℝ 1 (fun z : Fin m → Vec d ↦ causalAttentionZ β Q K z k) := by
    have heq : (fun z : Fin m → Vec d ↦ causalAttentionZ β Q K z k) =
        fun z ↦ ∑ j ∈ Finset.Iic k,
          Real.exp (β * ⟪matrixToCLM Q (z k), matrixToCLM K (z j)⟫_ℝ) := by
      funext z; exact causalAttentionZ_def β Q K z k
    rw [heq]; exact ContDiff.sum fun j _ ↦ hexp j
  have hV : ContDiff ℝ 1 (fun z : Fin m → Vec d ↦
      (causalAttentionZ β Q K z k)⁻¹ • ∑ j ∈ Finset.Iic k,
        Real.exp (β * ⟪matrixToCLM Q (z k), matrixToCLM K (z j)⟫_ℝ) •
          matrixToCLM (1 : Matrix (Fin d) (Fin d) ℝ) (z j)) :=
    (hZ.inv fun z ↦ (causalAttentionZ_pos β Q K z k).ne').smul
      (ContDiff.sum fun j _ ↦
        (hexp j).smul ((matrixToCLM (1 : Matrix (Fin d) (Fin d) ℝ)).contDiff.comp (hcoord j)))
  have hdiv : ContDiffOn ℝ 1
      (fun z : Fin m → Vec d ↦
        ⟪z k, (causalAttentionZ β Q K z k)⁻¹ • ∑ j ∈ Finset.Iic k,
            Real.exp (β * ⟪matrixToCLM Q (z k), matrixToCLM K (z j)⟫_ℝ) •
              matrixToCLM (1 : Matrix (Fin d) (Fin d) ℝ) (z j)⟫_ℝ / ‖z k‖ ^ 2) U :=
    (((hcoord k).inner ℝ hV).contDiffOn).div ((contDiff_norm_sq ℝ).comp (hcoord k)).contDiffOn
      fun z hz ↦ pow_ne_zero 2 (norm_ne_zero_iff.mpr (hz k trivial))
  have heq_field : (fun z : Fin m → Vec d ↦ causalAttentionField β Q K 1 z k) =
      fun z ↦
        ((causalAttentionZ β Q K z k)⁻¹ • ∑ j ∈ Finset.Iic k,
            Real.exp (β * ⟪matrixToCLM Q (z k), matrixToCLM K (z j)⟫_ℝ) •
              matrixToCLM (1 : Matrix (Fin d) (Fin d) ℝ) (z j)) -
        (⟪z k, (causalAttentionZ β Q K z k)⁻¹ • ∑ j ∈ Finset.Iic k,
            Real.exp (β * ⟪matrixToCLM Q (z k), matrixToCLM K (z j)⟫_ℝ) •
              matrixToCLM (1 : Matrix (Fin d) (Fin d) ℝ) (z j)⟫_ℝ / ‖z k‖ ^ 2) • z k := by
    funext z; rw [causalAttentionField_def, tangentProj_def]
  rw [heq_field]
  exact hV.contDiffOn.sub (hdiv.smul (hcoord k).contDiffOn)

private lemma contDiff_cutoffCausalField {d : ℕ} (β : ℝ) (Q K : Matrix (Fin d) (Fin d) ℝ)
    (s : ℕ) : ContDiff ℝ 1 (cutoffCausalField β Q K s) := by
  let U : Set (Fin (s + 1) → Vec d) := Set.univ.pi fun _ : Fin (s + 1) ↦ ({0}ᶜ : Set (Vec d))
  have hU_open : IsOpen U := isOpen_set_pi finite_univ fun _ _ ↦ isOpen_compl_singleton
  let ψ : (Fin (s + 1) → Vec d) → ℝ := fun z ↦ ∏ j : Fin (s + 1), unitSphereCutoff d (z j)
  have hψ_cd : ContDiff ℝ 1 ψ :=
    contDiff_prod fun j _ ↦
      ((unitSphereCutoff_spec d).1.of_le (by simp)).comp (contDiff_pi.mp contDiff_id j)
  have hKset_closed : IsClosed (Set.univ.pi fun _ : Fin (s + 1) ↦ tsupport (unitSphereCutoff d)) :=
    isClosed_set_pi fun _ _ ↦ isClosed_tsupport _
  have hsupp_sub : Function.support ψ ⊆
      Set.univ.pi fun _ : Fin (s + 1) ↦ tsupport (unitSphereCutoff d) := by
    intro z hz j _
    rw [Function.mem_support] at hz
    exact subset_tsupport _ fun h0 ↦ hz (Finset.prod_eq_zero (Finset.mem_univ j) h0)
  have hψ_tsupp : tsupport ψ ⊆ U :=
    (closure_minimal hsupp_sub hKset_closed).trans
      fun _ hz j _ ↦ tsupport_unitSphereCutoff_subset_compl_zero d (hz j trivial)
  refine contDiff_pi.mpr fun j ↦ Fin.cases ?_ (fun i ↦ ?_) j
  · simpa only [cutoffCausalField_zero] using contDiff_const
  · simpa only [cutoffCausalField_succ] using
      (contDiffOn_causalAttentionField β Q K i.succ).contDiff_smul_of_tsupport_subset
        hU_open hψ_cd.contDiffOn hψ_tsupp

private lemma hasCompactSupport_cutoffCausalField {d : ℕ} (β : ℝ)
    (Q K : Matrix (Fin d) (Fin d) ℝ) (s : ℕ) :
    HasCompactSupport (cutoffCausalField β Q K s) := by
  have hKset_cpt : IsCompact (Set.univ.pi fun _ : Fin (s + 1) ↦ tsupport (unitSphereCutoff d)) :=
    isCompact_univ_pi fun _ ↦ (unitSphereCutoff_spec d).2.1.isCompact
  refine HasCompactSupport.of_support_subset_isCompact hKset_cpt fun z hz j _ ↦ ?_
  by_contra hj
  have hprod : (∏ l : Fin (s + 1), unitSphereCutoff d (z l)) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ j) (image_eq_zero_of_notMem_tsupport hj)
  refine hz (funext fun l ↦ Fin.cases (cutoffCausalField_zero β Q K s z) (fun i ↦ ?_) l)
  simp only [cutoffCausalField_succ, hprod, zero_smul, Pi.zero_apply]

private def cutoffCausalLipConst {d : ℕ} (β : ℝ)
    (Q K : Matrix (Fin d) (Fin d) ℝ) (s : ℕ) : ℝ≥0 :=
  Classical.choose
    ((contDiff_cutoffCausalField β Q K s).lipschitzWith_of_hasCompactSupport
      (hasCompactSupport_cutoffCausalField β Q K s) one_ne_zero)

private lemma lipschitzWith_cutoffCausalField {d : ℕ} (β : ℝ)
    (Q K : Matrix (Fin d) (Fin d) ℝ) (s : ℕ) :
    LipschitzWith (cutoffCausalLipConst β Q K s) (cutoffCausalField β Q K s) :=
  Classical.choose_spec
    ((contDiff_cutoffCausalField β Q K s).lipschitzWith_of_hasCompactSupport
      (hasCompactSupport_cutoffCausalField β Q K s) one_ne_zero)

private def cutoffCausalFlow {d : ℕ} (β : ℝ)
    (Q K : Matrix (Fin d) (Fin d) ℝ) (s : ℕ) : Flow ℝ (Fin (s + 1) → Vec d) :=
  TauCeti.flowOfLipschitz (cutoffCausalField β Q K s) (lipschitzWith_cutoffCausalField β Q K s)

private lemma cutoffCausalFlow_zero_coord {d : ℕ} (β : ℝ)
    (Q K : Matrix (Fin d) (Fin d) ℝ) (s : ℕ) (t : ℝ) (z : Fin (s + 1) → Vec d) :
    cutoffCausalFlow β Q K s t z 0 = z 0 := by
  have hderiv : ∀ r : ℝ, HasDerivAt (fun u : ℝ ↦ cutoffCausalFlow β Q K s u z 0) 0 r := fun r ↦ by
    have h := (hasDerivAt_pi.mp (TauCeti.hasDerivAt_flowOfLipschitz
      (lipschitzWith_cutoffCausalField β Q K s) z r)) 0
    simpa only [cutoffCausalFlow, cutoffCausalField_zero] using h
  have hconst := is_const_of_deriv_eq_zero (fun r ↦ (hderiv r).differentiableAt)
    (fun r ↦ (hderiv r).deriv) t 0
  simpa only [cutoffCausalFlow, Flow.map_zero_apply] using hconst

private def fixedFirstCausalField {d : ℕ} (β : ℝ)
    (Q K : Matrix (Fin d) (Fin d) ℝ) (s : ℕ) (ξ : Sph d) (y : Fin s → Vec d) : Fin s → Vec d :=
  fun i ↦ cutoffCausalField β Q K s (consVec (ξ : Vec d) y) i.succ

private lemma contDiff_fixedFirstCausalField {d : ℕ} (β : ℝ)
    (Q K : Matrix (Fin d) (Fin d) ℝ) (s : ℕ) (ξ : Sph d) :
    ContDiff ℝ 1 (fixedFirstCausalField β Q K s ξ) := by
  have hcons : ContDiff ℝ 1 (fun y : Fin s → Vec d ↦ consVec (ξ : Vec d) y) := by
    refine contDiff_pi.mpr fun j ↦ Fin.cases ?_ (fun i ↦ ?_) j
    · simpa only [consVec_zero] using contDiff_const
    · simpa only [consVec_succ] using contDiff_apply ℝ (fun _ : Fin s ↦ Vec d) i
  exact contDiff_pi.mpr fun i ↦
    (contDiff_pi.mp (contDiff_cutoffCausalField β Q K s) i.succ).comp hcons

private lemma lipschitzWith_fixedFirstCausalField {d : ℕ} (β : ℝ)
    (Q K : Matrix (Fin d) (Fin d) ℝ) (s : ℕ) (ξ : Sph d) :
    LipschitzWith (cutoffCausalLipConst β Q K s) (fixedFirstCausalField β Q K s ξ) := by
  refine LipschitzWith.of_dist_le_mul fun y₁ y₂ ↦ ?_
  rw [dist_pi_le_iff (by positivity)]
  intro i
  calc
    dist (fixedFirstCausalField β Q K s ξ y₁ i) (fixedFirstCausalField β Q K s ξ y₂ i)
        ≤ dist (cutoffCausalField β Q K s (consVec (ξ : Vec d) y₁))
            (cutoffCausalField β Q K s (consVec (ξ : Vec d) y₂)) :=
          dist_le_pi_dist _ _ i.succ
    _ ≤ (cutoffCausalLipConst β Q K s : ℝ) *
          dist (consVec (ξ : Vec d) y₁) (consVec (ξ : Vec d) y₂) :=
          (lipschitzWith_cutoffCausalField β Q K s).dist_le_mul _ _
    _ ≤ (cutoffCausalLipConst β Q K s : ℝ) * dist y₁ y₂ := by
          gcongr
          rw [dist_pi_le_iff (dist_nonneg : 0 ≤ dist y₁ y₂)]
          intro j
          refine Fin.cases ?_ (fun m ↦ ?_) j
          · simp [consVec_zero, dist_self, dist_nonneg]
          · simpa [consVec_succ] using dist_le_pi_dist y₁ y₂ m

private lemma flowOfLipschitz_fixedFirstCausalField_eq {d : ℕ} (β : ℝ)
    (Q K : Matrix (Fin d) (Fin d) ℝ) (s : ℕ) (ξ : Sph d) (t : ℝ) (y : Fin s → Vec d) :
    TauCeti.flowOfLipschitz (fixedFirstCausalField β Q K s ξ)
        (lipschitzWith_fixedFirstCausalField β Q K s ξ) t y =
      fun i : Fin s ↦ cutoffCausalFlow β Q K s t (consVec (ξ : Vec d) y) i.succ := by
  let γ : ℝ → Fin s → Vec d := fun r i ↦ cutoffCausalFlow β Q K s r (consVec (ξ : Vec d) y) i.succ
  have hcons_γ : ∀ r : ℝ,
      consVec (ξ : Vec d) (γ r) = cutoffCausalFlow β Q K s r (consVec (ξ : Vec d) y) := by
    intro r; funext j
    refine Fin.cases ?_ (fun i ↦ rfl) j
    rw [consVec_zero]
    exact (cutoffCausalFlow_zero_coord β Q K s r (consVec (ξ : Vec d) y)).symm
  have hγ_deriv : ∀ r : ℝ, HasDerivAt γ (fixedFirstCausalField β Q K s ξ (γ r)) r := fun r ↦
    hasDerivAt_pi.mpr fun i ↦ by
      have h := (hasDerivAt_pi.mp (TauCeti.hasDerivAt_flowOfLipschitz
        (lipschitzWith_cutoffCausalField β Q K s) (consVec (ξ : Vec d) y) r)) i.succ
      dsimp only [fixedFirstCausalField]
      rw [hcons_γ r]
      exact h
  have hγ_eq :=
    TauCeti.eq_flowOfLipschitz (lipschitzWith_fixedFirstCausalField β Q K s ξ) hγ_deriv t
  have hγ0 : γ 0 = y := funext fun i ↦ by
    dsimp only [γ, cutoffCausalFlow]; rw [Flow.map_zero_apply, consVec_succ]
  rw [hγ0] at hγ_eq
  exact hγ_eq.symm

private lemma inner_fixedFirstCausalField_self {d : ℕ} (β : ℝ)
    (Q K : Matrix (Fin d) (Fin d) ℝ) (s : ℕ) (ξ : Sph d) (y : Fin s → Vec d) (i : Fin s) :
    ⟪fixedFirstCausalField β Q K s ξ y i, y i⟫_ℝ = 0 := by
  dsimp only [fixedFirstCausalField]
  rw [cutoffCausalField_succ, inner_smul_left, causalAttentionField_def, consVec_succ,
    inner_tangentProj_self, mul_zero]

private lemma fixedFirstCausalField_sphere {d : ℕ} (β : ℝ)
    (Q K : Matrix (Fin d) (Fin d) ℝ) (s : ℕ) (ξ : Sph d) (t : ℝ) (y : Fin s → Vec d)
    (hy : ∀ i : Fin s, ‖y i‖ = 1) :
    ∀ i : Fin s, ‖TauCeti.flowOfLipschitz (fixedFirstCausalField β Q K s ξ)
      (lipschitzWith_fixedFirstCausalField β Q K s ξ) t y i‖ = 1 := by
  intro i
  let γ : ℝ → Vec d := fun r ↦
    TauCeti.flowOfLipschitz (fixedFirstCausalField β Q K s ξ)
      (lipschitzWith_fixedFirstCausalField β Q K s ξ) r y i
  have hγ_deriv : ∀ r : ℝ, HasDerivAt γ (fixedFirstCausalField β Q K s ξ
      (TauCeti.flowOfLipschitz (fixedFirstCausalField β Q K s ξ)
        (lipschitzWith_fixedFirstCausalField β Q K s ξ) r y) i) r := fun r ↦
    (hasDerivAt_pi.mp (TauCeti.hasDerivAt_flowOfLipschitz
      (lipschitzWith_fixedFirstCausalField β Q K s ξ) y r)) i
  have hnorm_deriv : ∀ r : ℝ, HasDerivAt (fun u : ℝ ↦ ‖γ u‖ ^ 2) 0 r := fun r ↦ by
    have heq : (fun u : ℝ ↦ ‖γ u‖ ^ 2) = fun u : ℝ ↦ ⟪γ u, γ u⟫_ℝ :=
      funext fun u ↦ (real_inner_self_eq_norm_sq (γ u)).symm
    rw [heq]; convert (hγ_deriv r).inner ℝ (hγ_deriv r) using 1
    rw [real_inner_comm _ (γ r), inner_fixedFirstCausalField_self, zero_add]
  have hconst := is_const_of_deriv_eq_zero (fun r ↦ (hnorm_deriv r).differentiableAt)
    (fun r ↦ (hnorm_deriv r).deriv) t 0
  have hγ0 : ‖γ 0‖ = 1 := by dsimp only [γ]; rw [Flow.map_zero_apply]; exact hy i
  rw [hγ0, one_pow] at hconst
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (hconst.trans (one_pow 2).symm)

private lemma fixedFirstCausalField_eq_field_of_bounds {d : ℕ} (β : ℝ)
    (Q K : Matrix (Fin d) (Fin d) ℝ) (s : ℕ) (ξ : Sph d) {y : Fin s → Vec d}
    (hy : ∀ i : Fin s, 1 / 2 ≤ ‖y i‖ ∧ ‖y i‖ ≤ 2) (i : Fin s) :
    fixedFirstCausalField β Q K s ξ y i =
      causalAttentionField β Q K 1 (consVec (ξ : Vec d) y) i.succ := by
  dsimp only [fixedFirstCausalField]
  rw [cutoffCausalField_succ]
  have hprod : (∏ j : Fin (s + 1), unitSphereCutoff d (consVec (ξ : Vec d) y j)) = 1 := by
    refine Finset.prod_eq_one fun j _ ↦ Fin.cases ?_ (fun m ↦ ?_) j
    · rw [consVec_zero]
      exact (unitSphereCutoff_spec d).2.2.2 (ξ : Vec d)
        (by norm_num [norm_eq_of_mem_sphere ξ]) (by norm_num [norm_eq_of_mem_sphere ξ])
    · rw [consVec_succ]
      exact (unitSphereCutoff_spec d).2.2.2 (y m) (hy m).1 (hy m).2
  rw [hprod, one_smul]

private lemma fixedFirstCausalField_eventuallyEq_field {d : ℕ} (β : ℝ)
    (Q K : Matrix (Fin d) (Fin d) ℝ) (s : ℕ) (ξ : Sph d) (p : Fin s → Sph d) :
    fixedFirstCausalField β Q K s ξ =ᶠ[𝓝 (fun i ↦ (p i : Vec d))]
      fun y i ↦ causalAttentionField β Q K 1 (consVec (ξ : Vec d) y) i.succ := by
  let V : Set (Fin s → Vec d) := Set.univ.pi fun _ : Fin s ↦ {u : Vec d | 1 / 2 < ‖u‖ ∧ ‖u‖ < 2}
  have hV_open : IsOpen V := isOpen_set_pi finite_univ fun _ _ ↦
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have hp_mem : (fun i ↦ (p i : Vec d)) ∈ V := fun i _ ↦ by
    rw [Set.mem_ofPred_eq, norm_eq_of_mem_sphere (p i)]; norm_num
  filter_upwards [hV_open.mem_nhds hp_mem] with y hy
  exact funext fun i ↦ fixedFirstCausalField_eq_field_of_bounds β Q K s ξ
    (fun m ↦ ⟨(hy m trivial).1.le, (hy m trivial).2.le⟩) i

private def antipodalLastEquilibrium {E : Type*} [NormedAddCommGroup E]
    (s : ℕ) (ξ : Metric.sphere (0 : E) 1) : Fin s → Metric.sphere (0 : E) 1 :=
  fun i ↦ if i.val = s - 1 then -ξ else ξ

private lemma tangentProj_neg_left {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x y : E) : tangentProj (-x) y = tangentProj x y := by
  simp only [tangentProj_def, inner_neg_left, norm_neg, neg_div, neg_smul, smul_neg, neg_neg]

private lemma tangentProj_add {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x y₁ y₂ : E) : tangentProj x (y₁ + y₂) = tangentProj x y₁ + tangentProj x y₂ := by
  simp only [tangentProj_def, inner_add_right, add_div, add_smul]; abel

private lemma tangentProj_smul {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x y : E) (c : ℝ) : tangentProj x (c • y) = c • tangentProj x y := by
  simp only [tangentProj_def, inner_smul_right, smul_sub, smul_smul]; congr 2; ring

private lemma tangentProj_sum {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (t : Finset ι) (x : E) (f : ι → E) :
    tangentProj x (∑ j ∈ t, f j) = ∑ j ∈ t, tangentProj x (f j) := by
  simp only [tangentProj_def, inner_sum, Finset.sum_div, Finset.sum_smul, Finset.sum_sub_distrib]

private lemma fixedFirstCausalField_antipodalLastEquilibrium {d : ℕ} (β : ℝ)
    (Q K : Matrix (Fin d) (Fin d) ℝ) (s : ℕ) (ξ : Sph d) :
    fixedFirstCausalField β Q K s ξ (fun i ↦ (antipodalLastEquilibrium s ξ i : Vec d)) = 0 := by
  let p := antipodalLastEquilibrium s ξ
  let p₀ : Fin s → Vec d := fun i ↦ (p i : Vec d)
  funext i
  rw [fixedFirstCausalField_eq_field_of_bounds β Q K s ξ
    (fun m ↦ by norm_num [p₀, norm_eq_of_mem_sphere (p m)]) i,
    causalAttentionField_def, consVec_succ, tangentProj_smul, tangentProj_sum]
  refine smul_eq_zero_of_right _ (Finset.sum_eq_zero fun j _ ↦ ?_)
  rw [matrixToCLM_one, ContinuousLinearMap.id_apply, tangentProj_smul]
  refine smul_eq_zero_of_right _ ?_
  change tangentProj (p₀ i) (consVec (ξ : Vec d) p₀ j) = 0
  have hp_eq : p₀ i = (ξ : Vec d) ∨ p₀ i = -(ξ : Vec d) := by
    dsimp only [p₀, p, antipodalLastEquilibrium]; split_ifs <;> simp
  have hcons_eq : consVec (ξ : Vec d) p₀ j = (ξ : Vec d) ∨
      consVec (ξ : Vec d) p₀ j = -(ξ : Vec d) := by
    refine Fin.cases (Or.inl rfl) (fun m ↦ ?_) j
    rw [consVec_succ]; dsimp only [p₀, p, antipodalLastEquilibrium]; split_ifs <;> simp
  rcases hp_eq with hi | hi <;> rcases hcons_eq with hj | hj <;> rw [hi, hj]
  · exact tangentProj_self _
  · rw [show -(ξ : Vec d) = (-1 : ℝ) • (ξ : Vec d) by simp, tangentProj_smul,
      tangentProj_self, smul_zero]
  · rw [tangentProj_neg_left, tangentProj_self]
  · exact tangentProj_self _

private lemma fderiv_fixedFirstCausalField_mem_tangent {d : ℕ} (β : ℝ)
    (Q K : Matrix (Fin d) (Fin d) ℝ) (s : ℕ) (ξ : Sph d) :
    ∀ v ∈ Dynamics.sphereProdTangentSubspace (antipodalLastEquilibrium s ξ),
      fderiv ℝ (fixedFirstCausalField β Q K s ξ)
          (fun i ↦ (antipodalLastEquilibrium s ξ i : Vec d)) v ∈
        Dynamics.sphereProdTangentSubspace (antipodalLastEquilibrium s ξ) := by
  let p₀ : Fin s → Vec d := fun i ↦ (antipodalLastEquilibrium s ξ i : Vec d)
  intro v _ i
  change ⟪fderiv ℝ (fixedFirstCausalField β Q K s ξ) p₀ v i, p₀ i⟫_ℝ = 0
  have hfd : HasFDerivAt (fixedFirstCausalField β Q K s ξ)
      (fderiv ℝ (fixedFirstCausalField β Q K s ξ) p₀) (p₀ + (0 : ℝ) • v) := by
    simpa only [zero_smul, add_zero] using
      ((contDiff_fixedFirstCausalField β Q K s ξ).differentiable one_ne_zero p₀).hasFDerivAt
  have hray : HasDerivAt (fun t : ℝ ↦ p₀ + t • v) v (0 : ℝ) := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add p₀
  have hcomp_i : HasDerivAt (fun t : ℝ ↦ fixedFirstCausalField β Q K s ξ (p₀ + t • v) i)
      (fderiv ℝ (fixedFirstCausalField β Q K s ξ) p₀ v i) 0 :=
    (hasDerivAt_pi.mp (hfd.comp_hasDerivAt (0 : ℝ) hray)) i
  have hright_i : HasDerivAt (fun t : ℝ ↦ p₀ i + t • v i) (v i) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (v i)).const_add (p₀ i)
  have hzero_deriv : HasDerivAt
      (fun t : ℝ ↦ ⟪fixedFirstCausalField β Q K s ξ (p₀ + t • v) i, p₀ i + t • v i⟫_ℝ) 0 0 := by
    have hfun :
        (fun t : ℝ ↦ ⟪fixedFirstCausalField β Q K s ξ (p₀ + t • v) i, p₀ i + t • v i⟫_ℝ) =
        fun _ ↦ (0 : ℝ) :=
      funext fun t ↦ inner_fixedFirstCausalField_self β Q K s ξ (p₀ + t • v) i
    rw [hfun]; exact hasDerivAt_const 0 0
  have heq := (hcomp_i.inner ℝ hright_i).unique hzero_deriv
  have hfp : fixedFirstCausalField β Q K s ξ p₀ i = 0 :=
    congr_fun (fixedFirstCausalField_antipodalLastEquilibrium β Q K s ξ) i
  simp only [zero_smul, add_zero, hfp, inner_zero_left, zero_add] at heq
  exact heq

private lemma hasDerivAt_inv_one_add_sq_mul (a : ℝ) :
    HasDerivAt (fun t : ℝ ↦ (1 + t ^ 2 * a)⁻¹) 0 0 := by
  have hsq : HasDerivAt (fun t : ℝ ↦ 1 + t ^ 2 * a) 0 0 := by
    simpa using ((hasDerivAt_pow 2 (0 : ℝ)).mul_const a).const_add 1
  exact (hsq.inv (by norm_num : 1 + (0 : ℝ) ^ 2 * a ≠ 0)).congr_deriv (by simp)

private lemma hasDerivAt_t_mul_inv_one_add_sq_mul (a : ℝ) :
    HasDerivAt (fun t : ℝ ↦ t * (1 + t ^ 2 * a)⁻¹) 1 0 :=
  ((hasDerivAt_id (0 : ℝ)).mul (hasDerivAt_inv_one_add_sq_mul a)).congr_deriv (by simp)

private lemma exists_unstable_eigenvalue_antipodalLastEquilibrium {d : ℕ} (hd : 2 ≤ d)
    (β : ℝ) (Q K : Matrix (Fin d) (Fin d) ℝ) {s : ℕ} (hs : 1 ≤ s) (ξ : Sph d)
    (hTp : ∀ v ∈ Dynamics.sphereProdTangentSubspace (antipodalLastEquilibrium s ξ),
      fderiv ℝ (fixedFirstCausalField β Q K s ξ)
          (fun i ↦ (antipodalLastEquilibrium s ξ i : Vec d)) v ∈
        Dynamics.sphereProdTangentSubspace (antipodalLastEquilibrium s ξ)) :
    ∃ z : ℂ, Polynomial.aeval z
      ((fderiv ℝ (fixedFirstCausalField β Q K s ξ)
        (fun i ↦ (antipodalLastEquilibrium s ξ i : Vec d))).toLinearMap.restrict hTp).charpoly =
        0 ∧ 0 < z.re := by
  let p := antipodalLastEquilibrium s ξ
  let p₀ : Fin s → Vec d := fun i ↦ (p i : Vec d)
  have hfinE : Module.finrank ℝ (Vec d) = (d - 1) + 1 := by
    rw [finrank_euclideanSpace_fin]; omega
  let +nondep hFact : Fact (Module.finrank ℝ (Vec d) = (d - 1) + 1) := ⟨hfinE⟩
  have hfin_orth : Module.finrank ℝ (ℝ ∙ (ξ : Vec d))ᗮ = d - 1 :=
    Submodule.finrank_orthogonal_span_singleton (ne_zero_of_mem_unit_sphere ξ)
  have horth_pos : 0 < Module.finrank ℝ (ℝ ∙ (ξ : Vec d))ᗮ := by rw [hfin_orth]; omega
  let +nondep horth_nontriv : Nontrivial (ℝ ∙ (ξ : Vec d))ᗮ :=
    Module.nontrivial_of_finrank_pos horth_pos
  obtain ⟨u_sub, hu_ne⟩ := exists_ne (0 : (ℝ ∙ (ξ : Vec d))ᗮ)
  let u : Vec d := u_sub.1
  have hu_nz : u ≠ 0 := fun h ↦ hu_ne (Subtype.ext h)
  have hu_orth : ⟪u, (ξ : Vec d)⟫_ℝ = 0 :=
    Submodule.mem_orthogonal_singleton_iff_inner_left.mp u_sub.2
  let lastIdx : Fin s := ⟨s - 1, by omega⟩
  let v : Fin s → Vec d := Function.update 0 lastIdx u
  have hv_mem : v ∈ Dynamics.sphereProdTangentSubspace p := fun i ↦ by
    by_cases hi : i = lastIdx
    · subst hi
      have hpi : (p lastIdx : Vec d) = -(ξ : Vec d) := by
        simp [p, antipodalLastEquilibrium, lastIdx]
      simp only [v, Function.update_self, hpi, inner_neg_right, hu_orth, neg_zero]
    · simp only [v, Function.update_of_ne hi, Pi.zero_apply, inner_zero_left]
  have hv_nz : v ≠ 0 := fun h ↦ hu_nz (by simpa [v] using congr_fun h lastIdx)
  let aξ0 : ℝ := Real.exp (β * ⟪matrixToCLM Q (-(ξ : Vec d)), matrixToCLM K (ξ : Vec d)⟫_ℝ)
  let alast0 : ℝ := Real.exp (β * ⟪matrixToCLM Q (-(ξ : Vec d)), matrixToCLM K (-(ξ : Vec d))⟫_ℝ)
  let w_s : ℝ := ((s : ℝ) * aξ0) / ((s : ℝ) * aξ0 + alast0)
  have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hs
  have hws_pos : 0 < w_s :=
    div_pos (mul_pos hs_pos (Real.exp_pos _))
      (add_pos (mul_pos hs_pos (Real.exp_pos _)) (Real.exp_pos _))
  have hderiv_eig : fderiv ℝ (fixedFirstCausalField β Q K s ξ) p₀ v = w_s • v := by
    have hfd : HasFDerivAt (fixedFirstCausalField β Q K s ξ)
        (fderiv ℝ (fixedFirstCausalField β Q K s ξ) p₀) (p₀ + (0 : ℝ) • v) := by
      simpa only [zero_smul, add_zero] using
        ((contDiff_fixedFirstCausalField β Q K s ξ).differentiable one_ne_zero p₀).hasFDerivAt
    have hray : HasDerivAt (fun t : ℝ ↦ p₀ + t • v) v (0 : ℝ) := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add p₀
    have h_lhs := hfd.comp_hasDerivAt (0 : ℝ) hray
    have h_ev : (fun t : ℝ ↦ fixedFirstCausalField β Q K s ξ (p₀ + t • v)) =ᶠ[𝓝 (0 : ℝ)]
        fun t i ↦ causalAttentionField β Q K 1 (consVec (ξ : Vec d) (p₀ + t • v)) i.succ := by
      have hcont : ContinuousAt (fun t : ℝ ↦ p₀ + t • v) 0 := by fun_prop
      have hev := fixedFirstCausalField_eventuallyEq_field β Q K s ξ p
      have h0 : p₀ + (0 : ℝ) • v = fun i ↦ (p i : Vec d) := by simp [p₀]
      rw [← h0] at hev
      exact hcont.tendsto hev
    have h_rhs : HasDerivAt (fun t : ℝ ↦ fixedFirstCausalField β Q K s ξ (p₀ + t • v))
        (w_s • v) 0 := by
      refine (hasDerivAt_pi.mpr fun i ↦ ?_).congr_of_eventuallyEq h_ev
      by_cases hi : i = lastIdx
      · subst hi
        let γ : ℝ → Vec d := fun t ↦ -(ξ : Vec d) + t • u
        have hγ_eq : ∀ t : ℝ, (p₀ + t • v) lastIdx = γ t := fun t ↦ by
          simp only [Pi.add_apply, Pi.smul_apply, v, Function.update_self, p₀, p,
            antipodalLastEquilibrium, lastIdx, ↓reduceIte, γ]
          rfl
        have hlast_eq : lastIdx.succ = Fin.last s := by ext; simp [lastIdx]; omega
        have hcons_other : ∀ (t : ℝ) (j : Fin (s + 1)),
            j ≠ Fin.last s → consVec (ξ : Vec d) (p₀ + t • v) j = (ξ : Vec d) := by
          intro t j hj
          cases j using Fin.cases with
          | zero => rfl
          | succ m =>
            have hm_ne : m ≠ lastIdx := fun hm ↦ hj (by rw [hm, hlast_eq])
            have hm_val : m.val ≠ s - 1 := fun hval ↦ hm_ne (Fin.ext hval)
            simp only [consVec_succ, Pi.add_apply, Pi.smul_apply, p₀, p, antipodalLastEquilibrium,
              hm_val, ↓reduceIte, v, Function.update_of_ne hm_ne, Pi.zero_apply, smul_zero,
              add_zero]
        let aξ : ℝ → ℝ := fun t ↦
          Real.exp (β * ⟪matrixToCLM Q (γ t), matrixToCLM K (ξ : Vec d)⟫_ℝ)
        let alast : ℝ → ℝ := fun t ↦
          Real.exp (β * ⟪matrixToCLM Q (γ t), matrixToCLM K (γ t)⟫_ℝ)
        let W : ℝ → ℝ := fun t ↦ ((s : ℝ) * aξ t) / ((s : ℝ) * aξ t + alast t)
        have hnorm_γ : ∀ t : ℝ, ‖γ t‖ ^ 2 = 1 + t ^ 2 * ‖u‖ ^ 2 := fun t ↦ by
          have h1 : ⟪-(ξ : Vec d), u⟫_ℝ = 0 := by
            rw [inner_neg_left, real_inner_comm, hu_orth, neg_zero]
          have h2 : ⟪u, -(ξ : Vec d)⟫_ℝ = 0 := by rw [inner_neg_right, hu_orth, neg_zero]
          rw [← real_inner_self_eq_norm_sq]; dsimp only [γ]
          rw [inner_add_left, inner_add_right, inner_add_right, inner_neg_left, inner_neg_right,
            neg_neg, real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere ξ, one_pow,
            inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
            RCLike.conj_to_real, h1, h2, real_inner_self_eq_norm_sq]
          ring
        have hinner_γξ : ∀ t : ℝ, ⟪γ t, (ξ : Vec d)⟫_ℝ = -1 := fun t ↦ by
          dsimp only [γ]
          rw [inner_add_left, inner_neg_left, inner_smul_left, real_inner_self_eq_norm_sq,
            norm_eq_of_mem_sphere ξ, hu_orth]
          ring
        have hfield_eq : ∀ t : ℝ,
            causalAttentionField β Q K 1 (consVec (ξ : Vec d) (p₀ + t • v)) lastIdx.succ =
              W t • ((1 - (1 + t ^ 2 * ‖u‖ ^ 2)⁻¹) • (ξ : Vec d) +
                (t * (1 + t ^ 2 * ‖u‖ ^ 2)⁻¹) • u) := by
          intro t
          rw [causalAttentionField_def, consVec_succ, hγ_eq t]
          have hIic_univ : Finset.Iic lastIdx.succ = Finset.univ := by
            ext j; simp only [Finset.mem_Iic, Finset.mem_univ, iff_true, hlast_eq]
            exact Fin.le_last j
          have hcard : (Finset.univ.erase (Fin.last s) : Finset (Fin (s + 1))).card = s := by
            rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin,
              Nat.add_sub_cancel]
          have hsum_const : ∀ {M : Type} [AddCommMonoid M] (g : Vec d → M),
              ∑ j ∈ Finset.univ.erase (Fin.last s), g (consVec (ξ : Vec d) (p₀ + t • v) j) =
                s • g (ξ : Vec d) := fun g ↦ by
            have hcongr : ∑ j ∈ Finset.univ.erase (Fin.last s),
                g (consVec (ξ : Vec d) (p₀ + t • v) j) =
                ∑ _j ∈ Finset.univ.erase (Fin.last s), g (ξ : Vec d) :=
              Finset.sum_congr rfl fun j hj ↦ by
                rw [hcons_other t j (Finset.mem_erase.mp hj).1]
            rw [hcongr, Finset.sum_const, hcard]
          have hZ_eq : causalAttentionZ β Q K (consVec (ξ : Vec d) (p₀ + t • v)) lastIdx.succ =
              (s : ℝ) * aξ t + alast t := by
            rw [causalAttentionZ_def, hIic_univ, hlast_eq,
              ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (Fin.last s)),
              ← hlast_eq, consVec_succ, hγ_eq t, hlast_eq]
            rw [hsum_const fun z ↦ Real.exp (β * ⟪matrixToCLM Q (γ t), matrixToCLM K z⟫_ℝ),
              nsmul_eq_mul]
            dsimp only [aξ, alast]; ring
          have hS_eq :
              ∑ j ∈ Finset.Iic lastIdx.succ,
                Real.exp (β * ⟪matrixToCLM Q (γ t),
                  matrixToCLM K (consVec (ξ : Vec d) (p₀ + t • v) j)⟫_ℝ) •
                  matrixToCLM (1 : Matrix (Fin d) (Fin d) ℝ)
                    (consVec (ξ : Vec d) (p₀ + t • v) j) =
              ((s : ℝ) * aξ t) • (ξ : Vec d) + alast t • γ t := by
            rw [hIic_univ,
              ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (Fin.last s))]
            simp only [matrixToCLM_one, ContinuousLinearMap.id_apply]
            rw [← hlast_eq, consVec_succ, hγ_eq t, hlast_eq]
            rw [hsum_const fun z ↦ Real.exp (β * ⟪matrixToCLM Q (γ t), matrixToCLM K z⟫_ℝ) • z,
              ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
            dsimp only [aξ, alast]; abel
          rw [hZ_eq, hS_eq, tangentProj_smul, tangentProj_add, tangentProj_smul, tangentProj_smul,
            tangentProj_self, smul_zero, add_zero, smul_smul,
            show ((s : ℝ) * aξ t + alast t)⁻¹ * ((s : ℝ) * aξ t) = W t from by
              dsimp only [W]; ring]
          congr 1
          rw [tangentProj_def, hinner_γξ t, hnorm_γ t, neg_div, one_div]
          dsimp only [γ]; module
        have hγ_cd : Differentiable ℝ γ :=
          (differentiable_const _).add (differentiable_id.smul_const u)
        have haξ_diff : DifferentiableAt ℝ aξ 0 :=
          ((Real.differentiable_exp).comp ((differentiable_const _).mul
            (((matrixToCLM Q).differentiable.comp hγ_cd).inner ℝ (differentiable_const _)))) 0
        have halast_diff : DifferentiableAt ℝ alast 0 :=
          ((Real.differentiable_exp).comp ((differentiable_const _).mul
            (((matrixToCLM Q).differentiable.comp hγ_cd).inner ℝ
              ((matrixToCLM K).differentiable.comp hγ_cd)))) 0
        have hW_diff : DifferentiableAt ℝ W 0 :=
          (haξ_diff.const_mul (s : ℝ)).div ((haξ_diff.const_mul (s : ℝ)).add halast_diff)
            (add_pos (mul_pos hs_pos (Real.exp_pos _)) (Real.exp_pos _)).ne'
        have hW0 : W 0 = w_s := by
          have hγ0 : γ 0 = -(ξ : Vec d) := by simp [γ]
          simp [W, aξ, alast, aξ0, alast0, hγ0, w_s]
        have h1 : HasDerivAt (fun t : ℝ ↦ 1 - (1 + t ^ 2 * ‖u‖ ^ 2)⁻¹) 0 0 := by
          convert (hasDerivAt_const 0 (1 : ℝ)).sub (hasDerivAt_inv_one_add_sq_mul (‖u‖ ^ 2))
            using 1
          ring
        have hdir_deriv := (h1.smul_const (ξ : Vec d)).add
          ((hasDerivAt_t_mul_inv_one_add_sq_mul (‖u‖ ^ 2)).smul_const u)
        have hsmul_deriv : HasDerivAt
            (fun t : ℝ ↦ W t • ((1 - (1 + t ^ 2 * ‖u‖ ^ 2)⁻¹) • (ξ : Vec d) +
              (t * (1 + t ^ 2 * ‖u‖ ^ 2)⁻¹) • u)) ((w_s • v) lastIdx) 0 := by
          convert hW_diff.hasDerivAt.smul hdir_deriv using 1
          simp only [pow_two, mul_zero, zero_mul, add_zero, zero_add, inv_one, sub_self,
            zero_smul, hW0, one_smul, smul_zero, v, Pi.add_apply, Pi.smul_apply,
            Function.update_self]
        refine hsmul_deriv.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ ?_)
        exact hfield_eq t
      · have hi_lt : i.val < s - 1 := by
          have := i.isLt
          have : i.val ≠ s - 1 := fun hval ↦ hi (Fin.ext hval)
          omega
        have hzero_fn : (fun t : ℝ ↦
            causalAttentionField β Q K 1 (consVec (ξ : Vec d) (p₀ + t • v)) i.succ) =
            fun _ ↦ (0 : Vec d) := by
          funext t
          have hcons_j : ∀ j ∈ Finset.Iic i.succ,
              consVec (ξ : Vec d) (p₀ + t • v) j = (ξ : Vec d) := fun j hj ↦ by
            revert hj
            refine Fin.cases (fun _ ↦ rfl) (fun m hj ↦ ?_) j
            have hm_le : m.val ≤ i.val := Fin.le_iff_val_le_val.mp
              (Fin.succ_le_succ_iff.mp (Finset.mem_Iic.mp hj))
            have hm_ne : m ≠ lastIdx := fun hm ↦ by
              have : m.val = s - 1 := congrArg Fin.val hm
              omega
            have hm_val : m.val ≠ s - 1 := fun hv ↦ hm_ne (Fin.ext hv)
            simp only [consVec_succ, Pi.add_apply, Pi.smul_apply, p₀, p, antipodalLastEquilibrium,
              hm_val, ↓reduceIte, v, Function.update_of_ne hm_ne, Pi.zero_apply, smul_zero,
              add_zero]
          rw [causalAttentionField_def, tangentProj_smul, tangentProj_sum]
          refine smul_eq_zero_of_right _ (Finset.sum_eq_zero fun j hj ↦ ?_)
          rw [hcons_j j hj, hcons_j i.succ (Finset.mem_Iic.mpr le_rfl), matrixToCLM_one,
            ContinuousLinearMap.id_apply, tangentProj_smul, tangentProj_self, smul_zero]
        rw [hzero_fn, show (w_s • v) i = 0 by simp [v, Function.update_of_ne hi]]
        exact hasDerivAt_const 0 (0 : Vec d)
    exact h_lhs.unique h_rhs
  let T_res : Dynamics.sphereProdTangentSubspace p →ₗ[ℝ] Dynamics.sphereProdTangentSubspace p :=
    (fderiv ℝ (fixedFirstCausalField β Q K s ξ) p₀).toLinearMap.restrict hTp
  let v_sub : Dynamics.sphereProdTangentSubspace p := ⟨v, hv_mem⟩
  have hTv : T_res v_sub = w_s • v_sub := Subtype.ext hderiv_eig
  have heig : Module.End.HasEigenvalue T_res w_s :=
    Module.End.hasEigenvalue_of_hasEigenvector
      ⟨Module.End.mem_eigenspace_iff.mpr hTv, fun h ↦ hv_nz (congrArg Subtype.val h)⟩
  have hroot : Polynomial.eval w_s T_res.charpoly = 0 := by
    rw [← Polynomial.IsRoot.def, ← Module.End.hasEigenvalue_iff_isRoot_charpoly]; exact heig
  refine ⟨(w_s : ℂ), ?_, by simpa using hws_pos⟩
  rw [← Complex.coe_algebraMap, Polynomial.aeval_algebraMap_apply]
  change algebraMap ℝ ℂ (Polynomial.aeval w_s T_res.charpoly) = 0
  rw [Polynomial.coe_aeval_eq_eval, hroot, map_zero]

private lemma ae_not_tendsto_antipodalLastEquilibrium {d : ℕ} (hd : 2 ≤ d)
    (β : ℝ) (Q K : Matrix (Fin d) (Fin d) ℝ) {s : ℕ} (hs : 1 ≤ s) (ξ : Sph d) :
    Measure.pi (fun _ : Fin s ↦ TauCeti.Probability.uniformSphereMeasure (Vec d))
      {y : Fin s → Sph d |
        Filter.Tendsto
          (fun t : ℝ ↦
            TauCeti.flowOfLipschitz (fixedFirstCausalField β Q K s ξ)
              (lipschitzWith_fixedFirstCausalField β Q K s ξ) t (fun i : Fin s ↦ (y i : Vec d)))
          Filter.atTop (𝓝 (fun i : Fin s ↦ (antipodalLastEquilibrium s ξ i : Vec d)))} = 0 := by
  have hd' : 2 ≤ Module.finrank ℝ (Vec d) := by rwa [finrank_euclideanSpace_fin]
  let hTp := fderiv_fixedFirstCausalField_mem_tangent β Q K s ξ
  exact Dynamics.pi_uniformSphereMeasure_tendsto_eq_zero_of_flowOfLipschitz hd'
    (contDiff_fixedFirstCausalField β Q K s ξ)
    (lipschitzWith_fixedFirstCausalField β Q K s ξ)
    (fixedFirstCausalField_sphere β Q K s ξ)
    (fixedFirstCausalField_antipodalLastEquilibrium β Q K s ξ)
    hTp (exists_unstable_eigenvalue_antipodalLastEquilibrium hd β Q K hs ξ hTp)

end CutoffFieldAndLinearization

/-! ### Prefix Measure Factorization, Borel Measurability, and Global Collapse -/

section MeasureAndCollapse

private lemma measurableSet_tendsto_cutoffCausalFlow {d : ℕ} (β : ℝ)
    (Q K : Matrix (Fin d) (Fin d) ℝ) (s : ℕ) :
    MeasurableSet
      {q : Sph d × (Fin s → Sph d) |
        Filter.Tendsto
          (fun t : ℝ ↦ fun i : Fin s ↦
            cutoffCausalFlow β Q K s t (consVec (q.1 : Vec d) (fun j ↦ (q.2 j : Vec d))) i.succ)
          Filter.atTop
          (𝓝 (fun i : Fin s ↦ (antipodalLastEquilibrium s q.1 i : Vec d)))} := by
  let G : ℝ → (Sph d × (Fin s → Sph d)) → (Fin s → Vec d) := fun t q i ↦
    cutoffCausalFlow β Q K s t (consVec (q.1 : Vec d) (fun j ↦ (q.2 j : Vec d))) i.succ
  let L : Sph d → (Fin s → Vec d) := fun ξ i ↦ (antipodalLastEquilibrium s ξ i : Vec d)
  have hcons_cont : Continuous (fun q : Sph d × (Fin s → Sph d) ↦
      consVec (q.1 : Vec d) (fun j ↦ (q.2 j : Vec d))) := by
    refine continuous_pi fun j ↦ Fin.cases ?_ (fun i ↦ ?_) j
    · change Continuous fun q : Sph d × (Fin s → Sph d) ↦ (q.1 : Vec d)
      exact continuous_subtype_val.comp continuous_fst
    · change Continuous fun q : Sph d × (Fin s → Sph d) ↦ (q.2 i : Vec d)
      exact continuous_subtype_val.comp ((continuous_apply i).comp continuous_snd)
  have hG_cont_q : ∀ t : ℝ, Continuous (fun q : Sph d × (Fin s → Sph d) ↦ G t q) := fun t ↦
    continuous_pi fun i ↦ (continuous_apply i.succ).comp
      ((cutoffCausalFlow β Q K s).continuous continuous_const hcons_cont)
  have hG_cont_t : ∀ q : Sph d × (Fin s → Sph d), Continuous (fun t : ℝ ↦ G t q) := fun q ↦
    continuous_pi fun i ↦ (continuous_apply i.succ).comp
      ((cutoffCausalFlow β Q K s).continuous continuous_id continuous_const)
  have hL_cont : Continuous L := continuous_pi fun i ↦ by
    dsimp only [L, antipodalLastEquilibrium]
    by_cases hi : i.val = s - 1
    · simp only [hi, ↓reduceIte]; exact continuous_subtype_val.neg
    · simp only [hi, ↓reduceIte]; exact continuous_subtype_val
  have heq :
      {q : Sph d × (Fin s → Sph d) |
        Filter.Tendsto (fun t : ℝ ↦ G t q) Filter.atTop (𝓝 (L q.1))} =
        ⋂ m : ℕ, ⋃ N : ℕ, ⋂ q' : ℚ, ⋂ (_ : (N : ℝ) ≤ (q' : ℝ)),
          {q : Sph d × (Fin s → Sph d) | dist (G (q' : ℝ) q) (L q.1) ≤ 1 / ((m : ℝ) + 1)} := by
    ext q
    simp only [mem_ofPred_eq, mem_iInter, mem_iUnion]
    constructor
    · intro h m
      obtain ⟨T, hT⟩ := (Metric.tendsto_atTop.mp h) (1 / ((m : ℝ) + 1)) (by positivity)
      exact ⟨Nat.ceil (max T 0), fun q' hq' ↦
        (hT (q' : ℝ) ((le_max_left T 0).trans ((Nat.le_ceil _).trans hq'))).le⟩
    · intro h
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
      obtain ⟨N, hN⟩ := h m
      refine ⟨(N : ℝ) + 1, fun t ht ↦ lt_of_le_of_lt ?_ hm⟩
      refine le_of_forall_pos_le_add fun η hη ↦ ?_
      have hD_cont : ContinuousAt (fun r : ℝ ↦ dist (G r q) (L q.1)) t :=
        ((hG_cont_t q).dist continuous_const).continuousAt
      obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hD_cont η hη
      obtain ⟨q', hq'_lo, hq'_hi⟩ := exists_rat_btwn (max_lt (by linarith) (by linarith) :
        max (N : ℝ) (t - δ) < t)
      have hq'_dist : dist (q' : ℝ) t < δ := by
        rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hq'_hi)]
        linarith [(le_max_right (N : ℝ) (t - δ)).trans_lt hq'_lo]
      have hD_diff := hδ hq'_dist
      rw [Real.dist_eq] at hD_diff
      have hq'_bound := hN q' ((le_max_left _ _).trans hq'_lo.le)
      linarith [(abs_lt.mp hD_diff).1]
  rw [heq]
  refine MeasurableSet.iInter fun m ↦ MeasurableSet.iUnion fun N ↦
    MeasurableSet.iInter fun q' ↦ MeasurableSet.iInter fun _ ↦ ?_
  exact (isClosed_le ((hG_cont_q (q' : ℝ)).dist (hL_cont.comp continuous_fst))
    continuous_const).measurableSet

private lemma measurePreserving_splitPrefix {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] {n s : ℕ} (hn : 1 ≤ n) (hsn : s < n) :
    MeasurePreserving
      (fun x₀ : Fin n → α ↦ (x₀ ⟨0, hn⟩, fun i : Fin s ↦ x₀ ⟨i.val + 1, by omega⟩))
      (Measure.pi fun _ : Fin n ↦ μ) (μ.prod (Measure.pi fun _ : Fin s ↦ μ)) := by
  let res : (Fin n → α) → (Fin (s + 1) → α) := fun x₀ j ↦ x₀ ⟨j.val, by omega⟩
  have hres_meas : Measurable res :=
    measurable_pi_iff.mpr fun j ↦ measurable_pi_apply (⟨j.val, by omega⟩ : Fin n)
  have hres_mp : MeasurePreserving res
      (Measure.pi fun _ : Fin n ↦ μ) (Measure.pi fun _ : Fin (s + 1) ↦ μ) := by
    refine ⟨hres_meas, (Measure.pi_eq fun t ht ↦ ?_).symm⟩
    rw [Measure.map_apply hres_meas (MeasurableSet.univ_pi ht)]
    let u : Fin n → Set α := fun i ↦ if h : i.val < s + 1 then t ⟨i.val, h⟩ else Set.univ
    have hpre : res ⁻¹' Set.univ.pi t = Set.univ.pi u := by
      ext x₀
      simp only [mem_preimage, Set.mem_pi, mem_univ, forall_true_left, res, u]
      exact ⟨fun hx i ↦ by
        split_ifs with h
        · exact hx ⟨i.val, h⟩
        · trivial,
        fun hx j ↦ by simpa [j.isLt] using hx ⟨j.val, by omega⟩⟩
    rw [hpre, Measure.pi_pi]
    let e : Fin (s + 1) ⊕ Fin (n - (s + 1)) ≃ Fin n :=
      finSumFinEquiv.trans (finCongr (by omega))
    rw [← e.prod_comp, Fintype.prod_sum_type]
    have hfst : (∏ i : Fin (s + 1), μ (u (e (Sum.inl i)))) = ∏ i : Fin (s + 1), μ (t i) :=
      Finset.prod_congr rfl fun i _ ↦ by
        have hi_val : (e (Sum.inl i)).val = i.val := by simp [e]
        dsimp only [u]
        split_ifs with h
        · exact congrArg (fun j ↦ μ (t j)) (Fin.ext hi_val)
        · exact absurd (by rw [hi_val]; exact i.isLt) h
    have hsnd : (∏ i : Fin (n - (s + 1)), μ (u (e (Sum.inr i)))) = 1 :=
      Finset.prod_eq_one fun i _ ↦ by
        have hi_val : (e (Sum.inr i)).val = (s + 1) + i.val := by simp [e]
        dsimp only [u]
        split_ifs with h
        · omega
        · exact measure_univ
    rw [hfst, hsnd, mul_one]
  have hsucc_mp := measurePreserving_piFinSuccAbove (fun _ : Fin (s + 1) ↦ μ) 0
  have heq : (fun x₀ : Fin n → α ↦ (x₀ ⟨0, hn⟩, fun i : Fin s ↦ x₀ ⟨i.val + 1, by omega⟩)) =
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (s + 1) ↦ α) 0) ∘ res :=
    funext fun _ ↦ Prod.ext rfl (funext fun _ ↦ rfl)
  rw [heq]; exact hsucc_mp.comp hres_mp

private lemma causalAttentionSolution_prefix_flow {d n : ℕ} (hn : 1 ≤ n)
    (β : ℝ) (Q K : Matrix (Fin d) (Fin d) ℝ)
    {x₀ : Fin n → Sph d} {x : ℝ → Fin n → Sph d}
    (hx0 : x 0 = x₀) (hx : IsCausalAttentionSolution β Q K 1 x) :
    (∀ t : ℝ, x t ⟨0, hn⟩ = x₀ ⟨0, hn⟩) ∧
      ∀ {s : ℕ} (_hs1 : 1 ≤ s) (hsn : s < n) (t : ℝ),
        (fun i : Fin s ↦ (x t ⟨i.val + 1, by omega⟩ : Vec d)) =
          fun i : Fin s ↦
            cutoffCausalFlow β Q K s t
              (consVec (x₀ ⟨0, hn⟩ : Vec d) (fun j : Fin s ↦ (x₀ ⟨j.val + 1, by omega⟩ : Vec d)))
              i.succ := by
  have hzero_const : ∀ t : ℝ, x t ⟨0, hn⟩ = x₀ ⟨0, hn⟩ := by
    have hderiv0 : ∀ r : ℝ, HasDerivAt (fun u : ℝ ↦ (x u ⟨0, hn⟩ : Vec d)) 0 r := fun r ↦ by
      refine ((isCausalAttentionSolution_iff β Q K 1 x).mp hx r ⟨0, hn⟩).congr_deriv ?_
      rw [causalAttentionField_def]
      have hIic0 : Finset.Iic (⟨0, hn⟩ : Fin n) = {⟨0, hn⟩} := by
        ext j
        simp only [Finset.mem_Iic, Finset.mem_singleton, Fin.le_iff_val_le_val, Fin.ext_iff]
        omega
      rw [hIic0, Finset.sum_singleton, causalAttentionZ_def, hIic0, Finset.sum_singleton,
        matrixToCLM_one, ContinuousLinearMap.id_apply, smul_smul,
        inv_mul_cancel₀ (Real.exp_pos _).ne', one_smul, tangentProj_self]
    intro t
    have hconst := is_const_of_deriv_eq_zero (fun r ↦ (hderiv0 r).differentiableAt)
      (fun r ↦ (hderiv0 r).deriv) t 0
    apply Subtype.ext; rw [hconst, hx0]
  refine ⟨hzero_const, fun {s} _ hsn t ↦ ?_⟩
  let ξ := x₀ ⟨0, hn⟩
  let γ : ℝ → Fin s → Vec d := fun r i ↦ (x r ⟨i.val + 1, by omega⟩ : Vec d)
  have hcons_γ : ∀ r : ℝ,
      consVec (ξ : Vec d) (γ r) = fun j : Fin (s + 1) ↦ (x r ⟨j.val, by omega⟩ : Vec d) :=
    fun r ↦ funext fun j ↦ Fin.cases (congrArg Subtype.val (hzero_const r).symm) (fun _ ↦ rfl) j
  have hγ_deriv : ∀ r : ℝ, HasDerivAt γ (fixedFirstCausalField β Q K s ξ (γ r)) r := fun r ↦
    hasDerivAt_pi.mpr fun i ↦ by
      refine ((isCausalAttentionSolution_iff β Q K 1 x).mp hx r
        ⟨i.val + 1, by omega⟩).congr_deriv ?_
      rw [fixedFirstCausalField_eq_field_of_bounds β Q K s ξ
        (fun m ↦ by norm_num [γ, norm_eq_of_mem_sphere (x r _)]) i,
        hcons_γ r, causalAttentionField_def, causalAttentionField_def]
      have hZ_eq : causalAttentionZ β Q K
            (fun j : Fin (s + 1) ↦ (x r ⟨j.val, by omega⟩ : Vec d)) i.succ =
          causalAttentionZ β Q K (fun j : Fin n ↦ (x r j : Vec d)) ⟨i.val + 1, by omega⟩ := by
        rw [causalAttentionZ_def, causalAttentionZ_def]
        refine Finset.sum_bij (fun j _ ↦ (⟨j.val, by omega⟩ : Fin n)) ?_ ?_ ?_ ?_
        · intro j hj
          have hj' : j.val ≤ i.val + 1 := Fin.le_iff_val_le_val.mp (Finset.mem_Iic.mp hj)
          exact Finset.mem_Iic.mpr (Fin.le_iff_val_le_val.mpr (by simpa using hj'))
        · intro j₁ _ j₂ _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
        · intro b hb
          have hb' : b.val ≤ i.val + 1 := Fin.le_iff_val_le_val.mp (Finset.mem_Iic.mp hb)
          refine ⟨⟨b.val, by omega⟩, Finset.mem_Iic.mpr (Fin.le_iff_val_le_val.mpr
            (by simpa using hb')), Fin.ext rfl⟩
        · intro _ _; rfl
      have hS_eq :
          ∑ j ∈ Finset.Iic i.succ,
            Real.exp (β * ⟪matrixToCLM Q (x r ⟨i.val + 1, by omega⟩ : Vec d),
              matrixToCLM K (x r ⟨j.val, by omega⟩ : Vec d)⟫_ℝ) •
              matrixToCLM (1 : Matrix (Fin d) (Fin d) ℝ) (x r ⟨j.val, by omega⟩ : Vec d) =
          ∑ j ∈ Finset.Iic (⟨i.val + 1, by omega⟩ : Fin n),
            Real.exp (β * ⟪matrixToCLM Q (x r ⟨i.val + 1, by omega⟩ : Vec d),
              matrixToCLM K (x r j : Vec d)⟫_ℝ) •
              matrixToCLM (1 : Matrix (Fin d) (Fin d) ℝ) (x r j : Vec d) := by
        refine Finset.sum_bij (fun j _ ↦ (⟨j.val, by omega⟩ : Fin n)) ?_ ?_ ?_ ?_
        · intro j hj
          have hj' : j.val ≤ i.val + 1 := Fin.le_iff_val_le_val.mp (Finset.mem_Iic.mp hj)
          exact Finset.mem_Iic.mpr (Fin.le_iff_val_le_val.mpr (by simpa using hj'))
        · intro j₁ _ j₂ _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
        · intro b hb
          have hb' : b.val ≤ i.val + 1 := Fin.le_iff_val_le_val.mp (Finset.mem_Iic.mp hb)
          refine ⟨⟨b.val, by omega⟩, Finset.mem_Iic.mpr (Fin.le_iff_val_le_val.mpr
            (by simpa using hb')), Fin.ext rfl⟩
        · intro _ _; rfl
      rw [hZ_eq]; congr 2; exact hS_eq.symm
  have hflow_eq :=
    TauCeti.eq_flowOfLipschitz (lipschitzWith_fixedFirstCausalField β Q K s ξ) hγ_deriv t
  have hγ0 : γ 0 = fun j : Fin s ↦ (x₀ ⟨j.val + 1, by omega⟩ : Vec d) := by
    funext j; dsimp only [γ]; rw [hx0]
  rw [hγ0, flowOfLipschitz_fixedFirstCausalField_eq] at hflow_eq
  exact hflow_eq

/-- **Global collapse for identity value matrix**: for $2 \le d$, $1 \le n$, arbitrary
$Q, K \in \mathbb{R}^{d \times d}$, and $\beta \in \mathbb{R}$, for almost every initial
configuration $x_0 \in (\mathbb{S}^{d-1})^n$ under the product uniform spherical measure, every
global solution $x$ of the causal attention ODE with $V = I_d$ and $x(0) = x_0$ converges
asymptotically to $x_0(0)$ across every token index $k$. -/
theorem causalAttention_identity_value_ae_clustering {d n : ℕ} (hd : 2 ≤ d) (hn : 1 ≤ n)
    (β : ℝ) (Q K : Matrix (Fin d) (Fin d) ℝ) :
    ∀ᵐ (x₀ : Fin n → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
      ∂Measure.pi (fun _ : Fin n ↦
        TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d))),
      ∀ x : ℝ → Fin n → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
        x 0 = x₀ → IsCausalAttentionSolution β Q K 1 x →
        ∀ k : Fin n, Filter.Tendsto (fun t : ℝ ↦ x t k) Filter.atTop (𝓝 (x₀ ⟨0, hn⟩)) := by
  let μ : Measure (Sph d) := TauCeti.Probability.uniformSphereMeasure (Vec d)
  let +nondep hNontriv : Nontrivial (Vec d) := Module.nontrivial_of_finrank_pos (by
    rw [finrank_euclideanSpace_fin]; omega)
  let +nondep hProb : IsProbabilityMeasure μ :=
    TauCeti.Probability.isProbabilityMeasure_uniformSphereMeasure
  have hbad_null : ∀ s : ℕ, (hs1 : 1 ≤ s) → (hsn : s < n) →
      Measure.pi (fun _ : Fin n ↦ μ)
        {x₀ : Fin n → Sph d |
          Filter.Tendsto
            (fun t : ℝ ↦ fun i : Fin s ↦
              cutoffCausalFlow β Q K s t
                (consVec (x₀ ⟨0, hn⟩ : Vec d)
                  (fun j : Fin s ↦ (x₀ ⟨j.val + 1, by omega⟩ : Vec d))) i.succ)
            Filter.atTop
            (𝓝 (fun i : Fin s ↦ (antipodalLastEquilibrium s (x₀ ⟨0, hn⟩) i : Vec d)))} = 0 := by
    intro s hs1 hsn
    let E_conv : Set (Sph d × (Fin s → Sph d)) :=
      {q | Filter.Tendsto
        (fun t : ℝ ↦ fun i : Fin s ↦
          cutoffCausalFlow β Q K s t (consVec (q.1 : Vec d) (fun j ↦ (q.2 j : Vec d))) i.succ)
        Filter.atTop (𝓝 (fun i : Fin s ↦ (antipodalLastEquilibrium s q.1 i : Vec d)))}
    have hE_meas : MeasurableSet E_conv := measurableSet_tendsto_cutoffCausalFlow β Q K s
    have hprod_zero : (μ.prod (Measure.pi fun _ : Fin s ↦ μ)) E_conv = 0 := by
      rw [Measure.prod_apply hE_meas]
      refine (lintegral_eq_zero_iff'
        (measurable_measure_prodMk_left hE_meas).aemeasurable).mpr ?_
      refine Filter.Eventually.of_forall fun ξ ↦ ?_
      dsimp only
      have hslice_eq : Prod.mk ξ ⁻¹' E_conv =
          {y : Fin s → Sph d |
            Filter.Tendsto
              (fun t : ℝ ↦ TauCeti.flowOfLipschitz (fixedFirstCausalField β Q K s ξ)
                (lipschitzWith_fixedFirstCausalField β Q K s ξ) t
                (fun i : Fin s ↦ (y i : Vec d)))
              Filter.atTop (𝓝 (fun i : Fin s ↦ (antipodalLastEquilibrium s ξ i : Vec d)))} := by
        ext y
        simp only [mem_preimage, E_conv, mem_ofPred_eq, flowOfLipschitz_fixedFirstCausalField_eq]
      rw [hslice_eq]
      exact ae_not_tendsto_antipodalLastEquilibrium hd β Q K hs1 ξ
    have hmp := measurePreserving_splitPrefix μ hn hsn
    have hpre_eq :
        {x₀ : Fin n → Sph d |
          Filter.Tendsto
            (fun t : ℝ ↦ fun i : Fin s ↦
              cutoffCausalFlow β Q K s t
                (consVec (x₀ ⟨0, hn⟩ : Vec d)
                  (fun j : Fin s ↦ (x₀ ⟨j.val + 1, by omega⟩ : Vec d))) i.succ)
            Filter.atTop
            (𝓝 (fun i : Fin s ↦ (antipodalLastEquilibrium s (x₀ ⟨0, hn⟩) i : Vec d)))} =
          (fun x₀ : Fin n → Sph d ↦ (x₀ ⟨0, hn⟩, fun i : Fin s ↦ x₀ ⟨i.val + 1, by omega⟩)) ⁻¹'
            E_conv := rfl
    rw [hpre_eq, hmp.measure_preimage hE_meas.nullMeasurableSet, hprod_zero]
  have hae : ∀ᵐ x₀ : Fin n → Sph d ∂Measure.pi (fun _ : Fin n ↦ μ),
      ∀ k : Fin n, 1 ≤ k.val →
        ¬ Filter.Tendsto
          (fun t : ℝ ↦ fun i : Fin k.val ↦
            cutoffCausalFlow β Q K k.val t
              (consVec (x₀ ⟨0, hn⟩ : Vec d)
                (fun j : Fin k.val ↦ (x₀ ⟨j.val + 1, by omega⟩ : Vec d))) i.succ)
          Filter.atTop
          (𝓝 (fun i : Fin k.val ↦ (antipodalLastEquilibrium k.val (x₀ ⟨0, hn⟩) i : Vec d))) := by
    rw [ae_all_iff]
    intro k
    by_cases hk : 1 ≤ k.val
    · filter_upwards [compl_mem_ae_iff.mpr (hbad_null k.val hk k.isLt)] with x₀ hx₀ _ using hx₀
    · exact Filter.Eventually.of_forall fun x₀ hbad ↦ False.elim (hk hbad)
  filter_upwards [hae] with x₀ hx₀
  intro x hx0 hxsol
  have ⟨hzero, hprefix⟩ := causalAttentionSolution_prefix_flow hn β Q K hx0 hxsol
  have hind : ∀ m : ℕ, ∀ k : Fin n, k.val = m →
      Filter.Tendsto (fun t : ℝ ↦ x t k) Filter.atTop (𝓝 (x₀ ⟨0, hn⟩)) := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro k hk_val
      by_cases hm0 : m = 0
      · have hk0 : k = ⟨0, hn⟩ := Fin.ext (hk_val.trans hm0)
        subst hk0; simp only [hzero, tendsto_const_nhds]
      · have hk_pos : 1 ≤ k.val := hk_val ▸ Nat.one_le_iff_ne_zero.mpr hm0
        have hprev : ∀ j : Fin n, j.val < k.val →
            Filter.Tendsto (fun t : ℝ ↦ x t j) Filter.atTop (𝓝 (x₀ ⟨0, hn⟩)) := fun j hj ↦
          ih j.val (hk_val ▸ hj) j rfl
        have hnot_neg : ¬ Filter.Tendsto (fun t : ℝ ↦ x t k) Filter.atTop (𝓝 (-(x₀ ⟨0, hn⟩))) := by
          intro hneg
          have hcoord : ∀ i : Fin k.val,
              Filter.Tendsto (fun t : ℝ ↦ (x t ⟨i.val + 1, by omega⟩ : Vec d)) Filter.atTop
                (𝓝 (antipodalLastEquilibrium k.val (x₀ ⟨0, hn⟩) i : Vec d)) := fun i ↦ by
            refine continuous_subtype_val.continuousAt.tendsto.comp ?_
            dsimp only [antipodalLastEquilibrium]
            by_cases hi : i.val = k.val - 1
            · have hk_eq : (⟨i.val + 1, by omega⟩ : Fin n) = k := Fin.ext (by dsimp; omega)
              rw [hk_eq]
              simp only [hi, ↓reduceIte]
              exact hneg
            · simp only [hi, ↓reduceIte]
              exact hprev ⟨i.val + 1, by omega⟩ (by dsimp; omega)
          have hpi := tendsto_pi_nhds.mpr hcoord
          have heq_flow :
              (fun t : ℝ ↦ fun i : Fin k.val ↦ (x t ⟨i.val + 1, by omega⟩ : Vec d)) =
              (fun t : ℝ ↦ fun i : Fin k.val ↦
                cutoffCausalFlow β Q K k.val t
                  (consVec (x₀ ⟨0, hn⟩ : Vec d)
                    (fun j : Fin k.val ↦ (x₀ ⟨j.val + 1, by omega⟩ : Vec d))) i.succ) :=
            funext fun t ↦ hprefix hk_pos k.isLt t
          rw [heq_flow] at hpi
          exact hx₀ k hk_pos hpi
        exact tendsto_of_prefix_tendsto_of_not_tendsto_neg hn β Q K hk_pos hxsol hprev hnot_neg
  intro k; exact hind k.val k rfl

end MeasureAndCollapse

/-! ### Dimension-One Sharpness Witness -/

section DimOneSharpness

private lemma tangentProj_dim_one (x : Sph 1) (y : Vec 1) : tangentProj (x : Vec 1) y = 0 := by
  have hnorm : ‖(x : Vec 1)‖ = 1 := norm_eq_of_mem_sphere x
  have hxsq : (x : Vec 1) 0 ^ 2 = 1 := by
    have h1 : ⟪(x : Vec 1), (x : Vec 1)⟫_ℝ = 1 := by
      rw [real_inner_self_eq_norm_sq, hnorm, one_pow]
    rw [PiLp.inner_apply] at h1; simpa [pow_two] using h1
  rw [tangentProj_of_norm_eq_one hnorm]
  refine PiLp.ext fun i ↦ ?_
  have hi0 : i = 0 := Fin.eq_zero i
  subst hi0
  have hinner : ⟪(x : Vec 1), y⟫_ℝ = y 0 * (x : Vec 1) 0 := by rw [PiLp.inner_apply]; simp
  simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply, hinner]
  rw [mul_assoc, ← pow_two, hxsq, mul_one, sub_self]

/-- **Sharpness of $2 \le d$**: in ambient dimension $d = 1$ with $n = 2$ tokens, the sphere
$\mathbb{S}^0 = \{-1, +1\}$ has zero-dimensional tangent spaces, so every constant trajectory
$x(t) = x_0$ solves the causal attention ODE with $V = I_1$, the antipodal event
$\{x_0 \mid x_0(1) \ne x_0(0)\}$ has product uniform spherical measure $1/2$, and almost-sure
clustering fails. -/
theorem thm1_dim_one_counterexample (β : ℝ) (Q K : Matrix (Fin 1) (Fin 1) ℝ) :
    (∀ x₀ : Fin 2 → Metric.sphere (0 : EuclideanSpace ℝ (Fin 1)) 1,
      IsCausalAttentionSolution β Q K 1 (fun _ : ℝ ↦ x₀)) ∧
    Measure.pi (fun _ : Fin 2 ↦
      TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 1)))
      {x₀ : Fin 2 → Metric.sphere (0 : EuclideanSpace ℝ (Fin 1)) 1 | x₀ 1 ≠ x₀ 0} =
        (1 / 2 : ℝ≥0∞) ∧
    ¬ ∀ᵐ (x₀ : Fin 2 → Metric.sphere (0 : EuclideanSpace ℝ (Fin 1)) 1)
        ∂Measure.pi (fun _ : Fin 2 ↦
          TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 1))),
        ∀ x : ℝ → Fin 2 → Metric.sphere (0 : EuclideanSpace ℝ (Fin 1)) 1,
          x 0 = x₀ → IsCausalAttentionSolution β Q K 1 x →
          ∀ k : Fin 2, Filter.Tendsto (fun t : ℝ ↦ x t k) Filter.atTop (𝓝 (x₀ 0)) := by
  let μ1 : Measure (Sph 1) := TauCeti.Probability.uniformSphereMeasure (Vec 1)
  have hsol : ∀ x₀ : Fin 2 → Sph 1, IsCausalAttentionSolution β Q K 1 (fun _ : ℝ ↦ x₀) := by
    intro x₀
    rw [isCausalAttentionSolution_iff]
    intro t k
    rw [causalAttentionField_def, tangentProj_dim_one]
    exact hasDerivAt_const t (x₀ k : Vec 1)
  let e₀Vec : Vec 1 := EuclideanSpace.single 0 1
  have he₀Norm : ‖e₀Vec‖ = 1 := (EuclideanSpace.orthonormal_single (𝕜 := ℝ)).1 0
  let e₀ : Sph 1 := ⟨e₀Vec, mem_sphere_zero_iff_norm.mpr he₀Norm⟩
  have hS1_cases : ∀ u : Sph 1, u = e₀ ∨ u = -e₀ := by
    intro u
    have hnorm : ‖(u : Vec 1)‖ = 1 := norm_eq_of_mem_sphere u
    have husq : (u : Vec 1) 0 ^ 2 = 1 := by
      have h1 : ⟪(u : Vec 1), (u : Vec 1)⟫_ℝ = 1 := by
        rw [real_inner_self_eq_norm_sq, hnorm, one_pow]
      rw [PiLp.inner_apply] at h1; simpa [pow_two] using h1
    rcases sq_eq_one_iff.mp husq with h1 | h1
    · left; refine Subtype.ext (PiLp.ext fun i ↦ ?_)
      have hi0 : i = 0 := Fin.eq_zero i; subst hi0; simpa [e₀, e₀Vec] using h1
    · right; refine Subtype.ext (PiLp.ext fun i ↦ ?_)
      have hi0 : i = 0 := Fin.eq_zero i; subst hi0
      change (u : Vec 1) 0 = -(e₀Vec 0)
      simpa [e₀Vec] using h1
  have he₀_ne_neg : e₀ ≠ -e₀ := fun h ↦ by
    have h0 := congrArg (fun u : Sph 1 ↦ (u : Vec 1) 0) h
    have heq : e₀Vec 0 = -(e₀Vec 0) := h0
    simp [e₀Vec] at heq
    linarith
  let +nondep hNontriv : Nontrivial (Vec 1) := Module.nontrivial_of_finrank_pos (by
    rw [finrank_euclideanSpace_fin]; norm_num)
  let +nondep hProb1 : IsProbabilityMeasure μ1 :=
    TauCeti.Probability.isProbabilityMeasure_uniformSphereMeasure
  have hneg_map : μ1.map (fun u : Sph 1 ↦ -u) = μ1 := by
    have hfun : Subtype.map (LinearIsometryEquiv.neg ℝ (E := Vec 1))
        (fun x hx ↦ by simpa using hx) = (fun u : Sph 1 ↦ -u) := rfl
    rw [← hfun]
    exact (LinearIsometryEquiv.neg ℝ (E := Vec 1)).map_uniformSphereMeasure
  have hμ_neg : μ1 {-e₀} = μ1 {e₀} := by
    have hpre : (fun u : Sph 1 ↦ -u) ⁻¹' {e₀} = {-e₀} := by
      ext u; simp only [mem_preimage, mem_singleton_iff]; exact neg_eq_iff_eq_neg
    have h0 := congrArg (fun ν : Measure (Sph 1) ↦ ν {e₀}) hneg_map
    rw [Measure.map_apply continuous_neg.measurable (measurableSet_singleton e₀), hpre] at h0
    exact h0
  have huniv_split : (Set.univ : Set (Sph 1)) = {e₀} ∪ {-e₀} := by
    ext u; simp only [mem_univ, mem_union, mem_singleton_iff, true_iff]; exact hS1_cases u
  have hμ_add : μ1 {e₀} + μ1 {e₀} = 1 := by
    calc
      μ1 {e₀} + μ1 {e₀} = μ1 {e₀} + μ1 {-e₀} := by rw [hμ_neg]
      _ = μ1 ({e₀} ∪ {-e₀}) :=
        (measure_union (Set.disjoint_singleton.mpr he₀_ne_neg) (measurableSet_singleton (-e₀))).symm
      _ = μ1 Set.univ := by rw [← huniv_split]
      _ = 1 := measure_univ
  have hμ_half : μ1 {e₀} = (1 / 2 : ℝ≥0∞) := by
    have h2 : (2 : ℝ≥0∞) * μ1 {e₀} = 1 := by rw [two_mul]; exact hμ_add
    rw [← ENNReal.mul_inv_cancel (by norm_num : (2 : ℝ≥0∞) ≠ 0)
      (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)] at h2
    have hinv := (ENNReal.mul_right_inj (by norm_num : (2 : ℝ≥0∞) ≠ 0)
      (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)).mp h2
    simpa [one_div] using hinv
  have hμ_neg_half : μ1 {-e₀} = (1 / 2 : ℝ≥0∞) := hμ_neg.trans hμ_half
  let A₁ : Set (Fin 2 → Sph 1) := Set.univ.pi ![{e₀}, {-e₀}]
  let A₂ : Set (Fin 2 → Sph 1) := Set.univ.pi ![{-e₀}, {e₀}]
  have hset_eq : {x₀ : Fin 2 → Sph 1 | x₀ 1 ≠ x₀ 0} = A₁ ∪ A₂ := by
    ext x₀
    simp only [mem_ofPred_eq, mem_union, A₁, A₂, Set.mem_pi, mem_univ, forall_true_left,
      Fin.forall_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      mem_singleton_iff]
    constructor
    · intro hne
      rcases hS1_cases (x₀ 0) with h0 | h0 <;> rcases hS1_cases (x₀ 1) with h1 | h1
      · exact False.elim (hne (h1.trans h0.symm))
      · exact Or.inl ⟨h0, h1⟩
      · exact Or.inr ⟨h0, h1⟩
      · exact False.elim (hne (h1.trans h0.symm))
    · rintro (⟨h0, h1⟩ | ⟨h0, h1⟩)
      · rw [h0, h1]; exact he₀_ne_neg.symm
      · rw [h0, h1]; exact he₀_ne_neg
  have hdisj_A : Disjoint A₁ A₂ := Set.disjoint_left.mpr fun x₀ hx₁ hx₂ ↦
    he₀_ne_neg ((hx₁ 0 trivial).symm.trans (hx₂ 0 trivial))
  have hA₂_meas : MeasurableSet A₂ :=
    MeasurableSet.univ_pi fun i ↦ by fin_cases i <;> exact measurableSet_singleton _
  have hmeas_val : Measure.pi (fun _ : Fin 2 ↦ μ1) {x₀ : Fin 2 → Sph 1 | x₀ 1 ≠ x₀ 0} =
      (1 / 2 : ℝ≥0∞) := by
    rw [hset_eq, measure_union hdisj_A hA₂_meas, Measure.pi_pi, Measure.pi_pi,
      Fin.prod_univ_two, Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      hμ_half, hμ_neg_half, one_div, ← two_mul, ← mul_assoc]
    rw [ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]
  refine ⟨hsol, hmeas_val, fun hae ↦ ?_⟩
  have hsub : {x₀ : Fin 2 → Sph 1 | x₀ 1 ≠ x₀ 0} ⊆
      {x₀ : Fin 2 → Sph 1 | ¬ ∀ x : ℝ → Fin 2 → Sph 1,
        x 0 = x₀ → IsCausalAttentionSolution β Q K 1 x →
          ∀ k : Fin 2, Filter.Tendsto (fun t : ℝ ↦ x t k) Filter.atTop (𝓝 (x₀ 0))} := by
    intro x₀ hx₀ hgood
    have h_tend := hgood (fun _ : ℝ ↦ x₀) rfl (hsol x₀) 1
    rw [tendsto_const_nhds_iff] at h_tend
    exact hx₀ h_tend
  have hnull : Measure.pi (fun _ : Fin 2 ↦ μ1) {x₀ : Fin 2 → Sph 1 | x₀ 1 ≠ x₀ 0} = 0 :=
    measure_mono_null hsub (ae_iff.mp hae)
  rw [hmeas_val, one_div, ENNReal.inv_eq_zero] at hnull
  exact ENNReal.natCast_ne_top 2 hnull

end DimOneSharpness

end Papers.arxiv_2411_04990
