/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefano Biagi, Fabio Punzo,
   "Phragm\`en-Lindel\"of type theorems for elliptic equations on infinite graphs",
   arXiv:2406.06505, https://arxiv.org/abs/2406.06505, DOI:
   https://doi.org/10.1007/s11118-025-10259-4. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2406_06505.Framework
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Topology.Separation.Hausdorff

/-!
# General Non-Uniqueness Criterion for Elliptic Equations on Infinite Graphs

This module formalizes Section 4 Proposition 4.2 (`\label{prop71}`, citing `[BMP, Proposition 7.1]`)
of arXiv:2406.06505 (*Phragmèn-Lindelöf type theorems for elliptic equations on infinite graphs* by
Stefano Biagi and Fabio Punzo) under standard Lean axioms:

1. **Finite-domain Dirichlet solver and comparison**: `exists_dirichletSol_const_boundary` and
   `dirichletSol_const_boundary_anti` establish existence, uniform bounds $0 \le u \le \gamma$,
   and domain-antitonicity for the discrete Dirichlet problem $\Delta u - V u = 0$ in $D$,
   $u = \gamma \ge 0$ in $G \setminus D$ on finite subsets $D \subset G$.
2. **General non-uniqueness criterion**: `exists_bounded_sol_tendsto_of_supersol` constructs a
   bounded global solution $u_\gamma$ of $\Delta u - V u = 0$ on $G$ with
   $\lim_{d(x, x_0) \to \infty} u_\gamma(x) = \gamma$ for every $\gamma > 0$ from a positive
   exterior supersolution $h$ of $\Delta h \le -V$ vanishing at infinity;
   `exists_bounded_sol_tendsto_combDist` specializes this to combinatorial graph distance; and
   `infinite_bounded_sol_of_supersol` deduces infinitely many bounded global solutions.
3. **Intended-domain witness**: `exists_nonuniqueness_witness` exhibits an explicit infinite
   connected locally finite weighted graph satisfying all hypotheses jointly.

## Source correspondence

Corresponds to `main.tex`:
- Section 4 Proposition 4.2: `exists_dirichletSol_const_boundary`,
  `dirichletSol_const_boundary_anti`, `exists_bounded_sol_tendsto_of_supersol`,
  `exists_bounded_sol_tendsto_combDist`, `infinite_bounded_sol_of_supersol`.

## References

- Stefano Biagi and Fabio Punzo, *Phragmèn-Lindelöf type theorems for elliptic equations on
  infinite graphs*, arXiv:2406.06505 (2024).
-/

public section

namespace Papers.arxiv_2406_06505

open WeightedGraph

section FiniteDirichlet

variable {G : Type*}

private noncomputable def extendZero (s : Finset G) (v : s → ℝ) (x : G) : ℝ := by
  classical
  exact if hx : x ∈ s then v ⟨x, hx⟩ else 0

private lemma extendZero_apply_mem {s : Finset G} (v : s → ℝ) {x : G} (hx : x ∈ s) :
    extendZero s v x = v ⟨x, hx⟩ := by
  classical
  simp [extendZero, hx]

private lemma extendZero_apply_notMem {s : Finset G} (v : s → ℝ) {x : G} (hx : x ∉ s) :
    extendZero s v x = 0 := by
  classical
  simp [extendZero, hx]

private lemma extendZero_add (s : Finset G) (v w : s → ℝ) :
    extendZero s (v + w) = extendZero s v + extendZero s w := by
  classical
  ext x
  by_cases hx : x ∈ s <;> simp [extendZero, hx]

private lemma extendZero_smul (s : Finset G) (c : ℝ) (v : s → ℝ) :
    extendZero s (c • v) = c • extendZero s v := by
  classical
  ext x
  by_cases hx : x ∈ s <;> simp [extendZero, hx]

private lemma extendZero_eq_zero_iff (s : Finset G) (v : s → ℝ) :
    extendZero s v = 0 ↔ v = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · ext ⟨x, hx⟩
    have h0 := congr_fun h x
    rwa [extendZero_apply_mem v hx, Pi.zero_apply] at h0
  · subst h
    ext x
    by_cases hx : x ∈ s
    · simp [extendZero_apply_mem _ hx]
    · simp [extendZero_apply_notMem _ hx]

private noncomputable def dirichletLinOp (ω : G → G → ℝ) (hω : IsGraphWeight ω)
    (hfin : ∀ x, {y | 0 < ω x y}.Finite) (μ V : G → ℝ) (s : Finset G) :
    (s → ℝ) →ₗ[ℝ] (s → ℝ) where
  toFun v x := weightedGraphLaplacian ω μ (extendZero s v) x.1 - V x.1 * extendZero s v x.1
  map_add' v w := by
    ext x
    simp only [Pi.add_apply, extendZero_add, weightedGraphLaplacian_add hω hfin]
    ring
  map_smul' c v := by
    ext x
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, extendZero_smul,
      weightedGraphLaplacian_smul]
    ring

private lemma dirichletLinOp_injective [Infinite G] {ω : G → G → ℝ} (hω : IsGraphWeight ω)
    (hfin : ∀ x, {y | 0 < ω x y}.Finite) (hconn : (supportGraph ω hω).Connected)
    {μ V : G → ℝ} (hμ : ∀ x, 0 < μ x) (hV : ∀ x, 0 ≤ V x) (s : Finset G) :
    Function.Injective (dirichletLinOp ω hω hfin μ V s) := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro v hv
  rw [LinearMap.mem_ker] at hv
  let u := extendZero s v
  have hsol : IsDirichletSol ω μ V (s : Set G) 0 0 u := by
    rw [isDirichletSol_iff_eq]
    refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
    · have h0 := congr_fun hv ⟨x, Finset.mem_coe.mp hx⟩
      simpa [dirichletLinOp, u] using h0
    · exact extendZero_apply_notMem v (Finset.mem_coe.not.mp hx)
  have hpos : ∀ x ∈ (s : Set G), 0 ≤ u x :=
    weak_maximum_principle hω hfin hconn hμ hV s.finite_toSet hsol.2
  have hneg_sol : IsDirichletSol ω μ V (s : Set G) 0 0 (-u) := by
    rw [isDirichletSol_iff_eq] at hsol ⊢
    refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
    · simp only [weightedGraphLaplacian_neg, Pi.neg_apply, Pi.zero_apply]
      have h0 := hsol.1 x hx
      simp only [Pi.zero_apply] at h0
      linarith
    · simp [hsol.2 x hx]
  have hneg : ∀ x ∈ (s : Set G), 0 ≤ -u x :=
    weak_maximum_principle hω hfin hconn hμ hV s.finite_toSet hneg_sol.2
  have hu0 : u = 0 := by
    ext x
    by_cases hx : x ∈ (s : Set G)
    · have h1 : 0 ≤ u x := hpos x hx
      have h2 : 0 ≤ -u x := hneg x hx
      exact le_antisymm (neg_nonneg.mp h2) h1
    · exact extendZero_apply_notMem v (Finset.mem_coe.not.mp hx)
  exact (extendZero_eq_zero_iff s v).mp hu0

/-- Existence and uniform bounds $0 \le u \le \gamma$ for the discrete Dirichlet problem
$\Delta u - V u = 0$ in $D$, $u = \gamma \ge 0$ in $G \setminus D$ on any finite subset $D$ of an
infinite connected locally finite weighted graph. -/
theorem exists_dirichletSol_const_boundary [Infinite G] {ω : G → G → ℝ} (hω : IsGraphWeight ω)
    (hfin : ∀ x, {y | 0 < ω x y}.Finite) (hconn : (supportGraph ω hω).Connected)
    {μ V : G → ℝ} (hμ : ∀ x, 0 < μ x) (hV : ∀ x, 0 ≤ V x)
    {D : Set G} (hD : D.Finite) {γ : ℝ} (hγ : 0 ≤ γ) :
    ∃ u : G → ℝ, IsDirichletSol ω μ V D 0 (fun _ ↦ γ) u ∧ ∀ x : G, 0 ≤ u x ∧ u x ≤ γ := by
  classical
  let s := hD.toFinset
  have hs_eq : (s : Set G) = D := hD.coe_toFinset
  let g₀ : G → ℝ := fun x ↦ if x ∈ D then 0 else γ
  have hsurj := LinearMap.injective_iff_surjective.mp
    (dirichletLinOp_injective hω hfin hconn hμ hV s)
  obtain ⟨v, hv⟩ := hsurj fun x : s ↦ -weightedGraphLaplacian ω μ g₀ x.1
  let u : G → ℝ := extendZero s v + g₀
  have hsol : IsDirichletSol ω μ V D 0 (fun _ ↦ γ) u := by
    rw [isDirichletSol_iff_eq]
    refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
    · have hxs : x ∈ s := hD.mem_toFinset.mpr hx
      have hvx := congr_fun hv ⟨x, hxs⟩
      simp only [dirichletLinOp, LinearMap.coe_mk, AddHom.coe_mk] at hvx
      have hg0 : g₀ x = 0 := by simp [g₀, hx]
      simp only [u, Pi.add_apply, weightedGraphLaplacian_add hω hfin, hg0, Pi.zero_apply] at hvx ⊢
      linarith
    · have hx' : x ∉ D := hx
      have hxs : x ∉ s := fun h ↦ hx' (hD.mem_toFinset.mp h)
      simp only [u, g₀, Pi.add_apply, hx', ↓reduceIte, extendZero_apply_notMem v hxs, zero_add]
  have hsub0 : IsDirichletSubsol ω μ V D 0 (fun _ ↦ γ) 0 := by
    refine ⟨fun x _ ↦ ?_, fun _ _ ↦ hγ⟩
    simp [weightedGraphLaplacian_zero]
  have hsupγ : IsDirichletSupersol ω μ V D 0 (fun _ ↦ γ) (fun _ ↦ γ) := by
    refine ⟨fun x _ ↦ ?_, fun _ _ ↦ le_rfl⟩
    simp only [weightedGraphLaplacian_const, Pi.zero_apply, zero_sub, neg_nonpos]
    exact mul_nonneg (hV x) hγ
  have hle_u := weak_maximum_principle_le hω hfin hconn hμ hV hD hsub0 hsol.2
  have hu_le := weak_maximum_principle_le hω hfin hconn hμ hV hD hsol.1 hsupγ
  refine ⟨u, hsol, fun x ↦ ?_⟩
  by_cases hx : x ∈ D
  · exact ⟨hle_u x hx, hu_le x hx⟩
  · have hux : u x = γ := ((isDirichletSol_iff_eq ω μ V D 0 (fun _ ↦ γ) u).mp hsol).2 x hx
    rw [hux]
    exact ⟨hγ, le_rfl⟩

/-- Domain-antitonicity for constant-boundary Dirichlet solutions: if $D_1 \subseteq D_2$ are
finite and $u_1, u_2$ solve the respective Dirichlet problems with boundary value $\gamma$ and
$u_2 \le \gamma$, then $u_2 \le u_1$ everywhere on $G$. -/
theorem dirichletSol_const_boundary_anti [Infinite G] {ω : G → G → ℝ} (hω : IsGraphWeight ω)
    (hfin : ∀ x, {y | 0 < ω x y}.Finite) (hconn : (supportGraph ω hω).Connected)
    {μ V : G → ℝ} (hμ : ∀ x, 0 < μ x) (hV : ∀ x, 0 ≤ V x)
    {D₁ D₂ : Set G} (hD₁ : D₁.Finite) (hD₁₂ : D₁ ⊆ D₂) {γ : ℝ} {u₁ u₂ : G → ℝ}
    (hu₁ : IsDirichletSol ω μ V D₁ 0 (fun _ ↦ γ) u₁)
    (hu₂ : IsDirichletSol ω μ V D₂ 0 (fun _ ↦ γ) u₂)
    (hu₂_le : ∀ x, u₂ x ≤ γ) :
    ∀ x : G, u₂ x ≤ u₁ x := by
  have hsub : IsDirichletSubsol ω μ V D₁ 0 (fun _ ↦ γ) u₂ :=
    ⟨isSubsol_mono_set hD₁₂ hu₂.1.1, fun x _ ↦ hu₂_le x⟩
  have hcomp := weak_maximum_principle_le hω hfin hconn hμ hV hD₁ hsub hu₁.2
  intro x
  by_cases hx : x ∈ D₁
  · exact hcomp x hx
  · have hu₁x : u₁ x = γ := ((isDirichletSol_iff_eq ω μ V D₁ 0 (fun _ ↦ γ) u₁).mp hu₁).2 x hx
    rw [hu₁x]
    exact hu₂_le x

end FiniteDirichlet

section NonuniquenessCriterion

/-- **General Non-Uniqueness Criterion**: if $V > 0$ and there exists a supersolution $h > 0$ of
$\Delta h = -V$ outside a ball $B_{\hat{R}}(x_0)$ with $\lim_{d(x, x_0) \to \infty} h(x) = 0$,
then for every $\gamma > 0$ there exists a global solution $u$ of $\Delta u - V u = 0$ on $G$
satisfying $0 \le u \le \gamma$ and $\lim_{d(x, x_0) \to \infty} u(x) = \gamma$. -/
theorem exists_bounded_sol_tendsto_of_supersol {G : Type*} [Infinite G] [PseudoMetricSpace G]
    {ω : G → G → ℝ} (hω : IsGraphWeight ω) (hfin : ∀ x, {y | 0 < ω x y}.Finite)
    (hconn : (supportGraph ω hω).Connected) {μ V : G → ℝ} (hμ : ∀ x, 0 < μ x)
    (hV : ∀ x, 0 < V x) (x₀ : G) (hballs : ∀ R : ℝ, (Metric.ball x₀ R).Finite)
    {Rhat : ℝ} {h : G → ℝ}
    (hh_sup : IsSupersol ω μ (fun _ ↦ 0) (Metric.ball x₀ Rhat)ᶜ (-V) h)
    (hh_pos : ∀ x ∈ (Metric.ball x₀ Rhat)ᶜ, 0 < h x)
    (hh_lim : Filter.Tendsto h (Filter.atTop.comap (fun x ↦ dist x x₀)) (nhds 0))
    {γ : ℝ} (hγ : 0 < γ) :
    ∃ u : G → ℝ, IsSol ω μ V Set.univ 0 u ∧ (∀ x, 0 ≤ u x ∧ u x ≤ γ) ∧
      Filter.Tendsto u (Filter.atTop.comap (fun x ↦ dist x x₀)) (nhds γ) := by
  classical
  let D : ℕ → Set G := fun k ↦ Metric.ball x₀ (max Rhat 0 + (k : ℝ) + 1)
  have hD_fin : ∀ k : ℕ, (D k).Finite := fun k ↦ hballs _
  have hD_mono : Monotone D := fun k m hkm ↦ by
    refine Metric.ball_subset_ball ?_
    have hk : (k : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hkm
    linarith
  have hD_cover : ∀ x : G, ∃ k : ℕ, x ∈ D k := fun x ↦ by
    obtain ⟨k, hk⟩ := exists_nat_gt (dist x x₀ - max Rhat 0)
    refine ⟨k, ?_⟩
    rw [Metric.mem_ball]
    linarith
  have hex : ∀ k : ℕ, ∃ u : G → ℝ,
      IsDirichletSol ω μ V (D k) 0 (fun _ ↦ γ) u ∧ ∀ x : G, 0 ≤ u x ∧ u x ≤ γ :=
    fun k ↦ exists_dirichletSol_const_boundary hω hfin hconn hμ (fun x ↦ (hV x).le)
      (hD_fin k) hγ.le
  let useq : ℕ → G → ℝ := fun k ↦ (hex k).choose
  have huseq_sol : ∀ k, IsDirichletSol ω μ V (D k) 0 (fun _ ↦ γ) (useq k) :=
    fun k ↦ (hex k).choose_spec.1
  have huseq_bounds : ∀ k x, 0 ≤ useq k x ∧ useq k x ≤ γ :=
    fun k x ↦ (hex k).choose_spec.2 x
  have huseq_anti : ∀ x : G, Antitone (fun k ↦ useq k x) := fun x k m hkm ↦
    dirichletSol_const_boundary_anti hω hfin hconn hμ (fun x ↦ (hV x).le)
      (hD_fin k) (hD_mono hkm) (huseq_sol k) (huseq_sol m) (fun y ↦ (huseq_bounds m y).2) x
  have huseq_bdd : ∀ x : G, BddBelow (Set.range (fun k ↦ useq k x)) := fun x ↦
    ⟨0, by rintro _ ⟨k, rfl⟩; exact (huseq_bounds k x).1⟩
  let u : G → ℝ := fun x ↦ ⨅ k, useq k x
  have hu_tendsto : ∀ x : G, Filter.Tendsto (fun k ↦ useq k x) Filter.atTop (nhds (u x)) :=
    fun x ↦ tendsto_atTop_ciInf (huseq_anti x) (huseq_bdd x)
  have hu_bounds : ∀ x : G, 0 ≤ u x ∧ u x ≤ γ := fun x ↦
    ⟨le_ciInf fun k ↦ (huseq_bounds k x).1,
      (ciInf_le (huseq_bdd x) 0).trans (huseq_bounds 0 x).2⟩
  have hu_sol : IsSol ω μ V Set.univ 0 u := by
    rw [isSol_iff_eq]
    intro x _
    obtain ⟨K, hKx⟩ := hD_cover x
    have hlim_lhs : Filter.Tendsto
        (fun k ↦ weightedGraphLaplacian ω μ (useq k) x - V x * useq k x)
        Filter.atTop (nhds (weightedGraphLaplacian ω μ u x - V x * u x)) := by
      have hlap_eq : ∀ f : G → ℝ, weightedGraphLaplacian ω μ f x =
          (μ x)⁻¹ * ∑ y ∈ (hfin x).toFinset, (f y - f x) * ω x y :=
        fun f ↦ weightedGraphLaplacian_eq_sum_of_finite hω hfin μ f x
      simp_rw [hlap_eq]
      refine Filter.Tendsto.sub (Filter.Tendsto.const_mul _ ?_)
        (Filter.Tendsto.const_mul _ (hu_tendsto x))
      induction (hfin x).toFinset using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        simp only [Finset.sum_insert ha]
        exact Filter.Tendsto.add
          (Filter.Tendsto.mul_const _ ((hu_tendsto a).sub (hu_tendsto x))) ih
    have hev_zero : ∀ᶠ k in Filter.atTop,
        weightedGraphLaplacian ω μ (useq k) x - V x * useq k x = 0 := by
      refine Filter.eventually_atTop.mpr ⟨K, fun k hk ↦ ?_⟩
      exact ((isDirichletSol_iff_eq ω μ V (D k) 0 (fun _ ↦ γ) (useq k)).mp
        (huseq_sol k)).1 x (hD_mono hk hKx)
    exact tendsto_nhds_unique hlim_lhs
      (tendsto_const_nhds.congr' (hev_zero.mono fun _ hk ↦ hk.symm))
  let Bhat := Metric.ball x₀ Rhat
  let N : Set G := Bhat ∪ ⋃ z ∈ Bhat, {y | 0 < ω z y}
  have hN_fin : N.Finite :=
    (hballs Rhat).union ((hballs Rhat).biUnion fun z _ ↦ hfin z)
  let R₁ : ℝ := max Rhat 0 + 1 + ∑ z ∈ hN_fin.toFinset, dist z x₀
  have hsumN_nn : 0 ≤ ∑ z ∈ hN_fin.toFinset, dist z x₀ :=
    Finset.sum_nonneg fun z _ ↦ dist_nonneg
  have hRhat_lt_R₁ : Rhat < R₁ := by
    have : Rhat ≤ max Rhat 0 := le_max_left Rhat 0
    linarith
  have hno_edge_to_Bhat : ∀ x ∉ Metric.ball x₀ R₁, ∀ y, 0 < ω x y → y ∉ Bhat := by
    intro x hx y hxy hy
    apply hx
    have hyx : 0 < ω y x := by rwa [hω.symm]
    have hxN : x ∈ hN_fin.toFinset := hN_fin.mem_toFinset.mpr
      (Or.inr (Set.mem_iUnion₂.mpr ⟨y, hy, hyx⟩))
    have hdist_le : dist x x₀ ≤ ∑ z ∈ hN_fin.toFinset, dist z x₀ :=
      Finset.single_le_sum (f := fun z ↦ dist z x₀) (fun z _ ↦ dist_nonneg) hxN
    have hmax_nn : 0 ≤ max Rhat 0 := le_max_right Rhat 0
    rw [Metric.mem_ball]
    linarith
  let A : Set G := Metric.ball x₀ R₁ \ Bhat
  have hA_fin : A.Finite := (hballs R₁).sdiff
  let C : ℝ := 1 + ∑ y ∈ hA_fin.toFinset, (h y)⁻¹
  have hsumA_nn : 0 ≤ ∑ y ∈ hA_fin.toFinset, (h y)⁻¹ := by
    refine Finset.sum_nonneg fun y hy ↦ ?_
    have hyA : y ∈ A := hA_fin.mem_toFinset.mp hy
    exact inv_nonneg.mpr (hh_pos y hyA.2).le
  have hC_ge_one : 1 ≤ C := by linarith
  have hC_pos : 0 < C := by linarith
  have hC_annulus : ∀ y ∈ A, 1 ≤ C * h y := by
    intro y hy
    have hyA : y ∈ hA_fin.toFinset := hA_fin.mem_toFinset.mpr hy
    have hinv_le : (h y)⁻¹ ≤ C := by
      have hle := Finset.single_le_sum (f := fun z ↦ (h z)⁻¹)
        (fun z hz ↦ inv_nonneg.mpr (hh_pos z (hA_fin.mem_toFinset.mp hz).2).le) hyA
      linarith
    have hpos_y : 0 < h y := hh_pos y hy.2
    calc (1 : ℝ) = (h y)⁻¹ * h y := (inv_mul_cancel₀ hpos_y.ne').symm
      _ ≤ C * h y := mul_le_mul_of_nonneg_right hinv_le hpos_y.le
  let w : G → ℝ := fun x ↦ if x ∈ Bhat then 0 else γ * (1 - C * h x)
  have hw_le_u : ∀ x : G, w x ≤ u x := by
    intro x
    have hw_le_uk : ∀ k : ℕ, w x ≤ useq k x := by
      intro k
      let Ωk := D k \ Metric.ball x₀ R₁
      have hΩk_fin : Ωk.Finite := (hD_fin k).sdiff
      have hw_bdry : ∀ z ∈ Ωkᶜ, w z ≤ useq k z := by
        intro z hz
        rw [Set.mem_compl_iff, Set.mem_sdiff, not_and_or, not_not] at hz
        rcases hz with hzDk | hzR₁
        · by_cases hzB : z ∈ Bhat
          · simp only [w, hzB, ↓reduceIte]
            exact (huseq_bounds k z).1
          · simp only [w, hzB, ↓reduceIte]
            have huz : useq k z = γ :=
              ((isDirichletSol_iff_eq ω μ V (D k) 0 (fun _ ↦ γ) (useq k)).mp
                (huseq_sol k)).2 z hzDk
            rw [huz]
            have hhz : 0 < h z := hh_pos z hzB
            have hCh : 0 < C * h z := mul_pos hC_pos hhz
            nlinarith
        · by_cases hzB : z ∈ Bhat
          · simp only [w, hzB, ↓reduceIte]
            exact (huseq_bounds k z).1
          · simp only [w, hzB, ↓reduceIte]
            have hzA : z ∈ A := ⟨hzR₁, hzB⟩
            have h1 := hC_annulus z hzA
            have hwz_nonpos : γ * (1 - C * h z) ≤ 0 :=
              mul_nonpos_of_nonneg_of_nonpos hγ.le (by linarith)
            exact hwz_nonpos.trans (huseq_bounds k z).1
      have hw_sub : IsDirichletSubsol ω μ V Ωk 0 (useq k) w := by
        refine ⟨fun z hz ↦ ?_, hw_bdry⟩
        have hz_not_R₁ : z ∉ Metric.ball x₀ R₁ := hz.2
        have hz_not_B : z ∉ Bhat := fun hzB ↦ hz_not_R₁
          (Metric.ball_subset_ball hRhat_lt_R₁.le hzB)
        have hlap_congr : weightedGraphLaplacian ω μ w z =
            weightedGraphLaplacian ω μ (fun y ↦ γ * (1 - C * h y)) z := by
          refine weightedGraphLaplacian_congr hω (by simp [w, hz_not_B]) fun y hy ↦ ?_
          have hy_not_B : y ∉ Bhat := hno_edge_to_Bhat z hz_not_R₁ y hy
          simp [w, hy_not_B]
        have hlap_lin : weightedGraphLaplacian ω μ (fun y ↦ γ * (1 - C * h y)) z =
            -(γ * C) * weightedGraphLaplacian ω μ h z := by
          have hfn_eq : (fun y ↦ γ * (1 - C * h y)) =
              fun y ↦ ((-(γ * C)) • h) y + γ := by
            ext y
            simp only [Pi.smul_apply, smul_eq_mul]
            ring
          rw [hfn_eq, weightedGraphLaplacian_add_const, weightedGraphLaplacian_smul]
        have hh_ineq : weightedGraphLaplacian ω μ h z ≤ -V z := by
          simpa using hh_sup z hz_not_B
        have hVz : 0 < V z := hV z
        have hhz : 0 < h z := hh_pos z hz_not_B
        have hwz : w z = γ * (1 - C * h z) := by simp [w, hz_not_B]
        have h1 : 0 ≤ γ * C := mul_nonneg hγ.le hC_pos.le
        have h2 : 0 ≤ V z * (C * h z) := mul_nonneg hVz.le (mul_nonneg hC_pos.le hhz.le)
        have h3 : 0 ≤ V z * (γ * (C - 1)) := mul_nonneg hVz.le (mul_nonneg hγ.le (by linarith))
        simp only [Pi.zero_apply]
        rw [hlap_congr, hlap_lin, hwz]
        nlinarith
      have huk_sup : IsDirichletSupersol ω μ V Ωk 0 (useq k) (useq k) := by
        refine ⟨fun z hz ↦ ?_, fun _ _ ↦ le_rfl⟩
        have heq := ((isDirichletSol_iff_eq ω μ V (D k) 0 (fun _ ↦ γ) (useq k)).mp
          (huseq_sol k)).1 z hz.1
        simp only [Pi.zero_apply] at heq ⊢
        linarith
      by_cases hxΩ : x ∈ Ωk
      · exact weak_maximum_principle_le hω hfin hconn hμ (fun z ↦ (hV z).le)
          hΩk_fin hw_sub huk_sup x hxΩ
      · exact hw_bdry x hxΩ
    exact ge_of_tendsto' (hu_tendsto x) hw_le_uk
  refine ⟨u, hu_sol, hu_bounds, ?_⟩
  let l := Filter.atTop.comap (fun x ↦ dist x x₀)
  have hev_out : ∀ᶠ x in l, x ∉ Metric.ball x₀ R₁ := by
    rw [Filter.eventually_comap]
    exact Filter.Eventually.mono (Filter.eventually_ge_atTop R₁) fun b hb x hbx hmem ↦
      not_lt.mpr (hbx ▸ hb) (Metric.mem_ball.mp hmem)
  have hlower : Filter.Tendsto (fun x ↦ γ * (1 - C * h x)) l (nhds γ) := by
    have h1 : Filter.Tendsto (fun x ↦ γ * (1 - C * h x)) l (nhds (γ * (1 - C * 0))) :=
      tendsto_const_nhds.mul (tendsto_const_nhds.sub (tendsto_const_nhds.mul hh_lim))
    simpa using h1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlower tendsto_const_nhds ?_ ?_
  · refine hev_out.mono fun x hx ↦ ?_
    have hxB : x ∉ Bhat := fun hxB ↦ hx (Metric.ball_subset_ball hRhat_lt_R₁.le hxB)
    have hwx : w x = γ * (1 - C * h x) := by simp [w, hxB]
    rw [← hwx]
    exact hw_le_u x
  · exact Filter.Eventually.of_forall fun x ↦ (hu_bounds x).2

/-- Specialization of `exists_bounded_sol_tendsto_of_supersol` to the combinatorial graph distance
$\rho(x, o)$ from a center $o \in G$. -/
theorem exists_bounded_sol_tendsto_combDist {G : Type*} [Infinite G]
    {ω : G → G → ℝ} (hω : IsGraphWeight ω) (hfin : ∀ x, {y | 0 < ω x y}.Finite)
    (hconn : (supportGraph ω hω).Connected) {μ V : G → ℝ} (hμ : ∀ x, 0 < μ x)
    (hV : ∀ x, 0 < V x) (o : G) {Rhat : ℕ} {h : G → ℝ}
    (hh_sup : IsSupersol ω μ (fun _ ↦ 0) {x | Rhat ≤ combDist ω hω o x} (-V) h)
    (hh_pos : ∀ x, Rhat ≤ combDist ω hω o x → 0 < h x)
    (hh_lim : Filter.Tendsto h (Filter.atTop.comap (fun x ↦ combDist ω hω o x)) (nhds 0))
    {γ : ℝ} (hγ : 0 < γ) :
    ∃ u : G → ℝ, IsSol ω μ V Set.univ 0 u ∧ (∀ x, 0 ≤ u x ∧ u x ≤ γ) ∧
      Filter.Tendsto u (Filter.atTop.comap (fun x ↦ combDist ω hω o x)) (nhds γ) := by
  let _ : PseudoMetricSpace G := (combMetricSpace ω hω hconn).toPseudoMetricSpace
  have hdist_eq : ∀ x : G, dist x o = (combDist ω hω o x : ℝ) := fun x ↦ by
    change (combDist ω hω x o : ℝ) = (combDist ω hω o x : ℝ)
    rw [combDist_comm]
  have hball_compl : (Metric.ball o (Rhat : ℝ))ᶜ = {x | Rhat ≤ combDist ω hω o x} := by
    ext x
    simp only [Set.mem_compl_iff, Metric.mem_ball, hdist_eq, not_lt, Set.mem_ofPred_eq,
      Nat.cast_le]
  have hballs : ∀ R : ℝ, (Metric.ball o R).Finite := by
    intro R
    by_cases hR : R ≤ 0
    · have hempty : Metric.ball o R = ∅ := by
        ext x
        simp only [Metric.mem_ball, Set.mem_empty_iff_false, iff_false, not_lt]
        exact hR.trans dist_nonneg
      rw [hempty]
      exact Set.finite_empty
    · push Not at hR
      refine (finite_combDist_le hfin hconn o ⌈R⌉₊).subset fun x hx ↦ ?_
      rw [Metric.mem_ball, hdist_eq] at hx
      rw [Set.mem_ofPred_eq]
      have hceil : (combDist ω hω o x : ℝ) ≤ (⌈R⌉₊ : ℕ) := hx.le.trans (Nat.le_ceil R)
      exact_mod_cast hceil
  have hcomap_eq : (Filter.atTop : Filter ℝ).comap (fun x ↦ dist x o) =
      (Filter.atTop : Filter ℕ).comap (fun x ↦ combDist ω hω o x) := by
    have hfun : (fun x : G ↦ dist x o) = (Nat.cast : ℕ → ℝ) ∘ fun x ↦ combDist ω hω o x :=
      funext hdist_eq
    rw [hfun, ← Filter.comap_comap, Nat.comap_cast_atTop]
  have hh_lim' : Filter.Tendsto h (Filter.atTop.comap (fun x ↦ dist x o)) (nhds 0) := by
    rwa [hcomap_eq]
  obtain ⟨u, hsol, hbounds, hlim⟩ := exists_bounded_sol_tendsto_of_supersol
    hω hfin hconn hμ hV o hballs (by rwa [hball_compl])
    (fun x hx ↦ by rw [hball_compl] at hx; exact hh_pos x hx) hh_lim' hγ
  refine ⟨u, hsol, hbounds, ?_⟩
  rwa [← hcomap_eq]

/-- Under the hypotheses of `exists_bounded_sol_tendsto_of_supersol`, the space of bounded global
solutions of $\Delta u - V u = 0$ on $G$ is infinite. -/
theorem infinite_bounded_sol_of_supersol {G : Type*} [Infinite G] [PseudoMetricSpace G]
    {ω : G → G → ℝ} (hω : IsGraphWeight ω) (hfin : ∀ x, {y | 0 < ω x y}.Finite)
    (hconn : (supportGraph ω hω).Connected) {μ V : G → ℝ} (hμ : ∀ x, 0 < μ x)
    (hV : ∀ x, 0 < V x) (x₀ : G) (hballs : ∀ R : ℝ, (Metric.ball x₀ R).Finite)
    {Rhat : ℝ} {h : G → ℝ}
    (hh_sup : IsSupersol ω μ (fun _ ↦ 0) (Metric.ball x₀ Rhat)ᶜ (-V) h)
    (hh_pos : ∀ x ∈ (Metric.ball x₀ Rhat)ᶜ, 0 < h x)
    (hh_lim : Filter.Tendsto h (Filter.atTop.comap (fun x ↦ dist x x₀)) (nhds 0)) :
    {u : G → ℝ | IsSol ω μ V Set.univ 0 u ∧ BddAbove (Set.range (fun x ↦ |u x|))}.Infinite := by
  let l := Filter.atTop.comap (fun x ↦ dist x x₀)
  have hl_neBot : Filter.NeBot l := by
    rw [Filter.comap_neBot_iff]
    intro s hs
    obtain ⟨R, hR⟩ := Filter.mem_atTop_sets.mp hs
    obtain ⟨x, _, hx⟩ := Set.infinite_univ.exists_notMem_finite (hballs R)
    rw [Metric.mem_ball, not_lt] at hx
    exact ⟨x, hR _ hx⟩
  have hex : ∀ γ : ℝ, 0 < γ → ∃ u : G → ℝ, IsSol ω μ V Set.univ 0 u ∧
      (∀ x, 0 ≤ u x ∧ u x ≤ γ) ∧ Filter.Tendsto u l (nhds γ) :=
    fun γ hγ ↦ exists_bounded_sol_tendsto_of_supersol
      hω hfin hconn hμ hV x₀ hballs hh_sup hh_pos hh_lim hγ
  let solOf : ℝ → (G → ℝ) := fun γ ↦ if hγ : 0 < γ then (hex γ hγ).choose else 0
  have hsolOf : ∀ {γ : ℝ} (hγ : 0 < γ), solOf γ = (hex γ hγ).choose :=
    fun hγ ↦ by simp [solOf, hγ]
  have hinj : Set.InjOn solOf (Set.Ioi (0 : ℝ)) := by
    intro γ₁ hγ₁ γ₂ hγ₂ heq
    have h1 : Filter.Tendsto (solOf γ₁) l (nhds γ₁) := by
      rw [hsolOf hγ₁]
      exact (hex γ₁ hγ₁).choose_spec.2.2
    have h2 : Filter.Tendsto (solOf γ₂) l (nhds γ₂) := by
      rw [hsolOf hγ₂]
      exact (hex γ₂ hγ₂).choose_spec.2.2
    rw [heq] at h1
    exact tendsto_nhds_unique h1 h2
  refine ((Set.Ioi_infinite (0 : ℝ)).image hinj).mono ?_
  rintro _ ⟨γ, hγ : 0 < γ, rfl⟩
  have hspec := (hex γ hγ).choose_spec
  refine ⟨?_, ⟨γ, ?_⟩⟩
  · rw [hsolOf hγ]
    exact hspec.1
  · rintro _ ⟨x, rfl⟩
    have hb : 0 ≤ solOf γ x ∧ solOf γ x ≤ γ := by
      rw [hsolOf hγ]
      exact hspec.2.1 x
    dsimp only
    rw [abs_of_nonneg hb.1]
    exact hb.2

end NonuniquenessCriterion

section Witness

private noncomputable def fastRayWeight (m n : ℕ) : ℝ :=
  if n = m + 1 then (3 : ℝ) ^ (m + 1)
  else if m = n + 1 then (3 : ℝ) ^ (n + 1)
  else 0

private lemma fastRayWeight_nonneg (m n : ℕ) : 0 ≤ fastRayWeight m n := by
  simp only [fastRayWeight]
  split_ifs <;> positivity

private lemma fastRayWeight_symm (m n : ℕ) : fastRayWeight m n = fastRayWeight n m := by
  simp only [fastRayWeight]
  split_ifs <;> first | omega | rfl

private lemma fastRayWeight_diag (m : ℕ) : fastRayWeight m m = 0 := by
  simp only [fastRayWeight]
  split_ifs with h1
  · omega
  · rfl

private lemma fastRayWeight_summable (m : ℕ) : Summable (fastRayWeight m) := by
  refine summable_of_ne_finset_zero
    (s := SimpleGraph.natRayGraph.neighborFinset m) fun n hn ↦ ?_
  rw [SimpleGraph.mem_neighborFinset, SimpleGraph.natRayGraph_adj, not_or] at hn
  have h1 : n ≠ m + 1 := fun h ↦ hn.1 h.symm
  have h2 : m ≠ n + 1 := fun h ↦ hn.2 h.symm
  simp [fastRayWeight, h1, h2]

private theorem fastRayIsGraphWeight : IsGraphWeight fastRayWeight :=
  ⟨fastRayWeight_nonneg, fastRayWeight_symm, fastRayWeight_diag, fastRayWeight_summable⟩

private lemma supportGraph_fastRayWeight :
    supportGraph fastRayWeight fastRayIsGraphWeight = SimpleGraph.natRayGraph := by
  ext m n
  rw [supportGraph_adj, fastRayWeight, SimpleGraph.natRayGraph_adj]
  split_ifs with h1 h2
  · exact ⟨fun _ ↦ Or.inl h1.symm, fun _ ↦ by positivity⟩
  · exact ⟨fun _ ↦ Or.inr h2.symm, fun _ ↦ by positivity⟩
  · refine ⟨fun h ↦ absurd h (lt_irrefl 0), fun h ↦ ?_⟩
    rcases h with h | h
    · exact absurd h.symm h1
    · exact absurd h.symm h2

/-- Joint intended-domain non-vacuity witness for `exists_bounded_sol_tendsto_of_supersol` on
`ℕ` with edge weights $\omega(n, n+1) = 3^{n+1}$, unit vertex measure $\mu \equiv 1$, potential
$V(n) = \frac{1}{2}(3/2)^n > 0$, center $x_0 = 0$, barrier radius $\hat{R} = \frac{1}{2}$, and
radial supersolution $h(n) = 2^{-n}$. -/
theorem exists_nonuniqueness_witness :
    ∃ (ω : ℕ → ℕ → ℝ) (hω : IsGraphWeight ω) (_ : ∀ x, {y | 0 < ω x y}.Finite)
      (_ : (supportGraph ω hω).Connected) (μ V : ℕ → ℝ) (x₀ : ℕ) (Rhat : ℝ) (h : ℕ → ℝ),
      let _ : PseudoMetricSpace ℕ := (combMetricSpace ω hω ‹_›).toPseudoMetricSpace
      (∀ x, 0 < μ x) ∧ (∀ x, 0 < V x) ∧ (∀ R : ℝ, (Metric.ball x₀ R).Finite) ∧
        IsSupersol ω μ (fun _ ↦ 0) (Metric.ball x₀ Rhat)ᶜ (-V) h ∧
        (∀ x ∈ (Metric.ball x₀ Rhat)ᶜ, 0 < h x) ∧
        Filter.Tendsto h (Filter.atTop.comap (fun x ↦ dist x x₀)) (nhds 0) := by
  have hω : IsGraphWeight fastRayWeight := fastRayIsGraphWeight
  have hfin : ∀ m : ℕ, {n : ℕ | 0 < fastRayWeight m n}.Finite := fun m ↦ by
    refine (SimpleGraph.natRayGraph.neighborFinset m).finite_toSet.subset fun n hn ↦ ?_
    rw [Set.mem_ofPred_eq] at hn
    rw [Finset.mem_coe, SimpleGraph.mem_neighborFinset, ← supportGraph_fastRayWeight,
      supportGraph_adj]
    exact hn
  have hconn : (supportGraph fastRayWeight hω).Connected := by
    rw [supportGraph_fastRayWeight]
    exact SimpleGraph.natRayGraph_connected
  let μ : ℕ → ℝ := fun _ ↦ 1
  let V : ℕ → ℝ := fun n ↦ (1 / 2 : ℝ) * (3 / 2 : ℝ) ^ n
  let h : ℕ → ℝ := fun n ↦ (1 / 2 : ℝ) ^ n
  let pm : PseudoMetricSpace ℕ := (combMetricSpace fastRayWeight hω hconn).toPseudoMetricSpace
  have hdist : ∀ n : ℕ, @dist ℕ pm.toDist n 0 = (n : ℝ) := fun n ↦ by
    change ((supportGraph fastRayWeight hω).dist n 0 : ℝ) = (n : ℝ)
    have hnat := combDist_natRayGraph n 0
    rw [combDist_def, supportGraph_simpleGraphWeight] at hnat
    rw [supportGraph_fastRayWeight, hnat]
    cases n <;> simp
  have hballs : ∀ R : ℝ, (@Metric.ball ℕ pm 0 R).Finite := by
    intro R
    by_cases hR : R ≤ 0
    · have hempty : @Metric.ball ℕ pm 0 R = ∅ := by
        ext n
        simp only [Metric.mem_ball, Set.mem_empty_iff_false, iff_false, not_lt]
        exact hR.trans (@dist_nonneg ℕ pm _ _)
      rw [hempty]
      exact Set.finite_empty
    · push Not at hR
      refine (Finset.range (⌈R⌉₊ + 1)).finite_toSet.subset fun n hn ↦ ?_
      rw [Metric.mem_ball, hdist] at hn
      rw [Finset.mem_coe, Finset.mem_range]
      have hceil : (n : ℝ) < ((⌈R⌉₊ + 1 : ℕ) : ℝ) := by
        have h1 : (n : ℝ) ≤ (⌈R⌉₊ : ℕ) := hn.le.trans (Nat.le_ceil R)
        push_cast
        linarith
      exact_mod_cast hceil
  have hcompl : ∀ n : ℕ, n ∈ (@Metric.ball ℕ pm 0 (1 / 2 : ℝ))ᶜ ↔ 1 ≤ n := fun n ↦ by
    simp only [Set.mem_compl_iff, Metric.mem_ball, hdist, not_lt]
    constructor
    · intro hle
      by_contra h0
      have hn0 : n = 0 := by omega
      subst hn0
      norm_num at hle
    · intro hn1
      have : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn1
      linarith
  have hlap_h : ∀ n : ℕ, 1 ≤ n → weightedGraphLaplacian fastRayWeight μ h n = -V n := by
    intro n hn1
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn1
    rw [Nat.add_comm]
    rw [weightedGraphLaplacian_eq_sum_of_subset hω
      (s := SimpleGraph.natRayGraph.neighborFinset (m + 1)) (fun y hy ↦ by
        rw [SimpleGraph.mem_neighborFinset, ← supportGraph_fastRayWeight, supportGraph_adj]
        exact hy),
      SimpleGraph.natRayGraph_neighborFinset_succ, Finset.sum_pair (by omega)]
    have hw_left : fastRayWeight (m + 1) m = (3 : ℝ) ^ (m + 1) := by
      simp only [fastRayWeight]
      split_ifs with h1
      · omega
      · rfl
    have hw_right : fastRayWeight (m + 1) (m + 2) = (3 : ℝ) ^ (m + 2) := by
      simp only [fastRayWeight, ↓reduceIte]
    simp only [μ, inv_one, one_mul, hw_left, hw_right, h, V, pow_succ]
    have hpow : (1 / 2 : ℝ) ^ m * (3 : ℝ) ^ m = (3 / 2 : ℝ) ^ m := by
      rw [← mul_pow]
      norm_num
    linarith
  have hh_lim : Filter.Tendsto h
      (Filter.atTop.comap (fun x : ℕ ↦ @dist ℕ pm.toDist x 0)) (nhds 0) := by
    have hfun : (fun x : ℕ ↦ @dist ℕ pm.toDist x 0) = fun x : ℕ ↦ (x : ℝ) := funext hdist
    rw [hfun, Nat.comap_cast_atTop]
    exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  exact ⟨fastRayWeight, hω, hfin, hconn, μ, V, 0, 1 / 2, h,
    fun _ ↦ one_pos, fun n ↦ by positivity, hballs,
    fun n hn ↦ by simp [hlap_h n ((hcompl n).mp hn)],
    fun n _ ↦ by positivity, hh_lim⟩

/-- **Necessity of finite metric balls**: when the finite-ball hypothesis
`∀ R, (Metric.ball x₀ R).Finite` is omitted, there exist an infinite connected locally finite
weighted graph, a genuine unbounded `MetricSpace` on `G`, positive `μ, V`, and a positive exterior
supersolution `h` of $\Delta h = -V$ outside `Metric.ball x₀ 1` tending to `0` as
`dist x x₀ → ∞`, yet every bounded global solution of $\Delta u - V u = 0$ is identically `0`
(so no solution tends to `1`). -/
theorem exists_not_bounded_sol_tendsto_without_finite_balls :
    ∃ (ω : ℕ → ℕ → ℝ) (hω : IsGraphWeight ω) (_ : ∀ x, {y | 0 < ω x y}.Finite)
      (_ : (supportGraph ω hω).Connected) (μ V : ℕ → ℝ) (x₀ : ℕ) (Rhat : ℝ) (h : ℕ → ℝ)
      (ms : MetricSpace ℕ),
      let _ : PseudoMetricSpace ℕ := ms.toPseudoMetricSpace
      (∀ x, 0 < μ x) ∧ (∀ x, 0 < V x) ∧
        IsSupersol ω μ (fun _ ↦ 0) (Metric.ball x₀ Rhat)ᶜ (-V) h ∧
        (∀ x ∈ (Metric.ball x₀ Rhat)ᶜ, 0 < h x) ∧
        Filter.Tendsto h (Filter.atTop.comap (fun x ↦ dist x x₀)) (nhds 0) ∧
        (∀ u : ℕ → ℝ, IsSol ω μ V Set.univ 0 u →
          BddAbove (Set.range (fun x ↦ |u x|)) → u = 0) := by
  let ω := simpleGraphWeight SimpleGraph.natRayGraph
  have hω := isGraphWeight_simpleGraphWeight_natRayGraph
  have hfin := locallyFinite_simpleGraphWeight_natRayGraph
  have hconn := connected_supportGraph_natRayGraph
  let μ : ℕ → ℝ := fun _ ↦ 1
  let V : ℕ → ℝ := fun n ↦ (1 / 2 : ℝ) ^ n
  let h : ℕ → ℝ := fun n ↦ if Even n then 0 else (1 / 2 : ℝ) ^ n
  let proj : ℕ → ℝ := fun n ↦ if Even n then 0 else (n : ℝ) + 2
  let d : ℕ → ℕ → ℝ := fun m n ↦ if m = n then 0 else max (1 / 2) |proj m - proj n|
  have hd_nonneg : ∀ m n, 0 ≤ d m n := fun m n ↦ by
    simp only [d]; split_ifs
    · exact le_rfl
    · exact le_trans (by norm_num) (le_max_left _ _)
  let ms : MetricSpace ℕ :=
    { dist := d
      dist_self := fun m ↦ by simp [d]
      dist_comm := fun m n ↦ by
        simp only [d]
        by_cases hmn : m = n
        · subst hmn; simp
        · simp [hmn, Ne.symm hmn, abs_sub_comm]
      dist_triangle := fun x y z ↦ by
        by_cases hxz : x = z
        · subst hxz; simp only [d, ↓reduceIte]; exact add_nonneg (hd_nonneg _ _) (hd_nonneg _ _)
        by_cases hxy : x = y
        · subst hxy; simp only [d, ↓reduceIte, zero_add]; exact le_rfl
        by_cases hyz : y = z
        · subst hyz; simp only [d, ↓reduceIte, add_zero]; exact le_rfl
        simp only [d, hxz, hxy, hyz, ↓reduceIte, max_le_iff]
        refine ⟨?_, ?_⟩
        · exact le_add_of_le_of_nonneg (le_max_left _ _)
            (le_trans (by norm_num) (le_max_left _ _))
        · calc
            |proj x - proj z| ≤ |proj x - proj y| + |proj y - proj z| := abs_sub_le _ _ _
            _ ≤ max (1 / 2) |proj x - proj y| + max (1 / 2) |proj y - proj z| :=
              add_le_add (le_max_right _ _) (le_max_right _ _)
      eq_of_dist_eq_zero := fun {m n} hmn ↦ by
        by_contra hne
        simp only [d, hne, ↓reduceIte] at hmn
        have : (1 / 2 : ℝ) ≤ 0 := hmn ▸ le_max_left _ _
        norm_num at this
      edist_dist := fun _ _ ↦ rfl }
  let pm : PseudoMetricSpace ℕ := ms.toPseudoMetricSpace
  have hdist0 : ∀ n : ℕ, @dist ℕ pm.toDist n 0 =
      if Even n then (if n = 0 then 0 else 1 / 2) else (n : ℝ) + 2 := fun n ↦ by
    change d n 0 = _
    by_cases hn0 : n = 0
    · subst hn0; simp [d]
    · simp only [d, hn0, ↓reduceIte, proj, Even.zero, sub_zero]
      by_cases hev : Even n
      · simp [hev]
      · simp only [hev, ↓reduceIte]
        have hpos : (0 : ℝ) ≤ (n : ℝ) + 2 := by positivity
        rw [abs_of_nonneg hpos, max_eq_right (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])]
  have hcompl : ∀ n : ℕ, n ∈ (@Metric.ball ℕ pm 0 1)ᶜ ↔ ¬ Even n := fun n ↦ by
    simp only [Set.mem_compl_iff, Metric.mem_ball, hdist0, not_lt]
    by_cases hev : Even n
    · simp only [hev, ↓reduceIte]
      split_ifs <;> norm_num
    · simp only [hev, ↓reduceIte, not_false_eq_true, iff_true]
      linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have hlap0 : ∀ w : ℕ → ℝ, weightedGraphLaplacian ω μ w 0 = w 1 - w 0 := fun w ↦ by
    rw [weightedGraphLaplacian_eq_sum_of_subset hω
      (s := SimpleGraph.natRayGraph.neighborFinset 0) (fun y hy ↦ by
        rw [SimpleGraph.mem_neighborFinset,
          ← supportGraph_simpleGraphWeight SimpleGraph.natRayGraph]
        exact hy),
      SimpleGraph.natRayGraph_neighborFinset_zero, Finset.sum_singleton]
    simp [μ]
  have hlap_succ : ∀ (w : ℕ → ℝ) (m : ℕ),
      weightedGraphLaplacian ω μ w (m + 1) = (w m - w (m + 1)) + (w (m + 2) - w (m + 1)) := by
    intro w m
    rw [weightedGraphLaplacian_eq_sum_of_subset hω
      (s := SimpleGraph.natRayGraph.neighborFinset (m + 1)) (fun y hy ↦ by
        rw [SimpleGraph.mem_neighborFinset,
          ← supportGraph_simpleGraphWeight SimpleGraph.natRayGraph]
        exact hy),
      SimpleGraph.natRayGraph_neighborFinset_succ, Finset.sum_pair (by omega)]
    simp [μ]
  have hlap_h : ∀ n : ℕ, ¬ Even n → weightedGraphLaplacian ω μ h n ≤ -V n := fun n hodd ↦ by
    have hn1 : 1 ≤ n := by
      rcases eq_or_ne n 0 with rfl | hne
      · exact absurd Even.zero hodd
      · omega
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn1
    rw [Nat.add_comm] at hodd ⊢
    rw [hlap_succ]
    have hev_m : Even m := by
      rw [Nat.even_add_one] at hodd
      exact not_not.mp hodd
    have hev_m2 : Even (m + 2) := by
      simpa [Nat.even_add_one] using hev_m
    simp only [h, hev_m, hev_m2, hodd, ↓reduceIte, zero_sub, V]
    have hpow_nonneg : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (m + 1) := by positivity
    linarith
  have hh_lim : Filter.Tendsto h
      (Filter.atTop.comap (fun x : ℕ ↦ @dist ℕ pm.toDist x 0)) (nhds 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
    rw [Filter.eventually_comap]
    refine Filter.eventually_atTop.mpr ⟨max 1 ((N : ℝ) + 2), fun b hb x hx ↦ ?_⟩
    subst hx
    have hge1 : 1 ≤ @dist ℕ pm.toDist x 0 := le_trans (le_max_left _ _) hb
    have hodd : ¬ Even x := (hcompl x).mp (by simp [Metric.mem_ball, not_lt.mpr hge1])
    have hx_dist : @dist ℕ pm.toDist x 0 = (x : ℝ) + 2 := by
      simp [hdist0, hodd]
    have hNle : (N : ℝ) + 2 ≤ (x : ℝ) + 2 := hx_dist ▸ le_trans (le_max_right _ _) hb
    have hNx : N ≤ x := by exact_mod_cast (by linarith : (N : ℝ) ≤ (x : ℝ))
    simp only [h, hodd, ↓reduceIte, Real.dist_eq, sub_zero]
    rw [abs_of_nonneg (by positivity)]
    exact lt_of_le_of_lt
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) hNx) hN
  have hunique : ∀ u : ℕ → ℝ, IsSol ω μ V Set.univ 0 u →
      BddAbove (Set.range (fun x ↦ |u x|)) → u = 0 := by
    intro u hu ⟨B, hB⟩
    have hrec0 : u 1 - u 0 = u 0 := by
      have h0 := (isSol_iff_eq ω μ V Set.univ 0 u).mp hu 0 (Set.mem_univ 0)
      rw [hlap0] at h0
      simp only [V, pow_zero, Pi.zero_apply] at h0
      linarith
    have hrec_succ : ∀ m : ℕ, u (m + 2) - u (m + 1) =
        (u (m + 1) - u m) + V (m + 1) * u (m + 1) := fun m ↦ by
      have hm := (isSol_iff_eq ω μ V Set.univ 0 u).mp hu (m + 1) (Set.mem_univ _)
      rw [hlap_succ] at hm
      simp only [Pi.zero_apply] at hm
      linarith
    have hu0_nonpos : u 0 ≤ 0 := by
      by_contra hpos
      push Not at hpos
      have hstep : ∀ n : ℕ, u 0 ≤ u (n + 1) - u n ∧ 0 < u (n + 1) := fun n ↦ by
        induction n with
        | zero => exact ⟨hrec0.ge, by linarith⟩
        | succ k ih =>
          have hVk : 0 ≤ V (k + 1) := by positivity
          have hdiff : u 0 ≤ u (k + 2) - u (k + 1) := by
            rw [hrec_succ]
            nlinarith [ih.1, ih.2]
          exact ⟨hdiff, by linarith [ih.2]⟩
      have hlin : ∀ n : ℕ, ((n + 1 : ℕ) : ℝ) * u 0 ≤ u n := fun n ↦ by
        induction n with
        | zero => simp
        | succ k ih =>
          have := (hstep k).1
          push_cast at ih ⊢
          linarith
      obtain ⟨N, hN⟩ := exists_nat_gt (B / u 0)
      have hBN : B < ((N + 1 : ℕ) : ℝ) * u 0 := by
        have h1 : B < (N : ℝ) * u 0 := (div_lt_iff₀ hpos).mp hN
        push_cast
        linarith
      have hleB : |u N| ≤ B := hB ⟨N, rfl⟩
      have hle_abs : u N ≤ |u N| := le_abs_self _
      linarith [hlin N]
    have hu0_nonneg : 0 ≤ u 0 := by
      by_contra hneg
      push Not at hneg
      have hneg0 : (-u) 1 - (-u) 0 = (-u) 0 := by simp; linarith
      have hneg_succ : ∀ m : ℕ, (-u) (m + 2) - (-u) (m + 1) =
          ((-u) (m + 1) - (-u) m) + V (m + 1) * (-u) (m + 1) := fun m ↦ by
        simp only [Pi.neg_apply]; linarith [hrec_succ m]
      have hstep : ∀ n : ℕ, (-u) 0 ≤ (-u) (n + 1) - (-u) n ∧ 0 < (-u) (n + 1) := fun n ↦ by
        induction n with
        | zero => exact ⟨hneg0.ge, by simp only [Pi.neg_apply] at hneg0 ⊢; linarith⟩
        | succ k ih =>
          have hVk : 0 ≤ V (k + 1) := by positivity
          have hdiff : (-u) 0 ≤ (-u) (k + 2) - (-u) (k + 1) := by
            rw [hneg_succ]
            nlinarith [ih.1, ih.2]
          exact ⟨hdiff, by simp only [Pi.neg_apply] at ih hdiff ⊢; linarith [ih.2]⟩
      have hlin : ∀ n : ℕ, ((n + 1 : ℕ) : ℝ) * (-u) 0 ≤ (-u) n := fun n ↦ by
        induction n with
        | zero => simp
        | succ k ih =>
          have := (hstep k).1
          push_cast at ih ⊢
          linarith
      have hpos' : 0 < (-u) 0 := by simp; linarith
      obtain ⟨N, hN⟩ := exists_nat_gt (B / (-u) 0)
      have hBN : B < ((N + 1 : ℕ) : ℝ) * (-u) 0 := by
        have h1 : B < (N : ℝ) * (-u) 0 := (div_lt_iff₀ hpos').mp hN
        push_cast
        linarith
      have hleB : |u N| ≤ B := hB ⟨N, rfl⟩
      have hle_abs : (-u) N ≤ |u N| := by simp [neg_le_abs]
      linarith [hlin N]
    have hu0 : u 0 = 0 := le_antisymm hu0_nonpos hu0_nonneg
    ext n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      rcases n with _ | _ | k
      · exact hu0
      · simp only [Pi.zero_apply]; linarith
      · have ih1 := ih k (by omega)
        have ih2 := ih (k + 1) (by omega)
        have hs := hrec_succ k
        rw [ih1, ih2] at hs
        simp only [Pi.zero_apply, sub_zero, mul_zero, add_zero] at hs
        exact hs
  exact ⟨ω, hω, hfin, hconn, μ, V, 0, 1, h, ms,
    fun _ ↦ one_pos, fun n ↦ by positivity,
    fun n hn ↦ by simp [hlap_h n ((hcompl n).mp hn)],
    fun n hn ↦ by
      have hodd := (hcompl n).mp hn
      simp [h, hodd],
    hh_lim, hunique⟩

end Witness

end Papers.arxiv_2406_06505
