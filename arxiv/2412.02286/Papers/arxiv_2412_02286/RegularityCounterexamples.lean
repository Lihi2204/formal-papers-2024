module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Levin, José M. Ramón, Juan
   Ruiz-Alvarez, Dionisio F. Yáñez, "Weighted Essentially Non-Oscillatory Shepard method",
   arXiv:2412.02286, https://arxiv.org/abs/2412.02286v1. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Papers.arxiv_2412_02286.SmoothnessIndicators
public import Papers.arxiv_2412_02286.Weights

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Regularity, Partition-of-Unity, and Disconnected-Domain Counterexamples

Formalization under standard Lean axioms of standing-assumption counterexamples illustrating
the exact hypotheses needed for partition of unity, nodal $C^\nu$ regularity, and smooth-region
convergence of the linear and WENO-Shepard operators:

1. **Compact-support denominator vanishing outside node balls
   (`exists_sum_linearShepardWeight_ne_one_of_compactSupport`)**: for any compactly supported
   weight $\omega$, outside a sufficiently large ball every shifted weight $\omega_j(x)$ vanishes,
   so $\sum_j \omega_j(x) = \sum_j W_j(x) = \sum_j \mathcal{W}_j(x) = 0 \ne 1$.
2. **Interior denominator vanishing when $c \le 1$ (`counterexample_support_le_one_on_domain`)**:
   on $\Omega = (0, 1) \subset \mathbb{R}$ with quasi-uniform nodes $\{1/4, 3/4\}$ at fill distance
   $h = 1/4$ and Wendland's $W_2$ weight of support size $c = 1$, every shifted weight vanishes at
   $x = 1/2 \in \Omega$, yielding zero denominator and unit error on $f \equiv 1$.
3. **Nodal non-differentiability when $\omega'(0) \ne 0$
   (`counterexample_teo1_not_differentiableAt_node`)**: even if $\omega \in C^\infty_c(\mathbb{R})$
   is nonnegative and $\sum_j \omega_j(x) > 0$ on $\Omega$, the radial map
   $x \mapsto \omega(\|x_1 - x\| / h)$ has a conical cusp at $x = x_1$ when $\omega'(0) \ne 0$,
   preventing differentiability of $\mathcal{I}_{\mathrm{WENO-S}}$ at $x_1$.
4. **Disconnected domain failure of $O(h)$ convergence
   (`counterexample_teo2_disconnected_domain`)**: on $\Omega = (-3, -1) \cup (1, 3)$,
   $f(x) = \mathbf{1}_{(0, \infty)}(x)$ is $C^\infty(\overline{\Omega})$ (and $C^\infty(\Omega)$)
   with vanishing derivatives, yet WENO-Shepard with support $c = 4$ incurs error $3/19$ at
   $x_0 = -3/2$.

## Main declarations

* `Papers.arxiv_2412_02286.exists_sum_linearShepardWeight_ne_one_of_compactSupport`
* `Papers.arxiv_2412_02286.counterexample_support_le_one_on_domain`
* `Papers.arxiv_2412_02286.cuspBump`, `Papers.arxiv_2412_02286.cuspBump_def`
* `Papers.arxiv_2412_02286.cuspWeight`, `Papers.arxiv_2412_02286.cuspWeight_def`
* `Papers.arxiv_2412_02286.counterexample_teo1_not_differentiableAt_node`
* `Papers.arxiv_2412_02286.counterexample_teo2_disconnected_domain`

## Source correspondence

`nonlinearshepard_v3.tex` (`arXiv:2412.02286v1`):
* Section 2 (lines 134, 195): global vs. positive-denominator partition-of-unity domain.
* Section 3, Theorem 3.1: radial $C^\nu(\mathbb{R}^n)$ vs. univariate
  $C^\nu(\mathbb{R})$ kernel regularity.
* Section 3, Theorem 3.2: convexity of $\Omega$ and support size $c > 1$.

## Formalization Notes

Each theorem in this module provides a formal counterexample under the paper's standing assumptions
for an omitted or unstated hypothesis documented in `README.md#formalization-notes`.
-/

@[expose] public section

open Filter Set Function
open scoped InnerProductSpace Topology

namespace Papers.arxiv_2412_02286

private lemma norm_fin_one (u : EuclideanSpace ℝ (Fin 1)) : ‖u‖ = |u 0| := by
  rw [PiLp.norm_eq_of_L2, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs]

private lemma dist_fin_one (u v : EuclideanSpace ℝ (Fin 1)) : dist u v = |u 0 - v 0| := by
  rw [dist_eq_norm, norm_fin_one]
  rfl

private lemma injective_fin_two {α : Type*} {f : Fin 2 → α} (hne : f 0 ≠ f 1) :
    Function.Injective f := by
  intro i j hij
  fin_cases i <;> fin_cases j <;>
    first | rfl | exact (hne hij).elim | exact (hne hij.symm).elim

private lemma separationRadius_fin_two {n : ℕ} {nodes : Fin 2 → EuclideanSpace ℝ (Fin n)}
    (hne : nodes 0 ≠ nodes 1) :
    Metric.separationRadius (Set.range nodes) = dist (nodes 0) (nodes 1) / 2 := by
  let X : Set (EuclideanSpace ℝ (Fin n)) := Set.range nodes
  have hset : (fun p : X × X ↦ dist p.1.1 p.2.1) '' {p : X × X | p.1 ≠ p.2} =
      {dist (nodes 0) (nodes 1)} := by
    ext r
    constructor
    · rintro ⟨⟨⟨a, ja, rfl⟩, ⟨b, jb, rfl⟩⟩, hab, rfl⟩
      have hjab : ja ≠ jb := fun h ↦ hab (Subtype.ext (congrArg nodes h))
      fin_cases ja <;> fin_cases jb
      · exact (hjab rfl).elim
      · rfl
      · exact dist_comm (nodes 1) (nodes 0)
      · exact (hjab rfl).elim
    · rintro rfl
      exact ⟨(⟨nodes 0, ⟨0, rfl⟩⟩, ⟨nodes 1, ⟨1, rfl⟩⟩),
        fun h ↦ hne (Subtype.ext_iff.mp h), rfl⟩
  rw [Metric.separationRadius_def, hset, csInf_singleton]
  ring

private lemma sum_shiftedWeight_pos_nonneg_on {N n : ℕ} {ω : ℝ → ℝ}
    {nodes : Fin N → EuclideanSpace ℝ (Fin n)} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ_bdd : Bornology.IsBounded Ω) (hΩ_ne : Ω.Nonempty)
    {h : ℝ} (hh : h = Metric.fillDistance (Set.range nodes) Ω) (hh_pos : 0 < h)
    (hω_nonneg : ∀ r ≥ 0, 0 ≤ ω r) (hω_pos : ∀ r ∈ Set.Icc (0 : ℝ) 1, 0 < ω r) :
    ∀ x ∈ Ω, 0 < ∑ j : Fin N, shiftedWeight ω h (nodes j) x := by
  intro x hx
  have hne_N : Nonempty (Fin N) := by
    by_contra hempty
    have hh0 : h = 0 := by
      rw [hh, Set.range_eq_empty_iff.mpr ⟨fun j ↦ hempty ⟨j⟩⟩, Metric.fillDistance_empty_left]
    linarith
  obtain ⟨j₀, _, hj₀⟩ := Finset.exists_min_image Finset.univ (fun j ↦ dist x (nodes j))
    Finset.univ_nonempty
  have hdist_le : dist x (nodes j₀) ≤ h :=
    ((Metric.le_infDist (Set.range_nonempty nodes)).mpr (by
      rintro _ ⟨j, rfl⟩; exact hj₀ j (Finset.mem_univ j))).trans
      ((Metric.fillDistance_le_iff hΩ_ne hΩ_bdd).mp hh.symm.le x hx)
  have hmem : ‖nodes j₀ - x‖ / h ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (norm_nonneg _) hh_pos.le,
      (div_le_one hh_pos).mpr (by simpa only [dist_eq_norm, norm_sub_rev] using hdist_le)⟩
  exact lt_of_lt_of_le (by rw [shiftedWeight_def]; exact hω_pos _ hmem)
    (Finset.single_le_sum (fun j (_ : j ∈ (Finset.univ : Finset (Fin N))) ↦ by
      rw [shiftedWeight_def]; exact hω_nonneg _ (div_nonneg (norm_nonneg _) hh_pos.le))
      (Finset.mem_univ j₀))

/-! ### 1. Partition of Unity Domain and Denominator Vanishing for $c \le 1$ -/

/-- Outside a sufficiently large ball, every compactly supported shifted radial weight vanishes, so
the weight denominator vanishes and both the linear Shepard weights and the WENO-Shepard weights
sum to `0` rather than `1`. -/
theorem exists_sum_linearShepardWeight_ne_one_of_compactSupport
    {N n : ℕ} (hN : 1 ≤ N) (hn : 1 ≤ n) {h : ℝ} (hh : 0 < h)
    (nodes : Fin N → EuclideanSpace ℝ (Fin n)) (ind : Fin N → ℝ) (eps t : ℝ)
    {ω : ℝ → ℝ} (hsupp : ∃ R > 0, ∀ r ≥ R, ω r = 0) :
    ∃ x : EuclideanSpace ℝ (Fin n),
      (∀ j : Fin N, shiftedWeight ω h (nodes j) x = 0) ∧
      ∑ j : Fin N, shiftedWeight ω h (nodes j) x = 0 ∧
      (∑ j : Fin N, linearShepardWeight ω h nodes j x = 0 ∧
        ∑ j : Fin N, linearShepardWeight ω h nodes j x ≠ 1) ∧
      (∑ j : Fin N, wenoWeight ω h nodes ind eps t j x = 0 ∧
        ∑ j : Fin N, wenoWeight ω h nodes ind eps t j x ≠ 1) := by
  obtain ⟨R, hR_pos, hR_zero⟩ := hsupp
  let i₀ : Fin N := ⟨0, hN⟩
  let M : ℝ := Finset.univ.sup' ⟨i₀, Finset.mem_univ i₀⟩ (fun j ↦ ‖nodes j‖)
  have hM_nonneg : 0 ≤ M :=
    (norm_nonneg (nodes i₀)).trans (Finset.le_sup' (fun j ↦ ‖nodes j‖) (Finset.mem_univ i₀))
  let x : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, hn⟩ (M + R * h)
  have hx_norm : ‖x‖ = M + R * h := by rw [PiLp.norm_single, Real.norm_of_nonneg (by positivity)]
  have hshift_zero : ∀ j : Fin N, shiftedWeight ω h (nodes j) x = 0 := fun j ↦ by
    have hj_le : ‖nodes j‖ ≤ M := Finset.le_sup' (fun k ↦ ‖nodes k‖) (Finset.mem_univ j)
    have hsub : ‖x‖ - ‖nodes j‖ ≤ ‖nodes j - x‖ := by
      rw [norm_sub_rev]; exact norm_sub_norm_le x (nodes j)
    rw [shiftedWeight_def]
    exact hR_zero _ ((le_div_iff₀ hh).mpr (by linarith))
  have hshift_sum : ∑ j : Fin N, shiftedWeight ω h (nodes j) x = 0 :=
    Finset.sum_eq_zero fun j _ ↦ hshift_zero j
  have hlin_sum : ∑ j : Fin N, linearShepardWeight ω h nodes j x = 0 :=
    Finset.sum_eq_zero fun j _ ↦ by rw [linearShepardWeight_def, hshift_zero j, zero_div]
  have hweno_sum : ∑ j : Fin N, wenoWeight ω h nodes ind eps t j x = 0 :=
    Finset.sum_eq_zero fun j _ ↦
      wenoWeight_eq_zero_of_shiftedWeight_eq_zero ω h nodes ind eps t j x (hshift_zero j)
  exact ⟨x, hshift_zero, hshift_sum,
    ⟨hlin_sum, by rw [hlin_sum]; norm_num⟩, ⟨hweno_sum, by rw [hweno_sum]; norm_num⟩⟩

/-- On the bounded open convex interval $\Omega = (0, 1) \subset \mathbb{R}$ with quasi-uniform
nodes $\{1/4, 3/4\}$ (fill distance $h = 1/4$ and separation radius $1/4$) and Wendland's $W_2$
weight of support size $c = 1$, every shifted weight vanishes at $x = 1/2 \in \Omega$, yielding zero
weight denominator and unit error on the constant function $f \equiv 1$. -/
theorem counterexample_support_le_one_on_domain :
    let Ω : Set (EuclideanSpace ℝ (Fin 1)) := {x | x 0 ∈ Set.Ioo (0 : ℝ) 1}
    let nodes : Fin 2 → EuclideanSpace ℝ (Fin 1) :=
      fun j ↦ EuclideanSpace.single 0 (if j = 0 then (1 / 4 : ℝ) else 3 / 4)
    let h : ℝ := 1 / 4
    let ω : ℝ → ℝ := wendlandW2 1
    let f : EuclideanSpace ℝ (Fin 1) → ℝ := fun _ ↦ 1
    let ind : Fin 2 → ℝ := smoothnessIndicator nodes h f
    let x : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 / 2 : ℝ)
    IsOpen Ω ∧ Bornology.IsBounded Ω ∧ Convex ℝ Ω ∧ Ω.Nonempty ∧
      Function.Injective nodes ∧ (∀ j, nodes j ∈ Ω) ∧
      Metric.fillDistance (Set.range nodes) Ω = h ∧
      Metric.separationRadius (Set.range nodes) = h ∧
      (∀ r ≥ 0, 0 ≤ ω r) ∧ (∀ r ≥ 1, ω r = 0) ∧
      ContDiff ℝ ⊤ f ∧ (∀ y α, α ≠ [] → TauCeti.coordinateDeriv α f y = 0) ∧
      x ∈ Ω ∧
      (∀ j : Fin 2, shiftedWeight ω h (nodes j) x = 0) ∧
      ∑ j : Fin 2, shiftedWeight ω h (nodes j) x = 0 ∧
      ∑ j : Fin 2, linearShepardWeight ω h nodes j x = 0 ∧
      ∑ j : Fin 2, wenoWeight ω h nodes ind 1 4 j x = 0 ∧
      |f x - wenoShepardInterp ω h nodes ind 1 4 f x| = 1 := by
  dsimp only
  let Ω : Set (EuclideanSpace ℝ (Fin 1)) := {x | x 0 ∈ Set.Ioo (0 : ℝ) 1}
  let nodes : Fin 2 → EuclideanSpace ℝ (Fin 1) :=
    fun j ↦ EuclideanSpace.single 0 (if j = 0 then (1 / 4 : ℝ) else 3 / 4)
  let h : ℝ := 1 / 4
  let ω : ℝ → ℝ := wendlandW2 1
  let f : EuclideanSpace ℝ (Fin 1) → ℝ := fun _ ↦ 1
  let ind : Fin 2 → ℝ := smoothnessIndicator nodes h f
  let x : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 / 2 : ℝ)
  have hΩ_open : IsOpen Ω := isOpen_Ioo.preimage (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0)
  have hΩ_bdd : Bornology.IsBounded Ω :=
    (Metric.isBounded_ball (x := (0 : EuclideanSpace ℝ (Fin 1))) (r := 1)).subset fun y hy ↦ by
      rw [Metric.mem_ball, dist_zero_right, norm_fin_one]
      exact abs_lt.mpr ⟨by linarith [hy.1], hy.2⟩
  have hΩ_conv : Convex ℝ Ω :=
    (convex_Ioo (0 : ℝ) 1).linear_preimage
      ({ toFun := fun y ↦ y 0, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl } :
        EuclideanSpace ℝ (Fin 1) →ₗ[ℝ] ℝ)
  have hx_mem : x ∈ Ω := by simp [Ω, x]; norm_num
  have hΩ_ne : Ω.Nonempty := ⟨x, hx_mem⟩
  have hne01 : nodes 0 ≠ nodes 1 := fun heq ↦ by
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) heq
    simp [nodes] at h0; norm_num at h0
  have hnodes_inj : Function.Injective nodes := injective_fin_two hne01
  have hnodes_mem : ∀ j, nodes j ∈ Ω := fun j ↦ by
    fin_cases j <;> simp [Ω, nodes] <;> norm_num
  have hfill : Metric.fillDistance (Set.range nodes) Ω = h := by
    refine le_antisymm ((Metric.fillDistance_le_iff hΩ_ne hΩ_bdd).mpr fun y hy ↦ ?_) ?_
    · rcases hy with ⟨hy0, hy1⟩
      rcases le_or_gt (y 0) (1 / 2) with hle | hgt
      · exact (Metric.infDist_le_dist_of_mem (Set.mem_range_self 0)).trans (by
          rw [dist_fin_one, show nodes 0 0 = 1 / 4 by simp [nodes]]
          exact abs_le.mpr ⟨by linarith, by linarith⟩)
      · exact (Metric.infDist_le_dist_of_mem (Set.mem_range_self 1)).trans (by
          rw [dist_fin_one, show nodes 1 0 = 3 / 4 by simp [nodes]]
          exact abs_le.mpr ⟨by linarith, by linarith⟩)
    · refine le_trans ?_ (Metric.le_fillDistance_of_mem hΩ_bdd hx_mem)
      refine (Metric.le_infDist (Set.range_nonempty nodes)).mpr ?_
      rintro _ ⟨j, rfl⟩
      rw [dist_fin_one]; fin_cases j <;> simp [nodes, x, h] <;> norm_num
  have hsep : Metric.separationRadius (Set.range nodes) = h := by
    rw [separationRadius_fin_two hne01, dist_fin_one]; simp [nodes, h]; norm_num
  have hshift_zero : ∀ j : Fin 2, shiftedWeight ω h (nodes j) x = 0 := fun j ↦ by
    rw [shiftedWeight_def]; refine wendlandW2_of_one_le ?_
    rw [norm_fin_one]; fin_cases j <;> simp [nodes, x, h] <;> norm_num
  have hshift_sum : ∑ j : Fin 2, shiftedWeight ω h (nodes j) x = 0 :=
    Finset.sum_eq_zero fun j _ ↦ hshift_zero j
  have hlin_sum : ∑ j : Fin 2, linearShepardWeight ω h nodes j x = 0 :=
    Finset.sum_eq_zero fun j _ ↦ by rw [linearShepardWeight_def, hshift_zero j, zero_div]
  have hweno_sum : ∑ j : Fin 2, wenoWeight ω h nodes ind 1 4 j x = 0 :=
    Finset.sum_eq_zero fun j _ ↦
      wenoWeight_eq_zero_of_shiftedWeight_eq_zero ω h nodes ind 1 4 j x (hshift_zero j)
  have hinterp_zero : wenoShepardInterp ω h nodes ind 1 4 f x = 0 := by
    rw [wenoShepardInterp_def]
    exact Finset.sum_eq_zero fun j _ ↦ by
      rw [wenoWeight_eq_zero_of_shiftedWeight_eq_zero ω h nodes ind 1 4 j x (hshift_zero j),
        zero_mul]
  refine ⟨hΩ_open, hΩ_bdd, hΩ_conv, hΩ_ne, hnodes_inj, hnodes_mem, hfill, hsep,
    fun r hr ↦ wendlandW2_nonneg zero_le_one hr, fun r hr ↦ wendlandW2_of_one_le (by linarith),
    contDiff_const, fun y α hα ↦ ?_, hx_mem, hshift_zero, hshift_sum, hlin_sum, hweno_sum, ?_⟩
  · rw [TauCeti.coordinateDeriv_const (1 : ℝ) hα, Pi.zero_apply]
  · rw [hinterp_zero]; norm_num [f]

/-! ### 2. Nodal Non-Differentiability When $\omega'(0) \ne 0$ -/

/-- Smooth compactly supported radial cutoff bump on $\mathbb{R}$ equal to `1` on `[-2, 2]`
and vanishing outside `(-3, 3)`. -/
noncomputable def cuspBump : ContDiffBump (0 : ℝ) where
  rIn := 2
  rOut := 3
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

/-- Definitional unfolding of `Papers.arxiv_2412_02286.cuspBump`. -/
theorem cuspBump_def :
    cuspBump = (⟨2, 3, by norm_num, by norm_num⟩ : ContDiffBump (0 : ℝ)) := rfl

/-- Smooth compactly supported nonnegative radial weight $\omega(r) = b(r)(4 - r)$ with
$\omega'(0) = -1 \ne 0$. -/
noncomputable def cuspWeight (r : ℝ) : ℝ := cuspBump r * (4 - r)

/-- Definitional unfolding of `Papers.arxiv_2412_02286.cuspWeight`. -/
theorem cuspWeight_def (r : ℝ) : cuspWeight r = cuspBump r * (4 - r) := rfl

private lemma contDiff_cuspWeight : ContDiff ℝ (⊤ : ℕ∞) cuspWeight :=
  (cuspBump.contDiff (n := ⊤)).mul (contDiff_const.sub contDiff_id)

private lemma cuspWeight_zero_of_le {r : ℝ} (hr : 3 ≤ r) : cuspWeight r = 0 := by
  have hdist : cuspBump.rOut ≤ dist r (0 : ℝ) := by
    have hrOut : cuspBump.rOut = 3 := rfl
    rw [hrOut, Real.dist_eq, sub_zero, abs_of_nonneg (by linarith)]; exact hr
  rw [cuspWeight_def, cuspBump.zero_of_le_dist hdist, zero_mul]

private lemma cuspWeight_nonneg (r : ℝ) : 0 ≤ cuspWeight r := by
  rcases lt_or_ge r 3 with hr | hr
  · rw [cuspWeight_def]; exact mul_nonneg cuspBump.nonneg (by linarith)
  · rw [cuspWeight_zero_of_le hr]

private lemma cuspWeight_eq_of_abs_le {r : ℝ} (hr : |r| ≤ 2) : cuspWeight r = 4 - r := by
  have hmem : r ∈ Metric.closedBall (0 : ℝ) cuspBump.rIn := by
    have hrIn : cuspBump.rIn = 2 := rfl
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, hrIn]; exact hr
  rw [cuspWeight_def, cuspBump.one_of_mem_closedBall hmem, one_mul]

/-- Even when $\omega \in C^\infty_c(\mathbb{R})$ is nonnegative and the shifted weight sum is
strictly positive throughout $\Omega = (-1, 2)$, having $\omega'(0) \ne 0$ introduces a conical
cusp in $x \mapsto \omega(\|x_1 - x\| / h)$ at $x_1$, so $\mathcal{I}_{\mathrm{WENO-S}}$ is not
differentiable at $x_1$ and hence not $C^1$ on $\Omega$. -/
theorem counterexample_teo1_not_differentiableAt_node :
    let Ω : Set (EuclideanSpace ℝ (Fin 1)) := {x | x 0 ∈ Set.Ioo (-1 : ℝ) 2}
    let nodes : Fin 2 → EuclideanSpace ℝ (Fin 1) :=
      fun j ↦ if j = 0 then 0 else EuclideanSpace.single 0 (1 : ℝ)
    let ω : ℝ → ℝ := cuspWeight
    let f : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ x 0
    let ind : Fin 2 → ℝ := smoothnessIndicator nodes 2 f
    let g : EuclideanSpace ℝ (Fin 1) → ℝ := wenoShepardInterp ω 1 nodes ind 1 4 f
    IsOpen Ω ∧ Bornology.IsBounded Ω ∧ Convex ℝ Ω ∧
      Function.Injective nodes ∧ (∀ j, nodes j ∈ Ω) ∧
      Metric.fillDistance (Set.range nodes) Ω = 1 ∧
      Metric.separationRadius (Set.range nodes) = 1 / 2 ∧
      ContDiff ℝ (⊤ : ℕ∞) ω ∧ (∀ r, 0 ≤ ω r) ∧ (∀ r ≥ 3, ω r = 0) ∧
      (∀ x ∈ Ω, 0 < ∑ j : Fin 2, shiftedWeight ω 1 (nodes j) x) ∧
      ContDiff ℝ (⊤ : ℕ∞) f ∧
      ¬ DifferentiableAt ℝ g (nodes 1) ∧ ¬ ContDiffOn ℝ 1 g Ω := by
  dsimp only
  let Ω : Set (EuclideanSpace ℝ (Fin 1)) := {x | x 0 ∈ Set.Ioo (-1 : ℝ) 2}
  let nodes : Fin 2 → EuclideanSpace ℝ (Fin 1) :=
    fun j ↦ if j = 0 then 0 else EuclideanSpace.single 0 (1 : ℝ)
  let ω : ℝ → ℝ := cuspWeight
  let f : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ x 0
  let ind : Fin 2 → ℝ := smoothnessIndicator nodes 2 f
  let g : EuclideanSpace ℝ (Fin 1) → ℝ := wenoShepardInterp ω 1 nodes ind 1 4 f
  have hΩ_open : IsOpen Ω := isOpen_Ioo.preimage (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0)
  have hΩ_bdd : Bornology.IsBounded Ω :=
    (Metric.isBounded_ball (x := (0 : EuclideanSpace ℝ (Fin 1))) (r := 2)).subset fun y hy ↦ by
      rw [Metric.mem_ball, dist_zero_right, norm_fin_one]
      exact abs_lt.mpr ⟨by linarith [hy.1], hy.2⟩
  have hΩ_conv : Convex ℝ Ω :=
    (convex_Ioo (-1 : ℝ) 2).linear_preimage
      ({ toFun := fun y ↦ y 0, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl } :
        EuclideanSpace ℝ (Fin 1) →ₗ[ℝ] ℝ)
  have hΩ_ne : Ω.Nonempty := ⟨0, by simp [Ω]⟩
  have hne01 : nodes 0 ≠ nodes 1 := fun heq ↦ by
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) heq
    simp [nodes] at h0
  have hnodes_inj : Function.Injective nodes := injective_fin_two hne01
  have hnodes_mem : ∀ j, nodes j ∈ Ω := fun j ↦ by fin_cases j <;> simp [Ω, nodes]
  have hfill : Metric.fillDistance (Set.range nodes) Ω = 1 := by
    refine le_antisymm ((Metric.fillDistance_le_iff hΩ_ne hΩ_bdd).mpr fun y hy ↦ ?_) ?_
    · rcases hy with ⟨hy0, hy1⟩
      rcases le_or_gt (y 0) (1 / 2) with hle | hgt
      · exact (Metric.infDist_le_dist_of_mem (Set.mem_range_self 0)).trans (by
          rw [dist_fin_one, show nodes 0 0 = 0 by simp [nodes]]
          exact abs_le.mpr ⟨by linarith, by linarith⟩)
      · exact (Metric.infDist_le_dist_of_mem (Set.mem_range_self 1)).trans (by
          rw [dist_fin_one, show nodes 1 0 = 1 by simp [nodes]]
          exact abs_le.mpr ⟨by linarith, by linarith⟩)
    · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      let δ : ℝ := min ε (1 / 2)
      have hδ_pos : 0 < δ := lt_min hε (by norm_num)
      have hδ_le1 : δ ≤ 1 / 2 := min_le_right _ _
      have hδ_leε : δ ≤ ε := min_le_left _ _
      let y : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (-1 + δ)
      have hy_mem : y ∈ Ω := by simp [Ω, y]; constructor <;> linarith
      have hy0 : y 0 = -1 + δ := by simp [y]
      have hn0 : nodes 0 0 = 0 := by simp [nodes]
      have hn1 : nodes 1 0 = 1 := by simp [nodes]
      have hinf_ge : 1 - δ ≤ Metric.infDist y (Set.range nodes) := by
        refine (Metric.le_infDist (Set.range_nonempty nodes)).mpr ?_
        rintro _ ⟨j, rfl⟩
        rw [dist_fin_one]
        fin_cases j
        · change 1 - δ ≤ |y 0 - nodes 0 0|
          rw [hy0, hn0, sub_zero, abs_of_nonpos (by linarith)]; linarith
        · change 1 - δ ≤ |y 0 - nodes 1 0|
          rw [hy0, hn1, abs_of_nonpos (by linarith)]; linarith
      linarith [Metric.le_fillDistance_of_mem (X := Set.range nodes) hΩ_bdd hy_mem]
  have hsep : Metric.separationRadius (Set.range nodes) = 1 / 2 := by
    rw [separationRadius_fin_two hne01, dist_fin_one]; simp [nodes]
  have hsum_pos : ∀ x ∈ Ω, 0 < ∑ j : Fin 2, shiftedWeight ω 1 (nodes j) x := fun x hx ↦ by
    have habs : |1 - x 0| ≤ 2 := abs_le.mpr ⟨by linarith [hx.2], by linarith [hx.1]⟩
    have hw1 : shiftedWeight ω 1 (nodes 1) x = 4 - |1 - x 0| := by
      rw [shiftedWeight_def, div_one, norm_fin_one, show (nodes 1 - x) 0 = 1 - x 0 by simp [nodes]]
      exact cuspWeight_eq_of_abs_le (by simpa [abs_abs] using habs)
    rw [Fin.sum_univ_two]
    linarith [shiftedWeight_nonneg cuspWeight_nonneg 1 (nodes 0) x]
  have hf_poly : f ∈ RadialBasis.euclideanPolySubspace 1 1 := by
    rw [show f = RadialBasis.euclideanMonomial 1 (Pi.single 0 1) from
      funext fun x ↦ (RadialBasis.euclideanMonomial_single_one 1 0 x).symm]
    exact RadialBasis.euclideanMonomial_mem_euclideanPolySubspace (by simp)
  have hind_zero : ∀ j : Fin 2, ind j = 0 := fun j ↦ by
    dsimp only [ind]; rw [smoothnessIndicator_def]
    exact smoothnessIndicatorOn_eq_zero_of_mem_poly _ hf_poly
  have hf_cd : ContDiff ℝ (⊤ : ℕ∞) f :=
    ({ toFun := fun y ↦ y 0, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl,
       cont := PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0 } :
      EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).contDiff
  have hnot_diff : ¬ DifferentiableAt ℝ g (nodes 1) := by
    intro hdiff
    let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 : ℝ)
    let φ : ℝ → ℝ := fun s ↦ g (nodes 1 + s • e₀)
    have hline : HasDerivAt (fun s : ℝ ↦ nodes 1 + s • e₀) e₀ 0 := by
      simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const e₀).const_add (nodes 1)
    have hφ_deriv : HasDerivAt φ (fderiv ℝ g (nodes 1) e₀) 0 := by
      have hdiff0 : HasFDerivAt g (fderiv ℝ g (nodes 1)) (nodes 1 + (0 : ℝ) • e₀) := by
        simpa using hdiff.hasFDerivAt
      exact hdiff0.comp_hasDerivAt 0 hline
    have hφ_formula : ∀ s : ℝ, |s| < 1 / 2 → φ s = (4 - |s|) / (7 - s - |s|) := fun s hs ↦ by
      have hs_bounds := abs_lt.mp hs
      let xs : EuclideanSpace ℝ (Fin 1) := nodes 1 + s • e₀
      have hxs0 : xs 0 = 1 + s := by simp [xs, nodes, e₀]
      have hw0 : shiftedWeight ω 1 (nodes 0) xs = 3 - s := by
        rw [shiftedWeight_def, div_one, norm_fin_one,
          show (nodes 0 - xs) 0 = -(1 + s) by simp [nodes, hxs0], abs_neg, abs_of_pos (by linarith)]
        dsimp only [ω]
        rw [cuspWeight_eq_of_abs_le (abs_le.mpr ⟨by linarith, by linarith⟩)]; ring
      have hw1 : shiftedWeight ω 1 (nodes 1) xs = 4 - |s| := by
        rw [shiftedWeight_def, div_one, norm_fin_one,
          show (nodes 1 - xs) 0 = -s by simp [nodes, hxs0], abs_neg]
        exact cuspWeight_eq_of_abs_le (by rw [abs_abs]; linarith)
      have hsum_xs : 0 < ∑ j : Fin 2, shiftedWeight ω 1 (nodes j) xs := by
        rw [Fin.sum_univ_two, hw0, hw1]; linarith [le_abs_self s]
      have hind_pos : ∀ j : Fin 2, 0 < (1 : ℝ) + ind j := fun j ↦ by rw [hind_zero j]; norm_num
      have hpow_one : ∀ j : Fin 2, ((1 : ℝ) + ind j) ^ (4 : ℝ) = 1 := fun j ↦ by
        rw [hind_zero j]; norm_num
      change wenoShepardInterp ω 1 nodes ind 1 4 f xs = _
      rw [wenoShepardInterp_def, Fin.sum_univ_two,
        wenoWeight_eq_shiftedWeight_div ω 1 nodes ind 1 4 0 xs hsum_xs hind_pos,
        wenoWeight_eq_shiftedWeight_div ω 1 nodes ind 1 4 1 xs hsum_xs hind_pos]
      simp_rw [Fin.sum_univ_two, hpow_one, div_one]
      rw [hw0, hw1, show f (nodes 0) = 0 by simp [f, nodes],
        show f (nodes 1) = 1 by simp [f, nodes]]; ring
    have hright : HasDerivWithinAt φ (1 / 49 : ℝ) (Set.Ici 0) 0 := by
      have hψR : HasDerivAt (fun s : ℝ ↦ (4 - s) / (7 - 2 * s)) (1 / 49 : ℝ) 0 := by
        have hnum : HasDerivAt (fun s : ℝ ↦ (4 : ℝ) - s) (-1 : ℝ) 0 := by
          simpa using (hasDerivAt_const (0 : ℝ) (4 : ℝ)).fun_sub (hasDerivAt_id 0)
        have hden : HasDerivAt (fun s : ℝ ↦ (7 : ℝ) - 2 * s) (-2 : ℝ) 0 := by
          simpa using (hasDerivAt_const (0 : ℝ) (7 : ℝ)).fun_sub ((hasDerivAt_id 0).const_mul 2)
        convert hnum.div hden (by norm_num) using 1; norm_num
      refine hψR.hasDerivWithinAt.congr_of_eventuallyEq ?_ ?_
      · filter_upwards [Ico_mem_nhdsGE (by norm_num : (0 : ℝ) < 1 / 2)] with s hs
        rw [hφ_formula s (abs_lt.mpr ⟨by linarith [hs.1], hs.2⟩), abs_of_nonneg hs.1]; ring
      · rw [hφ_formula 0 (by norm_num)]; norm_num
    have hleft : HasDerivWithinAt φ (1 / 7 : ℝ) (Set.Iic 0) 0 := by
      have hψL : HasDerivAt (fun s : ℝ ↦ (4 + s) / 7) (1 / 7 : ℝ) 0 := by
        have hnum : HasDerivAt (fun s : ℝ ↦ (4 : ℝ) + s) (1 : ℝ) 0 := by
          simpa using (hasDerivAt_const (0 : ℝ) (4 : ℝ)).fun_add (hasDerivAt_id 0)
        convert hnum.div_const (7 : ℝ) using 1
      refine hψL.hasDerivWithinAt.congr_of_eventuallyEq ?_ ?_
      · filter_upwards [Ioc_mem_nhdsLE (by norm_num : (-1 / 2 : ℝ) < 0)] with s hs
        rw [hφ_formula s (abs_lt.mpr ⟨by linarith [hs.1], by linarith [hs.2]⟩),
          abs_of_nonpos hs.2]; ring
      · rw [hφ_formula 0 (by norm_num)]; norm_num
    have hvalR : fderiv ℝ g (nodes 1) e₀ = 1 / 49 :=
      (uniqueDiffWithinAt_Ici (0 : ℝ)).eq_deriv _ hφ_deriv.hasDerivWithinAt hright
    have hvalL : fderiv ℝ g (nodes 1) e₀ = 1 / 7 :=
      (uniqueDiffWithinAt_Iic (0 : ℝ)).eq_deriv _ hφ_deriv.hasDerivWithinAt hleft
    linarith
  have hnot_cd : ¬ ContDiffOn ℝ 1 g Ω := fun hcd ↦
    hnot_diff ((hcd.contDiffAt (hΩ_open.mem_nhds (hnodes_mem 1))).differentiableAt one_ne_zero)
  exact ⟨hΩ_open, hΩ_bdd, hΩ_conv, hnodes_inj, hnodes_mem, hfill, hsep,
    contDiff_cuspWeight, cuspWeight_nonneg, fun _ hr ↦ cuspWeight_zero_of_le hr,
    hsum_pos, hf_cd, hnot_diff, hnot_cd⟩

/-! ### 3. Disconnected Domain Counterexample to First-Order Convergence -/

/-- On the bounded open disconnected set $\Omega = (-3, -1) \cup (1, 3) \subset \mathbb{R}$, the
locally constant function $f(x) = \mathbf{1}_{(0, \infty)}(x)$ is $C^\infty$ on $\overline{\Omega}$
and $\Omega$ with all partial derivatives identically zero on $\Omega$, yet with quasi-uniform
nodes $\{-3/2, 3/2\}$ (fill distance $h = 3/2$) and Wendland's $W_2$ weight of support size
$c = 4$, the WENO-Shepard interpolant incurs error $3/19 > 0$ at $x_0 = -3/2$. -/
theorem counterexample_teo2_disconnected_domain :
    let Ω : Set (EuclideanSpace ℝ (Fin 1)) :=
      {x | x 0 ∈ Set.Ioo (-3 : ℝ) (-1) ∪ Set.Ioo 1 3}
    let nodes : Fin 2 → EuclideanSpace ℝ (Fin 1) :=
      fun j ↦ EuclideanSpace.single 0 (if j = 0 then (-3 / 2 : ℝ) else 3 / 2)
    let h : ℝ := 3 / 2
    let ω : ℝ → ℝ := wendlandW2 (1 / 4)
    let f : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ if x 0 < 0 then 0 else 1
    let ind : Fin 2 → ℝ := smoothnessIndicator nodes (4 * h) f
    IsOpen Ω ∧ Bornology.IsBounded Ω ∧ ¬ Convex ℝ Ω ∧
      Function.Injective nodes ∧ (∀ j, nodes j ∈ Ω) ∧
      Metric.fillDistance (Set.range nodes) Ω = h ∧
      Metric.separationRadius (Set.range nodes) = h ∧
      (∀ r ≥ 0, 0 ≤ ω r) ∧ (∀ r ≥ 4, ω r = 0) ∧
      (∀ x ∈ Ω, 0 < ∑ j : Fin 2, shiftedWeight ω h (nodes j) x) ∧
      ContDiffOn ℝ (⊤ : ℕ∞) f (closure Ω) ∧ ContDiffOn ℝ (⊤ : ℕ∞) f Ω ∧
      (∀ y ∈ Ω, ∀ α, α ≠ [] → TauCeti.coordinateDeriv α f y = 0) ∧
      |f (nodes 0) - wenoShepardInterp ω h nodes ind 1 4 f (nodes 0)| = 3 / 19 := by
  dsimp only
  let Ω : Set (EuclideanSpace ℝ (Fin 1)) :=
    {x | x 0 ∈ Set.Ioo (-3 : ℝ) (-1) ∪ Set.Ioo 1 3}
  let nodes : Fin 2 → EuclideanSpace ℝ (Fin 1) :=
    fun j ↦ EuclideanSpace.single 0 (if j = 0 then (-3 / 2 : ℝ) else 3 / 2)
  let h : ℝ := 3 / 2
  let ω : ℝ → ℝ := wendlandW2 (1 / 4)
  let f : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ if x 0 < 0 then 0 else 1
  let ind : Fin 2 → ℝ := smoothnessIndicator nodes (4 * h) f
  have hΩ_open : IsOpen Ω :=
    (isOpen_Ioo.union isOpen_Ioo).preimage (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0)
  have hΩ_bdd : Bornology.IsBounded Ω :=
    (Metric.isBounded_ball (x := (0 : EuclideanSpace ℝ (Fin 1))) (r := 3)).subset fun y hy ↦ by
      rw [Metric.mem_ball, dist_zero_right, norm_fin_one]
      rcases hy with ⟨hy0, hy1⟩ | ⟨hy0, hy1⟩ <;> exact abs_lt.mpr ⟨by linarith, by linarith⟩
  have hnodes_mem : ∀ j, nodes j ∈ Ω := fun j ↦ by
    fin_cases j
    · exact Or.inl (by simp [nodes]; norm_num)
    · exact Or.inr (by simp [nodes]; norm_num)
  have hnot_conv : ¬ Convex ℝ Ω := fun hconv ↦ by
    have hmid : (1 / 2 : ℝ) • nodes 0 + (1 / 2 : ℝ) • nodes 1 ∈ Ω :=
      hconv (hnodes_mem 0) (hnodes_mem 1) (by norm_num) (by norm_num) (by norm_num)
    have hmid0 : ((1 / 2 : ℝ) • nodes 0 + (1 / 2 : ℝ) • nodes 1) 0 = 0 := by simp [nodes]; norm_num
    rcases hmid with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> linarith
  have hΩ_ne : Ω.Nonempty := ⟨nodes 0, hnodes_mem 0⟩
  have hne01 : nodes 0 ≠ nodes 1 := fun heq ↦ by
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) heq
    simp [nodes] at h0; norm_num at h0
  have hnodes_inj : Function.Injective nodes := injective_fin_two hne01
  have hfill : Metric.fillDistance (Set.range nodes) Ω = h := by
    refine le_antisymm ((Metric.fillDistance_le_iff hΩ_ne hΩ_bdd).mpr fun y hy ↦ ?_) ?_
    · rcases hy with ⟨hy0, hy1⟩ | ⟨hy0, hy1⟩
      · calc Metric.infDist y (Set.range nodes)
            ≤ dist y (nodes 0) := Metric.infDist_le_dist_of_mem ⟨0, rfl⟩
          _ = |y 0 - (-3 / 2)| := by rw [dist_fin_one]; simp [nodes]
          _ ≤ h := abs_le.mpr ⟨by linarith, by linarith⟩
      · calc Metric.infDist y (Set.range nodes)
            ≤ dist y (nodes 1) := Metric.infDist_le_dist_of_mem ⟨1, rfl⟩
          _ = |y 0 - 3 / 2| := by rw [dist_fin_one]; simp [nodes]
          _ ≤ h := abs_le.mpr ⟨by linarith, by linarith⟩
    · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      let δ : ℝ := min ε (1 / 2)
      have hδ_pos : 0 < δ := lt_min hε (by norm_num)
      have hδ_le1 : δ ≤ 1 / 2 := min_le_right _ _
      have hδ_leε : δ ≤ ε := min_le_left _ _
      let y : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (-3 + δ)
      have hy_mem : y ∈ Ω := Or.inl (by simp [y]; constructor <;> linarith)
      have hinf_ge : h - δ ≤ Metric.infDist y (Set.range nodes) := by
        refine (Metric.le_infDist (Set.range_nonempty nodes)).mpr ?_
        rintro _ ⟨j, rfl⟩
        rw [dist_fin_one]
        have hy0 : y 0 = -3 + δ := by simp [y]
        have hn0 : nodes 0 0 = -3 / 2 := by simp [nodes]
        have hn1 : nodes 1 0 = 3 / 2 := by simp [nodes]
        fin_cases j
        · change h - δ ≤ |y 0 - nodes 0 0|
          rw [hy0, hn0, abs_of_nonpos (by linarith)]; linarith
        · change h - δ ≤ |y 0 - nodes 1 0|
          rw [hy0, hn1, abs_of_nonpos (by linarith)]; linarith
      linarith [Metric.le_fillDistance_of_mem (X := Set.range nodes) hΩ_bdd hy_mem]
  have hsep : Metric.separationRadius (Set.range nodes) = h := by
    rw [separationRadius_fin_two hne01, dist_fin_one]; simp [nodes, h]; norm_num
  have hω_nonneg : ∀ r ≥ 0, 0 ≤ ω r := fun r hr ↦ wendlandW2_nonneg (by norm_num) hr
  have hω_supp : ∀ r ≥ 4, ω r = 0 := fun r hr ↦ wendlandW2_of_one_le (by linarith)
  have hsum_pos : ∀ x ∈ Ω, 0 < ∑ j : Fin 2, shiftedWeight ω h (nodes j) x :=
    sum_shiftedWeight_pos_nonneg_on hΩ_bdd hΩ_ne hfill.symm (by norm_num [h]) hω_nonneg
      fun r hr ↦ wendlandW2_pos (by norm_num) hr.1 (by linarith [hr.2])
  let K₁ : Set (EuclideanSpace ℝ (Fin 1)) :=
    {x | x 0 ∈ Set.Icc (-3 : ℝ) (-1) ∪ Set.Icc 1 3}
  have hK₁_closed : IsClosed K₁ :=
    (isClosed_Icc.union isClosed_Icc).preimage (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0)
  have hΩ_sub_K₁ : Ω ⊆ K₁ := fun y hy ↦ by
    rcases hy with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨h1.le, h2.le⟩
    · exact Or.inr ⟨h1.le, h2.le⟩
  have hclosure_sub : closure Ω ⊆ K₁ := closure_minimal hΩ_sub_K₁ hK₁_closed
  have hf_germ : ∀ y ∈ closure Ω, ∃ c : ℝ, f =ᶠ[𝓝 y] fun _ ↦ c := fun y hy ↦ by
    rcases hclosure_sub hy with ⟨_, hy1⟩ | ⟨hy0, _⟩
    · refine ⟨0, ?_⟩
      filter_upwards [(isOpen_Iio.preimage
        (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0)).mem_nhds (by linarith : y 0 < 0)]
        with z hz
      have hz0 : z 0 < 0 := hz
      dsimp only [f]; split_ifs
      · rfl
      · linarith
    · refine ⟨1, ?_⟩
      filter_upwards [(isOpen_Ioi.preimage
        (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0)).mem_nhds (by linarith : (0 : ℝ) < y 0)]
        with z hz
      have hz0 : (0 : ℝ) < z 0 := hz
      dsimp only [f]; split_ifs
      · linarith
      · rfl
  have hf_cd_closure : ContDiffOn ℝ (⊤ : ℕ∞) f (closure Ω) := fun y hy ↦ by
    obtain ⟨c, hfc⟩ := hf_germ y hy
    exact (contDiffAt_const.congr_of_eventuallyEq hfc).contDiffWithinAt
  have hf_cd : ContDiffOn ℝ (⊤ : ℕ∞) f Ω := hf_cd_closure.mono subset_closure
  have hf_deriv : ∀ y ∈ Ω, ∀ α, α ≠ [] → TauCeti.coordinateDeriv α f y = 0 := fun y hy α hα ↦ by
    obtain ⟨c, hfc⟩ := hf_germ y (subset_closure hy)
    rw [(hfc.coordinateDeriv α).eq_of_nhds, TauCeti.coordinateDeriv_const c hα, Pi.zero_apply]
  have hind_zero : ∀ j : Fin 2, ind j = 0 := fun j ↦ by
    let p : EuclideanSpace ℝ (Fin 1) → ℝ := fun y ↦ (y 0 + 3 / 2) / 3
    have hp_mem : p ∈ RadialBasis.euclideanPolySubspace 1 1 := by
      rw [show p = (1 / 2 : ℝ) • (fun _ : EuclideanSpace ℝ (Fin 1) ↦ (1 : ℝ)) +
          (1 / 3 : ℝ) • RadialBasis.euclideanMonomial 1 (Pi.single 0 1) by
        ext y; simp only [p, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          RadialBasis.euclideanMonomial_single_one]; ring]
      exact (RadialBasis.euclideanPolySubspace 1 1).add_mem
        ((RadialBasis.euclideanPolySubspace 1 1).smul_mem _
          (RadialBasis.const_mem_euclideanPolySubspace 1 1 1))
        ((RadialBasis.euclideanPolySubspace 1 1).smul_mem _
          (RadialBasis.euclideanMonomial_mem_euclideanPolySubspace (by simp)))
    have hp_eq : ∀ k : Fin 2, f (nodes k) = p (nodes k) := fun k ↦ by
      fin_cases k <;> simp [f, p, nodes] <;> norm_num
    have hls : IsDiscretePolyLeastSquares 1 1 (stencil nodes (4 * h) j) f p :=
      ⟨hp_mem, fun q _ ↦ by
        rw [Finset.sum_eq_zero fun y hy ↦ by
          obtain ⟨k, -, rfl⟩ := (mem_stencil_iff nodes (4 * h) j y).mp hy
          rw [hp_eq k, sub_self, sq_eq_zero_iff]]
        exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _⟩
    dsimp only [ind]
    rw [smoothnessIndicator_def, smoothnessIndicatorOn_eq_of_isDiscretePolyLeastSquares hls,
      Finset.sum_eq_zero fun y hy ↦ by
        obtain ⟨k, -, rfl⟩ := (mem_stencil_iff nodes (4 * h) j y).mp hy
        rw [hp_eq k, sub_self, abs_zero], mul_zero]
  have hw0 : shiftedWeight ω h (nodes 0) (nodes 0) = 1 := by
    dsimp only [ω]; rw [shiftedWeight_self, wendlandW2_zero]
  have hw1 : shiftedWeight ω h (nodes 1) (nodes 0) = 3 / 16 := by
    rw [shiftedWeight_def, norm_fin_one,
      show (nodes 1 - nodes 0) 0 = 3 by simp [nodes]; norm_num,
      abs_of_pos (by norm_num), show (3 : ℝ) / h = 2 by norm_num [h]]
    dsimp only [ω]; rw [wendlandW2_def]; norm_num
  have hind_pos : ∀ j : Fin 2, 0 < (1 : ℝ) + ind j := fun j ↦ by rw [hind_zero j]; norm_num
  have hpow_one : ∀ j : Fin 2, ((1 : ℝ) + ind j) ^ (4 : ℝ) = 1 := fun j ↦ by
    rw [hind_zero j]; norm_num
  have hinterp : wenoShepardInterp ω h nodes ind 1 4 f (nodes 0) = 3 / 19 := by
    rw [wenoShepardInterp_def, Fin.sum_univ_two,
      wenoWeight_eq_shiftedWeight_div ω h nodes ind 1 4 0 (nodes 0)
        (hsum_pos (nodes 0) (hnodes_mem 0)) hind_pos,
      wenoWeight_eq_shiftedWeight_div ω h nodes ind 1 4 1 (nodes 0)
        (hsum_pos (nodes 0) (hnodes_mem 0)) hind_pos]
    simp_rw [Fin.sum_univ_two, hpow_one, div_one]
    rw [hw0, hw1, show f (nodes 0) = 0 by simp [f, nodes]; norm_num,
      show f (nodes 1) = 1 by simp [f, nodes]; norm_num]; norm_num
  refine ⟨hΩ_open, hΩ_bdd, hnot_conv, hnodes_inj, hnodes_mem, hfill, hsep,
    hω_nonneg, hω_supp, hsum_pos, hf_cd_closure, hf_cd, hf_deriv, ?_⟩
  change |f (nodes 0) - wenoShepardInterp ω h nodes ind 1 4 f (nodes 0)| = 3 / 19
  rw [show f (nodes 0) = 0 by simp [f, nodes]; norm_num, hinterp]; norm_num

end Papers.arxiv_2412_02286
