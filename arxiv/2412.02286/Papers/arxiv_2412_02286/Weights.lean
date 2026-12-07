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

public import PaperLib.NumericalAnalysis.Approximation.Kernel
public import PaperLib.NumericalAnalysis.Approximation.Shepard.Classical

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Shifted Radial Weights, Nonlinear WENO-Shepard Weights, and Wendland RBFs

Formalization under standard Lean axioms of the linear Shepard weights, the nonlinear
WENO-Shepard weights and interpolation operator, and Wendland's compactly supported $C^2$ and
$C^4$ radial basis functions from Levin, Ramón, Ruiz-Alvarez, and Yáñez, "Weighted Essentially
Non-Oscillatory Shepard method" (`arXiv:2412.02286v1`).

## Main declarations

* **Shifted radial weights and linear Shepard operator**: `shiftedWeight`, `shiftedWeight_def`,
  `shiftedWeight_self`, `shiftedWeight_nonneg`, `linearShepardWeight`, `linearShepardWeight_def`,
  `linearShepardWeight_nonneg`, `linearShepardWeight_le_one`, `sum_linearShepardWeight_eq_one`,
  `sum_shiftedWeight_pos_of_fillDistance`, `sum_shiftedWeight_pos_of_pos`, `linearShepardInterp`,
  `linearShepardInterp_def`, `linearShepardInterp_const`, `linearShepardInterp_node_of_eq_zero`,
  `tendsto_linearShepardWeight_node_of_tendsto_atTop`,
  `tendsto_linearShepardInterp_node_of_tendsto_atTop`.
* **Nonlinear WENO-Shepard weights and operator**: `wenoUnnormWeight`, `wenoUnnormWeight_def`,
  `wenoUnnormWeight_nonneg`, `wenoWeight`, `wenoWeight_def`, `wenoWeight_nonneg`,
  `wenoWeight_le_one`, `sum_wenoWeight_eq_one`, `sum_wenoUnnormWeight_pos`,
  `wenoWeight_eq_shiftedWeight_div`, `wenoWeight_eq_zero_of_shiftedWeight_eq_zero`,
  `wenoShepardInterp`, `wenoShepardInterp_def`, `wenoShepardInterp_const`,
  `wenoShepardInterp_sub_eq_sum`, `wenoShepardInterp_node_of_eq_zero`,
  `tendsto_wenoWeight_node_of_tendsto_atTop`,
  `tendsto_wenoShepardInterp_node_of_tendsto_atTop`.
* **Wendland compactly supported $C^2$ and $C^4$ radial basis functions**: `wendlandW2`,
  `wendlandW4`, `wendlandW2_def`, `wendlandW4_def`, `wendlandW2_zero`, `wendlandW4_zero`,
  `wendlandW2_of_one_le`, `wendlandW4_of_one_le`, `wendlandW2_nonneg`, `wendlandW4_nonneg`,
  `wendlandW2_pos`, `wendlandW4_pos`, `wendlandW2_antitoneOn`, `wendlandW4_antitoneOn`,
  `wendlandW2_eq_wendlandPhi31`, `contDiff_wendlandW2_norm`, `contDiff_wendlandW4_norm`.

## Source correspondence

`nonlinearshepard_v3.tex` (`arXiv:2412.02286v1`):
* Section 2 and Remark 2.1 (rapid-decay weights and $\omega(0) = \infty$
  singular-kernel interpolation): `shiftedWeight`, `linearShepardWeight`, `linearShepardInterp`,
  `wenoUnnormWeight`, `wenoWeight`, `wenoShepardInterp`, `sum_shiftedWeight_pos_of_pos`,
  `tendsto_linearShepardInterp_node_of_tendsto_atTop`,
  `tendsto_wenoShepardInterp_node_of_tendsto_atTop`, and their nonnegativity, partition-of-unity,
  and reproduction properties.
* Wendland radial functions: `wendlandW2`, `wendlandW4`, positivity, compact
  support, monotonicity on $[0, \infty)$, comparison with `Wendland.wendlandPhi31`, and global
  $C^2(\mathbb{R}^n)$ / $C^4(\mathbb{R}^n)$ radial regularity.

## Formalization Notes

Statement discrepancies in `arXiv:2412.02286v1` are documented with standing-assumption
counterexamples and sharp repairs in `README.md#formalization-notes`. In particular, the
partition-of-unity identities $\sum_j W_j(x) = 1$ and $\sum_j \mathcal{W}_j(x) = 1$ hold on the
locus where $\sum_j \omega_j(x) > 0$ (such as $\overline{\Omega}$ when $\omega > 0$ on $[0, 1]$),
rather than identically on $\mathbb{R}^n$ or on $\Omega$ when the support size satisfies $c \le 1$.
-/

@[expose] public section

namespace Papers.arxiv_2412_02286

/-! ### 1. Shifted Radial Weights and Linear Shepard Operator -/

/-- Shifted and scaled radial weight $\omega_i(x) = \omega(\|x_i - x\| / h)$ centered at `xi`. -/
noncomputable def shiftedWeight {n : ℕ} (ω : ℝ → ℝ) (h : ℝ)
    (xi x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ω (‖xi - x‖ / h)

/-- Definitional unfolding of `shiftedWeight`. -/
theorem shiftedWeight_def {n : ℕ} (ω : ℝ → ℝ) (h : ℝ)
    (xi x : EuclideanSpace ℝ (Fin n)) :
    shiftedWeight ω h xi x = ω (‖xi - x‖ / h) := rfl

/-- Evaluating a shifted radial weight at its own center yields $\omega(0)$. -/
@[simp, grind =]
theorem shiftedWeight_self {n : ℕ} (ω : ℝ → ℝ) (h : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    shiftedWeight ω h x x = ω 0 := by
  simp [shiftedWeight_def]

/-- Nonnegativity of `shiftedWeight` when $\omega \ge 0$ everywhere. -/
theorem shiftedWeight_nonneg {n : ℕ} {ω : ℝ → ℝ} (hω : ∀ r, 0 ≤ ω r) (h : ℝ)
    (xi x : EuclideanSpace ℝ (Fin n)) :
    0 ≤ shiftedWeight ω h xi x :=
  hω _

/-- Linear Shepard weight $W_i(x) = \omega_i(x) / \sum_{j=1}^N \omega_j(x)$. -/
noncomputable def linearShepardWeight {N n : ℕ} (ω : ℝ → ℝ) (h : ℝ)
    (nodes : Fin N → EuclideanSpace ℝ (Fin n)) (i : Fin N)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  shiftedWeight ω h (nodes i) x / ∑ j : Fin N, shiftedWeight ω h (nodes j) x

/-- Definitional unfolding of `linearShepardWeight`. -/
theorem linearShepardWeight_def {N n : ℕ} (ω : ℝ → ℝ) (h : ℝ)
    (nodes : Fin N → EuclideanSpace ℝ (Fin n)) (i : Fin N)
    (x : EuclideanSpace ℝ (Fin n)) :
    linearShepardWeight ω h nodes i x =
      shiftedWeight ω h (nodes i) x / ∑ j : Fin N, shiftedWeight ω h (nodes j) x := rfl

/-- Nonnegativity of linear Shepard weights when $\omega \ge 0$. -/
theorem linearShepardWeight_nonneg {N n : ℕ} {ω : ℝ → ℝ} (hω : ∀ r, 0 ≤ ω r) (h : ℝ)
    (nodes : Fin N → EuclideanSpace ℝ (Fin n)) (i : Fin N)
    (x : EuclideanSpace ℝ (Fin n)) :
    0 ≤ linearShepardWeight ω h nodes i x :=
  div_nonneg (shiftedWeight_nonneg hω h (nodes i) x)
    (Finset.sum_nonneg fun j _ ↦ shiftedWeight_nonneg hω h (nodes j) x)

/-- Upper bound $W_i(x) \le 1$ for linear Shepard weights when $\omega \ge 0$. -/
theorem linearShepardWeight_le_one {N n : ℕ} {ω : ℝ → ℝ} (hω : ∀ r, 0 ≤ ω r) (h : ℝ)
    (nodes : Fin N → EuclideanSpace ℝ (Fin n)) (i : Fin N)
    (x : EuclideanSpace ℝ (Fin n)) :
    linearShepardWeight ω h nodes i x ≤ 1 := by
  rw [linearShepardWeight_def]
  exact div_le_one_of_le₀
    (Finset.single_le_sum (fun j _ ↦ shiftedWeight_nonneg hω h (nodes j) x) (Finset.mem_univ i))
    (Finset.sum_nonneg fun j _ ↦ shiftedWeight_nonneg hω h (nodes j) x)

/-- Partition of unity $\sum_{i=1}^N W_i(x) = 1$ whenever the total weight sum is positive. -/
theorem sum_linearShepardWeight_eq_one {N n : ℕ} (ω : ℝ → ℝ) (h : ℝ)
    (nodes : Fin N → EuclideanSpace ℝ (Fin n)) (x : EuclideanSpace ℝ (Fin n))
    (hsum : 0 < ∑ j : Fin N, shiftedWeight ω h (nodes j) x) :
    ∑ i : Fin N, linearShepardWeight ω h nodes i x = 1 := by
  simp_rw [linearShepardWeight_def, ← Finset.sum_div]
  exact div_self hsum.ne'

/-- Positivity of the total shifted weight sum across a bounded nonempty domain $\Omega$ scaled
by the fill distance $h = h_{X,\Omega} > 0$, provided $\omega \ge 0$ and $\omega > 0$ on
$[0, 1]$. -/
theorem sum_shiftedWeight_pos_of_fillDistance {N n : ℕ} {ω : ℝ → ℝ}
    {nodes : Fin N → EuclideanSpace ℝ (Fin n)} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ_bdd : Bornology.IsBounded Ω) (hΩ_ne : Ω.Nonempty)
    {h : ℝ} (hh : h = Metric.fillDistance (Set.range nodes) Ω) (hh_pos : 0 < h)
    (hω_nonneg : ∀ r, 0 ≤ ω r) (hω_pos : ∀ r ∈ Set.Icc (0 : ℝ) 1, 0 < ω r) :
    ∀ x ∈ Ω, 0 < ∑ j : Fin N, shiftedWeight ω h (nodes j) x := by
  intro x hx
  have hne_N : Nonempty (Fin N) := by
    by_contra hempty
    have hrange : Set.range nodes = ∅ :=
      Set.range_eq_empty_iff.mpr ⟨fun j ↦ hempty ⟨j⟩⟩
    have hh0 : h = 0 := by rw [hh, hrange, Metric.fillDistance_empty_left]
    linarith
  obtain ⟨j₀, _, hj₀⟩ := Finset.exists_min_image Finset.univ (fun j ↦ dist x (nodes j))
    Finset.univ_nonempty
  have hinf_le : Metric.infDist x (Set.range nodes) ≤ h :=
    (Metric.fillDistance_le_iff hΩ_ne hΩ_bdd).mp hh.symm.le x hx
  have hdist_le : dist x (nodes j₀) ≤ h := by
    have hle_inf : dist x (nodes j₀) ≤ Metric.infDist x (Set.range nodes) :=
      (Metric.le_infDist (Set.range_nonempty nodes)).mpr (by
        rintro _ ⟨j, rfl⟩
        exact hj₀ j (Finset.mem_univ j))
    exact hle_inf.trans hinf_le
  have hmem : ‖nodes j₀ - x‖ / h ∈ Set.Icc (0 : ℝ) 1 := by
    refine ⟨div_nonneg (norm_nonneg _) hh_pos.le, (div_le_one hh_pos).mpr ?_⟩
    simpa only [dist_eq_norm, norm_sub_rev] using hdist_le
  have hpos_j₀ : 0 < shiftedWeight ω h (nodes j₀) x := by
    rw [shiftedWeight_def]
    exact hω_pos _ hmem
  exact lt_of_lt_of_le hpos_j₀ (Finset.single_le_sum
    (fun j _ ↦ shiftedWeight_nonneg hω_nonneg h (nodes j) x) (Finset.mem_univ j₀))

/-- Linear Shepard interpolation operator
$\mathcal{I}_{\mathrm{S}}(x) = \sum_{i=1}^N W_i(x) f(x_i)$. -/
noncomputable def linearShepardInterp {N n : ℕ} (ω : ℝ → ℝ) (h : ℝ)
    (nodes : Fin N → EuclideanSpace ℝ (Fin n)) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ i : Fin N, linearShepardWeight ω h nodes i x * f (nodes i)

/-- Definitional unfolding of `linearShepardInterp`. -/
theorem linearShepardInterp_def {N n : ℕ} (ω : ℝ → ℝ) (h : ℝ)
    (nodes : Fin N → EuclideanSpace ℝ (Fin n)) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    linearShepardInterp ω h nodes f x =
      ∑ i : Fin N, linearShepardWeight ω h nodes i x * f (nodes i) := rfl

/-- Constant reproduction of `linearShepardInterp` when the shifted weight sum is positive. -/
theorem linearShepardInterp_const {N n : ℕ} (ω : ℝ → ℝ) (h : ℝ)
    (nodes : Fin N → EuclideanSpace ℝ (Fin n)) (c : ℝ)
    (x : EuclideanSpace ℝ (Fin n))
    (hsum : 0 < ∑ j : Fin N, shiftedWeight ω h (nodes j) x) :
    linearShepardInterp ω h nodes (fun _ ↦ c) x = c := by
  rw [linearShepardInterp_def, ← Finset.sum_mul,
    sum_linearShepardWeight_eq_one ω h nodes x hsum, one_mul]

/-- Exact nodal interpolation of `linearShepardInterp` at `nodes i` when `ω 0 ≠ 0` and all
other shifted weights vanish at `nodes i`. -/
theorem linearShepardInterp_node_of_eq_zero {N n : ℕ} (ω : ℝ → ℝ) (h : ℝ)
    (nodes : Fin N → EuclideanSpace ℝ (Fin n)) (f : EuclideanSpace ℝ (Fin n) → ℝ) (i : Fin N)
    (hω0 : ω 0 ≠ 0)
    (hoff : ∀ j : Fin N, j ≠ i → shiftedWeight ω h (nodes j) (nodes i) = 0) :
    linearShepardInterp ω h nodes f (nodes i) = f (nodes i) := by
  have hsum : ∑ j : Fin N, shiftedWeight ω h (nodes j) (nodes i) = ω 0 := by
    rw [Finset.sum_eq_single i (fun j _ hj ↦ hoff j hj) (fun hi ↦ absurd (Finset.mem_univ i) hi),
      shiftedWeight_self]
  rw [linearShepardInterp_def, Finset.sum_eq_single i
    (fun j _ hj ↦ by simp [linearShepardWeight_def, hoff j hj])
    (fun hi ↦ absurd (Finset.mem_univ i) hi),
    linearShepardWeight_def, shiftedWeight_self, hsum, div_self hω0, one_mul]

/-- **Global positivity for strictly positive rapid-decay weights**: if $\omega$ is strictly
positive on $[0, \infty)$ (relaxing compact support to rapid-decay weights), then for any nonempty
finite node set and $h > 0$, $\sum_j \omega_j(x) > 0$ holds globally on $\mathbb{R}^n$, giving a
global partition of unity $\sum_j W_j(x) = 1$. -/
theorem sum_shiftedWeight_pos_of_pos {N n : ℕ} [NeZero N] {ω : ℝ → ℝ}
    (hω_pos : ∀ r ≥ 0, 0 < ω r) {h : ℝ} (hh : 0 < h)
    (nodes : Fin N → EuclideanSpace ℝ (Fin n)) (x : EuclideanSpace ℝ (Fin n)) :
    0 < ∑ j : Fin N, shiftedWeight ω h (nodes j) x := by
  let i₀ : Fin N := 0
  have hmem : 0 < shiftedWeight ω h (nodes i₀) x := by
    rw [shiftedWeight_def]
    exact hω_pos _ (div_nonneg (norm_nonneg _) hh.le)
  exact lt_of_lt_of_le hmem (Finset.single_le_sum
    (f := fun j : Fin N ↦ shiftedWeight ω h (nodes j) x)
    (fun j _ ↦ by
      rw [shiftedWeight_def]
      exact (hω_pos _ (div_nonneg (norm_nonneg _) hh.le)).le)
    (Finset.mem_univ i₀))

private lemma eventually_all_finset {α ι : Type*} (s : Finset ι) {F : Filter α}
    {P : ι → α → Prop} (hP : ∀ j ∈ s, ∀ᶠ x in F, P j x) :
    ∀ᶠ x in F, ∀ j ∈ s, P j x := by
  classical
  induction s using Finset.induction_on with
  | empty => exact Filter.Eventually.of_forall fun _ _ h ↦ absurd h (Finset.notMem_empty _)
  | @insert a s' ha ih =>
    have ha' : ∀ᶠ x in F, P a x := hP a (Finset.mem_insert_self a s')
    have hs' : ∀ᶠ x in F, ∀ j ∈ s', P j x := ih fun j hj ↦ hP j (Finset.mem_insert_of_mem hj)
    filter_upwards [ha', hs'] with x hax hsx j hj
    rcases Finset.mem_insert.mp hj with rfl | hj'
    · exact hax
    · exact hsx j hj'

private lemma tendsto_finset_sum_self {α ι : Type*} (s : Finset ι) {F : Filter α}
    {f : ι → α → ℝ} {l : ι → ℝ} (hf : ∀ j ∈ s, Filter.Tendsto (f j) F (nhds (l j))) :
    Filter.Tendsto (fun x ↦ ∑ j ∈ s, f j x) F (nhds (∑ j ∈ s, l j)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | @insert a s' ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s')).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma tendsto_shiftedWeight_punctured_atTop {n : ℕ} {ω : ℝ → ℝ} {h : ℝ} (hh : 0 < h)
    (hω_top : Filter.Tendsto ω (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop)
    (x₀ : EuclideanSpace ℝ (Fin n)) :
    Filter.Tendsto (fun x : EuclideanSpace ℝ (Fin n) ↦ shiftedWeight ω h x₀ x)
      (nhdsWithin x₀ {x₀}ᶜ) Filter.atTop := by
  refine hω_top.comp (tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩)
  · have hcont : Continuous fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x₀ - x‖ / h := by fun_prop
    have hlim : Filter.Tendsto (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x₀ - x‖ / h)
        (nhds x₀) (nhds 0) := by
      simpa only [sub_self, norm_zero, zero_div] using (hcont.continuousAt (x := x₀)).tendsto
    exact hlim.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with x hx
    exact div_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hx))) hh

private lemma eventually_shiftedWeight_le_of_ne {N n : ℕ} {ω : ℝ → ℝ} {h : ℝ} (hh : 0 < h)
    (nodes : Fin N → EuclideanSpace ℝ (Fin n)) (hinj : Function.Injective nodes)
    (hω_bdd : ∀ r₀ > 0, ∃ δ > 0, ∃ M : ℝ, ∀ r, |r - r₀| < δ → ω r ≤ M)
    {i j : Fin N} (hij : j ≠ i) :
    ∃ M : ℝ, ∀ᶠ x in nhds (nodes i), shiftedWeight ω h (nodes j) x ≤ M := by
  let r₀ : ℝ := ‖nodes j - nodes i‖ / h
  have hr₀_pos : 0 < r₀ := div_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (hinj.ne hij))) hh
  obtain ⟨δ, hδ_pos, M, hM⟩ := hω_bdd r₀ hr₀_pos
  refine ⟨M, ?_⟩
  have hcont : Continuous fun x : EuclideanSpace ℝ (Fin n) ↦ ‖nodes j - x‖ / h := by fun_prop
  have hlim : Filter.Tendsto (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖nodes j - x‖ / h)
      (nhds (nodes i)) (nhds r₀) := hcont.continuousAt.tendsto
  filter_upwards [hlim (Metric.ball_mem_nhds r₀ hδ_pos)] with x hx
  rw [Set.mem_preimage, Metric.mem_ball, Real.dist_eq] at hx
  rw [shiftedWeight_def]
  exact hM _ hx

private lemma eventually_sum_erase_shiftedWeight_le {N n : ℕ} {ω : ℝ → ℝ} {h : ℝ} (hh : 0 < h)
    (nodes : Fin N → EuclideanSpace ℝ (Fin n)) (hinj : Function.Injective nodes)
    (hω_bdd : ∀ r₀ > 0, ∃ δ > 0, ∃ M : ℝ, ∀ r, |r - r₀| < δ → ω r ≤ M) (i : Fin N) :
    ∃ M : ℝ, ∀ᶠ x in nhds (nodes i),
      ∑ j ∈ Finset.univ.erase i, shiftedWeight ω h (nodes j) x ≤ M := by
  classical
  have hex : ∀ j : Fin N, ∃ M : ℝ, j ≠ i →
      ∀ᶠ x in nhds (nodes i), shiftedWeight ω h (nodes j) x ≤ M := fun j ↦ by
    by_cases hij : j = i
    · exact ⟨0, fun hne ↦ absurd hij hne⟩
    · obtain ⟨m, hm⟩ := eventually_shiftedWeight_le_of_ne hh nodes hinj hω_bdd hij
      exact ⟨m, fun _ ↦ hm⟩
  choose M hM using hex
  refine ⟨∑ j ∈ Finset.univ.erase i, M j, ?_⟩
  have hev : ∀ᶠ x in nhds (nodes i),
      ∀ j ∈ Finset.univ.erase i, shiftedWeight ω h (nodes j) x ≤ M j :=
    eventually_all_finset (Finset.univ.erase i) fun j hj ↦ hM j (Finset.mem_erase.mp hj).1
  filter_upwards [hev] with x hx
  exact Finset.sum_le_sum hx

private lemma eventually_other_nodes_ne {N n : ℕ} (nodes : Fin N → EuclideanSpace ℝ (Fin n))
    (hinj : Function.Injective nodes) (i : Fin N) :
    ∀ᶠ x in nhdsWithin (nodes i) {nodes i}ᶜ, ∀ j : Fin N, x ≠ nodes j := by
  have hev : ∀ j ∈ (Finset.univ : Finset (Fin N)),
      ∀ᶠ x in nhdsWithin (nodes i) {nodes i}ᶜ, x ≠ nodes j := by
    intro j _
    rcases eq_or_ne j i with rfl | hij
    · exact self_mem_nhdsWithin
    · have hne : nodes i ≠ nodes j := hinj.ne hij.symm
      exact nhdsWithin_le_nhds ((isClosed_singleton (x := nodes j)).isOpen_compl.mem_nhds hne)
  filter_upwards [eventually_all_finset Finset.univ hev] with x hx j
  exact hx j (Finset.mem_univ j)

/-- **Singular-kernel nodal limit for linear Shepard weights**: if $\omega(r) \to +\infty$ as
$r \to 0^+$, $\omega \ge 0$ on $(0, \infty)$, and $\omega$ is locally bounded above around each
positive radius $r_0 > 0$, then on distinct nodes $\chi_N$ with $h > 0$,
$\lim_{x \to x_i, x \ne x_i} W_k(x) = \delta_{ik}$. -/
theorem tendsto_linearShepardWeight_node_of_tendsto_atTop {N n : ℕ} {ω : ℝ → ℝ}
    {h : ℝ} (hh : 0 < h) (nodes : Fin N → EuclideanSpace ℝ (Fin n))
    (hinj : Function.Injective nodes)
    (hω_nonneg : ∀ r > 0, 0 ≤ ω r)
    (hω_top : Filter.Tendsto ω (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop)
    (hω_bdd : ∀ r₀ > 0, ∃ δ > 0, ∃ M : ℝ, ∀ r, |r - r₀| < δ → ω r ≤ M)
    (i k : Fin N) :
    Filter.Tendsto (linearShepardWeight ω h nodes k) (nhdsWithin (nodes i) {nodes i}ᶜ)
      (nhds (by classical exact if k = i then (1 : ℝ) else 0)) := by
  classical
  obtain ⟨M_rest, hM_rest⟩ := eventually_sum_erase_shiftedWeight_le hh nodes hinj hω_bdd i
  have hi_top := tendsto_shiftedWeight_punctured_atTop hh hω_top (nodes i)
  have hne_all := eventually_other_nodes_ne nodes hinj i
  have hS_top : Filter.Tendsto (fun x ↦ ∑ j : Fin N, shiftedWeight ω h (nodes j) x)
      (nhdsWithin (nodes i) {nodes i}ᶜ) Filter.atTop := by
    refine Filter.tendsto_atTop_mono' _ ?_ hi_top
    filter_upwards [hne_all] with x hx
    exact Finset.single_le_sum (f := fun j : Fin N ↦ shiftedWeight ω h (nodes j) x)
      (fun j _ ↦ by
        rw [shiftedWeight_def]
        exact hω_nonneg _ (div_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm (hx j)))) hh))
      (Finset.mem_univ i)
  rcases eq_or_ne k i with rfl | hki
  · simp only [↓reduceIte]
    let R := fun x : EuclideanSpace ℝ (Fin n) ↦
      (∑ j ∈ Finset.univ.erase k, shiftedWeight ω h (nodes j) x) /
        ∑ j : Fin N, shiftedWeight ω h (nodes j) x
    have hR_nn : ∀ᶠ x in nhdsWithin (nodes k) {nodes k}ᶜ, 0 ≤ R x := by
      filter_upwards [hne_all, hS_top (Filter.Ici_mem_atTop 1)] with x hx hS1
      have hS1' : 1 ≤ ∑ j : Fin N, shiftedWeight ω h (nodes j) x := hS1
      refine div_nonneg (Finset.sum_nonneg fun j _ ↦ ?_) (by linarith)
      rw [shiftedWeight_def]
      exact hω_nonneg _ (div_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm (hx j)))) hh)
    have hR_le : ∀ᶠ x in nhdsWithin (nodes k) {nodes k}ᶜ,
        R x ≤ max M_rest 0 / ∑ j : Fin N, shiftedWeight ω h (nodes j) x := by
      filter_upwards [hM_rest.filter_mono nhdsWithin_le_nhds,
        hS_top (Filter.Ici_mem_atTop 1)] with x hxM hS1
      have hS1' : 1 ≤ ∑ j : Fin N, shiftedWeight ω h (nodes j) x := hS1
      exact div_le_div_of_nonneg_right (hxM.trans (le_max_left M_rest 0)) (by linarith)
    have hR_lim : Filter.Tendsto R (nhdsWithin (nodes k) {nodes k}ᶜ) (nhds 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        ((tendsto_const_nhds (x := max M_rest 0)).div_atTop hS_top) hR_nn hR_le
    have h1_sub : Filter.Tendsto (fun x ↦ (1 : ℝ) - R x)
        (nhdsWithin (nodes k) {nodes k}ᶜ) (nhds 1) := by
      simpa using tendsto_const_nhds.sub hR_lim
    refine h1_sub.congr' ?_
    filter_upwards [hS_top (Filter.Ici_mem_atTop 1)] with x hS1
    have hS1' : 1 ≤ ∑ j : Fin N, shiftedWeight ω h (nodes j) x := hS1
    have hS_ne : (∑ j : Fin N, shiftedWeight ω h (nodes j) x) ≠ 0 := by linarith
    have hadd := Finset.add_sum_erase Finset.univ (fun j ↦ shiftedWeight ω h (nodes j) x)
      (Finset.mem_univ k)
    rw [linearShepardWeight_def]
    dsimp only [R]
    field_simp
    linarith
  · simp only [hki, ↓reduceIte]
    obtain ⟨M_k, hM_k⟩ := eventually_shiftedWeight_le_of_ne hh nodes hinj hω_bdd hki
    have h_nn : ∀ᶠ x in nhdsWithin (nodes i) {nodes i}ᶜ,
        0 ≤ linearShepardWeight ω h nodes k x := by
      filter_upwards [hne_all, hS_top (Filter.Ici_mem_atTop 1)] with x hx hS1
      have hS1' : 1 ≤ ∑ j : Fin N, shiftedWeight ω h (nodes j) x := hS1
      rw [linearShepardWeight_def, shiftedWeight_def]
      exact div_nonneg
        (hω_nonneg _ (div_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm (hx k)))) hh))
        (by linarith)
    have h_le : ∀ᶠ x in nhdsWithin (nodes i) {nodes i}ᶜ,
        linearShepardWeight ω h nodes k x ≤
          max M_k 0 / ∑ j : Fin N, shiftedWeight ω h (nodes j) x := by
      filter_upwards [hM_k.filter_mono nhdsWithin_le_nhds,
        hS_top (Filter.Ici_mem_atTop 1)] with x hxM hS1
      have hS1' : 1 ≤ ∑ j : Fin N, shiftedWeight ω h (nodes j) x := hS1
      rw [linearShepardWeight_def]
      exact div_le_div_of_nonneg_right (hxM.trans (le_max_left M_k 0)) (by linarith)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      ((tendsto_const_nhds (x := max M_k 0)).div_atTop hS_top) h_nn h_le

/-- **Singular-kernel nodal interpolation limit for linear Shepard**: when $\omega(r) \to +\infty$
as $r \to 0^+$, $\lim_{x \to x_i, x \ne x_i} \mathcal{I}_{\mathrm{S}}(x) = f(x_i)$ for any function
$f$. -/
theorem tendsto_linearShepardInterp_node_of_tendsto_atTop {N n : ℕ} {ω : ℝ → ℝ}
    {h : ℝ} (hh : 0 < h) (nodes : Fin N → EuclideanSpace ℝ (Fin n))
    (hinj : Function.Injective nodes)
    (hω_nonneg : ∀ r > 0, 0 ≤ ω r)
    (hω_top : Filter.Tendsto ω (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop)
    (hω_bdd : ∀ r₀ > 0, ∃ δ > 0, ∃ M : ℝ, ∀ r, |r - r₀| < δ → ω r ≤ M)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (i : Fin N) :
    Filter.Tendsto (linearShepardInterp ω h nodes f) (nhdsWithin (nodes i) {nodes i}ᶜ)
      (nhds (f (nodes i))) := by
  classical
  have hsum : Filter.Tendsto
      (fun x ↦ ∑ k : Fin N, linearShepardWeight ω h nodes k x * f (nodes k))
      (nhdsWithin (nodes i) {nodes i}ᶜ)
      (nhds (∑ k : Fin N, (if k = i then (1 : ℝ) else 0) * f (nodes k))) :=
    tendsto_finset_sum_self Finset.univ fun k _ ↦
      (tendsto_linearShepardWeight_node_of_tendsto_atTop hh nodes hinj hω_nonneg hω_top hω_bdd
        i k).mul_const (f (nodes k))
  have hrhs : (∑ k : Fin N, (if k = i then (1 : ℝ) else 0) * f (nodes k)) = f (nodes i) := by
    simp
  rw [hrhs] at hsum
  exact hsum.congr fun x ↦ (linearShepardInterp_def ω h nodes f x).symm

/-! ### 2. Nonlinear WENO-Shepard Weights and Operator -/

/-- Unnormalized nonlinear WENO-Shepard weight
$\alpha_i(x) = W_i(x) / (\varepsilon + I_i)^t$. -/
noncomputable def wenoUnnormWeight {N n : ℕ} (ω : ℝ → ℝ) (h : ℝ)
    (nodes : Fin N → EuclideanSpace ℝ (Fin n)) (ind : Fin N → ℝ) (eps t : ℝ)
    (i : Fin N) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  linearShepardWeight ω h nodes i x / (eps + ind i) ^ t

/-- Definitional unfolding of `wenoUnnormWeight`. -/
theorem wenoUnnormWeight_def {N n : ℕ} (ω : ℝ → ℝ) (h : ℝ)
    (nodes : Fin N → EuclideanSpace ℝ (Fin n)) (ind : Fin N → ℝ) (eps t : ℝ)
    (i : Fin N) (x : EuclideanSpace ℝ (Fin n)) :
    wenoUnnormWeight ω h nodes ind eps t i x =
      linearShepardWeight ω h nodes i x / (eps + ind i) ^ t := rfl

/-- Nonnegativity of `wenoUnnormWeight` when $\omega \ge 0$ and $\varepsilon + I_i \ge 0$. -/
theorem wenoUnnormWeight_nonneg {N n : ℕ} {ω : ℝ → ℝ} (hω : ∀ r, 0 ≤ ω r) (h : ℝ)
    (nodes : Fin N → EuclideanSpace ℝ (Fin n)) {ind : Fin N → ℝ} {eps : ℝ} (t : ℝ)
    {i : Fin N} (hind : 0 ≤ eps + ind i) (x : EuclideanSpace ℝ (Fin n)) :
    0 ≤ wenoUnnormWeight ω h nodes ind eps t i x :=
  div_nonneg (linearShepardWeight_nonneg hω h nodes i x) (Real.rpow_nonneg hind t)

/-- Normalized nonlinear WENO-Shepard weight
$\mathcal{W}_i(x) = \alpha_i(x) / \sum_{j=1}^N \alpha_j(x)$. -/
noncomputable def wenoWeight {N n : ℕ} (ω : ℝ → ℝ) (h : ℝ)
    (nodes : Fin N → EuclideanSpace ℝ (Fin n)) (ind : Fin N → ℝ) (eps t : ℝ)
    (i : Fin N) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  wenoUnnormWeight ω h nodes ind eps t i x /
    ∑ j : Fin N, wenoUnnormWeight ω h nodes ind eps t j x

/-- Definitional unfolding of `wenoWeight`. -/
theorem wenoWeight_def {N n : ℕ} (ω : ℝ → ℝ) (h : ℝ)
    (nodes : Fin N → EuclideanSpace ℝ (Fin n)) (ind : Fin N → ℝ) (eps t : ℝ)
    (i : Fin N) (x : EuclideanSpace ℝ (Fin n)) :
    wenoWeight ω h nodes ind eps t i x =
      wenoUnnormWeight ω h nodes ind eps t i x /
        ∑ j : Fin N, wenoUnnormWeight ω h nodes ind eps t j x := rfl

/-- Nonnegativity of normalized WENO-Shepard weights when $\omega \ge 0$ and
$\varepsilon + I_j \ge 0$ for all $j$. -/
theorem wenoWeight_nonneg {N n : ℕ} {ω : ℝ → ℝ} (hω : ∀ r, 0 ≤ ω r) (h : ℝ)
    (nodes : Fin N → EuclideanSpace ℝ (Fin n)) {ind : Fin N → ℝ} {eps : ℝ} (t : ℝ)
    (hind : ∀ j, 0 ≤ eps + ind j) (i : Fin N) (x : EuclideanSpace ℝ (Fin n)) :
    0 ≤ wenoWeight ω h nodes ind eps t i x :=
  div_nonneg (wenoUnnormWeight_nonneg hω h nodes t (hind i) x)
    (Finset.sum_nonneg fun j _ ↦ wenoUnnormWeight_nonneg hω h nodes t (hind j) x)

/-- Upper bound $\mathcal{W}_i(x) \le 1$ for normalized WENO-Shepard weights when $\omega \ge 0$
and $\varepsilon + I_j \ge 0$ for all $j$. -/
theorem wenoWeight_le_one {N n : ℕ} {ω : ℝ → ℝ} (hω : ∀ r, 0 ≤ ω r) (h : ℝ)
    (nodes : Fin N → EuclideanSpace ℝ (Fin n)) {ind : Fin N → ℝ} {eps : ℝ} (t : ℝ)
    (hind : ∀ j, 0 ≤ eps + ind j) (i : Fin N) (x : EuclideanSpace ℝ (Fin n)) :
    wenoWeight ω h nodes ind eps t i x ≤ 1 := by
  rw [wenoWeight_def]
  exact div_le_one_of_le₀
    (Finset.single_le_sum (fun j _ ↦ wenoUnnormWeight_nonneg hω h nodes t (hind j) x)
      (Finset.mem_univ i))
    (Finset.sum_nonneg fun j _ ↦ wenoUnnormWeight_nonneg hω h nodes t (hind j) x)

/-- Partition of unity $\sum_{i=1}^N \mathcal{W}_i(x) = 1$ whenever the unnormalized WENO
weight sum is positive. -/
theorem sum_wenoWeight_eq_one {N n : ℕ} (ω : ℝ → ℝ) (h : ℝ)
    (nodes : Fin N → EuclideanSpace ℝ (Fin n)) (ind : Fin N → ℝ) (eps t : ℝ)
    (x : EuclideanSpace ℝ (Fin n))
    (hsum : 0 < ∑ j : Fin N, wenoUnnormWeight ω h nodes ind eps t j x) :
    ∑ i : Fin N, wenoWeight ω h nodes ind eps t i x = 1 := by
  simp_rw [wenoWeight_def, ← Finset.sum_div]
  exact div_self hsum.ne'

/-- Positivity of the unnormalized WENO-Shepard weight sum $\sum_{j=1}^N \alpha_j(x) > 0$
when $\omega \ge 0$, the shifted weight sum is positive, and $\varepsilon + I_j > 0$ for all
$j$. -/
theorem sum_wenoUnnormWeight_pos {N n : ℕ} {ω : ℝ → ℝ} (hω : ∀ r, 0 ≤ ω r) (h : ℝ)
    (nodes : Fin N → EuclideanSpace ℝ (Fin n)) {ind : Fin N → ℝ} {eps : ℝ} (t : ℝ)
    (x : EuclideanSpace ℝ (Fin n))
    (hsum : 0 < ∑ j : Fin N, shiftedWeight ω h (nodes j) x)
    (hind : ∀ j, 0 < eps + ind j) :
    0 < ∑ j : Fin N, wenoUnnormWeight ω h nodes ind eps t j x := by
  have hex : ∃ j₀ : Fin N, 0 < shiftedWeight ω h (nodes j₀) x := by
    by_contra hnone
    have hle : ∀ j ∈ (Finset.univ : Finset (Fin N)), shiftedWeight ω h (nodes j) x ≤ 0 :=
      fun j _ ↦ not_lt.mp fun hj ↦ hnone ⟨j, hj⟩
    have hsum_le : ∑ j : Fin N, shiftedWeight ω h (nodes j) x ≤ 0 := Finset.sum_nonpos hle
    linarith
  obtain ⟨j₀, hj₀⟩ := hex
  have hlin_pos : 0 < linearShepardWeight ω h nodes j₀ x :=
    div_pos hj₀ hsum
  have hpow_pos : 0 < (eps + ind j₀) ^ t := Real.rpow_pos_of_pos (hind j₀) t
  have hunnorm_pos : 0 < wenoUnnormWeight ω h nodes ind eps t j₀ x :=
    div_pos hlin_pos hpow_pos
  exact lt_of_lt_of_le hunnorm_pos (Finset.single_le_sum
    (fun j _ ↦ wenoUnnormWeight_nonneg hω h nodes t (hind j).le x) (Finset.mem_univ j₀))

/-- Direct expression for `wenoWeight` in terms of `shiftedWeight`, canceling the linear Shepard
denominator when $0 < \sum_k \omega_k(x)$ and $\varepsilon + I_j > 0$. -/
theorem wenoWeight_eq_shiftedWeight_div {N n : ℕ} (ω : ℝ → ℝ) (h : ℝ)
    (nodes : Fin N → EuclideanSpace ℝ (Fin n)) (ind : Fin N → ℝ) (eps t : ℝ)
    (i : Fin N) (x : EuclideanSpace ℝ (Fin n))
    (hsum : 0 < ∑ k : Fin N, shiftedWeight ω h (nodes k) x)
    (hind : ∀ j, 0 < eps + ind j) :
    wenoWeight ω h nodes ind eps t i x =
      (shiftedWeight ω h (nodes i) x / (eps + ind i) ^ t) /
        ∑ j : Fin N, shiftedWeight ω h (nodes j) x / (eps + ind j) ^ t := by
  set S : ℝ := ∑ k : Fin N, shiftedWeight ω h (nodes k) x
  have hterm : ∀ j : Fin N,
      wenoUnnormWeight ω h nodes ind eps t j x =
        (shiftedWeight ω h (nodes j) x / (eps + ind j) ^ t) / S := fun j ↦ by
    rw [wenoUnnormWeight_def, linearShepardWeight_def]
    change (shiftedWeight ω h (nodes j) x / S) / (eps + ind j) ^ t = _
    field_simp [hsum.ne', (Real.rpow_pos_of_pos (hind j) t).ne']
  rw [wenoWeight_def]
  simp_rw [hterm, ← Finset.sum_div]
  exact div_div_div_cancel_right₀ hsum.ne' _ _

/-- Vanishing of `wenoWeight` at any node $x_i$ whose shifted weight $\omega_i(x)$ vanishes. -/
theorem wenoWeight_eq_zero_of_shiftedWeight_eq_zero {N n : ℕ} (ω : ℝ → ℝ) (h : ℝ)
    (nodes : Fin N → EuclideanSpace ℝ (Fin n)) (ind : Fin N → ℝ) (eps t : ℝ)
    (i : Fin N) (x : EuclideanSpace ℝ (Fin n))
    (hzero : shiftedWeight ω h (nodes i) x = 0) :
    wenoWeight ω h nodes ind eps t i x = 0 := by
  simp [wenoWeight_def, wenoUnnormWeight_def, linearShepardWeight_def, hzero]

/-- Nonlinear WENO-Shepard interpolation operator
$\mathcal{I}_{\mathrm{WENO-S}}(x) = \sum_{i=1}^N \mathcal{W}_i(x) f(x_i)$. -/
noncomputable def wenoShepardInterp {N n : ℕ} (ω : ℝ → ℝ) (h : ℝ)
    (nodes : Fin N → EuclideanSpace ℝ (Fin n)) (ind : Fin N → ℝ) (eps t : ℝ)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ i : Fin N, wenoWeight ω h nodes ind eps t i x * f (nodes i)

/-- Definitional unfolding of `wenoShepardInterp`. -/
theorem wenoShepardInterp_def {N n : ℕ} (ω : ℝ → ℝ) (h : ℝ)
    (nodes : Fin N → EuclideanSpace ℝ (Fin n)) (ind : Fin N → ℝ) (eps t : ℝ)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    wenoShepardInterp ω h nodes ind eps t f x =
      ∑ i : Fin N, wenoWeight ω h nodes ind eps t i x * f (nodes i) := rfl

/-- Constant reproduction of `wenoShepardInterp` when the unnormalized weight sum is
positive. -/
theorem wenoShepardInterp_const {N n : ℕ} (ω : ℝ → ℝ) (h : ℝ)
    (nodes : Fin N → EuclideanSpace ℝ (Fin n)) (ind : Fin N → ℝ) (eps t c : ℝ)
    (x : EuclideanSpace ℝ (Fin n))
    (hsum : 0 < ∑ j : Fin N, wenoUnnormWeight ω h nodes ind eps t j x) :
    wenoShepardInterp ω h nodes ind eps t (fun _ ↦ c) x = c := by
  rw [wenoShepardInterp_def, ← Finset.sum_mul,
    sum_wenoWeight_eq_one ω h nodes ind eps t x hsum, one_mul]

/-- Error decomposition
$\mathcal{I}_{\mathrm{WENO-S}}(x) - f(x) = \sum_{i=1}^N \mathcal{W}_i(x) (f(x_i) - f(x))$
when the unnormalized weight sum is positive. -/
theorem wenoShepardInterp_sub_eq_sum {N n : ℕ} (ω : ℝ → ℝ) (h : ℝ)
    (nodes : Fin N → EuclideanSpace ℝ (Fin n)) (ind : Fin N → ℝ) (eps t : ℝ)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n))
    (hsum : 0 < ∑ j : Fin N, wenoUnnormWeight ω h nodes ind eps t j x) :
    wenoShepardInterp ω h nodes ind eps t f x - f x =
      ∑ i : Fin N, wenoWeight ω h nodes ind eps t i x * (f (nodes i) - f x) := by
  calc
    wenoShepardInterp ω h nodes ind eps t f x - f x
        = (∑ i : Fin N, wenoWeight ω h nodes ind eps t i x * f (nodes i)) -
            (∑ i : Fin N, wenoWeight ω h nodes ind eps t i x) * f x := by
          rw [wenoShepardInterp_def, sum_wenoWeight_eq_one ω h nodes ind eps t x hsum, one_mul]
    _ = ∑ i : Fin N, wenoWeight ω h nodes ind eps t i x * (f (nodes i) - f x) := by
          rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          ring

/-- Exact nodal interpolation of `wenoShepardInterp` at `nodes i` when `0 < ω 0`,
`0 < eps + ind i`, and all other shifted weights vanish at `nodes i`. -/
theorem wenoShepardInterp_node_of_eq_zero {N n : ℕ} (ω : ℝ → ℝ) (h : ℝ)
    (nodes : Fin N → EuclideanSpace ℝ (Fin n)) {ind : Fin N → ℝ} {eps : ℝ} (t : ℝ)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (i : Fin N)
    (hω0 : 0 < ω 0) (hind : 0 < eps + ind i)
    (hoff : ∀ j : Fin N, j ≠ i → shiftedWeight ω h (nodes j) (nodes i) = 0) :
    wenoShepardInterp ω h nodes ind eps t f (nodes i) = f (nodes i) := by
  have hsum : ∑ j : Fin N, shiftedWeight ω h (nodes j) (nodes i) = ω 0 := by
    rw [Finset.sum_eq_single i (fun j _ hj ↦ hoff j hj) (fun hi ↦ absurd (Finset.mem_univ i) hi),
      shiftedWeight_self]
  have hunnorm_i : wenoUnnormWeight ω h nodes ind eps t i (nodes i) = (eps + ind i) ^ (-t) := by
    rw [wenoUnnormWeight_def, linearShepardWeight_def, shiftedWeight_self, hsum, div_self hω0.ne',
      one_div, Real.rpow_neg hind.le]
  have hunnorm_off : ∀ j : Fin N, j ≠ i →
      wenoUnnormWeight ω h nodes ind eps t j (nodes i) = 0 := fun j hj ↦ by
    simp [wenoUnnormWeight_def, linearShepardWeight_def, hoff j hj]
  have hunnorm_sum : ∑ j : Fin N, wenoUnnormWeight ω h nodes ind eps t j (nodes i) =
      (eps + ind i) ^ (-t) := by
    rw [Finset.sum_eq_single i (fun j _ hj ↦ hunnorm_off j hj)
      (fun hi ↦ absurd (Finset.mem_univ i) hi), hunnorm_i]
  have hpos : 0 < (eps + ind i) ^ (-t) := Real.rpow_pos_of_pos hind (-t)
  rw [wenoShepardInterp_def, Finset.sum_eq_single i
    (fun j _ hj ↦ by
      rw [wenoWeight_eq_zero_of_shiftedWeight_eq_zero ω h nodes ind eps t j (nodes i) (hoff j hj),
        zero_mul])
    (fun hi ↦ absurd (Finset.mem_univ i) hi),
    wenoWeight_def, hunnorm_i, hunnorm_sum, div_self hpos.ne', one_mul]

/-- **Singular-kernel nodal limit for WENO-Shepard weights**: when $\omega(r) \to +\infty$ as
$r \to 0^+$ and $\varepsilon + I_j > 0$ for all $j$,
$\lim_{x \to x_i, x \ne x_i} \mathcal{W}_k(x) = \delta_{ik}$. -/
theorem tendsto_wenoWeight_node_of_tendsto_atTop {N n : ℕ} {ω : ℝ → ℝ}
    {h : ℝ} (hh : 0 < h) (nodes : Fin N → EuclideanSpace ℝ (Fin n))
    (hinj : Function.Injective nodes) {ind : Fin N → ℝ} {eps : ℝ}
    (hind : ∀ j, 0 < eps + ind j) (t : ℝ)
    (hω_nonneg : ∀ r > 0, 0 ≤ ω r)
    (hω_top : Filter.Tendsto ω (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop)
    (hω_bdd : ∀ r₀ > 0, ∃ δ > 0, ∃ M : ℝ, ∀ r, |r - r₀| < δ → ω r ≤ M)
    (i k : Fin N) :
    Filter.Tendsto (wenoWeight ω h nodes ind eps t k) (nhdsWithin (nodes i) {nodes i}ᶜ)
      (nhds (by classical exact if k = i then (1 : ℝ) else 0)) := by
  classical
  have hlim_num : Filter.Tendsto
      (fun x ↦ linearShepardWeight ω h nodes k x / (eps + ind k) ^ t)
      (nhdsWithin (nodes i) {nodes i}ᶜ)
      (nhds ((if k = i then (1 : ℝ) else 0) / (eps + ind k) ^ t)) :=
    (tendsto_linearShepardWeight_node_of_tendsto_atTop hh nodes hinj hω_nonneg hω_top hω_bdd
      i k).div_const _
  have hlim_den : Filter.Tendsto
      (fun x ↦ ∑ j : Fin N, linearShepardWeight ω h nodes j x / (eps + ind j) ^ t)
      (nhdsWithin (nodes i) {nodes i}ᶜ)
      (nhds (∑ j : Fin N, (if j = i then (1 : ℝ) else 0) / (eps + ind j) ^ t)) :=
    tendsto_finset_sum_self Finset.univ fun j _ ↦
      (tendsto_linearShepardWeight_node_of_tendsto_atTop hh nodes hinj hω_nonneg hω_top hω_bdd
        i j).div_const _
  have hden_eq : (∑ j : Fin N, (if j = i then (1 : ℝ) else 0) / (eps + ind j) ^ t) =
      (eps + ind i) ^ (-t) := by
    rw [Finset.sum_eq_single i (fun j _ hji ↦ by simp [hji])
      (fun hi ↦ absurd (Finset.mem_univ i) hi)]
    simp [Real.rpow_neg (hind i).le]
  have hden_ne : (∑ j : Fin N, (if j = i then (1 : ℝ) else 0) / (eps + ind j) ^ t) ≠ 0 := by
    rw [hden_eq]; exact (Real.rpow_pos_of_pos (hind i) (-t)).ne'
  have hdiv := hlim_num.div hlim_den hden_ne
  rcases eq_or_ne k i with rfl | hki
  · simp only [↓reduceIte] at hdiv ⊢
    rw [hden_eq, show (1 : ℝ) / (eps + ind k) ^ t / (eps + ind k) ^ (-t) = 1 from by
      rw [Real.rpow_neg (hind k).le, one_div,
        div_self (inv_ne_zero (Real.rpow_pos_of_pos (hind k) t).ne')]] at hdiv
    exact hdiv.congr fun x ↦ (wenoWeight_def ω h nodes ind eps t k x).symm
  · simp only [hki, ↓reduceIte] at hdiv ⊢
    rw [zero_div, zero_div] at hdiv
    exact hdiv.congr fun x ↦ (wenoWeight_def ω h nodes ind eps t k x).symm

/-- **Singular-kernel nodal interpolation limit for WENO-Shepard**: when $\omega(r) \to +\infty$ as
$r \to 0^+$ and $\varepsilon + I_j > 0$ for all $j$,
$\lim_{x \to x_i, x \ne x_i} \mathcal{I}_{\mathrm{WENO-S}}(x) = f(x_i)$. -/
theorem tendsto_wenoShepardInterp_node_of_tendsto_atTop {N n : ℕ} {ω : ℝ → ℝ}
    {h : ℝ} (hh : 0 < h) (nodes : Fin N → EuclideanSpace ℝ (Fin n))
    (hinj : Function.Injective nodes) {ind : Fin N → ℝ} {eps : ℝ}
    (hind : ∀ j, 0 < eps + ind j) (t : ℝ)
    (hω_nonneg : ∀ r > 0, 0 ≤ ω r)
    (hω_top : Filter.Tendsto ω (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop)
    (hω_bdd : ∀ r₀ > 0, ∃ δ > 0, ∃ M : ℝ, ∀ r, |r - r₀| < δ → ω r ≤ M)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (i : Fin N) :
    Filter.Tendsto (wenoShepardInterp ω h nodes ind eps t f) (nhdsWithin (nodes i) {nodes i}ᶜ)
      (nhds (f (nodes i))) := by
  classical
  have hsum : Filter.Tendsto
      (fun x ↦ ∑ k : Fin N, wenoWeight ω h nodes ind eps t k x * f (nodes k))
      (nhdsWithin (nodes i) {nodes i}ᶜ)
      (nhds (∑ k : Fin N, (if k = i then (1 : ℝ) else 0) * f (nodes k))) :=
    tendsto_finset_sum_self Finset.univ fun k _ ↦
      (tendsto_wenoWeight_node_of_tendsto_atTop hh nodes hinj hind t hω_nonneg hω_top hω_bdd
        i k).mul_const (f (nodes k))
  have hrhs : (∑ k : Fin N, (if k = i then (1 : ℝ) else 0) * f (nodes k)) = f (nodes i) := by
    simp
  rw [hrhs] at hsum
  exact hsum.congr fun x ↦ (wenoShepardInterp_def ω h nodes ind eps t f x).symm

/-! ### 3. Wendland's Compactly Supported $C^2$ and $C^4$ Radial Basis Functions -/

/-- Wendland's compactly supported $C^2$ radial profile
$\omega_{\mathrm{W2}}(r) = \max(1 - \varepsilon r, 0)^4 (4 \varepsilon r + 1)$. -/
noncomputable def wendlandW2 (eps r : ℝ) : ℝ :=
  max (1 - eps * r) 0 ^ 4 * (4 * eps * r + 1)

/-- Wendland's compactly supported $C^4$ radial profile
$\omega_{\mathrm{W4}}(r) =
  \max(1 - \varepsilon r, 0)^6 (35 (\varepsilon r)^2 + 18 \varepsilon r + 3)$. -/
noncomputable def wendlandW4 (eps r : ℝ) : ℝ :=
  max (1 - eps * r) 0 ^ 6 * (35 * (eps * r) ^ 2 + 18 * eps * r + 3)

/-- Definitional unfolding of `wendlandW2`. -/
theorem wendlandW2_def (eps r : ℝ) :
    wendlandW2 eps r = max (1 - eps * r) 0 ^ 4 * (4 * eps * r + 1) := rfl

/-- Definitional unfolding of `wendlandW4`. -/
theorem wendlandW4_def (eps r : ℝ) :
    wendlandW4 eps r = max (1 - eps * r) 0 ^ 6 * (35 * (eps * r) ^ 2 + 18 * eps * r + 3) := rfl

/-- Value of `wendlandW2` at $r = 0$: $\omega_{\mathrm{W2}}(0) = 1$. -/
@[simp, grind =]
theorem wendlandW2_zero (eps : ℝ) : wendlandW2 eps 0 = 1 := by
  simp [wendlandW2_def]

/-- Value of `wendlandW4` at $r = 0$: $\omega_{\mathrm{W4}}(0) = 3$. -/
@[simp, grind =]
theorem wendlandW4_zero (eps : ℝ) : wendlandW4 eps 0 = 3 := by
  simp [wendlandW4_def]

/-- Compact support of `wendlandW2`: $\omega_{\mathrm{W2}}(r) = 0$ whenever $1 \le \varepsilon r$.
-/
theorem wendlandW2_of_one_le {eps r : ℝ} (h : 1 ≤ eps * r) :
    wendlandW2 eps r = 0 := by
  rw [wendlandW2_def, max_eq_right (sub_nonpos.mpr h)]
  ring

/-- Compact support of `wendlandW4`: $\omega_{\mathrm{W4}}(r) = 0$ whenever $1 \le \varepsilon r$.
-/
theorem wendlandW4_of_one_le {eps r : ℝ} (h : 1 ≤ eps * r) :
    wendlandW4 eps r = 0 := by
  rw [wendlandW4_def, max_eq_right (sub_nonpos.mpr h)]
  ring

/-- Nonnegativity of `wendlandW2` for $\varepsilon \ge 0$ and $r \ge 0$. -/
theorem wendlandW2_nonneg {eps r : ℝ} (heps : 0 ≤ eps) (hr : 0 ≤ r) :
    0 ≤ wendlandW2 eps r := by
  rw [wendlandW2_def]
  have huv : 0 ≤ eps * r := mul_nonneg heps hr
  positivity

/-- Nonnegativity of `wendlandW4` for $\varepsilon \ge 0$ and $r \ge 0$. -/
theorem wendlandW4_nonneg {eps r : ℝ} (heps : 0 ≤ eps) (hr : 0 ≤ r) :
    0 ≤ wendlandW4 eps r := by
  rw [wendlandW4_def]
  have huv : 0 ≤ eps * r := mul_nonneg heps hr
  positivity

/-- Strict positivity of `wendlandW2` for $\varepsilon \ge 0$, $r \ge 0$, and
$\varepsilon r < 1$. -/
theorem wendlandW2_pos {eps r : ℝ} (heps : 0 ≤ eps) (hr0 : 0 ≤ r) (hr1 : eps * r < 1) :
    0 < wendlandW2 eps r := by
  rw [wendlandW2_def]
  have huv : 0 ≤ eps * r := mul_nonneg heps hr0
  have hmax : 0 < max (1 - eps * r) 0 := lt_max_of_lt_left (sub_pos.mpr hr1)
  positivity

/-- Strict positivity of `wendlandW4` for $\varepsilon \ge 0$, $r \ge 0$, and
$\varepsilon r < 1$. -/
theorem wendlandW4_pos {eps r : ℝ} (heps : 0 ≤ eps) (hr0 : 0 ≤ r) (hr1 : eps * r < 1) :
    0 < wendlandW4 eps r := by
  rw [wendlandW4_def]
  have huv : 0 ≤ eps * r := mul_nonneg heps hr0
  have hmax : 0 < max (1 - eps * r) 0 := lt_max_of_lt_left (sub_pos.mpr hr1)
  positivity

private lemma wendlandW2_unit_anti {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ 1) :
    (1 - v) ^ 4 * (4 * v + 1) ≤ (1 - u) ^ 4 * (4 * u + 1) := by
  have hd : ∀ s : ℝ, HasDerivAt (fun t : ℝ ↦ (1 - t) ^ 4 * (4 * t + 1))
      (-20 * s * (1 - s) ^ 3) s := fun s ↦ by
    convert ((((hasDerivAt_id' s).const_sub 1).fun_pow 4).mul
      (((hasDerivAt_id' s).const_mul 4).add_const 1)) using 1
    ring
  refine image_le_of_deriv_right_le_deriv_boundary
    (f := fun t : ℝ ↦ (1 - t) ^ 4 * (4 * t + 1))
    (f' := fun s : ℝ ↦ -20 * s * (1 - s) ^ 3)
    (B := fun _ ↦ (1 - u) ^ 4 * (4 * u + 1)) (B' := fun _ ↦ 0)
    (by fun_prop) (fun s _ ↦ (hd s).hasDerivWithinAt) le_rfl
    continuousOn_const (fun s _ ↦ (hasDerivAt_const s _).hasDerivWithinAt)
    (fun s hs ↦ ?_) ⟨huv, le_rfl⟩
  have hs0 : 0 ≤ s := hu.trans hs.1
  have h1s : 0 ≤ 1 - s := sub_nonneg.mpr (hs.2.le.trans hv)
  have hpos : 0 ≤ 20 * s * (1 - s) ^ 3 := by positivity
  linarith

/-- Monotonicity of `wendlandW2 eps` on $[0, \infty)$ for $\varepsilon \ge 0$. -/
theorem wendlandW2_antitoneOn {eps : ℝ} (heps : 0 ≤ eps) :
    AntitoneOn (wendlandW2 eps) (Set.Ici 0) := by
  intro r₁ hr₁ r₂ hr₂ hle
  have hr₁0 : 0 ≤ r₁ := hr₁
  have hr₂0 : 0 ≤ r₂ := hr₂
  rcases le_or_gt 1 (eps * r₂) with hge | hlt
  · rw [wendlandW2_of_one_le hge]
    exact wendlandW2_nonneg heps hr₁0
  · have hu₁0 : 0 ≤ eps * r₁ := mul_nonneg heps hr₁0
    have hu₁₂ : eps * r₁ ≤ eps * r₂ := mul_le_mul_of_nonneg_left hle heps
    have hu₁1 : eps * r₁ ≤ 1 := hu₁₂.trans hlt.le
    rw [wendlandW2_def, wendlandW2_def,
      max_eq_left (sub_nonneg.mpr hu₁1), max_eq_left (sub_nonneg.mpr hlt.le)]
    simpa only [mul_assoc] using wendlandW2_unit_anti hu₁0 hu₁₂ hlt.le

private lemma wendlandW4_unit_anti {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ 1) :
    (1 - v) ^ 6 * (35 * v ^ 2 + 18 * v + 3) ≤ (1 - u) ^ 6 * (35 * u ^ 2 + 18 * u + 3) := by
  have hd : ∀ s : ℝ, HasDerivAt (fun t : ℝ ↦ (1 - t) ^ 6 * (35 * t ^ 2 + 18 * t + 3))
      (-56 * s * (5 * s + 1) * (1 - s) ^ 5) s := fun s ↦ by
    convert ((((hasDerivAt_id' s).const_sub 1).fun_pow 6).mul
      (((((hasDerivAt_id' s).fun_pow 2).const_mul 35).fun_add
        ((hasDerivAt_id' s).const_mul 18)).add_const 3)) using 1
    ring
  refine image_le_of_deriv_right_le_deriv_boundary
    (f := fun t : ℝ ↦ (1 - t) ^ 6 * (35 * t ^ 2 + 18 * t + 3))
    (f' := fun s : ℝ ↦ -56 * s * (5 * s + 1) * (1 - s) ^ 5)
    (B := fun _ ↦ (1 - u) ^ 6 * (35 * u ^ 2 + 18 * u + 3)) (B' := fun _ ↦ 0)
    (by fun_prop) (fun s _ ↦ (hd s).hasDerivWithinAt) le_rfl
    continuousOn_const (fun s _ ↦ (hasDerivAt_const s _).hasDerivWithinAt)
    (fun s hs ↦ ?_) ⟨huv, le_rfl⟩
  have hs0 : 0 ≤ s := hu.trans hs.1
  have h1s : 0 ≤ 1 - s := sub_nonneg.mpr (hs.2.le.trans hv)
  have hpos : 0 ≤ 56 * s * (5 * s + 1) * (1 - s) ^ 5 := by positivity
  linarith

/-- Monotonicity of `wendlandW4 eps` on $[0, \infty)$ for $\varepsilon \ge 0$. -/
theorem wendlandW4_antitoneOn {eps : ℝ} (heps : 0 ≤ eps) :
    AntitoneOn (wendlandW4 eps) (Set.Ici 0) := by
  intro r₁ hr₁ r₂ hr₂ hle
  have hr₁0 : 0 ≤ r₁ := hr₁
  have hr₂0 : 0 ≤ r₂ := hr₂
  rcases le_or_gt 1 (eps * r₂) with hge | hlt
  · rw [wendlandW4_of_one_le hge]
    exact wendlandW4_nonneg heps hr₁0
  · have hu₁0 : 0 ≤ eps * r₁ := mul_nonneg heps hr₁0
    have hu₁₂ : eps * r₁ ≤ eps * r₂ := mul_le_mul_of_nonneg_left hle heps
    have hu₁1 : eps * r₁ ≤ 1 := hu₁₂.trans hlt.le
    rw [wendlandW4_def, wendlandW4_def,
      max_eq_left (sub_nonneg.mpr hu₁1), max_eq_left (sub_nonneg.mpr hlt.le)]
    simpa only [mul_assoc] using wendlandW4_unit_anti hu₁0 hu₁₂ hlt.le

/-- Comparison of `wendlandW2` with Wendland's canonical radial profile `Wendland.wendlandPhi31`:
$\omega_{\mathrm{W2}}(r) = 20\,\phi_{3,1}(\varepsilon r)$. -/
theorem wendlandW2_eq_wendlandPhi31 (eps r : ℝ) :
    wendlandW2 eps r = 20 * Wendland.wendlandPhi31 (eps * r) := by
  rw [wendlandW2_def, Wendland.wendlandPhi31_eq]
  ring

private lemma contDiff_posPart_natPow {k m : ℕ} (hm : 1 ≤ m) (hkm : k ≤ m - 1) :
    ContDiff ℝ k (fun t : ℝ ↦ max t 0 ^ m) := by
  have hpos : (0 : ℝ) < m := by exact_mod_cast hm
  have hle : (k : WithTop ℕ∞) ≤ (Shepard.regularityOrder (m : ℝ) : ℕ) := by
    rw [Shepard.regularityOrder_natCast]
    exact_mod_cast hkm
  have hcd : ContDiff ℝ k (fun t : ℝ ↦ (max t 0) ^ (m : ℝ)) :=
    (Shepard.contDiff_posPart_rpow hpos).of_le hle
  simpa only [Real.rpow_natCast] using hcd

private lemma contDiff_norm_natPow_of_lt {n k m : ℕ} (hkm : k < m) :
    ContDiff ℝ k (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖ ^ m) := by
  have hcd := Shepard.contDiff_norm_rpow (s := n) (μ := (m : ℝ)) (k := k)
    (by exact_mod_cast hkm)
  simpa only [Real.rpow_natCast] using hcd

private lemma contDiff_norm_natPow_even {n k p : ℕ} :
    ContDiff ℝ k (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖ ^ (2 * p)) := by
  have hcd : ContDiff ℝ k (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖ ^ ((2 * p : ℕ) : ℝ)) :=
    (Shepard.contDiff_norm_rpow_even (s := n) (p := p)).of_le (WithTop.coe_le_coe.mpr le_top)
  simpa only [Real.rpow_natCast] using hcd

/-- Global $C^2(\mathbb{R}^n)$ regularity of the radial Wendland function
$x \mapsto \omega_{\mathrm{W2}}(\|x\|)$ for $\varepsilon > 0$. -/
theorem contDiff_wendlandW2_norm {n : ℕ} {eps : ℝ} (heps : 0 < eps) :
    ContDiff ℝ 2 (fun x : EuclideanSpace ℝ (Fin n) ↦ wendlandW2 eps ‖x‖) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  rcases eq_or_ne x 0 with rfl | hx
  · let P₂ : EuclideanSpace ℝ (Fin n) → ℝ := fun z ↦
      1 - 10 * eps ^ 2 * ‖z‖ ^ 2 + 20 * eps ^ 3 * ‖z‖ ^ 3 -
        15 * eps ^ 4 * ‖z‖ ^ 4 + 4 * eps ^ 5 * ‖z‖ ^ 5
    have hP₂ : ContDiff ℝ 2 P₂ := by
      refine ((((contDiff_const.sub (contDiff_const.mul
        (contDiff_norm_natPow_even (p := 1)))).add
        (contDiff_const.mul (contDiff_norm_natPow_of_lt (by omega : 2 < 3)))).sub
        (contDiff_const.mul (contDiff_norm_natPow_even (p := 2)))).add
        (contDiff_const.mul (contDiff_norm_natPow_of_lt (by omega : 2 < 5))))
    refine hP₂.contDiffAt.congr_of_eventuallyEq ?_
    filter_upwards [Metric.ball_mem_nhds (0 : EuclideanSpace ℝ (Fin n)) (one_div_pos.mpr heps)]
      with z hz
    rw [mem_ball_zero_iff] at hz
    have hlt : eps * ‖z‖ < 1 := (lt_div_iff₀' heps).mp hz
    rw [wendlandW2_def, max_eq_left (sub_nonneg.mpr hlt.le)]
    dsimp [P₂]
    ring
  · have hnorm : ContDiffAt ℝ 2 (fun z : EuclideanSpace ℝ (Fin n) ↦ ‖z‖) x :=
      (contDiffAt_id.norm ℝ hx).of_le le_top
    have hposPart : ContDiff ℝ 2 (fun t : ℝ ↦ max t 0 ^ 4) :=
      contDiff_posPart_natPow (by omega : 1 ≤ 4) (by omega : 2 ≤ 4 - 1)
    have hfirst : ContDiffAt ℝ 2
        (fun z : EuclideanSpace ℝ (Fin n) ↦ max (1 - eps * ‖z‖) 0 ^ 4) x :=
      hposPart.contDiffAt.comp x (contDiffAt_const.sub (contDiffAt_const.mul hnorm))
    have hsecond : ContDiffAt ℝ 2
        (fun z : EuclideanSpace ℝ (Fin n) ↦ 4 * eps * ‖z‖ + 1) x := by
      have hmul : ContDiffAt ℝ 2 (fun z : EuclideanSpace ℝ (Fin n) ↦ (4 * eps) * ‖z‖ + 1) x :=
        (contDiffAt_const.mul hnorm).add contDiffAt_const
      simpa only [mul_assoc] using hmul
    simpa only [wendlandW2_def] using hfirst.mul hsecond

/-- Global $C^4(\mathbb{R}^n)$ regularity of the radial Wendland function
$x \mapsto \omega_{\mathrm{W4}}(\|x\|)$ for $\varepsilon > 0$. -/
theorem contDiff_wendlandW4_norm {n : ℕ} {eps : ℝ} (heps : 0 < eps) :
    ContDiff ℝ 4 (fun x : EuclideanSpace ℝ (Fin n) ↦ wendlandW4 eps ‖x‖) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  rcases eq_or_ne x 0 with rfl | hx
  · let P₄ : EuclideanSpace ℝ (Fin n) → ℝ := fun z ↦
      3 - 28 * eps ^ 2 * ‖z‖ ^ 2 + 210 * eps ^ 4 * ‖z‖ ^ 4 -
        448 * eps ^ 5 * ‖z‖ ^ 5 + 420 * eps ^ 6 * ‖z‖ ^ 6 -
        192 * eps ^ 7 * ‖z‖ ^ 7 + 35 * eps ^ 8 * ‖z‖ ^ 8
    have hP₄ : ContDiff ℝ 4 P₄ := by
      refine ((((((contDiff_const.sub (contDiff_const.mul
        (contDiff_norm_natPow_even (p := 1)))).add
        (contDiff_const.mul (contDiff_norm_natPow_even (p := 2)))).sub
        (contDiff_const.mul (contDiff_norm_natPow_of_lt (by omega : 4 < 5)))).add
        (contDiff_const.mul (contDiff_norm_natPow_even (p := 3)))).sub
        (contDiff_const.mul (contDiff_norm_natPow_of_lt (by omega : 4 < 7)))).add
        (contDiff_const.mul (contDiff_norm_natPow_even (p := 4))))
    refine hP₄.contDiffAt.congr_of_eventuallyEq ?_
    filter_upwards [Metric.ball_mem_nhds (0 : EuclideanSpace ℝ (Fin n)) (one_div_pos.mpr heps)]
      with z hz
    rw [mem_ball_zero_iff] at hz
    have hlt : eps * ‖z‖ < 1 := (lt_div_iff₀' heps).mp hz
    rw [wendlandW4_def, max_eq_left (sub_nonneg.mpr hlt.le)]
    dsimp [P₄]
    ring
  · have hnorm : ContDiffAt ℝ 4 (fun z : EuclideanSpace ℝ (Fin n) ↦ ‖z‖) x :=
      (contDiffAt_id.norm ℝ hx).of_le le_top
    have hposPart : ContDiff ℝ 4 (fun t : ℝ ↦ max t 0 ^ 6) :=
      contDiff_posPart_natPow (by omega : 1 ≤ 6) (by omega : 4 ≤ 6 - 1)
    have hfirst : ContDiffAt ℝ 4
        (fun z : EuclideanSpace ℝ (Fin n) ↦ max (1 - eps * ‖z‖) 0 ^ 6) x :=
      hposPart.contDiffAt.comp x (contDiffAt_const.sub (contDiffAt_const.mul hnorm))
    have hsecond : ContDiffAt ℝ 4
        (fun z : EuclideanSpace ℝ (Fin n) ↦ 35 * (eps * ‖z‖) ^ 2 + 18 * eps * ‖z‖ + 3) x := by
      have hterm1 : ContDiffAt ℝ 4
          (fun z : EuclideanSpace ℝ (Fin n) ↦ 35 * (eps * ‖z‖) ^ 2) x :=
        contDiffAt_const.mul ((contDiffAt_const.mul hnorm).pow 2)
      have hterm2 : ContDiffAt ℝ 4 (fun z : EuclideanSpace ℝ (Fin n) ↦ (18 * eps) * ‖z‖) x :=
        contDiffAt_const.mul hnorm
      simpa only [mul_assoc] using (hterm1.add hterm2).add contDiffAt_const
    simpa only [wendlandW4_def] using hfirst.mul hsecond

end Papers.arxiv_2412_02286
