module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Armen Bagdasaryan, Antonios Kalampakas,
   Mansoor Saburov, "The Price of Cognition and Replicator Equations in Parallel Neural
   Networks", arXiv:2406.06726 (v1), https://arxiv.org/abs/2406.06726. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Sign
public import Papers.arxiv_2406_06726.Defs

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Lyapunov Functions and Asymptotic Stability of Replicator Dynamics

Calculus bounds for the marginal cumulative damage $\frac{d}{dz}(z\ell(z))$, simplex and face
invariance of the discrete-time replicator operator $\mathcal{R}$, decreasing Lyapunov ratio-gap
functions, convergence of orbits to face equilibrium distributions
$\mathbf{p}_{\mathrm{supp}(\mathbf{x})}$, and $\ell^1$-distance ratio bounds for Bagdasaryan,
Kalampakas, and Saburov, *The Price of Cognition and Replicator Equations in Parallel Neural
Networks* (`arXiv:2406.06726v1`).

## Main declarations

- `damage_nonneg_of_mem_Icc`, `damage_pos_of_mem_Ioc`, `derivWithin_damage_nonneg`,
  `continuousOn_derivWithin_productDamage`, `continuousOn_derivProductDamage`,
  `maxMarginalDamage_pos`, `slope_productDamage_mem_Icc`, `damage_le_maxMarginalDamage`:
  positivity, monotonicity, and mean-value slope bounds on $[0, \bar{p}]$ for $\ell(z)$ and
  $\mu = \max_{z \in [0, \bar{p}]} \frac{d}{dz}(z\ell(z))$.
- `replicatorStep_mem_simplexSet`, `replicatorOrbit_mem_simplexSet`,
  `supportFinset_replicatorStep`, `supportFinset_replicatorOrbit`,
  `replicatorStep_mem_simplexInterior`, `replicatorOrbit_mem_simplexInterior`,
  `replicatorStep_continuousOn`: forward invariance of $\mathbb{S}^{m-1}$, coordinate supports,
  and $\mathrm{int}\mathbb{S}^{m-1}$, together with continuity of $\mathcal{R}$ on
  $\mathbb{S}^{m-1}$.
- `ratio_sub_replicatorStep_eq`, `sign_ratio_sub_replicatorStep`,
  `maxRatio_eq_iff_replicatorStep`, `minRatio_eq_iff_replicatorStep`,
  `lyapunovRatioDiff_replicatorStep_le`, `lyapunovRatioDiff_antitone`,
  `faceLyapunovRatioDiff_replicatorStep_le`, `faceLyapunovRatioDiff_antitone`: order preservation
  of concentration ratios and decreasing Lyapunov ratio gaps on $\mathrm{int}\mathbb{S}^{m-1}$ and
  simplex faces (Proposition 3).
- `replicatorOrbit_tendsto_simplexInterior`, `replicatorOrbit_tendsto_faceDistribution`:
  convergence of every replicator trajectory starting at $\mathbf{x} \in \mathbb{S}^{m-1}$ to the
  face equilibrium $\mathbf{p}_{\mathrm{supp}(\mathbf{x})}$ (Proposition 5).
- `min_ratio_lt_one_lt_max_ratio`, `l1Dist_sandwich`: strict separation of extremal ratios from
  $1$ and two-sided $\ell^1$-distance bounds (Proposition 6).

## Source correspondence

- Section 3 (`REdefinedbyRM`, lines 336–352): `damage_nonneg_of_mem_Icc`,
  `damage_pos_of_mem_Ioc`, `derivWithin_damage_nonneg`, `continuousOn_derivWithin_productDamage`,
  `continuousOn_derivProductDamage`, `maxMarginalDamage_pos`, `slope_productDamage_mem_Icc`,
  `damage_le_maxMarginalDamage`, `replicatorStep_mem_simplexSet`,
  `replicatorOrbit_mem_simplexSet`, `supportFinset_replicatorStep`,
  `supportFinset_replicatorOrbit`, `replicatorStep_mem_simplexInterior`,
  `replicatorOrbit_mem_simplexInterior`, `replicatorStep_continuousOn`.
- Subsection 3.1 (`Lyapunovfunctionnegative`, Proposition 3, lines 376–421):
  `ratio_sub_replicatorStep_eq`, `sign_ratio_sub_replicatorStep`,
  `maxRatio_eq_iff_replicatorStep`, `minRatio_eq_iff_replicatorStep`,
  `lyapunovRatioDiff_replicatorStep_le`, `lyapunovRatioDiff_antitone`,
  `faceLyapunovRatioDiff_replicatorStep_le`, `faceLyapunovRatioDiff_antitone`.
- Subsection 3.2 (`Dynamicsfornegative`, Proposition 5, lines 432–483):
  `replicatorOrbit_tendsto_simplexInterior`, `replicatorOrbit_tendsto_faceDistribution`.
- Subsection 3.2 (`simplefact`, Proposition 6, lines 487–531):
  `min_ratio_lt_one_lt_max_ratio`, `l1Dist_sandwich`.

## Formalization Notes

- In `arXiv:2406.06726v1`, Subsection 3.1, line 392, the non-degeneracy guard for the ratio-gap
  identity is written $x_t = x_k$ / $x_t \neq x_k$ rather than $x_t/p_t = x_k/p_k$ /
  $x_t/p_t \neq x_k/p_k$; the formalization uses the exact ratio condition $x_t/p_t \neq x_k/p_k$.
- In `arXiv:2406.06726v1`, Subsection 3.2, lines 446 and 450, the display formulas omit the
  reference weights $p_{t_0}, p_k$ (writing $y_{t_0} - y_k$ and
  $\frac{1}{m}(1 + \sum_{k=1}^m \mathcal{M}_{\mathbf{p}:k}(\mathbf{y}))$); using
  $\sum_{k=1}^m p_k = 1$, the exact reconstruction identity is
  $y_{t_0} = p_{t_0}(1 + \sum_{k=1}^m p_k \mathcal{M}_{\mathbf{p}:k}(\mathbf{y}))$.
-/

public section

namespace Papers.arxiv_2406_06726

open scoped BigOperators
open Filter Topology

/-! ### Calculus Bounds for Marginal Cumulative Damage -/

/-- Nonnegativity of a synaptic damage function $\ell$ on $[0, \bar{p}]$. -/
theorem damage_nonneg_of_mem_Icc {m : ℕ} [NeZero m] {p : Fin m → ℝ} {ℓ : ℝ → ℝ}
    (hp : p ∈ simplexInterior m) (hℓ : IsSynapticDamageFnOn (Set.Icc 0 (maxInvWeight p)) ℓ)
    {z : ℝ} (hz : z ∈ Set.Icc 0 (maxInvWeight p)) :
    0 ≤ ℓ z := by
  obtain ⟨_, hmono, _, hzero⟩ := isSynapticDamageFnOn_iff.mp hℓ
  have h0 : (0 : ℝ) ∈ Set.Icc 0 (maxInvWeight p) :=
    Set.left_mem_Icc.mpr (maxInvWeight_pos hp).le
  have hle := hmono.monotoneOn h0 hz hz.1
  linarith

/-- Strict positivity of a synaptic damage function $\ell$ on $(0, \bar{p}]$. -/
theorem damage_pos_of_mem_Ioc {m : ℕ} [NeZero m] {p : Fin m → ℝ} {ℓ : ℝ → ℝ}
    (hp : p ∈ simplexInterior m) (hℓ : IsSynapticDamageFnOn (Set.Icc 0 (maxInvWeight p)) ℓ)
    {z : ℝ} (hz : z ∈ Set.Ioc 0 (maxInvWeight p)) :
    0 < ℓ z := by
  obtain ⟨_, hmono, _, hzero⟩ := isSynapticDamageFnOn_iff.mp hℓ
  have h0 : (0 : ℝ) ∈ Set.Icc 0 (maxInvWeight p) :=
    Set.left_mem_Icc.mpr (maxInvWeight_pos hp).le
  have hlt := hmono h0 ⟨hz.1.le, hz.2⟩ hz.1
  linarith

/-- Nonnegativity of the within-interval derivative $\ell'_{|[0,\bar{p}]}(z)$ on $[0, \bar{p}]$. -/
theorem derivWithin_damage_nonneg {m : ℕ} [NeZero m] {p : Fin m → ℝ} {ℓ : ℝ → ℝ}
    (hp : p ∈ simplexInterior m) (hℓ : IsSynapticDamageFnOn (Set.Icc 0 (maxInvWeight p)) ℓ)
    {z : ℝ} (hz : z ∈ Set.Icc 0 (maxInvWeight p)) :
    0 ≤ derivWithin ℓ (Set.Icc 0 (maxInvWeight p)) z := by
  obtain ⟨hconv, _, hcd, hzero⟩ := isSynapticDamageFnOn_iff.mp hℓ
  have hb : 0 < maxInvWeight p := maxInvWeight_pos hp
  have hdiff : DifferentiableOn ℝ ℓ (Set.Icc 0 (maxInvWeight p)) :=
    hcd.differentiableOn one_ne_zero
  have hpos_Ioc : ∀ y ∈ Set.Ioc 0 (maxInvWeight p),
      0 ≤ derivWithin ℓ (Set.Icc 0 (maxInvWeight p)) y := by
    intro y hy
    have h0 : (0 : ℝ) ∈ Set.Icc 0 (maxInvWeight p) := Set.left_mem_Icc.mpr hb.le
    have hy' : y ∈ Set.Icc 0 (maxInvWeight p) := ⟨hy.1.le, hy.2⟩
    have hslope : 0 ≤ slope ℓ 0 y := by
      rw [slope_def_field, hzero, sub_zero, sub_zero]
      exact div_nonneg (damage_nonneg_of_mem_Icc hp hℓ hy') hy.1.le
    exact hslope.trans (hconv.slope_le_derivWithin h0 hy' hy.1 (hdiff y hy'))
  rcases eq_or_lt_of_le hz.1 with rfl | h0z
  · have hcont : ContinuousWithinAt (derivWithin ℓ (Set.Icc 0 (maxInvWeight p)))
        (Set.Ioc 0 (maxInvWeight p)) 0 :=
      ((hcd.continuousOn_derivWithin (uniqueDiffOn_Icc hb) le_rfl) 0 hz).mono
        Set.Ioc_subset_Icc_self
    set u : ℕ → ℝ := fun n ↦ maxInvWeight p / ((n : ℝ) + 2)
    have hu_mem : ∀ n, u n ∈ Set.Ioc 0 (maxInvWeight p) := by
      intro n
      have hden : (1 : ℝ) ≤ (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      exact ⟨div_pos hb (by linarith), div_le_self hb.le hden⟩
    have hu_tendsto : Tendsto u atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hu_within : Tendsto u atTop (nhdsWithin 0 (Set.Ioc 0 (maxInvWeight p))) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within u hu_tendsto
        (Eventually.of_forall hu_mem)
    exact ge_of_tendsto' (hcont.tendsto.comp hu_within) fun n ↦ hpos_Ioc (u n) (hu_mem n)
  · exact hpos_Ioc z ⟨h0z, hz.2⟩

private lemma contDiffOn_productDamage {m : ℕ} [NeZero m] {p : Fin m → ℝ} {ℓ : ℝ → ℝ}
    (hℓ : IsSynapticDamageFnOn (Set.Icc 0 (maxInvWeight p)) ℓ) :
    ContDiffOn ℝ 1 (fun t ↦ t * ℓ t) (Set.Icc 0 (maxInvWeight p)) :=
  fun z hz ↦ (contDiff_id.contDiffOn (n := 1) z hz).mul
    ((isSynapticDamageFnOn_iff.mp hℓ).2.2.1 z hz)

/-- Continuity of the within-interval derivative $\frac{d}{dz}(z\ell(z))$ on $[0, \bar{p}]$. -/
theorem continuousOn_derivWithin_productDamage {m : ℕ} [NeZero m] {p : Fin m → ℝ} {ℓ : ℝ → ℝ}
    (hp : p ∈ simplexInterior m) (hℓ : IsSynapticDamageFnOn (Set.Icc 0 (maxInvWeight p)) ℓ) :
    ContinuousOn (derivWithin (fun t ↦ t * ℓ t) (Set.Icc 0 (maxInvWeight p)))
      (Set.Icc 0 (maxInvWeight p)) :=
  (contDiffOn_productDamage hℓ).continuousOn_derivWithin (uniqueDiffOn_Icc (maxInvWeight_pos hp))
    le_rfl

private lemma deriv_productDamage_eq_derivWithin_Ioo {m : ℕ} [NeZero m] {p : Fin m → ℝ}
    {ℓ : ℝ → ℝ} {z : ℝ} (hz : z ∈ Set.Ioo 0 (maxInvWeight p)) :
    derivProductDamage ℓ z = derivWithin (fun t ↦ t * ℓ t) (Set.Icc 0 (maxInvWeight p)) z := by
  rw [derivProductDamage_def]
  symm
  exact derivWithin_of_mem_nhds (Filter.mem_of_superset (Ioo_mem_nhds hz.1 hz.2)
    Set.Ioo_subset_Icc_self)

/-- Continuity of `derivProductDamage ℓ` on the open interval $(0, \bar{p})$. -/
theorem continuousOn_derivProductDamage {m : ℕ} [NeZero m] {p : Fin m → ℝ} {ℓ : ℝ → ℝ}
    (hp : p ∈ simplexInterior m) (hℓ : IsSynapticDamageFnOn (Set.Icc 0 (maxInvWeight p)) ℓ) :
    ContinuousOn (derivProductDamage ℓ) (Set.Ioo 0 (maxInvWeight p)) := by
  refine ((continuousOn_derivWithin_productDamage hp hℓ).mono Set.Ioo_subset_Icc_self).congr ?_
  intro z hz
  exact deriv_productDamage_eq_derivWithin_Ioo hz

private lemma derivWithin_productDamage_eq {m : ℕ} [NeZero m] {p : Fin m → ℝ} {ℓ : ℝ → ℝ}
    (hp : p ∈ simplexInterior m) (hℓ : IsSynapticDamageFnOn (Set.Icc 0 (maxInvWeight p)) ℓ)
    {z : ℝ} (hz : z ∈ Set.Icc 0 (maxInvWeight p)) :
    derivWithin (fun t ↦ t * ℓ t) (Set.Icc 0 (maxInvWeight p)) z =
      ℓ z + z * derivWithin ℓ (Set.Icc 0 (maxInvWeight p)) z := by
  have hb : 0 < maxInvWeight p := maxInvWeight_pos hp
  have hdiff : DifferentiableWithinAt ℝ ℓ (Set.Icc 0 (maxInvWeight p)) z :=
    ((isSynapticDamageFnOn_iff.mp hℓ).2.2.1.differentiableOn one_ne_zero) z hz
  have h1 : HasDerivWithinAt (fun t : ℝ ↦ t) 1 (Set.Icc 0 (maxInvWeight p)) z :=
    hasDerivWithinAt_id z _
  have h2 : HasDerivWithinAt ℓ (derivWithin ℓ (Set.Icc 0 (maxInvWeight p)) z)
      (Set.Icc 0 (maxInvWeight p)) z :=
    hdiff.hasDerivWithinAt
  have hmul : HasDerivWithinAt (fun t ↦ t * ℓ t)
      (ℓ z + z * derivWithin ℓ (Set.Icc 0 (maxInvWeight p)) z)
      (Set.Icc 0 (maxInvWeight p)) z := by
    simpa [one_mul, add_comm] using h1.fun_mul h2
  exact hmul.derivWithin (uniqueDiffOn_Icc hb z hz)

private lemma derivProductDamage_eq_or_zero {m : ℕ} [NeZero m] {p : Fin m → ℝ} {ℓ : ℝ → ℝ}
    (hp : p ∈ simplexInterior m) {z : ℝ} (hz : z ∈ Set.Icc 0 (maxInvWeight p)) :
    derivProductDamage ℓ z =
        derivWithin (fun t ↦ t * ℓ t) (Set.Icc 0 (maxInvWeight p)) z ∨
      derivProductDamage ℓ z = 0 := by
  rw [derivProductDamage_def]
  by_cases hd : DifferentiableAt ℝ (fun t ↦ t * ℓ t) z
  · left
    exact (hd.hasDerivAt.hasDerivWithinAt.derivWithin
      (uniqueDiffOn_Icc (maxInvWeight_pos hp) z hz)).symm
  · right
    exact deriv_zero_of_not_differentiableAt hd

/-- Nonnegativity of `derivProductDamage ℓ` at every point of $[0, \bar{p}]$. -/
theorem derivProductDamage_nonneg_of_mem_Icc {m : ℕ} [NeZero m] {p : Fin m → ℝ} {ℓ : ℝ → ℝ}
    (hp : p ∈ simplexInterior m) (hℓ : IsSynapticDamageFnOn (Set.Icc 0 (maxInvWeight p)) ℓ)
    {z : ℝ} (hz : z ∈ Set.Icc 0 (maxInvWeight p)) :
    0 ≤ derivProductDamage ℓ z := by
  rcases derivProductDamage_eq_or_zero hp hz with heq | hzero
  · rw [heq, derivWithin_productDamage_eq hp hℓ hz]
    exact add_nonneg (damage_nonneg_of_mem_Icc hp hℓ hz)
      (mul_nonneg hz.1 (derivWithin_damage_nonneg hp hℓ hz))
  · simp [hzero]

/-- The image of $[0, \bar{p}]$ under `derivProductDamage ℓ` is bounded above. -/
theorem bddAbove_derivProductDamage_image {m : ℕ} [NeZero m] {p : Fin m → ℝ} {ℓ : ℝ → ℝ}
    (hp : p ∈ simplexInterior m) (hℓ : IsSynapticDamageFnOn (Set.Icc 0 (maxInvWeight p)) ℓ) :
    BddAbove (derivProductDamage ℓ '' Set.Icc 0 (maxInvWeight p)) := by
  obtain ⟨M, hM⟩ := isCompact_Icc.bddAbove_image (continuousOn_derivWithin_productDamage hp hℓ)
  refine ⟨max 0 M, ?_⟩
  rintro _ ⟨z, hz, rfl⟩
  rcases derivProductDamage_eq_or_zero hp hz with heq | hzero
  · exact le_trans (heq ▸ hM (Set.mem_image_of_mem _ hz)) (le_max_right 0 M)
  · rw [hzero]
    exact le_max_left 0 M

/-- Strict positivity of the maximum marginal damage $\mu > 0$. -/
theorem maxMarginalDamage_pos {m : ℕ} [NeZero m] {p : Fin m → ℝ} {ℓ : ℝ → ℝ}
    (hp : p ∈ simplexInterior m) (hℓ : IsSynapticDamageFnOn (Set.Icc 0 (maxInvWeight p)) ℓ) :
    0 < maxMarginalDamage ℓ p := by
  have hb : 0 < maxInvWeight p := maxInvWeight_pos hp
  have hcont : ContinuousOn (fun t ↦ t * ℓ t) (Set.Icc 0 (maxInvWeight p)) :=
    (contDiffOn_productDamage hℓ).continuousOn
  have hdiff : DifferentiableOn ℝ (fun t ↦ t * ℓ t) (Set.Ioo 0 (maxInvWeight p)) :=
    ((contDiffOn_productDamage hℓ).differentiableOn one_ne_zero).mono Set.Ioo_subset_Icc_self
  obtain ⟨c, hc, hderiv⟩ := exists_deriv_eq_slope (fun t ↦ t * ℓ t) hb hcont hdiff
  have hzero : ℓ 0 = 0 := (isSynapticDamageFnOn_iff.mp hℓ).2.2.2
  have hval : derivProductDamage ℓ c = ℓ (maxInvWeight p) := by
    rw [derivProductDamage_def, hderiv, hzero, mul_zero, sub_zero, sub_zero,
      mul_div_cancel_left₀ _ hb.ne']
  have hpos : 0 < ℓ (maxInvWeight p) :=
    damage_pos_of_mem_Ioc hp hℓ ⟨hb, le_rfl⟩
  rw [maxMarginalDamage_def]
  refine lt_of_lt_of_le (hval ▸ hpos) ?_
  exact le_csSup (bddAbove_derivProductDamage_image hp hℓ)
    (Set.mem_image_of_mem _ (Set.Ioo_subset_Icc_self hc))

/-- Mean-value slope bound: for distinct $z_1, z_2 \in [0, \bar{p}]$, the difference quotient of
$z \mapsto z\ell(z)$ lies in $[0, \mu]$. -/
theorem slope_productDamage_mem_Icc {m : ℕ} [NeZero m] {p : Fin m → ℝ} {ℓ : ℝ → ℝ}
    (hp : p ∈ simplexInterior m) (hℓ : IsSynapticDamageFnOn (Set.Icc 0 (maxInvWeight p)) ℓ)
    {z₁ z₂ : ℝ} (hz₁ : z₁ ∈ Set.Icc 0 (maxInvWeight p))
    (hz₂ : z₂ ∈ Set.Icc 0 (maxInvWeight p)) (hne : z₁ ≠ z₂) :
    (z₁ * ℓ z₁ - z₂ * ℓ z₂) / (z₁ - z₂) ∈ Set.Icc 0 (maxMarginalDamage ℓ p) := by
  suffices hlt : ∀ {a b : ℝ}, a ∈ Set.Icc 0 (maxInvWeight p) →
      b ∈ Set.Icc 0 (maxInvWeight p) → a < b →
      (b * ℓ b - a * ℓ a) / (b - a) ∈ Set.Icc 0 (maxMarginalDamage ℓ p) by
    rcases lt_or_gt_of_ne hne with h12 | h21
    · have heq : (z₁ * ℓ z₁ - z₂ * ℓ z₂) / (z₁ - z₂) =
          (z₂ * ℓ z₂ - z₁ * ℓ z₁) / (z₂ - z₁) := by
        rw [← neg_sub (z₂ * ℓ z₂), ← neg_sub z₂ z₁, neg_div_neg_eq]
      rw [heq]
      exact hlt hz₁ hz₂ h12
    · exact hlt hz₂ hz₁ h21
  intro a b ha hb hab
  have hsub : Set.Icc a b ⊆ Set.Icc 0 (maxInvWeight p) := Set.Icc_subset_Icc ha.1 hb.2
  have hcont : ContinuousOn (fun t ↦ t * ℓ t) (Set.Icc a b) :=
    (contDiffOn_productDamage hℓ).continuousOn.mono hsub
  have hdiff : DifferentiableOn ℝ (fun t ↦ t * ℓ t) (Set.Ioo a b) :=
    ((contDiffOn_productDamage hℓ).differentiableOn one_ne_zero).mono
      (Set.Ioo_subset_Icc_self.trans hsub)
  obtain ⟨c, hc, hderiv⟩ := exists_deriv_eq_slope (fun t ↦ t * ℓ t) hab hcont hdiff
  have hc_mem : c ∈ Set.Icc 0 (maxInvWeight p) := hsub (Set.Ioo_subset_Icc_self hc)
  rw [← hderiv, ← derivProductDamage_def]
  refine ⟨derivProductDamage_nonneg_of_mem_Icc hp hℓ hc_mem, ?_⟩
  rw [maxMarginalDamage_def]
  exact le_csSup (bddAbove_derivProductDamage_image hp hℓ) (Set.mem_image_of_mem _ hc_mem)

/-- Pointwise bound $\ell(z) \le \mu$ on $[0, \bar{p}]$. -/
theorem damage_le_maxMarginalDamage {m : ℕ} [NeZero m] {p : Fin m → ℝ} {ℓ : ℝ → ℝ}
    (hp : p ∈ simplexInterior m) (hℓ : IsSynapticDamageFnOn (Set.Icc 0 (maxInvWeight p)) ℓ)
    {z : ℝ} (hz : z ∈ Set.Icc 0 (maxInvWeight p)) :
    ℓ z ≤ maxMarginalDamage ℓ p := by
  rcases eq_or_lt_of_le hz.1 with rfl | h0z
  · rw [(isSynapticDamageFnOn_iff.mp hℓ).2.2.2]
    exact (maxMarginalDamage_pos hp hℓ).le
  · have h0 : (0 : ℝ) ∈ Set.Icc 0 (maxInvWeight p) :=
      Set.left_mem_Icc.mpr (maxInvWeight_pos hp).le
    have hmem := slope_productDamage_mem_Icc hp hℓ hz h0 h0z.ne'
    have hzero : ℓ 0 = 0 := (isSynapticDamageFnOn_iff.mp hℓ).2.2.2
    have hquot : (z * ℓ z - 0 * ℓ 0) / (z - 0) = ℓ z := by
      rw [hzero, mul_zero, sub_zero, sub_zero, mul_div_cancel_left₀ _ h0z.ne']
    exact hquot ▸ hmem.2

/-! ### Simplex, Support, and Interior Invariance of $\mathcal{R}$ -/

private lemma one_add_eps_mul_maxMarginalDamage_pos {m : ℕ} [NeZero m] {p : Fin m → ℝ}
    {ℓ : ℝ → ℝ} {ε : ℝ} (hp : p ∈ simplexInterior m)
    (hℓ : IsSynapticDamageFnOn (Set.Icc 0 (maxInvWeight p)) ℓ)
    (hε_mu : -(maxMarginalDamage ℓ p)⁻¹ < ε) :
    0 < 1 + ε * maxMarginalDamage ℓ p := by
  have hmu : 0 < maxMarginalDamage ℓ p := maxMarginalDamage_pos hp hℓ
  have hmul : -1 < ε * maxMarginalDamage ℓ p := by
    have h := mul_lt_mul_of_pos_right hε_mu hmu
    rwa [neg_mul, inv_mul_cancel₀ hmu.ne'] at h
  linarith

private lemma step_factor_pos {m : ℕ} [NeZero m] {p x : Fin m → ℝ} {ℓ : ℝ → ℝ} {ε : ℝ}
    (hp : p ∈ simplexInterior m) (hℓ : IsSynapticDamageFnOn (Set.Icc 0 (maxInvWeight p)) ℓ)
    (hε_neg : ε < 0) (hε_mu : -(maxMarginalDamage ℓ p)⁻¹ < ε) (hx : x ∈ simplexSet m)
    (k : Fin m) :
    0 < 1 + ε * (ℓ (x k / p k) - ∑ i, x i * ℓ (x i / p i)) := by
  have hx0 : ∀ i, 0 ≤ x i := (mem_simplexSet_iff.mp hx).1
  have hsum_nonneg : 0 ≤ ∑ i, x i * ℓ (x i / p i) :=
    Finset.sum_nonneg fun i _ ↦
      mul_nonneg (hx0 i) (damage_nonneg_of_mem_Icc hp hℓ (div_weight_mem_Icc hp hx i))
  have hk_le : ℓ (x k / p k) ≤ maxMarginalDamage ℓ p :=
    damage_le_maxMarginalDamage hp hℓ (div_weight_mem_Icc hp hx k)
  have hdiff_le : ℓ (x k / p k) - ∑ i, x i * ℓ (x i / p i) ≤ maxMarginalDamage ℓ p := by
    linarith
  have hmul_le : ε * maxMarginalDamage ℓ p ≤
      ε * (ℓ (x k / p k) - ∑ i, x i * ℓ (x i / p i)) :=
    mul_le_mul_of_nonpos_left hdiff_le hε_neg.le
  linarith [one_add_eps_mul_maxMarginalDamage_pos hp hℓ hε_mu]

/-- Forward invariance of the standard simplex $\mathbb{S}^{m-1}$ under $\mathcal{R}$. -/
theorem replicatorStep_mem_simplexSet {m : ℕ} [NeZero m] {p x : Fin m → ℝ} {ℓ : ℝ → ℝ} {ε : ℝ}
    (hp : p ∈ simplexInterior m) (hℓ : IsSynapticDamageFnOn (Set.Icc 0 (maxInvWeight p)) ℓ)
    (hε_neg : ε < 0) (hε_mu : -(maxMarginalDamage ℓ p)⁻¹ < ε) (hx : x ∈ simplexSet m) :
    replicatorStep ℓ p ε x ∈ simplexSet m := by
  rw [mem_simplexSet_iff]
  obtain ⟨hx0, hxsum⟩ := mem_simplexSet_iff.mp hx
  refine ⟨fun k ↦ ?_, ?_⟩
  · rw [replicatorStep_apply]
    exact mul_nonneg (hx0 k) (step_factor_pos hp hℓ hε_neg hε_mu hx k).le
  · simp only [replicatorStep_apply, mul_add, mul_one, Finset.sum_add_distrib, hxsum]
    have hcancel :
        ∑ k, x k * (ε * (ℓ (x k / p k) - ∑ i, x i * ℓ (x i / p i))) = 0 := by
      have hfactor : ∀ k, x k * (ε * (ℓ (x k / p k) - ∑ i, x i * ℓ (x i / p i))) =
          ε * (x k * ℓ (x k / p k) - x k * ∑ i, x i * ℓ (x i / p i)) := fun k ↦ by ring
      simp_rw [hfactor, ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.sum_mul, hxsum,
        one_mul, sub_self, mul_zero]
    linarith

/-- Forward invariance of $\mathbb{S}^{m-1}$ along every orbit of $\mathcal{R}$. -/
theorem replicatorOrbit_mem_simplexSet {m : ℕ} [NeZero m] {p x : Fin m → ℝ} {ℓ : ℝ → ℝ} {ε : ℝ}
    (hp : p ∈ simplexInterior m) (hℓ : IsSynapticDamageFnOn (Set.Icc 0 (maxInvWeight p)) ℓ)
    (hε_neg : ε < 0) (hε_mu : -(maxMarginalDamage ℓ p)⁻¹ < ε) (hx : x ∈ simplexSet m)
    (n : ℕ) :
    replicatorOrbit ℓ p ε x n ∈ simplexSet m := by
  induction n with
  | zero => simpa using hx
  | succ n ih =>
    rw [replicatorOrbit_succ]
    exact replicatorStep_mem_simplexSet hp hℓ hε_neg hε_mu ih

/-- Preservation of coordinate supports under a single step of $\mathcal{R}$ on
$\mathbb{S}^{m-1}$. -/
theorem supportFinset_replicatorStep {m : ℕ} [NeZero m] {p x : Fin m → ℝ} {ℓ : ℝ → ℝ} {ε : ℝ}
    (hp : p ∈ simplexInterior m) (hℓ : IsSynapticDamageFnOn (Set.Icc 0 (maxInvWeight p)) ℓ)
    (hε_neg : ε < 0) (hε_mu : -(maxMarginalDamage ℓ p)⁻¹ < ε) (hx : x ∈ simplexSet m) :
    supportFinset (replicatorStep ℓ p ε x) = supportFinset x := by
  ext k
  simp only [mem_supportFinset_iff, replicatorStep_apply, ne_eq, mul_eq_zero,
    (step_factor_pos hp hℓ hε_neg hε_mu hx k).ne', or_false]

/-- Preservation of coordinate supports along every orbit of $\mathcal{R}$ on
$\mathbb{S}^{m-1}$. -/
theorem supportFinset_replicatorOrbit {m : ℕ} [NeZero m] {p x : Fin m → ℝ} {ℓ : ℝ → ℝ} {ε : ℝ}
    (hp : p ∈ simplexInterior m) (hℓ : IsSynapticDamageFnOn (Set.Icc 0 (maxInvWeight p)) ℓ)
    (hε_neg : ε < 0) (hε_mu : -(maxMarginalDamage ℓ p)⁻¹ < ε) (hx : x ∈ simplexSet m)
    (n : ℕ) :
    supportFinset (replicatorOrbit ℓ p ε x n) = supportFinset x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [replicatorOrbit_succ,
      supportFinset_replicatorStep hp hℓ hε_neg hε_mu
        (replicatorOrbit_mem_simplexSet hp hℓ hε_neg hε_mu hx n), ih]

/-- Forward invariance of the simplex interior $\mathrm{int}\mathbb{S}^{m-1}$ under
$\mathcal{R}$. -/
theorem replicatorStep_mem_simplexInterior {m : ℕ} [NeZero m] {p x : Fin m → ℝ} {ℓ : ℝ → ℝ}
    {ε : ℝ} (hp : p ∈ simplexInterior m)
    (hℓ : IsSynapticDamageFnOn (Set.Icc 0 (maxInvWeight p)) ℓ)
    (hε_neg : ε < 0) (hε_mu : -(maxMarginalDamage ℓ p)⁻¹ < ε)
    (hx : x ∈ simplexInterior m) :
    replicatorStep ℓ p ε x ∈ simplexInterior m := by
  have hxS : x ∈ simplexSet m := simplexInterior_subset_simplexSet m hx
  have hstepS := replicatorStep_mem_simplexSet hp hℓ hε_neg hε_mu hxS
  rw [mem_simplexInterior_iff_supportFinset_eq_univ hstepS,
    supportFinset_replicatorStep hp hℓ hε_neg hε_mu hxS,
    ← mem_simplexInterior_iff_supportFinset_eq_univ hxS]
  exact hx

/-- Forward invariance of $\mathrm{int}\mathbb{S}^{m-1}$ along every orbit of $\mathcal{R}$. -/
theorem replicatorOrbit_mem_simplexInterior {m : ℕ} [NeZero m] {p x : Fin m → ℝ} {ℓ : ℝ → ℝ}
    {ε : ℝ} (hp : p ∈ simplexInterior m)
    (hℓ : IsSynapticDamageFnOn (Set.Icc 0 (maxInvWeight p)) ℓ)
    (hε_neg : ε < 0) (hε_mu : -(maxMarginalDamage ℓ p)⁻¹ < ε)
    (hx : x ∈ simplexInterior m) (n : ℕ) :
    replicatorOrbit ℓ p ε x n ∈ simplexInterior m := by
  induction n with
  | zero => simpa using hx
  | succ n ih =>
    rw [replicatorOrbit_succ]
    exact replicatorStep_mem_simplexInterior hp hℓ hε_neg hε_mu ih

private lemma continuousOn_finset_sum_aux {α ι : Type*} [TopologicalSpace α]
    (s : Finset ι) (f : ι → α → ℝ) {S : Set α} (hf : ∀ i ∈ s, ContinuousOn (f i) S) :
    ContinuousOn (fun x ↦ ∑ i ∈ s, f i x) S := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | @insert a s ha ih =>
    have heq : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x := by
      ext x
      exact Finset.sum_insert ha
    rw [heq]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Continuity of the discrete-time replicator operator $\mathcal{R}$ on $\mathbb{S}^{m-1}$. -/
theorem replicatorStep_continuousOn {m : ℕ} [NeZero m] {p : Fin m → ℝ} {ℓ : ℝ → ℝ} (ε : ℝ)
    (hp : p ∈ simplexInterior m) (hℓ : IsSynapticDamageFnOn (Set.Icc 0 (maxInvWeight p)) ℓ) :
    ContinuousOn (replicatorStep ℓ p ε) (simplexSet m) := by
  have hcont_ℓ : ContinuousOn ℓ (Set.Icc 0 (maxInvWeight p)) :=
    (isSynapticDamageFnOn_iff.mp hℓ).2.2.1.continuousOn
  have hcomp : ∀ i : Fin m, ContinuousOn (fun x : Fin m → ℝ ↦ ℓ (x i / p i)) (simplexSet m) := by
    intro i
    refine hcont_ℓ.comp ?_ (fun x hx ↦ div_weight_mem_Icc hp hx i)
    have hdiv : (fun x : Fin m → ℝ ↦ x i / p i) = fun x ↦ x i * (p i)⁻¹ := by
      ext x
      exact div_eq_mul_inv (x i) (p i)
    rw [hdiv]
    exact ((continuous_apply i).mul continuous_const).continuousOn
  rw [continuousOn_pi]
  intro k
  have heq : (fun x : Fin m → ℝ ↦ replicatorStep ℓ p ε x k) =
      fun x ↦ x k * (1 + ε * (ℓ (x k / p k) - ∑ i, x i * ℓ (x i / p i))) := by
    ext x
    exact replicatorStep_apply ℓ p ε x k
  rw [heq]
  refine (continuous_apply k).continuousOn.mul
    (continuousOn_const.add (continuousOn_const.mul ((hcomp k).sub ?_)))
  exact continuousOn_finset_sum_aux Finset.univ _ fun i _ ↦
    (continuous_apply i).continuousOn.mul (hcomp i)

/-! ### Ratio-Difference Order Preservation and Lyapunov Functions (Proposition 3) -/

/-- Algebraic factorization of the ratio difference under $\mathcal{R}$ when
$x_t / p_t \neq x_k / p_k$. -/
theorem ratio_sub_replicatorStep_eq {m : ℕ} (ℓ : ℝ → ℝ) (p : Fin m → ℝ) (ε : ℝ)
    (x : Fin m → ℝ) {t k : Fin m} (hne : x t / p t ≠ x k / p k) :
    replicatorStep ℓ p ε x t / p t - replicatorStep ℓ p ε x k / p k =
      (x t / p t - x k / p k) *
        (1 + ε * ((x t / p t * ℓ (x t / p t) - x k / p k * ℓ (x k / p k)) /
          (x t / p t - x k / p k) - ∑ i, x i * ℓ (x i / p i))) := by
  have hsub : x t / p t - x k / p k ≠ 0 := sub_ne_zero.mpr hne
  simp only [replicatorStep_apply]
  have h1 : x t * (1 + ε * (ℓ (x t / p t) - ∑ i, x i * ℓ (x i / p i))) / p t =
      x t / p t * (1 + ε * (ℓ (x t / p t) - ∑ i, x i * ℓ (x i / p i))) := by ring
  have h2 : x k * (1 + ε * (ℓ (x k / p k) - ∑ i, x i * ℓ (x i / p i))) / p k =
      x k / p k * (1 + ε * (ℓ (x k / p k) - ∑ i, x i * ℓ (x i / p i))) := by ring
  rw [h1, h2]
  calc
    x t / p t * (1 + ε * (ℓ (x t / p t) - ∑ i, x i * ℓ (x i / p i))) -
        x k / p k * (1 + ε * (ℓ (x k / p k) - ∑ i, x i * ℓ (x i / p i)))
      = (x t / p t - x k / p k) * (1 - ε * ∑ i, x i * ℓ (x i / p i)) +
          ε * (x t / p t * ℓ (x t / p t) - x k / p k * ℓ (x k / p k)) := by ring
    _ = (x t / p t - x k / p k) * (1 - ε * ∑ i, x i * ℓ (x i / p i)) +
          (x t / p t - x k / p k) *
            (ε * ((x t / p t * ℓ (x t / p t) - x k / p k * ℓ (x k / p k)) /
              (x t / p t - x k / p k))) := by
        congr 1
        rw [← mul_assoc, mul_comm (x t / p t - x k / p k) ε, mul_assoc,
          mul_div_cancel₀ _ hsub]
    _ = (x t / p t - x k / p k) *
          (1 + ε * ((x t / p t * ℓ (x t / p t) - x k / p k * ℓ (x k / p k)) /
            (x t / p t - x k / p k) - ∑ i, x i * ℓ (x i / p i))) := by ring

private lemma ratio_step_factor_pos {m : ℕ} [NeZero m] {p x : Fin m → ℝ} {ℓ : ℝ → ℝ} {ε : ℝ}
    (hp : p ∈ simplexInterior m) (hℓ : IsSynapticDamageFnOn (Set.Icc 0 (maxInvWeight p)) ℓ)
    (hε_neg : ε < 0) (hε_mu : -(maxMarginalDamage ℓ p)⁻¹ < ε) (hx : x ∈ simplexSet m)
    {t k : Fin m} (hne : x t / p t ≠ x k / p k) :
    0 < 1 + ε * ((x t / p t * ℓ (x t / p t) - x k / p k * ℓ (x k / p k)) /
      (x t / p t - x k / p k) - ∑ i, x i * ℓ (x i / p i)) := by
  have hx0 : ∀ i, 0 ≤ x i := (mem_simplexSet_iff.mp hx).1
  have hsum_nonneg : 0 ≤ ∑ i, x i * ℓ (x i / p i) :=
    Finset.sum_nonneg fun i _ ↦
      mul_nonneg (hx0 i) (damage_nonneg_of_mem_Icc hp hℓ (div_weight_mem_Icc hp hx i))
  have hslope := slope_productDamage_mem_Icc hp hℓ
    (div_weight_mem_Icc hp hx t) (div_weight_mem_Icc hp hx k) hne
  have hdiff_le : (x t / p t * ℓ (x t / p t) - x k / p k * ℓ (x k / p k)) /
      (x t / p t - x k / p k) - ∑ i, x i * ℓ (x i / p i) ≤ maxMarginalDamage ℓ p := by
    linarith [hslope.2]
  have hmul_le : ε * maxMarginalDamage ℓ p ≤
      ε * ((x t / p t * ℓ (x t / p t) - x k / p k * ℓ (x k / p k)) /
        (x t / p t - x k / p k) - ∑ i, x i * ℓ (x i / p i)) :=
    mul_le_mul_of_nonpos_left hdiff_le hε_neg.le
  linarith [one_add_eps_mul_maxMarginalDamage_pos hp hℓ hε_mu]

private lemma ratio_sub_replicatorStep_eq_zero_of_eq {m : ℕ} (ℓ : ℝ → ℝ) (p : Fin m → ℝ)
    (ε : ℝ) (x : Fin m → ℝ) {t k : Fin m} (heq : x t / p t = x k / p k) :
    replicatorStep ℓ p ε x t / p t - replicatorStep ℓ p ε x k / p k = 0 := by
  simp only [replicatorStep_apply]
  have h1 : x t * (1 + ε * (ℓ (x t / p t) - ∑ i, x i * ℓ (x i / p i))) / p t =
      x t / p t * (1 + ε * (ℓ (x t / p t) - ∑ i, x i * ℓ (x i / p i))) := by ring
  have h2 : x k * (1 + ε * (ℓ (x k / p k) - ∑ i, x i * ℓ (x i / p i))) / p k =
      x k / p k * (1 + ε * (ℓ (x k / p k) - ∑ i, x i * ℓ (x i / p i))) := by ring
  rw [h1, h2, heq, sub_self]

/-- Strict inequality preservation for concentration ratios under $\mathcal{R}$. -/
theorem lt_ratio_sub_replicatorStep_iff {m : ℕ} [NeZero m] {p x : Fin m → ℝ} {ℓ : ℝ → ℝ}
    {ε : ℝ} (hp : p ∈ simplexInterior m)
    (hℓ : IsSynapticDamageFnOn (Set.Icc 0 (maxInvWeight p)) ℓ)
    (hε_neg : ε < 0) (hε_mu : -(maxMarginalDamage ℓ p)⁻¹ < ε) (hx : x ∈ simplexSet m)
    (t k : Fin m) :
    0 < replicatorStep ℓ p ε x t / p t - replicatorStep ℓ p ε x k / p k ↔
      0 < x t / p t - x k / p k := by
  by_cases heq : x t / p t = x k / p k
  · rw [ratio_sub_replicatorStep_eq_zero_of_eq ℓ p ε x heq, heq, sub_self]
  · rw [ratio_sub_replicatorStep_eq ℓ p ε x heq,
      mul_pos_iff_of_pos_right (ratio_step_factor_pos hp hℓ hε_neg hε_mu hx heq)]

/-- Equality preservation for concentration ratios under $\mathcal{R}$. -/
theorem eq_ratio_sub_replicatorStep_iff {m : ℕ} [NeZero m] {p x : Fin m → ℝ} {ℓ : ℝ → ℝ}
    {ε : ℝ} (hp : p ∈ simplexInterior m)
    (hℓ : IsSynapticDamageFnOn (Set.Icc 0 (maxInvWeight p)) ℓ)
    (hε_neg : ε < 0) (hε_mu : -(maxMarginalDamage ℓ p)⁻¹ < ε) (hx : x ∈ simplexSet m)
    (t k : Fin m) :
    replicatorStep ℓ p ε x t / p t - replicatorStep ℓ p ε x k / p k = 0 ↔
      x t / p t - x k / p k = 0 := by
  by_cases heq : x t / p t = x k / p k
  · rw [ratio_sub_replicatorStep_eq_zero_of_eq ℓ p ε x heq, heq, sub_self]
  · rw [ratio_sub_replicatorStep_eq ℓ p ε x heq, mul_eq_zero,
      or_iff_left (ratio_step_factor_pos hp hℓ hε_neg hε_mu hx heq).ne']

/-- Non-strict inequality preservation for concentration ratios under $\mathcal{R}$. -/
theorem le_ratio_sub_replicatorStep_iff {m : ℕ} [NeZero m] {p x : Fin m → ℝ} {ℓ : ℝ → ℝ}
    {ε : ℝ} (hp : p ∈ simplexInterior m)
    (hℓ : IsSynapticDamageFnOn (Set.Icc 0 (maxInvWeight p)) ℓ)
    (hε_neg : ε < 0) (hε_mu : -(maxMarginalDamage ℓ p)⁻¹ < ε) (hx : x ∈ simplexSet m)
    (t k : Fin m) :
    0 ≤ replicatorStep ℓ p ε x t / p t - replicatorStep ℓ p ε x k / p k ↔
      0 ≤ x t / p t - x k / p k := by
  have hlt := lt_ratio_sub_replicatorStep_iff hp hℓ hε_neg hε_mu hx t k
  have heq := eq_ratio_sub_replicatorStep_iff hp hℓ hε_neg hε_mu hx t k
  exact ⟨fun h ↦ (lt_or_eq_of_le h).elim (fun h1 ↦ (hlt.mp h1).le)
      (fun h2 ↦ (heq.mp h2.symm).symm.le),
    fun h ↦ (lt_or_eq_of_le h).elim (fun h1 ↦ (hlt.mpr h1).le)
      (fun h2 ↦ (heq.mpr h2.symm).symm.le)⟩

/-- Sign preservation $\mathsf{Sign}((\mathcal{R}(\mathbf{x}))_t/p_t -
(\mathcal{R}(\mathbf{x}))_k/p_k) = \mathsf{Sign}(x_t/p_t - x_k/p_k)$ on $\mathbb{S}^{m-1}$. -/
theorem sign_ratio_sub_replicatorStep {m : ℕ} [NeZero m] {p x : Fin m → ℝ} {ℓ : ℝ → ℝ} {ε : ℝ}
    (hp : p ∈ simplexInterior m) (hℓ : IsSynapticDamageFnOn (Set.Icc 0 (maxInvWeight p)) ℓ)
    (hε_neg : ε < 0) (hε_mu : -(maxMarginalDamage ℓ p)⁻¹ < ε) (hx : x ∈ simplexSet m)
    (t k : Fin m) :
    Real.sign (replicatorStep ℓ p ε x t / p t - replicatorStep ℓ p ε x k / p k) =
      Real.sign (x t / p t - x k / p k) := by
  rcases lt_trichotomy (x t / p t - x k / p k) 0 with hlt | heq | hgt
  · have hlt' : replicatorStep ℓ p ε x t / p t - replicatorStep ℓ p ε x k / p k < 0 := by
      have hpos : 0 < x k / p k - x t / p t := by linarith
      have hpos' := (lt_ratio_sub_replicatorStep_iff hp hℓ hε_neg hε_mu hx k t).mpr hpos
      linarith
    rw [Real.sign_of_neg hlt', Real.sign_of_neg hlt]
  · have heq' := (eq_ratio_sub_replicatorStep_iff hp hℓ hε_neg hε_mu hx t k).mpr heq
    rw [heq', heq]
  · have hgt' := (lt_ratio_sub_replicatorStep_iff hp hℓ hε_neg hε_mu hx t k).mpr hgt
    rw [Real.sign_of_pos hgt', Real.sign_of_pos hgt]

private lemma finset_sup'_ratio_eq_iff_replicatorStep {m : ℕ} [NeZero m] {p x : Fin m → ℝ}
    {ℓ : ℝ → ℝ} {ε : ℝ} (hp : p ∈ simplexInterior m)
    (hℓ : IsSynapticDamageFnOn (Set.Icc 0 (maxInvWeight p)) ℓ)
    (hε_neg : ε < 0) (hε_mu : -(maxMarginalDamage ℓ p)⁻¹ < ε) (hx : x ∈ simplexSet m)
    (α : Finset (Fin m)) (hα : α.Nonempty) {t : Fin m} (ht : t ∈ α) :
    replicatorStep ℓ p ε x t / p t =
        (α.sup' hα fun i ↦ replicatorStep ℓ p ε x i / p i) ↔
      x t / p t = (α.sup' hα fun i ↦ x i / p i) := by
  have hiff : ∀ y : Fin m → ℝ,
      y t / p t = (α.sup' hα fun i ↦ y i / p i) ↔ ∀ i ∈ α, 0 ≤ y t / p t - y i / p i := by
    intro y
    refine ⟨fun heq i hi ↦ ?_, fun hle ↦ ?_⟩
    · rw [heq]
      exact sub_nonneg.mpr (Finset.le_sup' (fun i ↦ y i / p i) hi)
    · exact le_antisymm (Finset.le_sup' (fun i ↦ y i / p i) ht)
        (Finset.sup'_le hα (fun i ↦ y i / p i) fun i hi ↦ sub_nonneg.mp (hle i hi))
  rw [hiff, hiff]
  exact ⟨fun h i hi ↦ (le_ratio_sub_replicatorStep_iff hp hℓ hε_neg hε_mu hx t i).mp (h i hi),
    fun h i hi ↦ (le_ratio_sub_replicatorStep_iff hp hℓ hε_neg hε_mu hx t i).mpr (h i hi)⟩

/-- Preservation of maximum-ratio indices $\mathsf{MaxInd}(\mathbf{x}/\mathbf{p})$ under
$\mathcal{R}$. -/
theorem maxRatio_eq_iff_replicatorStep {m : ℕ} [NeZero m] {p x : Fin m → ℝ} {ℓ : ℝ → ℝ} {ε : ℝ}
    (hp : p ∈ simplexInterior m) (hℓ : IsSynapticDamageFnOn (Set.Icc 0 (maxInvWeight p)) ℓ)
    (hε_neg : ε < 0) (hε_mu : -(maxMarginalDamage ℓ p)⁻¹ < ε) (hx : x ∈ simplexSet m)
    (t : Fin m) :
    replicatorStep ℓ p ε x t / p t =
        (Finset.univ.sup' Finset.univ_nonempty fun i ↦ replicatorStep ℓ p ε x i / p i) ↔
      x t / p t = (Finset.univ.sup' Finset.univ_nonempty fun i ↦ x i / p i) :=
  finset_sup'_ratio_eq_iff_replicatorStep hp hℓ hε_neg hε_mu hx Finset.univ Finset.univ_nonempty
    (Finset.mem_univ t)

/-- Preservation of minimum-ratio indices $\mathsf{MinInd}(\mathbf{x}/\mathbf{p})$ under
$\mathcal{R}$. -/
theorem minRatio_eq_iff_replicatorStep {m : ℕ} [NeZero m] {p x : Fin m → ℝ} {ℓ : ℝ → ℝ} {ε : ℝ}
    (hp : p ∈ simplexInterior m) (hℓ : IsSynapticDamageFnOn (Set.Icc 0 (maxInvWeight p)) ℓ)
    (hε_neg : ε < 0) (hε_mu : -(maxMarginalDamage ℓ p)⁻¹ < ε) (hx : x ∈ simplexSet m)
    (k : Fin m) :
    replicatorStep ℓ p ε x k / p k =
        (Finset.univ.inf' Finset.univ_nonempty fun i ↦ replicatorStep ℓ p ε x i / p i) ↔
      x k / p k = (Finset.univ.inf' Finset.univ_nonempty fun i ↦ x i / p i) := by
  have hiff : ∀ y : Fin m → ℝ,
      y k / p k = (Finset.univ.inf' Finset.univ_nonempty fun i ↦ y i / p i) ↔
        ∀ i, 0 ≤ y i / p i - y k / p k := by
    intro y
    refine ⟨fun heq i ↦ ?_, fun hle ↦ ?_⟩
    · rw [heq]
      exact sub_nonneg.mpr (Finset.inf'_le (fun i ↦ y i / p i) (Finset.mem_univ i))
    · exact le_antisymm
        (Finset.le_inf' Finset.univ_nonempty (fun i ↦ y i / p i) fun i _ ↦ sub_nonneg.mp (hle i))
        (Finset.inf'_le (fun i ↦ y i / p i) (Finset.mem_univ k))
  rw [hiff, hiff]
  exact ⟨fun h i ↦ (le_ratio_sub_replicatorStep_iff hp hℓ hε_neg hε_mu hx i k).mp (h i),
    fun h i ↦ (le_ratio_sub_replicatorStep_iff hp hℓ hε_neg hε_mu hx i k).mpr (h i)⟩

/-- Preservation of maximum-ratio indices along every orbit of $\mathcal{R}$. -/
theorem maxRatio_eq_iff_replicatorOrbit {m : ℕ} [NeZero m] {p x : Fin m → ℝ} {ℓ : ℝ → ℝ}
    {ε : ℝ} (hp : p ∈ simplexInterior m)
    (hℓ : IsSynapticDamageFnOn (Set.Icc 0 (maxInvWeight p)) ℓ)
    (hε_neg : ε < 0) (hε_mu : -(maxMarginalDamage ℓ p)⁻¹ < ε) (hx : x ∈ simplexSet m)
    (t : Fin m) (n : ℕ) :
    replicatorOrbit ℓ p ε x n t / p t =
        (Finset.univ.sup' Finset.univ_nonempty fun i ↦ replicatorOrbit ℓ p ε x n i / p i) ↔
      x t / p t = (Finset.univ.sup' Finset.univ_nonempty fun i ↦ x i / p i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [replicatorOrbit_succ,
      maxRatio_eq_iff_replicatorStep hp hℓ hε_neg hε_mu
        (replicatorOrbit_mem_simplexSet hp hℓ hε_neg hε_mu hx n) t, ih]

/-- Preservation of minimum-ratio indices along every orbit of $\mathcal{R}$. -/
theorem minRatio_eq_iff_replicatorOrbit {m : ℕ} [NeZero m] {p x : Fin m → ℝ} {ℓ : ℝ → ℝ}
    {ε : ℝ} (hp : p ∈ simplexInterior m)
    (hℓ : IsSynapticDamageFnOn (Set.Icc 0 (maxInvWeight p)) ℓ)
    (hε_neg : ε < 0) (hε_mu : -(maxMarginalDamage ℓ p)⁻¹ < ε) (hx : x ∈ simplexSet m)
    (k : Fin m) (n : ℕ) :
    replicatorOrbit ℓ p ε x n k / p k =
        (Finset.univ.inf' Finset.univ_nonempty fun i ↦ replicatorOrbit ℓ p ε x n i / p i) ↔
      x k / p k = (Finset.univ.inf' Finset.univ_nonempty fun i ↦ x i / p i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [replicatorOrbit_succ,
      minRatio_eq_iff_replicatorStep hp hℓ hε_neg hε_mu
        (replicatorOrbit_mem_simplexSet hp hℓ hε_neg hε_mu hx n) k, ih]

private lemma ratio_sub_replicatorStep_le_of_max {m : ℕ} [NeZero m] {p x : Fin m → ℝ}
    {ℓ : ℝ → ℝ} {ε : ℝ} (hp : p ∈ simplexInterior m)
    (hℓ : IsSynapticDamageFnOn (Set.Icc 0 (maxInvWeight p)) ℓ)
    (hε_neg : ε < 0) (hx : x ∈ simplexSet m) {t k : Fin m}
    (ht : ∀ i ∈ supportFinset x, x i / p i ≤ x t / p t) (hk : x k / p k ≤ x t / p t) :
    replicatorStep ℓ p ε x t / p t - replicatorStep ℓ p ε x k / p k ≤
      x t / p t - x k / p k := by
  by_cases heq : x t / p t = x k / p k
  · rw [ratio_sub_replicatorStep_eq_zero_of_eq ℓ p ε x heq, heq, sub_self]
  · rw [ratio_sub_replicatorStep_eq ℓ p ε x heq]
    have hdiff_pos : 0 < x t / p t - x k / p k := sub_pos.mpr (lt_of_le_of_ne hk (Ne.symm heq))
    have hdiff_ne : x t / p t - x k / p k ≠ 0 := hdiff_pos.ne'
    obtain ⟨hx0, hxsum⟩ := mem_simplexSet_iff.mp hx
    obtain ⟨_, hmono, _, _⟩ := isSynapticDamageFnOn_iff.mp hℓ
    have hsub_sum :
        1 * ℓ (x t / p t) - ∑ i : Fin m, x i * ℓ (x i / p i) =
          ∑ i : Fin m, x i * (ℓ (x t / p t) - ℓ (x i / p i)) := by
      rw [← hxsum, Finset.sum_mul, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    have hident :
        (x t / p t - x k / p k) *
          ((x t / p t * ℓ (x t / p t) - x k / p k * ℓ (x k / p k)) /
            (x t / p t - x k / p k) - ∑ i : Fin m, x i * ℓ (x i / p i)) =
          x k / p k * (ℓ (x t / p t) - ℓ (x k / p k)) +
            (x t / p t - x k / p k) *
              ∑ i : Fin m, x i * (ℓ (x t / p t) - ℓ (x i / p i)) := by
      have hmul : (x t / p t - x k / p k) *
          ((x t / p t * ℓ (x t / p t) - x k / p k * ℓ (x k / p k)) /
            (x t / p t - x k / p k)) =
          x t / p t * ℓ (x t / p t) - x k / p k * ℓ (x k / p k) :=
        mul_div_cancel₀ _ hdiff_ne
      calc
        (x t / p t - x k / p k) *
            ((x t / p t * ℓ (x t / p t) - x k / p k * ℓ (x k / p k)) /
              (x t / p t - x k / p k) - ∑ i : Fin m, x i * ℓ (x i / p i))
          = (x t / p t * ℓ (x t / p t) - x k / p k * ℓ (x k / p k)) -
              (x t / p t - x k / p k) * ∑ i : Fin m, x i * ℓ (x i / p i) := by
            rw [mul_sub, hmul]
        _ = x k / p k * (ℓ (x t / p t) - ℓ (x k / p k)) +
              (x t / p t - x k / p k) *
                (1 * ℓ (x t / p t) - ∑ i : Fin m, x i * ℓ (x i / p i)) := by ring
        _ = x k / p k * (ℓ (x t / p t) - ℓ (x k / p k)) +
              (x t / p t - x k / p k) *
                ∑ i : Fin m, x i * (ℓ (x t / p t) - ℓ (x i / p i)) := by
            rw [hsub_sum]
    have hterm1 : 0 ≤ x k / p k * (ℓ (x t / p t) - ℓ (x k / p k)) :=
      mul_nonneg (div_weight_mem_Icc hp hx k).1
        (sub_nonneg.mpr (hmono.monotoneOn (div_weight_mem_Icc hp hx k)
          (div_weight_mem_Icc hp hx t) hk))
    have hterm2 : 0 ≤ (x t / p t - x k / p k) *
        ∑ i : Fin m, x i * (ℓ (x t / p t) - ℓ (x i / p i)) := by
      refine mul_nonneg hdiff_pos.le (Finset.sum_nonneg fun i _ ↦ ?_)
      by_cases hi : x i = 0
      · simp [hi]
      · have hisupp : i ∈ supportFinset x := mem_supportFinset_iff.mpr hi
        exact mul_nonneg (hx0 i)
          (sub_nonneg.mpr (hmono.monotoneOn (div_weight_mem_Icc hp hx i)
            (div_weight_mem_Icc hp hx t) (ht i hisupp)))
    have hsum_nonneg : 0 ≤ x k / p k * (ℓ (x t / p t) - ℓ (x k / p k)) +
        (x t / p t - x k / p k) *
          ∑ i : Fin m, x i * (ℓ (x t / p t) - ℓ (x i / p i)) :=
      add_nonneg hterm1 hterm2
    have hrewrite :
        (x t / p t - x k / p k) *
            (1 + ε * ((x t / p t * ℓ (x t / p t) - x k / p k * ℓ (x k / p k)) /
              (x t / p t - x k / p k) - ∑ i : Fin m, x i * ℓ (x i / p i))) =
          (x t / p t - x k / p k) +
            ε * ((x t / p t - x k / p k) *
              ((x t / p t * ℓ (x t / p t) - x k / p k * ℓ (x k / p k)) /
                (x t / p t - x k / p k) - ∑ i : Fin m, x i * ℓ (x i / p i))) := by ring
    rw [hrewrite, hident]
    have hnonpos : ε * (x k / p k * (ℓ (x t / p t) - ℓ (x k / p k)) +
        (x t / p t - x k / p k) *
          ∑ i : Fin m, x i * (ℓ (x t / p t) - ℓ (x i / p i))) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hε_neg.le hsum_nonneg
    linarith

/-- Single-step decrease $\mathcal{M}_{\mathbf{p}:k}(\mathcal{R}(\mathbf{x})) \le
\mathcal{M}_{\mathbf{p}:k}(\mathbf{x})$ on $\mathbb{S}^{m-1}$. -/
theorem lyapunovRatioDiff_replicatorStep_le {m : ℕ} [NeZero m] {p x : Fin m → ℝ} {ℓ : ℝ → ℝ}
    {ε : ℝ} (hp : p ∈ simplexInterior m)
    (hℓ : IsSynapticDamageFnOn (Set.Icc 0 (maxInvWeight p)) ℓ)
    (hε_neg : ε < 0) (hε_mu : -(maxMarginalDamage ℓ p)⁻¹ < ε) (hx : x ∈ simplexSet m)
    (k : Fin m) :
    lyapunovRatioDiff p k (replicatorStep ℓ p ε x) ≤ lyapunovRatioDiff p k x := by
  obtain ⟨t, _, ht⟩ := Finset.exists_max_image Finset.univ (fun i ↦ x i / p i) Finset.univ_nonempty
  have ht_sup : x t / p t = Finset.univ.sup' Finset.univ_nonempty fun i ↦ x i / p i :=
    le_antisymm (Finset.le_sup' (fun i ↦ x i / p i) (Finset.mem_univ t))
      (Finset.sup'_le Finset.univ_nonempty (fun i ↦ x i / p i) fun i _ ↦ ht i (Finset.mem_univ i))
  have ht_sup' : replicatorStep ℓ p ε x t / p t =
      Finset.univ.sup' Finset.univ_nonempty fun i ↦ replicatorStep ℓ p ε x i / p i :=
    (maxRatio_eq_iff_replicatorStep hp hℓ hε_neg hε_mu hx t).mpr ht_sup
  rw [lyapunovRatioDiff_apply, lyapunovRatioDiff_apply, ← ht_sup', ← ht_sup]
  exact ratio_sub_replicatorStep_le_of_max hp hℓ hε_neg hx
    (fun i _ ↦ ht i (Finset.mem_univ i)) (ht k (Finset.mem_univ k))

/-- Monotone decrease of $\mathcal{M}_{\mathbf{p}:k}(\mathcal{R}^{(n)}(\mathbf{x}))$ along
every orbit in $\mathbb{S}^{m-1}$ (Proposition 3$(i)$). -/
theorem lyapunovRatioDiff_antitone {m : ℕ} [NeZero m] {p x : Fin m → ℝ} {ℓ : ℝ → ℝ}
    {ε : ℝ} (hp : p ∈ simplexInterior m)
    (hℓ : IsSynapticDamageFnOn (Set.Icc 0 (maxInvWeight p)) ℓ)
    (hε_neg : ε < 0) (hε_mu : -(maxMarginalDamage ℓ p)⁻¹ < ε) (hx : x ∈ simplexSet m)
    (k : Fin m) :
    Antitone (fun n ↦ lyapunovRatioDiff p k (replicatorOrbit ℓ p ε x n)) :=
  antitone_nat_of_succ_le fun n ↦ by
    rw [replicatorOrbit_succ]
    exact lyapunovRatioDiff_replicatorStep_le hp hℓ hε_neg hε_mu
      (replicatorOrbit_mem_simplexSet hp hℓ hε_neg hε_mu hx n) k

/-- Single-step decrease $\mathcal{M}_{\mathbf{p}_\alpha:k}(\mathcal{R}(\mathbf{x})) \le
\mathcal{M}_{\mathbf{p}_\alpha:k}(\mathbf{x})$ on the face of support $\alpha$. -/
theorem faceLyapunovRatioDiff_replicatorStep_le {m : ℕ} [NeZero m] {p x : Fin m → ℝ} {ℓ : ℝ → ℝ}
    {ε : ℝ} (hp : p ∈ simplexInterior m)
    (hℓ : IsSynapticDamageFnOn (Set.Icc 0 (maxInvWeight p)) ℓ)
    (hε_neg : ε < 0) (hε_mu : -(maxMarginalDamage ℓ p)⁻¹ < ε) (hx : x ∈ simplexSet m)
    {α : Finset (Fin m)} (hα : α.Nonempty) (hsupp : supportFinset x = α)
    {k : Fin m} (hk : k ∈ α) :
    faceLyapunovRatioDiff p α hα k (replicatorStep ℓ p ε x) ≤ faceLyapunovRatioDiff p α hα k x := by
  obtain ⟨t, htα, ht⟩ := Finset.exists_max_image α (fun i ↦ x i / p i) hα
  have ht_sup : x t / p t = α.sup' hα fun i ↦ x i / p i :=
    le_antisymm (Finset.le_sup' (fun i ↦ x i / p i) htα)
      (Finset.sup'_le hα (fun i ↦ x i / p i) fun i hi ↦ ht i hi)
  have ht_sup' : replicatorStep ℓ p ε x t / p t =
      α.sup' hα fun i ↦ replicatorStep ℓ p ε x i / p i :=
    (finset_sup'_ratio_eq_iff_replicatorStep hp hℓ hε_neg hε_mu hx α hα htα).mpr ht_sup
  rw [faceLyapunovRatioDiff_apply, faceLyapunovRatioDiff_apply, ← ht_sup', ← ht_sup]
  exact ratio_sub_replicatorStep_le_of_max hp hℓ hε_neg hx
    (fun i hi ↦ ht i (hsupp ▸ hi)) (ht k hk)

/-- Monotone decrease of $\mathcal{M}_{\mathbf{p}_\alpha:k}(\mathcal{R}^{(n)}(\mathbf{x}))$ along
every orbit on the face of support $\alpha$ (Proposition 3$(ii)$). -/
theorem faceLyapunovRatioDiff_antitone {m : ℕ} [NeZero m] {p x : Fin m → ℝ} {ℓ : ℝ → ℝ}
    {ε : ℝ} (hp : p ∈ simplexInterior m)
    (hℓ : IsSynapticDamageFnOn (Set.Icc 0 (maxInvWeight p)) ℓ)
    (hε_neg : ε < 0) (hε_mu : -(maxMarginalDamage ℓ p)⁻¹ < ε) (hx : x ∈ simplexSet m)
    {α : Finset (Fin m)} (hα : α.Nonempty) (hsupp : supportFinset x = α)
    {k : Fin m} (hk : k ∈ α) :
    Antitone (fun n ↦ faceLyapunovRatioDiff p α hα k (replicatorOrbit ℓ p ε x n)) :=
  antitone_nat_of_succ_le fun n ↦ by
    rw [replicatorOrbit_succ]
    have hnS := replicatorOrbit_mem_simplexSet hp hℓ hε_neg hε_mu hx n
    have hnsupp : supportFinset (replicatorOrbit ℓ p ε x n) = α :=
      (supportFinset_replicatorOrbit hp hℓ hε_neg hε_mu hx n).trans hsupp
    exact faceLyapunovRatioDiff_replicatorStep_le hp hℓ hε_neg hε_mu hnS hα hnsupp hk

/-- Proposition 3$(i)$: for $\varepsilon \in (-1/\mu, 0)$, the ratio-gap function
$\mathcal{M}_{\mathbf{p}:k}(\mathbf{x})$ is a decreasing Lyapunov function for $\mathcal{R}$
on $\mathrm{int}\mathbb{S}^{m-1}$. -/
theorem lyapunovRatioDiff_isDecreasingLyapunovFnOn {m : ℕ} [NeZero m] {p : Fin m → ℝ}
    {ℓ : ℝ → ℝ} {ε : ℝ} (hp : p ∈ simplexInterior m)
    (hℓ : IsSynapticDamageFnOn (Set.Icc 0 (maxInvWeight p)) ℓ)
    (hε_neg : ε < 0) (hε_mu : -(maxMarginalDamage ℓ p)⁻¹ < ε) (k : Fin m) :
    IsDecreasingLyapunovFnOn (replicatorStep ℓ p ε) (simplexInterior m)
      (lyapunovRatioDiff p k) := by
  rw [isDecreasingLyapunovFnOn_iff]
  refine ⟨(continuous_lyapunovRatioDiff p k).continuousOn, fun x hx ↦ ?_⟩
  have hxS := simplexInterior_subset_simplexSet m hx
  simp_rw [← replicatorOrbit_def]
  refine ⟨⟨0, ?_⟩, lyapunovRatioDiff_antitone hp hℓ hε_neg hε_mu hxS k⟩
  rintro _ ⟨n, rfl⟩
  exact lyapunovRatioDiff_nonneg p k _

/-- Proposition 3$(ii)$: for $\varepsilon \in (-1/\mu, 0)$ and any nonempty subset
$\alpha \subseteq \mathbf{I}_m$, the face ratio-gap function
$\mathcal{M}_{\mathbf{p}_\alpha:k}(\mathbf{x})$ is a decreasing Lyapunov function for
$\mathcal{R}$ on the open face
$\{\mathbf{x} \in \mathbb{S}^{m-1} : \mathrm{supp}(\mathbf{x}) = \alpha\}$. -/
theorem faceLyapunovRatioDiff_isDecreasingLyapunovFnOn {m : ℕ} [NeZero m] {p : Fin m → ℝ}
    {ℓ : ℝ → ℝ} {ε : ℝ} (hp : p ∈ simplexInterior m)
    (hℓ : IsSynapticDamageFnOn (Set.Icc 0 (maxInvWeight p)) ℓ)
    (hε_neg : ε < 0) (hε_mu : -(maxMarginalDamage ℓ p)⁻¹ < ε)
    {α : Finset (Fin m)} (hα : α.Nonempty) {k : Fin m} (hk : k ∈ α) :
    IsDecreasingLyapunovFnOn (replicatorStep ℓ p ε)
      {x ∈ simplexSet m | supportFinset x = α} (faceLyapunovRatioDiff p α hα k) := by
  rw [isDecreasingLyapunovFnOn_iff]
  refine ⟨(continuous_faceLyapunovRatioDiff p α hα k).continuousOn, fun x hx ↦ ?_⟩
  rw [Set.mem_ofPred_eq] at hx
  simp_rw [← replicatorOrbit_def]
  refine ⟨⟨0, ?_⟩, faceLyapunovRatioDiff_antitone hp hℓ hε_neg hε_mu hx.1 hα hx.2 hk⟩
  rintro _ ⟨n, rfl⟩
  exact faceLyapunovRatioDiff_nonneg p hα hk _

/-! ### Orbit Reconstruction and Fixed-Point Characterization -/

private lemma face_ratio_reconstruction {m : ℕ} {p y : Fin m → ℝ} (hp : p ∈ simplexInterior m)
    (hy : y ∈ simplexSet m) {α : Finset (Fin m)} (hα : α.Nonempty)
    (hsupp : supportFinset y = α) {t₀ : Fin m}
    (ht₀ : y t₀ / p t₀ = α.sup' hα fun i ↦ y i / p i) :
    y t₀ = (p t₀ / faceWeightSum p α) *
      (1 + ∑ k ∈ α, p k * faceLyapunovRatioDiff p α hα k y) := by
  have hsum_α : ∑ k ∈ α, y k = 1 := by
    have htotal : ∑ k, y k = 1 := (mem_simplexSet_iff.mp hy).2
    rw [← htotal]
    refine Finset.sum_subset (Finset.subset_univ α) fun k _ hkα ↦ ?_
    rw [← hsupp, mem_supportFinset_iff, not_not] at hkα
    exact hkα
  have hsum_diff : ∑ k ∈ α, p k * faceLyapunovRatioDiff p α hα k y =
      faceWeightSum p α * (y t₀ / p t₀) - 1 := by
    have hterm : ∀ k ∈ α, p k * faceLyapunovRatioDiff p α hα k y =
        p k * (y t₀ / p t₀) - y k := by
      intro k _
      have hpk : p k ≠ 0 := ((mem_simplexInterior_iff.mp hp).1 k).ne'
      rw [faceLyapunovRatioDiff_apply, ← ht₀, mul_sub, mul_div_cancel₀ _ hpk]
    rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← Finset.sum_mul,
      ← faceWeightSum_def, hsum_α]
  have hs_ne : faceWeightSum p α ≠ 0 := (faceWeightSum_pos hp hα).ne'
  have hpt₀_ne : p t₀ ≠ 0 := ((mem_simplexInterior_iff.mp hp).1 t₀).ne'
  rw [hsum_diff, add_sub_cancel, div_mul_eq_mul_div, mul_comm (p t₀), mul_assoc,
    mul_div_cancel_left₀ _ hs_ne, div_mul_cancel₀ _ hpt₀_ne]

private lemma tendsto_finset_sum_aux {α ι : Type*} {l : Filter α}
    (s : Finset ι) (f : ι → α → ℝ) (a : ι → ℝ) (hf : ∀ i ∈ s, Tendsto (f i) l (nhds (a i))) :
    Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (nhds (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | @insert i s hi ih =>
    have heq : (fun x ↦ ∑ j ∈ insert i s, f j x) = fun x ↦ f i x + ∑ j ∈ s, f j x := by
      ext x
      exact Finset.sum_insert hi
    rw [heq, Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma fixedPoint_eq_faceDistribution {m : ℕ} [NeZero m] {p xStar : Fin m → ℝ}
    {ℓ : ℝ → ℝ} {ε : ℝ} (hp : p ∈ simplexInterior m)
    (hℓ : IsSynapticDamageFnOn (Set.Icc 0 (maxInvWeight p)) ℓ) (hε_neg : ε < 0)
    (hxStar : xStar ∈ simplexSet m) {α : Finset (Fin m)} (hα : α.Nonempty)
    (hsupp : supportFinset xStar = α) (hfix : replicatorStep ℓ p ε xStar = xStar) :
    xStar = faceDistribution p α := by
  obtain ⟨_, hmono, _, _⟩ := isSynapticDamageFnOn_iff.mp hℓ
  set S : ℝ := ∑ i, xStar i * ℓ (xStar i / p i)
  have hdamage_eq : ∀ j ∈ α, ℓ (xStar j / p j) = S := by
    intro j hj
    have hj_ne : xStar j ≠ 0 := by
      rw [← hsupp, mem_supportFinset_iff] at hj
      exact hj
    have hcoord := congr_fun hfix j
    rw [replicatorStep_apply] at hcoord
    have hfac : 1 + ε * (ℓ (xStar j / p j) - S) = 1 :=
      mul_left_cancel₀ hj_ne (hcoord.trans (mul_one _).symm)
    have hmul0 : ε * (ℓ (xStar j / p j) - S) = 0 := by linarith
    have hsub0 : ℓ (xStar j / p j) - S = 0 :=
      (mul_eq_zero.mp hmul0).resolve_left hε_neg.ne
    linarith
  have hratio_eq : ∀ j ∈ α, ∀ k ∈ α, xStar j / p j = xStar k / p k := by
    intro j hj k hk
    have heq : ℓ (xStar j / p j) = ℓ (xStar k / p k) :=
      (hdamage_eq j hj).trans (hdamage_eq k hk).symm
    exact hmono.injOn (div_weight_mem_Icc hp hxStar j) (div_weight_mem_Icc hp hxStar k) heq
  obtain ⟨j₀, hj₀⟩ := hα
  set c : ℝ := xStar j₀ / p j₀
  have hx_coord : ∀ j ∈ α, xStar j = c * p j := by
    intro j hj
    have hpj : p j ≠ 0 := ((mem_simplexInterior_iff.mp hp).1 j).ne'
    exact (div_eq_iff hpj).mp (hratio_eq j hj j₀ hj₀)
  have hsum_α : ∑ j ∈ α, xStar j = 1 := by
    rw [← (mem_simplexSet_iff.mp hxStar).2]
    refine Finset.sum_subset (Finset.subset_univ α) fun j _ hjα ↦ ?_
    rw [← hsupp, mem_supportFinset_iff, not_not] at hjα
    exact hjα
  have hc : c = (faceWeightSum p α)⁻¹ := by
    have h1 : c * faceWeightSum p α = 1 := by
      rw [faceWeightSum_def, Finset.mul_sum]
      calc
        ∑ j ∈ α, c * p j = ∑ j ∈ α, xStar j :=
          Finset.sum_congr rfl fun j hj ↦ (hx_coord j hj).symm
        _ = 1 := hsum_α
    exact eq_inv_of_mul_eq_one_left h1
  ext j
  by_cases hj : j ∈ α
  · rw [hx_coord j hj, hc, faceDistribution_apply_of_mem p hj, div_eq_inv_mul]
  · rw [faceDistribution_apply_of_notMem p hj]
    rw [← hsupp, mem_supportFinset_iff, not_not] at hj
    exact hj

/-- Characterization of fixed points of $\mathcal{R}$ on $\mathbb{S}^{m-1}$ as the face
equilibrium distributions $\mathbf{p}_\alpha$ for nonempty $\alpha \subseteq \mathbf{I}_m$. -/
theorem replicatorStep_eq_iff_exists_faceDistribution {m : ℕ} [NeZero m] {p x : Fin m → ℝ}
    {ℓ : ℝ → ℝ} {ε : ℝ} (hp : p ∈ simplexInterior m)
    (hℓ : IsSynapticDamageFnOn (Set.Icc 0 (maxInvWeight p)) ℓ) (hε_neg : ε < 0)
    (hx : x ∈ simplexSet m) :
    replicatorStep ℓ p ε x = x ↔ ∃ α : Finset (Fin m), α.Nonempty ∧ x = faceDistribution p α := by
  refine ⟨fun hfix ↦ ?_, ?_⟩
  · refine ⟨supportFinset x, supportFinset_nonempty_of_mem_simplexSet hx, ?_⟩
    exact fixedPoint_eq_faceDistribution hp hℓ hε_neg hx
      (supportFinset_nonempty_of_mem_simplexSet hx) rfl hfix
  · rintro ⟨α, hα, rfl⟩
    have hs_ne : faceWeightSum p α ≠ 0 := (faceWeightSum_pos hp hα).ne'
    have hsum : ∑ i, faceDistribution p α i * ℓ (faceDistribution p α i / p i) =
        ℓ ((faceWeightSum p α)⁻¹) := by
      have hterm : ∀ i, faceDistribution p α i * ℓ (faceDistribution p α i / p i) =
          faceDistribution p α i * ℓ ((faceWeightSum p α)⁻¹) := by
        intro i
        by_cases hi : i ∈ α
        · have hpi : p i ≠ 0 := ((mem_simplexInterior_iff.mp hp).1 i).ne'
          rw [faceDistribution_apply_of_mem p hi]
          congr 2
          field_simp [hpi, hs_ne]
        · rw [faceDistribution_apply_of_notMem p hi, zero_mul, zero_mul]
      simp_rw [hterm]
      rw [← Finset.sum_mul, (mem_simplexSet_iff.mp (faceDistribution_mem_simplexSet hp hα)).2,
        one_mul]
    ext k
    by_cases hk : k ∈ α
    · have hpk : p k ≠ 0 := ((mem_simplexInterior_iff.mp hp).1 k).ne'
      rw [replicatorStep_apply, hsum, faceDistribution_apply_of_mem p hk]
      have hdiv : (p k / faceWeightSum p α) / p k = (faceWeightSum p α)⁻¹ := by
        field_simp [hpk, hs_ne]
      rw [hdiv, sub_self, mul_zero, add_zero, mul_one]
    · rw [replicatorStep_apply, faceDistribution_apply_of_notMem p hk, zero_mul]

/-- Proposition 5: for every initial point $\mathbf{x} \in \mathbb{S}^{m-1}$, the replicator
orbit $\{\mathcal{R}^{(n)}(\mathbf{x})\}_{n \ge 0}$ converges to the face equilibrium
distribution $\mathbf{p}_{\mathrm{supp}(\mathbf{x})}$. -/
theorem replicatorOrbit_tendsto_faceDistribution {m : ℕ} [NeZero m] {p x : Fin m → ℝ}
    {ℓ : ℝ → ℝ} {ε : ℝ} (hp : p ∈ simplexInterior m)
    (hℓ : IsSynapticDamageFnOn (Set.Icc 0 (maxInvWeight p)) ℓ)
    (hε_neg : ε < 0) (hε_mu : -(maxMarginalDamage ℓ p)⁻¹ < ε)
    (hx : x ∈ simplexSet m) :
    Tendsto (replicatorOrbit ℓ p ε x) atTop (nhds (faceDistribution p (supportFinset x))) := by
  set α : Finset (Fin m) := supportFinset x
  have hα : α.Nonempty := supportFinset_nonempty_of_mem_simplexSet hx
  obtain ⟨t₀, ht₀α, ht₀⟩ := Finset.exists_max_image α (fun i ↦ x i / p i) hα
  have ht₀_sup0 : x t₀ / p t₀ = α.sup' hα fun i ↦ x i / p i :=
    le_antisymm (Finset.le_sup' (fun i ↦ x i / p i) ht₀α)
      (Finset.sup'_le hα (fun i ↦ x i / p i) fun i hi ↦ ht₀ i hi)
  have ht₀_sup : ∀ n, replicatorOrbit ℓ p ε x n t₀ / p t₀ =
      α.sup' hα fun i ↦ replicatorOrbit ℓ p ε x n i / p i := by
    intro n
    induction n with
    | zero => simpa using ht₀_sup0
    | succ n ih =>
      rw [replicatorOrbit_succ]
      exact (finset_sup'_ratio_eq_iff_replicatorStep hp hℓ hε_neg hε_mu
        (replicatorOrbit_mem_simplexSet hp hℓ hε_neg hε_mu hx n) α hα ht₀α).mpr ih
  have hM_conv : ∀ k : {k // k ∈ α}, ∃ L : ℝ,
      Tendsto (fun n ↦ faceLyapunovRatioDiff p α hα k.1 (replicatorOrbit ℓ p ε x n))
        atTop (nhds L) := by
    intro ⟨k, hk⟩
    have hbdd :
        BddBelow (Set.range fun n ↦ faceLyapunovRatioDiff p α hα k (replicatorOrbit ℓ p ε x n)) :=
      ⟨0, by rintro _ ⟨n, rfl⟩; exact faceLyapunovRatioDiff_nonneg p hα hk _⟩
    exact ⟨⨅ n, faceLyapunovRatioDiff p α hα k (replicatorOrbit ℓ p ε x n),
      tendsto_atTop_ciInf
        (faceLyapunovRatioDiff_antitone hp hℓ hε_neg hε_mu hx hα rfl hk) hbdd⟩
  choose L hL using hM_conv
  classical
  set L0 : Fin m → ℝ := fun k ↦ if hk : k ∈ α then L ⟨k, hk⟩ else 0
  have ht₀_conv : Tendsto (fun n ↦ replicatorOrbit ℓ p ε x n t₀) atTop
      (nhds ((p t₀ / faceWeightSum p α) * (1 + ∑ k ∈ α, p k * L0 k))) := by
    have heq : (fun n ↦ replicatorOrbit ℓ p ε x n t₀) =
        fun n ↦ (p t₀ / faceWeightSum p α) *
          (1 + ∑ k ∈ α, p k * faceLyapunovRatioDiff p α hα k (replicatorOrbit ℓ p ε x n)) := by
      ext n
      exact face_ratio_reconstruction hp
        (replicatorOrbit_mem_simplexSet hp hℓ hε_neg hε_mu hx n) hα
        (supportFinset_replicatorOrbit hp hℓ hε_neg hε_mu hx n) (ht₀_sup n)
    rw [heq]
    refine tendsto_const_nhds.mul (tendsto_const_nhds.add ?_)
    refine tendsto_finset_sum_aux α _ _ fun k hk ↦ ?_
    have hLk : L0 k = L ⟨k, hk⟩ := by simp [L0, hk]
    rw [hLk]
    exact tendsto_const_nhds.mul (hL ⟨k, hk⟩)
  set c₀ : ℝ := (1 + ∑ j ∈ α, p j * L0 j) / faceWeightSum p α
  set xStar : Fin m → ℝ := fun k ↦ if k ∈ α then p k * (c₀ - L0 k) else 0
  have horbit_conv : Tendsto (replicatorOrbit ℓ p ε x) atTop (nhds xStar) := by
    rw [tendsto_pi_nhds]
    intro k
    by_cases hk : k ∈ α
    · have heq : (fun n ↦ replicatorOrbit ℓ p ε x n k) =
          fun n ↦ p k * (replicatorOrbit ℓ p ε x n t₀ / p t₀ -
            faceLyapunovRatioDiff p α hα k (replicatorOrbit ℓ p ε x n)) := by
        ext n
        have hpk : p k ≠ 0 := ((mem_simplexInterior_iff.mp hp).1 k).ne'
        rw [faceLyapunovRatioDiff_apply, ← ht₀_sup n, sub_sub_cancel, mul_div_cancel₀ _ hpk]
      rw [heq]
      have hpt₀_ne : p t₀ ≠ 0 := ((mem_simplexInterior_iff.mp hp).1 t₀).ne'
      have hdiv : Tendsto (fun n ↦ replicatorOrbit ℓ p ε x n t₀ / p t₀) atTop (nhds c₀) := by
        have h := ht₀_conv.div_const (p t₀)
        have hsimp : ((p t₀ / faceWeightSum p α) * (1 + ∑ j ∈ α, p j * L0 j)) / p t₀ = c₀ := by
          dsimp [c₀]
          field_simp [hpt₀_ne]
        rwa [hsimp] at h
      have hLk : L0 k = L ⟨k, hk⟩ := by simp [L0, hk]
      simp only [xStar, hk, ↓reduceIte, hLk]
      exact tendsto_const_nhds.mul (hdiv.sub (hL ⟨k, hk⟩))
    · have heq : (fun n ↦ replicatorOrbit ℓ p ε x n k) = fun _ ↦ 0 := by
        ext n
        have hnsupp := supportFinset_replicatorOrbit hp hℓ hε_neg hε_mu hx n
        have hk' : k ∉ supportFinset (replicatorOrbit ℓ p ε x n) := by rwa [hnsupp]
        rwa [mem_supportFinset_iff, not_not] at hk'
      rw [heq]
      simp [xStar, hk]
  have hxStar_mem : xStar ∈ simplexSet m :=
    (isClosed_simplexSet m).mem_of_tendsto horbit_conv
      (Eventually.of_forall fun n ↦ replicatorOrbit_mem_simplexSet hp hℓ hε_neg hε_mu hx n)
  obtain ⟨k₀, hk₀α, hk₀⟩ := Finset.exists_min_image α (fun i ↦ x i / p i) hα
  have hsep : ∀ n : ℕ, ∀ j ∈ α, x k₀ / p k₀ ≤ replicatorOrbit ℓ p ε x n j / p j := by
    intro n
    induction n with
    | zero =>
      intro j hj
      rw [replicatorOrbit_zero]
      exact hk₀ j hj
    | succ n ih =>
      intro j hj
      set y := replicatorOrbit ℓ p ε x n
      have hyS := replicatorOrbit_mem_simplexSet hp hℓ hε_neg hε_mu hx n
      have hysupp : supportFinset y = α :=
        supportFinset_replicatorOrbit hp hℓ hε_neg hε_mu hx n
      obtain ⟨k₁, hk₁α, hk₁⟩ := Finset.exists_min_image α (fun i ↦ y i / p i) hα
      have hsum_nonneg : 0 ≤ ∑ i, y i * (ℓ (y i / p i) - ℓ (y k₁ / p k₁)) := by
        refine Finset.sum_nonneg fun i _ ↦ ?_
        by_cases hi : i ∈ α
        · exact mul_nonneg ((mem_simplexSet_iff.mp hyS).1 i)
            (sub_nonneg.mpr ((isSynapticDamageFnOn_iff.mp hℓ).2.1.monotoneOn
              (div_weight_mem_Icc hp hyS k₁) (div_weight_mem_Icc hp hyS i) (hk₁ i hi)))
        · have hyi0 : y i = 0 := by
            rw [← hysupp, mem_supportFinset_iff, not_not] at hi
            exact hi
          simp [hyi0]
      have hsum1 : ∑ i, y i * (ℓ (y i / p i) - ℓ (y k₁ / p k₁)) =
          (∑ i, y i * ℓ (y i / p i)) - ℓ (y k₁ / p k₁) := by
        simp_rw [mul_sub]
        rw [Finset.sum_sub_distrib, ← Finset.sum_mul, (mem_simplexSet_iff.mp hyS).2, one_mul]
      have hfac : 1 ≤ 1 + ε * (ℓ (y k₁ / p k₁) - ∑ i, y i * ℓ (y i / p i)) := by
        have hrew : ε * (ℓ (y k₁ / p k₁) - ∑ i, y i * ℓ (y i / p i)) =
            (-ε) * ((∑ i, y i * ℓ (y i / p i)) - ℓ (y k₁ / p k₁)) := by ring
        rw [hrew, ← hsum1]
        linarith [mul_nonneg (neg_nonneg.mpr hε_neg.le) hsum_nonneg]
      have hyk₁_nonneg : 0 ≤ y k₁ / p k₁ := (div_weight_mem_Icc hp hyS k₁).1
      have hstep_k₁ : y k₁ / p k₁ ≤ replicatorStep ℓ p ε y k₁ / p k₁ := by
        rw [replicatorStep_apply]
        have hdiv_eq : y k₁ * (1 + ε * (ℓ (y k₁ / p k₁) - ∑ i, y i * ℓ (y i / p i))) / p k₁ =
            (y k₁ / p k₁) * (1 + ε * (ℓ (y k₁ / p k₁) - ∑ i, y i * ℓ (y i / p i))) := by ring
        rw [hdiv_eq]
        exact le_mul_of_one_le_right hyk₁_nonneg hfac
      have hstep_jk₁ : replicatorStep ℓ p ε y k₁ / p k₁ ≤ replicatorStep ℓ p ε y j / p j :=
        sub_nonneg.mp ((le_ratio_sub_replicatorStep_iff hp hℓ hε_neg hε_mu hyS j k₁).mpr
          (sub_nonneg.mpr (hk₁ j hj)))
      rw [replicatorOrbit_succ]
      exact (ih k₁ hk₁α).trans (hstep_k₁.trans hstep_jk₁)
  have hxStar_supp : supportFinset xStar = α := by
    ext j
    rw [mem_supportFinset_iff]
    by_cases hj : j ∈ α
    · simp only [hj, iff_true]
      have hδ : 0 < x k₀ / p k₀ := by
        have hk₀_ne : x k₀ ≠ 0 := by
          rw [mem_supportFinset_iff] at hk₀α
          exact hk₀α
        exact div_pos
          (lt_of_le_of_ne ((mem_simplexSet_iff.mp hx).1 k₀) hk₀_ne.symm)
          ((mem_simplexInterior_iff.mp hp).1 k₀)
      have hlim_j : Tendsto (fun n ↦ replicatorOrbit ℓ p ε x n j) atTop (nhds (xStar j)) :=
        (tendsto_pi_nhds.mp horbit_conv) j
      have hbound : ∀ n, (x k₀ / p k₀) * p j ≤ replicatorOrbit ℓ p ε x n j := fun n ↦
        (le_div_iff₀ ((mem_simplexInterior_iff.mp hp).1 j)).mp (hsep n j hj)
      have hpos : 0 < xStar j :=
        lt_of_lt_of_le (mul_pos hδ ((mem_simplexInterior_iff.mp hp).1 j))
          (ge_of_tendsto' hlim_j hbound)
      exact hpos.ne'
    · simp [xStar, hj]
  have hfix : replicatorStep ℓ p ε xStar = xStar := by
    have h1 : Tendsto (fun n ↦ replicatorOrbit ℓ p ε x (n + 1)) atTop (nhds xStar) :=
      horbit_conv.comp (tendsto_add_atTop_nat 1)
    have h2 : Tendsto (fun n ↦ replicatorStep ℓ p ε (replicatorOrbit ℓ p ε x n)) atTop
        (nhds (replicatorStep ℓ p ε xStar)) :=
      ((replicatorStep_continuousOn ε hp hℓ) xStar hxStar_mem).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ horbit_conv
          (Eventually.of_forall fun n ↦ replicatorOrbit_mem_simplexSet hp hℓ hε_neg hε_mu hx n))
    simp_rw [replicatorOrbit_succ] at h1
    exact tendsto_nhds_unique h2 h1
  have hxStar_eq : xStar = faceDistribution p α :=
    fixedPoint_eq_faceDistribution hp hℓ hε_neg hxStar_mem hα hxStar_supp hfix
  rwa [hxStar_eq] at horbit_conv

/-- Proposition 5 (interior case): every trajectory of $\mathcal{R}$ starting at
$\mathbf{x} \in \mathrm{int}\mathbb{S}^{m-1}$ converges to the unique neurotransmitters-synapses
optimum $\mathbf{p}$. -/
theorem replicatorOrbit_tendsto_simplexInterior {m : ℕ} [NeZero m] {p x : Fin m → ℝ}
    {ℓ : ℝ → ℝ} {ε : ℝ} (hp : p ∈ simplexInterior m)
    (hℓ : IsSynapticDamageFnOn (Set.Icc 0 (maxInvWeight p)) ℓ)
    (hε_neg : ε < 0) (hε_mu : -(maxMarginalDamage ℓ p)⁻¹ < ε)
    (hx : x ∈ simplexInterior m) :
    Tendsto (replicatorOrbit ℓ p ε x) atTop (nhds p) := by
  have hxS := simplexInterior_subset_simplexSet m hx
  have h := replicatorOrbit_tendsto_faceDistribution hp hℓ hε_neg hε_mu hxS
  rwa [(mem_simplexInterior_iff_supportFinset_eq_univ hxS).mp hx,
    faceDistribution_univ (simplexInterior_subset_simplexSet m hp)] at h

/-! ### Extremal Ratio Separation and $\ell^1$-Distance Sandwich (Proposition 6) -/

private lemma inf_ratio_le_one_le_sup_ratio {m : ℕ} [NeZero m] {x y : Fin m → ℝ}
    (hx : x ∈ simplexSet m) (hy : y ∈ simplexInterior m) :
    (Finset.univ.inf' Finset.univ_nonempty fun k ↦ x k / y k) ≤ 1 ∧
      1 ≤ (Finset.univ.sup' Finset.univ_nonempty fun k ↦ x k / y k) := by
  obtain ⟨_, hxsum⟩ := mem_simplexSet_iff.mp hx
  obtain ⟨hypos, hysum⟩ := mem_simplexInterior_iff.mp hy
  refine ⟨?_, ?_⟩
  · by_contra hgt
    push Not at hgt
    have hlt_coord : ∀ k, y k < x k := fun k ↦ (one_lt_div (hypos k)).mp
      (hgt.trans_le (Finset.inf'_le (fun i ↦ x i / y i) (Finset.mem_univ k)))
    have hsum_lt : ∑ k, y k < ∑ k, x k :=
      Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun k _ ↦ hlt_coord k
    linarith
  · by_contra hlt
    push Not at hlt
    have hlt_coord : ∀ k, x k < y k := fun k ↦ (div_lt_one (hypos k)).mp
      ((Finset.le_sup' (fun i ↦ x i / y i) (Finset.mem_univ k)).trans_lt hlt)
    have hsum_lt : ∑ k, x k < ∑ k, y k :=
      Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun k _ ↦ hlt_coord k
    linarith

/-- Proposition 6$(i)$: for distinct $\mathbf{x} \in \mathbb{S}^{m-1}$ and
$\mathbf{y} \in \mathrm{int}\mathbb{S}^{m-1}$,
$\min_k (x_k / y_k) < 1 < \max_k (x_k / y_k)$. -/
theorem min_ratio_lt_one_lt_max_ratio {m : ℕ} [NeZero m] {x y : Fin m → ℝ}
    (hx : x ∈ simplexSet m) (hy : y ∈ simplexInterior m) (hne : x ≠ y) :
    (Finset.univ.inf' Finset.univ_nonempty fun k ↦ x k / y k) < 1 ∧
      1 < (Finset.univ.sup' Finset.univ_nonempty fun k ↦ x k / y k) := by
  obtain ⟨_, hxsum⟩ := mem_simplexSet_iff.mp hx
  obtain ⟨hypos, hysum⟩ := mem_simplexInterior_iff.mp hy
  have hk₀ : ∃ k₀, x k₀ ≠ y k₀ := by
    by_contra hall
    push Not at hall
    exact hne (funext hall)
  obtain ⟨k₀, hk₀_ne⟩ := hk₀
  refine ⟨?_, ?_⟩
  · by_contra hge
    push Not at hge
    have hge_coord : ∀ k, y k ≤ x k := fun k ↦ (one_le_div (hypos k)).mp
      (hge.trans (Finset.inf'_le (fun i ↦ x i / y i) (Finset.mem_univ k)))
    have hgt_k₀ : y k₀ < x k₀ := lt_of_le_of_ne (hge_coord k₀) hk₀_ne.symm
    have hsum_lt : ∑ k, y k < ∑ k, x k :=
      Finset.sum_lt_sum (fun k _ ↦ hge_coord k) ⟨k₀, Finset.mem_univ k₀, hgt_k₀⟩
    linarith
  · by_contra hle
    push Not at hle
    have hle_coord : ∀ k, x k ≤ y k := fun k ↦ (div_le_one (hypos k)).mp
      ((Finset.le_sup' (fun i ↦ x i / y i) (Finset.mem_univ k)).trans hle)
    have hlt_k₀ : x k₀ < y k₀ := lt_of_le_of_ne (hle_coord k₀) hk₀_ne
    have hsum_lt : ∑ k, x k < ∑ k, y k :=
      Finset.sum_lt_sum (fun k _ ↦ hle_coord k) ⟨k₀, Finset.mem_univ k₀, hlt_k₀⟩
    linarith

/-- Proposition 6$(ii)$: two-sided $\ell^1$-distance comparison
$(\min_k y_k)(\max_k \frac{x_k}{y_k} - \min_k \frac{x_k}{y_k}) \le \|\mathbf{x} - \mathbf{y}\|_1
\le m (\max_k \frac{x_k}{y_k} - \min_k \frac{x_k}{y_k})$ for $\mathbf{x} \in \mathbb{S}^{m-1}$
and $\mathbf{y} \in \mathrm{int}\mathbb{S}^{m-1}$. -/
theorem l1Dist_sandwich {m : ℕ} [NeZero m] {x y : Fin m → ℝ}
    (hx : x ∈ simplexSet m) (hy : y ∈ simplexInterior m) :
    minWeight y *
        ((Finset.univ.sup' Finset.univ_nonempty fun k ↦ x k / y k) -
          (Finset.univ.inf' Finset.univ_nonempty fun k ↦ x k / y k)) ≤ l1Dist x y ∧
      l1Dist x y ≤ (m : ℝ) *
        ((Finset.univ.sup' Finset.univ_nonempty fun k ↦ x k / y k) -
          (Finset.univ.inf' Finset.univ_nonempty fun k ↦ x k / y k)) := by
  obtain ⟨hypos, _⟩ := mem_simplexInterior_iff.mp hy
  obtain ⟨hinf_le, hle_sup⟩ := inf_ratio_le_one_le_sup_ratio hx hy
  set rmax : ℝ := Finset.univ.sup' Finset.univ_nonempty fun k ↦ x k / y k
  set rmin : ℝ := Finset.univ.inf' Finset.univ_nonempty fun k ↦ x k / y k
  have habs_rewrite : ∀ k, |x k - y k| = y k * |x k / y k - 1| := by
    intro k
    have hyk : y k ≠ 0 := (hypos k).ne'
    have hsub : x k - y k = y k * (x k / y k - 1) := by field_simp [hyk]
    rw [hsub, abs_mul, abs_of_pos (hypos k)]
  refine ⟨?_, ?_⟩
  · obtain ⟨kmax, _, hkmax⟩ := Finset.exists_max_image Finset.univ (fun i ↦ x i / y i)
      Finset.univ_nonempty
    obtain ⟨kmin, _, hkmin⟩ := Finset.exists_min_image Finset.univ (fun i ↦ x i / y i)
      Finset.univ_nonempty
    have hrmax : x kmax / y kmax = rmax :=
      le_antisymm (Finset.le_sup' (fun i ↦ x i / y i) (Finset.mem_univ kmax))
        (Finset.sup'_le Finset.univ_nonempty (fun i ↦ x i / y i)
          fun i _ ↦ hkmax i (Finset.mem_univ i))
    have hrmin : x kmin / y kmin = rmin :=
      le_antisymm
        (Finset.le_inf' Finset.univ_nonempty (fun i ↦ x i / y i)
          fun i _ ↦ hkmin i (Finset.mem_univ i))
        (Finset.inf'_le (fun i ↦ x i / y i) (Finset.mem_univ kmin))
    by_cases hkk : kmax = kmin
    · have hgap0 : rmax - rmin = 0 := by
        rw [← hrmax, ← hrmin, hkk, sub_self]
      rw [hgap0, mul_zero, l1Dist_def]
      exact Finset.sum_nonneg fun k _ ↦ abs_nonneg _
    · have hlow1 : ∑ k, minWeight y * |x k / y k - 1| ≤ l1Dist x y := by
        rw [l1Dist_def]
        refine Finset.sum_le_sum fun k _ ↦ ?_
        rw [habs_rewrite k]
        exact mul_le_mul_of_nonneg_right (minWeight_le y k) (abs_nonneg _)
      have hlow2 : minWeight y * |x kmax / y kmax - 1| + minWeight y * |x kmin / y kmin - 1| ≤
          ∑ k, minWeight y * |x k / y k - 1| :=
        Finset.add_le_sum (f := fun k ↦ minWeight y * |x k / y k - 1|)
          (fun k _ ↦ mul_nonneg (minWeight_pos hy).le (abs_nonneg _))
          (Finset.mem_univ kmax) (Finset.mem_univ kmin) hkk
      have hgap : minWeight y * (rmax - rmin) =
          minWeight y * |x kmax / y kmax - 1| + minWeight y * |x kmin / y kmin - 1| := by
        rw [hrmax, hrmin, abs_of_nonneg (sub_nonneg.mpr hle_sup),
          abs_of_nonpos (sub_nonpos.mpr hinf_le)]
        ring
      linarith
  · rw [l1Dist_def]
    have hterm : ∀ k, |x k - y k| ≤ rmax - rmin := by
      intro k
      rw [habs_rewrite k]
      have hbound : |x k / y k - 1| ≤ rmax - rmin := by
        rw [abs_le]
        have hk_min : rmin ≤ x k / y k :=
          Finset.inf'_le (fun i ↦ x i / y i) (Finset.mem_univ k)
        have hk_max : x k / y k ≤ rmax :=
          Finset.le_sup' (fun i ↦ x i / y i) (Finset.mem_univ k)
        exact ⟨by linarith, by linarith⟩
      have hyk_le_one : y k ≤ 1 :=
        coord_le_one_of_mem_simplexSet (simplexInterior_subset_simplexSet m hy) k
      exact (mul_le_of_le_one_left (abs_nonneg _) hyk_le_one).trans hbound
    calc
      ∑ k : Fin m, |x k - y k| ≤ ∑ _k : Fin m, (rmax - rmin) :=
        Finset.sum_le_sum fun k _ ↦ hterm k
      _ = (m : ℝ) * (rmax - rmin) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

end Papers.arxiv_2406_06726
