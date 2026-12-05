module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alon Drory, "Pair Space in Classical
   Mechanics II. N-Body Central Configurations", arXiv:2410.14736 (v1),
   https://arxiv.org/abs/2410.14736v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_14736.PairSpace
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

import Mathlib.Topology.Order.IntermediateValue

/-!
# Three-Body Newtonian Collinear Central Configurations

Formalizes the three-body collinear central-configuration theory summarized in Section 3 of Alon
Drory, *Pair Space in Classical Mechanics II. N-Body
Central Configurations* (`arXiv:2410.14736v1`):

- **Sequential collinear parameterization**: `IsSequentialCollinear` (polymorphic in `{N : ℕ}`
  for reuse in the $N$-body collinear analysis), `IsSequentialCollinear.isCollisionFree`,
  `IsSequentialCollinear.collinear`, and `threeBodyCollinear_ratio_eq`.
- **Euler collinear function and central-configuration equivalence**: `eulerCollinearFn` and
  `isCentralConfig_fin_three_collinear_iff` proving equivalence with
  `Dynamics.IsCentralConfig`.
- **Monotonicity, boundary limits, unique root, and Euler quintic**: `eulerCollinearFn_eq_mass_sum`,
  `strictMonoOn_eulerCollinearFn`, `continuousOn_eulerCollinearFn_Ioi`,
  `tendsto_eulerCollinearFn_atTop`, `tendsto_eulerCollinearFn_nhdsGT_zero`,
  `existsUnique_pos_eulerCollinearFn_eq_zero`, and `eulerQuinticPoly` with
  `mul_eulerCollinearFn_eq_eulerQuinticPoly`.
- **Quartic bounds and non-vacuity**: `sigmaQuartic`, `tauQuartic`, reciprocal roots
  `sigmaRoot = 1 / tauRoot`, sign evaluations at $1$, $\sqrt{m_3/m_1}$, $\tau_1$, and $\sigma_3$,
  all four root-location bounds (`threeBodyCollinear_bound_one` through
  `threeBodyCollinear_bound_four`), and `threeBodyCollinear_unit_masses_nonvacuity` on
  `m = ![1, 1, 1]`.

## Source correspondence

From `main.tex` (`arXiv:2410.14736v1`):
- Sec. 3: `\label{coll1}` (`IsSequentialCollinear`,
  `threeBodyCollinear_ratio_eq`), `\label{Ex}` (`eulerCollinearFn`,
  `isCentralConfig_fin_three_collinear_iff`), `\label{Elimits}` (`strictMonoOn_eulerCollinearFn`,
  `tendsto_eulerCollinearFn_atTop`, `tendsto_eulerCollinearFn_nhdsGT_zero`,
  `existsUnique_pos_eulerCollinearFn_eq_zero`), quintic equivalence (`eulerQuinticPoly`,
  `mul_eulerCollinearFn_eq_eulerQuinticPoly`), quartic equations (`sigmaQuartic`, `tauQuartic`,
  `tauRoot`, `sigmaRoot`, `sigmaRoot_eq_inv_tauRoot`), and all four bounds
  (`threeBodyCollinear_bound_one`–`threeBodyCollinear_bound_four`).
-/

public section

namespace Papers.arxiv_2410_14736

/-! ### Sequential collinear parameterization -/

section SequentialCollinear

/-- A configuration `r : Fin N → EuclideanSpace ℝ (Fin 3)` is sequentially collinear if the
bodies lie along a directed line with unit direction `u` in strictly increasing order. -/
def IsSequentialCollinear {N : ℕ} (r : Fin N → EuclideanSpace ℝ (Fin 3)) : Prop :=
  ∃ (u p₀ : EuclideanSpace ℝ (Fin 3)) (c : Fin N → ℝ),
    ‖u‖ = 1 ∧ StrictMono c ∧ ∀ k, r k - p₀ = c k • u

lemma isSequentialCollinear_def {N : ℕ} (r : Fin N → EuclideanSpace ℝ (Fin 3)) :
    IsSequentialCollinear r =
      ∃ (u p₀ : EuclideanSpace ℝ (Fin 3)) (c : Fin N → ℝ),
        ‖u‖ = 1 ∧ StrictMono c ∧ ∀ k, r k - p₀ = c k • u := by rfl

@[simp, grind =]
lemma isSequentialCollinear_iff {N : ℕ} {r : Fin N → EuclideanSpace ℝ (Fin 3)} :
    IsSequentialCollinear r ↔
      ∃ (u p₀ : EuclideanSpace ℝ (Fin 3)) (c : Fin N → ℝ),
        ‖u‖ = 1 ∧ StrictMono c ∧ ∀ k, r k - p₀ = c k • u := by rfl

/-- When `N` is nonzero, sequential collinearity can be centered at `r 0` with `c 0 = 0`. -/
theorem isSequentialCollinear_iff_sub_zero {N : ℕ} [NeZero N]
    {r : Fin N → EuclideanSpace ℝ (Fin 3)} :
    IsSequentialCollinear r ↔
      ∃ (u : EuclideanSpace ℝ (Fin 3)) (c : Fin N → ℝ),
        ‖u‖ = 1 ∧ StrictMono c ∧ c 0 = 0 ∧ ∀ k, r k - r 0 = c k • u := by
  constructor
  · rintro ⟨u, p₀, c, hu, hc, hrc⟩
    refine ⟨u, fun k ↦ c k - c 0, hu, fun a b hab ↦ sub_lt_sub_right (hc hab) (c 0),
      sub_self (c 0), fun k ↦ ?_⟩
    calc r k - r 0 = (r k - p₀) - (r 0 - p₀) := by abel
      _ = c k • u - c 0 • u := by rw [hrc k, hrc 0]
      _ = (c k - c 0) • u := (sub_smul (c k) (c 0) u).symm
  · rintro ⟨u, c, hu, hc, _, hrc⟩
    exact ⟨u, r 0, c, hu, hc, hrc⟩

/-- Any sequentially collinear configuration admits pairwise coordinate differences
`pairPos r i j = (c i - c j) • u` along a unit vector `u` with strictly increasing `c`. -/
theorem IsSequentialCollinear.exists_pairPos_eq {N : ℕ}
    {r : Fin N → EuclideanSpace ℝ (Fin 3)} (hr : IsSequentialCollinear r) :
    ∃ (u : EuclideanSpace ℝ (Fin 3)) (c : Fin N → ℝ),
      ‖u‖ = 1 ∧ StrictMono c ∧ ∀ i j, pairPos r i j = (c i - c j) • u := by
  rcases hr with ⟨u, p₀, c, hu, hc, hrc⟩
  refine ⟨u, c, hu, hc, fun i j ↦ ?_⟩
  calc pairPos r i j = (r i - p₀) - (r j - p₀) := by rw [pairPos_apply]; abel
    _ = c i • u - c j • u := by rw [hrc i, hrc j]
    _ = (c i - c j) • u := (sub_smul (c i) (c j) u).symm

/-- Every sequentially collinear configuration is collision-free. -/
theorem IsSequentialCollinear.isCollisionFree {N : ℕ}
    {r : Fin N → EuclideanSpace ℝ (Fin 3)} (hr : IsSequentialCollinear r) :
    Dynamics.IsCollisionFree r := by
  rcases hr with ⟨u, p₀, c, hu, hc, hrc⟩
  have hu0 : u ≠ 0 := by
    intro h
    rw [h, norm_zero] at hu
    exact zero_ne_one hu
  rw [Dynamics.isCollisionFree_iff]
  intro i j hij hrij
  have hsub : (c i - c j) • u = 0 := by
    rw [sub_smul, ← hrc i, ← hrc j, hrij, sub_self]
  rcases smul_eq_zero.mp hsub with hcij | h0
  · exact hij (hc.injective (sub_eq_zero.mp hcij))
  · exact hu0 h0

/-- Every sequentially collinear configuration lies on an affine line (`Collinear ℝ`). -/
theorem IsSequentialCollinear.collinear {N : ℕ}
    {r : Fin N → EuclideanSpace ℝ (Fin 3)} (hr : IsSequentialCollinear r) :
    Collinear ℝ (Set.range r) := by
  rcases hr with ⟨u, p₀, c, _, _, hrc⟩
  rw [collinear_iff_exists_forall_eq_smul_vadd]
  refine ⟨p₀, u, ?_⟩
  rintro p ⟨k, rfl⟩
  refine ⟨c k, ?_⟩
  rw [vadd_eq_add, ← hrc k, sub_add_cancel]

/-- Three-body sequential collinear parameterization: with
$\alpha = \|\bm{q}_{12}\| / \|\bm{q}_{01}\| > 0$, we have $\bm{q}_{12} = \alpha \bm{q}_{01}$
and $\bm{q}_{20} = -(1 + \alpha)\bm{q}_{01}$. -/
theorem threeBodyCollinear_ratio_eq {r : Fin 3 → EuclideanSpace ℝ (Fin 3)}
    (hr : IsSequentialCollinear r) :
    let α := ‖pairPos r 1 2‖ / ‖pairPos r 0 1‖
    0 < α ∧ pairPos r 1 2 = α • pairPos r 0 1 ∧
      pairPos r 2 0 = -(1 + α) • pairPos r 0 1 := by
  intro α
  rcases hr.exists_pairPos_eq with ⟨u, c, hu, hc, hpair⟩
  have hd1 : 0 < c 1 - c 0 := sub_pos.mpr (hc (by decide : (0 : Fin 3) < 1))
  have hd2 : 0 < c 2 - c 1 := sub_pos.mpr (hc (by decide : (1 : Fin 3) < 2))
  have hn01 : ‖pairPos r 0 1‖ = c 1 - c 0 := by
    rw [hpair 0 1, norm_smul, hu, mul_one, Real.norm_eq_abs, abs_eq_neg_self.mpr (by linarith)]
    ring
  have hn12 : ‖pairPos r 1 2‖ = c 2 - c 1 := by
    rw [hpair 1 2, norm_smul, hu, mul_one, Real.norm_eq_abs, abs_eq_neg_self.mpr (by linarith)]
    ring
  have hα_eq : α = (c 2 - c 1) / (c 1 - c 0) := by
    dsimp only [α]
    rw [hn01, hn12]
  refine ⟨?_, ?_, ?_⟩
  · rw [hα_eq]
    exact div_pos hd2 hd1
  · rw [hα_eq, hpair 1 2, hpair 0 1, smul_smul]
    congr 1
    field_simp [hd1.ne']
    ring
  · rw [hα_eq, hpair 2 0, hpair 0 1, smul_smul]
    congr 1
    field_simp [hd1.ne']
    ring

end SequentialCollinear

/-! ### Euler collinear function and bridge to central configurations -/

section EulerFunction

/-- Euler's collinear central-configuration function $E(x)$:
$E(x) = (m_1 + m_2 + m_3)(x - x^{-2}) + (m_1 - m_3 x)(1 + x^{-2} - (1 + x)^{-2})$. -/
noncomputable def eulerCollinearFn (m₁ m₂ m₃ x : ℝ) : ℝ :=
  (m₁ + m₂ + m₃) * (x - 1 / x ^ 2) + (m₁ - m₃ * x) * (1 + 1 / x ^ 2 - 1 / (1 + x) ^ 2)

lemma eulerCollinearFn_def (m₁ m₂ m₃ x : ℝ) :
    eulerCollinearFn m₁ m₂ m₃ x =
      (m₁ + m₂ + m₃) * (x - 1 / x ^ 2) +
        (m₁ - m₃ * x) * (1 + 1 / x ^ 2 - 1 / (1 + x) ^ 2) := by rfl

@[simp, grind =]
lemma eulerCollinearFn_apply (m₁ m₂ m₃ x : ℝ) :
    eulerCollinearFn m₁ m₂ m₃ x =
      (m₁ + m₂ + m₃) * (x - (x ^ 2)⁻¹) +
        (m₁ - m₃ * x) * (1 + (x ^ 2)⁻¹ - ((1 + x) ^ 2)⁻¹) := by
  simp only [eulerCollinearFn_def, one_div]

/-- Algebraic decomposition `eulerCollinearFn_eq_mass_sum` separating $E(x)$ into three
manifestly monotone terms weighted by $m_1$, $m_2$, and $m_3$. -/
theorem eulerCollinearFn_eq_mass_sum (m₁ m₂ m₃ : ℝ) {x : ℝ} (hx0 : x ≠ 0) (hx1 : x ≠ -1) :
    eulerCollinearFn m₁ m₂ m₃ x =
      m₁ * (x + 1 - 1 / (1 + x) ^ 2) + m₂ * (x - 1 / x ^ 2) +
        m₃ * (-(1 / x ^ 2 + 1 / (x * (1 + x)) + 1 / (1 + x) ^ 2)) := by
  have hx1' : 1 + x ≠ 0 := by intro h; apply hx1; linarith
  rw [eulerCollinearFn_def]
  field_simp [hx0, hx1']
  ring

private lemma fin_three_collinear_scalar_iff {a b c α : ℝ} (hb : 0 < b)
    (hc : 0 < c) (hα : 0 < α) :
    (∃ L : ℝ,
      (b + c * (1 + α)) * L = b + c / (1 + α) ^ 2 ∧
      (c * α - a) * L = c / α ^ 2 - a ∧
      (a * (1 + α) + b * α) * L = a / (1 + α) ^ 2 + b / α ^ 2) ↔
    eulerCollinearFn a b c α = 0 := by
  have hα0 : α ≠ 0 := hα.ne'
  have hα1 : 1 + α ≠ 0 := by linarith
  have hden0 : 0 < b + c * (1 + α) := by nlinarith
  have hid_sum : ∀ L : ℝ,
      a * ((b + c * (1 + α)) * L - (b + c / (1 + α) ^ 2)) +
        b * ((c * α - a) * L - (c / α ^ 2 - a)) +
        c * ((a / (1 + α) ^ 2 + b / α ^ 2) - (a * (1 + α) + b * α) * L) = 0 := by
    intro L
    field_simp [hα0, hα1]
    ring
  have hid_euler : ∀ L : ℝ,
      (a * (1 + α) + b * α) * ((b + c * (1 + α)) * L - (b + c / (1 + α) ^ 2)) +
        (b + c * (1 + α)) *
          ((a / (1 + α) ^ 2 + b / α ^ 2) - (a * (1 + α) + b * α) * L) =
        -(b * eulerCollinearFn a b c α) := by
    intro L
    rw [eulerCollinearFn_def]
    field_simp [hα0, hα1]
    ring
  constructor
  · rintro ⟨L, hL0, _, hL2⟩
    have h0 := hid_euler L
    rw [sub_eq_zero.mpr hL0, sub_eq_zero.mpr hL2.symm, mul_zero, mul_zero, add_zero] at h0
    have hbE : b * eulerCollinearFn a b c α = 0 := by linarith
    exact (mul_eq_zero.mp hbE).resolve_left hb.ne'
  · intro hE
    let L := (b + c / (1 + α) ^ 2) / (b + c * (1 + α))
    refine ⟨L, ?_, ?_, ?_⟩
    · dsimp only [L]
      exact mul_div_cancel₀ _ hden0.ne'
    · have hL0 : (b + c * (1 + α)) * L - (b + c / (1 + α) ^ 2) = 0 :=
        sub_eq_zero.mpr (mul_div_cancel₀ _ hden0.ne')
      have hL2 : (a / (1 + α) ^ 2 + b / α ^ 2) - (a * (1 + α) + b * α) * L = 0 := by
        have h1 := hid_euler L
        rw [hE, mul_zero, neg_zero, hL0, mul_zero, zero_add, mul_eq_zero] at h1
        exact h1.resolve_left hden0.ne'
      have h1 := hid_sum L
      rw [hL0, hL2, mul_zero, zero_add, mul_zero, add_zero, mul_eq_zero] at h1
      exact sub_eq_zero.mp (h1.resolve_left hb.ne')
    · have hL0 : (b + c * (1 + α)) * L - (b + c / (1 + α) ^ 2) = 0 :=
        sub_eq_zero.mpr (mul_div_cancel₀ _ hden0.ne')
      have h1 := hid_euler L
      rw [hE, mul_zero, neg_zero, hL0, mul_zero, zero_add, mul_eq_zero] at h1
      exact (sub_eq_zero.mp (h1.resolve_left hden0.ne')).symm

/-- A sequentially collinear three-body configuration of positive masses is a central configuration
if and only if the ratio $\alpha = \|\bm{q}_{12}\| / \|\bm{q}_{01}\|$ is a zero of
`eulerCollinearFn (m 0) (m 1) (m 2)`. -/
theorem isCentralConfig_fin_three_collinear_iff {m : Fin 3 → ℝ} (hm : ∀ k, 0 < m k)
    {r : Fin 3 → EuclideanSpace ℝ (Fin 3)} (hr : IsSequentialCollinear r) :
    Dynamics.IsCentralConfig m r ↔
      eulerCollinearFn (m 0) (m 1) (m 2) (‖pairPos r 1 2‖ / ‖pairPos r 0 1‖) = 0 := by
  set α := ‖pairPos r 1 2‖ / ‖pairPos r 0 1‖
  obtain ⟨hα, hq12, hq20⟩ := threeBodyCollinear_ratio_eq hr
  set q := pairPos r 0 1
  set d := ‖q‖
  have hcf : Dynamics.IsCollisionFree r := hr.isCollisionFree
  have hq_ne : q ≠ 0 := pairPos_ne_zero_of_isCollisionFree hcf (by decide : (0 : Fin 3) ≠ 1)
  have hd_pos : 0 < d := norm_pos_iff.mpr hq_ne
  have hd_ne : d ≠ 0 := hd_pos.ne'
  have hα0 : α ≠ 0 := hα.ne'
  have hα1 : 1 + α ≠ 0 := by linarith
  have hM_pos : 0 < Dynamics.totalMass m := Dynamics.totalMass_pos (by decide : 0 < 3) hm
  have hM_ne : Dynamics.totalMass m ≠ 0 := hM_pos.ne'
  have hn01 : ‖r 0 - r 1‖ = d := by rw [← pairPos_apply]
  have hn10 : ‖r 1 - r 0‖ = d := by rw [norm_sub_rev, hn01]
  have hn12 : ‖r 1 - r 2‖ = α * d := by
    calc ‖r 1 - r 2‖ = ‖pairPos r 1 2‖ := by rw [pairPos_apply]
      _ = ‖α • q‖ := by rw [hq12]
      _ = α * d := by rw [norm_smul, Real.norm_of_nonneg hα.le]
  have hn21 : ‖r 2 - r 1‖ = α * d := by rw [norm_sub_rev, hn12]
  have hn20 : ‖r 2 - r 0‖ = (1 + α) * d := by
    calc ‖r 2 - r 0‖ = ‖pairPos r 2 0‖ := by rw [pairPos_apply]
      _ = ‖-(1 + α) • q‖ := by rw [hq20]
      _ = (1 + α) * d := by
          rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (by linarith)]
  have hn02 : ‖r 0 - r 2‖ = (1 + α) * d := by rw [norm_sub_rev, hn20]
  have hd01 : r 1 - r 0 = (-1 : ℝ) • q := by
    calc r 1 - r 0 = -pairPos r 0 1 := by rw [pairPos_apply, neg_sub]
      _ = (-1 : ℝ) • q := by rw [neg_one_smul]
  have hd21 : r 2 - r 1 = (-α) • q := by
    calc r 2 - r 1 = -pairPos r 1 2 := by rw [pairPos_apply, neg_sub]
      _ = -(α • q) := by rw [hq12]
      _ = (-α) • q := (neg_smul α q).symm
  have hd02 : r 0 - r 2 = (1 + α) • q := by
    calc r 0 - r 2 = -pairPos r 2 0 := by rw [pairPos_apply, neg_sub]
      _ = -(-(1 + α) • q) := by rw [hq20]
      _ = (1 + α) • q := by rw [neg_smul, neg_neg]
  have hr12 : r 1 - r 2 = α • q := by rw [← pairPos_apply, hq12]
  have hr20 : r 2 - r 0 = (-(1 + α)) • q := by rw [← pairPos_apply, hq20, neg_smul]
  have hr01 : r 0 - r 1 = q := by rw [← pairPos_apply]
  have he0 : ∀ lam : ℝ,
      (∑ j ∈ Finset.univ.erase (0 : Fin 3),
        (m j * (1 / ‖r 0 - r j‖ ^ 3 - lam / Dynamics.totalMass m)) • (r j - r 0)) =
      ((d ^ 3)⁻¹ * ((m 1 + m 2 * (1 + α)) * (lam * d ^ 3 / Dynamics.totalMass m) -
        (m 1 + m 2 / (1 + α) ^ 2))) • q := by
    intro lam
    have hset : Finset.univ.erase (0 : Fin 3) = {1, 2} := by decide
    rw [hset, Finset.sum_pair (by decide : (1 : Fin 3) ≠ 2)]
    rw [hn01, hn02, hd01, hr20, smul_smul, smul_smul, ← add_smul]
    congr 1
    field_simp [hd_ne, hα1, hM_ne]
    ring
  have he1 : ∀ lam : ℝ,
      (∑ j ∈ Finset.univ.erase (1 : Fin 3),
        (m j * (1 / ‖r 1 - r j‖ ^ 3 - lam / Dynamics.totalMass m)) • (r j - r 1)) =
      ((d ^ 3)⁻¹ * ((m 2 * α - m 0) * (lam * d ^ 3 / Dynamics.totalMass m) -
        (m 2 / α ^ 2 - m 0))) • q := by
    intro lam
    have hset : Finset.univ.erase (1 : Fin 3) = {0, 2} := by decide
    rw [hset, Finset.sum_pair (by decide : (0 : Fin 3) ≠ 2)]
    rw [hn10, hn12, hr01, hd21, smul_smul, ← add_smul]
    congr 1
    field_simp [hd_ne, hα0, hM_ne]
    ring
  have he2 : ∀ lam : ℝ,
      (∑ j ∈ Finset.univ.erase (2 : Fin 3),
        (m j * (1 / ‖r 2 - r j‖ ^ 3 - lam / Dynamics.totalMass m)) • (r j - r 2)) =
      ((d ^ 3)⁻¹ * ((m 0 / (1 + α) ^ 2 + m 1 / α ^ 2) -
        (m 0 * (1 + α) + m 1 * α) * (lam * d ^ 3 / Dynamics.totalMass m))) • q := by
    intro lam
    have hset : Finset.univ.erase (2 : Fin 3) = {0, 1} := by decide
    rw [hset, Finset.sum_pair (by decide : (0 : Fin 3) ≠ 1)]
    rw [hn20, hn21, hd02, hr12, smul_smul, smul_smul, ← add_smul]
    congr 1
    field_simp [hd_ne, hα0, hα1, hM_ne]
    ring
  have hcc_iff : Dynamics.IsCentralConfig m r ↔
      ∃ L : ℝ,
        (m 1 + m 2 * (1 + α)) * L = m 1 + m 2 / (1 + α) ^ 2 ∧
        (m 2 * α - m 0) * L = m 2 / α ^ 2 - m 0 ∧
        (m 0 * (1 + α) + m 1 * α) * L = m 0 / (1 + α) ^ 2 + m 1 / α ^ 2 := by
    rw [Dynamics.isCentralConfig_iff]
    constructor
    · rintro ⟨lam, hlam⟩
      rw [Dynamics.isCentralConfigWith_iff_pairwise hM_ne] at hlam
      refine ⟨lam * d ^ 3 / Dynamics.totalMass m, ?_, ?_, ?_⟩
      · have h0 := hlam.2 0
        rw [he0, smul_eq_zero] at h0
        have h0' := (h0.resolve_right hq_ne)
        rw [mul_eq_zero] at h0'
        exact sub_eq_zero.mp (h0'.resolve_left (inv_ne_zero (pow_ne_zero 3 hd_ne)))
      · have h1 := hlam.2 1
        rw [he1, smul_eq_zero] at h1
        have h1' := (h1.resolve_right hq_ne)
        rw [mul_eq_zero] at h1'
        exact sub_eq_zero.mp (h1'.resolve_left (inv_ne_zero (pow_ne_zero 3 hd_ne)))
      · have h2 := hlam.2 2
        rw [he2, smul_eq_zero] at h2
        have h2' := (h2.resolve_right hq_ne)
        rw [mul_eq_zero] at h2'
        exact (sub_eq_zero.mp (h2'.resolve_left (inv_ne_zero (pow_ne_zero 3 hd_ne)))).symm
    · rintro ⟨L, hL0, hL1, hL2⟩
      refine ⟨L * Dynamics.totalMass m / d ^ 3, ?_⟩
      rw [Dynamics.isCentralConfigWith_iff_pairwise hM_ne]
      refine ⟨hcf, fun k ↦ ?_⟩
      have hL_eq : (L * Dynamics.totalMass m / d ^ 3) * d ^ 3 / Dynamics.totalMass m = L := by
        field_simp [hd_ne, hM_ne]
      have hk : k = 0 ∨ k = 1 ∨ k = 2 := by fin_cases k <;> simp
      rcases hk with rfl | rfl | rfl
      · rw [he0, hL_eq, hL0, sub_self, mul_zero, zero_smul]
      · rw [he1, hL_eq, hL1, sub_self, mul_zero, zero_smul]
      · rw [he2, hL_eq, hL2, sub_self, mul_zero, zero_smul]
  exact hcc_iff.trans (fin_three_collinear_scalar_iff (hm 1) (hm 2) hα)

end EulerFunction

/-! ### Monotonicity, limits, unique positive root, and quintic equivalence -/

section MonotonicityAndRoot

/-- `eulerCollinearFn m₁ m₂ m₃` is strictly increasing on `(0, ∞)` whenever the masses are
nonnegative with strictly positive total mass. -/
theorem strictMonoOn_eulerCollinearFn {m₁ m₂ m₃ : ℝ} (hm₁ : 0 ≤ m₁) (hm₂ : 0 ≤ m₂)
    (hm₃ : 0 ≤ m₃) (hM : 0 < m₁ + m₂ + m₃) :
    StrictMonoOn (eulerCollinearFn m₁ m₂ m₃) (Set.Ioi 0) := by
  intro x hx y hy hxy
  have hxpos : 0 < x := hx
  have hypos : 0 < y := hy
  rw [eulerCollinearFn_eq_mass_sum m₁ m₂ m₃ hxpos.ne' (by linarith),
    eulerCollinearFn_eq_mass_sum m₁ m₂ m₃ hypos.ne' (by linarith)]
  have hf1 : x + 1 - 1 / (1 + x) ^ 2 < y + 1 - 1 / (1 + y) ^ 2 := by
    have hsq : (1 + x) ^ 2 < (1 + y) ^ 2 := by nlinarith
    have hdiv : 1 / (1 + y) ^ 2 < 1 / (1 + x) ^ 2 :=
      one_div_lt_one_div_of_lt (by positivity) hsq
    linarith
  have hf2 : x - 1 / x ^ 2 < y - 1 / y ^ 2 := by
    have hsq : x ^ 2 < y ^ 2 := by nlinarith
    have hdiv : 1 / y ^ 2 < 1 / x ^ 2 := one_div_lt_one_div_of_lt (by positivity) hsq
    linarith
  have hf3 : -(1 / x ^ 2 + 1 / (x * (1 + x)) + 1 / (1 + x) ^ 2) <
      -(1 / y ^ 2 + 1 / (y * (1 + y)) + 1 / (1 + y) ^ 2) := by
    have h1 : 1 / y ^ 2 < 1 / x ^ 2 :=
      one_div_lt_one_div_of_lt (by positivity) (by nlinarith)
    have h2 : 1 / (y * (1 + y)) < 1 / (x * (1 + x)) :=
      one_div_lt_one_div_of_lt (by positivity) (by nlinarith)
    have h3 : 1 / (1 + y) ^ 2 < 1 / (1 + x) ^ 2 :=
      one_div_lt_one_div_of_lt (by positivity) (by nlinarith)
    linarith
  have h1le : m₁ * (x + 1 - 1 / (1 + x) ^ 2) ≤ m₁ * (y + 1 - 1 / (1 + y) ^ 2) :=
    mul_le_mul_of_nonneg_left hf1.le hm₁
  have h2le : m₂ * (x - 1 / x ^ 2) ≤ m₂ * (y - 1 / y ^ 2) :=
    mul_le_mul_of_nonneg_left hf2.le hm₂
  have h3le : m₃ * -(1 / x ^ 2 + 1 / (x * (1 + x)) + 1 / (1 + x) ^ 2) ≤
      m₃ * -(1 / y ^ 2 + 1 / (y * (1 + y)) + 1 / (1 + y) ^ 2) :=
    mul_le_mul_of_nonneg_left hf3.le hm₃
  by_cases hm1p : 0 < m₁
  · have hlt := mul_lt_mul_of_pos_left hf1 hm1p
    linarith
  · by_cases hm2p : 0 < m₂
    · have hlt := mul_lt_mul_of_pos_left hf2 hm2p
      linarith
    · have hm3p : 0 < m₃ := by linarith
      have hlt := mul_lt_mul_of_pos_left hf3 hm3p
      linarith

/-- `eulerCollinearFn m₁ m₂ m₃` is continuous on `(0, ∞)`. -/
theorem continuousOn_eulerCollinearFn_Ioi (m₁ m₂ m₃ : ℝ) :
    ContinuousOn (eulerCollinearFn m₁ m₂ m₃) (Set.Ioi 0) := by
  have heq : Set.EqOn (eulerCollinearFn m₁ m₂ m₃)
      (fun x ↦ (m₁ + m₂ + m₃) * (x - 1 / x ^ 2) +
        (m₁ - m₃ * x) * (1 + 1 / x ^ 2 - 1 / (1 + x) ^ 2)) (Set.Ioi 0) :=
    fun _ _ ↦ eulerCollinearFn_def _ _ _ _
  refine ContinuousOn.congr ?_ heq
  refine ContinuousOn.add ?_ ?_
  · refine continuousOn_const.mul (continuousOn_id.sub (continuousOn_const.div ?_ ?_))
    · fun_prop
    · intro x hx; exact pow_ne_zero 2 (Set.mem_Ioi.mp hx).ne'
  · refine (continuousOn_const.sub (continuousOn_const.mul continuousOn_id)).mul ?_
    refine ContinuousOn.sub (continuousOn_const.add (continuousOn_const.div ?_ ?_))
      (continuousOn_const.div ?_ ?_)
    · fun_prop
    · intro x hx; exact pow_ne_zero 2 (Set.mem_Ioi.mp hx).ne'
    · fun_prop
    · intro x hx; exact pow_ne_zero 2 (by linarith [Set.mem_Ioi.mp hx])

/-- Upper limit: $E(x) \to +\infty$ as $x \to +\infty$ whenever
$m_1 + m_2 > 0$. -/
theorem tendsto_eulerCollinearFn_atTop {m₁ m₂ : ℝ} (hm₁₂ : 0 < m₁ + m₂) (m₃ : ℝ) :
    Filter.Tendsto (eulerCollinearFn m₁ m₂ m₃) Filter.atTop Filter.atTop := by
  have heq : ∀ᶠ x in Filter.atTop,
      (m₁ + m₂) * x + (m₁ - m₁ / (1 + x) ^ 2 - m₂ / x ^ 2 -
        m₃ * (1 / x ^ 2 + 1 / (x * (1 + x)) + 1 / (1 + x) ^ 2)) =
      eulerCollinearFn m₁ m₂ m₃ x := by
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with x hx
    rw [eulerCollinearFn_eq_mass_sum m₁ m₂ m₃ hx.ne' (by linarith)]
    ring
  refine Filter.Tendsto.congr' heq ?_
  have hlin : Filter.Tendsto (fun x : ℝ ↦ (m₁ + m₂) * x) Filter.atTop Filter.atTop :=
    Filter.Tendsto.const_mul_atTop hm₁₂ Filter.tendsto_id
  have h1x : Filter.Tendsto (fun x : ℝ ↦ 1 + x) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_mono (fun x : ℝ ↦ by dsimp; linarith) Filter.tendsto_id
  have hinv_x2 : Filter.Tendsto (fun x : ℝ ↦ (1 : ℝ) / x ^ 2) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop (Filter.tendsto_pow_atTop (by decide : 2 ≠ 0))
  have hinv_1x2 : Filter.Tendsto (fun x : ℝ ↦ (1 : ℝ) / (1 + x) ^ 2) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop ((Filter.tendsto_pow_atTop (by decide : 2 ≠ 0)).comp h1x)
  have hinv_x1x : Filter.Tendsto (fun x : ℝ ↦ (1 : ℝ) / (x * (1 + x))) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop (Filter.tendsto_id.atTop_mul_atTop₀ h1x)
  have hconst : Filter.Tendsto (fun x : ℝ ↦ m₁ - m₁ / (1 + x) ^ 2 - m₂ / x ^ 2 -
      m₃ * (1 / x ^ 2 + 1 / (x * (1 + x)) + 1 / (1 + x) ^ 2)) Filter.atTop (nhds m₁) := by
    have hm1_div : Filter.Tendsto (fun x : ℝ ↦ m₁ / (1 + x) ^ 2) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop ((Filter.tendsto_pow_atTop (by decide : 2 ≠ 0)).comp h1x)
    have hm2_div : Filter.Tendsto (fun x : ℝ ↦ m₂ / x ^ 2) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop (Filter.tendsto_pow_atTop (by decide : 2 ≠ 0))
    have hm3_mul : Filter.Tendsto
        (fun x : ℝ ↦ m₃ * (1 / x ^ 2 + 1 / (x * (1 + x)) + 1 / (1 + x) ^ 2))
        Filter.atTop (nhds 0) := by
      simpa using (tendsto_const_nhds (x := m₃)).mul
        ((hinv_x2.add hinv_x1x).add hinv_1x2)
    simpa using (((tendsto_const_nhds (x := m₁)).sub hm1_div).sub hm2_div).sub hm3_mul
  exact hlin.atTop_add hconst

/-- Lower limit: $E(x) \to -\infty$ as $x \to 0^+$ whenever $m_2 + m_3 > 0$. -/
theorem tendsto_eulerCollinearFn_nhdsGT_zero (m₁ : ℝ) {m₂ m₃ : ℝ} (hm₂₃ : 0 < m₂ + m₃) :
    Filter.Tendsto (eulerCollinearFn m₁ m₂ m₃) (nhdsWithin 0 (Set.Ioi 0)) Filter.atBot := by
  have heq : ∀ᶠ x in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      -((m₂ + m₃ + m₃ * (x / (1 + x))) * (1 / x ^ 2)) +
        (m₁ * (x + 1 - 1 / (1 + x) ^ 2) + m₂ * x - m₃ / (1 + x) ^ 2) =
      eulerCollinearFn m₁ m₂ m₃ x := by
    filter_upwards [self_mem_nhdsWithin] with x hx
    have hx0 : x ≠ 0 := (Set.mem_Ioi.mp hx).ne'
    have hx1 : x ≠ -1 := by linarith [Set.mem_Ioi.mp hx]
    have hx1' : 1 + x ≠ 0 := by linarith [Set.mem_Ioi.mp hx]
    rw [eulerCollinearFn_eq_mass_sum m₁ m₂ m₃ hx0 hx1]
    field_simp [hx0, hx1']
    ring
  refine Filter.Tendsto.congr' heq ?_
  have hcoeff : Filter.Tendsto (fun x : ℝ ↦ m₂ + m₃ + m₃ * (x / (1 + x)))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (m₂ + m₃)) := by
    have hcont : ContinuousAt (fun x : ℝ ↦ m₂ + m₃ + m₃ * (x / (1 + x))) 0 := by
      fun_prop (disch := norm_num)
    simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
  have hx2_nhds : Filter.Tendsto (fun x : ℝ ↦ x ^ 2)
      (nhdsWithin 0 (Set.Ioi 0)) (nhdsWithin 0 (Set.Ioi 0)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have hcont : ContinuousAt (fun x : ℝ ↦ x ^ 2) 0 := by fun_prop
      simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with x hx
      exact pow_pos (Set.mem_Ioi.mp hx) 2
  have hinv_x2 : Filter.Tendsto (fun x : ℝ ↦ (1 : ℝ) / x ^ 2)
      (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop := by
    have hcomp := tendsto_inv_nhdsGT_zero.comp hx2_nhds
    simpa only [Function.comp_def, one_div] using hcomp
  have hprod_top : Filter.Tendsto
      (fun x : ℝ ↦ (m₂ + m₃ + m₃ * (x / (1 + x))) * (1 / x ^ 2))
      (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop :=
    Filter.Tendsto.pos_mul_atTop hm₂₃ hcoeff hinv_x2
  have hneg_bot : Filter.Tendsto
      (fun x : ℝ ↦ -((m₂ + m₃ + m₃ * (x / (1 + x))) * (1 / x ^ 2)))
      (nhdsWithin 0 (Set.Ioi 0)) Filter.atBot :=
    Filter.tendsto_neg_atTop_atBot.comp hprod_top
  have htail : Filter.Tendsto
      (fun x : ℝ ↦ m₁ * (x + 1 - 1 / (1 + x) ^ 2) + m₂ * x - m₃ / (1 + x) ^ 2)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (-m₃)) := by
    have hcont : ContinuousAt
        (fun x : ℝ ↦ m₁ * (x + 1 - 1 / (1 + x) ^ 2) + m₂ * x - m₃ / (1 + x) ^ 2) 0 := by
      fun_prop (disch := norm_num)
    simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
  exact hneg_bot.atBot_add htail

/-- Existence and uniqueness of the positive root of `eulerCollinearFn m₁ m₂ m₃` for
$m_1 > 0$, $m_2 \ge 0$, and $m_3 > 0$. -/
theorem existsUnique_pos_eulerCollinearFn_eq_zero {m₁ m₂ m₃ : ℝ} (hm₁ : 0 < m₁) (hm₂ : 0 ≤ m₂)
    (hm₃ : 0 < m₃) :
    ∃! α : ℝ, 0 < α ∧ eulerCollinearFn m₁ m₂ m₃ α = 0 := by
  have hbot : ∀ᶠ x in nhdsWithin (0 : ℝ) (Set.Ioi 0), eulerCollinearFn m₁ m₂ m₃ x ≤ 0 :=
    (tendsto_eulerCollinearFn_nhdsGT_zero m₁ (by linarith)).eventually
      (Filter.eventually_le_atBot (0 : ℝ))
  have htop : ∀ᶠ x in Filter.atTop, 0 ≤ eulerCollinearFn m₁ m₂ m₃ x :=
    (tendsto_eulerCollinearFn_atTop (by linarith) m₃).eventually
      (Filter.eventually_ge_atTop (0 : ℝ))
  obtain ⟨a, ha_le', ha_mem⟩ := (hbot.and self_mem_nhdsWithin).exists
  have ha_pos : 0 < a := Set.mem_Ioi.mp ha_mem
  obtain ⟨b, hb_ge, hab⟩ := (htop.and (Filter.eventually_ge_atTop a)).exists
  have hcont : ContinuousOn (eulerCollinearFn m₁ m₂ m₃) (Set.Icc a b) :=
    (continuousOn_eulerCollinearFn_Ioi m₁ m₂ m₃).mono
      (fun x hx ↦ lt_of_lt_of_le ha_pos hx.1)
  obtain ⟨α, hα_mem, hα_eq⟩ := intermediate_value_Icc hab hcont ⟨ha_le', hb_ge⟩
  have hα_pos : 0 < α := lt_of_lt_of_le ha_pos hα_mem.1
  refine ⟨α, ⟨hα_pos, hα_eq⟩, ?_⟩
  intro β ⟨hβ_pos, hβ_eq⟩
  have hmono := strictMonoOn_eulerCollinearFn hm₁.le hm₂ hm₃.le (by linarith)
  exact hmono.injOn hβ_pos hα_pos (hβ_eq.trans hα_eq.symm)

/-- Fifth-order Euler collinear polynomial obtained by clearing denominators $x^2 (1 + x)^2$
in $E(x)$. -/
def eulerQuinticPoly (m₁ m₂ m₃ x : ℝ) : ℝ :=
  (m₁ + m₂) * x ^ 5 + (3 * m₁ + 2 * m₂) * x ^ 4 + (3 * m₁ + m₂) * x ^ 3 -
    (m₂ + 3 * m₃) * x ^ 2 - (2 * m₂ + 3 * m₃) * x - (m₂ + m₃)

lemma eulerQuinticPoly_def (m₁ m₂ m₃ x : ℝ) :
    eulerQuinticPoly m₁ m₂ m₃ x =
      (m₁ + m₂) * x ^ 5 + (3 * m₁ + 2 * m₂) * x ^ 4 + (3 * m₁ + m₂) * x ^ 3 -
        (m₂ + 3 * m₃) * x ^ 2 - (2 * m₂ + 3 * m₃) * x - (m₂ + m₃) := by rfl

@[simp, grind =]
lemma eulerQuinticPoly_apply (m₁ m₂ m₃ x : ℝ) :
    eulerQuinticPoly m₁ m₂ m₃ x =
      (m₁ + m₂) * x ^ 5 + (3 * m₁ + 2 * m₂) * x ^ 4 + (3 * m₁ + m₂) * x ^ 3 -
        (m₂ + 3 * m₃) * x ^ 2 - (2 * m₂ + 3 * m₃) * x - (m₂ + m₃) := by rfl

/-- Clearing denominators identity $x^2(1 + x)^2 E(x) = \mathrm{eulerQuinticPoly}(x)$ for
$x \ne 0, -1$. -/
theorem mul_eulerCollinearFn_eq_eulerQuinticPoly (m₁ m₂ m₃ : ℝ) {x : ℝ} (hx0 : x ≠ 0)
    (hx1 : x ≠ -1) :
    x ^ 2 * (1 + x) ^ 2 * eulerCollinearFn m₁ m₂ m₃ x = eulerQuinticPoly m₁ m₂ m₃ x := by
  have hx1' : 1 + x ≠ 0 := by intro h; apply hx1; linarith
  rw [eulerCollinearFn_def, eulerQuinticPoly_def]
  field_simp [hx0, hx1']
  ring

/-- For $x > 0$, $E(x) = 0$ if and only if $x$ is a root of the Euler fifth-order polynomial. -/
theorem eulerCollinearFn_eq_zero_iff_eulerQuinticPoly_eq_zero (m₁ m₂ m₃ : ℝ) {x : ℝ}
    (hx : 0 < x) :
    eulerCollinearFn m₁ m₂ m₃ x = 0 ↔ eulerQuinticPoly m₁ m₂ m₃ x = 0 := by
  have hden : x ^ 2 * (1 + x) ^ 2 ≠ 0 := by positivity
  rw [← mul_eulerCollinearFn_eq_eulerQuinticPoly m₁ m₂ m₃ hx.ne' (by linarith),
    mul_eq_zero, or_iff_right hden]

end MonotonicityAndRoot

/-! ### Quartic equations, reciprocal roots, evaluations, and all four bounds -/

section QuarticsAndBounds

/-- Quartic polynomial $c \sigma^2 (1 + \sigma)^2 - 1 - 2\sigma$ defining $\sigma_k$. -/
def sigmaQuartic (c σ : ℝ) : ℝ :=
  c * σ ^ 2 * (1 + σ) ^ 2 - 1 - 2 * σ

lemma sigmaQuartic_def (c σ : ℝ) :
    sigmaQuartic c σ = c * σ ^ 2 * (1 + σ) ^ 2 - 1 - 2 * σ := by rfl

@[simp, grind =]
lemma sigmaQuartic_apply (c σ : ℝ) :
    sigmaQuartic c σ = c * σ ^ 2 * (1 + σ) ^ 2 - 1 - 2 * σ := by rfl

/-- Quartic polynomial $\tau^4 + 2\tau^3 - c(1 + \tau)^2$ defining $\tau_k$. -/
def tauQuartic (c τ : ℝ) : ℝ :=
  τ ^ 4 + 2 * τ ^ 3 - c * (1 + τ) ^ 2

lemma tauQuartic_def (c τ : ℝ) :
    tauQuartic c τ = τ ^ 4 + 2 * τ ^ 3 - c * (1 + τ) ^ 2 := by rfl

@[simp, grind =]
lemma tauQuartic_apply (c τ : ℝ) :
    tauQuartic c τ = τ ^ 4 + 2 * τ ^ 3 - c * (1 + τ) ^ 2 := by rfl

/-- Factored form $\tau^4 + 2\tau^3 - c(1+\tau)^2 = (1+\tau)^2(\tau^2(1 - (1+\tau)^{-2}) - c)$
for $\tau \ne -1$. -/
theorem tauQuartic_eq_mul (c : ℝ) {τ : ℝ} (hτ : τ ≠ -1) :
    tauQuartic c τ = (1 + τ) ^ 2 * (τ ^ 2 * (1 - 1 / (1 + τ) ^ 2) - c) := by
  have hτ1 : 1 + τ ≠ 0 := by intro h; apply hτ; linarith
  rw [tauQuartic_def]
  field_simp [hτ1]
  ring

/-- `tauQuartic c τ / (1 + τ)^2` is strictly increasing on `(0, ∞)`. -/
theorem strictMonoOn_tauQuartic_div (c : ℝ) :
    StrictMonoOn (fun τ ↦ tauQuartic c τ / (1 + τ) ^ 2) (Set.Ioi 0) := by
  intro x hx y hy hxy
  have hx0 : 0 < x := hx
  have hy0 : 0 < y := hy
  have hx1 : (1 + x) ^ 2 ≠ 0 := by positivity
  have hy1 : (1 + y) ^ 2 ≠ 0 := by positivity
  dsimp only
  rw [tauQuartic_eq_mul c (by linarith), tauQuartic_eq_mul c (by linarith),
    mul_div_cancel_left₀ _ hx1, mul_div_cancel_left₀ _ hy1]
  have hf : 1 - 1 / (1 + x) ^ 2 < 1 - 1 / (1 + y) ^ 2 := by
    have hsq : (1 + x) ^ 2 < (1 + y) ^ 2 := by nlinarith
    have hdiv : 1 / (1 + y) ^ 2 < 1 / (1 + x) ^ 2 :=
      one_div_lt_one_div_of_lt (by positivity) hsq
    linarith
  have hf_pos : 0 < 1 - 1 / (1 + x) ^ 2 := by
    have hlt : 1 / (1 + x) ^ 2 < 1 := by
      rw [div_lt_one (by positivity)]
      nlinarith
    linarith
  have hsq_xy : x ^ 2 < y ^ 2 := by nlinarith
  have hmul : x ^ 2 * (1 - 1 / (1 + x) ^ 2) < y ^ 2 * (1 - 1 / (1 + y) ^ 2) :=
    mul_lt_mul' hsq_xy.le hf hf_pos.le (by positivity)
  linarith

/-- Reciprocal relation between `sigmaQuartic` and `tauQuartic`:
$c \tau^{-2}(1 + \tau^{-1})^2 - 1 - 2\tau^{-1} = -(\tau^4 + 2\tau^3 - c(1 + \tau)^2) / \tau^4$. -/
theorem sigmaQuartic_inv_eq (c : ℝ) {τ : ℝ} (hτ : τ ≠ 0) :
    sigmaQuartic c (1 / τ) = -(tauQuartic c τ / τ ^ 4) := by
  rw [sigmaQuartic_def, tauQuartic_def]
  field_simp [hτ]
  ring

/-- Dual reciprocal identity $\tau(1/\sigma) = -\sigma(c, \sigma) / \sigma^4$ for $\sigma \ne 0$.
-/
theorem tauQuartic_inv_eq (c : ℝ) {σ : ℝ} (hσ : σ ≠ 0) :
    tauQuartic c (1 / σ) = -(sigmaQuartic c σ / σ ^ 4) := by
  rw [tauQuartic_def, sigmaQuartic_def]
  field_simp [hσ]
  ring

/-- Existence and uniqueness of the positive root of `tauQuartic c` when `0 < c`. -/
theorem existsUnique_pos_tauQuartic_eq_zero {c : ℝ} (hc : 0 < c) :
    ∃! τ : ℝ, 0 < τ ∧ tauQuartic c τ = 0 := by
  have h0 : tauQuartic c 0 < 0 := by
    rw [tauQuartic_def]
    linarith
  have hB : 0 < tauQuartic c (c + 2) := by
    rw [tauQuartic_def]
    have hexp : (c + 2) ^ 4 + 2 * (c + 2) ^ 3 - c * (1 + (c + 2)) ^ 2 =
        c ^ 4 + 9 * c ^ 3 + 30 * c ^ 2 + 47 * c + 32 := by ring
    rw [hexp]
    positivity
  have hcont : ContinuousOn (tauQuartic c) (Set.Icc 0 (c + 2)) := by
    have heq : tauQuartic c = fun τ ↦ τ ^ 4 + 2 * τ ^ 3 - c * (1 + τ) ^ 2 := by
      ext τ; exact tauQuartic_def c τ
    rw [heq]
    fun_prop
  obtain ⟨τ, hτ_mem, hτ_eq⟩ := intermediate_value_Icc (by linarith) hcont ⟨h0.le, hB.le⟩
  have hτ_pos : 0 < τ := by
    refine lt_of_le_of_ne hτ_mem.1 ?_
    intro hzero
    rw [← hzero] at hτ_eq
    linarith
  refine ⟨τ, ⟨hτ_pos, hτ_eq⟩, ?_⟩
  intro τ' ⟨hτ'_pos, hτ'_eq⟩
  have hdiv : tauQuartic c τ' / (1 + τ') ^ 2 = tauQuartic c τ / (1 + τ) ^ 2 := by
    rw [hτ'_eq, hτ_eq, zero_div, zero_div]
  exact (strictMonoOn_tauQuartic_div c).injOn hτ'_pos hτ_pos hdiv

/-- Existence and uniqueness of the positive root of `sigmaQuartic c` when `0 < c`. -/
theorem existsUnique_pos_sigmaQuartic_eq_zero {c : ℝ} (hc : 0 < c) :
    ∃! σ : ℝ, 0 < σ ∧ sigmaQuartic c σ = 0 := by
  obtain ⟨τ, ⟨hτ_pos, hτ_eq⟩, hτ_uniq⟩ := existsUnique_pos_tauQuartic_eq_zero hc
  refine ⟨1 / τ, ⟨one_div_pos.mpr hτ_pos, ?_⟩, ?_⟩
  · rw [sigmaQuartic_inv_eq c hτ_pos.ne', hτ_eq, zero_div, neg_zero]
  · intro σ ⟨hσ_pos, hσ_eq⟩
    have hτ' : 0 < 1 / σ ∧ tauQuartic c (1 / σ) = 0 := by
      refine ⟨one_div_pos.mpr hσ_pos, ?_⟩
      rw [tauQuartic_inv_eq c hσ_pos.ne', hσ_eq, zero_div, neg_zero]
    have hinv_eq : 1 / σ = τ := hτ_uniq (1 / σ) hτ'
    rw [← hinv_eq, one_div_one_div]

/-- Unique positive root $\tau(c)$ of `tauQuartic c` for $c > 0$ (totalized to $0$ when
$c \le 0$). -/
noncomputable def tauRoot (c : ℝ) : ℝ :=
  if h : 0 < c then Classical.choose (existsUnique_pos_tauQuartic_eq_zero h).exists else 0

lemma tauRoot_def (c : ℝ) :
    tauRoot c =
      if h : 0 < c then Classical.choose (existsUnique_pos_tauQuartic_eq_zero h).exists else 0 :=
  by rfl

lemma tauRoot_of_nonpos {c : ℝ} (hc : c ≤ 0) : tauRoot c = 0 := by
  rw [tauRoot_def, dite_eq_right_iff.mpr (fun h ↦ absurd hc (not_le_of_gt h))]

lemma tauRoot_pos {c : ℝ} (hc : 0 < c) : 0 < tauRoot c := by
  rw [tauRoot_def]
  split_ifs
  exact (Classical.choose_spec (existsUnique_pos_tauQuartic_eq_zero hc).exists).1

lemma tauQuartic_tauRoot {c : ℝ} (hc : 0 < c) : tauQuartic c (tauRoot c) = 0 := by
  rw [tauRoot_def]
  split_ifs
  exact (Classical.choose_spec (existsUnique_pos_tauQuartic_eq_zero hc).exists).2

/-- On `(0, ∞)`, `tauQuartic c τ = 0` if and only if `τ = tauRoot c`. -/
theorem tauQuartic_eq_zero_iff {c τ : ℝ} (hc : 0 < c) (hτ : 0 < τ) :
    tauQuartic c τ = 0 ↔ τ = tauRoot c := by
  constructor
  · intro h
    exact (existsUnique_pos_tauQuartic_eq_zero hc).unique ⟨hτ, h⟩
      ⟨tauRoot_pos hc, tauQuartic_tauRoot hc⟩
  · rintro rfl
    exact tauQuartic_tauRoot hc

/-- On `(0, ∞)`, `tauQuartic c τ < 0` if and only if `τ < tauRoot c`. -/
theorem tauQuartic_lt_zero_iff {c τ : ℝ} (hc : 0 < c) (hτ : 0 < τ) :
    tauQuartic c τ < 0 ↔ τ < tauRoot c := by
  have hτr := tauRoot_pos hc
  have hden : 0 < (1 + τ) ^ 2 := by positivity
  have hiff : tauQuartic c τ / (1 + τ) ^ 2 < tauQuartic c (tauRoot c) / (1 + tauRoot c) ^ 2 ↔
      τ < tauRoot c :=
    (strictMonoOn_tauQuartic_div c).lt_iff_lt hτ hτr
  rw [tauQuartic_tauRoot hc, zero_div, div_lt_iff₀ hden, zero_mul] at hiff
  exact hiff

/-- On `(0, ∞)`, `0 < tauQuartic c τ` if and only if `tauRoot c < τ`. -/
theorem tauQuartic_pos_iff {c τ : ℝ} (hc : 0 < c) (hτ : 0 < τ) :
    0 < tauQuartic c τ ↔ tauRoot c < τ := by
  have hτr := tauRoot_pos hc
  have hden : 0 < (1 + τ) ^ 2 := by positivity
  have hiff : tauQuartic c (tauRoot c) / (1 + tauRoot c) ^ 2 < tauQuartic c τ / (1 + τ) ^ 2 ↔
      tauRoot c < τ :=
    (strictMonoOn_tauQuartic_div c).lt_iff_lt hτr hτ
  rw [tauQuartic_tauRoot hc, zero_div, lt_div_iff₀ hden, zero_mul] at hiff
  exact hiff

/-- On `(0, ∞)`, `tauQuartic c τ ≤ 0` if and only if `τ ≤ tauRoot c`. -/
theorem tauQuartic_le_zero_iff {c τ : ℝ} (hc : 0 < c) (hτ : 0 < τ) :
    tauQuartic c τ ≤ 0 ↔ τ ≤ tauRoot c := by
  rw [← not_lt, tauQuartic_pos_iff hc hτ, not_lt]

/-- On `(0, ∞)`, `0 ≤ tauQuartic c τ` if and only if `tauRoot c ≤ τ`. -/
theorem tauQuartic_nonneg_iff {c τ : ℝ} (hc : 0 < c) (hτ : 0 < τ) :
    0 ≤ tauQuartic c τ ↔ tauRoot c ≤ τ := by
  rw [← not_lt, tauQuartic_lt_zero_iff hc hτ, not_lt]

/-- For `c > 0`, `tauRoot c < 1` if and only if `c < 3 / 4`. -/
theorem tauRoot_lt_one_iff {c : ℝ} (hc : 0 < c) : tauRoot c < 1 ↔ c < 3 / 4 := by
  rw [← tauQuartic_pos_iff hc zero_lt_one, tauQuartic_def]
  constructor <;> intro h <;> linarith

/-- For `c > 0`, `1 ≤ tauRoot c` if and only if `3 / 4 ≤ c`. -/
theorem one_le_tauRoot_iff {c : ℝ} (hc : 0 < c) : 1 ≤ tauRoot c ↔ 3 / 4 ≤ c := by
  rw [← not_lt, tauRoot_lt_one_iff hc, not_lt]

/-- Unique positive root $\sigma(c) = 1 / \tau(c)$ of `sigmaQuartic c` for $c > 0$ (totalized to
$0$ when $c \le 0$). -/
noncomputable def sigmaRoot (c : ℝ) : ℝ :=
  if 0 < c then 1 / tauRoot c else 0

lemma sigmaRoot_def (c : ℝ) : sigmaRoot c = if 0 < c then 1 / tauRoot c else 0 := by rfl

lemma sigmaRoot_of_nonpos {c : ℝ} (hc : c ≤ 0) : sigmaRoot c = 0 := by
  rw [sigmaRoot_def, ite_eq_right_iff.mpr (fun h ↦ absurd hc (not_le_of_gt h))]

/-- For `c > 0`, `sigmaRoot c = 1 / tauRoot c`. -/
theorem sigmaRoot_eq_inv_tauRoot {c : ℝ} (hc : 0 < c) : sigmaRoot c = 1 / tauRoot c := by
  rw [sigmaRoot_def, ite_eq_left_iff.mpr (fun h ↦ absurd hc h)]

lemma sigmaRoot_pos {c : ℝ} (hc : 0 < c) : 0 < sigmaRoot c := by
  rw [sigmaRoot_eq_inv_tauRoot hc]
  exact one_div_pos.mpr (tauRoot_pos hc)

lemma sigmaQuartic_sigmaRoot {c : ℝ} (hc : 0 < c) : sigmaQuartic c (sigmaRoot c) = 0 := by
  rw [sigmaRoot_eq_inv_tauRoot hc, sigmaQuartic_inv_eq c (tauRoot_pos hc).ne',
    tauQuartic_tauRoot hc, zero_div, neg_zero]

/-- On `(0, ∞)`, `sigmaQuartic c σ < 0` if and only if `σ < sigmaRoot c`. -/
theorem sigmaQuartic_lt_zero_iff {c σ : ℝ} (hc : 0 < c) (hσ : 0 < σ) :
    sigmaQuartic c σ < 0 ↔ σ < sigmaRoot c := by
  rw [sigmaRoot_eq_inv_tauRoot hc]
  have hσ_eq : σ = 1 / (1 / σ) := (one_div_one_div σ).symm
  nth_rw 1 [hσ_eq]
  rw [sigmaQuartic_inv_eq c (one_div_pos.mpr hσ).ne', neg_lt_zero,
    div_pos_iff_of_pos_right (pow_pos (one_div_pos.mpr hσ) 4),
    tauQuartic_pos_iff hc (one_div_pos.mpr hσ), lt_one_div (tauRoot_pos hc) hσ]

/-- On `(0, ∞)`, `0 < sigmaQuartic c σ` if and only if `sigmaRoot c < σ`. -/
theorem sigmaQuartic_pos_iff {c σ : ℝ} (hc : 0 < c) (hσ : 0 < σ) :
    0 < sigmaQuartic c σ ↔ sigmaRoot c < σ := by
  rw [sigmaRoot_eq_inv_tauRoot hc]
  have hσ_eq : σ = 1 / (1 / σ) := (one_div_one_div σ).symm
  nth_rw 1 [hσ_eq]
  have hpow : 0 < (1 / σ) ^ 4 := pow_pos (one_div_pos.mpr hσ) 4
  rw [sigmaQuartic_inv_eq c (one_div_pos.mpr hσ).ne', neg_pos,
    div_lt_iff₀ hpow, zero_mul, tauQuartic_lt_zero_iff hc (one_div_pos.mpr hσ),
    one_div_lt hσ (tauRoot_pos hc)]

/-- On `(0, ∞)`, `sigmaQuartic c σ ≤ 0` if and only if `σ ≤ sigmaRoot c`. -/
theorem sigmaQuartic_le_zero_iff {c σ : ℝ} (hc : 0 < c) (hσ : 0 < σ) :
    sigmaQuartic c σ ≤ 0 ↔ σ ≤ sigmaRoot c := by
  rw [← not_lt, sigmaQuartic_pos_iff hc hσ, not_lt]

/-- On `(0, ∞)`, `0 ≤ sigmaQuartic c σ` if and only if `sigmaRoot c ≤ σ`. -/
theorem sigmaQuartic_nonneg_iff {c σ : ℝ} (hc : 0 < c) (hσ : 0 < σ) :
    0 ≤ sigmaQuartic c σ ↔ sigmaRoot c ≤ σ := by
  rw [← not_lt, sigmaQuartic_lt_zero_iff hc hσ, not_lt]

/-- For `c > 0`, `1 < sigmaRoot c` if and only if `c < 3 / 4`. -/
theorem one_lt_sigmaRoot_iff {c : ℝ} (hc : 0 < c) : 1 < sigmaRoot c ↔ c < 3 / 4 := by
  rw [← sigmaQuartic_lt_zero_iff hc zero_lt_one, sigmaQuartic_def]
  constructor <;> intro h <;> linarith

/-- For `c > 0`, `sigmaRoot c ≤ 1` if and only if `3 / 4 ≤ c`. -/
theorem sigmaRoot_le_one_iff {c : ℝ} (hc : 0 < c) : sigmaRoot c ≤ 1 ↔ 3 / 4 ≤ c := by
  rw [← not_lt, one_lt_sigmaRoot_iff hc, not_lt]

/-- Evaluation at $x = 1$: $E(1) = \frac{7}{4}(m_1 - m_3)$. -/
theorem eulerCollinearFn_one (m₁ m₂ m₃ : ℝ) :
    eulerCollinearFn m₁ m₂ m₃ 1 = (7 / 4 : ℝ) * (m₁ - m₃) := by
  rw [eulerCollinearFn_def]
  ring

/-- Evaluation at $r = \sqrt{m_3 / m_1}$: its sign matches that of $r - 1$ (hence $m_3 - m_1$).
-/
theorem eulerCollinearFn_sqrt_div {m₁ : ℝ} (hm₁ : 0 < m₁) (m₂ : ℝ) {m₃ : ℝ} (hm₃ : 0 < m₃) :
    let r := Real.sqrt (m₃ / m₁)
    eulerCollinearFn m₁ m₂ m₃ r =
      ((r - 1) * (r ^ 2 + r + 1) * ((m₁ + m₂) * r ^ 2 + 2 * m₂ * r + m₂)) /
        (r ^ 2 * (r + 1) ^ 2) := by
  intro r
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (div_pos hm₃ hm₁)
  have hr_sq : r ^ 2 = m₃ / m₁ := Real.sq_sqrt (div_pos hm₃ hm₁).le
  have hm₃_eq : m₃ = m₁ * r ^ 2 := by
    rw [hr_sq]
    field_simp [hm₁.ne']
  have hr1 : 1 + r ≠ 0 := by linarith
  have hden : r ^ 2 * (r + 1) ^ 2 ≠ 0 := by positivity
  rw [eulerCollinearFn_def]
  rw [hm₃_eq]
  field_simp [hr_pos.ne', hr1, hden]
  ring

/-- Reciprocal symmetry of the Euler quintic:
$x^5 P(m_1, m_2, m_3, x^{-1}) = -P(m_3, m_2, m_1, x)$ for $x \ne 0$. -/
theorem eulerQuinticPoly_inv (m₁ m₂ m₃ : ℝ) {x : ℝ} (hx : x ≠ 0) :
    x ^ 5 * eulerQuinticPoly m₁ m₂ m₃ (1 / x) = -eulerQuinticPoly m₃ m₂ m₁ x := by
  rw [eulerQuinticPoly_def, eulerQuinticPoly_def]
  field_simp [hx]
  ring

/-- Reciprocal symmetry of $E(x)$: $E(m_1, m_2, m_3, x^{-1}) = -x \, E(m_3, m_2, m_1, x)$ for
$x \ne 0, -1$. -/
theorem eulerCollinearFn_inv (m₁ m₂ m₃ : ℝ) {x : ℝ} (hx0 : x ≠ 0) (hx1 : x ≠ -1) :
    eulerCollinearFn m₁ m₂ m₃ (1 / x) = -(x * eulerCollinearFn m₃ m₂ m₁ x) := by
  have hx1' : 1 + x ≠ 0 := by intro h; apply hx1; linarith
  have h1x_eq : 1 + 1 / x = (1 + x) / x := by
    field_simp [hx0]
    ring
  rw [eulerCollinearFn_def, eulerCollinearFn_def, h1x_eq]
  field_simp [hx0, hx1']
  ring

private lemma eulerCollinearFn_tauRoot_pos_aux {m₁ m₂ m₃ : ℝ} (hm₁ : 0 < m₁) (hm₂ : 0 ≤ m₂)
    (hm₃ : 0 ≤ m₃) (hm₂₃ : 0 < m₂ + m₃) :
    0 < eulerCollinearFn m₁ m₂ m₃ (tauRoot ((m₂ + m₃) / m₁)) := by
  set c := (m₂ + m₃) / m₁
  have hc : 0 < c := div_pos hm₂₃ hm₁
  set τ := tauRoot c
  have hτ_pos : 0 < τ := tauRoot_pos hc
  have hτ_q : m₁ * (τ ^ 4 + 2 * τ ^ 3) = (m₂ + m₃) * (1 + τ) ^ 2 := by
    have hq := tauQuartic_tauRoot hc
    rw [tauQuartic_def] at hq
    have h1 : τ ^ 4 + 2 * τ ^ 3 = ((m₂ + m₃) / m₁) * (1 + τ) ^ 2 := by linarith
    calc m₁ * (τ ^ 4 + 2 * τ ^ 3) = m₁ * (((m₂ + m₃) / m₁) * (1 + τ) ^ 2) := by rw [h1]
      _ = (m₂ + m₃) * (1 + τ) ^ 2 := by field_simp [hm₁.ne']
  have hpoly : eulerQuinticPoly m₁ m₂ m₃ τ =
      (m₁ + m₃) * τ ^ 3 + m₂ * (τ ^ 5 + 2 * τ ^ 4 + 2 * τ ^ 3 + 2 * τ ^ 2 + τ) := by
    have hdiff : eulerQuinticPoly m₁ m₂ m₃ τ -
        ((m₁ + m₃) * τ ^ 3 + m₂ * (τ ^ 5 + 2 * τ ^ 4 + 2 * τ ^ 3 + 2 * τ ^ 2 + τ)) =
        (1 + τ) * (m₁ * (τ ^ 4 + 2 * τ ^ 3) - (m₂ + m₃) * (1 + τ) ^ 2) := by
      rw [eulerQuinticPoly_def]
      ring
    rw [hτ_q, sub_self, mul_zero] at hdiff
    linarith
  have hpoly_pos : 0 < eulerQuinticPoly m₁ m₂ m₃ τ := by
    rw [hpoly]
    have h1 : 0 < (m₁ + m₃) * τ ^ 3 := mul_pos (by linarith) (pow_pos hτ_pos 3)
    have h2 : 0 ≤ m₂ * (τ ^ 5 + 2 * τ ^ 4 + 2 * τ ^ 3 + 2 * τ ^ 2 + τ) :=
      mul_nonneg hm₂ (by positivity)
    linarith
  have hmul : τ ^ 2 * (1 + τ) ^ 2 * eulerCollinearFn m₁ m₂ m₃ τ =
      eulerQuinticPoly m₁ m₂ m₃ τ :=
    mul_eulerCollinearFn_eq_eulerQuinticPoly m₁ m₂ m₃ hτ_pos.ne' (by linarith)
  rw [← hmul] at hpoly_pos
  have hden : 0 < τ ^ 2 * (1 + τ) ^ 2 := by positivity
  exact (mul_pos_iff_of_pos_left hden).mp hpoly_pos

/-- Evaluation at $\tau_1 = \mathrm{tauRoot}((m_2 + m_3)/m_1)$: $E(\tau_1) > 0$. -/
theorem eulerCollinearFn_tauRoot_pos {m₁ m₂ m₃ : ℝ} (hm₁ : 0 < m₁) (hm₂ : 0 ≤ m₂)
    (hm₃ : 0 < m₃) :
    0 < eulerCollinearFn m₁ m₂ m₃ (tauRoot ((m₂ + m₃) / m₁)) :=
  eulerCollinearFn_tauRoot_pos_aux hm₁ hm₂ hm₃.le (by linarith)

/-- Evaluation at $\sigma_3 = \mathrm{sigmaRoot}((m_1 + m_2)/m_3)$: $E(\sigma_3) < 0$. -/
theorem eulerCollinearFn_sigmaRoot_neg {m₁ m₂ m₃ : ℝ} (hm₁ : 0 < m₁) (hm₂ : 0 ≤ m₂)
    (hm₃ : 0 < m₃) :
    eulerCollinearFn m₁ m₂ m₃ (sigmaRoot ((m₁ + m₂) / m₃)) < 0 := by
  set c := (m₁ + m₂) / m₃
  have hc : 0 < c := div_pos (by linarith) hm₃
  set τ := tauRoot c
  have hτ_pos : 0 < τ := tauRoot_pos hc
  rw [sigmaRoot_eq_inv_tauRoot hc, eulerCollinearFn_inv m₁ m₂ m₃ hτ_pos.ne' (by linarith)]
  have hpos := eulerCollinearFn_tauRoot_pos_aux hm₃ hm₂ hm₁.le (by linarith)
  rw [add_comm m₂ m₁] at hpos
  exact neg_lt_zero.mpr (mul_pos hτ_pos hpos)

private lemma sqrt_div_le_of_eulerCollinearFn_eq_zero {m₁ m₂ m₃ α : ℝ} (hm₁ : 0 < m₁)
    (hm₂ : 0 ≤ m₂) (hm₃ : 0 < m₃) (hα : 0 < α) (hE : eulerCollinearFn m₁ m₂ m₃ α = 0)
    (hle : m₃ ≤ m₁) :
    Real.sqrt (m₃ / m₁) ≤ α := by
  set r := Real.sqrt (m₃ / m₁)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (div_pos hm₃ hm₁)
  have hr_le_one : r ≤ 1 := by
    rw [Real.sqrt_le_one, div_le_one hm₁]
    exact hle
  have hr_eval := eulerCollinearFn_sqrt_div hm₁ m₂ hm₃
  have hE_r : eulerCollinearFn m₁ m₂ m₃ r ≤ 0 := by
    rw [hr_eval]
    refine div_nonpos_of_nonpos_of_nonneg ?_ (by positivity)
    refine mul_nonpos_of_nonpos_of_nonneg ?_ (by positivity)
    exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hr_le_one) (by positivity)
  have hmono := strictMonoOn_eulerCollinearFn hm₁.le hm₂ hm₃.le (by linarith)
  exact (hmono.le_iff_le hr_pos hα).mp (hE_r.trans hE.ge)

private lemma le_sqrt_div_of_eulerCollinearFn_eq_zero {m₁ m₂ m₃ α : ℝ} (hm₁ : 0 < m₁)
    (hm₂ : 0 ≤ m₂) (hm₃ : 0 < m₃) (hα : 0 < α) (hE : eulerCollinearFn m₁ m₂ m₃ α = 0)
    (hle : m₁ ≤ m₃) :
    α ≤ Real.sqrt (m₃ / m₁) := by
  set r := Real.sqrt (m₃ / m₁)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (div_pos hm₃ hm₁)
  have hr_ge_one : 1 ≤ r := by
    rw [Real.one_le_sqrt, one_le_div hm₁]
    exact hle
  have hr_eval := eulerCollinearFn_sqrt_div hm₁ m₂ hm₃
  have hE_r : 0 ≤ eulerCollinearFn m₁ m₂ m₃ r := by
    rw [hr_eval]
    refine div_nonneg ?_ (by positivity)
    refine mul_nonneg ?_ (by positivity)
    exact mul_nonneg (sub_nonneg.mpr hr_ge_one) (by positivity)
  have hmono := strictMonoOn_eulerCollinearFn hm₁.le hm₂ hm₃.le (by linarith)
  exact (hmono.le_iff_le hα hr_pos).mp (hE.le.trans hE_r)

/-- **Three-body bound 1**: if $m_1 > \frac{4}{3}(m_3 + m_2)$, then
$\alpha \in \left[\sqrt{m_3/m_1}, \tau_1\right]$. -/
theorem threeBodyCollinear_bound_one {m₁ m₂ m₃ α : ℝ} (hm₁ : 0 < m₁) (hm₂ : 0 ≤ m₂)
    (hm₃ : 0 < m₃) (hα : 0 < α) (hE : eulerCollinearFn m₁ m₂ m₃ α = 0)
    (hdom : m₁ > (4 / 3 : ℝ) * (m₃ + m₂)) :
    α ∈ Set.Icc (Real.sqrt (m₃ / m₁)) (tauRoot ((m₂ + m₃) / m₁)) := by
  have hm31 : m₃ ≤ m₁ := by linarith
  have hlo : Real.sqrt (m₃ / m₁) ≤ α :=
    sqrt_div_le_of_eulerCollinearFn_eq_zero hm₁ hm₂ hm₃ hα hE hm31
  have hc : 0 < (m₂ + m₃) / m₁ := div_pos (by linarith) hm₁
  have hτ_pos : 0 < tauRoot ((m₂ + m₃) / m₁) := tauRoot_pos hc
  have hτ_gt : 0 < eulerCollinearFn m₁ m₂ m₃ (tauRoot ((m₂ + m₃) / m₁)) :=
    eulerCollinearFn_tauRoot_pos hm₁ hm₂ hm₃
  have hmono := strictMonoOn_eulerCollinearFn hm₁.le hm₂ hm₃.le (by linarith)
  have hhi : α ≤ tauRoot ((m₂ + m₃) / m₁) :=
    (hmono.le_iff_le hα hτ_pos).mp (hE.le.trans hτ_gt.le)
  exact ⟨hlo, hhi⟩

/-- **Three-body bound 2**: if $\frac{4}{3}(m_3 + m_2) \ge m_1 \ge m_3$, then
$\alpha \in \left[\sqrt{m_3/m_1}, 1\right]$. Here the upper regime condition
$\frac{4}{3}(m_3 + m_2) \ge m_1$ guarantees $1 \le \tau_1$, making $1$ sharper than $\tau_1$. -/
theorem threeBodyCollinear_bound_two {m₁ m₂ m₃ α : ℝ} (hm₁ : 0 < m₁) (hm₂ : 0 ≤ m₂)
    (hm₃ : 0 < m₃) (hα : 0 < α) (hE : eulerCollinearFn m₁ m₂ m₃ α = 0)
    (hupper : (4 / 3 : ℝ) * (m₃ + m₂) ≥ m₁) (hlower : m₁ ≥ m₃) :
    α ∈ Set.Icc (Real.sqrt (m₃ / m₁)) 1 := by
  have hlo : Real.sqrt (m₃ / m₁) ≤ α :=
    sqrt_div_le_of_eulerCollinearFn_eq_zero hm₁ hm₂ hm₃ hα hE hlower
  have hc : 0 < (m₂ + m₃) / m₁ := div_pos (by linarith) hm₁
  have hτ_pos : 0 < tauRoot ((m₂ + m₃) / m₁) := tauRoot_pos hc
  have hτ_gt : 0 < eulerCollinearFn m₁ m₂ m₃ (tauRoot ((m₂ + m₃) / m₁)) :=
    eulerCollinearFn_tauRoot_pos hm₁ hm₂ hm₃
  have hmono := strictMonoOn_eulerCollinearFn hm₁.le hm₂ hm₃.le (by linarith)
  have hα_τ : α ≤ tauRoot ((m₂ + m₃) / m₁) :=
    (hmono.le_iff_le hα hτ_pos).mp (hE.le.trans hτ_gt.le)
  have hE1 : 0 ≤ eulerCollinearFn m₁ m₂ m₃ 1 := by
    rw [eulerCollinearFn_one]
    linarith
  have hα_1 : α ≤ 1 := (hmono.le_iff_le hα zero_lt_one).mp (hE.le.trans hE1)
  have h1_τ : 1 ≤ tauRoot ((m₂ + m₃) / m₁) := by
    rw [one_le_tauRoot_iff hc, le_div_iff₀ hm₁]
    linarith
  have hhi : α ≤ 1 := by
    simpa [min_eq_left h1_τ] using le_min hα_1 hα_τ
  exact ⟨hlo, hhi⟩

/-- **Three-body bound 3**: if $\frac{4}{3}(m_1 + m_2) \ge m_3 \ge m_1$, then
$\alpha \in \left[1, \sqrt{m_3/m_1}\right]$. Here the upper regime condition
$\frac{4}{3}(m_1 + m_2) \ge m_3$ guarantees $\sigma_3 \le 1$, making $1$ sharper than $\sigma_3$. -/
theorem threeBodyCollinear_bound_three {m₁ m₂ m₃ α : ℝ} (hm₁ : 0 < m₁) (hm₂ : 0 ≤ m₂)
    (hm₃ : 0 < m₃) (hα : 0 < α) (hE : eulerCollinearFn m₁ m₂ m₃ α = 0)
    (hupper : (4 / 3 : ℝ) * (m₁ + m₂) ≥ m₃) (hlower : m₃ ≥ m₁) :
    α ∈ Set.Icc 1 (Real.sqrt (m₃ / m₁)) := by
  have hc : 0 < (m₁ + m₂) / m₃ := div_pos (by linarith) hm₃
  have hσ_pos : 0 < sigmaRoot ((m₁ + m₂) / m₃) := sigmaRoot_pos hc
  have hσ_lt : eulerCollinearFn m₁ m₂ m₃ (sigmaRoot ((m₁ + m₂) / m₃)) < 0 :=
    eulerCollinearFn_sigmaRoot_neg hm₁ hm₂ hm₃
  have hmono := strictMonoOn_eulerCollinearFn hm₁.le hm₂ hm₃.le (by linarith)
  have hσ_α : sigmaRoot ((m₁ + m₂) / m₃) ≤ α :=
    (hmono.le_iff_le hσ_pos hα).mp (hσ_lt.le.trans hE.ge)
  have hE1 : eulerCollinearFn m₁ m₂ m₃ 1 ≤ 0 := by
    rw [eulerCollinearFn_one]
    linarith
  have h1_α : 1 ≤ α := (hmono.le_iff_le zero_lt_one hα).mp (hE1.trans hE.ge)
  have hσ_1 : sigmaRoot ((m₁ + m₂) / m₃) ≤ 1 := by
    rw [sigmaRoot_le_one_iff hc, le_div_iff₀ hm₃]
    linarith
  have hlo : 1 ≤ α := by
    simpa [max_eq_left hσ_1] using max_le h1_α hσ_α
  have hhi : α ≤ Real.sqrt (m₃ / m₁) :=
    le_sqrt_div_of_eulerCollinearFn_eq_zero hm₁ hm₂ hm₃ hα hE hlower
  exact ⟨hlo, hhi⟩

/-- **Three-body bound 4**: if $m_3 > \frac{4}{3}(m_1 + m_2)$, then
$\alpha \in \left[\sigma_3, \sqrt{m_3/m_1}\right]$. -/
theorem threeBodyCollinear_bound_four {m₁ m₂ m₃ α : ℝ} (hm₁ : 0 < m₁) (hm₂ : 0 ≤ m₂)
    (hm₃ : 0 < m₃) (hα : 0 < α) (hE : eulerCollinearFn m₁ m₂ m₃ α = 0)
    (hdom : m₃ > (4 / 3 : ℝ) * (m₁ + m₂)) :
    α ∈ Set.Icc (sigmaRoot ((m₁ + m₂) / m₃)) (Real.sqrt (m₃ / m₁)) := by
  have hm13 : m₁ ≤ m₃ := by linarith
  have hc : 0 < (m₁ + m₂) / m₃ := div_pos (by linarith) hm₃
  have hσ_pos : 0 < sigmaRoot ((m₁ + m₂) / m₃) := sigmaRoot_pos hc
  have hσ_lt : eulerCollinearFn m₁ m₂ m₃ (sigmaRoot ((m₁ + m₂) / m₃)) < 0 :=
    eulerCollinearFn_sigmaRoot_neg hm₁ hm₂ hm₃
  have hmono := strictMonoOn_eulerCollinearFn hm₁.le hm₂ hm₃.le (by linarith)
  have hlo : sigmaRoot ((m₁ + m₂) / m₃) ≤ α :=
    (hmono.le_iff_le hσ_pos hα).mp (hσ_lt.le.trans hE.ge)
  have hhi : α ≤ Real.sqrt (m₃ / m₁) :=
    le_sqrt_div_of_eulerCollinearFn_eq_zero hm₁ hm₂ hm₃ hα hE hm13
  exact ⟨hlo, hhi⟩

end QuarticsAndBounds

/-! ### Non-vacuity check on equal unit masses -/

section NonVacuity

/-- Non-vacuity check on `m = ![1, 1, 1]`: the symmetric collinear configuration `![-e₁, 0, e₁]`
is sequentially collinear with ratio $\alpha = 1$, satisfies `eulerCollinearFn 1 1 1 1 = 0`, and
is a three-body Newtonian central configuration. -/
theorem threeBodyCollinear_unit_masses_nonvacuity :
    let m : Fin 3 → ℝ := ![1, 1, 1]
    let r : Fin 3 → EuclideanSpace ℝ (Fin 3) :=
      ![WithLp.toLp 2 ![-1, 0, 0], 0, WithLp.toLp 2 ![1, 0, 0]]
    (∀ k, 0 < m k) ∧ IsSequentialCollinear r ∧
      ‖pairPos r 1 2‖ / ‖pairPos r 0 1‖ = 1 ∧
      eulerCollinearFn (m 0) (m 1) (m 2) 1 = 0 ∧
      Dynamics.IsCentralConfig m r := by
  intro m r
  have hm : ∀ k, 0 < m k := by
    intro k
    fin_cases k <;> norm_num [m]
  let u : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 0, 0]
  have hu : ‖u‖ = 1 := by
    have hsq : ‖u‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [u, Fin.sum_univ_three]
    nlinarith [norm_nonneg u]
  have hseq : IsSequentialCollinear r := by
    refine ⟨u, 0, ![-1, 0, 1], hu, ?_, ?_⟩
    · intro i j hij
      fin_cases i <;> fin_cases j <;> simp at hij <;> norm_num
    · intro k
      fin_cases k <;> ext i <;> fin_cases i <;> simp [r, u]
  have hE : eulerCollinearFn (m 0) (m 1) (m 2) 1 = 0 := by
    change eulerCollinearFn 1 1 1 1 = 0
    rw [eulerCollinearFn_one]
    norm_num
  have hratio : ‖pairPos r 1 2‖ / ‖pairPos r 0 1‖ = 1 := by
    have h01 : pairPos r 0 1 = -u := by
      ext i
      fin_cases i <;> simp [pairPos_apply, r, u]
    have h12 : pairPos r 1 2 = -u := by
      ext i
      fin_cases i <;> simp [pairPos_apply, r, u]
    rw [h01, h12, norm_neg, hu, div_one]
  have hcc : Dynamics.IsCentralConfig m r := by
    rw [isCentralConfig_fin_three_collinear_iff hm hseq, hratio]
    exact hE
  exact ⟨hm, hseq, hratio, hE, hcc⟩

end NonVacuity

end Papers.arxiv_2410_14736
