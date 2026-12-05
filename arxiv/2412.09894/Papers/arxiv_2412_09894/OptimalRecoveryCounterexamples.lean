module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simon Foucart, "Optimal Prediction of
   Multivalued Functions from Point Samples", arXiv:2412.09894,
   https://arxiv.org/abs/2412.09894. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.LinearAlgebra.AffineSpace.AffineMap
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.Normed.Group.Submodule
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Analysis.Normed.Operator.NormedSpace
public import Mathlib.Topology.ContinuousMap.Compact
public import Papers.arxiv_2412_09894.OptimalRecoveryCore
public import Papers.arxiv_2412_09894.OptimalRecoveryNearOptimal

/-!
# Counterexamples for Incomplete Codomains and Codimension-1 Projections

This module formalizes the two sharpness counterexamples showing why codomain completeness (or
finite-dimensionality) and the $+ \varepsilon$ Garling-Gordon slack are necessary in the Appendix
near-optimality proposition (`PropApp`) of Simon Foucart, *Optimal Prediction of Multivalued
Functions from Point Samples* (`arXiv:2412.09894`, v1), under standard Lean axioms.

## Main declarations

- `propApp_incomplete_counterexample`: counterexample in the incomplete normed space of finitely
  supported sequences in $\ell_1(\mathbb{N})$ where a nonlinear map achieves finite error $\le 2$
  with $M = 1$ while every affine map has infinite worst-case error.
- `signedHalfIntegralCLM`, `finrank_quotient_ker_signedHalfIntegralCLM`,
  `forall_projection_ker_norm_gt_two`: proof that every continuous linear retraction onto the
  codimension-$1$ hyperplane $\ker(\lambda_0) \subset C([0, 1], \mathbb{R})$ has operator norm
  strictly greater than $2 = 1 + \sqrt{1}$.
-/

@[expose] public section

open Module Set Filter MeasureTheory
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2412_09894

/-! ### 3. Counterexamples for Incomplete Codomains and Codimension-1 Projections -/

/-- Counterexample in an incomplete normed codomain `Z ⊆ ℓ₁(ℕ)` (finitely supported sequences):
with $M = 1$ scalar observation and an origin-symmetric convex model set $\mathcal{K} \subseteq F$
whose nonlinear optimal worst-case error is at most `2` (while `propAppFactor Z 1 ≤ 2`), **every**
affine recovery map $\Delta : (\mathrm{Fin}\,1 \to \mathbb{R}) \to^{\mathrm{a}} Z$ has infinite
worst-case error `gwce K Λ Γ Δ = ⊤`. -/
theorem propApp_incomplete_counterexample :
    ∃ (Z : Type) (_ : NormedAddCommGroup Z) (_ : NormedSpace ℝ Z)
      (F : Type) (_ : AddCommGroup F) (_ : Module ℝ F)
      (K : Set F) (Λ : F →ₗ[ℝ] (Fin 1 → ℝ)) (Γ : F →ₗ[ℝ] Z),
      Convex ℝ K ∧ (0 : F) ∈ K ∧ (∀ q ∈ K, -q ∈ K) ∧
      propAppFactor Z 1 ≤ 2 ∧
      (⨅ Δ : (Fin 1 → ℝ) → Z, gwce K Λ Γ Δ) ≤ 2 ∧
      ∀ Δ : (Fin 1 → ℝ) →ᵃ[ℝ] Z, gwce K Λ Γ Δ = ⊤ := by
  let L1 := lp (fun _ : ℕ ↦ ℝ) 1
  let Z_sub : Submodule ℝ L1 :=
    Submodule.span ℝ (Set.range fun n : ℕ ↦ (lp.single 1 n (1 : ℝ) : L1))
  -- Every element of `Z_sub` is finitely supported.
  have hfin_supp : ∀ z : Z_sub, ∃ N₀ : ℕ, ∀ n ≥ N₀, (z.1 : ℕ → ℝ) n = 0 := by
    rintro ⟨z, hz⟩
    refine Submodule.span_induction (s := Set.range fun n : ℕ ↦ (lp.single 1 n (1 : ℝ) : L1))
      (p := fun z _ ↦ ∃ N₀ : ℕ, ∀ n ≥ N₀, (z : ℕ → ℝ) n = 0) ?_ ?_ ?_ ?_ hz
    · rintro _ ⟨k, rfl⟩
      refine ⟨k + 1, fun n hn ↦ ?_⟩
      have hne : n ≠ k := Nat.ne_of_gt hn
      simp [lp.single_apply, hne]
    · exact ⟨0, fun _ _ ↦ rfl⟩
    · rintro u v _ _ ⟨N₁, hN₁⟩ ⟨N₂, hN₂⟩
      refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
      change u n + v n = 0
      rw [hN₁ n ((le_max_left _ _).trans hn), hN₂ n ((le_max_right _ _).trans hn), add_zero]
    · rintro a u _ ⟨N₁, hN₁⟩
      refine ⟨N₁, fun n hn ↦ ?_⟩
      change a * u n = 0
      rw [hN₁ n hn, mul_zero]
  -- Geometric sequence `u₀ n = (1/2)^(n+1)` in `ℓ₁(ℕ)`.
  have hsum_geom : Summable (fun n : ℕ ↦ (1 / 2 : ℝ) ^ (n + 1)) :=
    (summable_geometric_two.mul_left (1 / 2)).congr fun n ↦ by ring
  have hmem_u₀ : Memℓp (fun n : ℕ ↦ (1 / 2 : ℝ) ^ (n + 1)) 1 := by
    refine memℓp_gen ?_
    simpa [Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ _)] using hsum_geom
  let u₀ : L1 := ⟨fun n ↦ (1 / 2 : ℝ) ^ (n + 1), hmem_u₀⟩
  let s_trunc : ℕ → Z_sub := fun k ↦
    ⟨∑ n ∈ Finset.range k, ((1 / 2 : ℝ) ^ (n + 1)) • lp.single 1 n (1 : ℝ),
      Submodule.sum_mem _ fun n _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨n, rfl⟩)⟩
  have hs_apply : ∀ (k n : ℕ), ((s_trunc k).1 : ℕ → ℝ) n =
      if n < k then (1 / 2 : ℝ) ^ (n + 1) else 0 := fun k n ↦ by
    change (∑ j ∈ Finset.range k, ((1 / 2 : ℝ) ^ (j + 1)) • (lp.single 1 j (1 : ℝ) : L1)) n = _
    rw [lp.coeFn_sum]
    simp only [Finset.sum_apply, lp.coeFn_smul, Pi.smul_apply, lp.single_apply, smul_eq_mul]
    split_ifs with hnk
    · rw [Finset.sum_eq_single n]
      · simp
      · intro j _ hjn
        simp [hjn.symm]
      · intro hnot
        exact absurd (Finset.mem_range.2 hnk) hnot
    · refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hne : n ≠ j := fun h ↦ hnk (h ▸ Finset.mem_range.1 hj)
      simp [hne]
  have htail_norm : ∀ k : ℕ, ‖u₀ - (s_trunc k).1‖ = (1 / 2 : ℝ) ^ k := fun k ↦ by
    rw [lp.norm_eq_tsum_rpow (by norm_num : (0 : ℝ) < (1 : ℝ≥0∞).toReal)]
    simp only [ENNReal.toReal_one, Real.rpow_one, one_div, inv_one]
    have hterm : (fun n : ℕ ↦ ‖(u₀ - (s_trunc k).1) n‖) =
        fun n : ℕ ↦ if n < k then 0 else (1 / 2 : ℝ) ^ (n + 1) := by
      ext n
      change ‖u₀ n - ((s_trunc k).1 : ℕ → ℝ) n‖ = _
      rw [hs_apply]
      split_ifs with hnk
      · simp [u₀]
      · simp [u₀]
    rw [hterm]
    have hdom : Summable (fun n : ℕ ↦ if n < k then (0 : ℝ) else (1 / 2 : ℝ) ^ (n + 1)) := by
      refine hsum_geom.of_nonneg_of_le (fun n ↦ by split_ifs <;> positivity) (fun n ↦ ?_)
      split_ifs <;> linarith [pow_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2) (n + 1)]
    have hshift := (hdom.sum_add_tsum_nat_add k).symm
    have hsum0 : ∑ i ∈ Finset.range k,
        (if i < k then (0 : ℝ) else (1 / 2 : ℝ) ^ (i + 1)) = 0 :=
      Finset.sum_eq_zero fun i hi ↦ ite_eq_left (Finset.mem_range.1 hi)
    rw [hshift, hsum0, zero_add]
    have htail_eq : (fun n : ℕ ↦ if n + k < k then (0 : ℝ) else (1 / 2 : ℝ) ^ (n + k + 1)) =
        fun n : ℕ ↦ ((1 / 2 : ℝ) ^ k * (1 / 2 : ℝ)) * (1 / 2 : ℝ) ^ n := by
      ext n
      have hnot : ¬ (n + k < k) := by omega
      rw [ite_eq_right hnot]
      ring
    rw [htail_eq, tsum_mul_left, tsum_geometric_two]
    ring
  let F := Z_sub × ℝ
  let φ_K : F →ₗ[ℝ] L1 :=
    { toFun := fun q ↦ q.1.1 + q.2 • u₀
      map_add' := fun q₁ q₂ ↦ by
        change (q₁.1.1 + q₂.1.1) + (q₁.2 + q₂.2) • u₀ =
          (q₁.1.1 + q₁.2 • u₀) + (q₂.1.1 + q₂.2 • u₀)
        rw [add_smul]
        abel
      map_smul' := fun r q ↦ by
        change (r • q.1.1) + (r * q.2) • u₀ = r • (q.1.1 + q.2 • u₀)
        rw [smul_add, mul_smul] }
  let K : Set F := φ_K ⁻¹' Metric.closedBall (0 : L1) 1
  have hmem_K : ∀ q : F, q ∈ K ↔ ‖q.1.1 + q.2 • u₀‖ ≤ 1 := fun q ↦ by
    simp [K, φ_K, Metric.mem_closedBall, dist_zero_right]
  have hK_conv : Convex ℝ K := (convex_closedBall (0 : L1) 1).linear_preimage φ_K
  have h0_K : (0 : F) ∈ K := by rw [hmem_K]; simp
  have hsym_K : ∀ q ∈ K, -q ∈ K := fun q hq ↦ by
    rw [hmem_K] at hq ⊢
    have heq : (-q).1.1 + (-q).2 • u₀ = -(q.1.1 + q.2 • u₀) := by
      change -q.1.1 + (-q.2) • u₀ = -(q.1.1 + q.2 • u₀)
      rw [neg_smul, neg_add]
    rw [heq, norm_neg]
    exact hq
  let Λ : F →ₗ[ℝ] (Fin 1 → ℝ) :=
    { toFun := fun q _ ↦ q.2
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let Γ : F →ₗ[ℝ] Z_sub := LinearMap.fst ℝ Z_sub ℝ
  have hfac_le : propAppFactor Z_sub 1 ≤ 2 := by
    refine (min_le_right _ _).trans ?_
    norm_num
  -- Nonlinear truncation map `Δ₀` has `gwce K Λ Γ Δ₀ ≤ 2`.
  let Δ₀ : (Fin 1 → ℝ) → Z_sub := fun y ↦ -(y 0) • s_trunc (Nat.ceil |y 0|)
  have hΔ₀_gwce : gwce K Λ Γ Δ₀ ≤ 2 := by
    rw [gwce_le_iff]
    intro q hq
    rw [hmem_K] at hq
    set y := q.2
    set k := Nat.ceil |y|
    have hpow_le : |y| * (1 / 2 : ℝ) ^ k ≤ 1 := by
      rcases eq_or_ne k 0 with hk0 | hk_pos
      · have hy0 : |y| ≤ 0 := Nat.ceil_eq_zero.1 hk0
        have hy_eq : |y| = 0 := le_antisymm hy0 (abs_nonneg y)
        simp [hy_eq]
      · have hk_ge : |y| ≤ (k : ℝ) := Nat.le_ceil |y|
        have h2k : (k : ℝ) ≤ 2 ^ k := by
          exact_mod_cast (Nat.lt_two_pow_self (n := k)).le
        calc |y| * (1 / 2 : ℝ) ^ k ≤ (k : ℝ) * (1 / 2 : ℝ) ^ k :=
              mul_le_mul_of_nonneg_right hk_ge (by positivity)
          _ ≤ (2 : ℝ) ^ k * (1 / 2 : ℝ) ^ k :=
              mul_le_mul_of_nonneg_right h2k (by positivity)
          _ = 1 := by rw [← mul_pow]; norm_num
    have hnorm_le : ‖Γ q - Δ₀ (Λ q)‖ ≤ 2 := by
      have hnorm_eq : ‖Γ q - Δ₀ (Λ q)‖ = ‖q.1.1 - -(y • (s_trunc k).1)‖ := by
        change ‖(q.1 - (-y • s_trunc k)).1‖ = _
        rw [Submodule.coe_sub, Submodule.coe_smul, neg_smul]
      have hrew : q.1.1 - (-(y • (s_trunc k).1)) =
          (q.1.1 + y • u₀) - y • (u₀ - (s_trunc k).1) := by
        rw [smul_sub]
        abel
      rw [hnorm_eq, hrew]
      calc ‖(q.1.1 + y • u₀) - y • (u₀ - (s_trunc k).1)‖
          ≤ ‖q.1.1 + y • u₀‖ + ‖y • (u₀ - (s_trunc k).1)‖ := norm_sub_le _ _
        _ = ‖q.1.1 + y • u₀‖ + |y| * (1 / 2 : ℝ) ^ k := by
            rw [norm_smul, Real.norm_eq_abs, htail_norm]
        _ ≤ 1 + 1 := add_le_add hq hpow_le
        _ = 2 := by norm_num
    calc ‖Γ q - Δ₀ (Λ q)‖ₑ = ENNReal.ofReal ‖Γ q - Δ₀ (Λ q)‖ := (ofReal_norm _).symm
      _ ≤ ENNReal.ofReal 2 := ENNReal.ofReal_le_ofReal hnorm_le
      _ = 2 := by norm_num
  -- Every affine map `Δ : (Fin 1 → ℝ) →ᵃ[ℝ] Z_sub` has `gwce K Λ Γ Δ = ⊤`.
  have haff_top : ∀ Δ : (Fin 1 → ℝ) →ᵃ[ℝ] Z_sub, gwce K Λ Γ Δ = ⊤ := fun Δ ↦ by
    let d : Z_sub := Δ 0
    let c : Z_sub := Δ.linear (fun _ ↦ 1)
    have hΔ_apply : ∀ y : ℝ, Δ (fun _ ↦ y) = y • c + d := fun y ↦ by
      have hy : (fun _ : Fin 1 ↦ y) = y • (fun _ : Fin 1 ↦ (1 : ℝ)) +ᵥ (0 : Fin 1 → ℝ) := by
        ext
        simp
      rw [hy, Δ.map_vadd, LinearMap.map_smul]
      rfl
    obtain ⟨N₀, hN₀_c⟩ := hfin_supp c
    obtain ⟨N₁, hN₁_d⟩ := hfin_supp d
    let n₀ : ℕ := max N₀ N₁
    have hc_zero : (c.1 : ℕ → ℝ) n₀ = 0 := hN₀_c n₀ (le_max_left _ _)
    have hd_zero : (d.1 : ℕ → ℝ) n₀ = 0 := hN₁_d n₀ (le_max_right _ _)
    rw [eq_top_iff]
    refine le_of_forall_lt fun b hb_top ↦ ?_
    set R : ℝ := b.toReal + 1
    have hR_pos : 0 < R := by positivity
    set t : ℝ := max (n₀ + 1 : ℝ) (R * 2 ^ (n₀ + 1))
    have ht_pos : 0 < t := lt_of_lt_of_le (by positivity) (le_max_left _ _)
    set k_t : ℕ := max (n₀ + 1) (Nat.ceil t)
    let q_t : F := (-t • s_trunc k_t, t)
    have hqt_mem : q_t ∈ K := by
      rw [hmem_K]
      have hnorm_eq : ‖q_t.1.1 + q_t.2 • u₀‖ = ‖-(t • (s_trunc k_t).1) + t • u₀‖ := by
        change ‖((-t • s_trunc k_t).1 : L1) + t • u₀‖ = _
        rw [Submodule.coe_smul, neg_smul]
      have hrew : -(t • (s_trunc k_t).1) + t • u₀ = t • (u₀ - (s_trunc k_t).1) := by
        rw [smul_sub]
        abel
      rw [hnorm_eq, hrew, norm_smul, Real.norm_of_nonneg ht_pos.le, htail_norm]
      have hkt_ge : t ≤ (k_t : ℝ) :=
        (Nat.le_ceil t).trans (Nat.cast_le.2 (le_max_right _ _))
      have h2k : (k_t : ℝ) ≤ 2 ^ k_t := by
        exact_mod_cast (Nat.lt_two_pow_self (n := k_t)).le
      calc t * (1 / 2 : ℝ) ^ k_t ≤ (k_t : ℝ) * (1 / 2 : ℝ) ^ k_t :=
            mul_le_mul_of_nonneg_right hkt_ge (by positivity)
        _ ≤ (2 : ℝ) ^ k_t * (1 / 2 : ℝ) ^ k_t :=
            mul_le_mul_of_nonneg_right h2k (by positivity)
        _ = 1 := by rw [← mul_pow]; norm_num
    have hn₀_lt : n₀ < k_t := Nat.lt_of_lt_of_le (Nat.lt_succ_self n₀) (le_max_left _ _)
    have herr_coord : ‖((Γ q_t - Δ (Λ q_t)).1 : L1) n₀‖ = t * (1 / 2 : ℝ) ^ (n₀ + 1) := by
      have hΛ_eq : Δ (Λ q_t) = t • c + d := hΔ_apply t
      rw [hΛ_eq]
      change |-t * ((s_trunc k_t).1 : ℕ → ℝ) n₀ - (t * (c.1 : ℕ → ℝ) n₀ + (d.1 : ℕ → ℝ) n₀)| = _
      rw [hs_apply k_t n₀, ite_eq_left hn₀_lt, hc_zero, hd_zero,
        mul_zero, add_zero, sub_zero, neg_mul, abs_neg, abs_of_nonneg (by positivity)]
    have herr_ge : R ≤ ‖Γ q_t - Δ (Λ q_t)‖ := by
      have h1 : t * (1 / 2 : ℝ) ^ (n₀ + 1) ≥ R := by
        have ht_ge : R * 2 ^ (n₀ + 1) ≤ t := le_max_right _ _
        calc R = (R * 2 ^ (n₀ + 1)) * (1 / 2 : ℝ) ^ (n₀ + 1) := by
              rw [mul_assoc, ← mul_pow]; norm_num
          _ ≤ t * (1 / 2 : ℝ) ^ (n₀ + 1) :=
              mul_le_mul_of_nonneg_right ht_ge (by positivity)
      have hcoord_le : ‖((Γ q_t - Δ (Λ q_t)).1 : L1) n₀‖ ≤ ‖Γ q_t - Δ (Λ q_t)‖ :=
        lp.norm_apply_le_norm (by norm_num) (Γ q_t - Δ (Λ q_t)).1 n₀
      linarith
    have hb_lt : b < ‖Γ q_t - Δ (Λ q_t)‖ₑ := by
      rw [← ENNReal.ofReal_toReal hb_top.ne, ← ofReal_norm]
      exact (ENNReal.ofReal_lt_ofReal_iff (lt_of_lt_of_le hR_pos herr_ge)).2 (by linarith)
    exact hb_lt.trans_le (le_gwce_of_mem hqt_mem)
  exact ⟨Z_sub, inferInstance, inferInstance, F, inferInstance, inferInstance, K, Λ, Γ,
    hK_conv, h0_K, hsym_K, hfac_le, (iInf_le _ Δ₀).trans hΔ₀_gwce, haff_top⟩

/-- Signed half-interval integral functional
$\lambda_0(f) = \int_0^{1/2} f(x)\,dx - \int_{1/2}^1 f(x)\,dx$ on the Banach space
$C([0, 1], \mathbb{R})$. -/
noncomputable def signedHalfIntegralCLM : C(Set.Icc (0 : ℝ) 1, ℝ) →L[ℝ] ℝ :=
  let extIcc : C(Set.Icc (0 : ℝ) 1, ℝ) → ℝ → ℝ :=
    fun f x ↦ f (Set.projIcc 0 1 zero_le_one x)
  let hcont : ∀ f : C(Set.Icc (0 : ℝ) 1, ℝ), Continuous (extIcc f) :=
    fun f ↦ f.continuous.comp continuous_projIcc
  let lin : C(Set.Icc (0 : ℝ) 1, ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun f ↦ (∫ x in (0 : ℝ)..(1 / 2), extIcc f x) - ∫ x in (1 / 2 : ℝ)..1, extIcc f x
      map_add' := fun f g ↦ by
        have hi1 : IntervalIntegrable (extIcc f) volume 0 (1 / 2) :=
          (hcont f).intervalIntegrable (0 : ℝ) (1 / 2)
        have hg1 : IntervalIntegrable (extIcc g) volume 0 (1 / 2) :=
          (hcont g).intervalIntegrable (0 : ℝ) (1 / 2)
        have hi2 : IntervalIntegrable (extIcc f) volume (1 / 2) 1 :=
          (hcont f).intervalIntegrable (1 / 2 : ℝ) 1
        have hg2 : IntervalIntegrable (extIcc g) volume (1 / 2) 1 :=
          (hcont g).intervalIntegrable (1 / 2 : ℝ) 1
        change (∫ x in (0 : ℝ)..(1 / 2), (extIcc f x + extIcc g x)) -
            (∫ x in (1 / 2 : ℝ)..1, (extIcc f x + extIcc g x)) = _
        rw [intervalIntegral.integral_add hi1 hg1, intervalIntegral.integral_add hi2 hg2]
        ring
      map_smul' := fun r f ↦ by
        change (∫ x in (0 : ℝ)..(1 / 2), r * extIcc f x) -
            (∫ x in (1 / 2 : ℝ)..1, r * extIcc f x) = _
        rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
          RingHom.id_apply, smul_eq_mul]
        ring }
  lin.mkContinuous 1 fun f ↦ by
    have hb1 : ‖∫ x in (0 : ℝ)..(1 / 2), extIcc f x‖ ≤ ‖f‖ * |(1 / 2 : ℝ) - 0| :=
      intervalIntegral.norm_integral_le_of_norm_le_const fun x _ ↦ f.norm_coe_le_norm _
    have hb2 : ‖∫ x in (1 / 2 : ℝ)..1, extIcc f x‖ ≤ ‖f‖ * |(1 : ℝ) - 1 / 2| :=
      intervalIntegral.norm_integral_le_of_norm_le_const fun x _ ↦ f.norm_coe_le_norm _
    have htri := norm_sub_le (∫ x in (0 : ℝ)..(1 / 2), extIcc f x)
      (∫ x in (1 / 2 : ℝ)..1, extIcc f x)
    have h1 : |(1 / 2 : ℝ) - 0| = 1 / 2 := by norm_num
    have h2 : |(1 : ℝ) - 1 / 2| = 1 / 2 := by norm_num
    change ‖(∫ x in (0 : ℝ)..(1 / 2), extIcc f x) - ∫ x in (1 / 2 : ℝ)..1, extIcc f x‖ ≤ 1 * ‖f‖
    linarith

/-- Explicit evaluation formula for `signedHalfIntegralCLM`. -/
@[simp]
theorem signedHalfIntegralCLM_apply (f : C(Set.Icc (0 : ℝ) 1, ℝ)) :
    signedHalfIntegralCLM f =
      (∫ x in (0 : ℝ)..(1 / 2), f (Set.projIcc 0 1 zero_le_one x)) -
        ∫ x in (1 / 2 : ℝ)..1, f (Set.projIcc 0 1 zero_le_one x) :=
  rfl

/-- Auxiliary piecewise-linear step approximation on `[0, 1]` equal to `1` on `[0, 1/2 - δ]` and
`-1` on `[1/2 + δ, 1]`. -/
private noncomputable def stepApproxCMap (δ : ℝ) : C(Set.Icc (0 : ℝ) 1, ℝ) where
  toFun x := max (-1) (min 1 ((1 / 2 - (x : ℝ)) / δ))
  continuous_toFun := by fun_prop

/-- Auxiliary continuous tent spike of radius `δ` centered at `t ∈ [0, 1]`. -/
private noncomputable def spikeCMap (t : Set.Icc (0 : ℝ) 1) (δ : ℝ) :
    C(Set.Icc (0 : ℝ) 1, ℝ) where
  toFun x := max 0 (1 - |(x : ℝ) - (t : ℝ)| / δ)
  continuous_toFun := by fun_prop

private theorem signedHalfIntegral_stepApprox_ge {δ : ℝ} (hδ_pos : 0 < δ) (hδ_lt : δ < 1 / 2) :
    1 - 4 * δ ≤ signedHalfIntegralCLM (stepApproxCMap δ) := by
  let b := stepApproxCMap δ
  have hb_le_one : ∀ x : ℝ, |b (Set.projIcc 0 1 zero_le_one x)| ≤ 1 := fun x ↦ by
    change |max (-1 : ℝ) (min 1 _)| ≤ 1
    rw [abs_le]
    exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  have hb_left : ∀ x ∈ Set.Icc (0 : ℝ) (1 / 2 - δ),
      b (Set.projIcc 0 1 zero_le_one x) = 1 := fun x hx ↦ by
    have hx_mem : x ∈ Set.Icc (0 : ℝ) 1 := ⟨hx.1, hx.2.trans (by linarith)⟩
    have hproj : Set.projIcc 0 1 zero_le_one x = ⟨x, hx_mem⟩ :=
      Set.projIcc_of_mem zero_le_one hx_mem
    change max (-1 : ℝ) (min 1 ((1 / 2 - (Set.projIcc 0 1 zero_le_one x : ℝ)) / δ)) = 1
    rw [hproj]
    have hge : 1 ≤ (1 / 2 - x) / δ := (le_div_iff₀ hδ_pos).2 (by linarith [hx.2])
    rw [min_eq_left hge, max_eq_right (by norm_num)]
  have hb_right : ∀ x ∈ Set.Icc (1 / 2 + δ : ℝ) 1,
      b (Set.projIcc 0 1 zero_le_one x) = -1 := fun x hx ↦ by
    have hx_mem : x ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hx.1], hx.2⟩
    have hproj : Set.projIcc 0 1 zero_le_one x = ⟨x, hx_mem⟩ :=
      Set.projIcc_of_mem zero_le_one hx_mem
    change max (-1 : ℝ) (min 1 ((1 / 2 - (Set.projIcc 0 1 zero_le_one x : ℝ)) / δ)) = -1
    rw [hproj]
    have hle : (1 / 2 - x) / δ ≤ -1 := (div_le_iff₀ hδ_pos).2 (by linarith [hx.1])
    rw [min_eq_right (hle.trans (by norm_num)), max_eq_left hle]
  have hcont : Continuous (fun x : ℝ ↦ b (Set.projIcc 0 1 zero_le_one x)) :=
    b.continuous.comp continuous_projIcc
  have hsplit1 := (intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable (μ := volume) 0 (1 / 2 - δ))
    (hcont.intervalIntegrable (μ := volume) (1 / 2 - δ) (1 / 2))).symm
  have hsplit2 := (intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable (μ := volume) (1 / 2) (1 / 2 + δ))
    (hcont.intervalIntegrable (μ := volume) (1 / 2 + δ) 1)).symm
  have hint1_main : ∫ x in (0 : ℝ)..(1 / 2 - δ), b (Set.projIcc 0 1 zero_le_one x) =
      1 / 2 - δ := by
    have hcongr : ∫ x in (0 : ℝ)..(1 / 2 - δ), b (Set.projIcc 0 1 zero_le_one x) =
        ∫ _ in (0 : ℝ)..(1 / 2 - δ), (1 : ℝ) :=
      intervalIntegral.integral_congr (by
        rw [Set.uIcc_of_le (by linarith)]
        exact fun x hx ↦ hb_left x hx)
    rw [hcongr, intervalIntegral.integral_const, smul_eq_mul]
    ring
  have hint1_rem : -δ ≤ ∫ x in (1 / 2 - δ)..(1 / 2), b (Set.projIcc 0 1 zero_le_one x) := by
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (a := 1 / 2 - δ) (b := 1 / 2)
      (C := 1) (f := fun x ↦ b (Set.projIcc 0 1 zero_le_one x))
      fun x _ ↦ by simpa [Real.norm_eq_abs] using hb_le_one x
    rw [Real.norm_eq_abs] at hnorm
    have habs : |(1 / 2 : ℝ) - (1 / 2 - δ)| = δ := by
      rw [show (1 / 2 : ℝ) - (1 / 2 - δ) = δ by ring, abs_of_pos hδ_pos]
    rw [habs, one_mul] at hnorm
    exact neg_le_of_abs_le hnorm
  have hint2_main : ∫ x in (1 / 2 + δ)..1, b (Set.projIcc 0 1 zero_le_one x) =
      -(1 / 2 - δ) := by
    have hcongr : ∫ x in (1 / 2 + δ)..1, b (Set.projIcc 0 1 zero_le_one x) =
        ∫ _ in (1 / 2 + δ)..1, (-1 : ℝ) :=
      intervalIntegral.integral_congr (by
        rw [Set.uIcc_of_le (by linarith)]
        exact fun x hx ↦ hb_right x hx)
    rw [hcongr, intervalIntegral.integral_const, smul_eq_mul]
    ring
  have hint2_rem : ∫ x in (1 / 2 : ℝ)..(1 / 2 + δ), b (Set.projIcc 0 1 zero_le_one x) ≤ δ := by
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (a := 1 / 2) (b := 1 / 2 + δ)
      (C := 1) (f := fun x ↦ b (Set.projIcc 0 1 zero_le_one x))
      fun x _ ↦ by simpa [Real.norm_eq_abs] using hb_le_one x
    rw [Real.norm_eq_abs] at hnorm
    have habs : |(1 / 2 + δ : ℝ) - 1 / 2| = δ := by
      rw [show (1 / 2 + δ : ℝ) - 1 / 2 = δ by ring, abs_of_pos hδ_pos]
    rw [habs, one_mul] at hnorm
    exact le_of_abs_le hnorm
  rw [signedHalfIntegralCLM_apply]
  change 1 - 4 * δ ≤
      (∫ x in (0 : ℝ)..(1 / 2), b (Set.projIcc 0 1 zero_le_one x)) -
        ∫ x in (1 / 2 : ℝ)..1, b (Set.projIcc 0 1 zero_le_one x)
  rw [hsplit1, hsplit2, hint1_main, hint2_main]
  linarith

private theorem integral_spike_le (t : Set.Icc (0 : ℝ) 1) {δ : ℝ} (hδ_pos : 0 < δ) :
    ∫ x in (0 : ℝ)..1, spikeCMap t δ (Set.projIcc 0 1 zero_le_one x) ≤ 2 * δ := by
  let ψ := fun x : ℝ ↦ spikeCMap t δ (Set.projIcc 0 1 zero_le_one x)
  have hψ_cont : Continuous ψ := (spikeCMap t δ).continuous.comp continuous_projIcc
  have hψ_bounds : ∀ x : ℝ, 0 ≤ ψ x ∧ ψ x ≤ 1 := fun x ↦ by
    change 0 ≤ max (0 : ℝ) (1 - _ / δ) ∧ max (0 : ℝ) (1 - _ / δ) ≤ 1
    refine ⟨le_max_left _ _, max_le zero_le_one ?_⟩
    have hdiv_nn : 0 ≤ |((Set.projIcc 0 1 zero_le_one x : ℝ) - (t : ℝ))| / δ :=
      div_nonneg (abs_nonneg _) hδ_pos.le
    linarith
  set a : ℝ := max 0 ((t : ℝ) - δ)
  set c : ℝ := min 1 ((t : ℝ) + δ)
  have ha0 : 0 ≤ a := le_max_left _ _
  have hac : a ≤ c := by
    refine max_le (le_min zero_le_one (by linarith [t.2.1]))
      (le_min (by linarith [t.2.2]) (by linarith))
  have hc1 : c ≤ 1 := min_le_left _ _
  have hca_le : c - a ≤ 2 * δ := by
    have hc_le : c ≤ (t : ℝ) + δ := min_le_right _ _
    have ha_ge : (t : ℝ) - δ ≤ a := le_max_right _ _
    linarith
  have h1 := (intervalIntegral.integral_add_adjacent_intervals
    (hψ_cont.intervalIntegrable (μ := volume) 0 a)
    (hψ_cont.intervalIntegrable (μ := volume) a c)).symm
  have h2 := (intervalIntegral.integral_add_adjacent_intervals
    (hψ_cont.intervalIntegrable (μ := volume) 0 c)
    (hψ_cont.intervalIntegrable (μ := volume) c 1)).symm
  have hint_left : ∫ x in (0 : ℝ)..a, ψ x = 0 := by
    rcases eq_or_lt_of_le ha0 with ha_eq | ha_pos
    · rw [← ha_eq, intervalIntegral.integral_same]
    · have ht_gt : 0 < (t : ℝ) - δ := by
        by_contra! hle
        have ha0' : a = 0 := max_eq_left hle
        linarith
      have ha_val : a = (t : ℝ) - δ := max_eq_right ht_gt.le
      have hcongr : ∫ x in (0 : ℝ)..a, ψ x = ∫ _ in (0 : ℝ)..a, (0 : ℝ) :=
        intervalIntegral.integral_congr (by
          rw [Set.uIcc_of_le ha0]
          intro x hx
          have hx_mem : x ∈ Set.Icc (0 : ℝ) 1 := ⟨hx.1, hx.2.trans (hac.trans hc1)⟩
          have hproj : Set.projIcc 0 1 zero_le_one x = ⟨x, hx_mem⟩ :=
            Set.projIcc_of_mem zero_le_one hx_mem
          change max (0 : ℝ) (1 - |(Set.projIcc 0 1 zero_le_one x : ℝ) - (t : ℝ)| / δ) = 0
          rw [hproj, max_eq_left_iff, sub_nonpos, one_le_div hδ_pos]
          have : δ ≤ (t : ℝ) - x := by linarith [hx.2, ha_val]
          linarith [abs_sub_comm x (t : ℝ), le_abs_self ((t : ℝ) - x)])
      rw [hcongr, intervalIntegral.integral_const, smul_zero]
  have hint_right : ∫ x in c..1, ψ x = 0 := by
    rcases eq_or_lt_of_le hc1 with hc_eq | hc_lt
    · rw [hc_eq, intervalIntegral.integral_same]
    · have ht_lt : (t : ℝ) + δ < 1 := by
        by_contra! hge
        have hc1' : c = 1 := min_eq_left hge
        linarith
      have hc_val : c = (t : ℝ) + δ := min_eq_right ht_lt.le
      have hcongr : ∫ x in c..1, ψ x = ∫ _ in c..1, (0 : ℝ) :=
        intervalIntegral.integral_congr (by
          rw [Set.uIcc_of_le hc1]
          intro x hx
          have hx_mem : x ∈ Set.Icc (0 : ℝ) 1 := ⟨(ha0.trans hac).trans hx.1, hx.2⟩
          have hproj : Set.projIcc 0 1 zero_le_one x = ⟨x, hx_mem⟩ :=
            Set.projIcc_of_mem zero_le_one hx_mem
          change max (0 : ℝ) (1 - |(Set.projIcc 0 1 zero_le_one x : ℝ) - (t : ℝ)| / δ) = 0
          rw [hproj, max_eq_left_iff, sub_nonpos, one_le_div hδ_pos]
          have : δ ≤ x - (t : ℝ) := by linarith [hx.1, hc_val]
          linarith [le_abs_self (x - (t : ℝ))])
      rw [hcongr, intervalIntegral.integral_const, smul_zero]
  have hint_mid : ∫ x in a..c, ψ x ≤ c - a := by
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := c) (C := 1)
      (f := ψ) fun x _ ↦ by
        rw [Real.norm_of_nonneg (hψ_bounds x).1]
        exact (hψ_bounds x).2
    rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 hac), one_mul] at hnorm
    exact le_of_abs_le hnorm
  change ∫ x in (0 : ℝ)..1, ψ x ≤ 2 * δ
  rw [h2, h1, hint_left, hint_right, zero_add, add_zero]
  exact hint_mid.trans hca_le

/-- The kernel of `signedHalfIntegralCLM` is a closed codimension-`1` hyperplane in
`C(Set.Icc 0 1, ℝ)`. -/
theorem finrank_quotient_ker_signedHalfIntegralCLM :
    Module.finrank ℝ
      (C(Set.Icc (0 : ℝ) 1, ℝ) ⧸ LinearMap.ker signedHalfIntegralCLM.toLinearMap) = 1 := by
  have h18 : (1 : ℝ) - 4 * (1 / 8) ≤ signedHalfIntegralCLM (stepApproxCMap (1 / 8)) :=
    signedHalfIntegral_stepApprox_ge (by norm_num) (by norm_num)
  have hne : signedHalfIntegralCLM (stepApproxCMap (1 / 8)) ≠ 0 := by linarith
  have hsurj : Function.Surjective signedHalfIntegralCLM.toLinearMap := fun r ↦ by
    refine ⟨(r / signedHalfIntegralCLM (stepApproxCMap (1 / 8))) • stepApproxCMap (1 / 8), ?_⟩
    rw [map_smul, smul_eq_mul]
    exact div_mul_cancel₀ r hne
  rw [LinearEquiv.finrank_eq
    (signedHalfIntegralCLM.toLinearMap.quotKerEquivOfSurjective hsurj)]
  exact Module.finrank_self ℝ

/-- Sharpness of the `$+ \varepsilon$` Garling–Gordon slack on a complete Banach space: in
$C([0, 1], \mathbb{R})$, **every** continuous linear retraction $P$ onto the closed codimension-$1$
subspace $\ker(\lambda_0)$ satisfies $\|P\| > 2 = 1 + \sqrt{1}$. -/
theorem forall_projection_ker_norm_gt_two
    (P : C(Set.Icc (0 : ℝ) 1, ℝ) →L[ℝ] LinearMap.ker signedHalfIntegralCLM.toLinearMap)
    (hP : ∀ h : LinearMap.ker signedHalfIntegralCLM.toLinearMap, P h = h) :
    2 < ‖P‖ := by
  by_contra! hP_le
  let K_sub := LinearMap.ker signedHalfIntegralCLM.toLinearMap
  let Q_map : C(Set.Icc (0 : ℝ) 1, ℝ) →L[ℝ] C(Set.Icc (0 : ℝ) 1, ℝ) :=
    ContinuousLinearMap.id ℝ _ - K_sub.subtypeL.comp P
  -- Construct `e₀` with `signedHalfIntegralCLM e₀ = 1`.
  have he₁_ge : (1 : ℝ) / 2 ≤ signedHalfIntegralCLM (stepApproxCMap (1 / 8)) := by
    linarith [signedHalfIntegral_stepApprox_ge (δ := 1 / 8) (by norm_num) (by norm_num)]
  have he₁_ne : signedHalfIntegralCLM (stepApproxCMap (1 / 8)) ≠ 0 := by linarith
  let e₀ : C(Set.Icc (0 : ℝ) 1, ℝ) :=
    (signedHalfIntegralCLM (stepApproxCMap (1 / 8)))⁻¹ • stepApproxCMap (1 / 8)
  have hlam_e₀ : signedHalfIntegralCLM e₀ = 1 := by
    change signedHalfIntegralCLM ((signedHalfIntegralCLM (stepApproxCMap (1 / 8)))⁻¹ •
      stepApproxCMap (1 / 8)) = 1
    rw [map_smul, smul_eq_mul]
    exact inv_mul_cancel₀ he₁_ne
  let g₀ : C(Set.Icc (0 : ℝ) 1, ℝ) := Q_map e₀
  have hQ_ker : ∀ h ∈ K_sub, Q_map h = 0 := fun h hh ↦ by
    have hP_h : P (⟨h, hh⟩ : K_sub) = ⟨h, hh⟩ := hP ⟨h, hh⟩
    have hQ_coe : Q_map h = h - K_sub.subtypeL (P (⟨h, hh⟩ : K_sub)) := rfl
    rw [hQ_coe, hP_h]
    exact sub_self h
  have hP_formula : ∀ f : C(Set.Icc (0 : ℝ) 1, ℝ),
      (P f : C(Set.Icc (0 : ℝ) 1, ℝ)) = f - signedHalfIntegralCLM f • g₀ := fun f ↦ by
    have hmem : f - signedHalfIntegralCLM f • e₀ ∈ K_sub := by
      rw [LinearMap.mem_ker]
      change signedHalfIntegralCLM (f - signedHalfIntegralCLM f • e₀) = 0
      rw [map_sub, map_smul, hlam_e₀, smul_eq_mul, mul_one, sub_self]
    have hQ0 : Q_map (f - signedHalfIntegralCLM f • e₀) = 0 := hQ_ker _ hmem
    rw [map_sub, map_smul] at hQ0
    have hQf : Q_map f = signedHalfIntegralCLM f • g₀ := sub_eq_zero.1 hQ0
    have hdef : (P f : C(Set.Icc (0 : ℝ) 1, ℝ)) = f - Q_map f := by
      change (P f : C(Set.Icc (0 : ℝ) 1, ℝ)) = f - (f - (P f : C(Set.Icc (0 : ℝ) 1, ℝ)))
      abel
    rw [hdef, hQf]
  have hlam_g₀ : signedHalfIntegralCLM g₀ = 1 := by
    have hmem : (P e₀ : C(Set.Icc (0 : ℝ) 1, ℝ)) ∈ K_sub := (P e₀).2
    rw [hP_formula e₀, hlam_e₀, one_smul] at hmem
    have h0 : signedHalfIntegralCLM (e₀ - g₀) = 0 := hmem
    rw [map_sub, hlam_e₀, sub_eq_zero] at h0
    exact h0.symm
  -- Show `|g₀ t| ≤ 1` for every `t ∈ [0, 1]` using localized tent perturbations.
  have hg₀_bound : ∀ t : Set.Icc (0 : ℝ) 1, |g₀ t| ≤ 1 := fun t ↦ by
    rw [abs_le]
    have hpert : ∀ (s : ℝ) (hs_abs : |s| = 1) {δ : ℝ} (hδ_pos : 0 < δ) (hδ_lt : δ < 1 / 2),
        ∃ f : C(Set.Icc (0 : ℝ) 1, ℝ),
          ‖f‖ ≤ 1 ∧ f t = s ∧ 1 - 8 * δ ≤ signedHalfIntegralCLM f := by
      intro s hs_abs δ hδ_pos hδ_lt
      let b := stepApproxCMap δ
      let ψ := spikeCMap t δ
      let f : C(Set.Icc (0 : ℝ) 1, ℝ) :=
        { toFun := fun x ↦ (1 - ψ x) * b x + s * ψ x
          continuous_toFun := by fun_prop }
      have hψ_bounds : ∀ x : Set.Icc (0 : ℝ) 1, 0 ≤ ψ x ∧ ψ x ≤ 1 := fun x ↦ by
        change 0 ≤ max (0 : ℝ) (1 - _ / δ) ∧ max (0 : ℝ) (1 - _ / δ) ≤ 1
        refine ⟨le_max_left _ _, max_le zero_le_one ?_⟩
        have : 0 ≤ |(x : ℝ) - (t : ℝ)| / δ := div_nonneg (abs_nonneg _) hδ_pos.le
        linarith
      have hb_abs : ∀ x : Set.Icc (0 : ℝ) 1, |b x| ≤ 1 := fun x ↦ by
        change |max (-1 : ℝ) (min 1 _)| ≤ 1
        rw [abs_le]
        exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
      have hf_norm : ‖f‖ ≤ 1 := by
        rw [ContinuousMap.norm_le _ zero_le_one]
        intro x
        rw [Real.norm_eq_abs]
        have hψ0 := (hψ_bounds x).1
        have hψ1 := (hψ_bounds x).2
        calc |(1 - ψ x) * b x + s * ψ x|
            ≤ |(1 - ψ x) * b x| + |s * ψ x| := abs_add_le _ _
          _ = (1 - ψ x) * |b x| + |s| * ψ x := by
              rw [abs_mul, abs_mul, abs_of_nonneg (by linarith), abs_of_nonneg hψ0]
          _ ≤ (1 - ψ x) * 1 + 1 * ψ x := by
              rw [hs_abs]
              have h1 : (1 - ψ x) * |b x| ≤ (1 - ψ x) * 1 :=
                mul_le_mul_of_nonneg_left (hb_abs x) (by linarith)
              linarith
          _ = 1 := by ring
      have hf_t : f t = s := by
        have hψ_t : ψ t = 1 := by
          change max (0 : ℝ) (1 - |(t : ℝ) - (t : ℝ)| / δ) = 1
          simp
        change (1 - ψ t) * b t + s * ψ t = s
        rw [hψ_t]
        ring
      have hdiff_le : ∀ x : Set.Icc (0 : ℝ) 1, |f x - b x| ≤ 2 * ψ x := fun x ↦ by
        have hrew : f x - b x = ψ x * (s - b x) := by
          change (1 - ψ x) * b x + s * ψ x - b x = ψ x * (s - b x)
          ring
        rw [hrew, abs_mul, abs_of_nonneg (hψ_bounds x).1, mul_comm]
        have hsb : |s - b x| ≤ 2 := by
          calc |s - b x| ≤ |s| + |b x| := abs_sub _ _
            _ ≤ 1 + 1 := by rw [hs_abs]; linarith [hb_abs x]
            _ = 2 := by norm_num
        exact mul_le_mul_of_nonneg_right hsb (hψ_bounds x).1
      have hlam_diff : |signedHalfIntegralCLM (f - b)| ≤ 4 * δ := by
        let d_ext := fun x : ℝ ↦ (f - b) (Set.projIcc 0 1 zero_le_one x)
        let ψ_ext := fun x : ℝ ↦ ψ (Set.projIcc 0 1 zero_le_one x)
        have hd_cont : Continuous d_ext := (f - b).continuous.comp continuous_projIcc
        have hψ_cont : Continuous ψ_ext := ψ.continuous.comp continuous_projIcc
        have hpt : ∀ x : ℝ, |d_ext x| ≤ 2 * ψ_ext x := fun x ↦ hdiff_le _
        have hi1 : |∫ x in (0 : ℝ)..(1 / 2), d_ext x| ≤
            ∫ x in (0 : ℝ)..(1 / 2), 2 * ψ_ext x := by
          calc |∫ x in (0 : ℝ)..(1 / 2), d_ext x|
              ≤ ∫ x in (0 : ℝ)..(1 / 2), |d_ext x| :=
                intervalIntegral.abs_integral_le_integral_abs (by norm_num)
            _ ≤ ∫ x in (0 : ℝ)..(1 / 2), 2 * ψ_ext x :=
                intervalIntegral.integral_mono_on (by norm_num)
                  (hd_cont.abs.intervalIntegrable (μ := volume) _ _)
                  ((hψ_cont.const_mul 2).intervalIntegrable (μ := volume) _ _)
                  fun x _ ↦ hpt x
        have hi2 : |∫ x in (1 / 2 : ℝ)..1, d_ext x| ≤
            ∫ x in (1 / 2 : ℝ)..1, 2 * ψ_ext x := by
          calc |∫ x in (1 / 2 : ℝ)..1, d_ext x|
              ≤ ∫ x in (1 / 2 : ℝ)..1, |d_ext x| :=
                intervalIntegral.abs_integral_le_integral_abs (by norm_num)
            _ ≤ ∫ x in (1 / 2 : ℝ)..1, 2 * ψ_ext x :=
                intervalIntegral.integral_mono_on (by norm_num)
                  (hd_cont.abs.intervalIntegrable (μ := volume) _ _)
                  ((hψ_cont.const_mul 2).intervalIntegrable (μ := volume) _ _)
                  fun x _ ↦ hpt x
        have hsum_int := intervalIntegral.integral_add_adjacent_intervals
          ((hψ_cont.const_mul 2).intervalIntegrable (μ := volume) 0 (1 / 2))
          ((hψ_cont.const_mul 2).intervalIntegrable (μ := volume) (1 / 2) 1)
        have htot : ∫ x in (0 : ℝ)..1, 2 * ψ_ext x ≤ 4 * δ := by
          rw [intervalIntegral.integral_const_mul]
          linarith [integral_spike_le t hδ_pos]
        rw [signedHalfIntegralCLM_apply]
        calc |(∫ x in (0 : ℝ)..(1 / 2), d_ext x) - ∫ x in (1 / 2 : ℝ)..1, d_ext x|
            ≤ |∫ x in (0 : ℝ)..(1 / 2), d_ext x| + |∫ x in (1 / 2 : ℝ)..1, d_ext x| :=
              abs_sub _ _
          _ ≤ (∫ x in (0 : ℝ)..(1 / 2), 2 * ψ_ext x) + ∫ x in (1 / 2 : ℝ)..1, 2 * ψ_ext x :=
              add_le_add hi1 hi2
          _ = ∫ x in (0 : ℝ)..1, 2 * ψ_ext x := hsum_int
          _ ≤ 4 * δ := htot
      have hlam_f : 1 - 8 * δ ≤ signedHalfIntegralCLM f := by
        have hb_ge := signedHalfIntegral_stepApprox_ge hδ_pos hδ_lt
        have hsub : signedHalfIntegralCLM b - signedHalfIntegralCLM f ≤ 4 * δ := by
          have := neg_le_of_abs_le hlam_diff
          rw [map_sub] at this
          linarith
        linarith
      exact ⟨f, hf_norm, hf_t, hlam_f⟩
    constructor
    · -- Prove `-1 ≤ g₀ t` by testing `s = 1`.
      by_contra! hlt
      set δ : ℝ := min (1 / 16) ((-g₀ t - 1) / (16 * (-g₀ t)))
      have hng_pos : 1 < -g₀ t := by linarith
      have hδ_pos : 0 < δ := lt_min (by norm_num) (div_pos (by linarith) (by positivity))
      have hδ_lt : δ < 1 / 2 := (min_le_left _ _).trans_lt (by norm_num)
      obtain ⟨f, hf_norm, hf_t, hlam_f⟩ := hpert 1 (by norm_num) hδ_pos hδ_lt
      have hPt_le : |(P f : C(Set.Icc (0 : ℝ) 1, ℝ)) t| ≤ 2 := by
        calc |(P f : C(Set.Icc (0 : ℝ) 1, ℝ)) t|
            ≤ ‖(P f : C(Set.Icc (0 : ℝ) 1, ℝ))‖ :=
              by simpa [Real.norm_eq_abs] using (P f : C(Set.Icc (0 : ℝ) 1, ℝ)).norm_coe_le_norm t
          _ = ‖P f‖ := rfl
          _ ≤ ‖P‖ * ‖f‖ := P.le_opNorm f
          _ ≤ 2 * 1 := mul_le_mul hP_le hf_norm (norm_nonneg f) zero_le_two
          _ = 2 := mul_one 2
      have hPt_val : (P f : C(Set.Icc (0 : ℝ) 1, ℝ)) t =
          1 + signedHalfIntegralCLM f * (-g₀ t) := by
        have h := congrArg (fun u : C(Set.Icc (0 : ℝ) 1, ℝ) ↦ u t) (hP_formula f)
        change (P f : C(Set.Icc (0 : ℝ) 1, ℝ)) t = f t - signedHalfIntegralCLM f * g₀ t at h
        rw [hf_t] at h
        linarith
      have h8δ : 8 * δ * (-g₀ t) ≤ (-g₀ t - 1) / 2 := by
        have hle : δ ≤ (-g₀ t - 1) / (16 * (-g₀ t)) := min_le_right _ _
        calc 8 * δ * (-g₀ t)
            ≤ 8 * ((-g₀ t - 1) / (16 * (-g₀ t))) * (-g₀ t) := by gcongr
          _ = (-g₀ t - 1) / 2 := by
              have hg₀_ne : g₀ t ≠ 0 := by linarith
              field_simp [hg₀_ne]
              ring
      have hgt : 2 < 1 + signedHalfIntegralCLM f * (-g₀ t) := by
        have h1 : (1 - 8 * δ) * (-g₀ t) ≤ signedHalfIntegralCLM f * (-g₀ t) :=
          mul_le_mul_of_nonneg_right hlam_f (by positivity)
        nlinarith
      linarith [le_of_abs_le hPt_le]
    · -- Prove `g₀ t ≤ 1` by testing `s = -1`.
      by_contra! hgt_one
      set δ : ℝ := min (1 / 16) ((g₀ t - 1) / (16 * g₀ t))
      have hδ_pos : 0 < δ := lt_min (by norm_num) (div_pos (by linarith) (by positivity))
      have hδ_lt : δ < 1 / 2 := (min_le_left _ _).trans_lt (by norm_num)
      obtain ⟨f, hf_norm, hf_t, hlam_f⟩ := hpert (-1) (by norm_num) hδ_pos hδ_lt
      have hPt_le : |(P f : C(Set.Icc (0 : ℝ) 1, ℝ)) t| ≤ 2 := by
        calc |(P f : C(Set.Icc (0 : ℝ) 1, ℝ)) t|
            ≤ ‖(P f : C(Set.Icc (0 : ℝ) 1, ℝ))‖ :=
              by simpa [Real.norm_eq_abs] using (P f : C(Set.Icc (0 : ℝ) 1, ℝ)).norm_coe_le_norm t
          _ = ‖P f‖ := rfl
          _ ≤ ‖P‖ * ‖f‖ := P.le_opNorm f
          _ ≤ 2 * 1 := mul_le_mul hP_le hf_norm (norm_nonneg f) zero_le_two
          _ = 2 := mul_one 2
      have hPt_val : (P f : C(Set.Icc (0 : ℝ) 1, ℝ)) t =
          -(1 + signedHalfIntegralCLM f * g₀ t) := by
        have h := congrArg (fun u : C(Set.Icc (0 : ℝ) 1, ℝ) ↦ u t) (hP_formula f)
        change (P f : C(Set.Icc (0 : ℝ) 1, ℝ)) t = f t - signedHalfIntegralCLM f * g₀ t at h
        rw [hf_t] at h
        linarith
      have h8δ : 8 * δ * g₀ t ≤ (g₀ t - 1) / 2 := by
        have hle : δ ≤ (g₀ t - 1) / (16 * g₀ t) := min_le_right _ _
        calc 8 * δ * g₀ t
            ≤ 8 * ((g₀ t - 1) / (16 * g₀ t)) * g₀ t := by gcongr
          _ = (g₀ t - 1) / 2 := by
              have hg₀_ne : g₀ t ≠ 0 := by linarith
              field_simp [hg₀_ne]
              ring
      have hgt : 2 < 1 + signedHalfIntegralCLM f * g₀ t := by
        have h1 : (1 - 8 * δ) * g₀ t ≤ signedHalfIntegralCLM f * g₀ t :=
          mul_le_mul_of_nonneg_right hlam_f (by positivity)
        nlinarith
      linarith [neg_le_of_abs_le hPt_le]
  -- Continuity of `g₀` at `1/2` prevents `signedHalfIntegralCLM g₀ = 1` when `|g₀| ≤ 1`.
  let mid : Set.Icc (0 : ℝ) 1 := ⟨1 / 2, by norm_num, by norm_num⟩
  have hg_cont : Continuous (fun x : ℝ ↦ g₀ (Set.projIcc 0 1 zero_le_one x)) :=
    g₀.continuous.comp continuous_projIcc
  rcases lt_or_ge (g₀ mid) 0 with hmid_neg | hmid_nn
  · have hcont_at : ContinuousAt (fun x : ℝ ↦ g₀ (Set.projIcc 0 1 zero_le_one x)) (1 / 2) :=
      hg_cont.continuousAt
    have hmid_eq : g₀ (Set.projIcc 0 1 zero_le_one (1 / 2)) = g₀ mid := by
      rw [Set.projIcc_of_mem zero_le_one ⟨by norm_num, by norm_num⟩]
    obtain ⟨r, hr_pos, hr_ball⟩ := Metric.continuousAt_iff.1 hcont_at (1 / 2) (by norm_num)
    set δ := min (1 / 4) (r / 2)
    have hδ_pos : 0 < δ := lt_min (by norm_num) (half_pos hr_pos)
    have hsplit := (intervalIntegral.integral_add_adjacent_intervals
      (hg_cont.intervalIntegrable (μ := volume) 0 (1 / 2 - δ))
      (hg_cont.intervalIntegrable (μ := volume) (1 / 2 - δ) (1 / 2))).symm
    have hi_left : ∫ x in (0 : ℝ)..(1 / 2 - δ), g₀ (Set.projIcc 0 1 zero_le_one x) ≤
        1 / 2 - δ := by
      calc ∫ x in (0 : ℝ)..(1 / 2 - δ), g₀ (Set.projIcc 0 1 zero_le_one x)
          ≤ ∫ _ in (0 : ℝ)..(1 / 2 - δ), (1 : ℝ) :=
            intervalIntegral.integral_mono_on (by linarith [min_le_left (1 / 4) (r / 2)])
              (hg_cont.intervalIntegrable (μ := volume) _ _) intervalIntegrable_const
              fun x _ ↦ (abs_le.1 (hg₀_bound _)).2
        _ = 1 / 2 - δ := by rw [intervalIntegral.integral_const, smul_eq_mul]; ring
    have hi_near : ∫ x in (1 / 2 - δ)..(1 / 2), g₀ (Set.projIcc 0 1 zero_le_one x) ≤
        δ * (1 / 2) := by
      calc ∫ x in (1 / 2 - δ)..(1 / 2), g₀ (Set.projIcc 0 1 zero_le_one x)
          ≤ ∫ _ in (1 / 2 - δ)..(1 / 2), (1 / 2 : ℝ) :=
            intervalIntegral.integral_mono_on (by linarith)
              (hg_cont.intervalIntegrable (μ := volume) _ _) intervalIntegrable_const
              fun x hx ↦ by
                have hdist : dist x (1 / 2) < r := by
                  rw [Real.dist_eq, abs_lt]
                  have hδ_r : δ ≤ r / 2 := min_le_right _ _
                  constructor <;> linarith [hx.1, hx.2]
                have hlt := hr_ball hdist
                rw [Real.dist_eq, hmid_eq, abs_lt] at hlt
                linarith [hlt.2]
        _ = δ * (1 / 2) := by rw [intervalIntegral.integral_const, smul_eq_mul]; ring
    have hi_right : -(1 / 2 : ℝ) ≤ ∫ x in (1 / 2 : ℝ)..1, g₀ (Set.projIcc 0 1 zero_le_one x) := by
      calc -(1 / 2 : ℝ) = ∫ _ in (1 / 2 : ℝ)..1, (-1 : ℝ) := by
              rw [intervalIntegral.integral_const, smul_eq_mul]; ring
        _ ≤ ∫ x in (1 / 2 : ℝ)..1, g₀ (Set.projIcc 0 1 zero_le_one x) :=
            intervalIntegral.integral_mono_on (by norm_num)
              intervalIntegrable_const (hg_cont.intervalIntegrable (μ := volume) _ _)
              fun x _ ↦ (abs_le.1 (hg₀_bound _)).1
    have hlt_one : signedHalfIntegralCLM g₀ < 1 := by
      rw [signedHalfIntegralCLM_apply, hsplit]
      linarith
    linarith [hlam_g₀]
  · have hcont_at : ContinuousAt (fun x : ℝ ↦ g₀ (Set.projIcc 0 1 zero_le_one x)) (1 / 2) :=
      hg_cont.continuousAt
    have hmid_eq : g₀ (Set.projIcc 0 1 zero_le_one (1 / 2)) = g₀ mid := by
      rw [Set.projIcc_of_mem zero_le_one ⟨by norm_num, by norm_num⟩]
    obtain ⟨r, hr_pos, hr_ball⟩ := Metric.continuousAt_iff.1 hcont_at (1 / 2) (by norm_num)
    set δ := min (1 / 4) (r / 2)
    have hδ_pos : 0 < δ := lt_min (by norm_num) (half_pos hr_pos)
    have hsplit := (intervalIntegral.integral_add_adjacent_intervals
      (hg_cont.intervalIntegrable (μ := volume) (1 / 2) (1 / 2 + δ))
      (hg_cont.intervalIntegrable (μ := volume) (1 / 2 + δ) 1)).symm
    have hi_left : ∫ x in (0 : ℝ)..(1 / 2), g₀ (Set.projIcc 0 1 zero_le_one x) ≤ 1 / 2 := by
      calc ∫ x in (0 : ℝ)..(1 / 2), g₀ (Set.projIcc 0 1 zero_le_one x)
          ≤ ∫ _ in (0 : ℝ)..(1 / 2), (1 : ℝ) :=
            intervalIntegral.integral_mono_on (by norm_num)
              (hg_cont.intervalIntegrable (μ := volume) _ _) intervalIntegrable_const
              fun x _ ↦ (abs_le.1 (hg₀_bound _)).2
        _ = 1 / 2 := by rw [intervalIntegral.integral_const, smul_eq_mul]; ring
    have hi_near : -δ * (1 / 2) ≤
        ∫ x in (1 / 2 : ℝ)..(1 / 2 + δ), g₀ (Set.projIcc 0 1 zero_le_one x) := by
      calc -δ * (1 / 2) = ∫ _ in (1 / 2 : ℝ)..(1 / 2 + δ), (-1 / 2 : ℝ) := by
              rw [intervalIntegral.integral_const, smul_eq_mul]; ring
        _ ≤ ∫ x in (1 / 2 : ℝ)..(1 / 2 + δ), g₀ (Set.projIcc 0 1 zero_le_one x) :=
            intervalIntegral.integral_mono_on (by linarith)
              intervalIntegrable_const (hg_cont.intervalIntegrable (μ := volume) _ _)
              fun x hx ↦ by
                have hdist : dist x (1 / 2) < r := by
                  rw [Real.dist_eq, abs_lt]
                  have hδ_r : δ ≤ r / 2 := min_le_right _ _
                  constructor <;> linarith [hx.1, hx.2]
                have hlt := hr_ball hdist
                rw [Real.dist_eq, hmid_eq, abs_lt] at hlt
                linarith [hlt.1]
    have hi_right : -(1 / 2 - δ) ≤
        ∫ x in (1 / 2 + δ)..1, g₀ (Set.projIcc 0 1 zero_le_one x) := by
      calc -(1 / 2 - δ) = ∫ _ in (1 / 2 + δ)..1, (-1 : ℝ) := by
              rw [intervalIntegral.integral_const, smul_eq_mul]; ring
        _ ≤ ∫ x in (1 / 2 + δ)..1, g₀ (Set.projIcc 0 1 zero_le_one x) :=
            intervalIntegral.integral_mono_on (by linarith [min_le_left (1 / 4) (r / 2)])
              intervalIntegrable_const (hg_cont.intervalIntegrable (μ := volume) _ _)
              fun x _ ↦ (abs_le.1 (hg₀_bound _)).1
    have hlt_one : signedHalfIntegralCLM g₀ < 1 := by
      rw [signedHalfIntegralCLM_apply, hsplit]
      linarith
    linarith [hlam_g₀]


end Papers.arxiv_2412_09894
