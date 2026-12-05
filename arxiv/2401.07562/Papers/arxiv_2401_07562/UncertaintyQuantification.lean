module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chris. J. Oates, Toni Karvonen, Aretha L.
   Teckentrup, Marina Strocchi, Steven A. Niederer, "Probabilistic Richardson Extrapolation",
   arXiv:2401.07562 (v1), https://arxiv.org/abs/2401.07562v1. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2401_07562.Convergence

import Mathlib.Analysis.Analytic.Uniqueness

/-!
# Asymptotic Over-Confidence Prevention for Gauss–Richardson Extrapolation

This module formalizes Section 2.6 (`\label{subsec: UQ}`, Proposition 9) and its proof in
Appendix B.8 of
Oates, Karvonen, Teckentrup, Strocchi, and Niederer, *Probabilistic Richardson Extrapolation*
(`arXiv:2401.07562v1`), proved under standard Lean axioms.

## Source correspondence & main declarations

* **Polynomial non-vanishing density and reproducing-section minimal-norm bounds** (Appendix
  B.8): `dense_unitBox_ne_zero_of_mem_euclideanPolySubspace`,
  `dense_unitBox_ne_zero_of_exists_mem`, `abs_apply_le_sqrt_diag_mul_norm_kolmogorovSpace`,
  `div_sqrt_diag_le_norm_kolmogorovSpace`, `norm_pointEvalMin_kolmogorovSpace`.
* **Clamped scaled hypercube design and standardized extrapolation error** (Section 2.6):
  `clampedUnitBoxDesign`,
  `greStandardizedError`, `greStandardizedError_eq_of_mem_Ioc`,
  `greStandardizedError_le_iff_mem_greCredibleInterval`.
* **Proposition 9 (`\label{prop: not over-confident}`, asymptotic over-confidence prevention)**:
  `gre_not_asymptotically_overconfident_eventually`,
  `gre_not_asymptotically_overconfident_limsup`,
  `gre_not_asymptotically_overconfident_of_ne_zero`,
  `gre_not_asymptotically_overconfident_spectral`, and witness
  `exists_gre_not_overconfident_witness`.
-/

public section

open Set Filter Function Matrix ProbabilityTheory InnerProductSpace
open scoped Matrix Real Topology BigOperators ContDiff InnerProductSpace

namespace Papers.arxiv_2401_07562
private abbrev Vec (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-! ### 1. Polynomial Non-Vanishing Density and Homogeneous Nodal Scaling on Hypercubes -/
section PolynomialScaling
private lemma analyticOnNhd_of_mem_euclideanPolySubspace {d r : ℕ} {b : Vec d → ℝ}
    (hb : b ∈ RadialBasis.euclideanPolySubspace d r) : AnalyticOnNhd ℝ b Set.univ := by
  rw [RadialBasis.euclideanPolySubspace_def] at hb
  induction hb using Submodule.span_induction with
  | mem _ hu =>
    obtain ⟨α, rfl⟩ := hu; dsimp only
    rw [show RadialBasis.euclideanMonomial d α.1 =
        fun x : Vec d ↦ ∏ j ∈ Finset.univ, (EuclideanSpace.proj (𝕜 := ℝ) j x) ^ (α.1 j) by
      ext x; rfl]
    exact Finset.analyticOnNhd_fun_prod Finset.univ fun j _ ↦
      ((EuclideanSpace.proj (𝕜 := ℝ) j).analyticOnNhd Set.univ).pow (α.1 j)
  | zero => exact analyticOnNhd_const
  | add _ _ _ _ hu hv => exact hu.add hv
  | smul _ _ _ hu => exact analyticOnNhd_const.mul hu
/-- For every nonzero polynomial $b \in \pi_r(\mathbb{R}^d)$, the non-vanishing locus
$\{\mathbf{z} \in \mathcal{X} \mid b(\mathbf{z}) \ne 0\}$ is dense in `unitBox d`. -/
theorem dense_unitBox_ne_zero_of_mem_euclideanPolySubspace {d r : ℕ}
    {b : EuclideanSpace ℝ (Fin d) → ℝ}
    (hb : b ∈ RadialBasis.euclideanPolySubspace d r) (hb_ne : b ≠ 0) :
    Dense {z : ↥(unitBox d) | b z.1 ≠ 0} := fun z₀ ↦ by
  rw [Metric.mem_closure_iff]; intro ε hε; by_contra hnone
  let U : Set (Vec d) := ⋂ k : Fin d, (EuclideanSpace.proj (𝕜 := ℝ) k) ⁻¹' Set.Ioo (0 : ℝ) 1
  have hU_open : IsOpen U := isOpen_iInter_of_finite fun k ↦
    isOpen_Ioo.preimage (EuclideanSpace.proj (𝕜 := ℝ) k).continuous
  have hU_sub : U ⊆ unitBox d := fun y hy ↦ mem_unitBox_iff.mpr fun k ↦
    Set.Ioo_subset_Icc_self (by simpa using Set.mem_iInter.mp hy k)
  let c : Vec d := WithLp.toLp 2 (fun _ : Fin d ↦ (1 / 2 : ℝ))
  have hden : 0 < 2 * (‖z₀.1 - c‖ + 1) := by positivity
  let t : ℝ := min (1 / 2) (ε / (2 * (‖z₀.1 - c‖ + 1)))
  have ht_pos : 0 < t := lt_min (by norm_num) (div_pos hε hden)
  have ht_lt_one : t < 1 := (min_le_left _ _).trans_lt (by norm_num)
  let w : Vec d := (1 - t) • z₀.1 + t • c
  have hw_U : w ∈ U := by
    simp only [U, Set.mem_iInter, Set.mem_preimage]; intro k
    obtain ⟨hz0, hz1⟩ := mem_unitBox_iff.mp z₀.2 k
    change (1 - t) * z₀.1 k + t * (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1
    exact ⟨by nlinarith, by nlinarith⟩
  have hw_ball : w ∈ Metric.ball z₀.1 ε := by
    rw [Metric.mem_ball, dist_eq_norm,
      show w - z₀.1 = -(t • (z₀.1 - c)) by dsimp only [w]; rw [sub_smul, one_smul, smul_sub]; abel,
      norm_neg, norm_smul, Real.norm_of_nonneg ht_pos.le]
    calc t * ‖z₀.1 - c‖
        ≤ (ε / (2 * (‖z₀.1 - c‖ + 1))) * (‖z₀.1 - c‖ + 1) :=
          mul_le_mul (min_le_right _ _) (by linarith) (norm_nonneg _) (div_pos hε hden).le
      _ = ε / 2 := by field_simp [hden.ne']
      _ < ε := half_lt_self hε
  have hev : b =ᶠ[𝓝 w] 0 :=
    Filter.eventually_of_mem ((hU_open.inter Metric.isOpen_ball).mem_nhds ⟨hw_U, hw_ball⟩)
      fun y ⟨hyU, hyB⟩ ↦ by
        by_contra hby
        exact hnone ⟨⟨y, hU_sub hyU⟩, hby, by rwa [Subtype.dist_eq, dist_comm, ← Metric.mem_ball]⟩
  exact hb_ne ((analyticOnNhd_of_mem_euclideanPolySubspace hb).eq_of_eventuallyEq
    analyticOnNhd_const hev)
/-- Companion density criterion when $b \in \pi_r(\mathbb{R}^d)$ is nonzero at some point of
`unitBox d`. -/
theorem dense_unitBox_ne_zero_of_exists_mem {d r : ℕ} {b : EuclideanSpace ℝ (Fin d) → ℝ}
    (hb : b ∈ RadialBasis.euclideanPolySubspace d r) (hex : ∃ z ∈ unitBox d, b z ≠ 0) :
    Dense {z : ↥(unitBox d) | b z.1 ≠ 0} :=
  dense_unitBox_ne_zero_of_mem_euclideanPolySubspace hb fun h0 ↦ by
    obtain ⟨z, -, hbz⟩ := hex; exact hbz (congrFun h0 z)
private lemma poly_ne_zero_of_posDef_scaledErrorGram {α ι : Type*} [Nonempty ι]
    {b : α → ℝ} {ke : α → α → ℝ} {z : ι → α} (hKb : (scaledErrorGram b ke z).PosDef) : b ≠ 0 := by
  classical
  rintro rfl; obtain ⟨i₁⟩ := ‹Nonempty ι›
  let v : ι →₀ ℝ := Finsupp.single i₁ 1
  have hpos := hKb.2 (Finsupp.single_ne_zero.mpr one_ne_zero : v ≠ 0)
  have hzero : (v.sum fun i vi ↦ v.sum fun j vj ↦ star vi * scaledErrorGram 0 ke z i j * vj) = 0 :=
    by simp [scaledErrorGram_apply]
  linarith
private lemma exists_homogeneous_decomp_of_mem_euclideanPolySubspace {d r : ℕ} {b : Vec d → ℝ}
    (hb : b ∈ RadialBasis.euclideanPolySubspace d r) :
    ∃ bm : Fin (r + 1) → Vec d → ℝ,
      (∀ m : Fin (r + 1), bm m ∈ RadialBasis.euclideanPolySubspace d r) ∧
      (∀ (m : Fin (r + 1)) (t : ℝ) (z : Vec d), bm m (t • z) = t ^ (m : ℕ) * bm m z) ∧
      (∀ z : Vec d, b z = ∑ m : Fin (r + 1), bm m z) := by
  rw [RadialBasis.euclideanPolySubspace_def] at hb
  induction hb using Submodule.span_induction with
  | mem _ hu =>
    obtain ⟨α, rfl⟩ := hu
    let mα : Fin (r + 1) := ⟨∑ j : Fin d, α.1 j, Nat.lt_succ_of_le α.2⟩
    refine ⟨fun m ↦ if m = mα then RadialBasis.euclideanMonomial d α.1 else 0,
      fun m ↦ ?_, fun m t z ↦ ?_, fun z ↦ ?_⟩
    · dsimp only; split_ifs
      · exact RadialBasis.euclideanMonomial_mem_euclideanPolySubspace α.2
      · exact (RadialBasis.euclideanPolySubspace d r).zero_mem
    · dsimp only; split_ifs with hm
      · subst hm
        change (∏ j : Fin d, (t * z j) ^ (α.1 j)) =
          t ^ (∑ j : Fin d, α.1 j) * ∏ j : Fin d, (z j) ^ (α.1 j)
        simp_rw [mul_pow]; rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
      · simp
    · rw [Finset.sum_eq_single mα (fun m _ hm ↦ by simp [hm]) (by simp)]; simp
  | zero => exact ⟨0, fun _ ↦ (RadialBasis.euclideanPolySubspace d r).zero_mem, by simp, by simp⟩
  | add _ _ _ _ hu hv =>
    obtain ⟨bu, hbu_mem, hbu_hom, hbu_sum⟩ := hu; obtain ⟨bv, hbv_mem, hbv_hom, hbv_sum⟩ := hv
    exact ⟨fun m ↦ bu m + bv m,
      fun m ↦ (RadialBasis.euclideanPolySubspace d r).add_mem (hbu_mem m) (hbv_mem m),
      fun m t z ↦ by dsimp; rw [hbu_hom, hbv_hom, mul_add],
      fun z ↦ by dsimp; rw [hbu_sum, hbv_sum, ← Finset.sum_add_distrib]⟩
  | smul c _ _ hu =>
    obtain ⟨bu, hbu_mem, hbu_hom, hbu_sum⟩ := hu
    exact ⟨fun m ↦ c • bu m, fun m ↦ (RadialBasis.euclideanPolySubspace d r).smul_mem c (hbu_mem m),
      fun m t z ↦ by dsimp; rw [hbu_hom]; ring, fun z ↦ by dsimp; rw [hbu_sum, Finset.mul_sum]⟩
private lemma continuous_sum_finset {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun h : ℝ ↦ ∑ i ∈ s, f i h) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
private lemma exists_design_node_polynomial_scaling_bound {d r : ℕ} [NeZero d]
    {ι : Type*} [Finite ι] {x : ι → Vec d} (hx : Set.range x ⊆ unitBox d)
    {b : Vec d → ℝ} (hb : b ∈ RadialBasis.euclideanPolySubspace d r) (hb_ne : b ≠ 0)
    (hrho₁ : Metric.boxFillDistance (Set.range x) (unitBox d) ≤
      1 / ((RadialBasis.madychGamma d : ℝ) * ((r + 1 : ℕ) : ℝ))) :
    ∃ (i₀ : ι) (B_poly : ℝ), 0 ≤ B_poly ∧
      ∀ᶠ h in 𝓝[>] (0 : ℝ), b (h • x i₀) ≠ 0 ∧
        Shepard.supNormOn (scaledBox d h) b ≤ B_poly * |b (h • x i₀)| := by
  classical
  obtain ⟨bm, hbm_mem, hbm_hom, hb_sum⟩ :=
    exists_homogeneous_decomp_of_mem_euclideanPolySubspace hb
  let S : Finset (Fin (r + 1)) := Finset.univ.filter fun m ↦ bm m ≠ 0
  have hS_ne : S.Nonempty := by
    by_contra hS_emp; rw [Finset.not_nonempty_iff_eq_empty] at hS_emp
    refine hb_ne (funext fun z ↦ ?_); rw [hb_sum z]; refine Finset.sum_eq_zero fun m _ ↦ ?_
    have hm_not : m ∉ S := by simp [hS_emp]
    have hbm_m : bm m = 0 := by simpa [S] using hm_not
    simp [hbm_m]
  let m₀ : Fin (r + 1) := S.min' hS_ne
  have hm₀_ne : bm m₀ ≠ 0 := (Finset.mem_filter.mp (Finset.min'_mem S hS_ne)).2
  have hbm_lt (m : Fin (r + 1)) (hm : m < m₀) : bm m = 0 := by
    by_contra hne
    exact not_le_of_gt hm (Finset.min'_le S m (Finset.mem_filter.mpr ⟨Finset.mem_univ m, hne⟩))
  have hex_i₀ : ∃ i₀ : ι, bm m₀ (x i₀) ≠ 0 := by
    by_contra hall; push Not at hall
    have hrho_cast : Metric.boxFillDistance (Set.range x) (Metric.euclideanBox 0 1) ≤
        1 / ((RadialBasis.madychGamma d : ℝ) * ((r : ℝ) + 1)) := by
      simpa [Nat.cast_add, Nat.cast_one] using hrho₁
    exact hm₀_ne (RadialBasis.eq_of_eqOn_range_of_boxFillDistance_le 0 zero_lt_one x hx hrho_cast
      (hbm_mem m₀) (RadialBasis.euclideanPolySubspace d r).zero_mem hall)
  obtain ⟨i₀, hi₀⟩ := hex_i₀
  let C_top : ℝ := ∑ m : Fin (r + 1), Shepard.supNormOn (unitBox d) (bm m)
  have hC_top_nn : 0 ≤ C_top := Finset.sum_nonneg fun _ _ ↦ Shepard.supNormOn_nonneg (unitBox d) _
  have hsup_le {h : ℝ} (hh : h ∈ Set.Ioc (0 : ℝ) 1) :
      Shepard.supNormOn (scaledBox d h) b ≤ C_top * h ^ (m₀ : ℕ) := by
    refine csSup_le ((Metric.nonempty_euclideanBox 0 hh.1.le).image _) ?_
    rintro _ ⟨y, hy, rfl⟩; dsimp only
    let z : Vec d := h⁻¹ • y
    have hz : z ∈ unitBox d := mem_unitBox_iff.mpr fun k ↦ by
      obtain ⟨hy0, hyh⟩ := mem_scaledBox_iff.mp hy k
      change 0 ≤ h⁻¹ * y k ∧ h⁻¹ * y k ≤ 1
      exact ⟨mul_nonneg (inv_nonneg.mpr hh.1.le) hy0, (inv_mul_le_iff₀ hh.1).mpr (by linarith)⟩
    rw [show y = h • z from (smul_inv_smul₀ hh.1.ne' y).symm, hb_sum (h • z)]
    refine (Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_sum fun m _ ↦ ?_).trans_eq (Finset.sum_mul ..).symm)
    rw [hbm_hom m h z]
    by_cases hlt : m < m₀
    · rw [hbm_lt m hlt, Pi.zero_apply, mul_zero, abs_zero]
      exact mul_nonneg (Shepard.supNormOn_nonneg (unitBox d) _) (pow_nonneg hh.1.le _)
    · have hpow : h ^ (m : ℕ) ≤ h ^ (m₀ : ℕ) := pow_le_pow_of_le_one hh.1.le hh.2 (not_lt.mp hlt)
      have habs : |bm m z| ≤ Shepard.supNormOn (unitBox d) (bm m) := Shepard.abs_le_supNormOn
        (((Metric.isCompact_euclideanBox (0 : Vec d) 1).image
          (RadialBasis.continuous_of_mem_euclideanPolySubspace (hbm_mem m)).abs).bddAbove) hz
      rw [abs_mul, abs_of_nonneg (pow_nonneg hh.1.le _), mul_comm]
      exact mul_le_mul habs hpow (pow_nonneg hh.1.le _) (Shepard.supNormOn_nonneg _ _)
  let q : ℝ → ℝ := fun h ↦ ∑ m : Fin (r + 1),
    if m < m₀ then 0 else h ^ ((m : ℕ) - (m₀ : ℕ)) * bm m (x i₀)
  have hq_cont : Continuous q := continuous_sum_finset Finset.univ fun m _ ↦ by
    split_ifs
    · exact continuous_const
    · exact (continuous_pow _).mul continuous_const
  have hq_zero : q 0 = bm m₀ (x i₀) := by
    dsimp [q]; refine (Finset.sum_eq_single m₀ (fun m _ hm ↦ ?_) (by simp)).trans (by simp)
    split_ifs with hlt
    · rfl
    · rw [zero_pow (Nat.sub_ne_zero_of_lt (lt_of_le_of_ne (not_lt.mp hlt)
        fun hv ↦ hm (Fin.ext hv.symm))), zero_mul]
  have hq_eq {h : ℝ} (hh : 0 < h) : (h ^ (m₀ : ℕ))⁻¹ * b (h • x i₀) = q h := by
    rw [hb_sum (h • x i₀), Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [hbm_hom m h (x i₀)]; split_ifs with hlt
    · simp [hbm_lt m hlt]
    · rw [show h ^ (m : ℕ) = h ^ (m₀ : ℕ) * h ^ ((m : ℕ) - (m₀ : ℕ)) by
        rw [← pow_add, Nat.add_sub_of_le (not_lt.mp hlt)],
        mul_assoc, inv_mul_cancel_left₀ (pow_ne_zero _ hh.ne')]
  have htend : Tendsto (fun h : ℝ ↦ |(h ^ (m₀ : ℕ))⁻¹ * b (h • x i₀)|) (𝓝[>] 0)
      (𝓝 |bm m₀ (x i₀)|) := by
    refine ((hq_zero ▸ (hq_cont.tendsto 0).abs).mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with h hh; exact congrArg abs (hq_eq hh).symm
  have habs_pos : 0 < |bm m₀ (x i₀)| := abs_pos.mpr hi₀
  refine ⟨i₀, 2 * C_top / |bm m₀ (x i₀)|, by positivity, ?_⟩
  filter_upwards [Ioc_mem_nhdsGT zero_lt_one,
    htend.eventually (Ioi_mem_nhds (half_lt_self habs_pos))] with h hh hgt
  have hpow_pos : 0 < h ^ (m₀ : ℕ) := pow_pos hh.1 _
  have hgt' : |bm m₀ (x i₀)| / 2 < |(h ^ (m₀ : ℕ))⁻¹ * b (h • x i₀)| := hgt
  rw [abs_mul, abs_inv, abs_of_pos hpow_pos, lt_inv_mul_iff₀' hpow_pos] at hgt'
  have hbi₀_pos : 0 < |b (h • x i₀)| := lt_trans (by positivity) hgt'
  refine ⟨abs_pos.mp hbi₀_pos, (hsup_le hh).trans ?_⟩
  rw [div_mul_eq_mul_div, le_div_iff₀ habs_pos]; nlinarith [hC_top_nn]
end PolynomialScaling

/-! ### 2. Reproducing-Section Minimal-Norm Bound and Standardized Extrapolation Ratio -/
section PointEvalAndRatio
/-- Pointwise Cauchy–Schwarz reproducing bound $|u(z')| \le \sqrt{K(z', z')} \|u\|$ in
`hk.KolmogorovSpace`. -/
theorem abs_apply_le_sqrt_diag_mul_norm_kolmogorovSpace {Ω : Type*} {K : Ω → Ω → ℝ}
    (hk : Matrix.PosSemidef K) (u : hk.KolmogorovSpace) (z' : Ω) :
    let : RKHS ℝ hk.KolmogorovSpace Ω ℝ := hk.rkhs
    |u z'| ≤ √(K z' z') * ‖u‖ := by
  intro _
  have hsq : ‖hk.kolmogorovFeature z'‖ ^ 2 = K z' z' := by simp [hk.norm_kolmogorovFeature_sq]
  rw [← hsq, Real.sqrt_sq (norm_nonneg _), hk.rkhs_apply]
  exact abs_real_inner_le_norm (hk.kolmogorovFeature z') u
/-- Lower bound $\|u\| \ge |u(z')| / \sqrt{K(z', z')}$ in `hk.KolmogorovSpace`. -/
theorem div_sqrt_diag_le_norm_kolmogorovSpace {Ω : Type*} {K : Ω → Ω → ℝ}
    (hk : Matrix.PosSemidef K) (u : hk.KolmogorovSpace) {z' : Ω} (hz' : 0 < K z' z') :
    let : RKHS ℝ hk.KolmogorovSpace Ω ℝ := hk.rkhs
    |u z'| / √(K z' z') ≤ ‖u‖ := by
  intro _; rw [div_le_iff₀ (Real.sqrt_pos.mpr hz'), mul_comm]
  exact abs_apply_le_sqrt_diag_mul_norm_kolmogorovSpace hk u z'
/-- Minimal-norm point-evaluation representer in `KolmogorovSpace` (Paulsen and Raghupathi 2016):
the scaled feature $(c / K(z', z'))\,K(\cdot, z')$ evaluates to $c$ at $z'$ and minimizes the
Hilbert-space norm among all functions in `hk.KolmogorovSpace` taking value $c$ at $z'$. -/
theorem norm_pointEvalMin_kolmogorovSpace {Ω : Type*} {K : Ω → Ω → ℝ} (hk : Matrix.PosSemidef K)
    {z' : Ω} (hz' : 0 < K z' z') (c : ℝ) :
    let : RKHS ℝ hk.KolmogorovSpace Ω ℝ := hk.rkhs
    let g : hk.KolmogorovSpace := (c / K z' z') • hk.kolmogorovFeature z'
    g z' = c ∧ ‖g‖ = |c| / √(K z' z') ∧ ∀ u : hk.KolmogorovSpace, u z' = c → ‖g‖ ≤ ‖u‖ := by
  intro _ g
  have hsqrt_pos : 0 < √(K z' z') := Real.sqrt_pos.mpr hz'
  have hfeat_sq : ‖hk.kolmogorovFeature z'‖ ^ 2 = K z' z' := by simp [hk.norm_kolmogorovFeature_sq]
  have hfeat_norm : ‖hk.kolmogorovFeature z'‖ = √(K z' z') := by
    rw [← hfeat_sq, Real.sqrt_sq (norm_nonneg _)]
  have hg_eval : g z' = c := by
    dsimp [g]
    rw [hk.rkhs_apply, real_inner_smul_right, hk.inner_kolmogorovFeature, div_mul_cancel₀ _ hz'.ne']
  have hg_norm : ‖g‖ = |c| / √(K z' z') := by
    dsimp [g]
    rw [norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos hz', hfeat_norm, eq_div_iff hsqrt_pos.ne']
    calc |c| / K z' z' * √(K z' z') * √(K z' z')
        = |c| / K z' z' * (√(K z' z') * √(K z' z')) := by ring
      _ = |c| := by rw [Real.mul_self_sqrt hz'.le, div_mul_cancel₀ _ hz'.ne']
  exact ⟨hg_eval, hg_norm, fun u hu ↦ by
    rw [hg_norm, ← hu]; exact div_sqrt_diag_le_norm_kolmogorovSpace hk u hz'⟩
/-- Total clamped scaled design $\mathrm{clamp}_{[0, 1]}(h)\,\mathbf{x}_i \in \mathcal{X}$,
coinciding with `scaledUnitBoxDesign hx hh i` for every $h \in (0, 1]$. -/
def clampedUnitBoxDesign {d : ℕ} {ι : Type*} {x : ι → EuclideanSpace ℝ (Fin d)}
    (hx : Set.range x ⊆ unitBox d) (h : ℝ) (i : ι) : ↥(unitBox d) :=
  ⟨max 0 (min h 1) • x i, mem_unitBox_iff.mpr fun k ↦
    ⟨mul_nonneg (le_max_left 0 _) (mem_unitBox_iff.mp (hx ⟨i, rfl⟩) k).1,
      (mul_le_mul_of_nonneg_left (mem_unitBox_iff.mp (hx ⟨i, rfl⟩) k).2 (le_max_left 0 _)).trans
        (by linarith [max_le zero_le_one (min_le_right h 1)])⟩⟩
/-- Definitional expansion of `clampedUnitBoxDesign`. -/
lemma clampedUnitBoxDesign_def {d : ℕ} {ι : Type*} {x : ι → EuclideanSpace ℝ (Fin d)}
    (hx : Set.range x ⊆ unitBox d) (h : ℝ) (i : ι) :
    (clampedUnitBoxDesign hx h i : EuclideanSpace ℝ (Fin d)) = max 0 (min h 1) • x i := by rfl
/-- For $h \in (0, 1]$, `clampedUnitBoxDesign hx h i` equals `scaledUnitBoxDesign hx hh i`. -/
@[simp, grind =]
lemma clampedUnitBoxDesign_eq_scaledUnitBoxDesign {d : ℕ} {ι : Type*}
    {x : ι → EuclideanSpace ℝ (Fin d)} (hx : Set.range x ⊆ unitBox d) {h : ℝ}
    (hh : h ∈ Set.Ioc (0 : ℝ) 1) (i : ι) :
    clampedUnitBoxDesign hx h i = scaledUnitBoxDesign hx hh i :=
  Subtype.ext <| by
    rw [clampedUnitBoxDesign_def, coe_scaledUnitBoxDesign, min_eq_left hh.2, max_eq_right hh.1.le]
/-- At $h = 0$, `clampedUnitBoxDesign hx 0 i` equals `unitBoxZero d`. -/
@[simp, grind =]
lemma clampedUnitBoxDesign_zero {d : ℕ} {ι : Type*} {x : ι → EuclideanSpace ℝ (Fin d)}
    (hx : Set.range x ⊆ unitBox d) (i : ι) :
    clampedUnitBoxDesign hx 0 i = unitBoxZero d :=
  Subtype.ext <| by rw [clampedUnitBoxDesign_def, coe_unitBoxZero]; simp
/-- Continuity of $h \mapsto \text{clampedUnitBoxDesign } hx\ h\ i$. -/
theorem continuous_clampedUnitBoxDesign {d : ℕ} {ι : Type*} {x : ι → EuclideanSpace ℝ (Fin d)}
    (hx : Set.range x ⊆ unitBox d) (i : ι) :
    Continuous (fun h : ℝ ↦ clampedUnitBoxDesign hx h i) :=
  ((continuous_const.max (continuous_id.min continuous_const)).smul continuous_const).subtype_mk _
/-- Standardized Gauss–Richardson extrapolation error ratio
$|f(\mathbf{0}) - m_n^h[f](\mathbf{0})| / \sqrt{k_n^h[f](\mathbf{0}, \mathbf{0})}$ along the scaled
design $X_n^h$. -/
noncomputable def greStandardizedError {d : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : EuclideanSpace ℝ (Fin d) → ℝ)
    (ke : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    {x : ι → EuclideanSpace ℝ (Fin d)} (hx : Set.range x ⊆ unitBox d)
    (f : ↥(unitBox d) → ℝ) (h : ℝ) : ℝ :=
  let yh : ι → ℝ := fun i ↦ f (clampedUnitBoxDesign hx h i)
  |f (unitBoxZero d) - grePosteriorMean b ke (fun i ↦ h • x i) yh 0| /
    √(grePosteriorCov b ke (fun i ↦ h • x i) yh 0 0)
/-- Definitional expansion of `greStandardizedError`. -/
lemma greStandardizedError_def {d : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : EuclideanSpace ℝ (Fin d) → ℝ)
    (ke : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    {x : ι → EuclideanSpace ℝ (Fin d)} (hx : Set.range x ⊆ unitBox d)
    (f : ↥(unitBox d) → ℝ) (h : ℝ) :
    greStandardizedError b ke hx f h =
      let yh : ι → ℝ := fun i ↦ f (clampedUnitBoxDesign hx h i)
      |f (unitBoxZero d) - grePosteriorMean b ke (fun i ↦ h • x i) yh 0| /
        √(grePosteriorCov b ke (fun i ↦ h • x i) yh 0 0) := by rfl
/-- `greStandardizedError` is everywhere nonnegative. -/
theorem greStandardizedError_nonneg {d : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : EuclideanSpace ℝ (Fin d) → ℝ)
    (ke : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    {x : ι → EuclideanSpace ℝ (Fin d)} (hx : Set.range x ⊆ unitBox d)
    (f : ↥(unitBox d) → ℝ) (h : ℝ) :
    0 ≤ greStandardizedError b ke hx f h :=
  div_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)
/-- For $h \in (0, 1]$, `greStandardizedError` evaluates on `scaledUnitBoxDesign hx hh`. -/
theorem greStandardizedError_eq_of_mem_Ioc {d : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : EuclideanSpace ℝ (Fin d) → ℝ)
    (ke : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    {x : ι → EuclideanSpace ℝ (Fin d)} (hx : Set.range x ⊆ unitBox d)
    (f : ↥(unitBox d) → ℝ) {h : ℝ} (hh : h ∈ Set.Ioc (0 : ℝ) 1) :
    greStandardizedError b ke hx f h =
      let yh : ι → ℝ := fun i ↦ f (scaledUnitBoxDesign hx hh i)
      |f (unitBoxZero d) - grePosteriorMean b ke (fun i ↦ h • x i) yh 0| /
        √(grePosteriorCov b ke (fun i ↦ h • x i) yh 0 0) := by
  rw [greStandardizedError_def]; simp only [clampedUnitBoxDesign_eq_scaledUnitBoxDesign hx hh]
/-- Equivalence between bounding `greStandardizedError` by quantile $q$ and coverage of
$f(\mathbf{0})$ by `greCredibleInterval` for $h \in (0, 1]$. -/
theorem greStandardizedError_le_iff_mem_greCredibleInterval {d : ℕ} {ι : Type*} [Fintype ι]
    [DecidableEq ι] (b : EuclideanSpace ℝ (Fin d) → ℝ)
    (ke : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    {x : ι → EuclideanSpace ℝ (Fin d)} (hx : Set.range x ⊆ unitBox d)
    (f : ↥(unitBox d) → ℝ) {h : ℝ} (hh : h ∈ Set.Ioc (0 : ℝ) 1) (q : ℝ) :
    greStandardizedError b ke hx f h ≤ q ↔
      f (unitBoxZero d) ∈ greCredibleInterval b ke (fun i ↦ h • x i)
        (fun i ↦ f (scaledUnitBoxDesign hx hh i)) 0 q := by
  rw [greStandardizedError_eq_of_mem_Ioc b ke hx f hh, greCredibleInterval_def, Set.mem_ofPred_eq]
end PointEvalAndRatio

/-! ### 3. Asymptotic Over-Confidence Prevention -/
section AsymptoticOverConfidence
section
variable {d r s : ℕ} [NeZero d] {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  {x : ι → EuclideanSpace ℝ (Fin d)} {b : EuclideanSpace ℝ (Fin d) → ℝ}
  {ke : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}

private lemma gre_not_overconfident_core_one (hx : Set.range x ⊆ unitBox d)
    (hb : b ∈ RadialBasis.euclideanPolySubspace d r) (hb₀ : b 0 = 0)
    (hke : Matrix.PosSemidef (fun z w : ↥(unitBox d) ↦ ke z.1 w.1))
    (hke_smooth₂ : ContDiffOn ℝ ((2 * 1 : ℕ) : WithTop ℕ∞)
      (Function.uncurry ke) (unitBox d ×ˢ unitBox d))
    (hKb : ∀ h ∈ Set.Ioc (0 : ℝ) 1, (scaledErrorGram b ke (fun i ↦ h • x i)).PosDef)
    (hrho₂ : Metric.boxFillDistance (Set.range x) (unitBox d) ≤
      1 / ((RadialBasis.madychGamma d : ℝ) * ((r + 2 * 1 : ℕ) : ℝ)))
    {f : ↥(unitBox d) → ℝ}
    (hf :
      let hkb := posSemidef_scaledErrorKernel (fun z : ↥(unitBox d) ↦ b z.1) hke
      let : RKHS ℝ hkb.KolmogorovSpace ↥(unitBox d) ℝ := hkb.rkhs
      f ∈ naInformedSpace hkb.KolmogorovSpace)
    {c₀ : ℝ} (hc₀ : c₀ ≠ 0)
    (hsharp : Tendsto (fun z : ↥(unitBox d) ↦ (b z.1)⁻¹ * (f z - f (unitBoxZero d)))
      (𝓝[{z : ↥(unitBox d) | b z.1 ≠ 0}] (unitBoxZero d)) (𝓝 c₀)) :
    let hkb := posSemidef_scaledErrorKernel (fun z : ↥(unitBox d) ↦ b z.1) hke
    let : RKHS ℝ hkb.KolmogorovSpace ↥(unitBox d) ℝ := hkb.rkhs
    let B_lim : ℝ :=
      √((Fintype.card ι : ℝ) * ke 0 0) * naInformedSeminorm hkb.KolmogorovSpace (unitBoxZero d) f /
        |c₀|
    0 < ke 0 0 ∧ 0 < B_lim ∧
      ∃ U : ℝ → ℝ, Tendsto U (𝓝[>] (0 : ℝ)) (𝓝 B_lim) ∧
        ∀ᶠ h in 𝓝[>] (0 : ℝ),
          ∃ hh : h ∈ Set.Ioc (0 : ℝ) 1,
            0 < greSigmaSq b ke (fun i ↦ h • x i) (fun i ↦ f (scaledUnitBoxDesign hx hh i)) ∧
            0 < grePosteriorCov b ke (fun i ↦ h • x i)
              (fun i ↦ f (scaledUnitBoxDesign hx hh i)) 0 0 ∧
            greStandardizedError b ke hx f h ≤ U h := by
  intro hkb _ B_lim
  let : RKHS ℝ hke.KolmogorovSpace ↥(unitBox d) ℝ := hke.rkhs
  let bSub : ↥(unitBox d) → ℝ := fun z ↦ b z.1
  let keSub : ↥(unitBox d) → ↥(unitBox d) → ℝ := fun z w ↦ ke z.1 w.1
  have hbX₀ : bSub (unitBoxZero d) = 0 := by simp [bSub, coe_unitBoxZero, hb₀]
  have hb_ne : b ≠ 0 := poly_ne_zero_of_posDef_scaledErrorGram (hKb 1 ⟨zero_lt_one, le_rfl⟩)
  have hb_dense : Dense {z : ↥(unitBox d) | bSub z ≠ 0} :=
    dense_unitBox_ne_zero_of_mem_euclideanPolySubspace hb hb_ne
  have hkeSub_cont : Continuous (Function.uncurry keSub) :=
    hke_smooth₂.continuousOn.comp_continuous (continuous_subtype_val.prodMap continuous_subtype_val)
      fun p ↦ ⟨p.1.2, p.2.2⟩
  obtain ⟨g, hfg⟩ := (mem_naInformedSpace_iff_exists_centered hkb.rkhs_kernel_one hbX₀).mp hf
  have hsemi : naInformedSeminorm hkb.KolmogorovSpace (unitBoxZero d) f = ‖g‖ :=
    naInformedSeminorm_eq_norm hfg
  let T := scaledErrorKolmogorovEquiv hke hkeSub_cont hb_dense
  let e : hke.KolmogorovSpace := T.symm g
  have he_norm : ‖e‖ = ‖g‖ := T.symm.norm_map g
  have hfe (z : ↥(unitBox d)) : f z = f (unitBoxZero d) + b z.1 * e z := by
    have happ := scaledErrorKolmogorovEquiv_apply hke hkeSub_cont hb_dense e z
    dsimp only at happ; rw [hfg z, ← T.apply_symm_apply g, happ]
  have he_cont : Continuous (fun z : ↥(unitBox d) ↦ e z) := by
    simpa only [hke.rkhs_apply] using (hke.continuous_kolmogorovFeature hkeSub_cont).inner
      continuous_const
  have hne_bot : (𝓝[{z : ↥(unitBox d) | b z.1 ≠ 0}] (unitBoxZero d)).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.mp (hb_dense (unitBoxZero d))
  have he_lim : Tendsto (fun z : ↥(unitBox d) ↦ (b z.1)⁻¹ * (f z - f (unitBoxZero d)))
      (𝓝[{z : ↥(unitBox d) | b z.1 ≠ 0}] (unitBoxZero d)) (𝓝 (e (unitBoxZero d))) := by
    refine (he_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z (hz : b z.1 ≠ 0)
    rw [hfe z, add_sub_cancel_left, inv_mul_cancel_left₀ hz]
  have he₀ : e (unitBoxZero d) = c₀ := tendsto_nhds_unique he_lim hsharp
  have hc₀_le : |c₀| ≤ √(ke 0 0) * ‖e‖ := by
    simpa [he₀, coe_unitBoxZero] using
      abs_apply_le_sqrt_diag_mul_norm_kolmogorovSpace hke e (unitBoxZero d)
  have hc₀_pos : 0 < |c₀| := abs_pos.mpr hc₀
  have hke0_nn : 0 ≤ ke 0 0 := by
    have hsq : ‖hke.kolmogorovFeature (unitBoxZero d)‖ ^ 2 = ke 0 0 := by
      simp [hke.norm_kolmogorovFeature_sq, coe_unitBoxZero]
    exact hsq ▸ sq_nonneg _
  have hke0_pos : 0 < ke 0 0 := by
    by_contra hle; rw [le_antisymm (not_lt.mp hle) hke0_nn, Real.sqrt_zero, zero_mul] at hc₀_le
    linarith
  have he_pos : 0 < ‖e‖ := by
    by_contra hle; rw [le_antisymm (not_lt.mp hle) (norm_nonneg e), mul_zero] at hc₀_le; linarith
  have hcard_pos : 0 < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hBlim_pos : 0 < B_lim := by
    dsimp [B_lim]; rw [hsemi, ← he_norm]
    exact div_pos (mul_pos (Real.sqrt_pos.mpr (mul_pos hcard_pos hke0_pos)) he_pos) hc₀_pos
  have hγ_pos : 0 < (RadialBasis.madychGamma d : ℝ) :=
    Nat.cast_pos.mpr (RadialBasis.madychGamma_pos d)
  have hrho₁ : Metric.boxFillDistance (Set.range x) (unitBox d) ≤
      1 / ((RadialBasis.madychGamma d : ℝ) * ((r + 1 : ℕ) : ℝ)) :=
    hrho₂.trans <| one_div_le_one_div_of_le (mul_pos hγ_pos (by exact_mod_cast Nat.succ_pos r))
      (mul_le_mul_of_nonneg_left (by exact_mod_cast (by omega : r + 1 ≤ r + 2 * 1)) hγ_pos.le)
  obtain ⟨i₀, B_poly, _, hpoly_ev⟩ :=
    exists_design_node_polynomial_scaling_bound hx hb hb_ne hrho₁
  let yh : ℝ → ι → ℝ := fun h i ↦ f (clampedUnitBoxDesign hx h i)
  let gh : ℝ → hkb.KolmogorovSpace := fun h ↦
    RKHS.kernelInterpolant hkb.KolmogorovSpace (clampedUnitBoxDesign hx h)
      (fun i ↦ yh h i - grePosteriorMean b ke (fun j ↦ h • x j) (yh h) 0)
  let eh : ℝ → hke.KolmogorovSpace := fun h ↦ T.symm (gh h)
  let rem : ℝ → ℝ := fun h ↦
    (b (h • x i₀))⁻¹ * (f (unitBoxZero d) - grePosteriorMean b ke (fun j ↦ h • x j) (yh h) 0)
  have heh_eq {h : ℝ} (hh : h ∈ Set.Ioc (0 : ℝ) 1) (hbi₀ : b (h • x i₀) ≠ 0) :
      eh h (clampedUnitBoxDesign hx h i₀) = e (clampedUnitBoxDesign hx h i₀) + rem h := by
    have hcol : (RKHS.collocationMatrix hkb.KolmogorovSpace
        (clampedUnitBoxDesign hx h)).PosDef := by
      rw [show RKHS.collocationMatrix hkb.KolmogorovSpace (clampedUnitBoxDesign hx h) =
          scaledErrorGram b ke (fun j ↦ h • x j) by
        ext i j; rw [RKHS.collocationMatrix_apply, hkb.rkhs_kernel_one,
          clampedUnitBoxDesign_eq_scaledUnitBoxDesign hx hh,
          clampedUnitBoxDesign_eq_scaledUnitBoxDesign hx hh, scaledErrorGram_apply]
        rw [scaledErrorKernel_def, scaledErrorKernel_def,
          coe_scaledUnitBoxDesign, coe_scaledUnitBoxDesign]]
      exact hKb h hh
    have hnode := RKHS.kernelInterpolant_apply_node hcol
      (fun i ↦ yh h i - grePosteriorMean b ke (fun j ↦ h • x j) (yh h) 0) i₀
    change gh h (clampedUnitBoxDesign hx h i₀) = _ at hnode
    have happ := scaledErrorKolmogorovEquiv_apply hke hkeSub_cont hb_dense (eh h)
      (clampedUnitBoxDesign hx h i₀)
    dsimp only [bSub] at happ
    rw [T.apply_symm_apply, clampedUnitBoxDesign_eq_scaledUnitBoxDesign hx hh,
      coe_scaledUnitBoxDesign] at happ
    rw [clampedUnitBoxDesign_eq_scaledUnitBoxDesign hx hh] at ⊢
    have hgh_i₀ : gh h (scaledUnitBoxDesign hx hh i₀) =
        f (scaledUnitBoxDesign hx hh i₀) -
          grePosteriorMean b ke (fun j ↦ h • x j) (yh h) 0 := by
      rw [← clampedUnitBoxDesign_eq_scaledUnitBoxDesign hx hh, hnode]
    have hfe_i₀ := hfe (scaledUnitBoxDesign hx hh i₀); rw [coe_scaledUnitBoxDesign] at hfe_i₀
    have hlin : b (h • x i₀) * eh h (scaledUnitBoxDesign hx hh i₀) =
        b (h • x i₀) * e (scaledUnitBoxDesign hx hh i₀) +
          (f (unitBoxZero d) - grePosteriorMean b ke (fun j ↦ h • x j) (yh h) 0) := by
      linarith [happ, hgh_i₀, hfe_i₀]
    calc eh h (scaledUnitBoxDesign hx hh i₀)
        = (b (h • x i₀))⁻¹ * (b (h • x i₀) * eh h (scaledUnitBoxDesign hx hh i₀)) :=
          (inv_mul_cancel_left₀ hbi₀ _).symm
      _ = e (scaledUnitBoxDesign hx hh i₀) + rem h := by
          dsimp only [rem]; rw [hlin, mul_add, inv_mul_cancel_left₀ hbi₀]
  let C_conv : ℝ := finiteSmoothnessConst d r 1 ke *
    (Metric.boxFillDistance (Set.range x) (unitBox d)) ^ 1 * ‖g‖
  have hC_conv_nn : 0 ≤ C_conv := mul_nonneg (mul_nonneg (finiteSmoothnessConst_nonneg d r 1 ke)
    (pow_nonneg (Metric.boxFillDistance_nonneg _ _) 1)) (norm_nonneg g)
  have hrem_tend : Tendsto rem (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hmaj : Tendsto (fun h : ℝ ↦ C_conv * B_poly * h) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      simpa using ((tendsto_id : Tendsto id (𝓝 (0 : ℝ)) (𝓝 0)).const_mul
        (C_conv * B_poly)).mono_left nhdsWithin_le_nhds
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hmaj
    filter_upwards [Ioc_mem_nhdsGT zero_lt_one, hpoly_ev] with h hh ⟨hbi₀, hb_sup⟩
    rw [Real.norm_eq_abs]; dsimp [rem, yh]
    simp only [clampedUnitBoxDesign_eq_scaledUnitBoxDesign hx hh]
    have hthm2 := gre_higherOrder_convergence_finiteSmoothness hkb.KolmogorovSpace hx hh hb hb₀
      hke_smooth₂ (hKb h hh) hkb.rkhs_kernel_one hrho₂ hf
    have hthm2' : |f (unitBoxZero d) -
          grePosteriorMean b ke (fun j ↦ h • x j) (fun i ↦ f (scaledUnitBoxDesign hx hh i)) 0| ≤
        C_conv * h * Shepard.supNormOn (scaledBox d h) b := by
      dsimp only [C_conv]; simpa only [hsemi, pow_one] using hthm2
    rw [abs_mul, abs_inv, inv_mul_le_iff₀ (abs_pos.mpr hbi₀)]
    calc |f (unitBoxZero d) -
          grePosteriorMean b ke (fun j ↦ h • x j) (fun i ↦ f (scaledUnitBoxDesign hx hh i)) 0|
        ≤ C_conv * h * Shepard.supNormOn (scaledBox d h) b := hthm2'
      _ ≤ C_conv * h * (B_poly * |b (h • x i₀)|) :=
          mul_le_mul_of_nonneg_left hb_sup (mul_nonneg hC_conv_nn hh.1.le)
      _ = |b (h • x i₀)| * (C_conv * B_poly * h) := by ring
  have he_node_tend : Tendsto (fun h : ℝ ↦ e (clampedUnitBoxDesign hx h i₀))
      (𝓝[>] (0 : ℝ)) (𝓝 c₀) := by
    have hc := (he_cont.comp (continuous_clampedUnitBoxDesign hx i₀)).tendsto 0
    simp only [Function.comp_apply, clampedUnitBoxDesign_zero, he₀] at hc
    exact hc.mono_left nhdsWithin_le_nhds
  have heh_tend : Tendsto (fun h : ℝ ↦ eh h (clampedUnitBoxDesign hx h i₀))
      (𝓝[>] (0 : ℝ)) (𝓝 c₀) := by
    have hsum_tend : Tendsto (fun h : ℝ ↦ e (clampedUnitBoxDesign hx h i₀) + rem h)
        (𝓝[>] (0 : ℝ)) (𝓝 c₀) := by simpa using he_node_tend.add hrem_tend
    refine hsum_tend.congr' ?_
    filter_upwards [Ioc_mem_nhdsGT zero_lt_one, hpoly_ev] with h hh ⟨hbi₀, _⟩
    exact (heh_eq hh hbi₀).symm
  let diag : ℝ → ℝ := fun h ↦
    keSub (clampedUnitBoxDesign hx h i₀) (clampedUnitBoxDesign hx h i₀)
  have hdiag_tend : Tendsto diag (𝓝[>] (0 : ℝ)) (𝓝 (ke 0 0)) := by
    have hc := (hkeSub_cont.comp ((continuous_clampedUnitBoxDesign hx i₀).prodMk
      (continuous_clampedUnitBoxDesign hx i₀))).tendsto 0
    simp only [Function.comp_apply, Function.uncurry_apply_pair, keSub, clampedUnitBoxDesign_zero,
      coe_unitBoxZero] at hc
    exact hc.mono_left nhdsWithin_le_nhds
  let L : ℝ → ℝ := fun h ↦ |eh h (clampedUnitBoxDesign hx h i₀)| / √(diag h)
  have hL_tend : Tendsto L (𝓝[>] (0 : ℝ)) (𝓝 (|c₀| / √(ke 0 0))) :=
    heh_tend.abs.div (Real.continuous_sqrt.continuousAt.tendsto.comp hdiag_tend)
      (Real.sqrt_pos.mpr hke0_pos).ne'
  have hL_lim_pos : 0 < |c₀| / √(ke 0 0) := div_pos hc₀_pos (Real.sqrt_pos.mpr hke0_pos)
  let U : ℝ → ℝ := fun h ↦ √(Fintype.card ι : ℝ) * ‖g‖ / L h
  have hU_tend : Tendsto U (𝓝[>] (0 : ℝ)) (𝓝 B_lim) :=
    (tendsto_const_nhds.div hL_tend hL_lim_pos.ne').trans_eq (by
      congr 1; dsimp [B_lim]; rw [hsemi, Real.sqrt_mul hcard_pos.le, div_div_eq_mul_div]; ring)
  refine ⟨hke0_pos, hBlim_pos, U, hU_tend, ?_⟩
  filter_upwards [Ioc_mem_nhdsGT zero_lt_one, hdiag_tend.eventually (Ioi_mem_nhds hke0_pos),
    hL_tend.eventually (Ioi_mem_nhds hL_lim_pos)] with h hh hdiag_pos hL_pos
  refine ⟨hh, ?_⟩
  have hL_le : L h ≤ ‖gh h‖ := by
    rw [← T.symm.norm_map (gh h)]
    exact div_sqrt_diag_le_norm_kolmogorovSpace hke (eh h) hdiag_pos
  have hgh_pos : 0 < ‖gh h‖ := lt_of_lt_of_le hL_pos hL_le
  have hG : scaledErrorGram bSub keSub (scaledUnitBoxDesign hx hh) =
      scaledErrorGram b ke (fun j ↦ h • x j) := by
    ext i j; simp [scaledErrorGram_apply, scaledErrorKernel_def, bSub, keSub]
  have hKbSub : (scaledErrorGram bSub keSub (scaledUnitBoxDesign hx hh)).PosDef :=
    hG.symm ▸ hKb h hh
  have hσ_sub : greSigmaSq bSub keSub (scaledUnitBoxDesign hx hh)
      (fun i ↦ f (scaledUnitBoxDesign hx hh i)) =
      greSigmaSq b ke (fun j ↦ h • x j) (fun j ↦ f (scaledUnitBoxDesign hx hh j)) := by
    rw [greSigmaSq_eq_ordinaryKrigingVarMLE, greSigmaSq_eq_ordinaryKrigingVarMLE, hG]
  have hm_sub : grePosteriorMean bSub keSub (scaledUnitBoxDesign hx hh)
      (fun i ↦ f (scaledUnitBoxDesign hx hh i)) (unitBoxZero d) =
      grePosteriorMean b ke (fun j ↦ h • x j) (fun j ↦ f (scaledUnitBoxDesign hx hh j)) 0 := by
    rw [grePosteriorMean_zero_eq_ordinaryKrigingMean _ _ _ _ hbX₀,
      grePosteriorMean_zero_eq_ordinaryKrigingMean _ _ _ _ hb₀, hG]
  have hcov_sub : grePosteriorCov bSub keSub (scaledUnitBoxDesign hx hh)
      (fun i ↦ f (scaledUnitBoxDesign hx hh i)) (unitBoxZero d) (unitBoxZero d) =
      grePosteriorCov b ke (fun j ↦ h • x j) (fun j ↦ f (scaledUnitBoxDesign hx hh j)) 0 0 := by
    rw [grePosteriorCov_zero_eq _ _ _ _ hbX₀, grePosteriorCov_zero_eq _ _ _ _ hb₀, hσ_sub, hG]
  have hσ_eq := greSigmaSq_eq_norm_kernelInterpolant_sq hkb.KolmogorovSpace hkb.rkhs_kernel_one
    hKbSub (fun i ↦ f (scaledUnitBoxDesign hx hh i)) hbX₀
  rw [hσ_sub, hm_sub] at hσ_eq
  have hcd_eq : clampedUnitBoxDesign hx h = scaledUnitBoxDesign hx hh :=
    funext fun i ↦ clampedUnitBoxDesign_eq_scaledUnitBoxDesign hx hh i
  have hgh_interp : gh h = RKHS.kernelInterpolant hkb.KolmogorovSpace (scaledUnitBoxDesign hx hh)
      (fun i ↦ f (scaledUnitBoxDesign hx hh i) -
        grePosteriorMean b ke (fun j ↦ h • x j) (fun j ↦ f (scaledUnitBoxDesign hx hh j)) 0) := by
    dsimp [gh, yh]; rw [hcd_eq]
  rw [← hgh_interp] at hσ_eq
  have hσ_pos : 0 < greSigmaSq b ke (fun i ↦ h • x i)
      (fun i ↦ f (scaledUnitBoxDesign hx hh i)) := by
    rw [← hσ_eq]; exact mul_pos (one_div_pos.mpr hcard_pos) (sq_pos_of_pos hgh_pos)
  obtain ⟨hcov_pos, hrel_le⟩ := abs_sub_grePosteriorMean_div_sqrt_cov_le hkb.KolmogorovSpace
    hkb.rkhs_kernel_one hKbSub hbX₀ (f (unitBoxZero d)) g hfg (hσ_sub.symm ▸ hσ_pos)
  dsimp only [bSub, keSub] at hσ_sub hm_sub hcov_sub
  rw [hcov_sub] at hcov_pos
  rw [hm_sub, hcov_sub, hσ_sub] at hrel_le
  refine ⟨hσ_pos, hcov_pos, ?_⟩
  rw [greStandardizedError_eq_of_mem_Ioc b ke hx f hh]
  have hsqrt_σ : √(greSigmaSq b ke (fun i ↦ h • x i) (fun i ↦ f (scaledUnitBoxDesign hx hh i))) =
      ‖gh h‖ / √(Fintype.card ι : ℝ) := by
    rw [← hσ_eq, one_div, inv_mul_eq_div, Real.sqrt_div (sq_nonneg _), Real.sqrt_sq hgh_pos.le]
  refine hrel_le.trans ?_; rw [hsqrt_σ, div_div_eq_mul_div, mul_comm ‖g‖]
  exact div_le_div_of_nonneg_left (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg g)) hL_pos hL_le

/-- Eventual positive posterior variance and explicit asymptotic standardized-error upper bound:
under $s \ge 1$, the Madych–Nelson box fill-distance threshold, and a sharp error bound
$b(\mathbf{z})^{-1}(f(\mathbf{z}) - f(\mathbf{0})) \to c_0 \ne 0$, the conditional variance
$k_n^h[f](\mathbf{0}, \mathbf{0})$ is eventually positive as $h \to 0^+$ and `greStandardizedError`
is eventually bounded by
$(1 + \varepsilon) \sqrt{n k_e(\mathbf{0}, \mathbf{0})} |f|_{\mathcal{H}_k(\mathcal{X})} / |c_0|$.
-/
theorem gre_not_asymptotically_overconfident_eventually (hs : 1 ≤ s) (hx : Set.range x ⊆ unitBox d)
    (hb : b ∈ RadialBasis.euclideanPolySubspace d r) (hb₀ : b 0 = 0)
    (hke : Matrix.PosSemidef (fun z w : ↥(unitBox d) ↦ ke z.1 w.1))
    (hke_smooth : ContDiffOn ℝ ((2 * s : ℕ) : WithTop ℕ∞)
      (Function.uncurry ke) (unitBox d ×ˢ unitBox d))
    (hKb : ∀ h ∈ Set.Ioc (0 : ℝ) 1, (scaledErrorGram b ke (fun i ↦ h • x i)).PosDef)
    (hrho : Metric.boxFillDistance (Set.range x) (unitBox d) ≤
      1 / ((RadialBasis.madychGamma d : ℝ) * ((r + 2 * s : ℕ) : ℝ)))
    {f : ↥(unitBox d) → ℝ}
    (hf :
      let hkb := posSemidef_scaledErrorKernel (fun z : ↥(unitBox d) ↦ b z.1) hke
      let : RKHS ℝ hkb.KolmogorovSpace ↥(unitBox d) ℝ := hkb.rkhs
      f ∈ naInformedSpace hkb.KolmogorovSpace)
    {c₀ : ℝ} (hc₀ : c₀ ≠ 0)
    (hsharp : Tendsto (fun z : ↥(unitBox d) ↦ (b z.1)⁻¹ * (f z - f (unitBoxZero d)))
      (𝓝[{z : ↥(unitBox d) | b z.1 ≠ 0}] (unitBoxZero d)) (𝓝 c₀)) :
    let hkb := posSemidef_scaledErrorKernel (fun z : ↥(unitBox d) ↦ b z.1) hke
    let : RKHS ℝ hkb.KolmogorovSpace ↥(unitBox d) ℝ := hkb.rkhs
    let B_lim : ℝ :=
      √((Fintype.card ι : ℝ) * ke 0 0) * naInformedSeminorm hkb.KolmogorovSpace (unitBoxZero d) f /
        |c₀|
    0 < ke 0 0 ∧ 0 < B_lim ∧
      (∀ {ε : ℝ}, 0 < ε → ∀ᶠ h in 𝓝[>] (0 : ℝ),
        ∃ hh : h ∈ Set.Ioc (0 : ℝ) 1,
          0 < greSigmaSq b ke (fun i ↦ h • x i) (fun i ↦ f (scaledUnitBoxDesign hx hh i)) ∧
          0 < grePosteriorCov b ke (fun i ↦ h • x i)
            (fun i ↦ f (scaledUnitBoxDesign hx hh i)) 0 0 ∧
          greStandardizedError b ke hx f h ≤ (1 + ε) * B_lim) ∧
      (∀ᶠ h in 𝓝[>] (0 : ℝ),
        ∃ hh : h ∈ Set.Ioc (0 : ℝ) 1,
          0 < grePosteriorCov b ke (fun i ↦ h • x i)
            (fun i ↦ f (scaledUnitBoxDesign hx hh i)) 0 0 ∧
          greStandardizedError b ke hx f h ≤ 2 * B_lim) := by
  intro hkb _ B_lim
  have hγ_pos : 0 < (RadialBasis.madychGamma d : ℝ) :=
    Nat.cast_pos.mpr (RadialBasis.madychGamma_pos d)
  have hrho₂ : Metric.boxFillDistance (Set.range x) (unitBox d) ≤
      1 / ((RadialBasis.madychGamma d : ℝ) * ((r + 2 * 1 : ℕ) : ℝ)) :=
    hrho.trans <| one_div_le_one_div_of_le
      (mul_pos hγ_pos (by exact_mod_cast (by omega : 0 < r + 2 * 1)))
      (mul_le_mul_of_nonneg_left (by exact_mod_cast (by omega : r + 2 * 1 ≤ r + 2 * s)) hγ_pos.le)
  obtain ⟨hke0_pos, hBlim_pos, U, hU_tend, hev⟩ := gre_not_overconfident_core_one hx hb hb₀ hke
    (hke_smooth.of_le (by exact_mod_cast (by omega : 2 * 1 ≤ 2 * s))) hKb hrho₂ hf hc₀ hsharp
  have h_eps {ε : ℝ} (hε : 0 < ε) : ∀ᶠ h in 𝓝[>] (0 : ℝ),
      ∃ hh : h ∈ Set.Ioc (0 : ℝ) 1,
        0 < greSigmaSq b ke (fun i ↦ h • x i) (fun i ↦ f (scaledUnitBoxDesign hx hh i)) ∧
        0 < grePosteriorCov b ke (fun i ↦ h • x i)
          (fun i ↦ f (scaledUnitBoxDesign hx hh i)) 0 0 ∧
        greStandardizedError b ke hx f h ≤ (1 + ε) * B_lim := by
    filter_upwards [hev, hU_tend.eventually (Iio_mem_nhds (by nlinarith : B_lim < (1 + ε) * B_lim))]
      with h ⟨hh, hσ, hcov, hle⟩ hU_lt
    exact ⟨hh, hσ, hcov, hle.trans hU_lt.le⟩
  refine ⟨hke0_pos, hBlim_pos, fun hε ↦ h_eps hε, ?_⟩
  filter_upwards [h_eps zero_lt_one] with h ⟨hh, _, hcov, hle⟩; exact ⟨hh, hcov, by linarith⟩

/-- Asymptotic over-confidence prevention (`limsup` formulation): under $C^{2s}$ smoothness with
$s \ge 1$, the Madych–Nelson box fill-distance threshold, and a sharp error bound
$b(\mathbf{z})^{-1}(f(\mathbf{z}) - f(\mathbf{0})) \to c_0 \ne 0$, `greStandardizedError` is
bounded above and below on $\mathcal{N}_{>0}(0)$ with `limsup` at most
$\sqrt{n k_e(\mathbf{0}, \mathbf{0})}\, |f|_{\mathcal{H}_k(\mathcal{X})} / |c_0|$. -/
theorem gre_not_asymptotically_overconfident_limsup (hs : 1 ≤ s) (hx : Set.range x ⊆ unitBox d)
    (hb : b ∈ RadialBasis.euclideanPolySubspace d r) (hb₀ : b 0 = 0)
    (hke : Matrix.PosSemidef (fun z w : ↥(unitBox d) ↦ ke z.1 w.1))
    (hke_smooth : ContDiffOn ℝ ((2 * s : ℕ) : WithTop ℕ∞)
      (Function.uncurry ke) (unitBox d ×ˢ unitBox d))
    (hKb : ∀ h ∈ Set.Ioc (0 : ℝ) 1, (scaledErrorGram b ke (fun i ↦ h • x i)).PosDef)
    (hrho : Metric.boxFillDistance (Set.range x) (unitBox d) ≤
      1 / ((RadialBasis.madychGamma d : ℝ) * ((r + 2 * s : ℕ) : ℝ)))
    {f : ↥(unitBox d) → ℝ}
    (hf :
      let hkb := posSemidef_scaledErrorKernel (fun z : ↥(unitBox d) ↦ b z.1) hke
      let : RKHS ℝ hkb.KolmogorovSpace ↥(unitBox d) ℝ := hkb.rkhs
      f ∈ naInformedSpace hkb.KolmogorovSpace)
    {c₀ : ℝ} (hc₀ : c₀ ≠ 0)
    (hsharp : Tendsto (fun z : ↥(unitBox d) ↦ (b z.1)⁻¹ * (f z - f (unitBoxZero d)))
      (𝓝[{z : ↥(unitBox d) | b z.1 ≠ 0}] (unitBoxZero d)) (𝓝 c₀)) :
    let hkb := posSemidef_scaledErrorKernel (fun z : ↥(unitBox d) ↦ b z.1) hke
    let : RKHS ℝ hkb.KolmogorovSpace ↥(unitBox d) ℝ := hkb.rkhs
    let ratio := greStandardizedError b ke hx f
    Filter.IsBoundedUnder (· ≤ ·) (𝓝[>] (0 : ℝ)) ratio ∧
      Filter.IsBoundedUnder (· ≥ ·) (𝓝[>] (0 : ℝ)) ratio ∧
      Filter.limsup ratio (𝓝[>] (0 : ℝ)) ≤
        √((Fintype.card ι : ℝ) * ke 0 0) *
          naInformedSeminorm hkb.KolmogorovSpace (unitBoxZero d) f / |c₀| := by
  intro hkb _ ratio
  set B_lim : ℝ := √((Fintype.card ι : ℝ) * ke 0 0) *
    naInformedSeminorm hkb.KolmogorovSpace (unitBoxZero d) f / |c₀|
  obtain ⟨-, hBlim_pos, h_eps, h_two⟩ := gre_not_asymptotically_overconfident_eventually hs hx hb
    hb₀ hke hke_smooth hKb hrho hf hc₀ hsharp
  have hne : (𝓝[>] (0 : ℝ)).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.mp (by rw [closure_Ioi]; exact Set.mem_Ici.mpr le_rfl)
  refine ⟨Filter.isBoundedUnder_of_eventually_le (h_two.mono fun _ ⟨_, _, hle⟩ ↦ hle),
    Filter.isBoundedUnder_of_eventually_ge
      (Eventually.of_forall fun h ↦ greStandardizedError_nonneg b ke hx f h),
    le_of_forall_pos_le_add fun δ hδ ↦ ?_⟩
  rw [Filter.limsup_eq]; refine csInf_le ⟨0, fun a ha ↦ ?_⟩ ?_
  · obtain ⟨h, hh⟩ := (Set.mem_ofPred_eq.mp ha).exists
    exact (greStandardizedError_nonneg b ke hx f h).trans hh
  · filter_upwards [h_eps (div_pos hδ hBlim_pos)] with h ⟨_, _, _, hle⟩
    exact hle.trans_eq (by rw [add_mul, one_mul, div_mul_cancel₀ _ hBlim_pos.ne'])

/-- Asymptotic over-confidence prevention for error bounds non-vanishing off the origin: when
$b(\mathbf{z}) \ne 0$ for all $\mathbf{z} \in \mathcal{X} \setminus \{\mathbf{0}\}$, the sharp
error hypothesis is taken over punctured neighborhoods $\mathcal{N}_{\ne}(\mathbf{0})$. -/
theorem gre_not_asymptotically_overconfident_of_ne_zero (hs : 1 ≤ s) (hx : Set.range x ⊆ unitBox d)
    (hb : b ∈ RadialBasis.euclideanPolySubspace d r) (hb₀ : b 0 = 0)
    (hb_off : ∀ z ∈ unitBox d, z ≠ 0 → b z ≠ 0)
    (hke : Matrix.PosSemidef (fun z w : ↥(unitBox d) ↦ ke z.1 w.1))
    (hke_smooth : ContDiffOn ℝ ((2 * s : ℕ) : WithTop ℕ∞)
      (Function.uncurry ke) (unitBox d ×ˢ unitBox d))
    (hKb : ∀ h ∈ Set.Ioc (0 : ℝ) 1, (scaledErrorGram b ke (fun i ↦ h • x i)).PosDef)
    (hrho : Metric.boxFillDistance (Set.range x) (unitBox d) ≤
      1 / ((RadialBasis.madychGamma d : ℝ) * ((r + 2 * s : ℕ) : ℝ)))
    {f : ↥(unitBox d) → ℝ}
    (hf :
      let hkb := posSemidef_scaledErrorKernel (fun z : ↥(unitBox d) ↦ b z.1) hke
      let : RKHS ℝ hkb.KolmogorovSpace ↥(unitBox d) ℝ := hkb.rkhs
      f ∈ naInformedSpace hkb.KolmogorovSpace)
    {c₀ : ℝ} (hc₀ : c₀ ≠ 0)
    (hsharp : Tendsto (fun z : ↥(unitBox d) ↦ (b z.1)⁻¹ * (f z - f (unitBoxZero d)))
      (𝓝[≠] (unitBoxZero d)) (𝓝 c₀)) :
    let hkb := posSemidef_scaledErrorKernel (fun z : ↥(unitBox d) ↦ b z.1) hke
    let : RKHS ℝ hkb.KolmogorovSpace ↥(unitBox d) ℝ := hkb.rkhs
    let ratio := greStandardizedError b ke hx f
    let B_lim : ℝ :=
      √((Fintype.card ι : ℝ) * ke 0 0) * naInformedSeminorm hkb.KolmogorovSpace (unitBoxZero d) f /
        |c₀|
    (∀ᶠ h in 𝓝[>] (0 : ℝ),
      ∃ hh : h ∈ Set.Ioc (0 : ℝ) 1,
        0 < grePosteriorCov b ke (fun i ↦ h • x i)
          (fun i ↦ f (scaledUnitBoxDesign hx hh i)) 0 0 ∧
        ratio h ≤ 2 * B_lim) ∧
      Filter.IsBoundedUnder (· ≤ ·) (𝓝[>] (0 : ℝ)) ratio ∧
      Filter.IsBoundedUnder (· ≥ ·) (𝓝[>] (0 : ℝ)) ratio ∧
      Filter.limsup ratio (𝓝[>] (0 : ℝ)) ≤ B_lim := by
  intro hkb _ ratio B_lim
  have hset : {z : ↥(unitBox d) | b z.1 ≠ 0} = {unitBoxZero d}ᶜ := by
    ext z; simp only [Set.mem_ofPred_eq, Set.mem_compl_singleton_iff]
    exact ⟨fun hbz h0 ↦ hbz (by rw [h0, coe_unitBoxZero, hb₀]),
      fun hz ↦ hb_off z.1 z.2 fun h0 ↦ hz (Subtype.ext (by rwa [coe_unitBoxZero]))⟩
  have hsharp' : Tendsto (fun z : ↥(unitBox d) ↦ (b z.1)⁻¹ * (f z - f (unitBoxZero d)))
      (𝓝[{z : ↥(unitBox d) | b z.1 ≠ 0}] (unitBoxZero d)) (𝓝 c₀) := by rwa [hset]
  exact ⟨(gre_not_asymptotically_overconfident_eventually hs hx hb hb₀ hke hke_smooth hKb hrho hf
      hc₀ hsharp').2.2.2,
    gre_not_asymptotically_overconfident_limsup hs hx hb hb₀ hke hke_smooth hKb hrho hf hc₀
      hsharp'⟩

/-- Asymptotic over-confidence prevention under $C^\infty$ smoothness and the spectral box
fill-distance threshold of `gre_higherOrder_convergence_spectral`. -/
theorem gre_not_asymptotically_overconfident_spectral (hx : Set.range x ⊆ unitBox d)
    (hb : b ∈ RadialBasis.euclideanPolySubspace d r) (hb₀ : b 0 = 0)
    (hke : Matrix.PosSemidef (fun z w : ↥(unitBox d) ↦ ke z.1 w.1))
    (hke_smooth : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry ke) (unitBox d ×ˢ unitBox d))
    (hKb : ∀ h ∈ Set.Ioc (0 : ℝ) 1, (scaledErrorGram b ke (fun i ↦ h • x i)).PosDef)
    (hrho : Metric.boxFillDistance (Set.range x) (unitBox d) ≤
      min (1 / (2 * (RadialBasis.madychGamma d : ℝ) * ((r : ℝ) + 1)))
        (1 / (2 * Real.sqrt d * (RadialBasis.madychGamma d : ℝ) *
          Real.exp (4 * (d : ℝ) * (RadialBasis.madychGamma d : ℝ) + 1))))
    {f : ↥(unitBox d) → ℝ}
    (hf :
      let hkb := posSemidef_scaledErrorKernel (fun z : ↥(unitBox d) ↦ b z.1) hke
      let : RKHS ℝ hkb.KolmogorovSpace ↥(unitBox d) ℝ := hkb.rkhs
      f ∈ naInformedSpace hkb.KolmogorovSpace)
    {c₀ : ℝ} (hc₀ : c₀ ≠ 0)
    (hsharp : Tendsto (fun z : ↥(unitBox d) ↦ (b z.1)⁻¹ * (f z - f (unitBoxZero d)))
      (𝓝[{z : ↥(unitBox d) | b z.1 ≠ 0}] (unitBoxZero d)) (𝓝 c₀)) :
    let hkb := posSemidef_scaledErrorKernel (fun z : ↥(unitBox d) ↦ b z.1) hke
    let : RKHS ℝ hkb.KolmogorovSpace ↥(unitBox d) ℝ := hkb.rkhs
    let ratio := greStandardizedError b ke hx f
    Filter.IsBoundedUnder (· ≤ ·) (𝓝[>] (0 : ℝ)) ratio ∧
      Filter.IsBoundedUnder (· ≥ ·) (𝓝[>] (0 : ℝ)) ratio ∧
      Filter.limsup ratio (𝓝[>] (0 : ℝ)) ≤
        √((Fintype.card ι : ℝ) * ke 0 0) *
          naInformedSeminorm hkb.KolmogorovSpace (unitBoxZero d) f / |c₀| := by
  have hγ_pos : 0 < (RadialBasis.madychGamma d : ℝ) :=
    Nat.cast_pos.mpr (RadialBasis.madychGamma_pos d)
  have hrho₁ : Metric.boxFillDistance (Set.range x) (unitBox d) ≤
      1 / ((RadialBasis.madychGamma d : ℝ) * ((r + 2 * 1 : ℕ) : ℝ)) :=
    (hrho.trans (min_le_left _ _)).trans <| one_div_le_one_div_of_le
      (mul_pos hγ_pos (by exact_mod_cast (by omega : 0 < r + 2 * 1)))
      (by push_cast; nlinarith [hγ_pos.le])
  exact gre_not_asymptotically_overconfident_limsup (s := 1) le_rfl hx hb hb₀ hke
    (hke_smooth.of_le (WithTop.coe_le_coe.mpr le_top)) hKb hrho₁ hf hc₀ hsharp
end
end AsymptoticOverConfidence

/-! ### 4. Concrete Intended-Domain Non-Vacuity Witness on `unitBox 1` -/
section OverConfidenceWitness
private lemma exists_witness_rkhs_fun {b : Vec 1 → ℝ} {ke : Vec 1 → Vec 1 → ℝ}
    (hb_mem : b ∈ RadialBasis.euclideanPolySubspace 1 2) (hb₀ : b 0 = 0)
    (hb_off : ∀ z ∈ unitBox 1, z ≠ 0 → b z ≠ 0)
    (hb_ex : ∃ z ∈ unitBox 1, b z ≠ 0)
    (hke : Matrix.PosSemidef (fun u v : ↥(unitBox 1) ↦ ke u.1 v.1))
    (hke_smooth : ContDiffOn ℝ ((2 * 1 : ℕ) : WithTop ℕ∞)
      (Function.uncurry ke) (unitBox 1 ×ˢ unitBox 1))
    (hke00 : ke 0 0 = 1) :
    let hkb := posSemidef_scaledErrorKernel (fun u : ↥(unitBox 1) ↦ b u.1) hke
    let : RKHS ℝ hkb.KolmogorovSpace ↥(unitBox 1) ℝ := hkb.rkhs
    ∃ f : ↥(unitBox 1) → ℝ,
      f ∈ naInformedSpace hkb.KolmogorovSpace ∧
      f (unitBoxZero 1) = 10 ∧
      naInformedSeminorm hkb.KolmogorovSpace (unitBoxZero 1) f = 1 ∧
      Tendsto (fun z : ↥(unitBox 1) ↦ (b z.1)⁻¹ * (f z - f (unitBoxZero 1)))
        (𝓝[≠] (unitBoxZero 1)) (𝓝 (1 : ℝ)) := by
  intro hkb _
  let : RKHS ℝ hke.KolmogorovSpace ↥(unitBox 1) ℝ := hke.rkhs
  have hkeSub_cont : Continuous (Function.uncurry fun u v : ↥(unitBox 1) ↦ ke u.1 v.1) :=
    hke_smooth.continuousOn.comp_continuous (continuous_subtype_val.prodMap continuous_subtype_val)
      fun p ↦ ⟨p.1.2, p.2.2⟩
  have hb_dense : Dense {u : ↥(unitBox 1) | b u.1 ≠ 0} :=
    dense_unitBox_ne_zero_of_exists_mem hb_mem hb_ex
  let e₀ : hke.KolmogorovSpace := hke.kolmogorovFeature (unitBoxZero 1)
  let f : ↥(unitBox 1) → ℝ := fun u ↦ 10 + b u.1 * e₀ u
  have he₀_norm : ‖e₀‖ = 1 := by
    have hsq : ‖e₀‖ ^ 2 = 1 := by
      rw [hke.norm_kolmogorovFeature_sq, coe_unitBoxZero, hke00]; simp
    rw [← Real.sqrt_sq (norm_nonneg e₀), hsq, Real.sqrt_one]
  have hbX₀ : (fun u : ↥(unitBox 1) ↦ b u.1) (unitBoxZero 1) = 0 := by
    dsimp only; rw [coe_unitBoxZero, hb₀]
  obtain ⟨hf_mem, hf_semi⟩ := naInformedSeminorm_scaledError hke hkeSub_cont hb_dense hbX₀ 10 e₀
  rw [he₀_norm] at hf_semi
  have hf_zero : f (unitBoxZero 1) = 10 := by
    dsimp only [f]; rw [coe_unitBoxZero, hb₀, zero_mul, add_zero]
  have he₀_cont : Continuous (fun z : ↥(unitBox 1) ↦ e₀ z) := by
    simpa only [hke.rkhs_apply] using (hke.continuous_kolmogorovFeature hkeSub_cont).inner
      continuous_const
  have he₀_zero : e₀ (unitBoxZero 1) = 1 := by
    rw [hke.rkhs_apply, hke.inner_kolmogorovFeature, coe_unitBoxZero]; exact hke00
  have hsharp : Tendsto (fun z : ↥(unitBox 1) ↦ (b z.1)⁻¹ * (f z - f (unitBoxZero 1)))
      (𝓝[≠] (unitBoxZero 1)) (𝓝 (1 : ℝ)) := by
    refine ((he₀_zero ▸ he₀_cont.continuousAt.tendsto).mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z (hz : z ≠ unitBoxZero 1)
    have hbz : b z.1 ≠ 0 := hb_off z.1 z.2 fun h0 ↦ hz (Subtype.ext (by rwa [coe_unitBoxZero]))
    symm
    change (b z.1)⁻¹ * ((10 + b z.1 * e₀ z) - f (unitBoxZero 1)) = e₀ z
    rw [hf_zero, add_sub_cancel_left, inv_mul_cancel_left₀ hbz]
  exact ⟨f, hf_mem, hf_zero, hf_semi, hsharp⟩

/-- Concrete intended-domain non-vacuity witness on $[0, 1]$ with $s = 1$, $r = 2$, $b(z) = z_0^2$,
`paperGaussianKernel 1`, an $8$-point uniform grid $x_i = (i + 1) / 8$, and a concrete
$f \in \mathcal{H}_k([0, 1])$ exhibiting sharp quadratic error $c_0 = 1 \ne 0$ and
$\limsup_{h \to 0^+} \text{greStandardizedError}(h) \le \sqrt{8}$. -/
theorem exists_gre_not_overconfident_witness :
    ∃ (b : EuclideanSpace ℝ (Fin 1) → ℝ)
      (ke : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℝ)
      (x : Fin 8 → EuclideanSpace ℝ (Fin 1))
      (hx : Set.range x ⊆ unitBox 1)
      (hke : Matrix.PosSemidef (fun u v : ↥(unitBox 1) ↦ ke u.1 v.1))
      (f : ↥(unitBox 1) → ℝ) (c₀ : ℝ),
      let hkb := posSemidef_scaledErrorKernel (fun u : ↥(unitBox 1) ↦ b u.1) hke
      let : RKHS ℝ hkb.KolmogorovSpace ↥(unitBox 1) ℝ := hkb.rkhs
      b = (fun z ↦ (z 0) ^ 2) ∧
      ke = paperGaussianKernel 1 ∧
      x = (fun i ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ ((i.1 : ℝ) + 1) / 8)) ∧
      b ∈ RadialBasis.euclideanPolySubspace 1 2 ∧ b 0 = 0 ∧
      (∀ z ∈ unitBox 1, z ≠ 0 → b z ≠ 0) ∧
      ContDiffOn ℝ ((2 * 1 : ℕ) : WithTop ℕ∞) (Function.uncurry ke) (unitBox 1 ×ˢ unitBox 1) ∧
      (∀ h ∈ Set.Ioc (0 : ℝ) 1, (scaledErrorGram b ke (fun i ↦ h • x i)).PosDef) ∧
      Metric.boxFillDistance (Set.range x) (unitBox 1) ≤
        1 / ((RadialBasis.madychGamma 1 : ℝ) * ((2 + 2 * 1 : ℕ) : ℝ)) ∧
      f ∈ naInformedSpace hkb.KolmogorovSpace ∧ f (unitBoxZero 1) = 10 ∧
      naInformedSeminorm hkb.KolmogorovSpace (unitBoxZero 1) f = 1 ∧
      c₀ ≠ 0 ∧
      Tendsto (fun z : ↥(unitBox 1) ↦ (b z.1)⁻¹ * (f z - f (unitBoxZero 1)))
        (𝓝[≠] (unitBoxZero 1)) (𝓝 c₀) ∧
      Filter.IsBoundedUnder (· ≤ ·) (𝓝[>] (0 : ℝ)) (greStandardizedError b ke hx f) ∧
      Filter.IsBoundedUnder (· ≥ ·) (𝓝[>] (0 : ℝ)) (greStandardizedError b ke hx f) ∧
      Filter.limsup (greStandardizedError b ke hx f) (𝓝[>] (0 : ℝ)) ≤ √8 := by
  let b : Vec 1 → ℝ := fun z ↦ (z 0) ^ 2
  let ke : Vec 1 → Vec 1 → ℝ := paperGaussianKernel 1
  let x : Fin 8 → Vec 1 := fun i ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ ((i.1 : ℝ) + 1) / 8)
  have hke : Matrix.PosSemidef (fun u v : ↥(unitBox 1) ↦ ke u.1 v.1) :=
    ((isStrictlyPosDefKernel_paperGaussianKernel (d := 1)
      fun _ ↦ zero_lt_one).posSemidef).submatrix Subtype.val
  let hkb := posSemidef_scaledErrorKernel (fun u : ↥(unitBox 1) ↦ b u.1) hke
  let : RKHS ℝ hkb.KolmogorovSpace ↥(unitBox 1) ℝ := hkb.rkhs
  have hx : Set.range x ⊆ unitBox 1 := by
    rintro _ ⟨i, rfl⟩; refine mem_unitBox_iff.mpr fun _ ↦ ?_
    have hi : (i.1 : ℝ) ≤ 7 := by exact_mod_cast (by omega : i.1 ≤ 7)
    change 0 ≤ ((i.1 : ℝ) + 1) / 8 ∧ ((i.1 : ℝ) + 1) / 8 ≤ 1; constructor <;> linarith
  have hb_mem : b ∈ RadialBasis.euclideanPolySubspace 1 2 := by
    rw [show b = RadialBasis.euclideanMonomial 1 (fun _ ↦ 2) by
      ext z; simp [b, RadialBasis.euclideanMonomial_def]]
    exact RadialBasis.euclideanMonomial_mem_euclideanPolySubspace (by simp)
  have hb₀ : b 0 = 0 := by simp [b]
  have hrho : Metric.boxFillDistance (Set.range x) (unitBox 1) ≤
      1 / ((RadialBasis.madychGamma 1 : ℝ) * ((2 + 2 * 1 : ℕ) : ℝ)) := by
    rw [show 1 / ((RadialBasis.madychGamma 1 : ℝ) * ((2 + 2 * 1 : ℕ) : ℝ)) = 1 / 8 by
      rw [RadialBasis.madychGamma_one]; norm_num, Metric.boxFillDistance_def]
    refine Real.sSup_le ?_ (by norm_num); rintro ν ⟨hν, z, hz_sub, hdisj⟩; by_contra hgt
    push Not at hgt
    have hz0 : 0 ≤ z 0 := (mem_unitBox_iff.mp (hz_sub (Metric.self_mem_euclideanBox z hν)) 0).1
    let z_top : Vec 1 := WithLp.toLp 2 (fun _ : Fin 1 ↦ z 0 + ν)
    have hz_top_box : z_top ∈ Metric.euclideanBox z ν := fun j ↦ by
      rw [Fin.eq_zero j]; exact ⟨by linarith, le_rfl⟩
    have hz_top : z 0 + ν ≤ 1 := (mem_unitBox_iff.mp (hz_sub hz_top_box) 0).2
    let k : ℕ := Nat.floor (8 * z 0); have hk_le : (k : ℝ) ≤ 8 * z 0 := Nat.floor_le (by positivity)
    have hk_lt1 : 8 * z 0 < (k : ℝ) + 1 := Nat.lt_floor_add_one _
    have hk8 : k < 8 := by
      exact_mod_cast (hk_le.trans_lt (by linarith : 8 * z 0 < 7)).trans (by norm_num : (7 : ℝ) < 8)
    exact Set.disjoint_left.mp hdisj ⟨⟨k, hk8⟩, rfl⟩ fun j ↦ by
      rw [Fin.eq_zero j]; change z 0 ≤ ((k : ℝ) + 1) / 8 ∧ ((k : ℝ) + 1) / 8 ≤ z 0 + ν
      exact ⟨by linarith, by linarith⟩
  have hb_off (z : Vec 1) (_ : z ∈ unitBox 1) (hz : z ≠ 0) : b z ≠ 0 :=
    pow_ne_zero 2 fun hz0 ↦ hz (by ext j; rw [Fin.eq_zero j]; exact hz0)
  have hke_smooth : ContDiffOn ℝ ((2 * 1 : ℕ) : WithTop ℕ∞)
      (Function.uncurry ke) (unitBox 1 ×ˢ unitBox 1) :=
    (contDiff_uncurry_paperGaussianKernel (d := 1)
      (fun _ ↦ zero_lt_one) ((2 * 1 : ℕ) : WithTop ℕ∞)).contDiffOn
  have hKb (h : ℝ) (hh : h ∈ Set.Ioc (0 : ℝ) 1) :
      (scaledErrorGram b ke (fun i ↦ h • x i)).PosDef := by
    have hxh_inj : Function.Injective (fun i : Fin 8 ↦ h • x i) := fun i₁ i₂ heq ↦ by
      have h0 := congrArg (fun v : Vec 1 ↦ v 0) (smul_right_injective _ hh.1.ne' heq)
      change ((i₁.1 : ℝ) + 1) / 8 = ((i₂.1 : ℝ) + 1) / 8 at h0
      exact Fin.ext (Nat.cast_injective (by linarith : (i₁.1 : ℝ) = (i₂.1 : ℝ)))
    exact posDef_scaledErrorGram
      (isStrictlyPosDefKernel_paperGaussianKernel (d := 1) fun _ ↦ zero_lt_one) hxh_inj
      fun i ↦ pow_ne_zero 2 (mul_pos hh.1 (by positivity : (0 : ℝ) < ((i.1 : ℝ) + 1) / 8)).ne'
  have hke00 : ke 0 0 = 1 := by simp [ke, paperGaussianKernel_def]
  have hb_ex : ∃ z ∈ unitBox 1, b z ≠ 0 := ⟨x 0, hx ⟨0, rfl⟩,
    hb_off (x 0) (hx ⟨0, rfl⟩) fun h0 ↦ by
      have h00 := congrArg (fun v : Vec 1 ↦ v 0) h0; simp [x] at h00⟩
  obtain ⟨f, hf_mem, hf_zero, hf_semi, hsharp⟩ :=
    exists_witness_rkhs_fun hb_mem hb₀ hb_off hb_ex hke hke_smooth hke00
  obtain ⟨-, hbdd_le, hbdd_ge, hlimsup⟩ := gre_not_asymptotically_overconfident_of_ne_zero
    (s := 1) le_rfl hx hb_mem hb₀ hb_off hke hke_smooth hKb hrho hf_mem one_ne_zero hsharp
  have hBlim_eq :
      √((Fintype.card (Fin 8) : ℝ) * ke 0 0) *
        naInformedSeminorm hkb.KolmogorovSpace (unitBoxZero 1) f / |1| = √8 := by
    rw [Fintype.card_fin, hke00, hf_semi, abs_one]; norm_num
  exact ⟨b, ke, x, hx, hke, f, 1, rfl, rfl, rfl, hb_mem, hb₀, hb_off, hke_smooth, hKb, hrho,
    hf_mem, hf_zero, hf_semi, one_ne_zero, hsharp, hbdd_le, hbdd_ge, hlimsup.trans_eq hBlim_eq⟩
end OverConfidenceWitness

end Papers.arxiv_2401_07562
