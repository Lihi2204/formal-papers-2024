module

/- Source paper attribution (adapted work): R. Deb and A. K. Das, "On the solution set of
semi-infinite tensor complementarity problem", arXiv:2401.00189 (2023-12-30),
https://arxiv.org/abs/2401.00189. Copyright © 2023 R. Deb, A. K. Das.
Licensed under Creative Commons Attribution 4.0 International (CC BY 4.0):
https://creativecommons.org/licenses/by/4.0/ (legalcode:
https://creativecommons.org/licenses/by/4.0/legalcode). Provided without warranties (CC BY 4.0
Section 5 Disclaimer of Warranties). Adapted work: AI-generated Lean 4 formalization modified from
the original preprint. No endorsement by the authors or arXiv is implied. -/

public import Papers.arxiv_2401_00189.Defs

/-!
# Error Bounds, Semi-Infinite R₀-Tensors, and Level-Bounded Residuals

Global `ε`-error bounds under a `P`-tensor fiber, semi-infinite `R₀`-tensors, and the
level-boundedness characterization of the semi-infinite minimum residual for
`SITCP(q(ω), A(ω), Ω)` (Deb and Das, `arXiv:2401.00189`, Section 3).

## Main declarations

- **Global `ε`-error bound under a `P`-tensor fiber**:
  `Papers.arxiv_2401_00189.sitcp_epsErrorBound_of_isPTensor`,
  `Papers.arxiv_2401_00189.hasEpsErrorBound_sitcpZzhResidual_of_isPTensor`.
- **Semi-infinite `R₀`-tensors**:
  `Papers.arxiv_2401_00189.isSemiInfiniteR0Tensor_of_isR0Tensor`.
- **Level-boundedness characterization**:
  `Papers.arxiv_2401_00189.isLevelBounded_sitcpLevelResidual_iff_isSemiInfiniteR0Tensor`.

## Source correspondence

Anchored to `Semi-infinite_TCP.tex` (Section 3, lines 433–524):
- Theorem 3.4: `sitcp_epsErrorBound_of_isPTensor`,
  `hasEpsErrorBound_sitcpZzhResidual_of_isPTensor`.
- Theorem 3.5: `isSemiInfiniteR0Tensor_of_isR0Tensor`.
- Theorem 3.6: `isLevelBounded_sitcpLevelResidual_iff_isSemiInfiniteR0Tensor`.
-/

@[expose] public section

open Filter
open scoped Topology

namespace Papers.arxiv_2401_00189

/-! ### Global `ε`-error bound under a `P`-tensor fiber (Theorem 3.4) -/

section PErrorBound

variable {m : ℕ} {ι ΩType : Type*} [Fintype ι] [TopologicalSpace ΩType]
variable {q : ΩType → ι → ℝ} {A : ΩType → (Fin m → ι) → ℝ} {Ω : Set ΩType}

/-- If `sitcpSolutionSet q A Ω` is nonempty, `Ω` is compact with continuous `A` and `q`, and
`A ω₀` is a `P`-tensor at some `ω₀ ∈ Ω` with `y ∈ tcpSolutionSet (A ω₀) (q ω₀)`, then there
exist `c > 0` and `0 ≤ ε ≤ diam (toLp 2 '' tcpSolutionSet (A ω₀) (q ω₀))` such that
`infDist (toLp 2 x) (toLp 2 '' sitcpSolutionSet q A Ω) ≤ c * sitcpZzhResidual m q A Ω y x + ε`
for all `x : ι → ℝ`. -/
theorem sitcp_epsErrorBound_of_isPTensor {ω₀ : ΩType} {y : ι → ℝ} (hm : 2 ≤ m)
    (hcomp : IsCompact Ω) (hA : ContinuousOn A Ω) (hq : ContinuousOn q Ω)
    (hsne : (sitcpSolutionSet q A Ω).Nonempty) (hω₀ : ω₀ ∈ Ω)
    (hP : Complementarity.IsPTensor (A ω₀))
    (hy : y ∈ Complementarity.tcpSolutionSet (A ω₀) (q ω₀)) :
    ∃ c > 0, ∃ ε ≥ 0,
      ε ≤ Metric.diam (WithLp.toLp 2 '' Complementarity.tcpSolutionSet (A ω₀) (q ω₀)) ∧
      ∀ x : ι → ℝ,
        Metric.infDist (WithLp.toLp 2 x) (WithLp.toLp 2 '' sitcpSolutionSet q A Ω) ≤
          c * sitcpZzhResidual m q A Ω y x + ε := by
  have hne : Ω.Nonempty := ⟨ω₀, hω₀⟩
  let K : Set (EuclideanSpace ℝ ι) :=
    WithLp.toLp 2 '' Complementarity.tcpSolutionSet (A ω₀) (q ω₀)
  let S : Set (EuclideanSpace ℝ ι) := WithLp.toLp 2 '' sitcpSolutionSet q A Ω
  have hK_comp : IsCompact K :=
    (hP.isCompact_tcpSolutionSet hm (q ω₀)).image (PiLp.continuous_toLp 2 fun _ : ι ↦ ℝ)
  have hK_bdd : Bornology.IsBounded K := hK_comp.isBounded
  have hK_ne : K.Nonempty := ⟨WithLp.toLp 2 y, Set.mem_image_of_mem _ hy⟩
  have hS_ne : S.Nonempty := hsne.image (WithLp.toLp 2)
  have hS_sub : S ⊆ K := Set.image_mono fun z hz ↦ by
    rw [sitcpSolutionSet_eq_iInter hne] at hz
    exact Set.mem_iInter₂.mp hz ω₀ hω₀
  let ε : ℝ := sSup ((fun z : EuclideanSpace ℝ ι ↦ Metric.infDist z S) '' K)
  have hε_nonneg : 0 ≤ ε :=
    Real.sSup_nonneg fun _ ⟨_, _, h⟩ ↦ h ▸ Metric.infDist_nonneg
  have hbd_K : ∀ z ∈ K, Metric.infDist z S ≤ Metric.diam K := fun z hz ↦ by
    obtain ⟨s₀, hs₀⟩ := hS_ne
    exact (Metric.infDist_le_dist_of_mem hs₀).trans
      (Metric.dist_le_diam_of_mem hK_bdd hz (hS_sub hs₀))
  have hε_diam : ε ≤ Metric.diam K := by
    refine csSup_le (hK_ne.image _) ?_
    rintro _ ⟨z, hz, rfl⟩
    exact hbd_K z hz
  have hε_bdd : BddAbove ((fun z : EuclideanSpace ℝ ι ↦ Metric.infDist z S) '' K) :=
    ⟨Metric.diam K, by rintro _ ⟨z, hz, rfl⟩; exact hbd_K z hz⟩
  have hinf_le : ∀ x : ι → ℝ,
      Metric.infDist (WithLp.toLp 2 x) S ≤ Metric.infDist (WithLp.toLp 2 x) K + ε := by
    intro x
    rw [← sub_le_iff_le_add]
    refine (Metric.le_infDist hK_ne).mpr fun z hz ↦ ?_
    rw [sub_le_iff_le_add]
    have hzx : Metric.infDist (WithLp.toLp 2 x) S ≤
        dist (WithLp.toLp 2 x) z + Metric.infDist z S := by
      rw [← sub_le_iff_le_add']
      refine (Metric.le_infDist hS_ne).mpr fun s hs ↦ ?_
      rw [sub_le_iff_le_add']
      exact (Metric.infDist_le_dist_of_mem hs).trans (dist_triangle _ _ _)
    have hzε : Metric.infDist z S ≤ ε := le_csSup hε_bdd (Set.mem_image_of_mem _ hz)
    exact hzx.trans (add_le_add_right hzε _)
  obtain ⟨c, hc, hbd⟩ := hP.exists_euclidean_infDist_le_pTensorResidual hm hy
  refine ⟨c, hc, ε, hε_nonneg, hε_diam, fun x ↦ ?_⟩
  have hres : Complementarity.pTensorResidual m (A ω₀) (q ω₀) y x ≤
      sitcpZzhResidual m q A Ω y x :=
    pTensorResidual_le_sitcpZzhResidual hm hcomp hA hq hω₀ y x
  exact (hinf_le x).trans
    (add_le_add_left ((hbd x).trans (mul_le_mul_of_nonneg_left hres hc.le)) ε)

/-- Reformulation of `sitcp_epsErrorBound_of_isPTensor` in terms of
`Complementarity.HasEpsErrorBound`. -/
theorem hasEpsErrorBound_sitcpZzhResidual_of_isPTensor {ω₀ : ΩType} {y : ι → ℝ} (hm : 2 ≤ m)
    (hcomp : IsCompact Ω) (hA : ContinuousOn A Ω) (hq : ContinuousOn q Ω)
    (hsne : (sitcpSolutionSet q A Ω).Nonempty) (hω₀ : ω₀ ∈ Ω)
    (hP : Complementarity.IsPTensor (A ω₀))
    (hy : y ∈ Complementarity.tcpSolutionSet (A ω₀) (q ω₀)) :
    ∃ ε ≥ 0,
      ε ≤ Metric.diam (WithLp.toLp 2 '' Complementarity.tcpSolutionSet (A ω₀) (q ω₀)) ∧
      Complementarity.HasEpsErrorBound (WithLp.toLp 2 '' sitcpSolutionSet q A Ω)
        (fun x : EuclideanSpace ℝ ι ↦ sitcpZzhResidual m q A Ω y x.ofLp) ε := by
  obtain ⟨c, hc, ε, hε_nn, hε_diam, hbd⟩ :=
    sitcp_epsErrorBound_of_isPTensor hm hcomp hA hq hsne hω₀ hP hy
  exact ⟨ε, hε_nn, hε_diam, c, hc, fun x ↦ by simpa using hbd x.ofLp⟩

end PErrorBound

/-! ### Semi-infinite `R₀`-tensors and level-boundedness of the minimum residual -/

section SemiInfiniteR0AndLevelBoundedness

/-- If `A ω₀` is an `R₀`-tensor for some `ω₀ ∈ Ω`, then `A` is a semi-infinite `R₀`-tensor
relative to `Ω`. -/
theorem isSemiInfiniteR0Tensor_of_isR0Tensor {m : ℕ} {ι ΩType : Type*} [Fintype ι]
    {A : ΩType → (Fin m → ι) → ℝ} {Ω : Set ΩType} {ω₀ : ΩType} (hω₀ : ω₀ ∈ Ω)
    (hR0 : Complementarity.IsR0Tensor (A ω₀)) :
    IsSemiInfiniteR0Tensor A Ω := by
  rw [isSemiInfiniteR0Tensor_iff]
  exact fun x hx ↦ hR0 x (hx.isTCPSolution hω₀)

private lemma sitcpLevelResidual_coord_sol {m : ℕ} {ι ΩType : Type*} [Fintype ι]
    [TopologicalSpace ΩType] {q : ΩType → ι → ℝ} {A : ΩType → (Fin m → ι) → ℝ} {Ω : Set ΩType}
    (hm : 2 ≤ m) (hcomp : IsCompact Ω) (hA : ContinuousOn A Ω) (hq : ContinuousOn q Ω)
    {x : ℕ → EuclideanSpace ℝ ι} {α : ℝ}
    (hx_bd : ∀ k : ℕ, sitcpLevelResidual q A Ω (x k).ofLp ≤ α)
    {r : ℕ → ℝ} (hr_pos : ∀ k : ℕ, 0 < r k)
    {u : ℕ → EuclideanSpace ℝ ι} (hu_def : ∀ k, u k = (r k)⁻¹ • x k)
    {u₀ : EuclideanSpace ℝ ι} {φ : ℕ → ℕ}
    (hr_top : Tendsto (fun k ↦ r (φ k)) atTop atTop)
    (hr_inv : Tendsto (fun k ↦ (r (φ k))⁻¹) atTop (𝓝 0))
    (hr_pow_inv : Tendsto (fun k ↦ (r (φ k) ^ (m - 1))⁻¹) atTop (𝓝 0))
    (hu_ofLp : Tendsto (fun k ↦ (u (φ k)).ofLp) atTop (𝓝 u₀.ofLp))
    (hx_eq : ∀ k, (x k).ofLp = r k • (u k).ofLp)
    {ω : ΩType} (hω : ω ∈ Ω) (i : ι) :
    0 ≤ u₀.ofLp i ∧ 0 ≤ (Complementarity.tensorMulVec (A ω) u₀.ofLp + 0) i ∧
      u₀.ofLp i * (Complementarity.tensorMulVec (A ω) u₀.ofLp + 0) i = 0 := by
  have hm1 : 1 ≤ m := by omega
  have hu_c : Tendsto (fun k ↦ (u (φ k)).ofLp i) atTop (𝓝 (u₀.ofLp i)) :=
    ((continuous_apply i).tendsto u₀.ofLp).comp hu_ofLp
  have hAu_c : Tendsto (fun k ↦ Complementarity.tensorMulVec (A ω) (u (φ k)).ofLp i) atTop
      (𝓝 (Complementarity.tensorMulVec (A ω) u₀.ofLp i)) :=
    (((continuous_apply i).comp
      (Complementarity.continuous_tensorMulVec_right (A ω))).tendsto u₀.ofLp).comp hu_ofLp
  have hAx_scale : ∀ k, Complementarity.tensorMulVec (A ω) (x (φ k)).ofLp i =
      r (φ k) ^ (m - 1) * Complementarity.tensorMulVec (A ω) (u (φ k)).ofLp i := fun k ↦ by
    have hsmul := congrFun
      (Complementarity.tensorMulVec_smul hm1 (A ω) (r (φ k)) (u (φ k)).ofLp) i
    rw [← hx_eq (φ k)] at hsmul
    simpa [Pi.smul_apply, smul_eq_mul] using hsmul
  have hmin_abs : ∀ k, |min ((x (φ k)).ofLp i)
      (Complementarity.tensorMulVec (A ω) (x (φ k)).ofLp i + q ω i)| ≤ Real.sqrt α := fun k ↦ by
    have hc : |min ((x (φ k)).ofLp i)
        (Complementarity.tensorMulVec (A ω) (x (φ k)).ofLp i + q ω i)| ≤
        ‖WithLp.toLp 2 fun j ↦ min ((x (φ k)).ofLp j)
          (Complementarity.tensorMulVec (A ω) (x (φ k)).ofLp j + q ω j)‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (WithLp.toLp 2 fun j ↦
        min ((x (φ k)).ofLp j) (Complementarity.tensorMulVec (A ω) (x (φ k)).ofLp j + q ω j)) i
    have hsq : ‖WithLp.toLp 2 fun j ↦ min ((x (φ k)).ofLp j)
        (Complementarity.tensorMulVec (A ω) (x (φ k)).ofLp j + q ω j)‖ ^ 2 ≤ α :=
      (le_sitcpLevelResidual hcomp hA hq hω (x (φ k)).ofLp).trans (hx_bd (φ k))
    exact hc.trans (Real.le_sqrt_of_sq_le hsq)
  have hneg_le : ∀ k, -Real.sqrt α ≤
      min ((x (φ k)).ofLp i) (Complementarity.tensorMulVec (A ω) (x (φ k)).ofLp i + q ω i) :=
    fun k ↦ neg_le_of_abs_le (hmin_abs k)
  have hle_sqrt : ∀ k,
      min ((x (φ k)).ofLp i) (Complementarity.tensorMulVec (A ω) (x (φ k)).ofLp i + q ω i) ≤
        Real.sqrt α :=
    fun k ↦ le_of_abs_le (hmin_abs k)
  have hu₀_nn : 0 ≤ u₀.ofLp i := by
    have h_le : ∀ k, -(Real.sqrt α * (r (φ k))⁻¹) ≤ (u (φ k)).ofLp i := fun k ↦ by
      have h1 : -Real.sqrt α ≤ (x (φ k)).ofLp i := (hneg_le k).trans (min_le_left _ _)
      have hmul := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr (hr_pos (φ k)).le)
      simpa [hu_def, mul_neg, mul_comm] using hmul
    have hlim_lhs : Tendsto (fun k ↦ -(Real.sqrt α * (r (φ k))⁻¹)) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds.mul hr_inv).neg
    exact le_of_tendsto_of_tendsto' hlim_lhs hu_c h_le
  have hAu₀_nn : 0 ≤ Complementarity.tensorMulVec (A ω) u₀.ofLp i := by
    have h_le : ∀ k, (r (φ k) ^ (m - 1))⁻¹ * (-Real.sqrt α - q ω i) ≤
        Complementarity.tensorMulVec (A ω) (u (φ k)).ofLp i := fun k ↦ by
      have h1 : -Real.sqrt α ≤ Complementarity.tensorMulVec (A ω) (x (φ k)).ofLp i + q ω i :=
        (hneg_le k).trans (min_le_right _ _)
      have h2 : -Real.sqrt α - q ω i ≤
          r (φ k) ^ (m - 1) * Complementarity.tensorMulVec (A ω) (u (φ k)).ofLp i := by
        linarith [hAx_scale k]
      have hmul := mul_le_mul_of_nonneg_left h2
        (inv_nonneg.mpr (pow_nonneg (hr_pos (φ k)).le (m - 1)))
      rwa [← mul_assoc, inv_mul_cancel₀ (pow_ne_zero (m - 1) (hr_pos (φ k)).ne'), one_mul] at hmul
    have hlim_lhs :
        Tendsto (fun k ↦ (r (φ k) ^ (m - 1))⁻¹ * (-Real.sqrt α - q ω i)) atTop (𝓝 0) := by
      simpa using hr_pow_inv.mul tendsto_const_nhds
    exact le_of_tendsto_of_tendsto' hlim_lhs hAu_c h_le
  have hcomp_i : u₀.ofLp i * Complementarity.tensorMulVec (A ω) u₀.ofLp i = 0 := by
    rcases hu₀_nn.eq_or_lt with hu0 | hu_pos
    · rw [← hu0, zero_mul]
    · have hx_top : Tendsto (fun k ↦ (x (φ k)).ofLp i) atTop atTop := by
        refine (hr_top.atTop_mul_pos hu_pos hu_c).congr fun k ↦ ?_
        simpa [Pi.smul_apply, smul_eq_mul] using (congrFun (hx_eq (φ k)) i).symm
      have hev_le : ∀ᶠ k in atTop,
          Complementarity.tensorMulVec (A ω) (u (φ k)).ofLp i ≤
            (r (φ k) ^ (m - 1))⁻¹ * (Real.sqrt α - q ω i) := by
        filter_upwards [hx_top.eventually_gt_atTop (Real.sqrt α)] with k _
        have hle := hle_sqrt k
        have hAx_le : Complementarity.tensorMulVec (A ω) (x (φ k)).ofLp i + q ω i ≤
            Real.sqrt α := by
          rcases le_total ((x (φ k)).ofLp i)
              (Complementarity.tensorMulVec (A ω) (x (φ k)).ofLp i + q ω i) with h1 | h2
          · rw [min_eq_left h1] at hle; linarith
          · rwa [min_eq_right h2] at hle
        have h2 : r (φ k) ^ (m - 1) * Complementarity.tensorMulVec (A ω) (u (φ k)).ofLp i ≤
            Real.sqrt α - q ω i := by
          linarith [hAx_scale k]
        have hmul := mul_le_mul_of_nonneg_left h2
          (inv_nonneg.mpr (pow_nonneg (hr_pos (φ k)).le (m - 1)))
        rwa [← mul_assoc, inv_mul_cancel₀ (pow_ne_zero (m - 1) (hr_pos (φ k)).ne'),
          one_mul] at hmul
      have hlim_rhs :
          Tendsto (fun k ↦ (r (φ k) ^ (m - 1))⁻¹ * (Real.sqrt α - q ω i)) atTop (𝓝 0) := by
        simpa using hr_pow_inv.mul tendsto_const_nhds
      have hAu₀_eq : Complementarity.tensorMulVec (A ω) u₀.ofLp i = 0 :=
        le_antisymm (le_of_tendsto_of_tendsto hAu_c hlim_rhs hev_le) hAu₀_nn
      rw [hAu₀_eq, mul_zero]
  exact ⟨hu₀_nn, by simpa using hAu₀_nn, by simpa using hcomp_i⟩

private lemma isLevelBounded_sitcpLevelResidual_of_isSemiInfiniteR0Tensor
    {m : ℕ} {ι ΩType : Type*} [Fintype ι] [TopologicalSpace ΩType]
    {q : ΩType → ι → ℝ} {A : ΩType → (Fin m → ι) → ℝ} {Ω : Set ΩType}
    (hm : 2 ≤ m) (hne : Ω.Nonempty) (hcomp : IsCompact Ω)
    (hA : ContinuousOn A Ω) (hq : ContinuousOn q Ω) (hR0 : IsSemiInfiniteR0Tensor A Ω) :
    Complementarity.IsLevelBounded
      (fun x : EuclideanSpace ℝ ι ↦ sitcpLevelResidual q A Ω x.ofLp) := by
  classical
  by_contra hunb
  rw [Complementarity.isLevelBounded_iff] at hunb
  push Not at hunb
  obtain ⟨α, _, hsub_unb⟩ := hunb
  rw [Metric.isBounded_iff_subset_closedBall (0 : EuclideanSpace ℝ ι)] at hsub_unb
  push Not at hsub_unb
  simp only [Set.not_subset] at hsub_unb
  choose x hx using fun k : ℕ ↦ hsub_unb ((k : ℝ) + 1)
  let r : ℕ → ℝ := fun k ↦ ‖x k‖
  have hr_ge : ∀ k : ℕ, (k : ℝ) + 1 ≤ r k := fun k ↦ by
    have hgt := (hx k).2
    rw [Metric.mem_closedBall, dist_zero_right, not_le] at hgt
    exact hgt.le
  have hr_pos : ∀ k : ℕ, 0 < r k := fun k ↦ lt_of_lt_of_le (by positivity) (hr_ge k)
  let u : ℕ → EuclideanSpace ℝ ι := fun k ↦ (r k)⁻¹ • x k
  have hu_sph : ∀ k : ℕ, u k ∈ Metric.sphere (0 : EuclideanSpace ℝ ι) 1 := fun k ↦ by
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr (hr_pos k)), inv_mul_cancel₀ (hr_pos k).ne']
  obtain ⟨u₀, hu₀_sph, φ, hφ_mono, hu_lim⟩ :=
    (isCompact_sphere (0 : EuclideanSpace ℝ ι) 1).tendsto_subseq hu_sph
  have hu₀_ne : u₀.ofLp ≠ 0 := fun h0 ↦ by
    have hu₀_zero : u₀ = 0 := WithLp.ofLp_injective 2 h0
    rw [Metric.mem_sphere, dist_zero_right, hu₀_zero, norm_zero] at hu₀_sph
    norm_num at hu₀_sph
  have hr_top : Tendsto (fun k ↦ r (φ k)) atTop atTop :=
    tendsto_atTop_mono (fun k ↦ hr_ge (φ k))
      ((tendsto_natCast_atTop_atTop.comp hφ_mono.tendsto_atTop).atTop_add tendsto_const_nhds)
  have hr_inv : Tendsto (fun k ↦ (r (φ k))⁻¹) atTop (𝓝 0) := hr_top.inv_tendsto_atTop
  have hm_sub : 1 ≤ m - 1 := by omega
  have hr_pow_top : Tendsto (fun k ↦ r (φ k) ^ (m - 1)) atTop atTop := by
    refine tendsto_atTop_mono (fun k ↦ ?_) hr_top
    have h1 : 1 ≤ r (φ k) :=
      le_trans (by linarith [Nat.cast_nonneg (α := ℝ) (φ k)]) (hr_ge (φ k))
    exact (pow_one (r (φ k))).symm.trans_le (pow_le_pow_right₀ h1 hm_sub)
  have hr_pow_inv : Tendsto (fun k ↦ (r (φ k) ^ (m - 1))⁻¹) atTop (𝓝 0) :=
    hr_pow_top.inv_tendsto_atTop
  have hu_ofLp : Tendsto (fun k ↦ (u (φ k)).ofLp) atTop (𝓝 u₀.ofLp) :=
    (PiLp.continuous_ofLp 2 fun _ : ι ↦ ℝ).continuousAt.tendsto.comp hu_lim
  have hx_eq : ∀ k, (x k).ofLp = r k • (u k).ofLp := fun k ↦ by
    ext j
    simp only [u, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
    exact (mul_inv_cancel_left₀ (hr_pos k).ne' ((x k).ofLp j)).symm
  have hsol_u₀ : IsSITCPSolution (fun _ _ ↦ 0) A Ω u₀.ofLp := by
    rw [isSITCPSolution_iff_forall_mem hne]
    intro ω hω
    rw [Complementarity.isTCPSolution_iff]
    have hcoord := fun i : ι ↦ sitcpLevelResidual_coord_sol hm hcomp hA hq (fun k ↦ (hx k).1)
      hr_pos (fun _ ↦ rfl) hr_top hr_inv hr_pow_inv hu_ofLp hx_eq hω i
    exact ⟨fun i ↦ (hcoord i).1, fun i ↦ (hcoord i).2.1, fun i ↦ (hcoord i).2.2⟩
  exact hu₀_ne (hR0 u₀.ofLp hsol_u₀)

private lemma isSemiInfiniteR0Tensor_of_isLevelBounded_sitcpLevelResidual
    {m : ℕ} {ι ΩType : Type*} [Fintype ι] [TopologicalSpace ΩType]
    {q : ΩType → ι → ℝ} {A : ΩType → (Fin m → ι) → ℝ} {Ω : Set ΩType}
    (hm : 2 ≤ m) (hne : Ω.Nonempty) (hcomp : IsCompact Ω) (hq : ContinuousOn q Ω)
    (hlb : Complementarity.IsLevelBounded
      (fun x : EuclideanSpace ℝ ι ↦ sitcpLevelResidual q A Ω x.ofLp)) :
    IsSemiInfiniteR0Tensor A Ω := by
  rw [isSemiInfiniteR0Tensor_iff]
  intro x hx_sol
  by_contra hx_ne
  let xLp : EuclideanSpace ℝ ι := WithLp.toLp 2 x
  have hxLp_ne : xLp ≠ 0 := fun h0 ↦ hx_ne (congrArg WithLp.ofLp h0)
  let seq : ℕ → EuclideanSpace ℝ ι := fun k ↦ (k : ℝ) • xLp
  have hseq_top : Tendsto (fun k ↦ ‖seq k‖) atTop atTop := by
    have hnorm : (fun k : ℕ ↦ ‖seq k‖) = fun k : ℕ ↦ (k : ℝ) * ‖xLp‖ := by
      ext k
      simp [seq, norm_smul]
    rw [hnorm]
    exact tendsto_natCast_atTop_atTop.atTop_mul_const (norm_pos_iff.mpr hxLp_ne)
  let Q : ι → ℝ := fun i ↦ sSup ((fun ω ↦ |q ω i|) '' Ω)
  have hQ_bdd : ∀ i : ι, ∀ ω ∈ Ω, |q ω i| ≤ Q i := fun i ω hω ↦ by
    have hcont : ContinuousOn (fun ω ↦ |q ω i|) Ω :=
      continuous_abs.comp_continuousOn ((continuous_apply i).comp_continuousOn hq)
    exact le_csSup (hcomp.image_of_continuousOn hcont).bddAbove (Set.mem_image_of_mem _ hω)
  classical
  let K : ℕ := Finset.univ.sup fun i : ι ↦ if 0 < x i then Nat.ceil (Q i / x i) else 0
  have hK_ge : ∀ i : ι, 0 < x i → ∀ k : ℕ, K ≤ k → Q i ≤ (k : ℝ) * x i := by
    intro i hxi k hk
    have hceil_le : Nat.ceil (Q i / x i) ≤ K := by
      have hle := Finset.le_sup (f := fun j : ι ↦ if 0 < x j then Nat.ceil (Q j / x j) else 0)
        (Finset.mem_univ i)
      simpa [hxi] using hle
    have hk_real : Q i / x i ≤ (k : ℝ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr (hceil_le.trans hk))
    exact (div_le_iff₀ hxi).mp hk_real
  have hres_bd : ∀ k : ℕ, K ≤ k →
      sitcpLevelResidual q A Ω (seq k).ofLp ≤ ∑ i : ι, Q i ^ 2 := by
    intro k hk
    refine sitcpLevelResidual_le_of_forall hne fun ω hω ↦ ?_
    rw [EuclideanSpace.real_norm_sq_eq]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hsolω := hx_sol.isTCPSolution hω
    rw [Complementarity.isTCPSolution_iff] at hsolω
    have hxi_nn : 0 ≤ x i := hsolω.1 i
    have hAxi_nn : 0 ≤ Complementarity.tensorMulVec (A ω) x i := by
      simpa using hsolω.2.1 i
    have hcomp_i : x i * Complementarity.tensorMulVec (A ω) x i = 0 := by
      simpa using hsolω.2.2 i
    have hseq_ofLp : (seq k).ofLp = (k : ℝ) • x := WithLp.ofLp_smul _ _ _
    have hscale :
        Complementarity.tensorMulVec (A ω) (seq k).ofLp i =
          (k : ℝ) ^ (m - 1) * Complementarity.tensorMulVec (A ω) x i := by
      rw [hseq_ofLp, Complementarity.tensorMulVec_smul (by omega : 1 ≤ m)]
      rfl
    have hsq_le :
        (min ((seq k).ofLp i) (Complementarity.tensorMulVec (A ω) (seq k).ofLp i + q ω i)) ^ 2 ≤
          Q i ^ 2 := by
      rw [hscale, hseq_ofLp]
      change (min ((k : ℝ) * x i)
          ((k : ℝ) ^ (m - 1) * Complementarity.tensorMulVec (A ω) x i + q ω i)) ^ 2 ≤ Q i ^ 2
      have hq_abs : |q ω i| ≤ Q i := hQ_bdd i ω hω
      rcases hxi_nn.eq_or_lt with hxi0 | hxi_pos
      · rw [← hxi0, mul_zero]
        have hk_nn : 0 ≤ (k : ℝ) ^ (m - 1) := pow_nonneg (Nat.cast_nonneg k) (m - 1)
        have hq_le_b :
            q ω i ≤ (k : ℝ) ^ (m - 1) * Complementarity.tensorMulVec (A ω) x i + q ω i := by
          linarith [mul_nonneg hk_nn hAxi_nn]
        rcases le_total 0 ((k : ℝ) ^ (m - 1) * Complementarity.tensorMulVec (A ω) x i + q ω i)
            with hb_nn | hb_np
        · rw [min_eq_left hb_nn, zero_pow two_ne_zero]
          exact sq_nonneg (Q i)
        · rw [min_eq_right hb_np]
          have habs_b :
              |(k : ℝ) ^ (m - 1) * Complementarity.tensorMulVec (A ω) x i + q ω i| ≤ Q i := by
            rw [abs_of_nonpos hb_np]
            exact (neg_le_neg hq_le_b).trans ((neg_le_abs _).trans hq_abs)
          rw [← sq_abs ((k : ℝ) ^ (m - 1) * Complementarity.tensorMulVec (A ω) x i + q ω i)]
          exact pow_le_pow_left₀ (abs_nonneg _) habs_b 2
      · have hAxi0 : Complementarity.tensorMulVec (A ω) x i = 0 :=
          (mul_eq_zero.mp hcomp_i).resolve_left hxi_pos.ne'
        rw [hAxi0, mul_zero, zero_add]
        have hmin_eq : min ((k : ℝ) * x i) (q ω i) = q ω i :=
          min_eq_right ((le_abs_self (q ω i)).trans (hq_abs.trans (hK_ge i hxi_pos k hk)))
        rw [hmin_eq, ← sq_abs (q ω i)]
        exact pow_le_pow_left₀ (abs_nonneg _) hq_abs 2
    simpa using hsq_le
  have hlim_top := (Complementarity.isLevelBounded_iff_forall_seq.mp hlb) seq hseq_top
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hlim_top.eventually_gt_atTop (∑ i : ι, Q i ^ 2))
  have hbd_max := hres_bd (max K N) (le_max_left K N)
  have hgt_max := hN (max K N) (le_max_right K N)
  linarith

/-- Under compactness of `Ω` and continuity of `A` and `q` with `2 ≤ m` and `Ω.Nonempty`,
`sitcpLevelResidual q A Ω` is level-bounded on `EuclideanSpace ℝ ι` if and only if `A` is a
semi-infinite `R₀`-tensor relative to `Ω`. -/
theorem isLevelBounded_sitcpLevelResidual_iff_isSemiInfiniteR0Tensor
    {m : ℕ} {ι ΩType : Type*} [Fintype ι] [TopologicalSpace ΩType]
    {q : ΩType → ι → ℝ} {A : ΩType → (Fin m → ι) → ℝ} {Ω : Set ΩType}
    (hm : 2 ≤ m) (hne : Ω.Nonempty) (hcomp : IsCompact Ω)
    (hA : ContinuousOn A Ω) (hq : ContinuousOn q Ω) :
    Complementarity.IsLevelBounded
        (fun x : EuclideanSpace ℝ ι ↦ sitcpLevelResidual q A Ω x.ofLp) ↔
      IsSemiInfiniteR0Tensor A Ω := by
  by_cases hemp : IsEmpty ι
  · constructor
    · intro _
      rw [isSemiInfiniteR0Tensor_iff]
      intro x _
      ext i
      exact hemp.elim i
    · intro _
      rw [Complementarity.isLevelBounded_iff]
      intro α _
      refine (Metric.isBounded_iff_subset_closedBall (0 : EuclideanSpace ℝ ι)).mpr ⟨0, fun x _ ↦ ?_⟩
      have hx0 : x = 0 := by
        ext i
        exact hemp.elim i
      simp [hx0]
  · rw [not_isEmpty_iff] at hemp
    exact ⟨isSemiInfiniteR0Tensor_of_isLevelBounded_sitcpLevelResidual hm hne hcomp hq,
      isLevelBounded_sitcpLevelResidual_of_isSemiInfiniteR0Tensor hm hne hcomp hA hq⟩

end SemiInfiniteR0AndLevelBoundedness

end Papers.arxiv_2401_00189
