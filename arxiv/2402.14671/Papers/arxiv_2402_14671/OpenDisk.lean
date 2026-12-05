module

public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Complex.TaylorSeries
public import Mathlib.Analysis.Normed.Group.FunctionSeries
public import TauCeti.Analysis.Complex.HolomorphicFunctions.Basic

/-!
# Open Disks, Taylor Coefficients, Closed-Ball Supremum Norms, and Taylor Partial Sums

Local compatibility definitions and lemmas for `ProbabilityTheory.openDisk`,
`ProbabilityTheory.taylorCoeff`, `ProbabilityTheory.supNormClosedBall`, and
`ProbabilityTheory.taylorPartialSum` on `TauCeti.holomorphicFunctions (openDisk r)`.
-/

@[expose] public section

namespace ProbabilityTheory

open Complex Filter Metric Set Topology

/-- The open disk of radius `r` centered at `0` in `ℂ`, bundled as an element of `Opens ℂ`. -/
noncomputable def openDisk (r : ℝ) : TopologicalSpace.Opens ℂ :=
  ⟨Metric.ball (0 : ℂ) r, Metric.isOpen_ball⟩

@[simp] theorem coe_openDisk (r : ℝ) : (openDisk r : Set ℂ) = Metric.ball (0 : ℂ) r := rfl

@[simp] theorem mem_openDisk {r : ℝ} {z : ℂ} : z ∈ openDisk r ↔ ‖z‖ < r := by
  change z ∈ Metric.ball (0 : ℂ) r ↔ ‖z‖ < r
  rw [Metric.mem_ball, dist_zero_right]

/-- The `k`-th Taylor coefficient at `0` of a holomorphic function on `openDisk r`. -/
noncomputable def taylorCoeff (k : ℕ) {r : ℝ}
    (f : TauCeti.holomorphicFunctions (openDisk r)) : ℂ :=
  iteratedDeriv k (TauCeti.HolomorphicFunctions.extend f) 0 / (k.factorial : ℂ)

/-- Definitional unfolding of `taylorCoeff`. -/
theorem taylorCoeff_def (k : ℕ) {r : ℝ}
    (f : TauCeti.holomorphicFunctions (openDisk r)) :
    taylorCoeff k f =
      iteratedDeriv k (TauCeti.HolomorphicFunctions.extend f) 0 / (k.factorial : ℂ) := rfl

/-- Taylor coefficient of `TauCeti.HolomorphicFunctions.of (openDisk r) g hg` for `0 < r`. -/
theorem taylorCoeff_of {r : ℝ} (hr : 0 < r) (k : ℕ) {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g (openDisk r)) :
    taylorCoeff k (TauCeti.HolomorphicFunctions.of (openDisk r) g hg) =
      iteratedDeriv k g 0 / (k.factorial : ℂ) := by
  have h0 : (0 : ℂ) ∈ openDisk r := by simpa using hr
  have hev : TauCeti.HolomorphicFunctions.extend
      (TauCeti.HolomorphicFunctions.of (openDisk r) g hg) =ᶠ[𝓝 0] g := by
    filter_upwards [(openDisk r).isOpen.mem_nhds h0] with z hz
    exact (TauCeti.HolomorphicFunctions.extend_apply
      (TauCeti.HolomorphicFunctions.of (openDisk r) g hg) ⟨z, hz⟩).trans
      (TauCeti.HolomorphicFunctions.of_apply g hg ⟨z, hz⟩)
  rw [taylorCoeff_def, hev.iteratedDeriv_eq]

/-- Every Taylor coefficient of the zero holomorphic function vanishes. -/
@[simp] theorem taylorCoeff_zero_fun {r : ℝ} (k : ℕ) :
    taylorCoeff k (0 : TauCeti.holomorphicFunctions (openDisk r)) = 0 := by
  have hzero : TauCeti.HolomorphicFunctions.extend
      (0 : TauCeti.holomorphicFunctions (openDisk r)) = 0 := by
    ext z
    by_cases hz : z ∈ openDisk r
    · exact TauCeti.HolomorphicFunctions.extend_apply 0 ⟨z, hz⟩
    · exact TauCeti.HolomorphicFunctions.extend_apply_of_not_mem 0 hz
  rw [taylorCoeff_def, hzero, iteratedDeriv_const_zero, zero_div]

/-- Additivity of `taylorCoeff` on `openDisk r` (`0 < r`). -/
theorem taylorCoeff_add {r : ℝ} (hr : 0 < r) (k : ℕ)
    (f g : TauCeti.holomorphicFunctions (openDisk r)) :
    taylorCoeff k (f + g) = taylorCoeff k f + taylorCoeff k g := by
  have h0 : (0 : ℂ) ∈ openDisk r := by simpa using hr
  have hf : ContDiffAt ℂ k (TauCeti.HolomorphicFunctions.extend f) 0 :=
    (TauCeti.HolomorphicFunctions.analyticOnNhd_extend (Subset.refl _) f 0 h0).contDiffAt
  have hg : ContDiffAt ℂ k (TauCeti.HolomorphicFunctions.extend g) 0 :=
    (TauCeti.HolomorphicFunctions.analyticOnNhd_extend (Subset.refl _) g 0 h0).contDiffAt
  have hadd : TauCeti.HolomorphicFunctions.extend (f + g) =ᶠ[𝓝 0]
      TauCeti.HolomorphicFunctions.extend f + TauCeti.HolomorphicFunctions.extend g := by
    filter_upwards [(openDisk r).isOpen.mem_nhds h0] with z hz
    have h1 := TauCeti.HolomorphicFunctions.extend_apply (f + g) ⟨z, hz⟩
    have h2 := TauCeti.HolomorphicFunctions.extend_apply f ⟨z, hz⟩
    have h3 := TauCeti.HolomorphicFunctions.extend_apply g ⟨z, hz⟩
    change TauCeti.HolomorphicFunctions.extend (f + g) z =
      TauCeti.HolomorphicFunctions.extend f z + TauCeti.HolomorphicFunctions.extend g z
    rw [h1, h2, h3]; rfl
  rw [taylorCoeff_def, taylorCoeff_def, taylorCoeff_def, hadd.iteratedDeriv_eq,
    iteratedDeriv_add hf hg, add_div]

/-- Compatibility of `taylorCoeff` with subtraction on `openDisk r` (`0 < r`). -/
theorem taylorCoeff_sub {r : ℝ} (hr : 0 < r) (k : ℕ)
    (f g : TauCeti.holomorphicFunctions (openDisk r)) :
    taylorCoeff k (f - g) = taylorCoeff k f - taylorCoeff k g := by
  have h0 : (0 : ℂ) ∈ openDisk r := by simpa using hr
  have hf : ContDiffAt ℂ k (TauCeti.HolomorphicFunctions.extend f) 0 :=
    (TauCeti.HolomorphicFunctions.analyticOnNhd_extend (Subset.refl _) f 0 h0).contDiffAt
  have hg : ContDiffAt ℂ k (TauCeti.HolomorphicFunctions.extend g) 0 :=
    (TauCeti.HolomorphicFunctions.analyticOnNhd_extend (Subset.refl _) g 0 h0).contDiffAt
  have hsub : TauCeti.HolomorphicFunctions.extend (f - g) =ᶠ[𝓝 0]
      TauCeti.HolomorphicFunctions.extend f - TauCeti.HolomorphicFunctions.extend g := by
    filter_upwards [(openDisk r).isOpen.mem_nhds h0] with z hz
    have h1 := TauCeti.HolomorphicFunctions.extend_apply (f - g) ⟨z, hz⟩
    have h2 := TauCeti.HolomorphicFunctions.extend_apply f ⟨z, hz⟩
    have h3 := TauCeti.HolomorphicFunctions.extend_apply g ⟨z, hz⟩
    change TauCeti.HolomorphicFunctions.extend (f - g) z =
      TauCeti.HolomorphicFunctions.extend f z - TauCeti.HolomorphicFunctions.extend g z
    rw [h1, h2, h3]; rfl
  rw [taylorCoeff_def, taylorCoeff_def, taylorCoeff_def, hsub.iteratedDeriv_eq,
    iteratedDeriv_sub hf hg, sub_div]

/-- Supremum of `‖extend f z‖` over `Metric.closedBall 0 s`. -/
noncomputable def supNormClosedBall {r : ℝ} (s : ℝ)
    (f : TauCeti.holomorphicFunctions (openDisk r)) : ℝ :=
  sSup ((fun z : ℂ ↦ ‖TauCeti.HolomorphicFunctions.extend f z‖) ''
    Metric.closedBall (0 : ℂ) s)

/-- `supNormClosedBall s f` is always nonnegative. -/
theorem supNormClosedBall_nonneg {r : ℝ} (s : ℝ)
    (f : TauCeti.holomorphicFunctions (openDisk r)) :
    0 ≤ supNormClosedBall s f :=
  Real.sSup_nonneg fun _ ⟨_, _, hy⟩ ↦ hy ▸ norm_nonneg _

private theorem bddAbove_norm_extend_closedBall {r s : ℝ} (hsr : s < r)
    (f : TauCeti.holomorphicFunctions (openDisk r)) :
    BddAbove
      ((fun z : ℂ ↦ ‖TauCeti.HolomorphicFunctions.extend f z‖) ''
        Metric.closedBall (0 : ℂ) s) := by
  have hcont : ContinuousOn (fun z : ℂ ↦ ‖TauCeti.HolomorphicFunctions.extend f z‖)
      (Metric.closedBall (0 : ℂ) s) :=
    ((TauCeti.HolomorphicFunctions.differentiableOn_extend f).continuousOn.mono
      (Metric.closedBall_subset_ball hsr)).norm
  exact (isCompact_closedBall (0 : ℂ) s |>.image_of_continuousOn hcont).bddAbove

/-- Pointwise norm bound by `supNormClosedBall s f` on `Metric.closedBall 0 s` (`s < r`). -/
theorem norm_extend_le_supNormClosedBall {r s : ℝ} (hsr : s < r)
    (f : TauCeti.holomorphicFunctions (openDisk r)) {z : ℂ}
    (hz : z ∈ Metric.closedBall (0 : ℂ) s) :
    ‖TauCeti.HolomorphicFunctions.extend f z‖ ≤ supNormClosedBall s f :=
  le_csSup (bddAbove_norm_extend_closedBall hsr f) ⟨z, hz, rfl⟩

/-- Characterization of upper bounds for `supNormClosedBall s f` (`0 ≤ s < r`). -/
theorem supNormClosedBall_le_iff {r s : ℝ} (hs0 : 0 ≤ s) (hsr : s < r)
    (f : TauCeti.holomorphicFunctions (openDisk r)) {M : ℝ} :
    supNormClosedBall s f ≤ M ↔
      ∀ z ∈ Metric.closedBall (0 : ℂ) s,
        ‖TauCeti.HolomorphicFunctions.extend f z‖ ≤ M := by
  constructor
  · intro hM z hz
    exact (norm_extend_le_supNormClosedBall hsr f hz).trans hM
  · intro hM
    refine csSup_le ?_ ?_
    · exact ⟨‖TauCeti.HolomorphicFunctions.extend f 0‖,
        0, Metric.mem_closedBall_self hs0, rfl⟩
    · rintro _ ⟨z, hz, rfl⟩
      exact hM z hz

/-- Cauchy's inequality: `‖taylorCoeff n f‖ ≤ supNormClosedBall s f / s ^ n` (`0 < s < r`). -/
theorem norm_taylorCoeff_le_supNormClosedBall_div {r s : ℝ} (hs0 : 0 < s) (hsr : s < r)
    (n : ℕ) (f : TauCeti.holomorphicFunctions (openDisk r)) :
    ‖taylorCoeff n f‖ ≤ supNormClosedBall s f / s ^ n := by
  have hdiff : DiffContOnCl ℂ (TauCeti.HolomorphicFunctions.extend f)
      (Metric.ball (0 : ℂ) s) := by
    refine ⟨(TauCeti.HolomorphicFunctions.differentiableOn_extend f).mono
      (Metric.ball_subset_ball hsr.le), ?_⟩
    rw [closure_ball (0 : ℂ) hs0.ne']
    exact (TauCeti.HolomorphicFunctions.differentiableOn_extend f).continuousOn.mono
      (Metric.closedBall_subset_ball hsr)
  have hC : ∀ z ∈ Metric.sphere (0 : ℂ) s,
      ‖TauCeti.HolomorphicFunctions.extend f z‖ ≤ supNormClosedBall s f := fun z hz ↦
    norm_extend_le_supNormClosedBall hsr f (Metric.sphere_subset_closedBall hz)
  have hcauchy := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n hs0 hdiff hC
  rw [taylorCoeff_def, norm_div, Complex.norm_natCast]
  have hfac : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  rw [div_le_iff₀ hfac]
  calc ‖iteratedDeriv n (TauCeti.HolomorphicFunctions.extend f) 0‖
      ≤ (n.factorial : ℝ) * supNormClosedBall s f / s ^ n := hcauchy
    _ = supNormClosedBall s f / s ^ n * (n.factorial : ℝ) := by ring

/-- The `N`-th Taylor partial sum of `f : TauCeti.holomorphicFunctions (openDisk r)`. -/
noncomputable def taylorPartialSum (N : ℕ) {r : ℝ}
    (f : TauCeti.holomorphicFunctions (openDisk r)) :
    TauCeti.holomorphicFunctions (openDisk r) :=
  TauCeti.HolomorphicFunctions.of (openDisk r)
    (fun z ↦ ∑ k ∈ Finset.range N, taylorCoeff k f * z ^ k)
    (Differentiable.differentiableOn <|
      Differentiable.fun_sum fun k _ ↦
        (differentiable_const (taylorCoeff k f)).mul (differentiable_id.pow k))

/-- Evaluation of `extend (taylorPartialSum N f)` at points of `openDisk r`. -/
theorem extend_taylorPartialSum_of_mem (N : ℕ) {r : ℝ}
    (f : TauCeti.holomorphicFunctions (openDisk r)) {z : ℂ} (hz : z ∈ openDisk r) :
    TauCeti.HolomorphicFunctions.extend (taylorPartialSum N f) z =
      ∑ k ∈ Finset.range N, taylorCoeff k f * z ^ k :=
  (TauCeti.HolomorphicFunctions.extend_apply (taylorPartialSum N f) ⟨z, hz⟩).trans
    (TauCeti.HolomorphicFunctions.of_apply _ _ ⟨z, hz⟩)

/-- Taylor partial sums converge to `f` in the compact-open topology on `openDisk r`. -/
theorem tendsto_taylorPartialSum {r : ℝ} (f : TauCeti.holomorphicFunctions (openDisk r)) :
    Tendsto (fun N ↦ taylorPartialSum N f) atTop (𝓝 f) := by
  rw [TauCeti.HolomorphicFunctions.tendsto_iff_tendstoLocallyUniformlyOn]
  rw [tendstoLocallyUniformlyOn_iff_forall_isCompact (openDisk r).isOpen]
  intro K hKsub hKcpt
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · exact tendstoUniformlyOn_empty
  obtain ⟨z₀, hz₀K, hz₀max⟩ := hKcpt.exists_isMaxOn hKne continuous_norm.continuousOn
  have hr₀ : ‖z₀‖ < r := mem_openDisk.mp (hKsub hz₀K)
  let r₁ : ℝ := ‖z₀‖
  let s : ℝ := (r₁ + r) / 2
  have hr₁0 : 0 ≤ r₁ := norm_nonneg z₀
  have hr₁s : r₁ < s := by dsimp [s]; linarith
  have hs0 : 0 < s := hr₁0.trans_lt hr₁s
  have hsr : s < r := by dsimp [s]; linarith
  have hMsum : Summable (fun k : ℕ ↦ (supNormClosedBall s f / s ^ k) * r₁ ^ k) := by
    have hq0 : 0 ≤ r₁ / s := div_nonneg hr₁0 hs0.le
    have hq1 : r₁ / s < 1 := (div_lt_one hs0).mpr hr₁s
    have hgeom : Summable (fun k : ℕ ↦ supNormClosedBall s f * (r₁ / s) ^ k) :=
      (summable_geometric_of_lt_one hq0 hq1).mul_left _
    refine hgeom.congr fun k ↦ ?_
    rw [div_pow]; ring
  have hbound : ∀ k : ℕ, ∀ z ∈ K,
      ‖taylorCoeff k f * z ^ k‖ ≤ (supNormClosedBall s f / s ^ k) * r₁ ^ k := by
    intro k z hz
    rw [norm_mul, norm_pow]
    have hzr₁ : ‖z‖ ≤ r₁ := hz₀max hz
    exact mul_le_mul (norm_taylorCoeff_le_supNormClosedBall_div hs0 hsr k f)
      (pow_le_pow_left₀ (norm_nonneg z) hzr₁ k) (pow_nonneg (norm_nonneg z) k)
      (div_nonneg (supNormClosedBall_nonneg s f) (pow_nonneg hs0.le k))
  have htunif : TendstoUniformlyOn
      (fun N z ↦ ∑ k ∈ Finset.range N, taylorCoeff k f * z ^ k)
      (fun z ↦ ∑' k : ℕ, taylorCoeff k f * z ^ k) atTop K :=
    tendstoUniformlyOn_tsum_nat hMsum hbound
  refine (htunif.congr (Eventually.of_forall fun N z hz ↦
    (extend_taylorPartialSum_of_mem N f (hKsub hz)).symm)).congr_right fun z hz ↦ ?_
  have hts := Complex.taylorSeries_eq_on_ball' (f := TauCeti.HolomorphicFunctions.extend f)
    (show z ∈ Metric.ball (0 : ℂ) r from hKsub hz)
    (TauCeti.HolomorphicFunctions.differentiableOn_extend f)
  refine (tsum_congr fun k ↦ ?_).trans hts
  rw [taylorCoeff_def, div_eq_inv_mul, sub_zero]

end ProbabilityTheory
