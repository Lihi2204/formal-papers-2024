module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sabir Ahammed, Molla Basir Ahamed, "The
   Bohr radius for operator valued functions on simply connected domain", arXiv:2411.04000 (v1),
   https://arxiv.org/abs/2411.04000v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2411_04000.HyperbolicBloch

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.NumberTheory.ZetaValues

/-!
# Bloch–Bohr and Bloch–Bohr–Rogosinski Inequalities on Simply Connected Domains

Formalization under standard Lean axioms of the Bloch–Bohr and Bloch–Bohr–Rogosinski theorems,
counterexamples, finite-dimensional operator bounds, and general Banach Cauchy bounds from Section 4
of Ahammed and Ahamed (`arXiv:2411.04000v1`), building on the hyperbolic density and `ν`-Bloch space
foundations in `Papers.arxiv_2411_04000.HyperbolicBloch`:

1. **Exact Hilbert-space and scalar-times-identity Bloch–Bohr and Bloch–Bohr–Rogosinski theorems**:
   Theorems 4.1–4.3 for Hilbert-space and scalar-times-identity operator `ν`-Bloch functions on
   simply connected domains and shifted disks, with minimal-root existence and root uniqueness.
2. **Explicit counterexamples**:
   * A `ℂ⁵` diagonal operator counterexample refuting the unadjusted operator-norm Parseval step for
     general `B(H)`-valued `ν`-Bloch functions in Theorems 4.1 and 4.2.
   * An explicit scalar-operator counterexample showing that the area term `μ(r) S_r(f)` in
     Theorem 4.3 requires an explicit upper bound on `μ`.
3. **Finite-dimensional operator and general Banach-space bounds**:
   Finite-dimensional operator-valued analogues of Theorems 4.1–4.3 scaled by `Module.finrank ℂ H`,
   and a general Banach-space shifted-disk Cauchy bound.

## Main declarations

* `Papers.arxiv_2411_04000.thm41_hilbert_nuBloch_bohr`,
  `Papers.arxiv_2411_04000.thm41_scalarOp_nuBloch_bohr`,
  `Papers.arxiv_2411_04000.exists_minimal_root_blochCircleMoment`,
  `Papers.arxiv_2411_04000.existsUnique_root_shiftedDiskBlochEq`,
  `Papers.arxiv_2411_04000.thm42_hilbert_shiftedDisk_nuBloch_bohr`,
  `Papers.arxiv_2411_04000.thm42_scalarOp_shiftedDisk_nuBloch_bohr`,
  `Papers.arxiv_2411_04000.thm43_hilbert_nuBloch_bohrRogosinski`,
  `Papers.arxiv_2411_04000.thm43_scalarOp_nuBloch_bohrRogosinski`,
  `Papers.arxiv_2411_04000.thm43_hilbert_nuBloch_bohrRogosinski_mu_zero`,
  `Papers.arxiv_2411_04000.exists_minimal_root_blochRogosinskiEq`.
* `Papers.arxiv_2411_04000.exists_counterexample_thm41_thm42_finFive`,
  `Papers.arxiv_2411_04000.exists_counterexample_thm43_unconstrained_mu`.
* `Papers.arxiv_2411_04000.thm41_finDim_op_nuBloch_bohr`,
  `Papers.arxiv_2411_04000.thm42_finDim_op_shiftedDisk_nuBloch_bohr`,
  `Papers.arxiv_2411_04000.thm43_finDim_op_nuBloch_bohrRogosinski_mu_zero`,
  `Papers.arxiv_2411_04000.opBohrMajorant_le_of_nuBlochOn_shiftedDisk`.

## Source correspondence

Corresponds to Section 4 (`main.tex` lines 1201–1335) of Ahammed and Ahamed (`arXiv:2411.04000v1`),
specifically Theorem 4.1, Theorem 4.2, and Theorem 4.3.

## Formalization Notes

* Theorems 4.1, 4.2, and 4.3:
  the proof step `\label{Eq-BS-4.4}` applies a Hilbert-space Parseval identity to the operator norm
  `‖Df(z)‖` of a `B(H)`-valued holomorphic function. For diagonal operator-valued functions on
  `ℂ⁵`, `exists_counterexample_thm41_thm42_finFive` constructs an explicit `ν`-Bloch function on the
  unit disk (`γ = 0`, `ν = 1 / 2`) with `‖f‖_{Ω₀, 1/2} ≤ 1` whose Bohr majorant strictly exceeds `1`
  at `r = 3 / 5 < R_{Ω₀}(1 / 2)`. The proof holds verbatim for Hilbert-space-valued and
  scalar-times-identity operator `ν`-Bloch functions (`thm41_hilbert_nuBloch_bohr`,
  `thm42_hilbert_shiftedDisk_nuBloch_bohr`, `thm43_hilbert_nuBloch_bohrRogosinski`), while general
  operators on finite-dimensional Hilbert spaces admit the dimension-scaled radius bounds
  (`thm41_finDim_op_nuBloch_bohr`, `thm42_finDim_op_shiftedDisk_nuBloch_bohr`,
  `thm43_finDim_op_nuBloch_bohrRogosinski_mu_zero`) and general Banach-valued functions on shifted
  disks admit the Cauchy estimate `opBohrMajorant_le_of_nuBlochOn_shiftedDisk`.
* Theorem 4.2: the printed hypothesis writes `with ||f||_{Ω_γ, ν}` omitting
  `≤ 1`, which is used in the proof.
* Theorem 4.3: the conclusion `\label{Eq-BS-4.10}` assumes an arbitrary
  non-negative continuous function `μ : [0, 1] → [0, ∞)` while bounding `𝒬_{Ω,μ,ν}(a, r)` only in
  the limit `a → 1⁻`, where the `μ(r)(1 - a)` term vanishes. Taking `f(z) = z • 1` on the unit disk
  with `ν = 1 / 2` and `μ ≡ 100`, `exists_counterexample_thm43_unconstrained_mu` shows that
  `\label{Eq-BS-4.10}` fails at `r = 1 / 4 < R_{𝔻,f}(1 / 2)`; the inequality holds under the
  explicit smallness condition on `μ(r)` in `thm43_hilbert_nuBloch_bohrRogosinski` (and
  unconditionally when `μ(r) = 0`).
-/

public section

namespace Papers.arxiv_2411_04000

open Filter MeasureTheory Metric Set Topology
open scoped ComplexConjugate InnerProductSpace Real

/-! ### Section 1: Cauchy–Schwarz Majorant Lemma and Exact Hilbert-Space Theorems 4.1–4.3 -/

section HilbertBlochTheorems

private lemma hasSum_zeta_two_succ :
    HasSum (fun s : ℕ ↦ (1 : ℝ) / ((s + 1 : ℕ) : ℝ) ^ 2) (π ^ 2 / 6) := by
  simpa [Finset.sum_range_one] using
    (hasSum_nat_add_iff' (f := fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ 2) 1).mpr hasSum_zeta_two

private lemma tsum_succ_le_sqrt_mul_pi_div_sqrt_six {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [CompleteSpace E] {f : ℂ → E} (hf : DifferentiableOn ℂ f (ball 0 1))
    {r M : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (hM : 0 ≤ M)
    (hparse : ∑' s : ℕ,
        ((s + 1 : ℕ) : ℝ) ^ 2 * ‖maclaurinCoeff f (s + 1)‖ ^ 2 * r ^ (2 * (s + 1)) ≤ M) :
    ∑' s : ℕ, ‖maclaurinCoeff f (s + 1)‖ * r ^ (s + 1) ≤ Real.sqrt M * Real.sqrt (π ^ 2 / 6) := by
  have hs1 := (summable_nat_add_iff 1).mpr (summable_norm_maclaurinCoeff_mul_pow hf hr0 hr1)
  have hs2 := summable_sq_mul_norm_maclaurinCoeff_sq_mul_pow hf hr0 hr1
  have hz2 := hasSum_zeta_two_succ
  refine le_of_tendsto hs1.hasSum.tendsto_sum_nat (Eventually.of_forall fun N ↦ ?_)
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range N)
    (fun s : ℕ ↦ ((s + 1 : ℕ) : ℝ) * ‖maclaurinCoeff f (s + 1)‖ * r ^ (s + 1))
    (fun s : ℕ ↦ (1 : ℝ) / ((s + 1 : ℕ) : ℝ))
  have hlhs_eq : ∑ s ∈ Finset.range N,
      (((s + 1 : ℕ) : ℝ) * ‖maclaurinCoeff f (s + 1)‖ * r ^ (s + 1)) *
        (1 / ((s + 1 : ℕ) : ℝ)) =
      ∑ s ∈ Finset.range N, ‖maclaurinCoeff f (s + 1)‖ * r ^ (s + 1) :=
    Finset.sum_congr rfl fun s _ ↦ by
      have hs_ne : ((s + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero s)
      field_simp [hs_ne]
  have hrhs1 : ∑ s ∈ Finset.range N,
      (((s + 1 : ℕ) : ℝ) * ‖maclaurinCoeff f (s + 1)‖ * r ^ (s + 1)) ^ 2 ≤ M := by
    have heq : ∀ s : ℕ,
        (((s + 1 : ℕ) : ℝ) * ‖maclaurinCoeff f (s + 1)‖ * r ^ (s + 1)) ^ 2 =
          ((s + 1 : ℕ) : ℝ) ^ 2 * ‖maclaurinCoeff f (s + 1)‖ ^ 2 * r ^ (2 * (s + 1)) := fun s ↦ by
      rw [mul_pow, mul_pow, ← pow_mul, mul_comm (s + 1) 2]
    simp_rw [heq]
    exact (hs2.sum_le_tsum (Finset.range N) fun _ _ ↦ by positivity).trans hparse
  have hrhs2 : ∑ s ∈ Finset.range N, ((1 : ℝ) / ((s + 1 : ℕ) : ℝ)) ^ 2 ≤ π ^ 2 / 6 := by
    simp_rw [div_pow, one_pow]
    exact (hz2.summable.sum_le_tsum (Finset.range N) fun _ _ ↦ by positivity).trans_eq hz2.tsum_eq
  rw [hlhs_eq] at hcs
  have hsq : (∑ s ∈ Finset.range N, ‖maclaurinCoeff f (s + 1)‖ * r ^ (s + 1)) ^ 2 ≤
      (Real.sqrt M * Real.sqrt (π ^ 2 / 6)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hM, Real.sq_sqrt (by positivity)]
    exact hcs.trans (mul_le_mul hrhs1 hrhs2 (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hM)
  exact (sq_le_sq₀ (Finset.sum_nonneg fun _ _ ↦ by positivity) (by positivity)).mp hsq

private lemma hilbert_nuBloch_parseval_le {K : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K] {Ω : Set ℂ} (hΩo : IsOpen Ω)
    (hΩs : IsSimplyConnected Ω) (hΩ : Ω ≠ Set.univ) (hball : ball (0 : ℂ) 1 ⊆ Ω) {ν : ℝ}
    {f : ℂ → K} (hf : IsNuBlochOn Ω ν f) (hnorm : nuBlochNorm Ω ν f ≤ 1) {r : ℝ} (hr0 : 0 ≤ r)
    (hr1 : r < 1) :
    ∑' s : ℕ, ((s + 1 : ℕ) : ℝ) ^ 2 * ‖maclaurinCoeff f (s + 1)‖ ^ 2 * r ^ (2 * (s + 1)) ≤
      (1 - ‖f 0‖) ^ 2 * blochCircleMoment Ω ν r := by
  have hf_ball : DifferentiableOn ℂ f (ball (0 : ℂ) 1) := hf.differentiableOn.mono hball
  rw [tsum_sq_mul_norm_maclaurinCoeff_eq_circleIntegral hf_ball hr0 hr1, blochCircleMoment_def,
    ← mul_assoc, mul_comm ((1 - ‖f 0‖) ^ 2), mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (div_nonneg (sq_nonneg r) Real.two_pi_pos.le)
  rw [← intervalIntegral.integral_const_mul]
  have hcont_l : Continuous fun θ : ℝ ↦ ‖deriv f (circleMap 0 r θ)‖ ^ 2 :=
    (((hf_ball.deriv isOpen_ball).continuousOn.mono (sphere_subset_ball hr1)).comp_continuous
      (continuous_circleMap 0 r) fun θ ↦ circleMap_mem_sphere 0 hr0 θ).norm.pow 2
  have hcont_r : Continuous fun θ : ℝ ↦
      (1 - ‖f 0‖) ^ 2 * hyperbolicDensity Ω (circleMap 0 r θ) ^ (2 * ν) := by
    have hlam := (continuousOn_hyperbolicDensity hΩo hΩs hΩ).comp_continuous
      (continuous_circleMap 0 r) fun θ ↦ hball (by
        rw [mem_ball_zero_iff, norm_circleMap_zero, abs_of_nonneg hr0]; exact hr1)
    exact continuous_const.mul (hlam.rpow_const fun θ ↦ Or.inl (hyperbolicDensity_pos hΩo hΩs hΩ
      (hball (by rw [mem_ball_zero_iff, norm_circleMap_zero, abs_of_nonneg hr0]; exact hr1))).ne')
  refine intervalIntegral.integral_mono_on Real.two_pi_pos.le
    (hcont_l.intervalIntegrable 0 (2 * π)) (hcont_r.intervalIntegrable 0 (2 * π)) fun θ _ ↦ ?_
  have hz : circleMap 0 r θ ∈ Ω := hball (by
    rw [mem_ball_zero_iff, norm_circleMap_zero, abs_of_nonneg hr0]; exact hr1)
  have hlam_pos := hyperbolicDensity_pos hΩo hΩs hΩ hz
  have hsq := pow_le_pow_left₀ (norm_nonneg _)
    (hf.norm_deriv_le_of_nuBlochNorm_le_one hnorm hz hlam_pos) 2
  rw [mul_pow, ← Real.rpow_natCast (hyperbolicDensity Ω _ ^ ν), ← Real.rpow_mul hlam_pos.le,
    Nat.cast_ofNat, mul_comm ν 2] at hsq
  exact hsq

private lemma exists_minimal_root_Ico {F : ℝ → ℝ} (hcont : ContinuousOn F (Ico 0 1))
    (h0 : F 0 < 0) (hreach : ∃ r₁ ∈ Ioo (0 : ℝ) 1, 0 ≤ F r₁) :
    ∃ R ∈ Ioo (0 : ℝ) 1, F R = 0 ∧ (∀ r ∈ Ico (0 : ℝ) R, F r < 0) ∧
      (∀ r ∈ Icc (0 : ℝ) R, F r ≤ 0) := by
  obtain ⟨r₁, ⟨hr₁0, hr₁1⟩, hr₁_ge⟩ := hreach
  let S : Set ℝ := Icc (0 : ℝ) r₁ ∩ F ⁻¹' Ici 0
  have hcont_sub : ContinuousOn F (Icc 0 r₁) :=
    hcont.mono fun x hx ↦ ⟨hx.1, hx.2.trans_lt hr₁1⟩
  have hS_closed : IsClosed S :=
    hcont_sub.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  have hS_ne : S.Nonempty := ⟨r₁, ⟨hr₁0.le, le_rfl⟩, hr₁_ge⟩
  have hS_bdd : BddBelow S := ⟨0, fun _ hx ↦ hx.1.1⟩
  let R : ℝ := sInf S
  have hR_mem : R ∈ S := hS_closed.csInf_mem hS_ne hS_bdd
  have hR_pos : 0 < R := by
    by_contra hle
    have hR0 : R = 0 := le_antisymm (not_lt.mp hle) hR_mem.1.1
    have hF0 : 0 ≤ F 0 := hR0 ▸ hR_mem.2
    linarith
  have hR_lt1 : R < 1 := hR_mem.1.2.trans_lt hr₁1
  have hlt_below : ∀ r ∈ Ico (0 : ℝ) R, F r < 0 := fun r hr ↦ by
    by_contra hge
    have hmem : r ∈ S := ⟨⟨hr.1, hr.2.le.trans hR_mem.1.2⟩, not_lt.mp hge⟩
    have hle : R ≤ r := csInf_le hS_bdd hmem
    linarith [hr.2]
  have hR_eq : F R = 0 := by
    refine le_antisymm ?_ hR_mem.2
    have hcontR : ContinuousWithinAt F (Iio R) R :=
      (hcont.continuousAt (Ico_mem_nhds hR_pos hR_lt1)).continuousWithinAt
    refine le_of_tendsto hcontR ?_
    filter_upwards [Ioo_mem_nhdsLT hR_pos] with r hr
    exact (hlt_below r ⟨hr.1.le, hr.2⟩).le
  refine ⟨R, ⟨hR_pos, hR_lt1⟩, hR_eq, hlt_below, fun r hr ↦ ?_⟩
  rcases eq_or_lt_of_le hr.2 with rfl | hlt
  · exact hR_eq.le
  · exact (hlt_below r ⟨hr.1, hlt⟩).le

/-- **Minimal root existence for `blochCircleMoment Ω ν r = 6 / π ^ 2`**: if `Ω ⊇ B(0, 1)` is a
proper open simply connected domain and `blochCircleMoment Ω ν` reaches or exceeds `6 / π ^ 2` at
some `r₁ ∈ (0, 1)`, then there exists a smallest root `R ∈ (0, 1)`. -/
theorem exists_minimal_root_blochCircleMoment {Ω : Set ℂ} (hΩo : IsOpen Ω)
    (hΩs : IsSimplyConnected Ω) (hΩ : Ω ≠ Set.univ) (hball : ball (0 : ℂ) 1 ⊆ Ω) (ν : ℝ)
    (hreach : ∃ r₁ ∈ Ioo (0 : ℝ) 1, 6 / π ^ 2 ≤ blochCircleMoment Ω ν r₁) :
    ∃ R ∈ Ioo (0 : ℝ) 1,
      blochCircleMoment Ω ν R = 6 / π ^ 2 ∧
      (∀ r ∈ Ico (0 : ℝ) R, blochCircleMoment Ω ν r < 6 / π ^ 2) ∧
      (∀ r ∈ Icc (0 : ℝ) R, blochCircleMoment Ω ν r ≤ 6 / π ^ 2) := by
  obtain ⟨r₁, hr₁, hge⟩ := hreach
  obtain ⟨R, hR, heq, hlt, hle⟩ := exists_minimal_root_Ico
    (F := fun r ↦ blochCircleMoment Ω ν r - 6 / π ^ 2)
    ((continuousOn_blochCircleMoment hΩo hΩs hΩ hball ν).sub continuousOn_const)
    (by
      rw [blochCircleMoment_zero]
      have : (0 : ℝ) < 6 / π ^ 2 := by positivity
      linarith)
    ⟨r₁, hr₁, sub_nonneg.mpr hge⟩
  exact ⟨R, hR, sub_eq_zero.mp heq, fun r hr ↦ sub_neg.mp (hlt r hr),
    fun r hr ↦ sub_nonpos.mp (hle r hr)⟩

/-- **Hilbert-space Bloch–Bohr inequality on proper simply connected domains**: for a complex
Hilbert space `K`, proper open simply connected `Ω ⊇ B(0, 1)`, `f ∈ IsNuBlochOn Ω ν` with
`nuBlochNorm Ω ν f ≤ 1`, and `0 ≤ r < 1` satisfying `blochCircleMoment Ω ν r ≤ 6 / π ^ 2`, we have
`opBohrMajorant f r ≤ 1`. -/
theorem thm41_hilbert_nuBloch_bohr {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] {Ω : Set ℂ} (hΩo : IsOpen Ω) (hΩs : IsSimplyConnected Ω) (hΩ : Ω ≠ Set.univ)
    (hball : ball (0 : ℂ) 1 ⊆ Ω) {ν : ℝ} {f : ℂ → K} (hf : IsNuBlochOn Ω ν f)
    (hnorm : nuBlochNorm Ω ν f ≤ 1) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hmom : blochCircleMoment Ω ν r ≤ 6 / π ^ 2) :
    opBohrMajorant f r ≤ 1 := by
  have hf_ball : DifferentiableOn ℂ f (ball (0 : ℂ) 1) := hf.differentiableOn.mono hball
  have ha1 : 0 ≤ 1 - ‖f 0‖ := by
    have := nuBlochSeminorm_nonneg Ω ν f; rw [nuBlochNorm_def] at hnorm; linarith
  have htail := tsum_succ_le_sqrt_mul_pi_div_sqrt_six hf_ball hr0 hr1
    (mul_nonneg (sq_nonneg _) (blochCircleMoment_nonneg Ω ν r))
    (hilbert_nuBloch_parseval_le hΩo hΩs hΩ hball hf hnorm hr0 hr1)
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq ha1] at htail
  have hprod : Real.sqrt (blochCircleMoment Ω ν r) * Real.sqrt (π ^ 2 / 6) ≤ 1 := by
    rw [← Real.sqrt_mul (blochCircleMoment_nonneg Ω ν r)]
    refine Real.sqrt_le_one.mpr ((mul_le_mul_of_nonneg_right hmom (by positivity)).trans_eq ?_)
    field_simp [Real.pi_ne_zero]
  rw [opBohrMajorant_eq_norm_zero_add_tsum hf_ball hr0 hr1]
  nlinarith [mul_le_of_le_one_right ha1 hprod]

/-- **Scalar-times-identity operator corollary** on proper simply connected domains `Ω ⊇ B(0, 1)`.
-/
theorem thm41_scalarOp_nuBloch_bohr {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [Nontrivial H] {Ω : Set ℂ} (hΩo : IsOpen Ω) (hΩs : IsSimplyConnected Ω) (hΩ : Ω ≠ Set.univ)
    (hball : ball (0 : ℂ) 1 ⊆ Ω) {ν : ℝ} {g : ℂ → ℂ} {f : ℂ → H →L[ℂ] H}
    (hfg : ∀ z ∈ Ω, f z = g z • (1 : H →L[ℂ] H)) (hf : IsNuBlochOn Ω ν f)
    (hnorm : nuBlochNorm Ω ν f ≤ 1) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hmom : blochCircleMoment Ω ν r ≤ 6 / π ^ 2) :
    opBohrMajorant f r ≤ 1 := by
  obtain ⟨hg, hnorm_g, hmaj⟩ := scalarOp_nuBloch_reduction hΩo hball hfg hf hnorm r
  rw [hmaj]
  exact thm41_hilbert_nuBloch_bohr hΩo hΩs hΩ hball hg hnorm_g hr0 hr1 hmom

/-- **Existence and uniqueness of the root `R ∈ (0, 1)` of `shiftedDiskBlochEq γ ν R = 0`**
for `0 ≤ γ < 1` and `0 < ν`. -/
theorem existsUnique_root_shiftedDiskBlochEq {γ ν : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hν : 0 < ν) :
    ∃! R : ℝ, R ∈ Ioo (0 : ℝ) 1 ∧ shiftedDiskBlochEq γ ν R = 0 := by
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ1
  have h2ν : 0 < 2 * ν := by linarith
  have hstrict : StrictMonoOn (shiftedDiskBlochEq γ ν) (Icc 0 1) := by
    intro a ha b hb hab
    rw [shiftedDiskBlochEq_def, shiftedDiskBlochEq_def]
    have hpos : 0 < (1 - γ) ^ (2 * ν) * π ^ 2 :=
      mul_pos (Real.rpow_pos_of_pos h1γ _) (sq_pos_of_pos Real.pi_pos)
    have h1 : (1 - γ) ^ (2 * ν) * a ^ 2 * π ^ 2 < (1 - γ) ^ (2 * ν) * b ^ 2 * π ^ 2 := by
      have : a ^ 2 < b ^ 2 := by nlinarith [ha.1]
      nlinarith
    have h2 : (1 - ((1 - γ) * b + γ) ^ 2) ^ (2 * ν) < (1 - ((1 - γ) * a + γ) ^ 2) ^ (2 * ν) := by
      have ha_nn : 0 ≤ (1 - γ) * a + γ := by nlinarith [ha.1]
      have hb_le : (1 - γ) * b + γ ≤ 1 := by nlinarith [hb.2]
      have hab_lin : (1 - γ) * a + γ < (1 - γ) * b + γ := by nlinarith
      exact Real.rpow_lt_rpow (by nlinarith) (by nlinarith) h2ν
    linarith
  have hcont : ContinuousOn (shiftedDiskBlochEq γ ν) (Icc 0 1) := by
    refine Continuous.continuousOn ?_
    rw [show shiftedDiskBlochEq γ ν = fun r : ℝ ↦
        (1 - γ) ^ (2 * ν) * r ^ 2 * π ^ 2 - 6 * (1 - ((1 - γ) * r + γ) ^ 2) ^ (2 * ν) from
      funext (shiftedDiskBlochEq_def γ ν)]
    have hbase : Continuous fun r : ℝ ↦ 1 - ((1 - γ) * r + γ) ^ 2 := by fun_prop
    exact (by fun_prop : Continuous fun r : ℝ ↦ (1 - γ) ^ (2 * ν) * r ^ 2 * π ^ 2).sub
      (continuous_const.mul (hbase.rpow_const fun _ ↦ Or.inr h2ν.le))
  have h0 : shiftedDiskBlochEq γ ν 0 < 0 := by
    rw [shiftedDiskBlochEq_def]
    have hrp : 0 < (1 - γ ^ 2) ^ (2 * ν) := Real.rpow_pos_of_pos (by nlinarith) _
    simp only [zero_pow two_ne_zero, mul_zero, zero_mul, zero_add, zero_sub]; linarith
  have h1 : 0 < shiftedDiskBlochEq γ ν 1 := by
    rw [shiftedDiskBlochEq_def, show (1 - γ) * 1 + γ = 1 by ring, one_pow, sub_self,
      Real.zero_rpow h2ν.ne', mul_zero, sub_zero, mul_one]
    exact mul_pos (Real.rpow_pos_of_pos h1γ _) (sq_pos_of_pos Real.pi_pos)
  obtain ⟨R, hR_icc, hR_eq⟩ := intermediate_value_Icc zero_le_one hcont ⟨h0.le, h1.le⟩
  have hR_pos : 0 < R := lt_of_le_of_ne hR_icc.1 fun h ↦ by rw [← h] at hR_eq; linarith
  have hR_lt1 : R < 1 := lt_of_le_of_ne hR_icc.2 fun h ↦ by rw [h] at hR_eq; linarith
  exact ⟨R, ⟨⟨hR_pos, hR_lt1⟩, hR_eq⟩, fun R' ⟨hR'_ioo, hR'_eq⟩ ↦
    hstrict.injOn ⟨hR'_ioo.1.le, hR'_ioo.2.le⟩ hR_icc (hR'_eq.trans hR_eq.symm)⟩

/-- **Hilbert-space Bloch–Bohr inequality on shifted disks `shiftedDisk γ`**: for `0 ≤ γ < 1`,
`0 < ν`, a complex Hilbert space `K`, `f ∈ IsNuBlochOn (shiftedDisk γ) ν` with
`nuBlochNorm (shiftedDisk γ) ν f ≤ 1`, and `0 ≤ r < 1` satisfying `shiftedDiskBlochEq γ ν r ≤ 0`,
we have `opBohrMajorant f r ≤ 1`. -/
theorem thm42_hilbert_shiftedDisk_nuBloch_bohr {K : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K] {γ ν : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hν : 0 < ν)
    {f : ℂ → K} (hf : IsNuBlochOn (shiftedDisk γ) ν f)
    (hnorm : nuBlochNorm (shiftedDisk γ) ν f ≤ 1) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hN : shiftedDiskBlochEq γ ν r ≤ 0) :
    opBohrMajorant f r ≤ 1 := by
  have hlin_nn : 0 ≤ (1 - γ) * r + γ := by nlinarith
  have hlin_lt : (1 - γ) * r + γ < 1 := by nlinarith
  have hden_rp : 0 < (1 - ((1 - γ) * r + γ) ^ 2) ^ (2 * ν) :=
    Real.rpow_pos_of_pos (by nlinarith) _
  have hmom_le : blochCircleMoment (shiftedDisk γ) ν r ≤ 6 / π ^ 2 := by
    refine (blochCircleMoment_shiftedDisk_le hγ0 hγ1 hν hr0 hr1).trans ?_
    rw [shiftedDiskBlochEq_def] at hN
    rw [mul_div_assoc', div_le_div_iff₀ hden_rp (sq_pos_of_pos Real.pi_pos)]
    linarith
  exact thm41_hilbert_nuBloch_bohr (isOpen_shiftedDisk γ) (isSimplyConnected_shiftedDisk hγ1)
    (shiftedDisk_ne_univ γ) (ball_zero_one_subset_shiftedDisk hγ0 hγ1) hf hnorm hr0 hr1 hmom_le

/-- **Scalar-times-identity shifted-disk Bloch–Bohr corollary**: for `f(z) = g(z) • 1` on
`shiftedDisk γ` with `nuBlochNorm (shiftedDisk γ) ν f ≤ 1` and `shiftedDiskBlochEq γ ν r ≤ 0`,
`opBohrMajorant f r ≤ 1`. -/
theorem thm42_scalarOp_shiftedDisk_nuBloch_bohr {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [Nontrivial H] {γ ν : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hν : 0 < ν)
    {g : ℂ → ℂ} {f : ℂ → H →L[ℂ] H} (hfg : ∀ z ∈ shiftedDisk γ, f z = g z • (1 : H →L[ℂ] H))
    (hf : IsNuBlochOn (shiftedDisk γ) ν f) (hnorm : nuBlochNorm (shiftedDisk γ) ν f ≤ 1)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (hN : shiftedDiskBlochEq γ ν r ≤ 0) :
    opBohrMajorant f r ≤ 1 := by
  obtain ⟨hg, hnorm_g, hmaj⟩ := scalarOp_nuBloch_reduction (isOpen_shiftedDisk γ)
    (ball_zero_one_subset_shiftedDisk hγ0 hγ1) hfg hf hnorm r
  rw [hmaj]
  exact thm42_hilbert_shiftedDisk_nuBloch_bohr hγ0 hγ1 hν hg hnorm_g hr0 hr1 hN

/-- **Minimal root existence for `H_{Ω, ν}(r) = 2 π blochCircleMoment Ω ν r - 3 / π = 0`**. -/
theorem exists_minimal_root_blochRogosinskiEq {Ω : Set ℂ} (hΩo : IsOpen Ω)
    (hΩs : IsSimplyConnected Ω) (hΩ : Ω ≠ Set.univ) (hball : ball (0 : ℂ) 1 ⊆ Ω) (ν : ℝ)
    (hreach : ∃ r₁ ∈ Ioo (0 : ℝ) 1, 3 / π ≤ 2 * π * blochCircleMoment Ω ν r₁) :
    ∃ R ∈ Ioo (0 : ℝ) 1,
      2 * π * blochCircleMoment Ω ν R - 3 / π = 0 ∧
      (∀ r ∈ Ico (0 : ℝ) R, 2 * π * blochCircleMoment Ω ν r - 3 / π < 0) ∧
      (∀ r ∈ Icc (0 : ℝ) R, 2 * π * blochCircleMoment Ω ν r - 3 / π ≤ 0) := by
  obtain ⟨r₁, hr₁, hge⟩ := hreach
  exact exists_minimal_root_Ico
    (F := fun r ↦ 2 * π * blochCircleMoment Ω ν r - 3 / π)
    ((continuousOn_const.mul (continuousOn_blochCircleMoment hΩo hΩs hΩ hball ν)).sub
      continuousOn_const)
    (by rw [blochCircleMoment_zero, mul_zero, zero_sub]
        have : (0 : ℝ) < 3 / π := by positivity
        linarith)
    ⟨r₁, hr₁, sub_nonneg.mpr hge⟩

/-- **Hilbert-space Bloch–Bohr–Rogosinski inequality with bounded area weight `μ`**: for a complex
Hilbert space `K`, proper open simply connected `Ω ⊇ B(0, 1)`, `f ∈ IsNuBlochOn Ω ν` with
`nuBlochNorm Ω ν f ≤ 1`, `z ∈ B(0, 1)` with `‖z‖ = r`, and `0 ≤ μ r` satisfying
`2 √(blochCircleMoment Ω ν r) √(π²/6) + μ r * ∫_{B(0,r)} λ_Ω(w)^{2ν} dA(w) ≤ 1`, we have
`‖f z‖ + (∑' s, ‖maclaurinCoeff f (s + 1)‖ * r ^ (s + 1)) + μ r * planarDerivArea f r ≤ 1`. -/
theorem thm43_hilbert_nuBloch_bohrRogosinski {K : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K] {Ω : Set ℂ} (hΩo : IsOpen Ω)
    (hΩs : IsSimplyConnected Ω) (hΩ : Ω ≠ Set.univ) (hball : ball (0 : ℂ) 1 ⊆ Ω) {ν : ℝ}
    {f : ℂ → K} (hf : IsNuBlochOn Ω ν f) (hnorm : nuBlochNorm Ω ν f ≤ 1)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) {r : ℝ} (hzr : ‖z‖ = r) {μ : ℝ → ℝ} (hμ0 : 0 ≤ μ r)
    (hcond : 2 * Real.sqrt (blochCircleMoment Ω ν r) * Real.sqrt (π ^ 2 / 6) +
        μ r * (∫ w in ball (0 : ℂ) r, hyperbolicDensity Ω w ^ (2 * ν)) ≤ 1) :
    ‖f z‖ + (∑' s : ℕ, ‖maclaurinCoeff f (s + 1)‖ * r ^ (s + 1)) +
        μ r * planarDerivArea f r ≤ 1 := by
  have hr0 : 0 ≤ r := hzr ▸ norm_nonneg z
  have hr1 : r < 1 := hzr ▸ mem_ball_zero_iff.mp hz
  have hf_ball : DifferentiableOn ℂ f (ball (0 : ℂ) 1) := hf.differentiableOn.mono hball
  have ha1 : 0 ≤ 1 - ‖f 0‖ := by
    have := nuBlochSeminorm_nonneg Ω ν f; rw [nuBlochNorm_def] at hnorm; linarith
  have htail := tsum_succ_le_sqrt_mul_pi_div_sqrt_six hf_ball hr0 hr1
    (mul_nonneg (sq_nonneg _) (blochCircleMoment_nonneg Ω ν r))
    (hilbert_nuBloch_parseval_le hΩo hΩs hΩ hball hf hnorm hr0 hr1)
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq ha1] at htail
  have harea : planarDerivArea f r ≤
      (1 - ‖f 0‖) ^ 2 * ∫ w in ball (0 : ℂ) r, hyperbolicDensity Ω w ^ (2 * ν) := by
    rw [planarDerivArea_def, ← integral_const_mul]
    have hsub_cb : closedBall (0 : ℂ) r ⊆ Ω := (closedBall_subset_ball hr1).trans hball
    have hint_l : IntegrableOn (fun w : ℂ ↦ ‖deriv f w‖ ^ 2) (ball (0 : ℂ) r) volume :=
      ((((hf_ball.deriv isOpen_ball).continuousOn.mono (closedBall_subset_ball hr1)).norm.pow
        2).integrableOn_compact (isCompact_closedBall 0 r)).mono_set ball_subset_closedBall
    have hint_r : IntegrableOn (fun w : ℂ ↦ (1 - ‖f 0‖) ^ 2 * hyperbolicDensity Ω w ^ (2 * ν))
        (ball (0 : ℂ) r) volume :=
      ((continuousOn_const.mul
        (((continuousOn_hyperbolicDensity hΩo hΩs hΩ).mono hsub_cb).rpow_const fun w hw ↦
          Or.inl (hyperbolicDensity_pos hΩo hΩs hΩ (hsub_cb hw)).ne')).integrableOn_compact
        (isCompact_closedBall 0 r)).mono_set ball_subset_closedBall
    refine setIntegral_mono_on hint_l hint_r isOpen_ball.measurableSet fun w hw ↦ ?_
    have hw_om : w ∈ Ω := hball (ball_subset_ball hr1.le hw)
    have hlam_pos := hyperbolicDensity_pos hΩo hΩs hΩ hw_om
    have hsq := pow_le_pow_left₀ (norm_nonneg _)
      (hf.norm_deriv_le_of_nuBlochNorm_le_one hnorm hw_om hlam_pos) 2
    rw [mul_pow, ← Real.rpow_natCast (hyperbolicDensity Ω _ ^ ν), ← Real.rpow_mul hlam_pos.le,
      Nat.cast_ofNat, mul_comm ν 2] at hsq
    exact hsq
  have hfz : ‖f z‖ ≤ ‖f 0‖ + ∑' s : ℕ, ‖maclaurinCoeff f (s + 1)‖ * r ^ (s + 1) := by
    have h1 := norm_apply_le_opBohrMajorant hf_ball hz
    rwa [hzr, opBohrMajorant_eq_norm_zero_add_tsum hf_ball hr0 hr1] at h1
  have harea_nn : 0 ≤ ∫ w in ball (0 : ℂ) r, hyperbolicDensity Ω w ^ (2 * ν) :=
    setIntegral_nonneg isOpen_ball.measurableSet fun w _ ↦
      Real.rpow_nonneg (hyperbolicDensity_nonneg Ω w) _
  have hsq_le : (1 - ‖f 0‖) ^ 2 ≤ 1 - ‖f 0‖ := by nlinarith [norm_nonneg (f 0)]
  have hmu_le : μ r * planarDerivArea f r ≤
      (1 - ‖f 0‖) * (μ r * ∫ w in ball (0 : ℂ) r, hyperbolicDensity Ω w ^ (2 * ν)) := by
    calc μ r * planarDerivArea f r
        ≤ μ r * ((1 - ‖f 0‖) ^ 2 * ∫ w in ball (0 : ℂ) r, hyperbolicDensity Ω w ^ (2 * ν)) :=
          mul_le_mul_of_nonneg_left harea hμ0
      _ = (1 - ‖f 0‖) ^ 2 * (μ r * ∫ w in ball (0 : ℂ) r, hyperbolicDensity Ω w ^ (2 * ν)) := by
          ring
      _ ≤ (1 - ‖f 0‖) * (μ r * ∫ w in ball (0 : ℂ) r, hyperbolicDensity Ω w ^ (2 * ν)) :=
          mul_le_mul_of_nonneg_right hsq_le (mul_nonneg hμ0 harea_nn)
  nlinarith [mul_le_of_le_one_right ha1 hcond]

/-- **Unconditional `μ = 0` Bloch–Bohr–Rogosinski corollary**: when `2 π M(r) - 3 / π ≤ 0`, any
Hilbert-valued `f ∈ IsNuBlochOn Ω ν` with `nuBlochNorm Ω ν f ≤ 1` satisfies
`‖f z‖ + ∑' s, ‖maclaurinCoeff f (s + 1)‖ * r ^ (s + 1) ≤ 1` for `‖z‖ = r`. -/
theorem thm43_hilbert_nuBloch_bohrRogosinski_mu_zero {K : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K] {Ω : Set ℂ} (hΩo : IsOpen Ω)
    (hΩs : IsSimplyConnected Ω) (hΩ : Ω ≠ Set.univ) (hball : ball (0 : ℂ) 1 ⊆ Ω) {ν : ℝ}
    {f : ℂ → K} (hf : IsNuBlochOn Ω ν f) (hnorm : nuBlochNorm Ω ν f ≤ 1)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) {r : ℝ} (hzr : ‖z‖ = r)
    (hH : 2 * π * blochCircleMoment Ω ν r - 3 / π ≤ 0) :
    ‖f z‖ + ∑' s : ℕ, ‖maclaurinCoeff f (s + 1)‖ * r ^ (s + 1) ≤ 1 := by
  have hcond : 2 * Real.sqrt (blochCircleMoment Ω ν r) * Real.sqrt (π ^ 2 / 6) +
      (0 : ℝ) * (∫ w in ball (0 : ℂ) r, hyperbolicDensity Ω w ^ (2 * ν)) ≤ 1 := by
    rw [zero_mul, add_zero, mul_assoc, ← Real.sqrt_mul (blochCircleMoment_nonneg Ω ν r)]
    have hmom : blochCircleMoment Ω ν r ≤ 3 / (2 * π ^ 2) := by
      rw [le_div_iff₀ (by positivity)]
      have h2 := (le_div_iff₀ Real.pi_pos).mp (sub_nonpos.mp hH)
      linarith
    have hle : blochCircleMoment Ω ν r * (π ^ 2 / 6) ≤ 1 / 4 :=
      (mul_le_mul_of_nonneg_right hmom (by positivity)).trans_eq (by
        field_simp [Real.pi_ne_zero]; ring)
    have hsq : Real.sqrt (blochCircleMoment Ω ν r * (π ^ 2 / 6)) ≤ 1 / 2 := by
      rw [show (1 / 2 : ℝ) = Real.sqrt ((1 / 2) ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_le_sqrt (by linarith)
    linarith
  simpa using thm43_hilbert_nuBloch_bohrRogosinski hΩo hΩs hΩ hball hf hnorm hz hzr
    (μ := fun _ ↦ 0) le_rfl hcond

/-- **Scalar-times-identity operator Bloch–Bohr–Rogosinski corollary**: for `f(z) = g(z) • 1` on a
proper open simply connected domain `Ω ⊇ B(0, 1)` with `nuBlochNorm Ω ν f ≤ 1`, `z ∈ B(0, 1)` with
`‖z‖ = r`, and `0 ≤ μ r` satisfying
`2 √(blochCircleMoment Ω ν r) √(π²/6) + μ r * ∫_{B(0,r)} λ_Ω(w)^{2ν} dA(w) ≤ 1`, we have
`‖f z‖ + (∑' s, ‖maclaurinCoeff f (s + 1)‖ * r ^ (s + 1)) + μ r * planarDerivArea f r ≤ 1`. -/
theorem thm43_scalarOp_nuBloch_bohrRogosinski {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [Nontrivial H] {Ω : Set ℂ} (hΩo : IsOpen Ω)
    (hΩs : IsSimplyConnected Ω) (hΩ : Ω ≠ Set.univ) (hball : ball (0 : ℂ) 1 ⊆ Ω) {ν : ℝ}
    {g : ℂ → ℂ} {f : ℂ → H →L[ℂ] H} (hfg : ∀ z ∈ Ω, f z = g z • (1 : H →L[ℂ] H))
    (hf : IsNuBlochOn Ω ν f) (hnorm : nuBlochNorm Ω ν f ≤ 1)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) {r : ℝ} (hzr : ‖z‖ = r) {μ : ℝ → ℝ} (hμ0 : 0 ≤ μ r)
    (hcond : 2 * Real.sqrt (blochCircleMoment Ω ν r) * Real.sqrt (π ^ 2 / 6) +
        μ r * (∫ w in ball (0 : ℂ) r, hyperbolicDensity Ω w ^ (2 * ν)) ≤ 1) :
    ‖f z‖ + (∑' s : ℕ, ‖maclaurinCoeff f (s + 1)‖ * r ^ (s + 1)) +
        μ r * planarDerivArea f r ≤ 1 := by
  obtain ⟨hg, hnorm_g, _⟩ := scalarOp_nuBloch_reduction hΩo hball hfg hf hnorm r
  have hr1 : r < 1 := hzr ▸ mem_ball_zero_iff.mp hz
  have heq_f : EqOn f (fun w ↦ g w • (1 : H →L[ℂ] H)) Ω := fun w hw ↦ hfg w hw
  have hfz : ‖f z‖ = ‖g z‖ := by
    rw [hfg z (hball hz), norm_smul,
      show (1 : H →L[ℂ] H) = ContinuousLinearMap.id ℂ H from rfl,
      ContinuousLinearMap.norm_id, mul_one]
  have htail : (∑' s : ℕ, ‖maclaurinCoeff f (s + 1)‖ * r ^ (s + 1)) =
      ∑' s : ℕ, ‖maclaurinCoeff g (s + 1)‖ * r ^ (s + 1) := by
    refine tsum_congr fun s ↦ ?_
    rw [maclaurinCoeff_congr (heq_f.mono hball) (s + 1),
      maclaurinCoeff_smul_const (hg.differentiableOn.mono hball) (1 : H →L[ℂ] H) (s + 1),
      norm_smul, show (1 : H →L[ℂ] H) = ContinuousLinearMap.id ℂ H from rfl,
      ContinuousLinearMap.norm_id, mul_one]
  have harea : planarDerivArea f r = planarDerivArea g r := by
    rw [planarDerivArea_def, planarDerivArea_def]
    refine setIntegral_congr_fun isOpen_ball.measurableSet fun w hw ↦ ?_
    have hw_om : w ∈ Ω := hball (ball_subset_ball hr1.le hw)
    have h1 : deriv f w = deriv (fun u ↦ g u • (1 : H →L[ℂ] H)) w :=
      (eventuallyEq_of_mem (hΩo.mem_nhds hw_om) heq_f).deriv_eq
    rw [h1, ((hg.differentiableOn.differentiableAt (hΩo.mem_nhds hw_om)).hasDerivAt.smul_const
      (1 : H →L[ℂ] H)).deriv, norm_smul,
      show (1 : H →L[ℂ] H) = ContinuousLinearMap.id ℂ H from rfl,
      ContinuousLinearMap.norm_id, mul_one]
  rw [hfz, htail, harea]
  exact thm43_hilbert_nuBloch_bohrRogosinski hΩo hΩs hΩ hball hg hnorm_g hz hzr hμ0 hcond

end HilbertBlochTheorems

/-! ### Section 2: Explicit Counterexamples for Operator Parseval and Unconstrained `μ` -/

section BlochCounterexamples

private lemma poly_sos_bloch_fin5 (k : Fin 5) {y : ℝ} (hy0 : 0 ≤ y) :
    ((k.val + 1 : ℕ) : ℝ) * (1 - y) * y ^ k.val ≤ 1 := by
  fin_cases k
  · simp only [zero_add, Nat.cast_one, one_mul, pow_zero, mul_one]; linarith
  · simp only [Nat.reduceAdd, Nat.cast_ofNat, pow_one]; nlinarith [sq_nonneg (2 * y - 1)]
  · simp only [Nat.reduceAdd, Nat.cast_ofNat]
    nlinarith [mul_nonneg (sq_nonneg (3 * y - 2)) (show 0 ≤ 9 * y + 3 by linarith)]
  · simp only [Nat.reduceAdd, Nat.cast_ofNat]
    nlinarith [mul_nonneg (sq_nonneg (4 * y - 3))
      (show 0 ≤ 16 * y ^ 2 + 8 * y + 3 by nlinarith [sq_nonneg y])]
  · simp only [Nat.reduceAdd, Nat.cast_ofNat]
    nlinarith [mul_nonneg (sq_nonneg (5 * y - 4))
      (show 0 ≤ 125 * y ^ 3 + 75 * y ^ 2 + 40 * y + 16 by positivity)]

/-- **Explicit `ℂ⁵` counterexample to the unadjusted operator-valued Bloch–Bohr theorems**:
on `H = EuclideanSpace ℂ (Fin 5)`, `Ω = shiftedDisk 0 = B(0, 1)`, and `ν = 1 / 2`, the diagonal
polynomial operator `f(z) = diag(z, z²/√2, z³/√3, z⁴/2, z⁵/√5)` belongs to
`IsBoundedHolomorphicOn (ball 0 1)` and `IsNuBlochOn (ball 0 1) (1 / 2)` with
`nuBlochNorm (ball 0 1) (1 / 2) f ≤ 1`, while at `r = 3 / 5` we have
`blochCircleMoment (ball 0 1) (1 / 2) (3 / 5) < 6 / π ^ 2` and
`shiftedDiskBlochEq 0 (1 / 2) (3 / 5) < 0`, yet `1 < opBohrMajorant f (3 / 5)`. -/
theorem exists_counterexample_thm41_thm42_finFive :
    ∃ f : ℂ → EuclideanSpace ℂ (Fin 5) →L[ℂ] EuclideanSpace ℂ (Fin 5),
      IsBoundedHolomorphicOn (shiftedDisk 0) f ∧
      IsNuBlochOn (shiftedDisk 0) (1 / 2) f ∧
      nuBlochNorm (shiftedDisk 0) (1 / 2) f ≤ 1 ∧
      blochCircleMoment (shiftedDisk 0) (1 / 2) (3 / 5) < 6 / π ^ 2 ∧
      shiftedDiskBlochEq 0 (1 / 2) (3 / 5) < 0 ∧
      1 < opBohrMajorant f (3 / 5) := by
  let H := EuclideanSpace ℂ (Fin 5)
  let b := EuclideanSpace.basisFun (Fin 5) ℂ
  let e : Fin 5 → H := fun k ↦ b k
  have horth : Orthonormal ℂ e := b.orthonormal
  have horth_inner : ∀ i j : Fin 5, ⟪e i, e j⟫_ℂ = if i = j then 1 else 0 := fun i j ↦ by
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte, inner_self_eq_norm_sq_to_K, horth.1 i]
      norm_num
    · simp only [hij, ↓reduceIte, horth.2 hij]
  let P : Fin 5 → H →L[ℂ] H := fun k ↦ (innerSL ℂ (e k)).smulRight (e k)
  let c : Fin 5 → ℝ := fun k ↦ (Real.sqrt ((k.val + 1 : ℕ) : ℝ))⁻¹
  let f : ℂ → H →L[ℂ] H := fun z ↦ ∑ k : Fin 5, (((c k : ℝ) : ℂ) * z ^ (k.val + 1)) • P k
  have hP_apply : ∀ (k : Fin 5) (x : H), P k x = ⟪e k, x⟫_ℂ • e k := fun _ _ ↦ rfl
  have hP_norm : ∀ k : Fin 5, ‖P k‖ = 1 := fun k ↦ by
    refine le_antisymm (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_) ?_
    · rw [one_mul, hP_apply, norm_smul, horth.1 k, mul_one]
      exact (norm_inner_le_norm (e k) x).trans_eq (by rw [horth.1 k, one_mul])
    · have hPe : ‖P k (e k)‖ = 1 := by
        rw [hP_apply, horth_inner k k]
        simp [horth.1 k]
      have hle := (P k).le_opNorm (e k)
      rwa [hPe, horth.1 k, mul_one] at hle
  have hdiag_norm_le : ∀ (a : Fin 5 → ℂ) {M : ℝ} (hM : 0 ≤ M),
      (∀ k : Fin 5, ‖a k‖ ≤ M) → ‖∑ k : Fin 5, a k • P k‖ ≤ M := fun a M hM ha ↦ by
    refine ContinuousLinearMap.opNorm_le_bound _ hM fun x ↦ ?_
    rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg hM (norm_nonneg x)), mul_pow]
    have happ : (∑ k : Fin 5, a k • P k) x = ∑ k : Fin 5, (a k * ⟪e k, x⟫_ℂ) • e k := by
      rw [sum_apply]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [smul_apply, hP_apply, smul_smul]
    have hpyth : ‖∑ k : Fin 5, (a k * ⟪e k, x⟫_ℂ) • e k‖ ^ 2 =
        ∑ k : Fin 5, ‖a k * ⟪e k, x⟫_ℂ‖ ^ 2 := by
      have hin : ⟪∑ j : Fin 5, (a j * ⟪e j, x⟫_ℂ) • e j,
          ∑ k : Fin 5, (a k * ⟪e k, x⟫_ℂ) • e k⟫_ℂ =
          ∑ j : Fin 5, ((‖a j * ⟪e j, x⟫_ℂ‖ : ℂ) ^ 2) := by
        rw [sum_inner]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [inner_sum]
        have hterm : ∀ k ∈ (Finset.univ : Finset (Fin 5)),
            ⟪(a j * ⟪e j, x⟫_ℂ) • e j, (a k * ⟪e k, x⟫_ℂ) • e k⟫_ℂ =
              if j = k then (‖a j * ⟪e j, x⟫_ℂ‖ : ℂ) ^ 2 else 0 := fun k _ ↦ by
          rw [inner_smul_left, inner_smul_right, horth_inner j k]
          split_ifs with hjk
          · subst hjk; rw [mul_one, Complex.conj_mul']
          · simp
        rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq]
        simp
      have hre : ‖∑ k : Fin 5, (a k * ⟪e k, x⟫_ℂ) • e k‖ ^ 2 =
          (⟪∑ j : Fin 5, (a j * ⟪e j, x⟫_ℂ) • e j,
            ∑ k : Fin 5, (a k * ⟪e k, x⟫_ℂ) • e k⟫_ℂ).re := by
        rw [← RCLike.re_to_complex, inner_self_eq_norm_sq]
      rw [hre, hin, Complex.re_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      exact_mod_cast (rfl : ‖a j * ⟪e j, x⟫_ℂ‖ ^ 2 = ‖a j * ⟪e j, x⟫_ℂ‖ ^ 2)
    rw [happ, hpyth, ← b.sum_sq_norm_inner_right x, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    rw [norm_mul, mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (ha k) 2) (sq_nonneg _)
  have hf_diff : DifferentiableOn ℂ f (ball (0 : ℂ) 1) :=
    DifferentiableOn.fun_sum fun k _ ↦
      ((differentiableOn_const _).mul (differentiableOn_id.pow (k.val + 1))).smul_const (P k)
  have hf_deriv : ∀ z : ℂ, deriv f z =
      ∑ k : Fin 5, ((Real.sqrt ((k.val + 1 : ℕ) : ℝ) : ℂ) * z ^ k.val) • P k := fun z ↦ by
    have hterm : ∀ k : Fin 5,
        HasDerivAt (fun w : ℂ ↦ (((c k : ℝ) : ℂ) * w ^ (k.val + 1)) • P k)
          (((Real.sqrt ((k.val + 1 : ℕ) : ℝ) : ℂ) * z ^ k.val) • P k) z := fun k ↦ by
      have hd1 := (hasDerivAt_pow (k.val + 1) z).const_mul ((c k : ℝ) : ℂ)
      have hcoef : ((c k : ℝ) : ℂ) * ((k.val + 1 : ℕ) : ℂ) =
          (Real.sqrt ((k.val + 1 : ℕ) : ℝ) : ℂ) := by
        have hpos : (0 : ℝ) < ((k.val + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos k.val)
        have hr : c k * ((k.val + 1 : ℕ) : ℝ) = Real.sqrt ((k.val + 1 : ℕ) : ℝ) := by
          dsimp [c]
          rw [inv_mul_eq_div, div_eq_iff (Real.sqrt_ne_zero'.mpr hpos), Real.mul_self_sqrt hpos.le]
        exact_mod_cast hr
      refine (hd1.smul_const (P k)).congr_deriv ?_
      rw [Nat.add_sub_cancel, ← mul_assoc, hcoef]
    exact (HasDerivAt.fun_sum fun k _ ↦ hterm k).deriv
  have hf_bdd : IsBoundedHolomorphicOn (shiftedDisk 0) f := by
    rw [shiftedDisk_zero]
    refine ⟨hf_diff, 1, fun z hz ↦ hdiag_norm_le _ zero_le_one fun k ↦ ?_⟩
    have hc_le : c k ≤ 1 := inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr
      (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le k.val)))
    rw [norm_mul, Complex.norm_of_nonneg (by dsimp [c]; positivity), norm_pow]
    have hz1 : ‖z‖ ^ (k.val + 1) ≤ 1 := pow_le_one₀ (norm_nonneg z) (mem_ball_zero_iff.mp hz).le
    nlinarith [pow_nonneg (norm_nonneg z) (k.val + 1)]
  have hderiv_bd : ∀ z ∈ ball (0 : ℂ) 1,
      ‖deriv f z‖ / hyperbolicDensity (ball (0 : ℂ) 1) z ^ (1 / 2 : ℝ) ≤ 1 := fun z hz ↦ by
    have h1z : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [mem_ball_zero_iff.mp hz, norm_nonneg z]
    rw [hyperbolicDensity_ball_zero_one hz, one_div, Real.inv_rpow h1z.le, div_inv_eq_mul,
      hf_deriv z]
    have hnorm_le : ‖∑ k : Fin 5, ((Real.sqrt ((k.val + 1 : ℕ) : ℝ) : ℂ) * z ^ k.val) • P k‖ ≤
        (1 - ‖z‖ ^ 2) ^ (-(1 / 2 : ℝ)) := by
      refine hdiag_norm_le _ (Real.rpow_nonneg h1z.le _) fun k ↦ ?_
      rw [norm_mul, Complex.norm_of_nonneg (Real.sqrt_nonneg _), norm_pow, Real.rpow_neg h1z.le,
        ← Real.sqrt_eq_rpow, ← one_div, le_div_iff₀ (Real.sqrt_pos.mpr h1z)]
      have hsq : (Real.sqrt ((k.val + 1 : ℕ) : ℝ) * ‖z‖ ^ k.val * Real.sqrt (1 - ‖z‖ ^ 2)) ^ 2 ≤
          1 ^ 2 := by
        rw [one_pow, mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), Real.sq_sqrt h1z.le,
          ← pow_mul, mul_comm k.val 2, pow_mul]
        nlinarith [poly_sos_bloch_fin5 k (sq_nonneg ‖z‖)]
      exact (sq_le_sq₀ (by positivity) zero_le_one).mp hsq
    calc ‖∑ k : Fin 5, ((Real.sqrt ((k.val + 1 : ℕ) : ℝ) : ℂ) * z ^ k.val) • P k‖ *
          (1 - ‖z‖ ^ 2) ^ (1 / 2 : ℝ)
        ≤ (1 - ‖z‖ ^ 2) ^ (-(1 / 2 : ℝ)) * (1 - ‖z‖ ^ 2) ^ (1 / 2 : ℝ) :=
          mul_le_mul_of_nonneg_right hnorm_le (Real.rpow_nonneg h1z.le _)
      _ = 1 := by rw [← Real.rpow_add h1z, neg_add_cancel, Real.rpow_zero]
  have hf_bloch : IsNuBlochOn (shiftedDisk 0) (1 / 2) f := by
    rw [shiftedDisk_zero, isNuBlochOn_iff]
    exact ⟨hf_diff, ⟨1, fun _ ⟨z, hz, hx⟩ ↦ hx ▸ hderiv_bd z hz⟩⟩
  have hf_norm : nuBlochNorm (shiftedDisk 0) (1 / 2) f ≤ 1 := by
    rw [shiftedDisk_zero, nuBlochNorm_def, show f 0 = 0 by simp [f], norm_zero, zero_add]
    exact nuBlochSeminorm_le_of_forall_le zero_le_one hderiv_bd
  have hpi_lt : π < 3.15 := Real.pi_lt_d2
  have hmom_lt : blochCircleMoment (shiftedDisk 0) (1 / 2) (3 / 5) < 6 / π ^ 2 := by
    rw [shiftedDisk_zero, blochCircleMoment_ball_zero_one (1 / 2) (by norm_num) (by norm_num),
      show (2 : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, Real.rpow_one,
      div_lt_div_iff₀ (by norm_num) (sq_pos_of_pos Real.pi_pos)]
    nlinarith [Real.pi_pos]
  have hN_lt : shiftedDiskBlochEq 0 (1 / 2) (3 / 5) < 0 := by
    rw [shiftedDiskBlochEq_def, show (2 : ℝ) * (1 / 2 : ℝ) = 1 by norm_num,
      Real.rpow_one, Real.rpow_one]
    nlinarith [Real.pi_pos]
  have hcoeff : ∀ k : Fin 5, maclaurinCoeff f (k.val + 1) = ((c k : ℝ) : ℂ) • P k := by
    let coeffSeq : ℕ → H →L[ℂ] H := fun n ↦
      if n = 1 then ((c 0 : ℝ) : ℂ) • P 0
      else if n = 2 then ((c 1 : ℝ) : ℂ) • P 1
      else if n = 3 then ((c 2 : ℝ) : ℂ) • P 2
      else if n = 4 then ((c 3 : ℝ) : ℂ) • P 3
      else if n = 5 then ((c 4 : ℝ) : ℂ) • P 4
      else 0
    have hhas : ∀ z ∈ ball (0 : ℂ) 1, HasSum (fun n : ℕ ↦ z ^ n • coeffSeq n) (f z) := fun z _ ↦ by
      refine (hasSum_sum_of_ne_finset_zero (s := Finset.range 6) fun n hn ↦ ?_).trans_eq ?_
      · have hgt : 5 < n := by rw [Finset.mem_range] at hn; omega
        simp [coeffSeq, show n ≠ 1 by omega, show n ≠ 2 by omega, show n ≠ 3 by omega,
          show n ≠ 4 by omega, show n ≠ 5 by omega]
      · dsimp only [f]
        rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
          Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
          Fin.sum_univ_five]
        simp only [coeffSeq]
        norm_num [pow_one]
        simp_rw [← Complex.coe_smul, smul_smul]
        rw [mul_comm z _, mul_comm (z ^ 2) _, mul_comm (z ^ 3) _, mul_comm (z ^ 4) _,
          mul_comm (z ^ 5) _]
    intro k
    have hmc := maclaurinCoeff_eq_of_hasSum_ball hhas (k.val + 1)
    rw [hmc]
    fin_cases k <;> simp [coeffSeq]
  have hmaj_gt : 1 < opBohrMajorant f (3 / 5) := by
    rw [opBohrMajorant_def]
    have hle := (summable_norm_maclaurinCoeff_mul_pow hf_diff (by norm_num : (0 : ℝ) ≤ 3 / 5)
      (by norm_num : (3 / 5 : ℝ) < 1)).sum_le_tsum (Finset.Icc 1 5) fun _ _ ↦ by positivity
    have hsum_val : ∑ n ∈ Finset.Icc 1 5, ‖maclaurinCoeff f n‖ * (3 / 5 : ℝ) ^ n =
        c 0 * (3 / 5) + c 1 * (3 / 5) ^ 2 + c 2 * (3 / 5) ^ 3 +
          c 3 * (3 / 5) ^ 4 + c 4 * (3 / 5) ^ 5 := by
      have hterm : ∀ k : Fin 5, ‖maclaurinCoeff f (k.val + 1)‖ = c k := fun k ↦ by
        rw [hcoeff k, norm_smul, hP_norm k, mul_one,
          Complex.norm_of_nonneg (by dsimp [c]; positivity)]
      have h0 : ‖maclaurinCoeff f 1‖ = c 0 := hterm 0
      have h1 : ‖maclaurinCoeff f 2‖ = c 1 := hterm 1
      have h2 : ‖maclaurinCoeff f 3‖ = c 2 := hterm 2
      have h3 : ‖maclaurinCoeff f 4‖ = c 3 := hterm 3
      have h4 : ‖maclaurinCoeff f 5‖ = c 4 := hterm 4
      rw [show Finset.Icc 1 5 = ({1, 2, 3, 4, 5} : Finset ℕ) by decide]
      simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
        OfNat.one_ne_ofNat, Nat.reduceEqDiff, or_self, not_false_eq_true, h0, h1, h2, h3, h4,
        pow_one]
      ring
    have hc0 : c 0 = 1 := by dsimp [c]; norm_num
    have hc1 : (7 / 10 : ℝ) ≤ c 1 := by
      dsimp [c]; rw [le_inv_comm₀ (by norm_num) (Real.sqrt_pos.mpr (by norm_num)),
        Real.sqrt_le_left (by norm_num)]; norm_num
    have hc2 : (11 / 20 : ℝ) ≤ c 2 := by
      dsimp [c]; rw [le_inv_comm₀ (by norm_num) (Real.sqrt_pos.mpr (by norm_num)),
        Real.sqrt_le_left (by norm_num)]; norm_num
    have hc3 : (1 / 2 : ℝ) ≤ c 3 := by
      dsimp [c]
      rw [le_inv_comm₀ (by norm_num) (Real.sqrt_pos.mpr (by norm_num)),
        Real.sqrt_le_left (by norm_num)]
      norm_num
    have hc4 : (2 / 5 : ℝ) ≤ c 4 := by
      dsimp [c]; rw [le_inv_comm₀ (by norm_num) (Real.sqrt_pos.mpr (by norm_num)),
        Real.sqrt_le_left (by norm_num)]; norm_num
    linarith
  exact ⟨f, hf_bdd, hf_bloch, hf_norm, hmom_lt, hN_lt, hmaj_gt⟩

/-- **Explicit counterexample to the unconstrained-`μ` Bloch–Bohr–Rogosinski inequality**:
on `Ω = B(0, 1)`, `ν = 1 / 2`, and `f(z) = z • (1 : ℂ →L[ℂ] ℂ)` in `B(ℂ)`, we have
`IsUnitBallHolomorphicOn (ball 0 1) f` (hence `IsBoundedHolomorphicOn (ball 0 1) f`) and
`IsNuBlochOn (ball 0 1) (1 / 2) f` with `nuBlochNorm (ball 0 1) (1 / 2) f ≤ 1`, and `r = 1 / 4`
lies strictly below the minimal root `R ∈ (1 / 4, 1)` of
`2 * π * blochCircleMoment (ball 0 1) (1 / 2) R - 3 / π = 0`, yet with the continuous non-negative
weight `μ ≡ 100` the left-hand side strictly exceeds `1`. -/
theorem exists_counterexample_thm43_unconstrained_mu :
    ∃ (f : ℂ → ℂ →L[ℂ] ℂ) (μ : ℝ → ℝ),
      Continuous μ ∧ (∀ t, 0 ≤ μ t) ∧
      IsUnitBallHolomorphicOn (ball (0 : ℂ) 1) f ∧
      IsBoundedHolomorphicOn (ball (0 : ℂ) 1) f ∧
      IsNuBlochOn (ball (0 : ℂ) 1) (1 / 2) f ∧
      nuBlochNorm (ball (0 : ℂ) 1) (1 / 2) f ≤ 1 ∧
      (∃ R ∈ Ioo (1 / 4 : ℝ) 1,
        2 * π * blochCircleMoment (ball (0 : ℂ) 1) (1 / 2) R - 3 / π = 0 ∧
        ∀ r ∈ Ico (0 : ℝ) R, 2 * π * blochCircleMoment (ball (0 : ℂ) 1) (1 / 2) r - 3 / π < 0) ∧
      2 * π * blochCircleMoment (ball (0 : ℂ) 1) (1 / 2) (1 / 4) - 3 / π < 0 ∧
      1 < ‖f (1 / 4 : ℂ)‖ +
        (∑' s : ℕ, ‖maclaurinCoeff f (s + 1)‖ * (1 / 4 : ℝ) ^ (s + 1)) +
        μ (1 / 4) * planarDerivArea f (1 / 4) := by
  let E := ℂ →L[ℂ] ℂ
  let Iop : E := 1
  have hI_norm : ‖Iop‖ = 1 := ContinuousLinearMap.norm_id
  let f : ℂ → E := fun z ↦ z • Iop
  let μ : ℝ → ℝ := fun _ ↦ 100
  have hf_diff : DifferentiableOn ℂ f (ball (0 : ℂ) 1) := differentiableOn_id.smul_const Iop
  have hf_unit : IsUnitBallHolomorphicOn (ball (0 : ℂ) 1) f :=
    ⟨hf_diff, fun z hz ↦ by
      dsimp [f]
      rw [norm_smul, hI_norm, mul_one]
      exact (mem_ball_zero_iff.mp hz).le⟩
  have hf_deriv : ∀ z : ℂ, deriv f z = Iop := fun z ↦ by
    simpa using (hasDerivAt_id z |>.smul_const Iop).deriv
  have hderiv_bd : ∀ z ∈ ball (0 : ℂ) 1,
      ‖deriv f z‖ / hyperbolicDensity (ball (0 : ℂ) 1) z ^ (1 / 2 : ℝ) ≤ 1 := fun z hz ↦ by
    have h1z : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [mem_ball_zero_iff.mp hz, norm_nonneg z]
    rw [hf_deriv z, hI_norm, hyperbolicDensity_ball_zero_one hz, one_div, one_div,
      Real.inv_rpow h1z.le, inv_inv]
    exact Real.rpow_le_one h1z.le (by nlinarith [norm_nonneg z]) (by norm_num)
  have hf_bloch : IsNuBlochOn (ball (0 : ℂ) 1) (1 / 2) f :=
    isNuBlochOn_iff.mpr ⟨hf_diff, ⟨1, fun _ ⟨z, hz, hx⟩ ↦ hx ▸ hderiv_bd z hz⟩⟩
  have hf_norm : nuBlochNorm (ball (0 : ℂ) 1) (1 / 2) f ≤ 1 := by
    rw [nuBlochNorm_def, show f 0 = 0 by simp [f], norm_zero, zero_add]
    exact nuBlochSeminorm_le_of_forall_le zero_le_one hderiv_bd
  have hH_neg : 2 * π * blochCircleMoment (ball (0 : ℂ) 1) (1 / 2) (1 / 4) - 3 / π < 0 := by
    rw [blochCircleMoment_ball_zero_one (1 / 2) (by norm_num) (by norm_num),
      show (2 : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, Real.rpow_one, sub_lt_zero,
      lt_div_iff₀ Real.pi_pos]
    have hpi : π < 3.15 := Real.pi_lt_d2
    nlinarith [Real.pi_pos]
  have hreach : ∃ r₁ ∈ Ioo (0 : ℝ) 1,
      3 / π ≤ 2 * π * blochCircleMoment (ball (0 : ℂ) 1) (1 / 2) r₁ := by
    refine ⟨4 / 5, ⟨by norm_num, by norm_num⟩, ?_⟩
    rw [blochCircleMoment_ball_zero_one (1 / 2) (by norm_num) (by norm_num),
      show (2 : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, Real.rpow_one,
      show (4 / 5 : ℝ) ^ 2 / (1 - (4 / 5 : ℝ) ^ 2) = 16 / 9 by norm_num,
      div_le_iff₀ Real.pi_pos]
    have hpi3 : (3 : ℝ) < π := Real.pi_gt_three
    nlinarith
  obtain ⟨R, ⟨hR0, hR1⟩, hReq, hRlt, _⟩ := exists_minimal_root_blochRogosinskiEq
    isOpen_ball (shiftedDisk_zero ▸ isSimplyConnected_shiftedDisk zero_lt_one)
    (shiftedDisk_zero ▸ shiftedDisk_ne_univ 0) Subset.rfl (1 / 2) hreach
  have hR_gt : (1 / 4 : ℝ) < R := by
    by_contra hle
    have hle' : R ≤ 1 / 4 := not_lt.mp hle
    have hmom_le : blochCircleMoment (ball (0 : ℂ) 1) (1 / 2) R ≤
        blochCircleMoment (ball (0 : ℂ) 1) (1 / 2) (1 / 4) := by
      rw [blochCircleMoment_ball_zero_one (1 / 2) hR0.le hR1,
        blochCircleMoment_ball_zero_one (1 / 2) (by norm_num) (by norm_num),
        show (2 : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, Real.rpow_one, Real.rpow_one,
        div_le_div_iff₀ (by nlinarith) (by norm_num)]
      nlinarith
    have := mul_le_mul_of_nonneg_left hmom_le Real.two_pi_pos.le
    linarith
  have harea_val : planarDerivArea f (1 / 4) = π / 16 := by
    rw [planarDerivArea_def]
    simp_rw [hf_deriv, hI_norm, one_pow]
    rw [setIntegral_const, smul_eq_mul, mul_one, Measure.real, Complex.volume_ball,
      ENNReal.toReal_mul, ENNReal.toReal_pow,
      ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 4), ENNReal.coe_toReal,
      NNReal.coe_real_pi]
    ring
  have hgt : 1 < ‖f (1 / 4 : ℂ)‖ +
      (∑' s : ℕ, ‖maclaurinCoeff f (s + 1)‖ * (1 / 4 : ℝ) ^ (s + 1)) +
      μ (1 / 4) * planarDerivArea f (1 / 4) := by
    have hsum_nn : 0 ≤ ∑' s : ℕ, ‖maclaurinCoeff f (s + 1)‖ * (1 / 4 : ℝ) ^ (s + 1) :=
      tsum_nonneg fun _ ↦ by positivity
    have hpi3 : (3 : ℝ) < π := Real.pi_gt_three
    have hfn : 0 ≤ ‖f (1 / 4 : ℂ)‖ := norm_nonneg _
    rw [harea_val]; dsimp [μ]; nlinarith
  exact ⟨f, μ, continuous_const, fun _ ↦ by norm_num, hf_unit, hf_unit.isBoundedHolomorphicOn,
    hf_bloch, hf_norm, ⟨R, ⟨hR_gt, hR1⟩, hReq, hRlt⟩, hH_neg, hgt⟩

end BlochCounterexamples

/-! ### Section 3: Finite-Dimensional Operator Bounds and General Banach Cauchy Bound -/

section GeneralOperatorBlochBounds

private lemma opNorm_sq_le_sum_orthonormalBasis {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [FiniteDimensional ℂ H] (T : H →L[ℂ] H) :
    ‖T‖ ^ 2 ≤ ∑ i : Fin (Module.finrank ℂ H), ‖T (stdOrthonormalBasis ℂ H i)‖ ^ 2 := by
  let b := stdOrthonormalBasis ℂ H
  have hbd : ‖T‖ ≤ Real.sqrt (∑ i : Fin (Module.finrank ℂ H), ‖T (b i)‖ ^ 2) := by
    refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun x ↦ ?_
    have hrepr : T x = ∑ i : Fin (Module.finrank ℂ H), ⟪b i, x⟫_ℂ • T (b i) := by
      conv_lhs => rw [← b.sum_repr' x]
      rw [map_sum]; exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul]
    have hnorm : ‖T x‖ ≤ ∑ i : Fin (Module.finrank ℂ H), ‖⟪b i, x⟫_ℂ‖ * ‖T (b i)‖ := by
      rw [hrepr]
      exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ (norm_smul _ _).le)
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun i : Fin (Module.finrank ℂ H) ↦ ‖⟪b i, x⟫_ℂ‖)
      (fun i : Fin (Module.finrank ℂ H) ↦ ‖T (b i)‖)
    rw [b.sum_sq_norm_inner_right x] at hcs
    have hsq : ‖T x‖ ^ 2 ≤ (Real.sqrt (∑ i, ‖T (b i)‖ ^ 2) * ‖x‖) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), mul_comm]
      exact (pow_le_pow_left₀ (norm_nonneg _) hnorm 2).trans hcs
    exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp hsq
  have hsq := pow_le_pow_left₀ (norm_nonneg T) hbd 2
  rwa [Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)] at hsq

private lemma finDim_op_parseval_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [FiniteDimensional ℂ H] {Ω : Set ℂ} (hΩo : IsOpen Ω) (hΩs : IsSimplyConnected Ω)
    (hΩ : Ω ≠ Set.univ) (hball : ball (0 : ℂ) 1 ⊆ Ω) {ν : ℝ} {f : ℂ → H →L[ℂ] H}
    (hf : IsNuBlochOn Ω ν f) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    ∑' s : ℕ, ((s + 1 : ℕ) : ℝ) ^ 2 * ‖maclaurinCoeff f (s + 1)‖ ^ 2 * r ^ (2 * (s + 1)) ≤
      (Module.finrank ℂ H : ℝ) * blochCircleMoment Ω ν r * (nuBlochSeminorm Ω ν f) ^ 2 := by
  let b := stdOrthonormalBasis ℂ H
  have hf_ball : DifferentiableOn ℂ f (ball (0 : ℂ) 1) := hf.differentiableOn.mono hball
  have hcomp_diff : ∀ i : Fin (Module.finrank ℂ H),
      DifferentiableOn ℂ (fun z ↦ f z (b i)) (ball (0 : ℂ) 1) := fun i ↦
    (ContinuousLinearMap.apply ℂ H (b i)).differentiable.comp_differentiableOn hf_ball
  have hterm_le : ∀ s : ℕ,
      ((s + 1 : ℕ) : ℝ) ^ 2 * ‖maclaurinCoeff f (s + 1)‖ ^ 2 * r ^ (2 * (s + 1)) ≤
        ∑ i : Fin (Module.finrank ℂ H),
          ((s + 1 : ℕ) : ℝ) ^ 2 * ‖maclaurinCoeff (fun z ↦ f z (b i)) (s + 1)‖ ^ 2 *
            r ^ (2 * (s + 1)) := fun s ↦ by
    have hcoeff_i : ∀ i : Fin (Module.finrank ℂ H),
        maclaurinCoeff (fun z ↦ f z (b i)) (s + 1) = maclaurinCoeff f (s + 1) (b i) := fun i ↦ by
      simpa [Function.comp_def] using
        (map_maclaurinCoeff (ContinuousLinearMap.apply ℂ H (b i)) hf_ball (s + 1)).symm
    have hsum_eq : ∑ i : Fin (Module.finrank ℂ H),
        ((s + 1 : ℕ) : ℝ) ^ 2 * ‖maclaurinCoeff (fun z ↦ f z (b i)) (s + 1)‖ ^ 2 *
          r ^ (2 * (s + 1)) =
        ((s + 1 : ℕ) : ℝ) ^ 2 *
          (∑ i : Fin (Module.finrank ℂ H), ‖maclaurinCoeff f (s + 1) (b i)‖ ^ 2) *
          r ^ (2 * (s + 1)) := by
      simp_rw [hcoeff_i, Finset.mul_sum, Finset.sum_mul]
    rw [hsum_eq]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (opNorm_sq_le_sum_orthonormalBasis _) (sq_nonneg _))
      (pow_nonneg hr0 _)
  have hsum_i : ∀ i : Fin (Module.finrank ℂ H),
      Summable fun s : ℕ ↦
        ((s + 1 : ℕ) : ℝ) ^ 2 * ‖maclaurinCoeff (fun z ↦ f z (b i)) (s + 1)‖ ^ 2 *
          r ^ (2 * (s + 1)) := fun i ↦
    summable_sq_mul_norm_maclaurinCoeff_sq_mul_pow (hcomp_diff i) hr0 hr1
  have htsum_le :
      ∑' s : ℕ, ((s + 1 : ℕ) : ℝ) ^ 2 * ‖maclaurinCoeff f (s + 1)‖ ^ 2 * r ^ (2 * (s + 1)) ≤
        ∑ i : Fin (Module.finrank ℂ H),
          ∑' s : ℕ, ((s + 1 : ℕ) : ℝ) ^ 2 * ‖maclaurinCoeff (fun z ↦ f z (b i)) (s + 1)‖ ^ 2 *
            r ^ (2 * (s + 1)) := by
    rw [← Summable.tsum_finsetSum fun i _ ↦ hsum_i i]
    exact (summable_sq_mul_norm_maclaurinCoeff_sq_mul_pow hf_ball hr0 hr1).tsum_le_tsum
      hterm_le (summable_sum fun i _ ↦ hsum_i i)
  have hbound_i : ∀ i : Fin (Module.finrank ℂ H),
      ∑' s : ℕ, ((s + 1 : ℕ) : ℝ) ^ 2 * ‖maclaurinCoeff (fun z ↦ f z (b i)) (s + 1)‖ ^ 2 *
          r ^ (2 * (s + 1)) ≤
        blochCircleMoment Ω ν r * (nuBlochSeminorm Ω ν f) ^ 2 := fun i ↦ by
    rw [tsum_sq_mul_norm_maclaurinCoeff_eq_circleIntegral (hcomp_diff i) hr0 hr1,
      blochCircleMoment_def, mul_assoc, mul_comm _ ((nuBlochSeminorm Ω ν f) ^ 2)]
    refine mul_le_mul_of_nonneg_left ?_ (div_nonneg (sq_nonneg r) Real.two_pi_pos.le)
    rw [← intervalIntegral.integral_const_mul]
    have hcont_l : Continuous fun θ : ℝ ↦ ‖deriv (fun z ↦ f z (b i)) (circleMap 0 r θ)‖ ^ 2 :=
      ((((hcomp_diff i).deriv isOpen_ball).continuousOn.mono
        (sphere_subset_ball hr1)).comp_continuous (continuous_circleMap 0 r) fun θ ↦
        circleMap_mem_sphere 0 hr0 θ).norm.pow 2
    have hcont_r : Continuous fun θ : ℝ ↦
        (nuBlochSeminorm Ω ν f) ^ 2 * hyperbolicDensity Ω (circleMap 0 r θ) ^ (2 * ν) := by
      have hlam := (continuousOn_hyperbolicDensity hΩo hΩs hΩ).comp_continuous
        (continuous_circleMap 0 r) fun θ ↦ hball (by
          rw [mem_ball_zero_iff, norm_circleMap_zero, abs_of_nonneg hr0]; exact hr1)
      exact continuous_const.mul (hlam.rpow_const fun θ ↦ Or.inl (hyperbolicDensity_pos hΩo hΩs hΩ
        (hball (by rw [mem_ball_zero_iff, norm_circleMap_zero, abs_of_nonneg hr0]; exact hr1))).ne')
    refine intervalIntegral.integral_mono_on Real.two_pi_pos.le
      (hcont_l.intervalIntegrable 0 (2 * π)) (hcont_r.intervalIntegrable 0 (2 * π)) fun θ _ ↦ ?_
    have hz_ball : circleMap 0 r θ ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, norm_circleMap_zero, abs_of_nonneg hr0]; exact hr1
    have hderiv_apply : deriv (fun z ↦ f z (b i)) (circleMap 0 r θ) =
        deriv f (circleMap 0 r θ) (b i) :=
      ((ContinuousLinearMap.apply ℂ H (b i)).hasFDerivAt.comp_hasDerivAt (circleMap 0 r θ)
        (hf_ball.differentiableAt (isOpen_ball.mem_nhds hz_ball)).hasDerivAt).deriv
    have hnorm_bi : ‖deriv (fun z ↦ f z (b i)) (circleMap 0 r θ)‖ ≤
        ‖deriv f (circleMap 0 r θ)‖ := by
      rw [hderiv_apply]
      exact (deriv f (circleMap 0 r θ)).le_opNorm (b i) |>.trans_eq
        (by rw [b.orthonormal.1 i, mul_one])
    have hlam_pos := hyperbolicDensity_pos hΩo hΩs hΩ (hball hz_ball)
    have hsq := pow_le_pow_left₀ (norm_nonneg _) (hnorm_bi.trans (hf.norm_deriv_le (hball hz_ball)
      hlam_pos)) 2
    rw [mul_pow, ← Real.rpow_natCast (hyperbolicDensity Ω _ ^ ν), ← Real.rpow_mul hlam_pos.le,
      Nat.cast_ofNat, mul_comm ν 2] at hsq
    exact hsq
  calc ∑' s : ℕ, ((s + 1 : ℕ) : ℝ) ^ 2 * ‖maclaurinCoeff f (s + 1)‖ ^ 2 * r ^ (2 * (s + 1))
      ≤ ∑ _ : Fin (Module.finrank ℂ H), blochCircleMoment Ω ν r * (nuBlochSeminorm Ω ν f) ^ 2 :=
        htsum_le.trans (Finset.sum_le_sum fun i _ ↦ hbound_i i)
    _ = (Module.finrank ℂ H : ℝ) * blochCircleMoment Ω ν r * (nuBlochSeminorm Ω ν f) ^ 2 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]

/-- **Finite-dimensional operator Bloch–Bohr inequality on proper simply connected domains**:
if `(Module.finrank ℂ H : ℝ) * blochCircleMoment Ω ν r ≤ 6 / π ^ 2`, then
`opBohrMajorant f r ≤ 1`. -/
theorem thm41_finDim_op_nuBloch_bohr {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [FiniteDimensional ℂ H] {Ω : Set ℂ} (hΩo : IsOpen Ω) (hΩs : IsSimplyConnected Ω)
    (hΩ : Ω ≠ Set.univ) (hball : ball (0 : ℂ) 1 ⊆ Ω) {ν : ℝ} {f : ℂ → H →L[ℂ] H}
    (hf : IsNuBlochOn Ω ν f) (hnorm : nuBlochNorm Ω ν f ≤ 1) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hmom : (Module.finrank ℂ H : ℝ) * blochCircleMoment Ω ν r ≤ 6 / π ^ 2) :
    opBohrMajorant f r ≤ 1 := by
  have hf_ball : DifferentiableOn ℂ f (ball (0 : ℂ) 1) := hf.differentiableOn.mono hball
  have hsemi_nn := nuBlochSeminorm_nonneg Ω ν f
  have hsemi_le : nuBlochSeminorm Ω ν f ≤ 1 - ‖f 0‖ := by rw [nuBlochNorm_def] at hnorm; linarith
  have hM0 : 0 ≤ (Module.finrank ℂ H : ℝ) * blochCircleMoment Ω ν r :=
    mul_nonneg (Nat.cast_nonneg _) (blochCircleMoment_nonneg Ω ν r)
  have htail := tsum_succ_le_sqrt_mul_pi_div_sqrt_six hf_ball hr0 hr1
    (mul_nonneg hM0 (sq_nonneg _)) (finDim_op_parseval_le hΩo hΩs hΩ hball hf hr0 hr1)
  rw [Real.sqrt_mul hM0, Real.sqrt_sq hsemi_nn] at htail
  have hprod : Real.sqrt ((Module.finrank ℂ H : ℝ) * blochCircleMoment Ω ν r) *
      Real.sqrt (π ^ 2 / 6) ≤ 1 := by
    rw [← Real.sqrt_mul hM0]
    refine Real.sqrt_le_one.mpr ((mul_le_mul_of_nonneg_right hmom (by positivity)).trans_eq ?_)
    field_simp [Real.pi_ne_zero]
  rw [opBohrMajorant_eq_norm_zero_add_tsum hf_ball hr0 hr1]
  have hstep : Real.sqrt ((Module.finrank ℂ H : ℝ) * blochCircleMoment Ω ν r) *
      nuBlochSeminorm Ω ν f * Real.sqrt (π ^ 2 / 6) ≤ nuBlochSeminorm Ω ν f := by
    calc Real.sqrt ((Module.finrank ℂ H : ℝ) * blochCircleMoment Ω ν r) *
          nuBlochSeminorm Ω ν f * Real.sqrt (π ^ 2 / 6)
        = nuBlochSeminorm Ω ν f *
          (Real.sqrt ((Module.finrank ℂ H : ℝ) * blochCircleMoment Ω ν r) *
            Real.sqrt (π ^ 2 / 6)) := by ring
      _ ≤ nuBlochSeminorm Ω ν f * 1 := mul_le_mul_of_nonneg_left hprod hsemi_nn
      _ = nuBlochSeminorm Ω ν f := mul_one _
  linarith

/-- **Finite-dimensional operator Bloch–Bohr inequality on shifted disks `shiftedDisk γ`**. -/
theorem thm42_finDim_op_shiftedDisk_nuBloch_bohr {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [FiniteDimensional ℂ H] {γ ν : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hν : 0 < ν) {f : ℂ → H →L[ℂ] H} (hf : IsNuBlochOn (shiftedDisk γ) ν f)
    (hnorm : nuBlochNorm (shiftedDisk γ) ν f ≤ 1) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hN : (1 - γ) ^ (2 * ν) * (Module.finrank ℂ H : ℝ) * r ^ 2 * π ^ 2 ≤
      6 * (1 - ((1 - γ) * r + γ) ^ 2) ^ (2 * ν)) :
    opBohrMajorant f r ≤ 1 := by
  have hlin_nn : 0 ≤ (1 - γ) * r + γ := by nlinarith
  have hlin_lt : (1 - γ) * r + γ < 1 := by nlinarith
  have hden_rp : 0 < (1 - ((1 - γ) * r + γ) ^ 2) ^ (2 * ν) :=
    Real.rpow_pos_of_pos (by nlinarith) _
  have hscaled : (Module.finrank ℂ H : ℝ) * blochCircleMoment (shiftedDisk γ) ν r ≤ 6 / π ^ 2 := by
    calc (Module.finrank ℂ H : ℝ) * blochCircleMoment (shiftedDisk γ) ν r
        ≤ (Module.finrank ℂ H : ℝ) *
            (r ^ 2 * ((1 - γ) ^ (2 * ν) / (1 - ((1 - γ) * r + γ) ^ 2) ^ (2 * ν))) :=
          mul_le_mul_of_nonneg_left (blochCircleMoment_shiftedDisk_le hγ0 hγ1 hν hr0 hr1)
            (Nat.cast_nonneg _)
      _ = ((1 - γ) ^ (2 * ν) * (Module.finrank ℂ H : ℝ) * r ^ 2) /
            (1 - ((1 - γ) * r + γ) ^ 2) ^ (2 * ν) := by ring
      _ ≤ 6 / π ^ 2 := (div_le_div_iff₀ hden_rp (sq_pos_of_pos Real.pi_pos)).mpr hN
  exact thm41_finDim_op_nuBloch_bohr (isOpen_shiftedDisk γ) (isSimplyConnected_shiftedDisk hγ1)
    (shiftedDisk_ne_univ γ) (ball_zero_one_subset_shiftedDisk hγ0 hγ1) hf hnorm hr0 hr1 hscaled

/-- **Finite-dimensional operator Bloch–Bohr–Rogosinski inequality (`μ = 0`)**:
if `2 * π * finrank ℂ H * blochCircleMoment Ω ν r ≤ 3 / π`, then
`‖f z‖ + ∑' s, ‖maclaurinCoeff f (s + 1)‖ * r ^ (s + 1) ≤ 1` for `‖z‖ = r`. -/
theorem thm43_finDim_op_nuBloch_bohrRogosinski_mu_zero {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [FiniteDimensional ℂ H] {Ω : Set ℂ} (hΩo : IsOpen Ω)
    (hΩs : IsSimplyConnected Ω) (hΩ : Ω ≠ Set.univ) (hball : ball (0 : ℂ) 1 ⊆ Ω) {ν : ℝ}
    {f : ℂ → H →L[ℂ] H} (hf : IsNuBlochOn Ω ν f) (hnorm : nuBlochNorm Ω ν f ≤ 1)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) {r : ℝ} (hzr : ‖z‖ = r)
    (hH : 2 * π * (Module.finrank ℂ H : ℝ) * blochCircleMoment Ω ν r ≤ 3 / π) :
    ‖f z‖ + ∑' s : ℕ, ‖maclaurinCoeff f (s + 1)‖ * r ^ (s + 1) ≤ 1 := by
  have hr0 : 0 ≤ r := hzr ▸ norm_nonneg z
  have hr1 : r < 1 := hzr ▸ mem_ball_zero_iff.mp hz
  have hf_ball : DifferentiableOn ℂ f (ball (0 : ℂ) 1) := hf.differentiableOn.mono hball
  have hsemi_nn := nuBlochSeminorm_nonneg Ω ν f
  have hsemi_le : nuBlochSeminorm Ω ν f ≤ 1 - ‖f 0‖ := by rw [nuBlochNorm_def] at hnorm; linarith
  have hM0 : 0 ≤ (Module.finrank ℂ H : ℝ) * blochCircleMoment Ω ν r :=
    mul_nonneg (Nat.cast_nonneg _) (blochCircleMoment_nonneg Ω ν r)
  have htail := tsum_succ_le_sqrt_mul_pi_div_sqrt_six hf_ball hr0 hr1
    (mul_nonneg hM0 (sq_nonneg _)) (finDim_op_parseval_le hΩo hΩs hΩ hball hf hr0 hr1)
  rw [Real.sqrt_mul hM0, Real.sqrt_sq hsemi_nn] at htail
  have hprod : 2 * (Real.sqrt ((Module.finrank ℂ H : ℝ) * blochCircleMoment Ω ν r) *
      Real.sqrt (π ^ 2 / 6)) ≤ 1 := by
    rw [← Real.sqrt_mul hM0]
    have hmom : (Module.finrank ℂ H : ℝ) * blochCircleMoment Ω ν r ≤ 3 / (2 * π ^ 2) := by
      rw [le_div_iff₀ (by positivity)]
      have h2 := (le_div_iff₀ Real.pi_pos).mp hH
      linarith
    have hle : (Module.finrank ℂ H : ℝ) * blochCircleMoment Ω ν r * (π ^ 2 / 6) ≤ 1 / 4 :=
      (mul_le_mul_of_nonneg_right hmom (by positivity)).trans_eq (by
        field_simp [Real.pi_ne_zero]; ring)
    have hsq : Real.sqrt ((Module.finrank ℂ H : ℝ) * blochCircleMoment Ω ν r * (π ^ 2 / 6)) ≤
        1 / 2 := by
      rw [show (1 / 2 : ℝ) = Real.sqrt ((1 / 2) ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_le_sqrt (by linarith)
    linarith
  have hfz : ‖f z‖ ≤ ‖f 0‖ + ∑' s : ℕ, ‖maclaurinCoeff f (s + 1)‖ * r ^ (s + 1) := by
    have h1 := norm_apply_le_opBohrMajorant hf_ball hz
    rwa [hzr, opBohrMajorant_eq_norm_zero_add_tsum hf_ball hr0 hr1] at h1
  have h2tail : 2 * (Real.sqrt ((Module.finrank ℂ H : ℝ) * blochCircleMoment Ω ν r) *
      nuBlochSeminorm Ω ν f * Real.sqrt (π ^ 2 / 6)) ≤ nuBlochSeminorm Ω ν f := by
    calc 2 * (Real.sqrt ((Module.finrank ℂ H : ℝ) * blochCircleMoment Ω ν r) *
          nuBlochSeminorm Ω ν f * Real.sqrt (π ^ 2 / 6))
        = nuBlochSeminorm Ω ν f *
            (2 * (Real.sqrt ((Module.finrank ℂ H : ℝ) * blochCircleMoment Ω ν r) *
              Real.sqrt (π ^ 2 / 6))) := by ring
      _ ≤ nuBlochSeminorm Ω ν f * 1 := mul_le_mul_of_nonneg_left hprod hsemi_nn
      _ = nuBlochSeminorm Ω ν f := mul_one _
  linarith

/-- **General Banach-space shifted-disk Bloch–Bohr inequality via Cauchy derivative estimates**:
for any complex Banach space `E`, `0 ≤ γ < 1`, `0 < ν`, `f ∈ IsNuBlochOn (shiftedDisk γ) ν` with
`nuBlochNorm (shiftedDisk γ) ν f ≤ 1`, and `0 ≤ r < ρ < 1` satisfying
`(1 - γ) ^ ν * (-Real.log (1 - r / ρ)) * ρ / (1 - ((1 - γ) * ρ + γ) ^ 2) ^ ν ≤ 1`, we have
`opBohrMajorant f r ≤ 1`. -/
theorem opBohrMajorant_le_of_nuBlochOn_shiftedDisk {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [CompleteSpace E] {γ ν : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hν : 0 < ν)
    {f : ℂ → E} (hf : IsNuBlochOn (shiftedDisk γ) ν f)
    (hnorm : nuBlochNorm (shiftedDisk γ) ν f ≤ 1) {r ρ : ℝ} (hr0 : 0 ≤ r) (hrρ : r < ρ)
    (hρ1 : ρ < 1)
    (hcond : (1 - γ) ^ ν * (-Real.log (1 - r / ρ)) * ρ /
        (1 - ((1 - γ) * ρ + γ) ^ 2) ^ ν ≤ 1) :
    opBohrMajorant f r ≤ 1 := by
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ1
  have hρ0 : 0 < ρ := hr0.trans_lt hrρ
  have hr1 : r < 1 := hrρ.trans hρ1
  have hlin_lt : (1 - γ) * ρ + γ < 1 := by nlinarith
  have hlin_nn : 0 ≤ (1 - γ) * ρ + γ := by nlinarith
  have hden_pos : 0 < 1 - ((1 - γ) * ρ + γ) ^ 2 := by nlinarith
  have ha1 : 0 ≤ 1 - ‖f 0‖ := by
    have := nuBlochSeminorm_nonneg (shiftedDisk γ) ν f; rw [nuBlochNorm_def] at hnorm; linarith
  have hf_ball : DifferentiableOn ℂ f (ball (0 : ℂ) 1) :=
    hf.differentiableOn.mono (ball_zero_one_subset_shiftedDisk hγ0 hγ1)
  let M : ℝ := (1 - ‖f 0‖) * ((1 - γ) ^ ν / (1 - ((1 - γ) * ρ + γ) ^ 2) ^ ν)
  have hM_nn : 0 ≤ M := mul_nonneg ha1 (div_nonneg (Real.rpow_nonneg h1γ.le ν)
    (Real.rpow_nonneg hden_pos.le ν))
  have hderiv_bd : ∀ z ∈ ball (0 : ℂ) ρ, ‖deriv f z‖ ≤ M := fun z hz ↦ by
    have hz1 : z ∈ ball (0 : ℂ) 1 := ball_subset_ball hρ1.le hz
    have hz_sh : z ∈ shiftedDisk γ := ball_zero_one_subset_shiftedDisk hγ0 hγ1 hz1
    have hlam_pos := hyperbolicDensity_pos (isOpen_shiftedDisk γ)
      (isSimplyConnected_shiftedDisk hγ1) (shiftedDisk_ne_univ γ) hz_sh
    have hpt := hf.norm_deriv_le_of_nuBlochNorm_le_one hnorm hz_sh hlam_pos
    have hlam_le : hyperbolicDensity (shiftedDisk γ) z ≤
        (1 - γ) / (1 - ((1 - γ) * ρ + γ) ^ 2) := by
      refine (hyperbolicDensity_shiftedDisk_le hγ0 hγ1 hz1).trans ?_
      have hz_lt : ‖z‖ < ρ := mem_ball_zero_iff.mp hz
      have hlin_z : (1 - γ) * ‖z‖ + γ ≤ (1 - γ) * ρ + γ := by nlinarith
      have hlin_z_nn : 0 ≤ (1 - γ) * ‖z‖ + γ := by nlinarith [norm_nonneg z]
      exact div_le_div_of_nonneg_left h1γ.le hden_pos (by nlinarith)
    have hrp_le : hyperbolicDensity (shiftedDisk γ) z ^ ν ≤
        (1 - γ) ^ ν / (1 - ((1 - γ) * ρ + γ) ^ 2) ^ ν := by
      rw [← Real.div_rpow h1γ.le hden_pos.le]
      exact Real.rpow_le_rpow hlam_pos.le hlam_le hν.le
    exact hpt.trans (mul_le_mul_of_nonneg_left hrp_le ha1)
  have hcauchy : ∀ s : ℕ, ‖maclaurinCoeff f (s + 1)‖ * r ^ (s + 1) ≤
      (M * ρ) * ((r / ρ) ^ (s + 1) / ((s + 1 : ℕ) : ℝ)) := fun s ↦ by
    have hc := norm_maclaurinCoeff_le_cauchy hρ0 hM_nn
      ((hf_ball.deriv isOpen_ball).mono (ball_subset_ball hρ1.le)) hderiv_bd s
    rw [maclaurinCoeff_deriv, norm_smul, Complex.norm_natCast] at hc
    have hs_pos : (0 : ℝ) < ((s + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos s)
    have hcoeff : ‖maclaurinCoeff f (s + 1)‖ ≤ M / (((s + 1 : ℕ) : ℝ) * ρ ^ s) := by
      rw [le_div_iff₀ (mul_pos hs_pos (pow_pos hρ0 s))]
      linarith [(le_div_iff₀ (pow_pos hρ0 s)).mp hc]
    calc ‖maclaurinCoeff f (s + 1)‖ * r ^ (s + 1)
        ≤ (M / (((s + 1 : ℕ) : ℝ) * ρ ^ s)) * r ^ (s + 1) :=
          mul_le_mul_of_nonneg_right hcoeff (pow_nonneg hr0 _)
      _ = (M * ρ) * ((r / ρ) ^ (s + 1) / ((s + 1 : ℕ) : ℝ)) := by
          rw [div_pow, pow_succ ρ s]
          field_simp [hs_pos.ne', hρ0.ne', (pow_pos hρ0 s).ne']
  have hq_abs : |r / ρ| < 1 := by
    rw [abs_of_nonneg (div_nonneg hr0 hρ0.le), div_lt_one hρ0]; exact hrρ
  have hlog := Real.hasSum_pow_div_log_of_abs_lt_one hq_abs
  have hs1 := (summable_nat_add_iff 1).mpr (summable_norm_maclaurinCoeff_mul_pow hf_ball hr0 hr1)
  have htail : ∑' s : ℕ, ‖maclaurinCoeff f (s + 1)‖ * r ^ (s + 1) ≤
      (M * ρ) * (-Real.log (1 - r / ρ)) := by
    refine (hs1.tsum_le_tsum (fun s ↦ ?_) (hlog.summable.mul_left (M * ρ))).trans_eq ?_
    · simpa [Nat.cast_add, Nat.cast_one] using hcauchy s
    · rw [tsum_mul_left, hlog.tsum_eq]
  rw [opBohrMajorant_eq_norm_zero_add_tsum hf_ball hr0 hr1]
  have hprod : (M * ρ) * (-Real.log (1 - r / ρ)) =
      (1 - ‖f 0‖) * ((1 - γ) ^ ν * (-Real.log (1 - r / ρ)) * ρ /
        (1 - ((1 - γ) * ρ + γ) ^ 2) ^ ν) := by dsimp [M]; ring
  rw [hprod] at htail
  nlinarith [mul_le_of_le_one_right ha1 hcond]

end GeneralOperatorBlochBounds

end Papers.arxiv_2411_04000
