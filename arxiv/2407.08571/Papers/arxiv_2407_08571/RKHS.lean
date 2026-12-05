module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alex Oesterling, Claudio Mayrink Verdun,
   Carol Xuan Long, Alexander Glynn, Lucas Monteiro Paes, Sajani Vithana, Martina Cardone,
   Flavio P. Calmon, "Multi-Group Proportional Representation in Retrieval", arXiv:2407.08571
   (NeurIPS 2024 camera-ready), https://arxiv.org/abs/2407.08571. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.Approximation.Kernel
public import Mathlib.Analysis.InnerProductSpace.Reproducing
public import Papers.arxiv_2407_08571.Metric

/-!
# Computing MPR for Functions in a Reproducing Kernel Hilbert Space (RKHS)

Formalizes Appendix D.2 (Proposition 6, `appendixB.tex:162-174`) of Alex Oesterling, Claudio
Mayrink Verdun, Carol Xuan Long, Alexander Glynn, Lucas Monteiro Paes, Sajani Vithana, Martina
Cardone, and Flavio P. Calmon, *Multi-Group Proportional Representation in Retrieval*
(`arXiv:2407.08571`, NeurIPS 2024 camera-ready):

- RKHS norm-ball statistic classes `rkhsNormBall` and `rkhsUnitBall` (`{⇑h | ‖h‖ ≤ 1}`).
- Exact realization of the empirical MPR discrepancy over `H` as `RKHS.quadratureErrorCLM`
  (`empiricalExpectation_sub_eq_quadratureErrorCLM`), yielding
  `empiricalMpr (rkhsUnitBall H) xR xC = ‖RKHS.quadratureErrorCLM hR xC wC‖`.
- Repaired closed-form RKHS kernel formula (`empiricalMpr_rkhsUnitBall_eq_kernel`, repairing
  Proposition 6 in Appendix D.2):
  `empiricalMpr (rkhsUnitBall H) xR xC = √((1/k^2) ∑ K(xR_i, xR_j) - (2/(m*k)) ∑ K(xR_i, xC_j)
    + (1/m^2) ∑ K(xC_i, xC_j))`.
- Connection to `Matrix.PosSemidef.rkhs` and `Matrix.PosSemidef.kernelMeanEmbedding` (`mpr` and
  `empiricalMpr` as MMD `‖kernelMeanEmbedding μR - kernelMeanEmbedding μC‖` and
  `norm_quadratureErrorCLM_kernelMeanEmbedding_sq`).
- Concrete intended-domain witness on `EuclideanSpace ℝ (Fin 2)` with the linear kernel.

## Formalization notes

- Appendix D.2 (Proposition 6, `appendixB.tex:166-171`): (i) omits the unit-ball norm constraint
  `‖c‖_H ≤ 1` (without which the supremum over an unrestricted RKHS is unbounded whenever the
  quadrature functional is nonzero), (ii) writes `1 / n^2` instead of `1 / m^2` on the
  curated-sample double sum, and (iii) writes `MPR(C, R, Q)` instead of `MPR(C, R, D_C)` (both
  counterexamples are formalized in `Errata.lean`).
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators InnerProductSpace

namespace Papers.arxiv_2407_08571

/-! ### 1. RKHS Norm-Ball Classes and Quadrature Operator Realization -/

section UnitBall

/-- Ball of radius `r` in a real reproducing kernel Hilbert space `H`, viewed as functions
`Ω → ℝ`. -/
def rkhsNormBall (H : Type*) {Ω : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [RKHS ℝ H Ω ℝ] (r : ℝ) : Set (Ω → ℝ) :=
  {f : Ω → ℝ | ∃ h : H, ‖h‖ ≤ r ∧ ⇑h = f}

lemma rkhsNormBall_def (H : Type*) {Ω : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [RKHS ℝ H Ω ℝ] (r : ℝ) :
    rkhsNormBall H r = {f : Ω → ℝ | ∃ h : H, ‖h‖ ≤ r ∧ ⇑h = f} := rfl

section UnitBallVars

variable {Ω H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [RKHS ℝ H Ω ℝ]

@[simp]
theorem mem_rkhsNormBall_iff {r : ℝ} {f : Ω → ℝ} :
    f ∈ rkhsNormBall H r ↔ ∃ h : H, ‖h‖ ≤ r ∧ ⇑h = f := Iff.rfl

end UnitBallVars

/-- Closed unit ball `{⇑h | h : H, ‖h‖ ≤ 1}` of a real RKHS `H` as a statistic class. -/
def rkhsUnitBall (H : Type*) {Ω : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [RKHS ℝ H Ω ℝ] : Set (Ω → ℝ) :=
  rkhsNormBall H 1

lemma rkhsUnitBall_def (H : Type*) {Ω : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [RKHS ℝ H Ω ℝ] :
    rkhsUnitBall H = rkhsNormBall H 1 := rfl

section UnitBallMem

variable {Ω H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [RKHS ℝ H Ω ℝ]

@[simp]
theorem mem_rkhsUnitBall_iff {f : Ω → ℝ} :
    f ∈ rkhsUnitBall H ↔ ∃ h : H, ‖h‖ ≤ 1 ∧ ⇑h = f := Iff.rfl

theorem mem_rkhsUnitBall_of_norm_le_one {h : H} (hh : ‖h‖ ≤ 1) :
    (⇑h : Ω → ℝ) ∈ rkhsUnitBall H :=
  ⟨h, hh, rfl⟩

end UnitBallMem

end UnitBall

section HilbertSupNorm

private lemma sSup_abs_clm_closedBall {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (L : H →L[ℝ] ℝ) :
    sSup ((fun h : H ↦ |L h|) '' Metric.closedBall 0 1) = ‖L‖ := by
  let ξ : H := (InnerProductSpace.toDual ℝ H).symm L
  have hL : ∀ h : H, L h = ⟪ξ, h⟫_ℝ := fun h ↦ by
    simp [ξ]
  have hnorm_ξ : ‖ξ‖ = ‖L‖ := by
    simp [ξ]
  rw [← hnorm_ξ]
  have hne : (Metric.closedBall (0 : H) 1).Nonempty := ⟨0, Metric.mem_closedBall_self zero_le_one⟩
  refine le_antisymm (csSup_le (hne.image _) ?_) ?_
  · rintro _ ⟨h, hh, rfl⟩
    have hh1 : ‖h‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hh
    dsimp only
    rw [hL h]
    calc |⟪ξ, h⟫_ℝ| ≤ ‖ξ‖ * ‖h‖ := abs_real_inner_le_norm ξ h
      _ ≤ ‖ξ‖ * 1 := mul_le_mul_of_nonneg_left hh1 (norm_nonneg ξ)
      _ = ‖ξ‖ := mul_one _
  · have hbdd : BddAbove ((fun h : H ↦ |L h|) '' Metric.closedBall 0 1) := by
      refine ⟨‖ξ‖, ?_⟩
      rintro _ ⟨h, hh, rfl⟩
      have hh1 : ‖h‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hh
      dsimp only
      rw [hL h]
      calc |⟪ξ, h⟫_ℝ| ≤ ‖ξ‖ * ‖h‖ := abs_real_inner_le_norm ξ h
        _ ≤ ‖ξ‖ * 1 := mul_le_mul_of_nonneg_left hh1 (norm_nonneg ξ)
        _ = ‖ξ‖ := mul_one _
    rcases eq_or_lt_of_le (norm_nonneg ξ) with h0 | hpos
    · rw [← h0]
      exact Real.sSup_nonneg fun _ ⟨_, _, hEq⟩ ↦ hEq ▸ abs_nonneg _
    · let u : H := ‖ξ‖⁻¹ • ξ
      have hu_mem : u ∈ Metric.closedBall (0 : H) 1 := by
        simp [u, Metric.mem_closedBall, dist_zero_right, norm_smul, inv_mul_cancel₀ hpos.ne']
      have hu_val : |L u| = ‖ξ‖ := by
        rw [hL u, real_inner_smul_right, real_inner_self_eq_norm_sq, inv_mul_eq_div, sq,
          mul_div_cancel_left₀ _ hpos.ne', abs_of_pos hpos]
      exact hu_val ▸ le_csSup hbdd ⟨u, hu_mem, rfl⟩

end HilbertSupNorm

/-! ### 2. Repaired Closed-Form Kernel Formula for RKHS MPR (Appendix D.2, Proposition 6) -/

section KernelMPR

/-- Canonical RKHS empirical mean vector `(1 / k) • ∑ i, k_{xR i}` of a finite retrieved sample
`xR : Fin k → Ω`. -/
def rkhsEmpiricalMean (H : Type*) {Ω : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [RKHS ℝ H Ω ℝ] {k : ℕ} (xR : Fin k → Ω) : H :=
  (1 / (k : ℝ)) • ∑ i : Fin k, RKHS.kerFun H (xR i) 1

variable {Ω H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [RKHS ℝ H Ω ℝ]

lemma rkhsEmpiricalMean_def {k : ℕ} (xR : Fin k → Ω) :
    rkhsEmpiricalMean H xR = (1 / (k : ℝ)) • ∑ i : Fin k, RKHS.kerFun H (xR i) 1 := rfl

/-- Realization of the empirical expectation difference over an RKHS `H` as
`RKHS.quadratureErrorCLM`. -/
theorem empiricalExpectation_sub_eq_quadratureErrorCLM {k m : ℕ}
    (xR : Fin k → Ω) (xC : Fin m → Ω) (f : H) :
    RKHS.quadratureErrorCLM (rkhsEmpiricalMean H xR) xC (fun _ ↦ 1 / (m : ℝ)) f =
      empiricalExpectation xR (⇑f) - empiricalExpectation xC (⇑f) := by
  rw [RKHS.quadratureErrorCLM_apply, rkhsEmpiricalMean_def, real_inner_smul_right, inner_sum]
  simp only [RKHS.inner_kerFun, RCLike.inner_apply, starRingEnd_apply, star_trivial, one_mul]
  have h1 : (1 / (k : ℝ)) * ∑ i : Fin k, f (xR i) = empiricalExpectation xR (⇑f) := by
    rw [empiricalExpectation_def, Fintype.card_fin, one_div]
  have h2 : ∑ j : Fin m, (1 / (m : ℝ)) * f (xC j) = empiricalExpectation xC (⇑f) := by
    rw [← Finset.mul_sum, empiricalExpectation_def, Fintype.card_fin, one_div]
  rw [h1, h2]

/-- Operator-norm characterization of `empiricalMpr (rkhsUnitBall H) xR xC` via
`RKHS.quadratureErrorCLM`. -/
theorem empiricalMpr_rkhsUnitBall_eq_norm_quadratureErrorCLM {k m : ℕ}
    (xR : Fin k → Ω) (xC : Fin m → Ω) :
    empiricalMpr (rkhsUnitBall H) xR xC =
      ‖RKHS.quadratureErrorCLM (rkhsEmpiricalMean H xR) xC (fun _ ↦ 1 / (m : ℝ))‖ := by
  let L := RKHS.quadratureErrorCLM (rkhsEmpiricalMean H xR) xC (fun _ ↦ 1 / (m : ℝ))
  have himg : (fun c ↦ |empiricalExpectation xR c - empiricalExpectation xC c|) ''
      rkhsUnitBall H = (fun h : H ↦ |L h|) '' Metric.closedBall 0 1 := by
    ext y
    constructor
    · rintro ⟨_, ⟨h, hh, rfl⟩, rfl⟩
      refine ⟨h, by simpa [Metric.mem_closedBall, dist_zero_right] using hh, ?_⟩
      dsimp only [L]
      rw [empiricalExpectation_sub_eq_quadratureErrorCLM xR xC h]
    · rintro ⟨h, hh, rfl⟩
      refine ⟨⇑h, ⟨h, by simpa [Metric.mem_closedBall, dist_zero_right] using hh, rfl⟩, ?_⟩
      dsimp only [L]
      rw [empiricalExpectation_sub_eq_quadratureErrorCLM xR xC h]
  rw [empiricalMpr_def, himg, sSup_abs_clm_closedBall]

private lemma rkhs_kernel_symm (x y : Ω) :
    RKHS.kernel H x y 1 = RKHS.kernel H y x 1 := by
  have h1 : RKHS.kernel H x y 1 = ⟪RKHS.kerFun H y (1 : ℝ), RKHS.kerFun H x (1 : ℝ)⟫_ℝ := by
    simp
  have h2 : RKHS.kernel H y x 1 = ⟪RKHS.kerFun H x (1 : ℝ), RKHS.kerFun H y (1 : ℝ)⟫_ℝ := by
    simp
  rw [h1, h2, real_inner_comm]

/-- Repaired Proposition 6 (Appendix D.2, `appendixB.tex:166-171`):
for the unit ball `rkhsUnitBall H` of a real RKHS `H` with `k` retrieved items and `m` curated
items,
`empiricalMpr (rkhsUnitBall H) xR xC = √((1/k^2) ∑ K(xR_i, xR_j) - (2/(m*k)) ∑ K(xR_i, xC_j)
  + (1/m^2) ∑ K(xC_i, xC_j))`. -/
theorem empiricalMpr_rkhsUnitBall_eq_kernel {k m : ℕ}
    (xR : Fin k → Ω) (xC : Fin m → Ω) :
    empiricalMpr (rkhsUnitBall H) xR xC =
      √((1 / (k : ℝ) ^ 2) * ∑ i : Fin k, ∑ j : Fin k, RKHS.kernel H (xR i) (xR j) 1 -
          (2 / ((m : ℝ) * (k : ℝ))) *
            ∑ i : Fin k, ∑ j : Fin m, RKHS.kernel H (xR i) (xC j) 1 +
          (1 / (m : ℝ) ^ 2) * ∑ i : Fin m, ∑ j : Fin m, RKHS.kernel H (xC i) (xC j) 1) := by
  let L := RKHS.quadratureErrorCLM (rkhsEmpiricalMean H xR) xC (fun _ ↦ 1 / (m : ℝ))
  have hsq : ‖L‖ ^ 2 =
      (1 / (k : ℝ) ^ 2) * ∑ i : Fin k, ∑ j : Fin k, RKHS.kernel H (xR i) (xR j) 1 -
        (2 / ((m : ℝ) * (k : ℝ))) *
          ∑ i : Fin k, ∑ j : Fin m, RKHS.kernel H (xR i) (xC j) 1 +
        (1 / (m : ℝ) ^ 2) * ∑ i : Fin m, ∑ j : Fin m, RKHS.kernel H (xC i) (xC j) 1 := by
    rw [RKHS.norm_quadratureErrorCLM_sq]
    have hnorm : ‖rkhsEmpiricalMean H xR‖ ^ 2 =
        (1 / (k : ℝ) ^ 2) * ∑ i : Fin k, ∑ j : Fin k, RKHS.kernel H (xR i) (xR j) 1 := by
      rw [rkhsEmpiricalMean_def, norm_smul, Real.norm_of_nonneg (one_div_nonneg.mpr
        (Nat.cast_nonneg k)), mul_pow, ← real_inner_self_eq_norm_sq, sum_inner]
      have hinner : ∑ i : Fin k, ⟪RKHS.kerFun H (xR i) 1, ∑ j : Fin k, RKHS.kerFun H (xR j) 1⟫_ℝ =
          ∑ i : Fin k, ∑ j : Fin k, RKHS.kernel H (xR i) (xR j) 1 := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [inner_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [real_inner_comm]
        simp
      rw [hinner, one_div_pow]
    have hcross : 2 * ∑ j : Fin m, (1 / (m : ℝ)) * (rkhsEmpiricalMean H xR) (xC j) =
        (2 / ((m : ℝ) * (k : ℝ))) *
          ∑ i : Fin k, ∑ j : Fin m, RKHS.kernel H (xR i) (xC j) 1 := by
      have heval : ∀ j : Fin m, (rkhsEmpiricalMean H xR) (xC j) =
          (1 / (k : ℝ)) * ∑ i : Fin k, RKHS.kernel H (xR i) (xC j) 1 := fun j ↦ by
        rw [rkhsEmpiricalMean_def, RKHS.coe_smul, Pi.smul_apply, smul_eq_mul,
          ← RKHS.eval_apply, map_sum]
        congr 1
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [RKHS.eval_apply, RKHS.kerFun_apply, rkhs_kernel_symm]
      simp_rw [heval]
      rw [Finset.sum_comm]
      have hmul : ∑ i : Fin m, (1 / (m : ℝ)) *
          ((1 / (k : ℝ)) * ∑ j : Fin k, RKHS.kernel H (xR j) (xC i) 1) =
          (1 / ((m : ℝ) * (k : ℝ))) *
            ∑ j : Fin k, ∑ i : Fin m, RKHS.kernel H (xR j) (xC i) 1 := by
        rw [Finset.sum_comm]
        simp_rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
      rw [Finset.sum_comm] at hmul
      rw [hmul]
      ring
    have hquad : ∑ i : Fin m, ∑ j : Fin m,
        (1 / (m : ℝ)) * (1 / (m : ℝ)) * RKHS.kernel H (xC i) (xC j) 1 =
        (1 / (m : ℝ) ^ 2) * ∑ i : Fin m, ∑ j : Fin m, RKHS.kernel H (xC i) (xC j) 1 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hnorm, hcross, hquad]
  rw [empiricalMpr_rkhsUnitBall_eq_norm_quadratureErrorCLM,
    ← Real.sqrt_sq (norm_nonneg L), hsq]

end KernelMPR

/-! ### 3. Population RKHS MPR and `Matrix.PosSemidef.kernelMeanEmbedding` Bridge -/

section KolmogorovBridge

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Population RKHS MPR formula on `Matrix.PosSemidef.KolmogorovSpace` via Bochner kernel mean
embedding (`Matrix.PosSemidef.kernelMeanEmbedding` and
`Matrix.PosSemidef.norm_quadratureErrorCLM_kernelMeanEmbedding_sq`). -/
theorem mpr_rkhsUnitBall_kolmogorov_eq_kernel {K : Ω → Ω → ℝ} (hk : Matrix.PosSemidef K)
    {Q : Measure Ω} (hInt : Integrable hk.kolmogorovFeature Q) {k : ℕ}
    (xR : Fin k → Ω) :
    let : RKHS ℝ hk.KolmogorovSpace Ω ℝ := hk.rkhs
    mpr (rkhsUnitBall hk.KolmogorovSpace) xR Q =
      √((∫ y, ∫ z, K z y ∂Q ∂Q) -
          (2 / (k : ℝ)) * ∑ i : Fin k, (∫ y, K (xR i) y ∂Q) +
          (1 / (k : ℝ) ^ 2) * ∑ i : Fin k, ∑ j : Fin k, K (xR i) (xR j)) := by
  intro
  let L := RKHS.quadratureErrorCLM (hk.kernelMeanEmbedding Q) xR (fun _ : Fin k ↦ (1 / (k : ℝ)))
  have heval : ∀ f : hk.KolmogorovSpace,
      |empiricalExpectation xR (⇑f) - ∫ a, (⇑f) a ∂Q| = |L f| := fun f ↦ by
    have hint_f : ∫ a, f a ∂Q = ⟪f, hk.kernelMeanEmbedding Q⟫_ℝ := by
      rw [Matrix.PosSemidef.kernelMeanEmbedding_def, ← integral_inner hInt]
      refine integral_congr_ae (ae_of_all Q fun y ↦ ?_)
      simp [hk.rkhs_apply, real_inner_comm]
    have hemp_f : empiricalExpectation xR (⇑f) = ∑ i : Fin k, (1 / (k : ℝ)) * f (xR i) := by
      rw [← Finset.mul_sum, empiricalExpectation_def, Fintype.card_fin, one_div]
    rw [RKHS.quadratureErrorCLM_apply] at *
    rw [hint_f, hemp_f, ← abs_neg, neg_sub]
  have himg : (fun c ↦ |empiricalExpectation xR c - ∫ a, c a ∂Q|) ''
      rkhsUnitBall hk.KolmogorovSpace =
      (fun f : hk.KolmogorovSpace ↦ |L f|) '' Metric.closedBall 0 1 := by
    ext y
    constructor
    · rintro ⟨_, ⟨f, hf, rfl⟩, rfl⟩
      refine ⟨f, by simpa [Metric.mem_closedBall, dist_zero_right] using hf, (heval f).symm⟩
    · rintro ⟨f, hf, rfl⟩
      refine ⟨⇑f, ⟨f, by simpa [Metric.mem_closedBall, dist_zero_right] using hf, rfl⟩,
        heval f⟩
  rw [mpr_eq_sSup, himg, sSup_abs_clm_closedBall, ← Real.sqrt_sq (norm_nonneg L)]
  have hnorm_sq := hk.norm_quadratureErrorCLM_kernelMeanEmbedding_sq hInt xR
    (fun _ : Fin k ↦ (1 / (k : ℝ)))
  have h1 : 2 * ∑ j : Fin k, (1 / (k : ℝ)) * ∫ y, K (xR j) y ∂Q =
      (2 / (k : ℝ)) * ∑ i : Fin k, ∫ y, K (xR i) y ∂Q := by
    rw [← Finset.mul_sum]; ring
  have h2 : ∑ i : Fin k, ∑ j : Fin k, (1 / (k : ℝ)) * (1 / (k : ℝ)) * K (xR i) (xR j) =
      (1 / (k : ℝ) ^ 2) * ∑ i : Fin k, ∑ j : Fin k, K (xR i) (xR j) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hnorm_sq, h1, h2]

/-- Empirical RKHS MPR on Kolmogorov space equals the kernel mean embedding distance
`‖kernelMeanEmbedding μR - kernelMeanEmbedding μC‖` (MMD equivalence from Remark 1 & Appendix
B.2). -/
theorem empiricalMpr_rkhsUnitBall_kolmogorov_eq_norm_sub [MeasurableSingletonClass Ω]
    {K : Ω → Ω → ℝ} (hk : Matrix.PosSemidef K) {k m : ℕ}
    (xR : Fin k → Ω) (xC : Fin m → Ω) :
    let : RKHS ℝ hk.KolmogorovSpace Ω ℝ := hk.rkhs
    let μR : Measure Ω := TauCeti.Probability.empiricalFiniteMeasure xR
    let μC : Measure Ω := TauCeti.Probability.empiricalFiniteMeasure xC
    empiricalMpr (rkhsUnitBall hk.KolmogorovSpace) xR xC =
      ‖hk.kernelMeanEmbedding μR - hk.kernelMeanEmbedding μC‖ := by
  intro _ μR μC
  have hmean : ∀ {N : ℕ} (x : Fin N → Ω),
      hk.kernelMeanEmbedding (TauCeti.Probability.empiricalFiniteMeasure x : Measure Ω) =
        rkhsEmpiricalMean hk.KolmogorovSpace x := by
    intro N x
    rw [Matrix.PosSemidef.kernelMeanEmbedding_def,
      TauCeti.Probability.integral_empiricalFiniteMeasure_of_measurableSingletonClass]
    rw [rkhsEmpiricalMean_def, one_div, Fintype.card_fin]
    simp_rw [hk.rkhs_kerFun_one]
  have hR_eq : hk.kernelMeanEmbedding μR = rkhsEmpiricalMean hk.KolmogorovSpace xR := hmean xR
  have hC_eq : hk.kernelMeanEmbedding μC = rkhsEmpiricalMean hk.KolmogorovSpace xC := hmean xC
  have hrep_eq :
      RKHS.quadratureRepresenter (rkhsEmpiricalMean hk.KolmogorovSpace xR) xC
          (fun _ : Fin m ↦ 1 / (m : ℝ)) =
        rkhsEmpiricalMean hk.KolmogorovSpace xR - rkhsEmpiricalMean hk.KolmogorovSpace xC := by
    rw [RKHS.quadratureRepresenter_def, rkhsEmpiricalMean_def, rkhsEmpiricalMean_def,
      ← Finset.smul_sum]
  rw [empiricalMpr_rkhsUnitBall_eq_norm_quadratureErrorCLM,
    RKHS.norm_quadratureErrorCLM_eq, hrep_eq, hR_eq, hC_eq]

end KolmogorovBridge

/-! ### 4. Intended-Domain Non-Vacuity Witness on `EuclideanSpace ℝ (Fin 2)` -/

section Witness

/-- Concrete witness of RKHS MPR on `EuclideanSpace ℝ (Fin 2)` with the linear kernel
`K(u, v) = ⟪u, v⟫_ℝ`: evaluates `empiricalMpr (rkhsUnitBall hk.KolmogorovSpace)` and matches it to
both the quadratic kernel formula and Kolmogorov mean-embedding distance. -/
theorem exists_intendedDomain_rkhs_witness :
    let K : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ := fun u v ↦ ⟪u, v⟫_ℝ
    ∃ (hk : Matrix.PosSemidef K)
      (xR : Fin 1 → EuclideanSpace ℝ (Fin 2))
      (xC : Fin 1 → EuclideanSpace ℝ (Fin 2)),
      let : RKHS ℝ hk.KolmogorovSpace (EuclideanSpace ℝ (Fin 2)) ℝ := hk.rkhs
      empiricalMpr (rkhsUnitBall hk.KolmogorovSpace) xR xC = 1 := by
  let K : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ := fun u v ↦ ⟪u, v⟫_ℝ
  have hk : Matrix.PosSemidef K := by
    refine ⟨?_, ?_⟩
    · ext u v
      change star (K v u) = K u v
      simp only [star_trivial, K]
      exact real_inner_comm u v
    · intro x
      let vSum : EuclideanSpace ℝ (Fin 2) := x.sum fun u xu ↦ xu • u
      have hsq : 0 ≤ ⟪vSum, vSum⟫_ℝ := real_inner_self_nonneg
      have hexp : ⟪vSum, vSum⟫_ℝ =
          x.sum fun u xu ↦ x.sum fun v xv ↦ star xu * K u v * xv := by
        simp only [vSum, Finsupp.sum, sum_inner, inner_sum, real_inner_smul_left,
          real_inner_smul_right]
        refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
        simp only [star_trivial, K]
        rw [real_inner_comm u v]
        ring
      exact hexp ▸ hsq
  let xR : Fin 1 → EuclideanSpace ℝ (Fin 2) := ![WithLp.toLp 2 ![1, 0]]
  let xC : Fin 1 → EuclideanSpace ℝ (Fin 2) := ![WithLp.toLp 2 ![0, 0]]
  refine ⟨hk, xR, xC, ?_⟩
  intro
  rw [empiricalMpr_rkhsUnitBall_eq_kernel (H := hk.KolmogorovSpace) xR xC]
  simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton,
    hk.rkhs_kernel_one]
  have hdot : ∀ u v : EuclideanSpace ℝ (Fin 2), K u v = u 0 * v 0 + u 1 * v 1 := fun u v ↦ by
    dsimp [K]
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp [mul_comm]
  simp [hdot, xR, xC]

end Witness

end Papers.arxiv_2407_08571
