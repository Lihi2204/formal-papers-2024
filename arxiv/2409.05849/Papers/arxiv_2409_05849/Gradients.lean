module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marvin Richter, Abhishek Y. Dubey, Axel
   Plinge, Christopher Mutschler, Daniel D. Scherer, Michael J. Hartmann, "Quantum Wasserstein
   Compilation: Unitary Compilation using the Quantum Earth Mover's Distance", arXiv:2409.05849,
   https://arxiv.org/abs/2409.05849. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_05849.FidelityBounds
public import Papers.arxiv_2409_05849.PauliAndKLocal
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Probability.IdentDistrib
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Probability.StrongLaw
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Empirical QWC Cost, Strong Law of Large Numbers, and Gradients (Propositions 3 and 4)

This module formalizes Sections 4.2 and Appendix B (`main.tex:422-445, 671-694`) of
arXiv:2409.05849:

- **Empirical QWC cost (`eq:empirical_CEM`, `main.tex:422-427`)**:
  - Equivalence with the unrestricted empirical cost when `n ≤ k`
    (`empiricalQwcCost_eq_full_of_le`), lower bound by the local Loschmidt echo test cost
    (`letCost_le_empiricalQwcCostFull`, `letCost_le_empiricalQwcCost_of_le`), exact expectation
    under the Fubini–Study measure (`integral_sample_qwc_eq_qwcCost`), and almost-sure
    convergence in the infinite-sample limit (`tendsto_empiricalQwcCostFull_ae_qwcCost`,
    `tendsto_empiricalQwcCost_ae_qwcCost`) via `ProbabilityTheory.strong_law_ae_real`.
- **Proposition 3 (`prop:EM_grad`, `eq:EM-grad`, `main.tex:438-445`)**:
  - Entrywise differentiability `HasMatrixDerivAt`, Envelope Theorem
    (`hasDerivAt_kLocalW1Dist_of_differentiableAt`,
    `deriv_kLocalW1Dist_eq_deriv_trace_of_differentiableAt`,
    `hasDerivAt_quantumW1Dist_of_differentiableAt`), and Danskin's Theorem under a unique
    traceless maximizer (`hasDerivAt_kLocalW1Dist_of_unique`,
    `deriv_kLocalW1Dist_eq_deriv_trace_of_unique`, `hasDerivAt_quantumW1Dist_of_unique`).
- **Eq. (`eq:derivatives`) & Proposition 4 (`prop:gradients`, `eq:gradients`, `main.tex:675-694`)**:
  - `hasDerivAt_empiricalQwcCost`, `hasDerivAt_empiricalQwcCostFull`,
    `hasDerivAt_empiricalQwcCostFull_zero`, and
    `hasDerivAt_empiricalQwcCost_of_unique_maximizers`.
-/

public section

namespace Papers.arxiv_2409_05849

open MeasureTheory Filter Metric Function
open scoped Matrix Topology ProbabilityTheory

/-! ### Part 1: Empirical QWC cost and Strong Law of Large Numbers (`main.tex:422-427`) -/

/-- When `n ≤ k`, the `k`-local empirical QWC cost equals the full empirical QWC cost
(`main.tex:427`). -/
theorem empiricalQwcCost_eq_full_of_le {n k : ℕ} (hk : n ≤ k)
    (U V : Matrix.unitaryGroup (QubitIndex n) ℂ)
    (A : Finset (sphere (0 : QubitSpace n) 1)) :
    empiricalQwcCost k U V A = empiricalQwcCostFull U V A := by
  rw [empiricalQwcCost_eq, empiricalQwcCostFull_eq]
  congr 1
  refine Finset.sum_congr rfl fun ψ _ ↦ ?_
  have hψ : ‖ψ.1‖ = 1 := by simp
  rw [kLocalW1Dist_eq_quantumW1Dist_of_le hk
    (Cslib.Quantum.isDensityMatrix_pureState (by rw [norm_applyUnitary, hψ]))
    (Cslib.Quantum.isDensityMatrix_pureState (by rw [norm_applyUnitary, hψ]))]

/-- On any nonempty finite probe ensemble `A`, the full empirical QWC cost upper bounds the
local Loschmidt echo test (LET) cost `C_{LET}(U, V, A) = 1 - F̄_A(U, V)` (`eq:empirical_CEM`). -/
theorem letCost_le_empiricalQwcCostFull {n : ℕ}
    (U V : Matrix.unitaryGroup (QubitIndex n) ℂ)
    {A : Finset (sphere (0 : QubitSpace n) 1)} (hA : A.Nonempty) :
    letCost U V A ≤ empiricalQwcCostFull U V A := by
  rw [letCost_eq, setAverageFidelity_eq, empiricalQwcCostFull_eq]
  have hcard_pos : (0 : ℝ) < (A.card : ℝ) := Nat.cast_pos.mpr hA.card_pos
  have h1 : (1 : ℝ) = (A.card : ℝ)⁻¹ * ∑ _ψ ∈ A, (1 : ℝ) := by
    simp [inv_mul_cancel₀ hcard_pos.ne']
  have hlhs : 1 - (A.card : ℝ)⁻¹ * ∑ ψ ∈ A,
        pureFidelity (applyUnitary V ψ.1) (applyUnitary U ψ.1) =
      (A.card : ℝ)⁻¹ * ∑ ψ ∈ A,
        (1 - pureFidelity (applyUnitary V ψ.1) (applyUnitary U ψ.1)) := by
    calc 1 - (A.card : ℝ)⁻¹ * ∑ ψ ∈ A, pureFidelity (applyUnitary V ψ.1) (applyUnitary U ψ.1)
        = (A.card : ℝ)⁻¹ * ∑ _ψ ∈ A, (1 : ℝ) -
            (A.card : ℝ)⁻¹ * ∑ ψ ∈ A, pureFidelity (applyUnitary V ψ.1) (applyUnitary U ψ.1) := by
          rw [← h1]
      _ = (A.card : ℝ)⁻¹ *
            ((∑ _ψ ∈ A, (1 : ℝ)) -
              ∑ ψ ∈ A, pureFidelity (applyUnitary V ψ.1) (applyUnitary U ψ.1)) := by
          rw [mul_sub]
      _ = (A.card : ℝ)⁻¹ * ∑ ψ ∈ A,
            (1 - pureFidelity (applyUnitary V ψ.1) (applyUnitary U ψ.1)) := by
          rw [Finset.sum_sub_distrib]
  rw [hlhs]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hcard_pos.le)
  refine Finset.sum_le_sum fun ψ _ ↦ ?_
  have hψ : ‖ψ.1‖ = 1 := by simp
  rw [pureFidelity_comm]
  exact one_sub_pureFidelity_le_quantumW1Dist_sq
    (by rw [norm_applyUnitary, hψ]) (by rw [norm_applyUnitary, hψ])

/-- When `n ≤ k` and `A` is nonempty, `letCost U V A ≤ empiricalQwcCost k U V A`. -/
theorem letCost_le_empiricalQwcCost_of_le {n k : ℕ} (hk : n ≤ k)
    (U V : Matrix.unitaryGroup (QubitIndex n) ℂ)
    {A : Finset (sphere (0 : QubitSpace n) 1)} (hA : A.Nonempty) :
    letCost U V A ≤ empiricalQwcCost k U V A := by
  rw [empiricalQwcCost_eq_full_of_le hk U V A]
  exact letCost_le_empiricalQwcCostFull U V hA

/-- Expectation of a single Fubini–Study sampled squared `W₁` distance equals `qwcCost U V`
(`main.tex:427`). -/
theorem integral_sample_qwc_eq_qwcCost {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (U V : Matrix.unitaryGroup (QubitIndex n) ℂ)
    {ξ : Ω → sphere (0 : QubitSpace n) 1}
    (hξ : AEMeasurable ξ μ)
    (hdist : Measure.map ξ μ = fubiniStudyMeasure (QubitIndex n)) :
    ∫ ω, (quantumW1Dist (Cslib.Quantum.pureState (applyUnitary U (ξ ω).1))
      (Cslib.Quantum.pureState (applyUnitary V (ξ ω).1))) ^ 2 ∂μ = qwcCost U V := by
  rw [qwcCost_eq_integral, ← hdist]
  exact (MeasureTheory.integral_map hξ
    (continuous_quantumW1Dist_pureState_sq U V).aestronglyMeasurable).symm

/-- **Strong Law of Large Numbers for full empirical QWC cost (`main.tex:427`)**:
for pairwise independent Fubini–Study random probe states `ξ_0, ξ_1, ...`, the empirical average
of `W₁(U|ξ_i⟩, V|ξ_i⟩)²` converges almost surely to `C_{QW}(U, V)`. -/
theorem tendsto_empiricalQwcCostFull_ae_qwcCost {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω}
    (U V : Matrix.unitaryGroup (QubitIndex n) ℂ)
    (ξ : ℕ → Ω → sphere (0 : QubitSpace n) 1)
    (hξ : ∀ i, Measurable (ξ i))
    (hindep : Pairwise (fun i j ↦ ξ i ⟂ᵢ[μ] ξ j))
    (hdist : ∀ i, Measure.map (ξ i) μ = fubiniStudyMeasure (QubitIndex n)) :
    ∀ᵐ ω ∂μ, Tendsto (fun m : ℕ ↦
      (m : ℝ)⁻¹ * ∑ i ∈ Finset.range m,
        (quantumW1Dist (Cslib.Quantum.pureState (applyUnitary U (ξ i ω).1))
          (Cslib.Quantum.pureState (applyUnitary V (ξ i ω).1))) ^ 2)
      atTop (𝓝 (qwcCost U V)) := by
  let g : sphere (0 : QubitSpace n) 1 → ℝ := fun ψ ↦
    (quantumW1Dist (Cslib.Quantum.pureState (applyUnitary U ψ.1))
      (Cslib.Quantum.pureState (applyUnitary V ψ.1))) ^ 2
  have hg_cont : Continuous g := continuous_quantumW1Dist_pureState_sq U V
  have hg_meas : Measurable g := hg_cont.measurable
  have hprob_fs : IsProbabilityMeasure (fubiniStudyMeasure (QubitIndex n)) :=
    isProbabilityMeasure_fubiniStudyMeasure (QubitIndex n)
  have hμ_univ : μ Set.univ = 1 := by
    have h1 := Measure.map_apply (μ := μ) (hξ 0) MeasurableSet.univ
    rw [Set.preimage_univ, hdist 0, measure_univ] at h1
    exact h1.symm
  have hprob_μ : IsProbabilityMeasure μ := ⟨hμ_univ⟩
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hg_cont.continuousOn
  have hint : Integrable (fun ω ↦ g (ξ 0 ω)) μ :=
    Integrable.of_bound (hg_meas.comp (hξ 0)).aestronglyMeasurable C
      (Filter.Eventually.of_forall fun ω ↦ hC (ξ 0 ω) (Set.mem_univ _))
  have hindepX : Pairwise ((· ⟂ᵢ[μ] ·) on fun i ω ↦ g (ξ i ω)) :=
    fun i j hij ↦ (hindep hij).comp hg_meas hg_meas
  have hidentX : ∀ i,
      ProbabilityTheory.IdentDistrib (fun ω ↦ g (ξ i ω)) (fun ω ↦ g (ξ 0 ω)) μ μ := fun i ↦
    (ProbabilityTheory.IdentDistrib.mk (hξ i).aemeasurable (hξ 0).aemeasurable
      (by rw [hdist i, hdist 0])).comp hg_meas
  have hslln := ProbabilityTheory.strong_law_ae_real (fun i ω ↦ g (ξ i ω)) hint hindepX hidentX
  have hexp : ∫ ω, g (ξ 0 ω) ∂μ = qwcCost U V :=
    integral_sample_qwc_eq_qwcCost U V (hξ 0).aemeasurable (hdist 0)
  filter_upwards [hslln] with ω hω
  rw [hexp] at hω
  refine hω.congr fun m ↦ ?_
  rw [div_eq_inv_mul]

/-- **Strong Law of Large Numbers for `k`-local empirical QWC cost when `n ≤ k` (`main.tex:427`)**:
with no locality restriction (`n ≤ k`), the empirical `k`-local QWC cost converges almost surely
to the ideal cost `C_{QW}(U, V)` as the number of Fubini–Study probe states tends to infinity. -/
theorem tendsto_empiricalQwcCost_ae_qwcCost {n k : ℕ} (hk : n ≤ k)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (U V : Matrix.unitaryGroup (QubitIndex n) ℂ)
    (ξ : ℕ → Ω → sphere (0 : QubitSpace n) 1)
    (hξ : ∀ i, Measurable (ξ i))
    (hindep : Pairwise (fun i j ↦ ξ i ⟂ᵢ[μ] ξ j))
    (hdist : ∀ i, Measure.map (ξ i) μ = fubiniStudyMeasure (QubitIndex n)) :
    ∀ᵐ ω ∂μ, Tendsto (fun m : ℕ ↦
      (m : ℝ)⁻¹ * ∑ i ∈ Finset.range m,
        (kLocalW1Dist k (Cslib.Quantum.pureState (applyUnitary U (ξ i ω).1))
          (Cslib.Quantum.pureState (applyUnitary V (ξ i ω).1))) ^ 2)
      atTop (𝓝 (qwcCost U V)) := by
  filter_upwards [tendsto_empiricalQwcCostFull_ae_qwcCost U V ξ hξ hindep hdist] with ω hω
  refine hω.congr fun m ↦ ?_
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hψ : ‖(ξ i ω).1‖ = 1 := by simp
  rw [kLocalW1Dist_eq_quantumW1Dist_of_le hk
    (Cslib.Quantum.isDensityMatrix_pureState (by rw [norm_applyUnitary, hψ]))
    (Cslib.Quantum.isDensityMatrix_pureState (by rw [norm_applyUnitary, hψ]))]

/-! ### Part 2: Matrix differentiability and Proposition 3 (`prop:EM_grad`, `eq:EM-grad`) -/

/-- Entrywise real-parameter differentiability of an `n`-qubit matrix family `ρ : ℝ → QubitMatrix n`
at `t` with derivative `ρ' : QubitMatrix n`. -/
def HasMatrixDerivAt {n : ℕ} (ρ : ℝ → QubitMatrix n) (ρ' : QubitMatrix n) (t : ℝ) : Prop :=
  ∀ x y : QubitIndex n, HasDerivAt (fun s : ℝ ↦ ρ s x y) (ρ' x y) t

/-- Characterization of `HasMatrixDerivAt`. -/
theorem hasMatrixDerivAt_iff {n : ℕ} {ρ : ℝ → QubitMatrix n} {ρ' : QubitMatrix n} {t : ℝ} :
    HasMatrixDerivAt ρ ρ' t ↔
      ∀ x y : QubitIndex n, HasDerivAt (fun s : ℝ ↦ ρ s x y) (ρ' x y) t :=
  Iff.rfl

/-- Entrywise extraction from `HasMatrixDerivAt`. -/
theorem HasMatrixDerivAt.apply {n : ℕ} {ρ : ℝ → QubitMatrix n} {ρ' : QubitMatrix n} {t : ℝ}
    (h : HasMatrixDerivAt ρ ρ' t) (x y : QubitIndex n) :
    HasDerivAt (fun s : ℝ ↦ ρ s x y) (ρ' x y) t :=
  h x y

/-- Real trace-product derivative `d/ds Re Tr[H ρ(s)] = Re Tr[H ρ'(t)]`. -/
theorem HasMatrixDerivAt.hasDerivAt_re_trace_mul {n : ℕ} {ρ : ℝ → QubitMatrix n}
    {ρ' : QubitMatrix n} {t : ℝ} (h : HasMatrixDerivAt ρ ρ' t) (H : QubitMatrix n) :
    HasDerivAt (fun s : ℝ ↦ (H * ρ s).trace.re) (H * ρ').trace.re t := by
  have hsum : HasDerivAt
      (fun s : ℝ ↦ ∑ x : QubitIndex n, ∑ y : QubitIndex n, H x y * ρ s y x)
      (∑ x : QubitIndex n, ∑ y : QubitIndex n, H x y * ρ' y x) t := by
    refine HasDerivAt.fun_sum fun x _ ↦ ?_
    refine HasDerivAt.fun_sum fun y _ ↦ ?_
    exact (h y x).const_mul (H x y)
  have hre : HasDerivAt (fun s : ℝ ↦
      (∑ x : QubitIndex n, ∑ y : QubitIndex n, H x y * ρ s y x).re)
      (∑ x : QubitIndex n, ∑ y : QubitIndex n, H x y * ρ' y x).re t :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hsum
  have heq_f : (fun s : ℝ ↦ (∑ x : QubitIndex n, ∑ y : QubitIndex n, H x y * ρ s y x).re) =
      fun s ↦ (H * ρ s).trace.re := by
    funext s; simp [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  have heq_d : (∑ x : QubitIndex n, ∑ y : QubitIndex n, H x y * ρ' y x).re =
      (H * ρ').trace.re := by
    simp [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  rwa [heq_f, heq_d] at hre

/-- Real trace-product derivative `d/ds Re Tr[ρ(s) H] = Re Tr[ρ'(t) H]`. -/
theorem HasMatrixDerivAt.hasDerivAt_re_trace_mul_right {n : ℕ} {ρ : ℝ → QubitMatrix n}
    {ρ' : QubitMatrix n} {t : ℝ} (h : HasMatrixDerivAt ρ ρ' t) (H : QubitMatrix n) :
    HasDerivAt (fun s : ℝ ↦ (ρ s * H).trace.re) (ρ' * H).trace.re t := by
  have h1 := h.hasDerivAt_re_trace_mul H
  have heq_f : (fun s : ℝ ↦ (H * ρ s).trace.re) = fun s ↦ (ρ s * H).trace.re := by
    funext s; rw [Matrix.trace_mul_comm]
  rw [heq_f, Matrix.trace_mul_comm] at h1
  exact h1

/-- Derivative of `s ↦ pureState (applyUnitary (U s) ψ)` for a differentiable unitary curve `U`. -/
theorem HasMatrixDerivAt.pureState_applyUnitary {n : ℕ}
    {U : ℝ → Matrix.unitaryGroup (QubitIndex n) ℂ} {U' : QubitMatrix n} {t : ℝ}
    (hU : HasMatrixDerivAt (fun s ↦ (U s : QubitMatrix n)) U' t) (ψ : QubitSpace n) :
    HasMatrixDerivAt
      (fun s ↦ Cslib.Quantum.pureState (applyUnitary (U s) ψ))
      (U' * Cslib.Quantum.pureState ψ * (U t : QubitMatrix n)ᴴ +
        (U t : QubitMatrix n) * Cslib.Quantum.pureState ψ * U'ᴴ) t := by
  intro x y
  have hv : ∀ z : QubitIndex n,
      HasDerivAt (fun s ↦ (applyUnitary (U s) ψ).ofLp z) (∑ a, U' z a * ψ.ofLp a) t := by
    intro z
    have hsum : HasDerivAt (fun s ↦ ∑ a : QubitIndex n, (U s : QubitMatrix n) z a * ψ.ofLp a)
        (∑ a : QubitIndex n, U' z a * ψ.ofLp a) t :=
      HasDerivAt.fun_sum fun a _ ↦ (hU z a).mul_const (ψ.ofLp a)
    refine hsum.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ ?_)
    change ((U s : QubitMatrix n) *ᵥ ψ.ofLp) z = _
    simp [Matrix.mulVec, dotProduct]
  have hconj : HasDerivAt (fun s ↦ star ((applyUnitary (U s) ψ).ofLp y))
      (star (∑ b, U' y b * ψ.ofLp b)) t :=
    (Complex.conjCLE.hasFDerivAt.comp_hasDerivAt t (hv y)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ rfl)
  have hprod := (hv x).mul hconj
  have hfn : (fun s ↦ Cslib.Quantum.pureState (applyUnitary (U s) ψ) x y) =
      fun s ↦ (applyUnitary (U s) ψ).ofLp x * star ((applyUnitary (U s) ψ).ofLp y) := by
    funext s
    rw [Cslib.Quantum.pureState_apply]
  have hval : (∑ a, U' x a * ψ.ofLp a) * star ((applyUnitary (U t) ψ).ofLp y) +
      (applyUnitary (U t) ψ).ofLp x * star (∑ b, U' y b * ψ.ofLp b) =
      (U' * Cslib.Quantum.pureState ψ * (U t : QubitMatrix n)ᴴ +
        (U t : QubitMatrix n) * Cslib.Quantum.pureState ψ * U'ᴴ) x y := by
    have hUtx : (applyUnitary (U t) ψ).ofLp x = ∑ a, (U t : QubitMatrix n) x a * ψ.ofLp a := by
      change ((U t : QubitMatrix n) *ᵥ ψ.ofLp) x = _
      simp [Matrix.mulVec, dotProduct]
    have hUty : (applyUnitary (U t) ψ).ofLp y = ∑ b, (U t : QubitMatrix n) y b * ψ.ofLp b := by
      change ((U t : QubitMatrix n) *ᵥ ψ.ofLp) y = _
      simp [Matrix.mulVec, dotProduct]
    rw [hUtx, hUty, Matrix.add_apply]
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Cslib.Quantum.pureState_apply,
      star_sum, star_mul', Finset.sum_mul, Finset.mul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
      ring
    · refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
      ring
  rw [hfn, ← hval]
  exact hprod

private theorem hasDerivAt_re_trace_mul_sub {n : ℕ} {ρ : ℝ → QubitMatrix n}
    {ρ' σ H : QubitMatrix n} {t : ℝ} (h : HasMatrixDerivAt ρ ρ' t) :
    HasDerivAt (fun s : ℝ ↦ (H * (ρ s - σ)).trace.re) (ρ' * H).trace.re t := by
  have h1 := (h.hasDerivAt_re_trace_mul H).sub_const (H * σ).trace.re
  have heq : (fun s : ℝ ↦ (H * ρ s).trace.re - (H * σ).trace.re) =
      fun s ↦ (H * (ρ s - σ)).trace.re := by
    funext s
    rw [mul_sub, Matrix.trace_sub, Complex.sub_re]
  rw [heq, Matrix.trace_mul_comm] at h1
  exact h1

/-- **Proposition 3 (`prop:EM_grad`, `eq:EM-grad`, Envelope Theorem form, `main.tex:438-445`)**:
if `s ↦ W₁^{(k)}(ρ(s), σ)` is differentiable at `t`, `ρ` is entrywise differentiable at `t` with
derivative `ρ'`, and `H_W` is any `k`-local observable with `‖H_W‖_L ≤ 1` attaining
`W₁^{(k)}(ρ(t), σ)`, then
`(d/ds) W₁^{(k)}(ρ(s), σ)|_{s=t} = Re Tr[ρ'(t) H_W] = (d/ds) Re Tr[ρ(s) H_W]|_{s=t}`. -/
theorem hasDerivAt_kLocalW1Dist_of_differentiableAt {n : ℕ} (k : ℕ)
    {ρ : ℝ → QubitMatrix n} {ρ' σ H_W : QubitMatrix n} {t : ℝ}
    (hρ_dm : ∀ s, Cslib.Quantum.IsDensityMatrix (ρ s))
    (hσ : Cslib.Quantum.IsDensityMatrix σ)
    (hρ_deriv : HasMatrixDerivAt ρ ρ' t)
    (hH_k : IsKLocalObservable k H_W)
    (hH_lip : quantumLipschitzNorm H_W ≤ 1)
    (hH_opt : kLocalW1Dist k (ρ t) σ = (H_W * (ρ t - σ)).trace.re)
    (hdiff : DifferentiableAt ℝ (fun s ↦ kLocalW1Dist k (ρ s) σ) t) :
    HasDerivAt (fun s ↦ kLocalW1Dist k (ρ s) σ) (ρ' * H_W).trace.re t := by
  have hf' : HasDerivAt (fun s ↦ kLocalW1Dist k (ρ s) σ)
      (deriv (fun s ↦ kLocalW1Dist k (ρ s) σ) t) t := hdiff.hasDerivAt
  have hlin : HasDerivAt (fun s ↦ (H_W * (ρ s - σ)).trace.re) (ρ' * H_W).trace.re t :=
    hasDerivAt_re_trace_mul_sub hρ_deriv
  have hmin : IsLocalMin (fun s ↦ kLocalW1Dist k (ρ s) σ - (H_W * (ρ s - σ)).trace.re) t := by
    refine Filter.Eventually.of_forall fun s ↦ ?_
    change kLocalW1Dist k (ρ t) σ - (H_W * (ρ t - σ)).trace.re ≤
      kLocalW1Dist k (ρ s) σ - (H_W * (ρ s - σ)).trace.re
    rw [hH_opt, sub_self]
    have hle := (isGreatest_kLocalW1Dist k (hρ_dm s) hσ).2 ⟨H_W, hH_k, hH_lip, rfl⟩
    linarith
  have hzero : deriv (fun s ↦ kLocalW1Dist k (ρ s) σ) t - (ρ' * H_W).trace.re = 0 :=
    hmin.hasDerivAt_eq_zero (hf'.sub hlin)
  have hf'_eq : deriv (fun s ↦ kLocalW1Dist k (ρ s) σ) t = (ρ' * H_W).trace.re :=
    sub_eq_zero.mp hzero
  rwa [hf'_eq] at hf'

/-- Literal `deriv` equality matching `eq:EM-grad` (`main.tex:443`) under differentiability. -/
theorem deriv_kLocalW1Dist_eq_deriv_trace_of_differentiableAt {n : ℕ} (k : ℕ)
    {ρ : ℝ → QubitMatrix n} {ρ' σ H_W : QubitMatrix n} {t : ℝ}
    (hρ_dm : ∀ s, Cslib.Quantum.IsDensityMatrix (ρ s))
    (hσ : Cslib.Quantum.IsDensityMatrix σ)
    (hρ_deriv : HasMatrixDerivAt ρ ρ' t)
    (hH_k : IsKLocalObservable k H_W)
    (hH_lip : quantumLipschitzNorm H_W ≤ 1)
    (hH_opt : kLocalW1Dist k (ρ t) σ = (H_W * (ρ t - σ)).trace.re)
    (hdiff : DifferentiableAt ℝ (fun s ↦ kLocalW1Dist k (ρ s) σ) t) :
    deriv (fun s ↦ kLocalW1Dist k (ρ s) σ) t = deriv (fun s ↦ (ρ s * H_W).trace.re) t := by
  rw [(hasDerivAt_kLocalW1Dist_of_differentiableAt k hρ_dm hσ hρ_deriv hH_k hH_lip hH_opt
      hdiff).deriv,
    (hρ_deriv.hasDerivAt_re_trace_mul_right H_W).deriv]

/-- Full `W₁` Envelope Theorem (`prop:EM_grad`, `eq:EM-grad`). -/
theorem hasDerivAt_quantumW1Dist_of_differentiableAt {n : ℕ}
    {ρ : ℝ → QubitMatrix n} {ρ' σ H_W : QubitMatrix n} {t : ℝ}
    (hρ_dm : ∀ s, Cslib.Quantum.IsDensityMatrix (ρ s))
    (hσ : Cslib.Quantum.IsDensityMatrix σ)
    (hρ_deriv : HasMatrixDerivAt ρ ρ' t)
    (hH_herm : H_W.IsHermitian)
    (hH_lip : quantumLipschitzNorm H_W ≤ 1)
    (hH_opt : quantumW1Dist (ρ t) σ = (H_W * (ρ t - σ)).trace.re)
    (hdiff : DifferentiableAt ℝ (fun s ↦ quantumW1Dist (ρ s) σ) t) :
    HasDerivAt (fun s ↦ quantumW1Dist (ρ s) σ) (ρ' * H_W).trace.re t := by
  have heq : (fun s ↦ kLocalW1Dist n (ρ s) σ) = fun s ↦ quantumW1Dist (ρ s) σ := by
    funext s; exact kLocalW1Dist_eq_quantumW1Dist_of_le le_rfl (hρ_dm s) hσ
  have h1 := hasDerivAt_kLocalW1Dist_of_differentiableAt n hρ_dm hσ hρ_deriv
    (isKLocalObservable_of_le le_rfl hH_herm) hH_lip
    (by rw [kLocalW1Dist_eq_quantumW1Dist_of_le le_rfl (hρ_dm t) hσ]; exact hH_opt)
    (by rwa [heq])
  rwa [heq] at h1

private theorem tendsto_re_trace_mul {n : ℕ} {α : Type*} {l : Filter α}
    {A B : α → QubitMatrix n} {A₀ B₀ : QubitMatrix n}
    (hA : Tendsto A l (𝓝 A₀)) (hB : Tendsto B l (𝓝 B₀)) :
    Tendsto (fun a ↦ (A a * B a).trace.re) l (𝓝 (A₀ * B₀).trace.re) := by
  have hAxy : ∀ x y : QubitIndex n, Tendsto (fun a ↦ A a x y) l (𝓝 (A₀ x y)) := fun x y ↦
    tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hA x) y
  have hBxy : ∀ x y : QubitIndex n, Tendsto (fun a ↦ B a x y) l (𝓝 (B₀ x y)) := fun x y ↦
    tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hB x) y
  have htsum : ∀ (s : Finset (QubitIndex n)) (f : QubitIndex n → α → ℂ) (c : QubitIndex n → ℂ),
      (∀ i ∈ s, Tendsto (f i) l (𝓝 (c i))) →
      Tendsto (fun a ↦ ∑ i ∈ s, f i a) l (𝓝 (∑ i ∈ s, c i)) := by
    intro s f c hf
    induction s using Finset.cons_induction with
    | empty => simpa using tendsto_const_nhds
    | cons j s hj ih =>
      simp only [Finset.sum_cons]
      exact (hf j (Finset.mem_cons_self _ _)).add
        (ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi))
  have hsum : Tendsto (fun a ↦ ∑ x : QubitIndex n, ∑ y : QubitIndex n, A a x y * B a y x)
      l (𝓝 (∑ x : QubitIndex n, ∑ y : QubitIndex n, A₀ x y * B₀ y x)) :=
    htsum Finset.univ _ _ fun x _ ↦ htsum Finset.univ _ _ fun y _ ↦ (hAxy x y).mul (hBxy y x)
  have hre : Tendsto (fun a ↦ (∑ x : QubitIndex n, ∑ y : QubitIndex n, A a x y * B a y x).re)
      l (𝓝 (∑ x : QubitIndex n, ∑ y : QubitIndex n, A₀ x y * B₀ y x).re) :=
    Complex.continuous_re.continuousAt.tendsto.comp hsum
  simpa [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply] using hre

private theorem HasMatrixDerivAt.continuousAt {n : ℕ} {ρ : ℝ → QubitMatrix n}
    {ρ' : QubitMatrix n} {t : ℝ} (h : HasMatrixDerivAt ρ ρ' t) :
    ContinuousAt ρ t :=
  tendsto_pi_nhds.mpr fun x ↦ tendsto_pi_nhds.mpr fun y ↦ (h x y).continuousAt

private theorem HasMatrixDerivAt.tendsto_slope {n : ℕ} {ρ : ℝ → QubitMatrix n}
    {ρ' : QubitMatrix n} {t : ℝ} (h : HasMatrixDerivAt ρ ρ' t) :
    Tendsto (fun s : ℝ ↦ (((s - t)⁻¹ : ℝ) : ℂ) • (ρ s - ρ t)) (𝓝[≠] t) (𝓝 ρ') :=
  tendsto_pi_nhds.mpr fun x ↦ tendsto_pi_nhds.mpr fun y ↦ by
    have hxy : Tendsto (slope (fun s ↦ ρ s x y) t) (𝓝[≠] t) (𝓝 (ρ' x y)) :=
      hasDerivAt_iff_tendsto_slope.mp (h x y)
    refine hxy.congr fun s ↦ ?_
    simp [slope, Matrix.smul_apply, Matrix.sub_apply, Complex.real_smul]

/-- **Proposition 3 (`prop:EM_grad`, `eq:EM-grad`, Danskin's Theorem form, `main.tex:438-445`)**:
if `ρ` is entrywise differentiable at `t` with derivative `ρ'` and `H_W` is the **unique**
traceless `k`-local observable with `‖H_W‖_L ≤ 1` maximizing `Re Tr[H (ρ(t) - σ)]`, then
`s ↦ W₁^{(k)}(ρ(s), σ)` is differentiable at `t` with derivative `Re Tr[ρ'(t) H_W]`. -/
theorem hasDerivAt_kLocalW1Dist_of_unique {n : ℕ} (k : ℕ)
    {ρ : ℝ → QubitMatrix n} {ρ' σ H_W : QubitMatrix n} {t : ℝ}
    (hρ_dm : ∀ s, Cslib.Quantum.IsDensityMatrix (ρ s))
    (hσ : Cslib.Quantum.IsDensityMatrix σ)
    (hρ_deriv : HasMatrixDerivAt ρ ρ' t)
    (hH_k : IsKLocalObservable k H_W)
    (hH_tr : H_W.trace = 0)
    (hH_lip : quantumLipschitzNorm H_W ≤ 1)
    (hH_opt : kLocalW1Dist k (ρ t) σ = (H_W * (ρ t - σ)).trace.re)
    (hH_uniq : ∀ H : QubitMatrix n,
      IsKLocalObservable k H → H.trace = 0 → quantumLipschitzNorm H ≤ 1 →
      (H * (ρ t - σ)).trace.re = kLocalW1Dist k (ρ t) σ → H = H_W) :
    HasDerivAt (fun s ↦ kLocalW1Dist k (ρ s) σ) (ρ' * H_W).trace.re t := by
  classical
  let K : Set (QubitMatrix n) :=
    { H | IsKLocalObservable k H ∧ H.trace = 0 ∧ quantumLipschitzNorm H ≤ 1 }
  have hK_comp : IsCompact K := isCompact_kLocal_traceless_unit_ball n k
  have hchoose : ∀ s : ℝ, ∃ H ∈ K, kLocalW1Dist k (ρ s) σ = (H * (ρ s - σ)).trace.re := fun s ↦ by
    obtain ⟨H, hHk, hHtr, hHlip, hval⟩ := (isGreatest_kLocalW1Dist_traceless k (hρ_dm s) hσ).1
    exact ⟨H, ⟨hHk, hHtr, hHlip⟩, hval⟩
  choose Hs hHs_mem hHs_opt using hchoose
  -- Step 1: By compactness of `K` and uniqueness at `t`, `Hs s → H_W` as `s → t`.
  have hHs_tendsto : Tendsto Hs (𝓝 t) (𝓝 H_W) := by
    refine hK_comp.tendsto_nhds_of_unique_mapClusterPt (Filter.Eventually.of_forall hHs_mem) ?_
    intro H' hH'_mem hcl
    let l : Filter ℝ := Filter.comap Hs (𝓝 H') ⊓ 𝓝 t
    have hl_ne : l.NeBot := by
      have hmap : (Filter.map Hs l).NeBot := by
        have hpush : Filter.map Hs l = 𝓝 H' ⊓ Filter.map Hs (𝓝 t) := Filter.push_pull' _ _ _
        rw [hpush]
        exact hcl
      exact (Filter.map_neBot_iff Hs).mp hmap
    have hHs_l : Tendsto Hs l (𝓝 H') := tendsto_comap.mono_left inf_le_left
    have hρ_l : Tendsto (fun s ↦ ρ s - σ) l (𝓝 (ρ t - σ)) :=
      (hρ_deriv.continuousAt.tendsto.sub tendsto_const_nhds).mono_left inf_le_right
    have hlim_rhs : Tendsto (fun s ↦ (Hs s * (ρ s - σ)).trace.re)
        l (𝓝 (H' * (ρ t - σ)).trace.re) :=
      tendsto_re_trace_mul hHs_l hρ_l
    have hlim_lhs : Tendsto (fun s ↦ (H_W * (ρ s - σ)).trace.re)
        l (𝓝 (H_W * (ρ t - σ)).trace.re) :=
      tendsto_re_trace_mul tendsto_const_nhds hρ_l
    have hge : (H_W * (ρ t - σ)).trace.re ≤ (H' * (ρ t - σ)).trace.re := by
      refine le_of_tendsto_of_tendsto hlim_lhs hlim_rhs (Filter.Eventually.of_forall fun s ↦ ?_)
      dsimp only
      rw [← hHs_opt s]
      exact (isGreatest_kLocalW1Dist_traceless k (hρ_dm s) hσ).2 ⟨H_W, hH_k, hH_tr, hH_lip, rfl⟩
    have hle : (H' * (ρ t - σ)).trace.re ≤ kLocalW1Dist k (ρ t) σ :=
      (isGreatest_kLocalW1Dist_traceless k (hρ_dm t) hσ).2
        ⟨H', hH'_mem.1, hH'_mem.2.1, hH'_mem.2.2, rfl⟩
    have heq_val : (H' * (ρ t - σ)).trace.re = kLocalW1Dist k (ρ t) σ :=
      le_antisymm hle (hH_opt.symm ▸ hge)
    exact hH_uniq H' hH'_mem.1 hH'_mem.2.1 hH'_mem.2.2 heq_val
  -- Step 2: Two-sided slope sandwich along `𝓝[≠] t`.
  let f : ℝ → ℝ := fun s ↦ kLocalW1Dist k (ρ s) σ
  let q : ℝ → QubitMatrix n := fun s ↦ (((s - t)⁻¹ : ℝ) : ℂ) • (ρ s - ρ t)
  let L : ℝ := (H_W * ρ').trace.re
  have hL_eq : L = (ρ' * H_W).trace.re := by dsimp only [L]; rw [Matrix.trace_mul_comm]
  rw [← hL_eq, hasDerivAt_iff_tendsto_slope]
  have hq_lim : Tendsto q (𝓝[≠] t) (𝓝 ρ') := hρ_deriv.tendsto_slope
  have hHs_lim' : Tendsto Hs (𝓝[≠] t) (𝓝 H_W) := hHs_tendsto.mono_left nhdsWithin_le_nhds
  have h1_lim : Tendsto (fun s ↦ (H_W * q s).trace.re) (𝓝[≠] t) (𝓝 L) :=
    tendsto_re_trace_mul tendsto_const_nhds hq_lim
  have h2_lim : Tendsto (fun s ↦ (Hs s * q s).trace.re) (𝓝[≠] t) (𝓝 L) :=
    tendsto_re_trace_mul hHs_lim' hq_lim
  have hmax_lim : Tendsto (fun s ↦ max |(H_W * q s).trace.re - L| |(Hs s * q s).trace.re - L|)
      (𝓝[≠] t) (𝓝 0) := by
    have h1' : Tendsto (fun s ↦ |(H_W * q s).trace.re - L|) (𝓝[≠] t) (𝓝 0) := by
      simpa using (h1_lim.sub (tendsto_const_nhds (x := L))).abs
    have h2' : Tendsto (fun s ↦ |(Hs s * q s).trace.re - L|) (𝓝[≠] t) (𝓝 0) := by
      simpa using (h2_lim.sub (tendsto_const_nhds (x := L))).abs
    simpa using h1'.max h2'
  have hsqueeze : Tendsto (fun s ↦ |slope f t s - L|) (𝓝[≠] t) (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hmax_lim
      (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _) ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hne : s ≠ t := hs
    have hdiff_lb : (H_W * (ρ s - ρ t)).trace.re ≤ f s - f t := by
      dsimp only [f]
      have hfs : (H_W * (ρ s - σ)).trace.re ≤ kLocalW1Dist k (ρ s) σ :=
        (isGreatest_kLocalW1Dist_traceless k (hρ_dm s) hσ).2 ⟨H_W, hH_k, hH_tr, hH_lip, rfl⟩
      have hsub : (H_W * (ρ s - σ)).trace.re - (H_W * (ρ t - σ)).trace.re =
          (H_W * (ρ s - ρ t)).trace.re := by
        rw [← Complex.sub_re, ← Matrix.trace_sub, ← mul_sub]
        congr 3; abel
      linarith
    have hdiff_ub : f s - f t ≤ (Hs s * (ρ s - ρ t)).trace.re := by
      dsimp only [f]
      have hft : (Hs s * (ρ t - σ)).trace.re ≤ kLocalW1Dist k (ρ t) σ :=
        (isGreatest_kLocalW1Dist_traceless k (hρ_dm t) hσ).2
          ⟨Hs s, (hHs_mem s).1, (hHs_mem s).2.1, (hHs_mem s).2.2, rfl⟩
      have hsub : (Hs s * (ρ s - σ)).trace.re - (Hs s * (ρ t - σ)).trace.re =
          (Hs s * (ρ s - ρ t)).trace.re := by
        rw [← Complex.sub_re, ← Matrix.trace_sub, ← mul_sub]
        congr 3; abel
      linarith [hHs_opt s]
    have hscale : ∀ A : QubitMatrix n,
        (s - t)⁻¹ * (A * (ρ s - ρ t)).trace.re = (A * q s).trace.re := by
      intro A
      dsimp only [q]
      rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero]
    have hslope_eq : slope f t s = (s - t)⁻¹ * (f s - f t) := by
      simp [slope, smul_eq_mul]
    rw [hslope_eq]
    let a : ℝ := (H_W * q s).trace.re
    let b : ℝ := (Hs s * q s).trace.re
    have ha_le : |a - L| ≤ max |a - L| |b - L| := le_max_left _ _
    have hb_le : |b - L| ≤ max |a - L| |b - L| := le_max_right _ _
    have ha_abs := abs_le.mp (le_refl |a - L|)
    have hb_abs := abs_le.mp (le_refl |b - L|)
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hinv_neg : (s - t)⁻¹ < 0 := inv_lt_zero.mpr (sub_neg.mpr hlt)
      have hub : (s - t)⁻¹ * (f s - f t) ≤ a := by
        dsimp only [a]; rw [← hscale H_W]
        exact mul_le_mul_of_nonpos_left hdiff_lb hinv_neg.le
      have hlb : b ≤ (s - t)⁻¹ * (f s - f t) := by
        dsimp only [b]; rw [← hscale (Hs s)]
        exact mul_le_mul_of_nonpos_left hdiff_ub hinv_neg.le
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    · have hinv_pos : 0 < (s - t)⁻¹ := inv_pos.mpr (sub_pos.mpr hgt)
      have hlb : a ≤ (s - t)⁻¹ * (f s - f t) := by
        dsimp only [a]; rw [← hscale H_W]
        exact mul_le_mul_of_nonneg_left hdiff_lb hinv_pos.le
      have hub : (s - t)⁻¹ * (f s - f t) ≤ b := by
        dsimp only [b]; rw [← hscale (Hs s)]
        exact mul_le_mul_of_nonneg_left hdiff_ub hinv_pos.le
      exact abs_le.mpr ⟨by linarith, by linarith⟩
  rw [Metric.tendsto_nhds] at hsqueeze ⊢
  intro ε hε
  filter_upwards [hsqueeze ε hε] with s hs
  simpa [Real.dist_eq, abs_abs] using hs

/-- Literal `deriv` equality matching `eq:EM-grad` (`main.tex:443`) under Danskin uniqueness. -/
theorem deriv_kLocalW1Dist_eq_deriv_trace_of_unique {n : ℕ} (k : ℕ)
    {ρ : ℝ → QubitMatrix n} {ρ' σ H_W : QubitMatrix n} {t : ℝ}
    (hρ_dm : ∀ s, Cslib.Quantum.IsDensityMatrix (ρ s))
    (hσ : Cslib.Quantum.IsDensityMatrix σ)
    (hρ_deriv : HasMatrixDerivAt ρ ρ' t)
    (hH_k : IsKLocalObservable k H_W)
    (hH_tr : H_W.trace = 0)
    (hH_lip : quantumLipschitzNorm H_W ≤ 1)
    (hH_opt : kLocalW1Dist k (ρ t) σ = (H_W * (ρ t - σ)).trace.re)
    (hH_uniq : ∀ H : QubitMatrix n,
      IsKLocalObservable k H → H.trace = 0 → quantumLipschitzNorm H ≤ 1 →
      (H * (ρ t - σ)).trace.re = kLocalW1Dist k (ρ t) σ → H = H_W) :
    deriv (fun s ↦ kLocalW1Dist k (ρ s) σ) t = deriv (fun s ↦ (ρ s * H_W).trace.re) t := by
  rw [(hasDerivAt_kLocalW1Dist_of_unique k hρ_dm hσ hρ_deriv hH_k hH_tr hH_lip hH_opt
      hH_uniq).deriv,
    (hρ_deriv.hasDerivAt_re_trace_mul_right H_W).deriv]

/-- Full `W₁` Danskin's Theorem (`prop:EM_grad`, `eq:EM-grad`). -/
theorem hasDerivAt_quantumW1Dist_of_unique {n : ℕ}
    {ρ : ℝ → QubitMatrix n} {ρ' σ H_W : QubitMatrix n} {t : ℝ}
    (hρ_dm : ∀ s, Cslib.Quantum.IsDensityMatrix (ρ s))
    (hσ : Cslib.Quantum.IsDensityMatrix σ)
    (hρ_deriv : HasMatrixDerivAt ρ ρ' t)
    (hH_herm : H_W.IsHermitian)
    (hH_tr : H_W.trace = 0)
    (hH_lip : quantumLipschitzNorm H_W ≤ 1)
    (hH_opt : quantumW1Dist (ρ t) σ = (H_W * (ρ t - σ)).trace.re)
    (hH_uniq : ∀ H : QubitMatrix n,
      H.IsHermitian → H.trace = 0 → quantumLipschitzNorm H ≤ 1 →
      (H * (ρ t - σ)).trace.re = quantumW1Dist (ρ t) σ → H = H_W) :
    HasDerivAt (fun s ↦ quantumW1Dist (ρ s) σ) (ρ' * H_W).trace.re t := by
  have heq : (fun s ↦ kLocalW1Dist n (ρ s) σ) = fun s ↦ quantumW1Dist (ρ s) σ := by
    funext s; exact kLocalW1Dist_eq_quantumW1Dist_of_le le_rfl (hρ_dm s) hσ
  have h1 := hasDerivAt_kLocalW1Dist_of_unique n hρ_dm hσ hρ_deriv
    (isKLocalObservable_of_le le_rfl hH_herm) hH_tr hH_lip
    (by rw [kLocalW1Dist_eq_quantumW1Dist_of_le le_rfl (hρ_dm t) hσ]; exact hH_opt)
    (fun H hHk htr hlip hval ↦
      hH_uniq H (isKLocalObservable_isHermitian hHk) htr hlip
        (by rw [← kLocalW1Dist_eq_quantumW1Dist_of_le le_rfl (hρ_dm t) hσ]; exact hval))
  rwa [heq] at h1

/-! ### Part 3: Eq. (`eq:derivatives`) and Proposition 4 (`prop:gradients`, `eq:gradients`) -/

/-- **Equation (`eq:derivatives`, `main.tex:432-435`)**:
derivative of the `k`-local empirical QWC cost with respect to a parameter `θ` at `t`. -/
theorem hasDerivAt_empiricalQwcCost {n : ℕ} (k : ℕ)
    (U : ℝ → Matrix.unitaryGroup (QubitIndex n) ℂ)
    (V : Matrix.unitaryGroup (QubitIndex n) ℂ)
    (A : Finset (sphere (0 : QubitSpace n) 1))
    (t : ℝ) (w' : sphere (0 : QubitSpace n) 1 → ℝ)
    (hw : ∀ ψ ∈ A, HasDerivAt
      (fun s ↦ kLocalW1Dist k (Cslib.Quantum.pureState (applyUnitary (U s) ψ.1))
        (Cslib.Quantum.pureState (applyUnitary V ψ.1)))
      (w' ψ) t) :
    HasDerivAt (fun s ↦ empiricalQwcCost k (U s) V A)
      ((A.card : ℝ)⁻¹ * ∑ ψ ∈ A,
        2 * kLocalW1Dist k (Cslib.Quantum.pureState (applyUnitary (U t) ψ.1))
          (Cslib.Quantum.pureState (applyUnitary V ψ.1)) * w' ψ) t := by
  have heq : (fun s ↦ empiricalQwcCost k (U s) V A) =
      fun s ↦ (A.card : ℝ)⁻¹ * ∑ ψ ∈ A,
        (kLocalW1Dist k (Cslib.Quantum.pureState (applyUnitary (U s) ψ.1))
          (Cslib.Quantum.pureState (applyUnitary V ψ.1))) ^ 2 := by
    funext s; exact empiricalQwcCost_eq k (U s) V A
  rw [heq]
  refine HasDerivAt.const_mul (A.card : ℝ)⁻¹ ?_
  refine HasDerivAt.fun_sum fun ψ hψ ↦ ?_
  have hmul := (hw ψ hψ).mul (hw ψ hψ)
  refine (hmul.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ sq _)).congr_deriv
    (by ring)

/-- **Proposition 4 (`prop:gradients`, `eq:gradients`, general parameter `t`, `main.tex:675-694`)**:
derivative of the full empirical QWC cost with respect to `t`. -/
theorem hasDerivAt_empiricalQwcCostFull {n : ℕ}
    (U : ℝ → Matrix.unitaryGroup (QubitIndex n) ℂ)
    (V : Matrix.unitaryGroup (QubitIndex n) ℂ)
    (A : Finset (sphere (0 : QubitSpace n) 1))
    (t : ℝ) (w' : sphere (0 : QubitSpace n) 1 → ℝ)
    (hw : ∀ ψ ∈ A, HasDerivAt
      (fun s ↦ quantumW1Dist (Cslib.Quantum.pureState (applyUnitary (U s) ψ.1))
        (Cslib.Quantum.pureState (applyUnitary V ψ.1)))
      (w' ψ) t) :
    HasDerivAt (fun s ↦ empiricalQwcCostFull (U s) V A)
      (∑ ψ ∈ A, (2 / (A.card : ℝ)) *
        quantumW1Dist (Cslib.Quantum.pureState (applyUnitary (U t) ψ.1))
          (Cslib.Quantum.pureState (applyUnitary V ψ.1)) * w' ψ) t := by
  have heq : (fun s ↦ empiricalQwcCostFull (U s) V A) = fun s ↦ empiricalQwcCost n (U s) V A := by
    funext s; exact (empiricalQwcCost_eq_full_of_le le_rfl (U s) V A).symm
  have hw' : ∀ ψ ∈ A, HasDerivAt
      (fun s ↦ kLocalW1Dist n (Cslib.Quantum.pureState (applyUnitary (U s) ψ.1))
        (Cslib.Quantum.pureState (applyUnitary V ψ.1)))
      (w' ψ) t := fun ψ hψ ↦ by
    refine (hw ψ hψ).congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ ?_)
    have hψ_norm : ‖ψ.1‖ = 1 := by simp
    exact kLocalW1Dist_eq_quantumW1Dist_of_le le_rfl
      (Cslib.Quantum.isDensityMatrix_pureState (by rw [norm_applyUnitary, hψ_norm]))
      (Cslib.Quantum.isDensityMatrix_pureState (by rw [norm_applyUnitary, hψ_norm]))
  have h1 := hasDerivAt_empiricalQwcCost n U V A t w' hw'
  rw [← heq] at h1
  have hval : (A.card : ℝ)⁻¹ * ∑ ψ ∈ A,
        2 * kLocalW1Dist n (Cslib.Quantum.pureState (applyUnitary (U t) ψ.1))
          (Cslib.Quantum.pureState (applyUnitary V ψ.1)) * w' ψ =
      ∑ ψ ∈ A, (2 / (A.card : ℝ)) *
        quantumW1Dist (Cslib.Quantum.pureState (applyUnitary (U t) ψ.1))
          (Cslib.Quantum.pureState (applyUnitary V ψ.1)) * w' ψ := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ψ _ ↦ ?_
    have hψ_norm : ‖ψ.1‖ = 1 := by simp
    rw [kLocalW1Dist_eq_quantumW1Dist_of_le le_rfl
      (Cslib.Quantum.isDensityMatrix_pureState (by rw [norm_applyUnitary, hψ_norm]))
      (Cslib.Quantum.isDensityMatrix_pureState (by rw [norm_applyUnitary, hψ_norm]))]
    ring
  rwa [hval] at h1

/-- **Proposition 4 (`prop:gradients`, `eq:gradients`, evaluated at `t = 0`,
`main.tex:675-694`)**. -/
theorem hasDerivAt_empiricalQwcCostFull_zero {n : ℕ}
    (U : ℝ → Matrix.unitaryGroup (QubitIndex n) ℂ)
    (V : Matrix.unitaryGroup (QubitIndex n) ℂ)
    (A : Finset (sphere (0 : QubitSpace n) 1))
    (w' : sphere (0 : QubitSpace n) 1 → ℝ)
    (hw : ∀ ψ ∈ A, HasDerivAt
      (fun s ↦ quantumW1Dist (Cslib.Quantum.pureState (applyUnitary (U s) ψ.1))
        (Cslib.Quantum.pureState (applyUnitary V ψ.1)))
      (w' ψ) 0) :
    HasDerivAt (fun s ↦ empiricalQwcCostFull (U s) V A)
      (∑ ψ ∈ A, (2 / (A.card : ℝ)) *
        quantumW1Dist (Cslib.Quantum.pureState (applyUnitary (U 0) ψ.1))
          (Cslib.Quantum.pureState (applyUnitary V ψ.1)) * w' ψ) 0 :=
  hasDerivAt_empiricalQwcCostFull U V A 0 w' hw

/-- **Combined Propositions 3 and 4 (`eq:derivatives`, `prop:EM_grad`, `prop:gradients`)**:
if `U` is entrywise differentiable at `t` with derivative `U'` and each probe state `ψ ∈ A` has
a unique traceless `k`-local maximizer `H_W ψ` at `t`, then `s ↦ empiricalQwcCost k (U s) V A`
is differentiable at `t` with explicit analytical gradient in terms of `U'` and `H_W`. -/
theorem hasDerivAt_empiricalQwcCost_of_unique_maximizers {n : ℕ} (k : ℕ)
    (U : ℝ → Matrix.unitaryGroup (QubitIndex n) ℂ) (U' : QubitMatrix n)
    (V : Matrix.unitaryGroup (QubitIndex n) ℂ)
    (A : Finset (sphere (0 : QubitSpace n) 1)) (t : ℝ)
    (hU : HasMatrixDerivAt (fun s ↦ (U s : QubitMatrix n)) U' t)
    (H_W : sphere (0 : QubitSpace n) 1 → QubitMatrix n)
    (hH_k : ∀ ψ ∈ A, IsKLocalObservable k (H_W ψ))
    (hH_tr : ∀ ψ ∈ A, (H_W ψ).trace = 0)
    (hH_lip : ∀ ψ ∈ A, quantumLipschitzNorm (H_W ψ) ≤ 1)
    (hH_opt : ∀ ψ ∈ A,
      kLocalW1Dist k (Cslib.Quantum.pureState (applyUnitary (U t) ψ.1))
        (Cslib.Quantum.pureState (applyUnitary V ψ.1)) =
      (H_W ψ * (Cslib.Quantum.pureState (applyUnitary (U t) ψ.1) -
        Cslib.Quantum.pureState (applyUnitary V ψ.1))).trace.re)
    (hH_uniq : ∀ ψ ∈ A, ∀ H : QubitMatrix n,
      IsKLocalObservable k H → H.trace = 0 → quantumLipschitzNorm H ≤ 1 →
      (H * (Cslib.Quantum.pureState (applyUnitary (U t) ψ.1) -
        Cslib.Quantum.pureState (applyUnitary V ψ.1))).trace.re =
      kLocalW1Dist k (Cslib.Quantum.pureState (applyUnitary (U t) ψ.1))
        (Cslib.Quantum.pureState (applyUnitary V ψ.1)) → H = H_W ψ) :
    HasDerivAt (fun s ↦ empiricalQwcCost k (U s) V A)
      ((A.card : ℝ)⁻¹ * ∑ ψ ∈ A,
        2 * kLocalW1Dist k (Cslib.Quantum.pureState (applyUnitary (U t) ψ.1))
          (Cslib.Quantum.pureState (applyUnitary V ψ.1)) *
        (((U' * Cslib.Quantum.pureState ψ.1 * (U t : QubitMatrix n)ᴴ +
          (U t : QubitMatrix n) * Cslib.Quantum.pureState ψ.1 * U'ᴴ) * H_W ψ).trace.re)) t := by
  refine hasDerivAt_empiricalQwcCost k U V A t _ fun ψ hψ ↦ ?_
  have hψ_norm : ‖ψ.1‖ = 1 := by simp
  exact hasDerivAt_kLocalW1Dist_of_unique k
    (fun s ↦ Cslib.Quantum.isDensityMatrix_pureState (by rw [norm_applyUnitary, hψ_norm]))
    (Cslib.Quantum.isDensityMatrix_pureState (by rw [norm_applyUnitary, hψ_norm]))
    (hU.pureState_applyUnitary ψ.1)
    (hH_k ψ hψ) (hH_tr ψ hψ) (hH_lip ψ hψ) (hH_opt ψ hψ) (hH_uniq ψ hψ)

end Papers.arxiv_2409_05849
