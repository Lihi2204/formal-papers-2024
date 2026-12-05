module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wanting Lu, Heping Wang, "Average case
   tractability of multivariate approximation with Gevrey type kernels", arXiv:2412.14791v1,
   https://arxiv.org/abs/2412.14791v1, DOI: https://doi.org/10.1016/j.jco.2025.101957. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2412_14791.GevreyKernel
public import Papers.arxiv_2412_14791.Tractability
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Topology.Algebra.InfiniteSum.Module
import Mathlib.Topology.ContinuousMap.Algebra
import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus

/-!
# Worst-Case Error Characterizations for Multivariate Approximation with Gevrey Kernels

This module defines nonadaptive linear-information algorithms, the worst-case `L²` approximation
error on the periodic Gevrey RKHS `G^{α,β,p}(𝕋^d)`, and the complex periodic Gevrey RKHS and its
worst-case `L∞` approximation error. It proves the exact spectral characterizations
`minWorstCaseError_eq_spectralWorErr` and `minWorstCaseLInfError_eq_spectralAvgErr`.

## Main declarations

- `kyFan_tail_le`: Ky Fan / Hardy–Littlewood tail inequality for antitone summable sequences.
- `NonadaptiveAlg`, `ComplexNonadaptiveAlg`: nonadaptive algorithms using `n` continuous linear
  information functionals and a Borel-measurable recovery map.
- `eWorstCaseError`, `minWorstCaseError`, `minWorstCaseError_eq_spectralWorErr`,
  `minWorstCaseError_zero_eq_one`: worst-case `L²` approximation error on `G^{α,β,p}(𝕋^d)`.
- `ComplexGevreySpace`, `complexGevreyEmbedC`, `complexGevreyEmbedLInf`,
  `eWorstCaseLInfError`, `minWorstCaseLInfError`, `minWorstCaseLInfError_eq_spectralAvgErr`:
  complex periodic Gevrey RKHS and worst-case `L∞` approximation error.

## Source correspondence

Sections 2.1–2.2 and Remark 2.5 (`main.tex`, `arXiv:2412.14791`),
eqs. (2.2) and (2.1.12).
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory Topology
open scoped ENNReal NNReal InnerProductSpace ComplexConjugate

namespace Papers.arxiv_2412_14791

/-! ### Helper: Ky Fan / Hardy–Littlewood tail inequality -/

/-- Ky Fan / Hardy–Littlewood tail inequality for an antitone nonneg summable sequence. -/
theorem kyFan_tail_le {r a : ℕ → ℝ} (hr_anti : Antitone r) (hr_nn : ∀ j, 0 ≤ r j)
    (hr_sum : Summable r) (ha_nn : ∀ j, 0 ≤ a j) (ha_le : ∀ j, a j ≤ 1)
    (ha_sum : Summable a) {n : ℕ} (ha_tot : (∑' j, a j) ≤ (n : ℝ)) :
    (∑' j, r (n + j)) ≤ ∑' j, r j * (1 - a j) := by
  have h1 : Summable fun j ↦ r j * (1 - a j) := by
    refine Summable.of_nonneg_of_le (fun j ↦ mul_nonneg (hr_nn j) (by linarith [ha_le j]))
      (fun j ↦ ?_) hr_sum
    nlinarith [hr_nn j, ha_nn j]
  have h2 : Summable fun j ↦ r n * a j := ha_sum.mul_left (r n)
  have h3 : Summable fun j ↦ if j < n then r n else r j := by
    refine (summable_nat_add_iff n).mp ?_
    refine (hr_sum.comp_injective (add_right_injective n)).congr fun j ↦ ?_
    simp [add_comm]
  have hpt : ∀ j, (if j < n then r n else r j) ≤ r j * (1 - a j) + r n * a j := by
    intro j
    split_ifs with h
    · have hge : r n ≤ r j := hr_anti (Nat.le_of_lt h)
      nlinarith [ha_le j]
    · have hle : r j ≤ r n := hr_anti (Nat.not_lt.mp h)
      nlinarith [ha_nn j]
  have htsum := h3.tsum_le_tsum hpt (h1.add h2)
  have hlhs : (∑' j, if j < n then r n else r j) = (n : ℝ) * r n + ∑' j, r (n + j) := by
    rw [← h3.sum_add_tsum_nat_add n]
    congr 1
    · calc (∑ j ∈ Finset.range n, if j < n then r n else r j)
          = ∑ j ∈ Finset.range n, r n := Finset.sum_congr rfl fun j hj ↦ by
              simp [Finset.mem_range.mp hj]
        _ = (n : ℝ) * r n := by simp
    · refine tsum_congr fun j ↦ ?_
      simp [add_comm]
  rw [hlhs, h1.tsum_add h2, tsum_mul_left] at htsum
  have hmul : r n * (∑' j, a j) ≤ (n : ℝ) * r n := by
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right ha_tot (hr_nn n)
  linarith

/-! ### Nonadaptive linear-information algorithms (Section 2.1, eq. (2.2)) -/

/-- A nonadaptive real algorithm using `n` continuous linear information functionals
`L_1, ..., L_n : X →L[ℝ] ℝ` and a Borel-measurable recovery map `φ : (Fin n → ℝ) → Y`. -/
structure NonadaptiveAlg (X Y : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [TopologicalSpace Y] (n : ℕ) where
  /-- The `n` continuous linear information functionals. -/
  info : Fin n → (X →L[ℝ] ℝ)
  /-- The Borel-measurable recovery map. -/
  recover : (Fin n → ℝ) → Y
  /-- Borel measurability of the recovery map. -/
  measurable_recover : @Measurable (Fin n → ℝ) Y inferInstance (borel Y) recover

/-- Evaluation `A(f) = φ(L_1(f), ..., L_n(f))` of a nonadaptive real algorithm. -/
def NonadaptiveAlg.eval {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [TopologicalSpace Y] {n : ℕ} (A : NonadaptiveAlg X Y n) (f : X) : Y :=
  A.recover (fun i ↦ A.info i f)

@[simp]
lemma NonadaptiveAlg.eval_apply {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [TopologicalSpace Y] {n : ℕ} (A : NonadaptiveAlg X Y n) (f : X) :
    A.eval f = A.recover (fun i ↦ A.info i f) := by rfl

/-- A nonadaptive complex algorithm using `n` continuous `ℂ`-linear information functionals
`L_1, ..., L_n : X →L[ℂ] ℂ` and a Borel-measurable recovery map `φ : (Fin n → ℂ) → Y`. -/
structure ComplexNonadaptiveAlg (X Y : Type*) [NormedAddCommGroup X] [NormedSpace ℂ X]
    [TopologicalSpace Y] (n : ℕ) where
  /-- The `n` continuous `ℂ`-linear information functionals. -/
  info : Fin n → (X →L[ℂ] ℂ)
  /-- The Borel-measurable recovery map. -/
  recover : (Fin n → ℂ) → Y
  /-- Borel measurability of the recovery map. -/
  measurable_recover : @Measurable (Fin n → ℂ) Y inferInstance (borel Y) recover

/-- Evaluation `A(f) = φ(L_1(f), ..., L_n(f))` of a nonadaptive complex algorithm. -/
def ComplexNonadaptiveAlg.eval {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [TopologicalSpace Y] {n : ℕ} (A : ComplexNonadaptiveAlg X Y n) (f : X) : Y :=
  A.recover (fun i ↦ A.info i f)

@[simp]
lemma ComplexNonadaptiveAlg.eval_apply {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [TopologicalSpace Y] {n : ℕ} (A : ComplexNonadaptiveAlg X Y n) (f : X) :
    A.eval f = A.recover (fun i ↦ A.info i f) := by rfl

/-! ### Worst-case `L²` approximation error (Section 2.2) -/

/-- The extended worst-case `L²` error `sup_{‖f‖ ≤ 1} ‖S_d f - A(f)‖_{L²}` in `ℝ≥0∞`. -/
noncomputable def eWorstCaseError (d : ℕ) (α β p : ℝ) (hα : 0 < α) (hβ : 0 < β) (hp : 0 < p)
    {n : ℕ} (A : NonadaptiveAlg (GevreySpace d α β p hα hβ hp)
      (Lp ℝ 2 (volume : Measure (UnitAddTorus (Fin d)))) n) : ℝ≥0∞ :=
  ⨆ f : {f : GevreySpace d α β p hα hβ hp // ‖f‖ ≤ 1},
    ‖gevreyEmbedL2 d α β p hα hβ hp f.1 - A.eval f.1‖ₑ

lemma eWorstCaseError_def (d : ℕ) (α β p : ℝ) (hα : 0 < α) (hβ : 0 < β) (hp : 0 < p)
    {n : ℕ} (A : NonadaptiveAlg (GevreySpace d α β p hα hβ hp)
      (Lp ℝ 2 (volume : Measure (UnitAddTorus (Fin d)))) n) :
    eWorstCaseError d α β p hα hβ hp A =
      ⨆ f : {f : GevreySpace d α β p hα hβ hp // ‖f‖ ≤ 1},
        ‖gevreyEmbedL2 d α β p hα hβ hp f.1 - A.eval f.1‖ₑ := by rfl

/-- The `n`-th minimal worst-case `L²` approximation error `e^{wor}(n, d)`. -/
noncomputable def minWorstCaseError (α β p : ℝ) (hα : 0 < α) (hβ : 0 < β) (hp : 0 < p)
    (n d : ℕ) : ℝ :=
  (⨅ A : NonadaptiveAlg (GevreySpace d α β p hα hβ hp)
      (Lp ℝ 2 (volume : Measure (UnitAddTorus (Fin d)))) n,
    eWorstCaseError d α β p hα hβ hp A).toReal

lemma minWorstCaseError_def (α β p : ℝ) (hα : 0 < α) (hβ : 0 < β) (hp : 0 < p) (n d : ℕ) :
    minWorstCaseError α β p hα hβ hp n d =
      (⨅ A : NonadaptiveAlg (GevreySpace d α β p hα hβ hp)
          (Lp ℝ 2 (volume : Measure (UnitAddTorus (Fin d)))) n,
        eWorstCaseError d α β p hα hβ hp A).toReal := by rfl

/-- Inner product of a Gevrey basis element with `f` equals its `ℓ²` coordinate. -/
lemma inner_gevreyBasis_eq {d : ℕ} {α β p : ℝ} {hα : 0 < α} {hβ : 0 < β} {hp : 0 < p}
    (k : Fin d → ℤ) (f : GevreySpace d α β p hα hβ hp) :
    ⟪gevreyBasis d α β p hα hβ hp k, f⟫_ℝ = f.toℓ2 k := by
  simpa [gevreyBasis_repr] using ((gevreyBasis d α β p hα hβ hp).repr_apply_apply f k).symm

/-- Parseval identity for `GevreySpace`: sum of squared `ℓ²` coordinates equals squared norm. -/
lemma tsum_sq_toℓ2_eq_norm_sq {d : ℕ} {α β p : ℝ} {hα : 0 < α} {hβ : 0 < β} {hp : 0 < p}
    (f : GevreySpace d α β p hα hβ hp) :
    (∑' k : Fin d → ℤ, (f.toℓ2 k) ^ 2) = ‖f‖ ^ 2 := by
  have h := (gevreyBasis d α β p hα hβ hp).tsum_inner_mul_inner f f
  rw [real_inner_self_eq_norm_sq] at h
  rw [← h]
  refine tsum_congr fun k ↦ ?_
  rw [real_inner_comm (gevreyBasis d α β p hα hβ hp k) f, inner_gevreyBasis_eq, sq]

private lemma summable_sq_toℓ2 {d : ℕ} {α β p : ℝ} {hα : 0 < α} {hβ : 0 < β} {hp : 0 < p}
    (f : GevreySpace d α β p hα hβ hp) :
    Summable fun k : Fin d → ℤ ↦ (f.toℓ2 k) ^ 2 := by
  have h := (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).mp f.toℓ2.prop
  simpa [Real.norm_eq_abs, sq_abs] using h

/-- Parseval identity in `L²(𝕋^d, ℝ)` for `realFourierBasis`. -/
lemma norm_sq_L2_eq_tsum_realFourier {d : ℕ}
    (h : Lp ℝ 2 (volume : Measure (UnitAddTorus (Fin d)))) :
    ‖h‖ ^ 2 = ∑' k : Fin d → ℤ, (⟪h, realFourierBasis d k⟫_ℝ) ^ 2 := by
  have h1 := (realFourierBasis d).tsum_inner_mul_inner h h
  rw [real_inner_self_eq_norm_sq] at h1
  rw [← h1]
  refine tsum_congr fun k ↦ ?_
  rw [real_inner_comm (realFourierBasis d k) h, sq]

private lemma ofReal_norm_eq_enorm' {E : Type*} [SeminormedAddGroup E] (x : E) :
    ENNReal.ofReal ‖x‖ = ‖x‖ₑ := by
  rw [eNorm_eq_nnNorm, ENNReal.ofReal_eq_coe_nnreal (norm_nonneg x)]; rfl

private lemma norm_le_of_symmetric_error {X Y : Type*} [NormedAddCommGroup X] [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] (S : X →+ Y) (g : X) (y₀ : Y) :
    ‖S g‖ ≤ max ‖S g - y₀‖ ‖S (-g) - y₀‖ := by
  have h2 : 2 * ‖S g‖ ≤ ‖S g - y₀‖ + ‖S (-g) - y₀‖ := by
    have heq : (S g - y₀) - (S (-g) - y₀) = (2 : ℝ) • S g := by
      rw [map_neg, sub_sub_sub_cancel_right, sub_neg_eq_add, two_smul]
    calc 2 * ‖S g‖ = ‖(2 : ℝ) • S g‖ := by rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
      _ = ‖(S g - y₀) - (S (-g) - y₀)‖ := by rw [heq]
      _ ≤ ‖S g - y₀‖ + ‖S (-g) - y₀‖ := norm_sub_le _ _
  linarith [le_max_left ‖S g - y₀‖ ‖S (-g) - y₀‖, le_max_right ‖S g - y₀‖ ‖S (-g) - y₀‖]

/-- Spectral characterization of the minimal worst-case `L²` approximation error:
`e^{wor}(n, d) = √(λ_{d, n+1})`. -/
theorem minWorstCaseError_eq_spectralWorErr {d : ℕ} (hd : 1 ≤ d) {α β p : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hp : 0 < p) (n : ℕ) :
    minWorstCaseError α β p hα hβ hp n d = spectralWorErr α β p n d := by
  obtain ⟨e, he⟩ := exists_equiv_gevreyEig hd hα hβ hp
  have hinf_eq :
      (⨅ A : NonadaptiveAlg (GevreySpace d α β p hα hβ hp)
          (Lp ℝ 2 (volume : Measure (UnitAddTorus (Fin d)))) n,
        eWorstCaseError d α β p hα hβ hp A) =
      ENNReal.ofReal (spectralWorErr α β p n d) := by
    apply le_antisymm
    · let recov : (Fin n → ℝ) → Lp ℝ 2 (volume : Measure (UnitAddTorus (Fin d))) :=
        fun y ↦ ∑ i : Fin n,
          (y i * Real.sqrt (gevreyWeight α β p (e i.1))) • realFourierBasis d (e i.1)
      have hrecov_cont : Continuous recov := by fun_prop
      have hrecov_meas :
          @Measurable (Fin n → ℝ) (Lp ℝ 2 (volume : Measure (UnitAddTorus (Fin d))))
            inferInstance (borel _) recov := by
        let _ : MeasurableSpace (Lp ℝ 2 (volume : Measure (UnitAddTorus (Fin d)))) := borel _
        have : BorelSpace (Lp ℝ 2 (volume : Measure (UnitAddTorus (Fin d)))) := ⟨rfl⟩
        exact hrecov_cont.measurable
      let Astar : NonadaptiveAlg (GevreySpace d α β p hα hβ hp)
          (Lp ℝ 2 (volume : Measure (UnitAddTorus (Fin d)))) n :=
        { info := fun i ↦ innerSL ℝ (gevreyBasis d α β p hα hβ hp (e i.1))
          recover := recov
          measurable_recover := hrecov_meas }
      refine (iInf_le _ Astar).trans ?_
      rw [eWorstCaseError_def]
      refine iSup_le fun ⟨f, hf⟩ ↦ ?_
      rw [← ofReal_norm_eq_enorm']
      refine ENNReal.ofReal_le_ofReal ?_
      set h := gevreyEmbedL2 d α β p hα hβ hp f - Astar.eval f
      have hcoord : ∀ m : ℕ, ⟪h, realFourierBasis d (e m)⟫_ℝ =
          if m < n then 0 else Real.sqrt (gevreyEig d α β p m) * f.toℓ2 (e m) := by
        intro m
        rw [inner_sub_left, inner_gevreyEmbedL2_realFourierBasis, he m]
        have hA : ⟪Astar.eval f, realFourierBasis d (e m)⟫_ℝ =
            if m < n then Real.sqrt (gevreyEig d α β p m) * f.toℓ2 (e m) else 0 := by
          simp only [Astar, NonadaptiveAlg.eval_apply, recov, innerSL_apply_apply,
            inner_gevreyBasis_eq, sum_inner, inner_smul_left, RCLike.conj_to_real]
          by_cases hm : m < n
          · rw [ite_eq_left_iff.mpr fun h' ↦ absurd hm h', Finset.sum_eq_single ⟨m, hm⟩]
            · rw [orthonormal_iff_ite.mp (realFourierBasis d).orthonormal (e m) (e m)]
              simp [he m, mul_comm]
            · intro i _ hi
              have hne : e i.1 ≠ e m := fun h' ↦ hi (Fin.ext (e.injective h'))
              rw [orthonormal_iff_ite.mp (realFourierBasis d).orthonormal (e i.1) (e m),
                ite_eq_right_iff.mpr fun h' ↦ absurd h' hne, mul_zero]
            · intro hmem; exact absurd (Finset.mem_univ _) hmem
          · rw [ite_eq_right_iff.mpr fun h' ↦ absurd h' hm]
            refine Finset.sum_eq_zero fun i _ ↦ ?_
            have hne : e i.1 ≠ e m := fun h' ↦ hm (by have := e.injective h'; omega)
            rw [orthonormal_iff_ite.mp (realFourierBasis d).orthonormal (e i.1) (e m),
              ite_eq_right_iff.mpr fun h' ↦ absurd h' hne, mul_zero]
        rw [hA]
        split_ifs <;> ring
      have hsq_le : ‖h‖ ^ 2 ≤ gevreyEig d α β p n := by
        rw [norm_sq_L2_eq_tsum_realFourier, ← e.tsum_eq]
        have hsum_f : Summable fun m : ℕ ↦ (f.toℓ2 (e m)) ^ 2 :=
          (summable_sq_toℓ2 f).comp_injective e.injective
        have hsum_h : Summable fun m : ℕ ↦ (⟪h, realFourierBasis d (e m)⟫_ℝ) ^ 2 := by
          refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun m ↦ ?_)
            (hsum_f.mul_left (gevreyEig d α β p n))
          rw [hcoord m]
          split_ifs with hm
          · simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
            exact mul_nonneg (gevreyEig_nonneg d hβ.le n) (sq_nonneg _)
          · rw [mul_pow, Real.sq_sqrt (gevreyEig_nonneg d hβ.le m)]
            exact mul_le_mul_of_nonneg_right
              (gevreyEig_antitone d hβ.le (Nat.not_lt.mp hm)) (sq_nonneg _)
        calc (∑' m : ℕ, (⟪h, realFourierBasis d (e m)⟫_ℝ) ^ 2)
            ≤ ∑' m : ℕ, gevreyEig d α β p n * (f.toℓ2 (e m)) ^ 2 := by
              refine hsum_h.tsum_le_tsum (fun m ↦ ?_) (hsum_f.mul_left _)
              rw [hcoord m]
              split_ifs with hm
              · simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
                exact mul_nonneg (gevreyEig_nonneg d hβ.le n) (sq_nonneg _)
              · rw [mul_pow, Real.sq_sqrt (gevreyEig_nonneg d hβ.le m)]
                exact mul_le_mul_of_nonneg_right
                  (gevreyEig_antitone d hβ.le (Nat.not_lt.mp hm)) (sq_nonneg _)
          _ = gevreyEig d α β p n * ∑' m : ℕ, (f.toℓ2 (e m)) ^ 2 := tsum_mul_left
          _ = gevreyEig d α β p n * ‖f‖ ^ 2 := by
              rw [e.tsum_eq (fun k ↦ (f.toℓ2 k) ^ 2), tsum_sq_toℓ2_eq_norm_sq]
          _ ≤ gevreyEig d α β p n * 1 := by
              have hfsq : ‖f‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg f]
              exact mul_le_mul_of_nonneg_left hfsq (gevreyEig_nonneg d hβ.le n)
          _ = gevreyEig d α β p n := mul_one _
      rw [spectralWorErr_def]
      exact Real.le_sqrt_of_sq_le hsq_le
    · refine le_iInf fun A ↦ ?_
      let T : (Fin (n + 1) → ℝ) →ₗ[ℝ] (Fin n → ℝ) :=
        { toFun := fun c j ↦
            A.info j (∑ i : Fin (n + 1), c i • gevreyBasis d α β p hα hβ hp (e i.1))
          map_add' := fun c₁ c₂ ↦ by
            ext j; simp [add_smul, Finset.sum_add_distrib, map_add]
          map_smul' := fun r c ↦ by
            ext j; simp [mul_smul, ← Finset.smul_sum, map_smul] }
      have hker : LinearMap.ker T ≠ ⊥ := by
        intro hbot
        have hle := LinearMap.finrank_le_finrank_of_injective (LinearMap.ker_eq_bot.mp hbot)
        simp only [Module.finrank_fin_fun] at hle
        omega
      obtain ⟨c, hc_mem, hc_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
      let g₀ : GevreySpace d α β p hα hβ hp :=
        ∑ i : Fin (n + 1), c i • gevreyBasis d α β p hα hβ hp (e i.1)
      have hg₀_norm_sq : ‖g₀‖ ^ 2 = ∑ i : Fin (n + 1), (c i) ^ 2 := by
        rw [← real_inner_self_eq_norm_sq]
        simp only [g₀, sum_inner, inner_sum, inner_smul_left, inner_smul_right, RCLike.conj_to_real]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.sum_eq_single i]
        · rw [orthonormal_iff_ite.mp (gevreyBasis d α β p hα hβ hp).orthonormal (e i.1) (e i.1)]
          simp only [↓reduceIte, mul_one, sq]
        · intro j _ hji
          have hne : e j.1 ≠ e i.1 := fun h' ↦ hji (Fin.ext (e.injective h'))
          rw [orthonormal_iff_ite.mp (gevreyBasis d α β p hα hβ hp).orthonormal (e j.1) (e i.1),
            ite_eq_right_iff.mpr fun h' ↦ absurd h' hne, mul_zero]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      have hg₀_pos : 0 < ‖g₀‖ := by
        have hpos : 0 < ∑ i : Fin (n + 1), (c i) ^ 2 := by
          obtain ⟨i₀, hi₀⟩ : ∃ i, c i ≠ 0 := by
            by_contra h; push Not at h; exact hc_ne (funext h)
          exact lt_of_lt_of_le (sq_pos_of_ne_zero hi₀)
            (Finset.single_le_sum (fun i _ ↦ sq_nonneg (c i)) (Finset.mem_univ i₀))
        nlinarith [norm_nonneg g₀]
      let g : GevreySpace d α β p hα hβ hp := ‖g₀‖⁻¹ • g₀
      have hg_norm : ‖g‖ = 1 := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hg₀_pos.le),
          inv_mul_cancel₀ hg₀_pos.ne']
      have hg_info : ∀ j : Fin n, A.info j g = 0 := by
        intro j
        have hj : T c j = 0 := congrFun (LinearMap.mem_ker.mp hc_mem) j
        simp only [g, map_smul, smul_eq_mul]
        change ‖g₀‖⁻¹ * T c j = 0
        rw [hj, mul_zero]
      have hA_eq : A.eval g = A.eval (-g) := by
        simp only [NonadaptiveAlg.eval_apply, map_neg, hg_info, neg_zero]
      have hSg_sq : gevreyEig d α β p n ≤ ‖gevreyEmbedL2 d α β p hα hβ hp g‖ ^ 2 := by
        have hSg_eq : gevreyEmbedL2 d α β p hα hβ hp g =
            ∑ i : Fin (n + 1), (‖g₀‖⁻¹ * c i * Real.sqrt (gevreyEig d α β p i.1)) •
              realFourierBasis d (e i.1) := by
          simp only [g, g₀, map_smul, map_sum, gevreyEmbedL2_gevreyBasis, he,
            Finset.smul_sum, smul_smul, mul_assoc]
        have hnorm_Sg : ‖gevreyEmbedL2 d α β p hα hβ hp g‖ ^ 2 =
            ∑ i : Fin (n + 1), gevreyEig d α β p i.1 * (‖g₀‖⁻¹ * c i) ^ 2 := by
          rw [← real_inner_self_eq_norm_sq, hSg_eq]
          simp only [sum_inner, inner_sum, inner_smul_left, inner_smul_right, RCLike.conj_to_real]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.sum_eq_single i]
          · rw [orthonormal_iff_ite.mp (realFourierBasis d).orthonormal (e i.1) (e i.1)]
            simp only [↓reduceIte, mul_one]
            have hsq := Real.mul_self_sqrt (gevreyEig_nonneg d (α := α) (p := p) hβ.le i.1)
            linear_combination (‖g₀‖⁻¹ * c i) ^ 2 * hsq
          · intro j _ hji
            have hne : e j.1 ≠ e i.1 := fun h' ↦ hji (Fin.ext (e.injective h'))
            rw [orthonormal_iff_ite.mp (realFourierBasis d).orthonormal (e j.1) (e i.1),
              ite_eq_right_iff.mpr fun h' ↦ absurd h' hne, mul_zero]
          · intro hmem; exact absurd (Finset.mem_univ _) hmem
        rw [hnorm_Sg]
        have hsum_one : ∑ i : Fin (n + 1), (‖g₀‖⁻¹ * c i) ^ 2 = 1 := by
          simp_rw [mul_pow, ← Finset.mul_sum, ← hg₀_norm_sq, inv_pow]
          exact inv_mul_cancel₀ (pow_pos hg₀_pos 2).ne'
        calc gevreyEig d α β p n
            = gevreyEig d α β p n * ∑ i : Fin (n + 1), (‖g₀‖⁻¹ * c i) ^ 2 := by
              rw [hsum_one, mul_one]
          _ = ∑ i : Fin (n + 1), gevreyEig d α β p n * (‖g₀‖⁻¹ * c i) ^ 2 := Finset.mul_sum _ _ _
          _ ≤ ∑ i : Fin (n + 1), gevreyEig d α β p i.1 * (‖g₀‖⁻¹ * c i) ^ 2 := by
              refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right
                (gevreyEig_antitone d hβ.le (Nat.le_of_lt_succ i.2)) (sq_nonneg _)
      have hsym := norm_le_of_symmetric_error
        (gevreyEmbedL2 d α β p hα hβ hp).toLinearMap.toAddMonoidHom g (A.eval g)
      have hsym' : ‖gevreyEmbedL2 d α β p hα hβ hp g‖ ≤
          max ‖gevreyEmbedL2 d α β p hα hβ hp g - A.eval g‖
              ‖gevreyEmbedL2 d α β p hα hβ hp (-g) - A.eval (-g)‖ := by
        rwa [← hA_eq]
      have hle_err : ‖gevreyEmbedL2 d α β p hα hβ hp g‖ₑ ≤ eWorstCaseError d α β p hα hβ hp A := by
        rw [← ofReal_norm_eq_enorm']
        calc ENNReal.ofReal ‖gevreyEmbedL2 d α β p hα hβ hp g‖
            ≤ ENNReal.ofReal (max ‖gevreyEmbedL2 d α β p hα hβ hp g - A.eval g‖
                ‖gevreyEmbedL2 d α β p hα hβ hp (-g) - A.eval (-g)‖) :=
              ENNReal.ofReal_le_ofReal hsym'
          _ = max ‖gevreyEmbedL2 d α β p hα hβ hp g - A.eval g‖ₑ
                  ‖gevreyEmbedL2 d α β p hα hβ hp (-g) - A.eval (-g)‖ₑ := by
              rw [ENNReal.ofReal_max, ofReal_norm_eq_enorm', ofReal_norm_eq_enorm']
          _ ≤ eWorstCaseError d α β p hα hβ hp A := by
              refine max_le ?_ ?_
              · exact le_iSup (fun f : {f : GevreySpace d α β p hα hβ hp // ‖f‖ ≤ 1} ↦
                  ‖gevreyEmbedL2 d α β p hα hβ hp f.1 - A.eval f.1‖ₑ) ⟨g, hg_norm.le⟩
              · exact le_iSup (fun f : {f : GevreySpace d α β p hα hβ hp // ‖f‖ ≤ 1} ↦
                  ‖gevreyEmbedL2 d α β p hα hβ hp f.1 - A.eval f.1‖ₑ)
                  ⟨-g, by rw [norm_neg, hg_norm]⟩
      calc ENNReal.ofReal (spectralWorErr α β p n d)
          ≤ ENNReal.ofReal ‖gevreyEmbedL2 d α β p hα hβ hp g‖ := by
            rw [spectralWorErr_def]
            exact ENNReal.ofReal_le_ofReal ((Real.sqrt_le_iff).mpr ⟨norm_nonneg _, hSg_sq⟩)
        _ = ‖gevreyEmbedL2 d α β p hα hβ hp g‖ₑ := ofReal_norm_eq_enorm' _
        _ ≤ eWorstCaseError d α β p hα hβ hp A := hle_err
  rw [minWorstCaseError_def, hinf_eq, spectralWorErr_def,
    ENNReal.toReal_ofReal (Real.sqrt_nonneg _)]

/-- The initial worst-case `L²` approximation error equals `1`. -/
theorem minWorstCaseError_zero_eq_one {d : ℕ} (hd : 1 ≤ d) {α β p : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hp : 0 < p) :
    minWorstCaseError α β p hα hβ hp 0 d = 1 := by
  rw [minWorstCaseError_eq_spectralWorErr hd, spectralWorErr_zero hα hβ.le hp]

/-! ### Complex periodic Gevrey RKHS and worst-case `L∞` error (Remark 2.5, eq. (2.1.12)) -/

/-- The complex periodic Gevrey reproducing kernel Hilbert space `G_ℂ^{α, β, p}(𝕋^d)`, realized
via its normalized complex Fourier coefficient sequence in `ℓ²(ℤ^d, ℂ)`. -/
@[ext]
structure ComplexGevreySpace (d : ℕ) (α β p : ℝ) (hα : 0 < α) (hβ : 0 < β) (hp : 0 < p) where
  /-- The `ℓ²(ℤ^d, ℂ)` sequence of normalized complex Fourier coefficients. -/
  toℓ2 : lp (fun _ : Fin d → ℤ ↦ ℂ) 2

section ComplexGevreySpaceInstances

variable {d : ℕ} {α β p : ℝ} {hα : 0 < α} {hβ : 0 < β} {hp : 0 < p}

noncomputable instance : NormedAddCommGroup (ComplexGevreySpace d α β p hα hβ hp) where
  add f g := ⟨f.toℓ2 + g.toℓ2⟩
  add_assoc f g h := ComplexGevreySpace.ext (add_assoc f.toℓ2 g.toℓ2 h.toℓ2)
  zero := ⟨0⟩
  zero_add f := ComplexGevreySpace.ext (zero_add f.toℓ2)
  add_zero f := ComplexGevreySpace.ext (add_zero f.toℓ2)
  nsmul n f := ⟨n • f.toℓ2⟩
  nsmul_zero f := ComplexGevreySpace.ext (zero_nsmul f.toℓ2)
  nsmul_succ n f := ComplexGevreySpace.ext (succ_nsmul f.toℓ2 n)
  neg f := ⟨-f.toℓ2⟩
  sub f g := ⟨f.toℓ2 - g.toℓ2⟩
  sub_eq_add_neg f g := ComplexGevreySpace.ext (sub_eq_add_neg f.toℓ2 g.toℓ2)
  zsmul n f := ⟨n • f.toℓ2⟩
  zsmul_zero' f := ComplexGevreySpace.ext (zero_zsmul f.toℓ2)
  zsmul_succ' n f := ComplexGevreySpace.ext (SubNegMonoid.zsmul_succ' n f.toℓ2)
  zsmul_neg' n f := ComplexGevreySpace.ext (SubNegMonoid.zsmul_neg' n f.toℓ2)
  neg_add_cancel f := ComplexGevreySpace.ext (neg_add_cancel f.toℓ2)
  add_comm f g := ComplexGevreySpace.ext (add_comm f.toℓ2 g.toℓ2)
  norm f := ‖f.toℓ2‖
  dist f g := dist f.toℓ2 g.toℓ2
  dist_self f := dist_self f.toℓ2
  dist_comm f g := dist_comm f.toℓ2 g.toℓ2
  dist_triangle f g h := dist_triangle f.toℓ2 g.toℓ2 h.toℓ2
  dist_eq f g := by
    change dist f.toℓ2 g.toℓ2 = ‖-f.toℓ2 + g.toℓ2‖
    rw [dist_comm, dist_eq_norm, sub_eq_add_neg, add_comm]
  eq_of_dist_eq_zero h := ComplexGevreySpace.ext (eq_of_dist_eq_zero h)

noncomputable instance : InnerProductSpace ℂ (ComplexGevreySpace d α β p hα hβ hp) where
  smul c f := ⟨c • f.toℓ2⟩
  one_smul f := ComplexGevreySpace.ext (one_smul ℂ f.toℓ2)
  mul_smul a b f := ComplexGevreySpace.ext (mul_smul a b f.toℓ2)
  smul_zero a := ComplexGevreySpace.ext (smul_zero a)
  smul_add a f g := ComplexGevreySpace.ext (smul_add a f.toℓ2 g.toℓ2)
  add_smul a b f := ComplexGevreySpace.ext (add_smul a b f.toℓ2)
  zero_smul f := ComplexGevreySpace.ext (zero_smul ℂ f.toℓ2)
  norm_smul_le c f := norm_smul_le c f.toℓ2
  inner f g := ⟪f.toℓ2, g.toℓ2⟫_ℂ
  norm_sq_eq_re_inner f := norm_sq_eq_re_inner f.toℓ2
  conj_inner_symm f g := inner_conj_symm f.toℓ2 g.toℓ2
  add_left f g h := inner_add_left f.toℓ2 g.toℓ2 h.toℓ2
  smul_left f g c := inner_smul_left f.toℓ2 g.toℓ2 c

@[simp]
lemma complexToℓ2_zero : ((0 : ComplexGevreySpace d α β p hα hβ hp).toℓ2) = 0 := by rfl

@[simp]
lemma complexToℓ2_add (f g : ComplexGevreySpace d α β p hα hβ hp) :
    (f + g).toℓ2 = f.toℓ2 + g.toℓ2 := by rfl

@[simp]
lemma complexToℓ2_sub (f g : ComplexGevreySpace d α β p hα hβ hp) :
    (f - g).toℓ2 = f.toℓ2 - g.toℓ2 := by rfl

@[simp]
lemma complexToℓ2_neg (f : ComplexGevreySpace d α β p hα hβ hp) : (-f).toℓ2 = -f.toℓ2 := by rfl

@[simp]
lemma complexToℓ2_smul (c : ℂ) (f : ComplexGevreySpace d α β p hα hβ hp) :
    (c • f).toℓ2 = c • f.toℓ2 := by rfl

@[simp]
lemma norm_complexGevreySpace_eq (f : ComplexGevreySpace d α β p hα hβ hp) :
    ‖f‖ = ‖f.toℓ2‖ := by rfl

@[simp]
lemma inner_complexGevreySpace_eq (f g : ComplexGevreySpace d α β p hα hβ hp) :
    ⟪f, g⟫_ℂ = ⟪f.toℓ2, g.toℓ2⟫_ℂ := by rfl

/-- The canonical isometric isomorphism `ComplexGevreySpace ... ≃ₗᵢ[ℂ] ℓ²(ℤ^d, ℂ)`. -/
noncomputable def complexGevreyToℓ2Equiv (d : ℕ) (α β p : ℝ)
    (hα : 0 < α) (hβ : 0 < β) (hp : 0 < p) :
    ComplexGevreySpace d α β p hα hβ hp ≃ₗᵢ[ℂ] lp (fun _ : Fin d → ℤ ↦ ℂ) 2 where
  toFun f := f.toℓ2
  invFun u := ⟨u⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' _ := rfl

instance : CompleteSpace (ComplexGevreySpace d α β p hα hβ hp) :=
  ((complexGevreyToℓ2Equiv d α β p hα hβ hp).isometry.isUniformInducing.completeSpace_congr
    (complexGevreyToℓ2Equiv d α β p hα hβ hp).surjective).mpr inferInstance

/-- The canonical orthonormal Hilbert basis of `ComplexGevreySpace d α β p hα hβ hp`. -/
noncomputable def complexGevreyBasis (d : ℕ) (α β p : ℝ)
    (hα : 0 < α) (hβ : 0 < β) (hp : 0 < p) :
    HilbertBasis (Fin d → ℤ) ℂ (ComplexGevreySpace d α β p hα hβ hp) :=
  ⟨complexGevreyToℓ2Equiv d α β p hα hβ hp⟩

private lemma inner_complexGevreyBasis_eq (k : Fin d → ℤ)
    (f : ComplexGevreySpace d α β p hα hβ hp) :
    ⟪complexGevreyBasis d α β p hα hβ hp k, f⟫_ℂ = f.toℓ2 k := by
  exact ((complexGevreyBasis d α β p hα hβ hp).repr_apply_apply f k).symm

private lemma norm_mFourier_eq_one (k : Fin d → ℤ) (x : UnitAddTorus (Fin d)) :
    ‖UnitAddTorus.mFourier k x‖ = 1 := by
  change ‖∏ i : Fin d, fourier (k i) (x i)‖ = 1
  rw [norm_prod]
  exact Finset.prod_eq_one fun i _ ↦ by simp [fourier_apply]

private lemma lpC_inner_eq_tsum (u v : lp (fun _ : Fin d → ℤ ↦ ℂ) 2) :
    ⟪u, v⟫_ℂ = ∑' k : Fin d → ℤ, conj (u k) * v k := by
  let b := complexGevreyBasis d 1 1 1 zero_lt_one zero_lt_one zero_lt_one
  have h := b.tsum_inner_mul_inner ⟨u⟩ ⟨v⟩
  rw [inner_complexGevreySpace_eq] at h
  rw [← h]
  refine tsum_congr fun k ↦ ?_
  have h1 : ⟪(⟨u⟩ : ComplexGevreySpace d 1 1 1 zero_lt_one zero_lt_one zero_lt_one), b k⟫_ℂ =
      conj (u k) := by
    rw [← inner_conj_symm, inner_complexGevreyBasis_eq]
  have h2 : ⟪b k, (⟨v⟩ : ComplexGevreySpace d 1 1 1 zero_lt_one zero_lt_one zero_lt_one)⟫_ℂ =
      v k := inner_complexGevreyBasis_eq k ⟨v⟩
  rw [h1, h2]

private lemma tsum_norm_sq_complexToℓ2 (f : ComplexGevreySpace d α β p hα hβ hp) :
    (∑' k : Fin d → ℤ, ‖f.toℓ2 k‖ ^ 2) = ‖f‖ ^ 2 := by
  have h := lpC_inner_eq_tsum f.toℓ2 f.toℓ2
  have hre : (⟪f.toℓ2, f.toℓ2⟫_ℂ).re = ‖f‖ ^ 2 := by
    simpa [norm_complexGevreySpace_eq] using (norm_sq_eq_re_inner (𝕜 := ℂ) f.toℓ2).symm
  have hsum : Summable fun k : Fin d → ℤ ↦ conj (f.toℓ2 k) * f.toℓ2 k := by
    have hsq : Summable fun k : Fin d → ℤ ↦ ‖f.toℓ2 k‖ ^ 2 := by
      have hm := (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).mp f.toℓ2.prop
      simpa using hm
    refine Summable.of_norm_bounded hsq fun k ↦ ?_
    rw [norm_mul, RCLike.norm_conj, sq]
  rw [← hre, h, Complex.re_tsum hsum]
  refine tsum_congr fun k ↦ ?_
  rw [mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

private noncomputable def complexKerVec (d : ℕ) (α β p : ℝ)
    (hα : 0 < α) (hβ : 0 < β) (hp : 0 < p) (x : UnitAddTorus (Fin d)) :
    ComplexGevreySpace d α β p hα hβ hp :=
  ⟨⟨fun k ↦ ((Real.sqrt (gevreyWeight α β p k) : ℝ) : ℂ) * conj (UnitAddTorus.mFourier k x), by
    change Memℓp _ 2
    rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
    simp only [ENNReal.toReal_ofNat, Real.rpow_two, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), RCLike.norm_conj, norm_mFourier_eq_one, mul_one,
      Real.sq_sqrt (gevreyWeight_nonneg _ _ _ _)]
    exact summable_gevreyWeight hα hβ hp⟩⟩

private lemma norm_complexKerVec_sq (x : UnitAddTorus (Fin d)) :
    ‖complexKerVec d α β p hα hβ hp x‖ ^ 2 = gevreyTrace d α β p := by
  rw [← tsum_norm_sq_complexToℓ2, gevreyTrace_def]
  refine tsum_congr fun k ↦ ?_
  change ‖((Real.sqrt (gevreyWeight α β p k) : ℝ) : ℂ) * conj (UnitAddTorus.mFourier k x)‖ ^ 2 = _
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    RCLike.norm_conj, norm_mFourier_eq_one, mul_one, Real.sq_sqrt (gevreyWeight_nonneg _ _ _ _)]

/-- Pointwise evaluation of `f ∈ G_ℂ^{α, β, p}(𝕋^d)` at `x ∈ 𝕋^d`. -/
noncomputable def evalComplexGevrey (f : ComplexGevreySpace d α β p hα hβ hp)
    (x : UnitAddTorus (Fin d)) : ℂ :=
  ∑' k : Fin d → ℤ,
    ((Real.sqrt (gevreyWeight α β p k) : ℝ) : ℂ) * f.toℓ2 k * UnitAddTorus.mFourier k x

private lemma evalComplexGevrey_eq_inner (f : ComplexGevreySpace d α β p hα hβ hp)
    (x : UnitAddTorus (Fin d)) :
    evalComplexGevrey f x = ⟪complexKerVec d α β p hα hβ hp x, f⟫_ℂ := by
  rw [evalComplexGevrey, inner_complexGevreySpace_eq, lpC_inner_eq_tsum]
  refine tsum_congr fun k ↦ ?_
  change ((Real.sqrt (gevreyWeight α β p k) : ℝ) : ℂ) * f.toℓ2 k * UnitAddTorus.mFourier k x =
    conj (((Real.sqrt (gevreyWeight α β p k) : ℝ) : ℂ) * conj (UnitAddTorus.mFourier k x)) *
      f.toℓ2 k
  rw [map_mul, Complex.conj_ofReal, Complex.conj_conj]
  ring

private lemma continuous_evalComplexGevrey (f : ComplexGevreySpace d α β p hα hβ hp) :
    Continuous (evalComplexGevrey f) := by
  have hsq : Summable fun k : Fin d → ℤ ↦ ‖f.toℓ2 k‖ ^ 2 := by
    have hm := (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).mp f.toℓ2.prop
    simpa using hm
  have hbound : Summable fun k : Fin d → ℤ ↦ (gevreyWeight α β p k + ‖f.toℓ2 k‖ ^ 2) / 2 :=
    ((summable_gevreyWeight (d := d) hα hβ hp).add hsq).div_const 2
  refine continuous_tsum (fun k ↦ continuous_const.mul (UnitAddTorus.mFourier k).continuous)
    hbound fun k x ↦ ?_
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    norm_mFourier_eq_one, mul_one]
  have h0 : 0 ≤ (Real.sqrt (gevreyWeight α β p k) - ‖f.toℓ2 k‖) ^ 2 := sq_nonneg _
  have h1 := Real.sq_sqrt (gevreyWeight_nonneg α β p k)
  nlinarith

/-- The continuous `ℂ`-linear embedding `G_ℂ^{α, β, p}(𝕋^d) →L[ℂ] C(𝕋^d, ℂ)`. -/
noncomputable def complexGevreyEmbedC (d : ℕ) (α β p : ℝ)
    (hα : 0 < α) (hβ : 0 < β) (hp : 0 < p) :
    ComplexGevreySpace d α β p hα hβ hp →L[ℂ] C(UnitAddTorus (Fin d), ℂ) :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ ⟨evalComplexGevrey f, continuous_evalComplexGevrey f⟩
      map_add' := fun f g ↦ by ext x; simp [evalComplexGevrey_eq_inner, inner_add_right]
      map_smul' := fun c f ↦ by ext x; simp [evalComplexGevrey_eq_inner, inner_smul_right] }
    (Real.sqrt (gevreyTrace d α β p))
    (fun f ↦ (ContinuousMap.norm_le _
      (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg f))).mpr fun x ↦ by
      change ‖evalComplexGevrey f x‖ ≤ Real.sqrt (gevreyTrace d α β p) * ‖f‖
      rw [evalComplexGevrey_eq_inner]
      calc ‖⟪complexKerVec d α β p hα hβ hp x, f⟫_ℂ‖
          ≤ ‖complexKerVec d α β p hα hβ hp x‖ * ‖f‖ := norm_inner_le_norm _ _
        _ = Real.sqrt (gevreyTrace d α β p) * ‖f‖ := by
            rw [← Real.sqrt_sq (norm_nonneg (complexKerVec d α β p hα hβ hp x)),
              norm_complexKerVec_sq])

@[simp]
lemma complexGevreyEmbedC_apply (f : ComplexGevreySpace d α β p hα hβ hp)
    (x : UnitAddTorus (Fin d)) :
    complexGevreyEmbedC d α β p hα hβ hp f x = evalComplexGevrey f x := by rfl

/-- The continuous `ℂ`-linear embedding `S_{∞, d} : G_ℂ^{α, β, p}(𝕋^d) →L[ℂ] L∞(𝕋^d, ℂ)`. -/
noncomputable def complexGevreyEmbedLInf (d : ℕ) (α β p : ℝ)
    (hα : 0 < α) (hβ : 0 < β) (hp : 0 < p) :
    ComplexGevreySpace d α β p hα hβ hp →L[ℂ]
      Lp ℂ ∞ (volume : Measure (UnitAddTorus (Fin d))) :=
  (ContinuousMap.toLp ∞ (volume : Measure (UnitAddTorus (Fin d))) ℂ).comp
    (complexGevreyEmbedC d α β p hα hβ hp)

lemma complexGevreyEmbedLInf_apply (f : ComplexGevreySpace d α β p hα hβ hp) :
    complexGevreyEmbedLInf d α β p hα hβ hp f =
      (complexGevreyEmbedC d α β p hα hβ hp f).toLp ∞
        (volume : Measure (UnitAddTorus (Fin d))) ℂ := by rfl

theorem norm_complexGevreyEmbedLInf (f : ComplexGevreySpace d α β p hα hβ hp) :
    ‖complexGevreyEmbedLInf d α β p hα hβ hp f‖ =
      ‖complexGevreyEmbedC d α β p hα hβ hp f‖ := by
  set g : C(UnitAddTorus (Fin d), ℂ) := complexGevreyEmbedC d α β p hα hβ hp f
  rw [complexGevreyEmbedLInf_apply]
  apply le_antisymm
  · have hnorm : ‖(ContinuousMap.toLp ∞ (volume : Measure (UnitAddTorus (Fin d))) ℂ :
        C(UnitAddTorus (Fin d), ℂ) →L[ℂ]
          Lp ℂ ∞ (volume : Measure (UnitAddTorus (Fin d))))‖ ≤ 1 := by
      simpa using ContinuousMap.toLp_norm_le (α := UnitAddTorus (Fin d)) (E := ℂ) (𝕜 := ℂ)
        (p := ∞) (μ := (volume : Measure (UnitAddTorus (Fin d))))
    exact (ContinuousLinearMap.le_opNorm _ g).trans
      (by simpa using mul_le_mul_of_nonneg_right hnorm (norm_nonneg g))
  · refine (ContinuousMap.norm_le _ (norm_nonneg _)).mpr fun x ↦ ?_
    by_contra hlt
    push Not at hlt
    set c : ℝ := ‖g.toLp ∞ (volume : Measure (UnitAddTorus (Fin d))) ℂ‖
    have hpos : volume {y : UnitAddTorus (Fin d) | c < ‖g y‖} ≠ 0 :=
      (isOpen_lt continuous_const g.continuous.norm).measure_ne_zero volume ⟨x, hlt⟩
    have hae : ∀ᵐ y ∂(volume : Measure (UnitAddTorus (Fin d))), ‖g y‖ ≤ c := by
      filter_upwards [ContinuousMap.coeFn_toLp (p := ∞)
          (volume : Measure (UnitAddTorus (Fin d))) (𝕜 := ℂ) g,
        ae_le_eLpNormEssSup (f := (g.toLp ∞ volume ℂ : UnitAddTorus (Fin d) → ℂ))
          (μ := volume)] with y hy1 hy2
      rw [← hy1]
      have htop : eLpNorm (g.toLp ∞ volume ℂ : UnitAddTorus (Fin d) → ℂ) ∞ volume =
          eLpNormEssSup (g.toLp ∞ volume ℂ : UnitAddTorus (Fin d) → ℂ) volume :=
        eLpNorm_exponent_top (Lp.aestronglyMeasurable _)
      have hfin : eLpNormEssSup (g.toLp ∞ volume ℂ : UnitAddTorus (Fin d) → ℂ) volume ≠ ∞ := by
        rw [← htop]; exact (Lp.eLpNorm_lt_top (g.toLp ∞ volume ℂ)).ne
      have hc : c =
          (eLpNormEssSup (g.toLp ∞ volume ℂ : UnitAddTorus (Fin d) → ℂ) volume).toReal := by
        rw [← htop]; exact Lp.norm_def (g.toLp ∞ volume ℂ)
      rw [hc]
      simpa using ENNReal.toReal_mono hfin hy2
    have hzero : volume {y : UnitAddTorus (Fin d) | c < ‖g y‖} = 0 := by
      have : {y : UnitAddTorus (Fin d) | c < ‖g y‖} =
          {y : UnitAddTorus (Fin d) | ¬ ‖g y‖ ≤ c} := by ext y; simp [not_le]
      rw [this]
      exact ae_iff.mp hae
    exact hpos hzero

private lemma integral_norm_sq_evalComplexGevrey (f : ComplexGevreySpace d α β p hα hβ hp) :
    ∫ x : UnitAddTorus (Fin d), ‖evalComplexGevrey f x‖ ^ 2 ∂volume =
      ∑' k : Fin d → ℤ, gevreyWeight α β p k * ‖f.toℓ2 k‖ ^ 2 := by
  let gLp : Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin d))) :=
    (complexGevreyEmbedC d α β p hα hβ hp f).toLp 2
      (volume : Measure (UnitAddTorus (Fin d))) ℂ
  let eL2 : (Fin d → ℤ) → Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin d))) :=
    fun k ↦ ContinuousMap.toLp 2 (volume : Measure (UnitAddTorus (Fin d))) ℂ
      (UnitAddTorus.mFourier k)
  have horth : Orthonormal ℂ eL2 := by
    have hm := orthonormal_iff_ite.mp (UnitAddTorus.orthonormal_mFourier (d := Fin d))
    rw [orthonormal_iff_ite]
    intro k m
    have h1 := ContinuousMap.inner_toLp (volume : Measure (UnitAddTorus (Fin d)))
      (UnitAddTorus.mFourier k) (UnitAddTorus.mFourier m)
    have h2 := ContinuousMap.inner_toLp
      (Measure.pi fun _ : Fin d ↦ (AddCircle.haarAddCircle : Measure UnitAddCircle))
      (UnitAddTorus.mFourier k) (UnitAddTorus.mFourier m)
    change ⟪ContinuousMap.toLp 2 volume ℂ (UnitAddTorus.mFourier k),
      ContinuousMap.toLp 2 volume ℂ (UnitAddTorus.mFourier m)⟫_ℂ = _
    rw [h1, TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle, ← h2]
    exact hm k m
  have hdense : ⊤ ≤ (Submodule.span ℂ (Set.range eL2)).topologicalClosure := by
    have htop : (Submodule.span ℂ (Set.range eL2)).topologicalClosure = ⊤ := by
      simpa only [eL2, Submodule.map_span, ContinuousLinearMap.coe_coe, ← Set.range_comp,
        Function.comp_def] using
        (ContinuousMap.toLp_denseRange ℂ (volume : Measure (UnitAddTorus (Fin d))) ℂ
          (p := 2) (by simp)).topologicalClosure_map_submodule
          (UnitAddTorus.span_mFourier_closure_eq_top (d := Fin d))
    exact htop.ge
  let bC := HilbertBasis.mk horth hdense
  have hbC_apply : ∀ k, bC k = eL2 k := fun k ↦ congrFun (HilbertBasis.coe_mk horth hdense) k
  have hg_hasSum : HasSum
      (fun k : Fin d → ℤ ↦
        (((Real.sqrt (gevreyWeight α β p k) : ℝ) : ℂ) * f.toℓ2 k) • eL2 k) gLp := by
    have hsumC : HasSum (fun k : Fin d → ℤ ↦
        (((Real.sqrt (gevreyWeight α β p k) : ℝ) : ℂ) * f.toℓ2 k) • UnitAddTorus.mFourier k)
        (complexGevreyEmbedC d α β p hα hβ hp f) := by
      have hsum_f : HasSum (fun k : Fin d → ℤ ↦ f.toℓ2 k • complexGevreyBasis d α β p hα hβ hp k)
          f := (complexGevreyBasis d α β p hα hβ hp).hasSum_repr f
      have h1 := hsum_f.map (complexGevreyEmbedC d α β p hα hβ hp)
        (complexGevreyEmbedC d α β p hα hβ hp).continuous
      refine h1.congr_fun fun k ↦ ?_
      dsimp only [Function.comp_def]
      ext x
      simp only [map_smul, ContinuousMap.smul_apply, smul_eq_mul, complexGevreyEmbedC_apply,
        evalComplexGevrey]
      rw [tsum_eq_single k]
      · have hrepr : (complexGevreyBasis d α β p hα hβ hp k).toℓ2 k = 1 := by
          have := (complexGevreyBasis d α β p hα hβ hp).repr_self k
          exact (congrFun (congrArg Subtype.val this) k).trans (by simp)
        rw [hrepr, mul_one]; ring
      · intro m hm
        have hrepr : (complexGevreyBasis d α β p hα hβ hp k).toℓ2 m = 0 := by
          have := (complexGevreyBasis d α β p hα hβ hp).repr_self k
          exact (congrFun (congrArg Subtype.val this) m).trans
            (by simp [lp.single_apply, hm])
        rw [hrepr, mul_zero, zero_mul]
    have h2 := hsumC.map (ContinuousMap.toLp 2 (volume : Measure (UnitAddTorus (Fin d))) ℂ)
      (ContinuousMap.toLp 2 (volume : Measure (UnitAddTorus (Fin d))) ℂ).continuous
    refine h2.congr_fun fun k ↦ ?_
    simp only [Function.comp_def, map_smul, eL2]
  have hinner : ∀ k : Fin d → ℤ, ⟪bC k, gLp⟫_ℂ =
      ((Real.sqrt (gevreyWeight α β p k) : ℝ) : ℂ) * f.toℓ2 k := by
    intro k
    have h1 := hg_hasSum.map (innerSL ℂ (bC k)) (innerSL ℂ (bC k)).continuous
    have h2 : HasSum (fun m : Fin d → ℤ ↦
        if m = k then ((Real.sqrt (gevreyWeight α β p k) : ℝ) : ℂ) * f.toℓ2 k else 0)
        (((Real.sqrt (gevreyWeight α β p k) : ℝ) : ℂ) * f.toℓ2 k) := hasSum_ite_eq k _
    refine (h2.unique (h1.congr_fun fun m ↦ ?_)).symm
    dsimp only [Function.comp_def]
    simp only [innerSL_apply_apply, inner_smul_right, hbC_apply]
    rw [orthonormal_iff_ite.mp horth k m]
    by_cases hmk : m = k
    · subst hmk; simp
    · simp [hmk, Ne.symm hmk]
  have hnorm_sq : ‖gLp‖ ^ 2 = ∑' k : Fin d → ℤ, gevreyWeight α β p k * ‖f.toℓ2 k‖ ^ 2 := by
    have h := bC.tsum_inner_mul_inner gLp gLp
    have hre : (⟪gLp, gLp⟫_ℂ).re = ‖gLp‖ ^ 2 := (norm_sq_eq_re_inner (𝕜 := ℂ) gLp).symm
    have hsum_term : Summable fun k : Fin d → ℤ ↦ ⟪gLp, bC k⟫_ℂ * ⟪bC k, gLp⟫_ℂ := by
      have hsq : Summable fun k : Fin d → ℤ ↦ gevreyWeight α β p k * ‖f.toℓ2 k‖ ^ 2 := by
        have hm := (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).mp f.toℓ2.prop
        have hfsq : Summable fun k : Fin d → ℤ ↦ ‖f.toℓ2 k‖ ^ 2 := by simpa using hm
        refine Summable.of_nonneg_of_le
          (fun k ↦ mul_nonneg (gevreyWeight_nonneg _ _ _ k) (sq_nonneg _)) (fun k ↦ ?_) hfsq
        nlinarith [gevreyWeight_le_one (d := d) (α := α) (p := p) hβ.le k, sq_nonneg ‖f.toℓ2 k‖]
      refine Summable.of_norm_bounded hsq fun k ↦ ?_
      rw [← inner_conj_symm gLp (bC k), hinner k, norm_mul, RCLike.norm_conj, ← sq,
        norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
        Real.sq_sqrt (gevreyWeight_nonneg _ _ _ _)]
    rw [← hre, ← h, Complex.re_tsum hsum_term]
    refine tsum_congr fun k ↦ ?_
    rw [← inner_conj_symm gLp (bC k), hinner k, mul_comm, Complex.mul_conj, Complex.ofReal_re,
      Complex.normSq_eq_norm_sq, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
      Real.sq_sqrt (gevreyWeight_nonneg _ _ _ _)]
  have hgLp_int : ∫ x : UnitAddTorus (Fin d), ‖gLp x‖ ^ 2 ∂volume = ‖gLp‖ ^ 2 := by
    have hinner_eq := MeasureTheory.L2.inner_def (𝕜 := ℂ) (f := gLp) (g := gLp)
    have hre : ‖gLp‖ ^ 2 = (∫ a : UnitAddTorus (Fin d), ⟪gLp a, gLp a⟫_ℂ ∂volume).re := by
      rw [← hinner_eq]; exact norm_sq_eq_re_inner (𝕜 := ℂ) gLp
    rw [hre]
    have hfn : (fun x ↦ ⟪gLp x, gLp x⟫_ℂ) = fun x ↦ Complex.ofRealCLM (‖gLp x‖ ^ 2) := by
      ext x; rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (gLp x)]; simp
    rw [hfn, Complex.ofRealCLM.integral_comp_comm
      ((Lp.memLp gLp).integrable_norm_pow (by norm_num))]
    rfl
  rw [← hnorm_sq, ← hgLp_int]
  refine integral_congr_ae ?_
  filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (volume : Measure (UnitAddTorus (Fin d)))
    (𝕜 := ℂ) (complexGevreyEmbedC d α β p hα hβ hp f)] with x hx
  simp only [gLp, hx, complexGevreyEmbedC_apply]

end ComplexGevreySpaceInstances

/-- The extended worst-case `L∞` error `sup_{‖f‖ ≤ 1} ‖S_{∞, d} f - A(f)‖_{L∞}` in `ℝ≥0∞`. -/
noncomputable def eWorstCaseLInfError (d : ℕ) (α β p : ℝ) (hα : 0 < α) (hβ : 0 < β) (hp : 0 < p)
    {n : ℕ} (A : ComplexNonadaptiveAlg (ComplexGevreySpace d α β p hα hβ hp)
      (Lp ℂ ∞ (volume : Measure (UnitAddTorus (Fin d)))) n) : ℝ≥0∞ :=
  ⨆ f : {f : ComplexGevreySpace d α β p hα hβ hp // ‖f‖ ≤ 1},
    ‖complexGevreyEmbedLInf d α β p hα hβ hp f.1 - A.eval f.1‖ₑ

lemma eWorstCaseLInfError_def (d : ℕ) (α β p : ℝ) (hα : 0 < α) (hβ : 0 < β) (hp : 0 < p)
    {n : ℕ} (A : ComplexNonadaptiveAlg (ComplexGevreySpace d α β p hα hβ hp)
      (Lp ℂ ∞ (volume : Measure (UnitAddTorus (Fin d)))) n) :
    eWorstCaseLInfError d α β p hα hβ hp A =
      ⨆ f : {f : ComplexGevreySpace d α β p hα hβ hp // ‖f‖ ≤ 1},
        ‖complexGevreyEmbedLInf d α β p hα hβ hp f.1 - A.eval f.1‖ₑ := by rfl

/-- The `n`-th minimal worst-case `L∞` approximation error `e_∞^{wor}(n, d)`. -/
noncomputable def minWorstCaseLInfError (α β p : ℝ) (hα : 0 < α) (hβ : 0 < β) (hp : 0 < p)
    (n d : ℕ) : ℝ :=
  (⨅ A : ComplexNonadaptiveAlg (ComplexGevreySpace d α β p hα hβ hp)
      (Lp ℂ ∞ (volume : Measure (UnitAddTorus (Fin d)))) n,
    eWorstCaseLInfError d α β p hα hβ hp A).toReal

lemma minWorstCaseLInfError_def (α β p : ℝ) (hα : 0 < α) (hβ : 0 < β) (hp : 0 < p) (n d : ℕ) :
    minWorstCaseLInfError α β p hα hβ hp n d =
      (⨅ A : ComplexNonadaptiveAlg (ComplexGevreySpace d α β p hα hβ hp)
          (Lp ℂ ∞ (volume : Measure (UnitAddTorus (Fin d)))) n,
        eWorstCaseLInfError d α β p hα hβ hp A).toReal := by rfl

private lemma tsum_mul_le_sqrt_mul_sqrt {a b : ℕ → ℝ} (ha : ∀ j, 0 ≤ a j) (hb : ∀ j, 0 ≤ b j)
    (ha2 : Summable fun j ↦ a j ^ 2) (hb2 : Summable fun j ↦ b j ^ 2) :
    (∑' j, a j * b j) ≤ Real.sqrt (∑' j, a j ^ 2) * Real.sqrt (∑' j, b j ^ 2) := by
  have hab : Summable fun j ↦ a j * b j := by
    refine Summable.of_nonneg_of_le (fun j ↦ mul_nonneg (ha j) (hb j)) (fun j ↦ ?_)
      ((ha2.add hb2).div_const 2)
    nlinarith [sq_nonneg (a j - b j)]
  have hfin : ∀ s : Finset ℕ,
      ∑ j ∈ s, a j * b j ≤ Real.sqrt (∑' j, a j ^ 2) * Real.sqrt (∑' j, b j ^ 2) := by
    intro s
    have hcs : (∑ j ∈ s, a j * b j) ^ 2 ≤ (∑ j ∈ s, a j ^ 2) * (∑ j ∈ s, b j ^ 2) :=
      Finset.sum_mul_sq_le_sq_mul_sq s a b
    have hle1 : ∑ j ∈ s, a j ^ 2 ≤ ∑' j, a j ^ 2 := ha2.sum_le_tsum s fun j _ ↦ sq_nonneg (a j)
    have hle2 : ∑ j ∈ s, b j ^ 2 ≤ ∑' j, b j ^ 2 := hb2.sum_le_tsum s fun j _ ↦ sq_nonneg (b j)
    have hprod : (∑ j ∈ s, a j * b j) ^ 2 ≤ (∑' j, a j ^ 2) * (∑' j, b j ^ 2) :=
      hcs.trans (mul_le_mul hle1 hle2 (Finset.sum_nonneg fun j _ ↦ sq_nonneg _)
        (tsum_nonneg fun j ↦ sq_nonneg _))
    rw [← Real.sqrt_mul (tsum_nonneg fun j ↦ sq_nonneg _)]
    exact Real.le_sqrt_of_sq_le hprod
  exact hab.tsum_le_of_sum_le hfin

/-- Spectral characterization of the minimal worst-case `L∞` approximation error:
`e_∞^{wor}(n, d) = (∑_{k ≥ n} λ_{d, k+1})^{1/2}`. -/
theorem minWorstCaseLInfError_eq_spectralAvgErr {d : ℕ} (hd : 1 ≤ d) {α β p : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hp : 0 < p) (n : ℕ) :
    minWorstCaseLInfError α β p hα hβ hp n d = spectralAvgErr α β p n d := by
  obtain ⟨e, he⟩ := exists_equiv_gevreyEig hd hα hβ hp
  have hsum_eig : Summable (gevreyEig d α β p) := summable_gevreyEig hd hα hβ hp
  have hinf_eq :
      (⨅ A : ComplexNonadaptiveAlg (ComplexGevreySpace d α β p hα hβ hp)
          (Lp ℂ ∞ (volume : Measure (UnitAddTorus (Fin d)))) n,
        eWorstCaseLInfError d α β p hα hβ hp A) =
      ENNReal.ofReal (spectralAvgErr α β p n d) := by
    apply le_antisymm
    · let recov : (Fin n → ℂ) → Lp ℂ ∞ (volume : Measure (UnitAddTorus (Fin d))) :=
        fun y ↦ ∑ i : Fin n,
          (y i * ((Real.sqrt (gevreyWeight α β p (e i.1)) : ℝ) : ℂ)) •
            ContinuousMap.toLp ∞ (volume : Measure (UnitAddTorus (Fin d))) ℂ
              (UnitAddTorus.mFourier (e i.1))
      have hrecov_cont : Continuous recov := by fun_prop
      have hrecov_meas :
          @Measurable (Fin n → ℂ) (Lp ℂ ∞ (volume : Measure (UnitAddTorus (Fin d))))
            inferInstance (borel _) recov := by
        let _ : MeasurableSpace (Lp ℂ ∞ (volume : Measure (UnitAddTorus (Fin d)))) := borel _
        have : BorelSpace (Lp ℂ ∞ (volume : Measure (UnitAddTorus (Fin d)))) := ⟨rfl⟩
        exact hrecov_cont.measurable
      let Astar : ComplexNonadaptiveAlg (ComplexGevreySpace d α β p hα hβ hp)
          (Lp ℂ ∞ (volume : Measure (UnitAddTorus (Fin d)))) n :=
        { info := fun i ↦ innerSL ℂ (complexGevreyBasis d α β p hα hβ hp (e i.1))
          recover := recov
          measurable_recover := hrecov_meas }
      refine (iInf_le _ Astar).trans ?_
      rw [eWorstCaseLInfError_def]
      refine iSup_le fun ⟨f, hf⟩ ↦ ?_
      rw [← ofReal_norm_eq_enorm']
      refine ENNReal.ofReal_le_ofReal ?_
      let gC : C(UnitAddTorus (Fin d), ℂ) :=
        complexGevreyEmbedC d α β p hα hβ hp f -
          ∑ i : Fin n, (f.toℓ2 (e i.1) * ((Real.sqrt (gevreyWeight α β p (e i.1)) : ℝ) : ℂ)) •
            UnitAddTorus.mFourier (e i.1)
      have hLp_eq : complexGevreyEmbedLInf d α β p hα hβ hp f - Astar.eval f =
          gC.toLp ∞ (volume : Measure (UnitAddTorus (Fin d))) ℂ := by
        simp only [gC, map_sub, map_sum, map_smul, complexGevreyEmbedLInf_apply, Astar,
          ComplexNonadaptiveAlg.eval_apply, recov, innerSL_apply_apply,
          inner_complexGevreyBasis_eq]
      have hnorm_le : ‖complexGevreyEmbedLInf d α β p hα hβ hp f - Astar.eval f‖ ≤ ‖gC‖ := by
        rw [hLp_eq]
        have hnorm1 : ‖(ContinuousMap.toLp ∞ (volume : Measure (UnitAddTorus (Fin d))) ℂ :
            C(UnitAddTorus (Fin d), ℂ) →L[ℂ]
              Lp ℂ ∞ (volume : Measure (UnitAddTorus (Fin d))))‖ ≤ 1 := by
          simpa using ContinuousMap.toLp_norm_le (α := UnitAddTorus (Fin d)) (E := ℂ) (𝕜 := ℂ)
            (p := ∞) (μ := (volume : Measure (UnitAddTorus (Fin d))))
        exact (ContinuousLinearMap.le_opNorm _ gC).trans
          (by simpa using mul_le_mul_of_nonneg_right hnorm1 (norm_nonneg gC))
      refine hnorm_le.trans ?_
      rw [spectralAvgErr_def]
      refine (ContinuousMap.norm_le _ (Real.sqrt_nonneg _)).mpr fun x ↦ ?_
      have hsum_all : Summable fun m : ℕ ↦
          ((Real.sqrt (gevreyWeight α β p (e m)) : ℝ) : ℂ) * f.toℓ2 (e m) *
            UnitAddTorus.mFourier (e m) x := by
        have hfsq : Summable fun m : ℕ ↦ ‖f.toℓ2 (e m)‖ ^ 2 := by
          have hm := (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).mp f.toℓ2.prop
          have h1 : Summable fun k : Fin d → ℤ ↦ ‖f.toℓ2 k‖ ^ 2 := by simpa using hm
          exact h1.comp_injective e.injective
        refine Summable.of_norm_bounded (((hsum_eig.add hfsq).div_const 2)) fun m ↦ ?_
        rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
          norm_mFourier_eq_one, mul_one, he m]
        have h0 := sq_nonneg (Real.sqrt (gevreyEig d α β p m) - ‖f.toℓ2 (e m)‖)
        have h1 := Real.sq_sqrt (gevreyEig_nonneg d (α := α) (p := p) hβ.le m)
        nlinarith
      have hgx : gC x = ∑' j : ℕ,
          ((Real.sqrt (gevreyEig d α β p (n + j)) : ℝ) : ℂ) * f.toℓ2 (e (n + j)) *
            UnitAddTorus.mFourier (e (n + j)) x := by
        simp only [gC, ContinuousMap.sub_apply, ContinuousMap.coe_sum, Finset.sum_apply,
          ContinuousMap.smul_apply, smul_eq_mul, complexGevreyEmbedC_apply]
        rw [evalComplexGevrey, ← e.tsum_eq, ← hsum_all.sum_add_tsum_nat_add n]
        have hfin : ∑ i : Fin n, f.toℓ2 (e i.1) *
            ((Real.sqrt (gevreyWeight α β p (e i.1)) : ℝ) : ℂ) *
            UnitAddTorus.mFourier (e i.1) x =
            ∑ m ∈ Finset.range n,
              ((Real.sqrt (gevreyWeight α β p (e m)) : ℝ) : ℂ) * f.toℓ2 (e m) *
                UnitAddTorus.mFourier (e m) x := by
          rw [← Fin.sum_univ_eq_sum_range]
          exact Finset.sum_congr rfl fun i _ ↦ by ring
        rw [hfin, add_sub_cancel_left]
        refine tsum_congr fun j ↦ ?_
        rw [add_comm j n, he (n + j)]
      rw [hgx]
      have hfsq_tail : Summable fun j : ℕ ↦ ‖f.toℓ2 (e (n + j))‖ ^ 2 := by
        have hm := (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).mp f.toℓ2.prop
        have h1 : Summable fun k : Fin d → ℤ ↦ ‖f.toℓ2 k‖ ^ 2 := by simpa using hm
        exact h1.comp_injective (e.injective.comp (add_right_injective n))
      have heig_tail : Summable fun j : ℕ ↦ gevreyEig d α β p (n + j) :=
        hsum_eig.comp_injective (add_right_injective n)
      have hnorm_sum : Summable fun j : ℕ ↦
          Real.sqrt (gevreyEig d α β p (n + j)) * ‖f.toℓ2 (e (n + j))‖ := by
        refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun j ↦ ?_)
          ((heig_tail.add hfsq_tail).div_const 2)
        have h0 := sq_nonneg (Real.sqrt (gevreyEig d α β p (n + j)) - ‖f.toℓ2 (e (n + j))‖)
        have h1 := Real.sq_sqrt (gevreyEig_nonneg d (α := α) (p := p) hβ.le (n + j))
        nlinarith
      have hnorm_tsum : ‖∑' j : ℕ, ((Real.sqrt (gevreyEig d α β p (n + j)) : ℝ) : ℂ) *
          f.toℓ2 (e (n + j)) * UnitAddTorus.mFourier (e (n + j)) x‖ ≤
          ∑' j : ℕ, Real.sqrt (gevreyEig d α β p (n + j)) * ‖f.toℓ2 (e (n + j))‖ := by
        refine (norm_tsum_le_tsum_norm ?_).trans_eq ?_
        · refine hnorm_sum.congr fun j ↦ ?_
          rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
            norm_mFourier_eq_one, mul_one]
        · refine tsum_congr fun j ↦ ?_
          rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
            norm_mFourier_eq_one, mul_one]
      have hcs := tsum_mul_le_sqrt_mul_sqrt
        (fun j ↦ Real.sqrt_nonneg (gevreyEig d α β p (n + j))) (fun j ↦ norm_nonneg _)
        (heig_tail.congr fun j ↦ (Real.sq_sqrt (gevreyEig_nonneg d hβ.le (n + j))).symm) hfsq_tail
      have hsq_bound : ∑' j : ℕ, ‖f.toℓ2 (e (n + j))‖ ^ 2 ≤ 1 := by
        have hfull : Summable fun m : ℕ ↦ ‖f.toℓ2 (e m)‖ ^ 2 := by
          have hm := (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).mp f.toℓ2.prop
          exact (by simpa using hm : Summable fun k ↦ ‖f.toℓ2 k‖ ^ 2).comp_injective e.injective
        calc (∑' j : ℕ, ‖f.toℓ2 (e (n + j))‖ ^ 2)
            ≤ ∑' m : ℕ, ‖f.toℓ2 (e m)‖ ^ 2 := by
              rw [← hfull.sum_add_tsum_nat_add n]
              have hnn : 0 ≤ ∑ m ∈ Finset.range n, ‖f.toℓ2 (e m)‖ ^ 2 :=
                Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
              have heq : (∑' j : ℕ, ‖f.toℓ2 (e (n + j))‖ ^ 2) =
                  ∑' j : ℕ, ‖f.toℓ2 (e (j + n))‖ ^ 2 := tsum_congr fun j ↦ by rw [add_comm]
              linarith
          _ = ‖f‖ ^ 2 := by
              rw [e.tsum_eq (fun k ↦ ‖f.toℓ2 k‖ ^ 2), tsum_norm_sq_complexToℓ2]
          _ ≤ 1 := by nlinarith [norm_nonneg f]
      calc ‖∑' j : ℕ, ((Real.sqrt (gevreyEig d α β p (n + j)) : ℝ) : ℂ) *
              f.toℓ2 (e (n + j)) * UnitAddTorus.mFourier (e (n + j)) x‖
          ≤ ∑' j : ℕ, Real.sqrt (gevreyEig d α β p (n + j)) * ‖f.toℓ2 (e (n + j))‖ := hnorm_tsum
        _ ≤ Real.sqrt (∑' j : ℕ, (Real.sqrt (gevreyEig d α β p (n + j))) ^ 2) *
              Real.sqrt (∑' j : ℕ, ‖f.toℓ2 (e (n + j))‖ ^ 2) := hcs
        _ ≤ Real.sqrt (∑' j : ℕ, gevreyEig d α β p (n + j)) * 1 := by
            have heq : (∑' j : ℕ, (Real.sqrt (gevreyEig d α β p (n + j))) ^ 2) =
                ∑' j : ℕ, gevreyEig d α β p (n + j) :=
              tsum_congr fun j ↦ Real.sq_sqrt (gevreyEig_nonneg d hβ.le (n + j))
            rw [heq]
            exact mul_le_mul_of_nonneg_left (Real.sqrt_le_one.mpr hsq_bound) (Real.sqrt_nonneg _)
        _ = Real.sqrt (∑' j : ℕ, gevreyEig d α β p (n + j)) := mul_one _
    · refine le_iInf fun A ↦ ?_
      by_cases htop : eWorstCaseLInfError d α β p hα hβ hp A = ⊤
      · rw [htop]; exact le_top
      set M : ℝ := (eWorstCaseLInfError d α β p hα hβ hp A).toReal
      have hM_nn : 0 ≤ M := ENNReal.toReal_nonneg
      have hM_eq : ENNReal.ofReal M = eWorstCaseLInfError d α β p hα hβ hp A :=
        ENNReal.ofReal_toReal htop
      let w : Fin n → ComplexGevreySpace d α β p hα hβ hp :=
        fun i ↦ (InnerProductSpace.toDual ℂ _).symm (A.info i)
      have hw : ∀ i f, A.info i f = ⟪w i, f⟫_ℂ := fun i f ↦ by
        simp [w]
      let W : Submodule ℂ (ComplexGevreySpace d α β p hα hβ hp) :=
        Submodule.span ℂ (Set.range w)
      have hW_fd : FiniteDimensional ℂ W :=
        FiniteDimensional.span_of_finite ℂ (Set.finite_range w)
      set r : ℕ := Module.finrank ℂ W
      have hr_le : r ≤ n := by
        classical
        have hcard : (Set.range w).Finite := Set.finite_range w
        let _ := hcard.fintype
        calc r = Module.finrank ℂ W := rfl
          _ ≤ (Set.range w).toFinset.card := by
              simpa [Set.toFinset_card] using finrank_span_le_card (Set.range w)
          _ ≤ (Finset.univ.image w).card := by
              refine Finset.card_le_card fun x hx ↦ ?_
              rcases (Set.mem_toFinset.mp hx) with ⟨i, rfl⟩
              exact Finset.mem_image_of_mem w (Finset.mem_univ i)
          _ ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_image_le
          _ = n := Finset.card_fin n
      let bW : OrthonormalBasis (Fin r) ℂ W := stdOrthonormalBasis ℂ W
      let v : Fin r → ComplexGevreySpace d α β p hα hβ hp := fun m ↦ (bW m).1
      have hv_orth : Orthonormal ℂ v := by
        rw [orthonormal_iff_ite]
        intro m₁ m₂
        exact orthonormal_iff_ite.mp bW.orthonormal m₁ m₂
      let PW : ComplexGevreySpace d α β p hα hβ hp → ComplexGevreySpace d α β p hα hβ hp :=
        fun f ↦ ∑ m : Fin r, ⟪v m, f⟫_ℂ • v m
      have hPW_orth : ∀ f u, u ∈ W → ⟪u, f - PW f⟫_ℂ = 0 := by
        intro f u hu
        have hu_eq : u = ∑ m : Fin r, ⟪v m, u⟫_ℂ • v m := by
          have := bW.sum_repr ⟨u, hu⟩
          have hval := congrArg Subtype.val this
          simpa [v, bW.repr_apply_apply] using hval.symm
        rw [hu_eq, sum_inner]
        refine Finset.sum_eq_zero fun m _ ↦ ?_
        rw [inner_smul_left, inner_sub_right]
        have hP : ⟪v m, PW f⟫_ℂ = ⟪v m, f⟫_ℂ := by
          simp only [PW, inner_sum, inner_smul_right]
          rw [Finset.sum_eq_single m]
          · rw [orthonormal_iff_ite.mp hv_orth m m]
            simp only [↓reduceIte, mul_one]
          · intro m' _ hm'
            rw [orthonormal_iff_ite.mp hv_orth m m',
              ite_eq_right_iff.mpr fun h' ↦ absurd h'.symm hm', mul_zero]
          · intro hm; exact absurd (Finset.mem_univ _) hm
        rw [hP, sub_self, mul_zero]
      have hPW_norm_sq : ∀ f, ‖f - PW f‖ ^ 2 = ‖f‖ ^ 2 - ∑ m : Fin r, ‖⟪v m, f⟫_ℂ‖ ^ 2 := by
        intro f
        have horth : ⟪PW f, f - PW f⟫_ℂ = 0 :=
          hPW_orth f (PW f) (Submodule.sum_mem _ fun m _ ↦ Submodule.smul_mem _ _ (bW m).2)
        have hpyth : ‖f‖ ^ 2 = ‖PW f‖ ^ 2 + ‖f - PW f‖ ^ 2 := by
          have h1 : f = PW f + (f - PW f) := (add_sub_cancel _ _).symm
          have h2 := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (PW f) (f - PW f) horth
          simp_rw [← sq] at h2
          rwa [← h1] at h2
        have hPsq : ‖PW f‖ ^ 2 = ∑ m : Fin r, ‖⟪v m, f⟫_ℂ‖ ^ 2 := by
          have h1 : (‖PW f‖ ^ 2 : ℂ) = ⟪PW f, PW f⟫_ℂ := (inner_self_eq_norm_sq_to_K (PW f)).symm
          have h2 : ⟪PW f, PW f⟫_ℂ = ∑ m : Fin r, ((‖⟪v m, f⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
            simp only [PW, sum_inner, inner_sum, inner_smul_left, inner_smul_right]
            refine Finset.sum_congr rfl fun m _ ↦ ?_
            rw [Finset.sum_eq_single m]
            · rw [orthonormal_iff_ite.mp hv_orth m m]
              simp only [↓reduceIte, mul_one]
              rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
            · intro m' _ hm'
              rw [orthonormal_iff_ite.mp hv_orth m' m,
                ite_eq_right_iff.mpr fun h' ↦ absurd h' hm', mul_zero]
            · intro hm; exact absurd (Finset.mem_univ _) hm
          rw [h2, ← Complex.ofReal_sum] at h1
          exact_mod_cast h1
        linarith
      have hfx_le : ∀ x : UnitAddTorus (Fin d),
          ‖complexKerVec d α β p hα hβ hp x - PW (complexKerVec d α β p hα hβ hp x)‖ ≤ M := by
        intro x
        set fx := complexKerVec d α β p hα hβ hp x - PW (complexKerVec d α β p hα hβ hp x)
        by_cases h0 : ‖fx‖ = 0
        · rw [h0]; exact hM_nn
        have hpos : 0 < ‖fx‖ := lt_of_le_of_ne (norm_nonneg fx) (Ne.symm h0)
        let gx : ComplexGevreySpace d α β p hα hβ hp := ((‖fx‖⁻¹ : ℝ) : ℂ) • fx
        have hgx_norm : ‖gx‖ = 1 := by
          rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le),
            inv_mul_cancel₀ hpos.ne']
        have hgx_info : ∀ i : Fin n, A.info i gx = 0 := by
          intro i
          rw [hw i gx, inner_smul_right,
            hPW_orth _ (w i) (Submodule.subset_span ⟨i, rfl⟩), mul_zero]
        have hA_eq : A.eval gx = A.eval (-gx) := by
          simp only [ComplexNonadaptiveAlg.eval_apply, map_neg, hgx_info, neg_zero]
        have heval_gx : ‖evalComplexGevrey gx x‖ = ‖fx‖ := by
          rw [evalComplexGevrey_eq_inner]
          have hker_split : complexKerVec d α β p hα hβ hp x =
              fx + PW (complexKerVec d α β p hα hβ hp x) := (sub_add_cancel _ _).symm
          have hinner_fx : ⟪complexKerVec d α β p hα hβ hp x, fx⟫_ℂ = ((‖fx‖ ^ 2 : ℝ) : ℂ) := by
            rw [hker_split, inner_add_left,
              hPW_orth _ _ (Submodule.sum_mem _ fun m _ ↦ Submodule.smul_mem _ _ (bW m).2),
              add_zero, inner_self_eq_norm_sq_to_K]
            simp
          rw [inner_smul_right, hinner_fx, norm_mul, Complex.norm_real, Complex.norm_real,
            Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), Real.norm_of_nonneg (sq_nonneg _),
            sq, ← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul]
        have hnorm_gx : ‖fx‖ ≤ ‖complexGevreyEmbedLInf d α β p hα hβ hp gx‖ := by
          rw [norm_complexGevreyEmbedLInf, ← heval_gx]
          exact ContinuousMap.norm_coe_le_norm (complexGevreyEmbedC d α β p hα hβ hp gx) x
        have hsym := norm_le_of_symmetric_error
          (complexGevreyEmbedLInf d α β p hα hβ hp).toLinearMap.toAddMonoidHom gx (A.eval gx)
        have hsym' : ‖complexGevreyEmbedLInf d α β p hα hβ hp gx‖ ≤
            max ‖complexGevreyEmbedLInf d α β p hα hβ hp gx - A.eval gx‖
                ‖complexGevreyEmbedLInf d α β p hα hβ hp (-gx) - A.eval (-gx)‖ := by
          rwa [← hA_eq]
        have hmax_le : max ‖complexGevreyEmbedLInf d α β p hα hβ hp gx - A.eval gx‖
            ‖complexGevreyEmbedLInf d α β p hα hβ hp (-gx) - A.eval (-gx)‖ ≤ M := by
          refine max_le ?_ ?_
          · have h1 := le_iSup (fun f : {f : ComplexGevreySpace d α β p hα hβ hp // ‖f‖ ≤ 1} ↦
                ‖complexGevreyEmbedLInf d α β p hα hβ hp f.1 - A.eval f.1‖ₑ) ⟨gx, hgx_norm.le⟩
            rw [← ofReal_norm_eq_enorm', ← eWorstCaseLInfError_def, ← hM_eq] at h1
            exact (ENNReal.ofReal_le_ofReal_iff hM_nn).mp h1
          · have h1 := le_iSup (fun f : {f : ComplexGevreySpace d α β p hα hβ hp // ‖f‖ ≤ 1} ↦
                ‖complexGevreyEmbedLInf d α β p hα hβ hp f.1 - A.eval f.1‖ₑ)
                ⟨-gx, by rw [norm_neg, hgx_norm]⟩
            rw [← ofReal_norm_eq_enorm', ← eWorstCaseLInfError_def, ← hM_eq] at h1
            exact (ENNReal.ofReal_le_ofReal_iff hM_nn).mp h1
        exact hnorm_gx.trans (hsym'.trans hmax_le)
      have hint_le : ∫ x : UnitAddTorus (Fin d),
          ‖complexKerVec d α β p hα hβ hp x - PW (complexKerVec d α β p hα hβ hp x)‖ ^ 2 ∂volume ≤
          M ^ 2 := by
        have hcont_sum : Continuous fun x : UnitAddTorus (Fin d) ↦
            ∑ m : Fin r, ‖evalComplexGevrey (v m) x‖ ^ 2 := by
          have : ∀ m : Fin r, Continuous fun x ↦ ‖evalComplexGevrey (v m) x‖ ^ 2 :=
            fun m ↦ (continuous_evalComplexGevrey (v m)).norm.pow 2
          fun_prop
        have hcont : Continuous fun x : UnitAddTorus (Fin d) ↦
            gevreyTrace d α β p - ∑ m : Fin r, ‖evalComplexGevrey (v m) x‖ ^ 2 :=
          continuous_const.sub hcont_sum
        have hfn_eq : (fun x : UnitAddTorus (Fin d) ↦
            ‖complexKerVec d α β p hα hβ hp x - PW (complexKerVec d α β p hα hβ hp x)‖ ^ 2) =
            fun x ↦ gevreyTrace d α β p - ∑ m : Fin r, ‖evalComplexGevrey (v m) x‖ ^ 2 := by
          ext x
          rw [hPW_norm_sq, norm_complexKerVec_sq]
          congr 1
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          rw [← inner_conj_symm, RCLike.norm_conj, ← evalComplexGevrey_eq_inner]
        have hint : Integrable (fun x : UnitAddTorus (Fin d) ↦
            ‖complexKerVec d α β p hα hβ hp x - PW (complexKerVec d α β p hα hβ hp x)‖ ^ 2)
            volume := by
          rw [hfn_eq]
          exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
        calc ∫ x : UnitAddTorus (Fin d),
              ‖complexKerVec d α β p hα hβ hp x - PW (complexKerVec d α β p hα hβ hp x)‖ ^ 2
                ∂volume
            ≤ ∫ _ : UnitAddTorus (Fin d), M ^ 2 ∂volume :=
              integral_mono hint (integrable_const _) fun x ↦
                sq_le_sq' (by linarith [norm_nonneg (complexKerVec d α β p hα hβ hp x -
                  PW (complexKerVec d α β p hα hβ hp x)), hM_nn]) (hfx_le x)
          _ = M ^ 2 := by simp
      let a : ℕ → ℝ := fun j ↦ ∑ m : Fin r, ‖(v m).toℓ2 (e j)‖ ^ 2
      have ha_nn : ∀ j, 0 ≤ a j := fun j ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      have ha_le : ∀ j, a j ≤ 1 := by
        intro j
        have h1 := hPW_norm_sq (complexGevreyBasis d α β p hα hβ hp (e j))
        have hnorm1 : ‖complexGevreyBasis d α β p hα hβ hp (e j)‖ = 1 :=
          (complexGevreyBasis d α β p hα hβ hp).orthonormal.1 (e j)
        have hsum_eq : ∑ m : Fin r, ‖⟪v m, complexGevreyBasis d α β p hα hβ hp (e j)⟫_ℂ‖ ^ 2 =
            a j := by
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          rw [← inner_conj_symm, RCLike.norm_conj, inner_complexGevreyBasis_eq]
        rw [hnorm1, one_pow, hsum_eq] at h1
        linarith [sq_nonneg ‖complexGevreyBasis d α β p hα hβ hp (e j) -
          PW (complexGevreyBasis d α β p hα hβ hp (e j))‖]
      have ha_sum_m : ∀ m : Fin r, Summable fun j : ℕ ↦ ‖(v m).toℓ2 (e j)‖ ^ 2 := fun m ↦ by
        have hm := (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).mp (v m).toℓ2.prop
        exact (by simpa using hm : Summable fun k ↦ ‖(v m).toℓ2 k‖ ^ 2).comp_injective e.injective
      have ha_sum : Summable a := summable_sum fun m _ ↦ ha_sum_m m
      have ha_tot : (∑' j, a j) ≤ (n : ℝ) := by
        calc (∑' j, a j) = ∑ m : Fin r, ∑' j, ‖(v m).toℓ2 (e j)‖ ^ 2 :=
              Summable.tsum_finsetSum fun m _ ↦ ha_sum_m m
          _ = ∑ m : Fin r, ‖v m‖ ^ 2 := Finset.sum_congr rfl fun m _ ↦ by
              rw [e.tsum_eq (fun k ↦ ‖(v m).toℓ2 k‖ ^ 2), tsum_norm_sq_complexToℓ2]
          _ = (r : ℝ) := by
              simp [hv_orth.1]
          _ ≤ (n : ℝ) := by exact_mod_cast hr_le
      have hint_eq : ∫ x : UnitAddTorus (Fin d),
          ‖complexKerVec d α β p hα hβ hp x - PW (complexKerVec d α β p hα hβ hp x)‖ ^ 2 ∂volume =
          ∑' j : ℕ, gevreyEig d α β p j * (1 - a j) := by
        have hfn_eq : (fun x : UnitAddTorus (Fin d) ↦
            ‖complexKerVec d α β p hα hβ hp x - PW (complexKerVec d α β p hα hβ hp x)‖ ^ 2) =
            fun x ↦ gevreyTrace d α β p - ∑ m : Fin r, ‖evalComplexGevrey (v m) x‖ ^ 2 := by
          ext x
          rw [hPW_norm_sq, norm_complexKerVec_sq]
          congr 1
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          rw [← inner_conj_symm, RCLike.norm_conj, ← evalComplexGevrey_eq_inner]
        have hcont_sum : Continuous fun x : UnitAddTorus (Fin d) ↦
            ∑ m : Fin r, ‖evalComplexGevrey (v m) x‖ ^ 2 := by
          have : ∀ m : Fin r, Continuous fun x ↦ ‖evalComplexGevrey (v m) x‖ ^ 2 :=
            fun m ↦ (continuous_evalComplexGevrey (v m)).norm.pow 2
          fun_prop
        have hint_sum_eq : ∀ s : Finset (Fin r),
            ∫ x : UnitAddTorus (Fin d), ∑ m ∈ s, ‖evalComplexGevrey (v m) x‖ ^ 2 ∂volume =
              ∑ m ∈ s, ∫ x : UnitAddTorus (Fin d), ‖evalComplexGevrey (v m) x‖ ^ 2 ∂volume := by
          intro s
          induction s using Finset.induction_on with
          | empty => simp
          | @insert a t ha ih =>
            have hcont_t : Continuous fun x : UnitAddTorus (Fin d) ↦
                ∑ m ∈ t, ‖evalComplexGevrey (v m) x‖ ^ 2 := by
              have : ∀ m : Fin r, Continuous fun x ↦ ‖evalComplexGevrey (v m) x‖ ^ 2 :=
                fun m ↦ (continuous_evalComplexGevrey (v m)).norm.pow 2
              fun_prop
            have hint_a : Integrable (fun x : UnitAddTorus (Fin d) ↦
                ‖evalComplexGevrey (v a) x‖ ^ 2) volume :=
              ((continuous_evalComplexGevrey (v a)).norm.pow 2).integrable_of_hasCompactSupport
                (HasCompactSupport.of_compactSpace _)
            simp_rw [Finset.sum_insert ha]
            rw [integral_add hint_a
              (hcont_t.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)), ih]
        rw [hfn_eq, integral_sub (integrable_const _)
          (hcont_sum.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)),
          integral_const, smul_eq_mul, Measure.real, measure_univ, ENNReal.toReal_one, one_mul,
          hint_sum_eq Finset.univ]
        simp_rw [integral_norm_sq_evalComplexGevrey, ← e.tsum_eq, he]
        have hsum_wa : Summable fun j : ℕ ↦ gevreyEig d α β p j * a j := by
          refine Summable.of_nonneg_of_le
            (fun j ↦ mul_nonneg (gevreyEig_nonneg d hβ.le j) (ha_nn j)) (fun j ↦ ?_) hsum_eig
          nlinarith [gevreyEig_nonneg d (α := α) (p := p) hβ.le j, ha_le j]
        have hsum_m : ∀ m : Fin r, Summable fun j : ℕ ↦
            gevreyEig d α β p j * ‖(v m).toℓ2 (e j)‖ ^ 2 := fun m ↦ by
          refine Summable.of_nonneg_of_le
            (fun j ↦ mul_nonneg (gevreyEig_nonneg d (α := α) (p := p) hβ.le j) (sq_nonneg _))
            (fun j ↦ ?_) (ha_sum_m m)
          nlinarith [gevreyEig_le_one d (α := α) (p := p) hβ.le j, sq_nonneg ‖(v m).toℓ2 (e j)‖]
        rw [← tsum_gevreyEig_eq_gevreyTrace hd hα hβ hp,
          ← Summable.tsum_finsetSum fun m _ ↦ hsum_m m]
        have hrew : (∑' j : ℕ, ∑ m : Fin r, gevreyEig d α β p j * ‖(v m).toℓ2 (e j)‖ ^ 2) =
            ∑' j : ℕ, gevreyEig d α β p j * a j :=
          tsum_congr fun j ↦ by simp only [a, Finset.mul_sum]
        rw [hrew, ← hsum_eig.tsum_sub hsum_wa]
        exact tsum_congr fun j ↦ by ring
      have hky := kyFan_tail_le (gevreyEig_antitone d hβ.le) (gevreyEig_nonneg d hβ.le) hsum_eig
        ha_nn ha_le ha_sum ha_tot
      have hsq_M : (∑' j : ℕ, gevreyEig d α β p (n + j)) ≤ M ^ 2 :=
        hky.trans (hint_eq.symm.trans_le hint_le)
      rw [← hM_eq]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [spectralAvgErr_def]
      exact (Real.sqrt_le_iff).mpr ⟨hM_nn, hsq_M⟩
  rw [minWorstCaseLInfError_def, hinf_eq, spectralAvgErr_def,
    ENNReal.toReal_ofReal (Real.sqrt_nonneg _)]


end Papers.arxiv_2412_14791
