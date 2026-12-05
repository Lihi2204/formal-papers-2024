/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stephen Deterding, "Approximate Taylor
   theorem for analytic Lipschitz functions", arXiv:2408.02522,
   https://arxiv.org/abs/2408.02522, DOI: https://doi.org/10.1007/s00365-026-09752-9. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Holder.DeLeeuw
public import PaperLib.Analysis.Holder.Extension
public import Papers.arxiv_2408_02522.AreaDensity
public import Papers.arxiv_2408_02522.AnalyticLittleHolder
public import Papers.arxiv_2408_02522.PointDerivation

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import TauCeti.Analysis.SpecialFunctions.Pow.NNReal
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.Topology.MetricSpace.Holder

/-!
# Formalization-Note Counterexamples for `arXiv:2408.02522`

Genuine-carrier counterexamples demonstrating that the missing hypotheses identified in
`Papers/arxiv_2408_02522/README.md` (`## Formalization Notes`) are necessary under all standing
assumptions of `main.tex`:

1. `erratum_deLeeuw_boundary_support` (`main.tex:178`): on `U = Metric.ball (0 : ℂ) 1` and
   `α = 1 / 2`, `L f = f 0 - f (3 / 4)` defines a continuous complex-linear functional
   on `TauCeti.HolderSpace.littleHolder (1 / 2) U ℂ` annihilating constants (`L 1 = 0`) that
   cannot be represented by any complex measure supported on `frontier U ×ˢ frontier U`, because
   the Lipschitz bump `z ↦ max (1 / 2 - ‖z‖) 0` vanishes identically on `frontier U = sphere 0 1`
   while `L φ = 1 / 2`.
2. `erratum_diffQuot_boundary_pole` (`main.tex:207`): on `U = Metric.ball (0 : ℂ) 1`, `α = 1 / 2`,
   and `y = 1 ∈ frontier U`, the lacunary series `f(z) = ∑' n, 5⁻ⁿ * z^(16ⁿ)` lies in
   `AnalyticLittleHolder U (1 / 2)`, yet `(f z - f.evalClosure 1) / (z - 1)` is unbounded near `1`
   along the real axis and therefore cannot lie in `AnalyticLittleHolder U (1 / 2)`.
3. `erratum_infinite_measure_sublevel` (`main.tex:233, 291`): for the infinite product Lebesgue
   measure `volume.prod volume` on `ℂ × ℂ`, the singular-kernel integral is `⊤` for every `y ≠ x`,
   so the `< δ` sublevel set is contained in `{x}` and fails full area density at `x`.
4. `erratum_dirac_diagonal_sublevel` and `erratum_dirac_axis_sublevel₁` (`main.tex:233, 291, 344`):
   for `μ = Measure.dirac (x, x)` with `b + c = a` (Sets 2–4) and for `μ = Measure.dirac (x, w)`
   with `w ≠ x` (Set 1), the `< δ` sublevel set (`0 < δ ≤ 1`) is contained in `{x}`, which has
   area density `0` at `x`.
5. `erratum_union_ne_inter` (`main.tex:346, 366, 467, 510, 526`): for the finite measure
   `μ = Measure.dirac ((1 : ℂ), (0 : ℂ))` (vanishing on both `Set.diagonal ℂ` and
   `{0} ×ˢ Set.univ`), `1 / 4 ∈ exceptionalSetUnion μ 0 1 (1 / 2) (1 / 4)` (via Set 5), whereas
   `1 / 4 ∉ exceptionalSublevel₁ μ 0 (1 / 4)`, showing that membership in the union does not
   yield the simultaneous bounds used in the proofs of Theorem 7 and Theorem 8.
6. `erratum_taylorRemainder_eq_vs_le` (`main.tex:466`): `taylorRemainder ... 1 = 0` while `1 ≠ 0`
   and `taylorRemainder ... (subPow ... 2) = subPow ... 2 ≠ 0`, so no constant `C` satisfies
   `‖taylorRemainder ... f‖ = C * ‖f‖` for all `f`.

## Main declarations

* `erratum_deLeeuw_boundary_support`
* `erratum_diffQuot_boundary_pole`
* `erratum_infinite_measure_sublevel`
* `erratum_dirac_diagonal_sublevel`
* `erratum_dirac_axis_sublevel₁`
* `erratum_union_ne_inter`
* `erratum_taylorRemainder_eq_vs_le`

## Source correspondence

* `main.tex` (lines 178, 207, 233–367, 466–526).

## Formalization notes

Each declaration formalizes a verified discrepancy documented in
`Papers/arxiv_2408_02522/README.md` (`## Formalization Notes`).
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2408_02522

/-! ### 1. de Leeuw boundary-support discrepancy (`main.tex:178`) -/

section BoundarySupport

private lemma norm_abs_sub_abs_le (z w : ℂ) : ‖((‖z‖ : ℝ) : ℂ) - ((‖w‖ : ℝ) : ℂ)‖ ≤ ‖z - w‖ := by
  rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  exact abs_norm_sub_norm_le z w

/-- **Counterexample (`main.tex:178`):** on the nonempty bounded open unit disc `U = ball 0 1`
and `α = 1 / 2`, the functional `L f = f 0 - f (3 / 4)` defines a continuous `ℂ`-linear functional
on `TauCeti.HolderSpace.littleHolder (1 / 2) U ℂ` annihilating constants (`L 1 = 0`), for which
there exists `φ ∈ littleHolder (1 / 2) U ℂ` whose dense extension vanishes identically on
`frontier U` while `L φ = 1 / 2 ≠ 0`. Consequently, no `μ : ComplexMeasure (ℂ × ℂ)` supported on
`frontier U ×ˢ frontier U` can represent `L` via `diffQuotKernel (1 / 2)`. -/
theorem erratum_deLeeuw_boundary_support :
    let U : Set ℂ := Metric.ball (0 : ℂ) 1
    U.Nonempty ∧ Bornology.IsBounded U ∧ IsOpen U ∧
      ∃ (L : TauCeti.HolderSpace.littleHolder (1 / 2 : ℝ≥0) U ℂ →L[ℝ] ℂ)
        (φ : TauCeti.HolderSpace.littleHolder (1 / 2 : ℝ≥0) U ℂ),
        (∀ (c : ℂ) (f : TauCeti.HolderSpace.littleHolder (1 / 2 : ℝ≥0) U ℂ),
          L ⟨TauCeti.HolderSpace.const c * f.1,
            HolderSpace.const_mul_mem_littleHolder c f.2⟩ = c * L f) ∧
        (∀ c : ℂ, L ⟨TauCeti.HolderSpace.const c,
          TauCeti.HolderSpace.mem_littleHolder_iff.2
            (by simpa [funext (TauCeti.HolderSpace.const_apply c)] using
              TauCeti.memLittleHolder_const c)⟩ = 0) ∧
        (∀ {z : ℂ} (hz : z ∈ frontier U),
          HolderSpace.denseExtend (by norm_num : (0 : ℝ≥0) < 1 / 2) U φ.1
            ⟨z, frontier_subset_closure hz⟩ = 0) ∧
        L φ ≠ 0 ∧
        ∀ μ : ComplexMeasure (ℂ × ℂ),
          μ.variation (frontier U ×ˢ frontier U)ᶜ = 0 →
            L φ ≠ ∫ᵛ p, HolderSpace.diffQuotKernel (1 / 2)
              (fun z : ℂ ↦ @dite ℂ (z ∈ closure U) (Classical.propDecidable _)
                (fun hz ↦ HolderSpace.denseExtend
                  (by norm_num : (0 : ℝ≥0) < 1 / 2) U φ.1 ⟨z, hz⟩)
                (fun _ ↦ 0)) p ∂[ContinuousLinearMap.mul ℝ ℂ; μ] := by
  intro U
  have hUne : U.Nonempty := ⟨0, mem_ball_self one_pos⟩
  have hUbd : Bornology.IsBounded U := isBounded_ball
  have hUop : IsOpen U := isOpen_ball
  have h34 : (3 / 4 : ℂ) ∈ U := by
    rw [mem_ball_zero_iff, norm_div, Complex.norm_ofNat, Complex.norm_ofNat]
    norm_num
  let L : TauCeti.HolderSpace.littleHolder (1 / 2 : ℝ≥0) U ℂ →L[ℝ] ℂ :=
    LinearMap.mkContinuous
      { toFun f := f.1 ⟨0, mem_ball_self one_pos⟩ - f.1 ⟨(3 / 4 : ℂ), h34⟩
        map_add' f g := by
          rw [Submodule.coe_add, TauCeti.HolderSpace.add_apply, TauCeti.HolderSpace.add_apply]
          ring
        map_smul' r f := by
          rw [RingHom.id_apply, SetLike.val_smul, TauCeti.HolderSpace.smul_apply,
            TauCeti.HolderSpace.smul_apply, smul_sub] }
      2 fun f ↦ by
        calc ‖f.1 ⟨0, mem_ball_self one_pos⟩ - f.1 ⟨(3 / 4 : ℂ), h34⟩‖
            ≤ ‖f.1 ⟨0, mem_ball_self one_pos⟩‖ + ‖f.1 ⟨(3 / 4 : ℂ), h34⟩‖ := norm_sub_le _ _
          _ ≤ ‖f.1‖ + ‖f.1‖ := add_le_add (f.1.norm_apply_le _) (f.1.norm_apply_le _)
          _ = 2 * ‖f‖ := by ring_nf; rfl
  let bumpFun : ℂ → ℂ := fun z ↦ ((max (1 / 2 - ‖z‖) 0 : ℝ) : ℂ)
  have hbump_bd : ∀ z : ℂ, ‖bumpFun z‖ ≤ 1 / 2 := fun z ↦ by
    dsimp only [bumpFun]
    rw [Complex.norm_real, Real.norm_of_nonneg (le_max_right _ _)]
    exact max_le (by linarith [norm_nonneg z]) (by positivity)
  have hbump_lip : LipschitzWith 1 bumpFun := LipschitzWith.of_dist_le_mul fun z w ↦ by
    rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
    dsimp only [bumpFun]
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    have hmax : |max (1 / 2 - ‖z‖) 0 - max (1 / 2 - ‖w‖) 0| ≤
        |(1 / 2 - ‖z‖) - (1 / 2 - ‖w‖)| := by
      rcases le_total (1 / 2 - ‖z‖) 0 with hz | hz <;>
        rcases le_total (1 / 2 - ‖w‖) 0 with hw | hw
      · rw [max_eq_right hz, max_eq_right hw, sub_self, abs_zero]
        exact abs_nonneg _
      · rw [max_eq_right hz, max_eq_left hw, zero_sub, abs_neg, abs_of_nonneg hw]
        rw [abs_of_nonpos (by linarith), neg_sub]
        linarith
      · rw [max_eq_left hz, max_eq_right hw, sub_zero, abs_of_nonneg hz]
        rw [abs_of_nonneg (by linarith)]
        linarith
      · rw [max_eq_left hz, max_eq_left hw]
    refine hmax.trans ?_
    rw [show (1 / 2 - ‖z‖) - (1 / 2 - ‖w‖) = ‖w‖ - ‖z‖ by ring, abs_sub_comm]
    exact abs_norm_sub_norm_le z w
  have hbumpU_lip : LipschitzWith 1 (fun z : U ↦ bumpFun z.1) :=
    LipschitzWith.of_dist_le_mul fun z w ↦ hbump_lip.dist_le_mul z.1 w.1
  have hbumpU_hol : HolderWith (1 + 2 * (1 / 2 : ℝ≥0)) (1 / 2) (fun z : U ↦ bumpFun z.1) := by
    have h := (hbumpU_lip.lipschitzOnWith (s := Set.univ)).holderOnWith_of_norm_le
      (M := (1 / 2 : ℝ≥0)) (α := (1 / 2 : ℝ≥0)) (fun z _ ↦ hbump_bd z.1) (by norm_num)
    simpa using holderOnWith_univ.1 h
  have hbumpU_cont : Continuous (fun z : U ↦ bumpFun z.1) :=
    hbumpU_lip.continuous
  let φH : TauCeti.HolderSpace (1 / 2 : ℝ≥0) U ℂ :=
    TauCeti.HolderSpace.ofBoundedContinuousFunction
      (.ofNormedAddCommGroup (fun z : U ↦ bumpFun z.1) hbumpU_cont (1 / 2)
        fun z ↦ hbump_bd z.1)
      (by simpa [BoundedContinuousFunction.coe_ofNormedAddCommGroup] using hbumpU_hol.memHolder)
  have hφ_mem : φH ∈ TauCeti.HolderSpace.littleHolder (1 / 2 : ℝ≥0) U ℂ := by
    rw [TauCeti.HolderSpace.mem_littleHolder_iff]
    have hcoe : (φH : U → ℂ) = fun z : U ↦ bumpFun z.1 := funext fun z ↦ by simp [φH]
    rw [hcoe]
    exact hbumpU_lip.memLittleHolder (by norm_num)
  let φ : TauCeti.HolderSpace.littleHolder (1 / 2 : ℝ≥0) U ℂ := ⟨φH, hφ_mem⟩
  have hcl_lip : LipschitzWith 1 (fun z : closure U ↦ bumpFun z.1) :=
    LipschitzWith.of_dist_le_mul fun z w ↦ hbump_lip.dist_le_mul z.1 w.1
  have hcl_hol : HolderWith (1 + 2 * (1 / 2 : ℝ≥0)) (1 / 2) (fun z : closure U ↦ bumpFun z.1) := by
    have h := (hcl_lip.lipschitzOnWith (s := Set.univ)).holderOnWith_of_norm_le
      (M := (1 / 2 : ℝ≥0)) (α := (1 / 2 : ℝ≥0)) (fun z _ ↦ hbump_bd z.1) (by norm_num)
    simpa using holderOnWith_univ.1 h
  let φcl : TauCeti.HolderSpace (1 / 2 : ℝ≥0) (closure U) ℂ :=
    TauCeti.HolderSpace.ofBoundedContinuousFunction
      (.ofNormedAddCommGroup (fun z : closure U ↦ bumpFun z.1) hcl_lip.continuous (1 / 2)
        fun z ↦ hbump_bd z.1)
      (by simpa [BoundedContinuousFunction.coe_ofNormedAddCommGroup] using hcl_hol.memHolder)
  have hφ_ext : ∀ {z : ℂ} (hz : z ∈ closure U),
      HolderSpace.denseExtend (by norm_num : (0 : ℝ≥0) < 1 / 2) U φ.1 ⟨z, hz⟩ =
        bumpFun z := by
    intro z hz
    have hcongr : ∀ {w : ℂ} (hw : w ∈ U),
        φcl ⟨w, subset_closure hw⟩ = φ.1 ⟨w, hw⟩ := fun {w} hw ↦ by
      simp [φcl, φ, φH]
    rw [HolderSpace.denseExtend_eq_of_eqOn (by norm_num) U φ.1 hcongr]
    simp [φcl]
  have hL_lin : ∀ (c : ℂ) (f : TauCeti.HolderSpace.littleHolder (1 / 2 : ℝ≥0) U ℂ),
      L ⟨TauCeti.HolderSpace.const c * f.1,
        HolderSpace.const_mul_mem_littleHolder c f.2⟩ = c * L f := fun c f ↦ by
    change (TauCeti.HolderSpace.const (α := (1 / 2 : ℝ≥0)) (X := U) c * f.1)
        ⟨0, mem_ball_self one_pos⟩ -
      (TauCeti.HolderSpace.const (α := (1 / 2 : ℝ≥0)) (X := U) c * f.1)
        ⟨(3 / 4 : ℂ), h34⟩ =
      c * (f.1 ⟨0, mem_ball_self one_pos⟩ - f.1 ⟨(3 / 4 : ℂ), h34⟩)
    simp only [TauCeti.HolderSpace.mul_apply, TauCeti.HolderSpace.const_apply]
    ring
  have hL_const : ∀ c : ℂ, L ⟨TauCeti.HolderSpace.const c,
      TauCeti.HolderSpace.mem_littleHolder_iff.2
        (by simpa [funext (TauCeti.HolderSpace.const_apply c)] using
          TauCeti.memLittleHolder_const c)⟩ = 0 := fun c ↦ by
    change TauCeti.HolderSpace.const (α := (1 / 2 : ℝ≥0)) (X := U) c ⟨0, mem_ball_self one_pos⟩ -
      TauCeti.HolderSpace.const (α := (1 / 2 : ℝ≥0)) (X := U) c ⟨(3 / 4 : ℂ), h34⟩ = 0
    simp
  have hfront : ∀ {z : ℂ} (hz : z ∈ frontier U),
      HolderSpace.denseExtend (by norm_num : (0 : ℝ≥0) < 1 / 2) U φ.1
        ⟨z, frontier_subset_closure hz⟩ = 0 := by
    intro z hz
    rw [hφ_ext (frontier_subset_closure hz)]
    have hz_sph : ‖z‖ = 1 := by
      have hz' : z ∈ sphere (0 : ℂ) 1 := by
        simpa [U, frontier_ball (0 : ℂ) one_ne_zero] using hz
      simpa [mem_sphere_iff_norm, sub_zero] using hz'
    dsimp only [bumpFun]
    rw [hz_sph]
    norm_num
  have hbump0 : bumpFun 0 = (1 / 2 : ℂ) := by
    dsimp only [bumpFun]
    rw [norm_zero, sub_zero, max_eq_left (by norm_num)]
    norm_num
  have hbump34 : bumpFun (3 / 4) = 0 := by
    dsimp only [bumpFun]
    have hnorm : ‖(3 / 4 : ℂ)‖ = 3 / 4 := by
      rw [norm_div, Complex.norm_ofNat, Complex.norm_ofNat]
    rw [hnorm, max_eq_right (by norm_num)]
    norm_num
  have hLφ : L φ = (1 / 2 : ℂ) := by
    change φH ⟨0, mem_ball_self one_pos⟩ - φH ⟨(3 / 4 : ℂ), h34⟩ = (1 / 2 : ℂ)
    simp [φH, hbump0, hbump34]
  have hLφ_ne : L φ ≠ 0 := by
    rw [hLφ]
    norm_num
  refine ⟨hUne, hUbd, hUop, L, φ, hL_lin, hL_const, hfront, hLφ_ne, fun μ hsupp heq ↦ ?_⟩
  let gExt : ℂ → ℂ := fun z ↦ @dite ℂ (z ∈ closure U) (Classical.propDecidable _)
    (fun hz ↦ HolderSpace.denseExtend (by norm_num : (0 : ℝ≥0) < 1 / 2) U φ.1 ⟨z, hz⟩)
    (fun _ ↦ 0)
  have hae : HolderSpace.diffQuotKernel (1 / 2) gExt =ᵐ[μ.variation] 0 := by
    filter_upwards [compl_mem_ae_iff.2 hsupp] with p hp
    simp only [compl_compl, Set.mem_prod] at hp
    by_cases h12 : p.1 = p.2
    · have hp' : p = (p.1, p.1) := Prod.ext rfl h12.symm
      rw [hp', HolderSpace.diffQuotKernel_self, Pi.zero_apply]
    · have hp_mk : p = (p.1, p.2) := Prod.ext rfl rfl
      have hg1 : gExt p.1 = 0 := by
        dsimp only [gExt]
        rw [dite_eq_left (frontier_subset_closure hp.1), hfront hp.1]
      have hg2 : gExt p.2 = 0 := by
        dsimp only [gExt]
        rw [dite_eq_left (frontier_subset_closure hp.2), hfront hp.2]
      rw [hp_mk, HolderSpace.diffQuotKernel_of_ne h12, hg1, hg2, sub_zero, zero_div,
        Pi.zero_apply]
  have hint0 :
      (∫ᵛ p, HolderSpace.diffQuotKernel (1 / 2) gExt p
        ∂[ContinuousLinearMap.mul ℝ ℂ; μ]) = 0 :=
    VectorMeasure.integral_eq_zero_of_ae hae
  exact hLφ_ne (heq.trans hint0)

end BoundarySupport

/-! ### 2. Boundary difference-quotient pole counterexample (`main.tex:207`) -/

section BoundaryPole

private lemma norm_pow_sub_pow_le {z w : ℂ} (hz : ‖z‖ ≤ 1) (hw : ‖w‖ ≤ 1) (m : ℕ) :
    ‖z ^ m - w ^ m‖ ≤ (m : ℝ) * ‖z - w‖ := by
  induction m with
  | zero => simp
  | succ k ih =>
    have hid : z ^ (k + 1) - w ^ (k + 1) = z * (z ^ k - w ^ k) + (z - w) * w ^ k := by ring
    rw [hid]
    calc ‖z * (z ^ k - w ^ k) + (z - w) * w ^ k‖
        ≤ ‖z‖ * ‖z ^ k - w ^ k‖ + ‖z - w‖ * ‖w‖ ^ k := by
          refine (norm_add_le _ _).trans ?_
          rw [norm_mul, norm_mul, norm_pow]
      _ ≤ 1 * ((k : ℝ) * ‖z - w‖) + ‖z - w‖ * 1 ^ k := by
          gcongr
      _ = ((k + 1 : ℕ) : ℝ) * ‖z - w‖ := by
          push_cast; rw [one_pow]; ring

private lemma subPow_unitBall_norm_le (n : ℕ) :
    ‖AnalyticLittleHolder.subPow (isBounded_ball (x := (0 : ℂ)) (r := 1))
        (1 / 2) (by norm_num) 0 (16 ^ n)‖ ≤
      3 * (4 : ℝ) ^ n := by
  let U : Set ℂ := Metric.ball (0 : ℂ) 1
  let m : ℕ := 16 ^ n
  let g := AnalyticLittleHolder.subPow (isBounded_ball (x := (0 : ℂ)) (r := 1))
    (1 / 2) (by norm_num) 0 m
  have hg_app : ∀ z : U, g z = z.1 ^ m := fun z ↦ by
    simp [g, AnalyticLittleHolder.subPow_apply]
  let _ : Nonempty U := ⟨⟨0, mem_ball_self one_pos⟩⟩
  have hsup : ⨆ z : U, ‖g z‖ ≤ 1 := by
    refine ciSup_le fun z ↦ ?_
    have hz1 : ‖z.1‖ ≤ 1 := by
      have hz := z.2
      rw [Metric.mem_ball, dist_zero_right] at hz
      exact hz.le
    rw [hg_app z, norm_pow]
    exact pow_le_one₀ (norm_nonneg _) hz1
  let C : ℝ≥0 := ⟨Real.sqrt (2 * (m : ℝ)), Real.sqrt_nonneg _⟩
  have hhol : HolderWith C (1 / 2 : ℝ≥0) (g : U → ℂ) := by
    intro z w
    have hz1 : ‖z.1‖ ≤ 1 := (mem_ball_zero_iff.1 z.2).le
    have hw1 : ‖w.1‖ ≤ 1 := (mem_ball_zero_iff.1 w.2).le
    have hdiff2 : ‖g z - g w‖ ≤ 2 := by
      rw [hg_app z, hg_app w]
      calc ‖z.1 ^ m - w.1 ^ m‖ ≤ ‖z.1‖ ^ m + ‖w.1‖ ^ m := by
            simpa [norm_pow] using norm_sub_le (z.1 ^ m) (w.1 ^ m)
        _ ≤ 1 ^ m + 1 ^ m := by
            simpa only [one_pow] using
              add_le_add (pow_le_one₀ (norm_nonneg _) hz1) (pow_le_one₀ (norm_nonneg _) hw1)
        _ = 2 := by norm_num
    have hdiffm : ‖g z - g w‖ ≤ (m : ℝ) * dist z w := by
      rw [hg_app z, hg_app w, Subtype.dist_eq, dist_eq_norm]
      exact norm_pow_sub_pow_le hz1 hw1 m
    have hsq : dist (g z) (g w) ^ 2 ≤ (2 * (m : ℝ)) * dist z w := by
      rw [dist_eq_norm, sq]
      calc ‖g z - g w‖ * ‖g z - g w‖
          ≤ 2 * ((m : ℝ) * dist z w) :=
            mul_le_mul hdiff2 hdiffm (norm_nonneg _) (by positivity)
        _ = (2 * (m : ℝ)) * dist z w := by ring
    have hsqrt : dist (g z) (g w) ≤ Real.sqrt (2 * (m : ℝ)) * Real.sqrt (dist z w) := by
      calc dist (g z) (g w) = Real.sqrt (dist (g z) (g w) ^ 2) :=
            (Real.sqrt_sq dist_nonneg).symm
        _ ≤ Real.sqrt ((2 * (m : ℝ)) * dist z w) := Real.sqrt_le_sqrt hsq
        _ = Real.sqrt (2 * (m : ℝ)) * Real.sqrt (dist z w) :=
            Real.sqrt_mul (by positivity) _
    rw [edist_dist, edist_dist, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat,
      ENNReal.ofReal_rpow_of_nonneg dist_nonneg (by norm_num),
      ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul C.coe_nonneg]
    refine ENNReal.ofReal_le_ofReal ?_
    change dist (g z) (g w) ≤ Real.sqrt (2 * (m : ℝ)) * dist z w ^ (1 / 2 : ℝ)
    rw [← Real.sqrt_eq_rpow]
    exact hsqrt
  have hsem : (_root_.nnHolderNorm (1 / 2) (g : U → ℂ) : ℝ) ≤ (C : ℝ) :=
    hhol.nnholderNorm_le
  have hC_le : (C : ℝ) ≤ 2 * (4 : ℝ) ^ n := by
    change Real.sqrt (2 * (m : ℝ)) ≤ 2 * (4 : ℝ) ^ n
    have hm_eq : (m : ℝ) = ((4 : ℝ) ^ n) ^ 2 := by
      dsimp only [m]
      push_cast
      rw [show (16 : ℝ) = (4 : ℝ) ^ 2 by norm_num, ← pow_mul, ← pow_mul, mul_comm 2 n]
    rw [hm_eq, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
    have hsqrt2 : Real.sqrt 2 ≤ 2 := by
      calc Real.sqrt 2 ≤ Real.sqrt 4 := Real.sqrt_le_sqrt (by norm_num)
        _ = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    exact mul_le_mul_of_nonneg_right hsqrt2 (by positivity)
  rw [g.norm_eq_seminorm_add_iSup]
  calc (_root_.nnHolderNorm (1 / 2) (g : U → ℂ) : ℝ) + ⨆ z : U, ‖g z‖
      ≤ 2 * (4 : ℝ) ^ n + 1 := add_le_add (hsem.trans hC_le) hsup
    _ ≤ 3 * (4 : ℝ) ^ n := by
      have h4n : (1 : ℝ) ≤ (4 : ℝ) ^ n := one_le_pow₀ (by norm_num)
      linarith

/-- **Counterexample (`main.tex:207`):** on the nonempty bounded open unit disc `U = ball 0 1`,
`α = 1 / 2`, and boundary point `y = 1 ∈ frontier U`, the lacunary analytic function
`f(z) = ∑' n, 5⁻ⁿ z^(16ⁿ)` belongs to `AnalyticLittleHolder U (1 / 2)`, yet the boundary
difference quotient `(f z - f.evalClosure 1) / (z - 1)` is unbounded on `U` and therefore does
not belong to `AnalyticLittleHolder U (1 / 2)`. -/
theorem erratum_diffQuot_boundary_pole :
    let U : Set ℂ := Metric.ball (0 : ℂ) 1
    U.Nonempty ∧ Bornology.IsBounded U ∧ IsOpen U ∧ (1 : ℂ) ∈ frontier U ∧
      ∃ f : AnalyticLittleHolder U (1 / 2 : ℝ≥0),
        (∀ M : ℝ, ∃ z : U,
          M < ‖(f z - f.evalClosure (by norm_num : (0 : ℝ≥0) < 1 / 2) 1) / (z.1 - 1)‖) ∧
        ¬ ∃ g : AnalyticLittleHolder U (1 / 2 : ℝ≥0),
          ∀ z : U, g z = (f z - f.evalClosure (by norm_num : (0 : ℝ≥0) < 1 / 2) 1) /
            (z.1 - 1) := by
  intro U
  have hUne : U.Nonempty := ⟨0, mem_ball_self one_pos⟩
  have hUbd : Bornology.IsBounded U := isBounded_ball
  have hUop : IsOpen U := isOpen_ball
  have hy_fr : (1 : ℂ) ∈ frontier U := by
    rw [frontier_ball (0 : ℂ) one_ne_zero, mem_sphere_iff_norm, sub_zero, norm_one]
  let : CompleteSpace (AnalyticLittleHolder U (1 / 2 : ℝ≥0)) :=
    AnalyticLittleHolder.completeSpace_of_isOpen hUop
  let u : ℕ → AnalyticLittleHolder U (1 / 2 : ℝ≥0) := fun n ↦
    ((5⁻¹ : ℂ) ^ n) • AnalyticLittleHolder.subPow hUbd (1 / 2) (by norm_num) 0 (16 ^ n)
  have hu_bound : ∀ n : ℕ, ‖u n‖ ≤ 3 * (4 / 5 : ℝ) ^ n := fun n ↦ by
    dsimp only [u]
    rw [norm_smul, norm_pow, norm_inv, Complex.norm_ofNat]
    calc (5 : ℝ)⁻¹ ^ n *
          ‖AnalyticLittleHolder.subPow hUbd (1 / 2) (by norm_num) 0 (16 ^ n)‖
        ≤ (5 : ℝ)⁻¹ ^ n * (3 * (4 : ℝ) ^ n) :=
          mul_le_mul_of_nonneg_left (subPow_unitBall_norm_le n) (by positivity)
      _ = 3 * (4 / 5 : ℝ) ^ n := by
          rw [div_eq_mul_inv, mul_pow]; ring
  have hgeom : Summable (fun n : ℕ ↦ 3 * (4 / 5 : ℝ) ^ n) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left 3
  have hu_summ : Summable u := Summable.of_norm_bounded hgeom hu_bound
  let f : AnalyticLittleHolder U (1 / 2 : ℝ≥0) := ∑' n : ℕ, u n
  let ev (z : ℂ) (_hz : z ∈ closure U) :
      AnalyticLittleHolder U (1 / 2 : ℝ≥0) →L[ℝ] ℂ :=
    LinearMap.mkContinuous
      { toFun g := g.evalClosure (by norm_num) z
        map_add' g h := AnalyticLittleHolder.evalClosure_add g h (by norm_num) z
        map_smul' r g := by
          have hr : r • g = (r : ℂ) • g := rfl
          rw [RingHom.id_apply, hr, AnalyticLittleHolder.evalClosure_smul]
          simp [Complex.real_smul] }
      1 fun g ↦ by
        rw [one_mul]
        exact g.norm_evalClosure_le_norm (by norm_num) z
  have hf_eval : ∀ {z : ℂ} (hz : z ∈ closure U),
      f.evalClosure (by norm_num : (0 : ℝ≥0) < 1 / 2) z =
        ∑' n : ℕ, (5⁻¹ : ℂ) ^ n * z ^ (16 ^ n) := fun {z} hz ↦ by
    change ev z hz (∑' n : ℕ, u n) = _
    rw [(ev z hz).map_tsum hu_summ]
    refine tsum_congr fun n ↦ ?_
    change (u n).evalClosure (by norm_num) z = _
    dsimp only [u]
    rw [AnalyticLittleHolder.evalClosure_smul,
      AnalyticLittleHolder.subPow_evalClosure hUbd _ _ 0 (16 ^ n) hz, sub_zero]
  have hf_unbd : ∀ M : ℝ, ∃ z : U,
      M < ‖(f z - f.evalClosure (by norm_num : (0 : ℝ≥0) < 1 / 2) 1) / (z.1 - 1)‖ := by
    intro M
    have hdiv_top : Tendsto (fun N : ℕ ↦ (1 / 2 : ℝ) * (16 / 5 : ℝ) ^ N) atTop atTop :=
      (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 16 / 5)).const_mul_atTop
        (by norm_num : (0 : ℝ) < 1 / 2)
    obtain ⟨N₀, hN₀⟩ := (tendsto_atTop.1 hdiv_top (M + 1)).exists_forall_of_atTop
    let N : ℕ := max N₀ 1
    have hN1 : 1 ≤ N := le_max_right N₀ 1
    have hMN : M < (1 / 2 : ℝ) * (16 / 5 : ℝ) ^ N := by
      linarith [hN₀ N (le_max_left N₀ 1)]
    let δ : ℝ := (16⁻¹ : ℝ) ^ N
    have hδ_pos : 0 < δ := by positivity
    have hδ_le_half : δ ≤ 1 / 2 := by
      dsimp only [δ]
      calc (16⁻¹ : ℝ) ^ N ≤ (16⁻¹ : ℝ) ^ 1 := pow_le_pow_of_le_one (by positivity)
            (by norm_num) hN1
        _ ≤ 1 / 2 := by norm_num
    let xR : ℝ := 1 - δ
    have hxR_pos : 0 < xR := by dsimp only [xR]; linarith
    have hxR_lt1 : xR < 1 := by dsimp only [xR]; linarith
    have hxU : (xR : ℂ) ∈ U := by
      rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg hxR_pos.le]
      exact hxR_lt1
    have hsum1 : Summable (fun n : ℕ ↦ (5⁻¹ : ℝ) ^ n * (1 - xR ^ (16 ^ n))) := by
      refine Summable.of_nonneg_of_le (fun n ↦ ?_) (fun n ↦ ?_)
        (summable_geometric_of_lt_one (by norm_num) (by norm_num) :
          Summable (fun n : ℕ ↦ (5⁻¹ : ℝ) ^ n))
      · exact mul_nonneg (by positivity) (sub_nonneg.2 (pow_le_one₀ hxR_pos.le hxR_lt1.le))
      · have hle1 : 1 - xR ^ (16 ^ n) ≤ 1 := sub_le_self _ (pow_nonneg hxR_pos.le _)
        exact mul_le_of_le_one_right (by positivity) hle1
    have hdiff_eq :
        f.evalClosure (by norm_num) 1 - f ⟨(xR : ℂ), hxU⟩ =
          ((∑' n : ℕ, (5⁻¹ : ℝ) ^ n * (1 - xR ^ (16 ^ n)) : ℝ) : ℂ) := by
      rw [← f.evalClosure_of_mem_U (by norm_num) hxU,
        hf_eval (frontier_subset_closure hy_fr), hf_eval (subset_closure hxU)]
      have hsumm_c1 : Summable (fun n : ℕ ↦ (5⁻¹ : ℂ) ^ n * (1 : ℂ) ^ (16 ^ n)) := by
        simpa using (summable_geometric_of_norm_lt_one (by norm_num : ‖(5⁻¹ : ℂ)‖ < 1))
      have hsumm_cx : Summable (fun n : ℕ ↦ (5⁻¹ : ℂ) ^ n * (xR : ℂ) ^ (16 ^ n)) := by
        refine Summable.of_norm_bounded
          (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 5⁻¹) (by norm_num : (5⁻¹ : ℝ) < 1))
          fun n ↦ ?_
        rw [norm_mul, norm_pow, norm_pow, norm_inv, Complex.norm_ofNat, Complex.norm_real,
          Real.norm_of_nonneg hxR_pos.le]
        exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ hxR_pos.le hxR_lt1.le)
      rw [← hsumm_c1.tsum_sub hsumm_cx, Complex.ofReal_tsum]
      refine tsum_congr fun n ↦ ?_
      push_cast
      ring
    have hbern : xR ^ (16 ^ N) ≤ 1 / 2 := by
      let m : ℕ := 16 ^ N
      have hm2 : 2 ≤ m := by
        dsimp only [m]
        calc 2 ≤ 16 ^ 1 := by norm_num
          _ ≤ 16 ^ N := Nat.pow_le_pow_right (by norm_num) hN1
      have hm_pos : (0 : ℝ) < (m : ℝ) - 1 := by
        have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
        linarith
      have hxR_inv : xR = (1 + ((m : ℝ) - 1)⁻¹)⁻¹ := by
        have hm0 : (m : ℝ) ≠ 0 := by positivity
        have hδm : δ = (m : ℝ)⁻¹ := by
          dsimp only [δ, m]
          push_cast
          rw [inv_pow]
        dsimp only [xR]
        rw [hδm]
        field_simp
        ring
      have h1add : (2 : ℝ) ≤ (1 + ((m : ℝ) - 1)⁻¹) ^ m := by
        have hm1_nn : (0 : ℝ) ≤ ((m : ℝ) - 1)⁻¹ := by positivity
        have hge := one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ ((m : ℝ) - 1)⁻¹) m
        have hmul_ge : (1 : ℝ) ≤ (m : ℝ) * ((m : ℝ) - 1)⁻¹ := by
          rw [← div_eq_mul_inv, le_div_iff₀ hm_pos]
          linarith
        linarith
      rw [hxR_inv, inv_pow]
      exact (inv_anti₀ (by norm_num) h1add).trans (by norm_num)
    have hN_term : (1 / 2 : ℝ) * (5⁻¹ : ℝ) ^ N ≤
        ∑' n : ℕ, (5⁻¹ : ℝ) ^ n * (1 - xR ^ (16 ^ n)) := by
      have hle_tsum := hsum1.le_tsum N fun n _ ↦
        mul_nonneg (by positivity) (sub_nonneg.2 (pow_le_one₀ hxR_pos.le hxR_lt1.le))
      have hN_le : (1 / 2 : ℝ) * (5⁻¹ : ℝ) ^ N ≤ (5⁻¹ : ℝ) ^ N * (1 - xR ^ (16 ^ N)) := by
        nlinarith [show (0 : ℝ) ≤ (5⁻¹ : ℝ) ^ N by positivity]
      exact hN_le.trans hle_tsum
    refine ⟨⟨(xR : ℂ), hxU⟩, ?_⟩
    have hnorm_diff : (1 / 2 : ℝ) * (5⁻¹ : ℝ) ^ N ≤
        ‖f ⟨(xR : ℂ), hxU⟩ - f.evalClosure (by norm_num) 1‖ := by
      rw [norm_sub_rev, hdiff_eq, Complex.norm_real,
        Real.norm_of_nonneg (tsum_nonneg fun n ↦
          mul_nonneg (by positivity) (sub_nonneg.2 (pow_le_one₀ hxR_pos.le hxR_lt1.le)))]
      exact hN_term
    have hnorm_den : ‖((xR : ℂ) - 1)‖ = δ := by
      rw [norm_sub_rev, show (1 : ℂ) - (xR : ℂ) = (δ : ℂ) by dsimp only [xR]; push_cast; ring,
        Complex.norm_real, Real.norm_of_nonneg hδ_pos.le]
    rw [norm_div, hnorm_den]
    calc M < (1 / 2 : ℝ) * (16 / 5 : ℝ) ^ N := hMN
      _ = ((1 / 2 : ℝ) * (5⁻¹ : ℝ) ^ N) / δ := by
          have h16 : (16⁻¹ : ℝ) ^ N = (16 ^ N)⁻¹ := inv_pow 16 N
          dsimp only [δ]
          rw [div_pow, inv_pow, h16]
          field_simp
      _ ≤ ‖f ⟨(xR : ℂ), hxU⟩ - f.evalClosure (by norm_num) 1‖ / δ := by gcongr
  refine ⟨hUne, hUbd, hUop, hy_fr, f, hf_unbd, ?_⟩
  rintro ⟨g, hg⟩
  obtain ⟨z, hz⟩ := hf_unbd ‖g‖
  rw [← hg z] at hz
  exact hz.not_ge (g.toHolder.norm_apply_le z)

end BoundaryPole

/-! ### 3. Measure hypotheses and union-vs-intersection counterexamples -/

section ExceptionalErrata

private lemma not_hasFullAreaDensityAt_singleton (x : ℂ) :
    ¬ HasFullAreaDensityAt ({x} : Set ℂ) x := by
  intro h
  have hlim : Tendsto (fun r : ℝ ↦ volume (ball x r ∩ {x}) / volume (ball x r))
      (𝓝[>] 0) (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r _
    have hinter : ball x r ∩ {x} ⊆ {x} := inter_subset_right
    rw [measure_mono_null hinter (measure_singleton x), ENNReal.zero_div]
  exact one_ne_zero (tendsto_nhds_unique (hasFullAreaDensityAt_iff.1 h) hlim)

/-- **Counterexample (`main.tex:233, 291`):** for the infinite Lebesgue product measure
`volume.prod volume` on `ℂ × ℂ`, `0 < b`, `0 < c`, `b + c ≤ a`, `b < 2`, `c < 2`, and `δ > 0`,
the singular-kernel integral equals `⊤` at every `y ≠ x`, so the sublevel set `< ENNReal.ofReal δ`
is contained in `{x}` and fails `HasFullAreaDensityAt` at `x`. -/
theorem erratum_infinite_measure_sublevel {a b c δ : ℝ} (hb : 0 < b) (hc : 0 < c)
    (_hbc : b + c ≤ a) (hb2 : b < 2) (hc2 : c < 2) (_hδ : 0 < δ) (x : ℂ) :
    let E := {y : ℂ |
      (∫⁻ p : ℂ × ℂ, ‖y - x‖ₑ ^ a / (‖p.2 - y‖ₑ ^ b * ‖p.1 - y‖ₑ ^ c)
        ∂(volume.prod volume)) < ENNReal.ofReal δ}
    E ⊆ {x} ∧ ¬ HasFullAreaDensityAt E x := by
  intro E
  have hsub : E ⊆ {x} := by
    intro y hy
    by_contra hyx
    have hmeas : Measurable fun p : ℂ × ℂ ↦
        ‖y - x‖ₑ ^ a / (‖p.2 - y‖ₑ ^ b * ‖p.1 - y‖ₑ ^ c) :=
      measurable_const.div
        (((Continuous.eNorm (continuous_snd.sub continuous_const)).measurable.pow_const _).mul
          ((Continuous.eNorm (continuous_fst.sub continuous_const)).measurable.pow_const _))
    have hinf_onePole : ∀ {s : ℝ}, 0 < s → s < 2 →
        (∫⁻ u : ℂ, ‖u - y‖ₑ ^ (-s) ∂volume) = ⊤ := by
      intro s hs0 hs2
      have hs_pos2 : 0 < 2 - s := sub_pos.2 hs2
      have h_unbd : ∀ K : ℝ, ENNReal.ofReal K < ∫⁻ u : ℂ, ‖u - y‖ₑ ^ (-s) ∂volume := by
        intro K
        let ω : ℝ := volume.real (ball (0 : ℂ) 1)
        have hω : 0 < ω := Metric.measureReal_ball_pos volume 0 one_pos
        have hlim : Tendsto (fun r : ℝ ↦ ω * r ^ (2 - s)) atTop atTop :=
          (tendsto_rpow_atTop hs_pos2).const_mul_atTop hω
        obtain ⟨R₀, hR₀⟩ := (tendsto_atTop.1 hlim (max K 0 + 1)).exists_forall_of_atTop
        let r : ℝ := max R₀ 1
        have hr_pos : 0 < r := by positivity
        have hπ_lt : K < ω * r ^ (2 - s) := by
          linarith [hR₀ r (le_max_left R₀ 1), le_max_left K 0]
        have hlow : ENNReal.ofReal (ω * r ^ (2 - s)) ≤
            ∫⁻ u : ℂ, ‖u - y‖ₑ ^ (-s) ∂volume := by
          have h1 : ∀ u ∈ ball y r, ENNReal.ofReal (r ^ (-s)) ≤ ‖u - y‖ₑ ^ (-s) := fun u hu ↦ by
            rw [mem_ball, dist_eq_norm] at hu
            rw [← ENNReal.ofReal_rpow_of_pos hr_pos]
            exact ENNReal.rpow_le_rpow_of_nonpos
              (by simpa [← ofReal_norm] using ENNReal.ofReal_le_ofReal hu.le) (neg_nonpos.2 hs0.le)
          have hvol : volume (ball y r) = ENNReal.ofReal (r ^ 2 * ω) := by
            have hb := volume.addHaar_real_ball_of_pos y hr_pos
            rw [Complex.finrank_real_complex] at hb
            rw [← ENNReal.ofReal_toReal (measure_ball_lt_top (μ := volume) (x := y) (r := r)).ne,
              ← measureReal_def, hb]
          calc ENNReal.ofReal (ω * r ^ (2 - s))
              = ENNReal.ofReal (r ^ (-s)) * volume (ball y r) := by
                rw [hvol, ← ENNReal.ofReal_mul (by positivity)]
                congr 1
                rw [show (2 : ℝ) - s = -s + 2 by ring, Real.rpow_add hr_pos,
                  Real.rpow_two]; ring
            _ = ∫⁻ _ in ball y r, ENNReal.ofReal (r ^ (-s)) ∂volume :=
                (setLIntegral_const _ _).symm
            _ ≤ ∫⁻ u in ball y r, ‖u - y‖ₑ ^ (-s) ∂volume :=
                setLIntegral_mono' measurableSet_ball h1
            _ ≤ ∫⁻ u : ℂ, ‖u - y‖ₑ ^ (-s) ∂volume := setLIntegral_le_lintegral _ _
        exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 hπ_lt |>.trans_le hlow
      by_contra hnt
      have hK := h_unbd ((∫⁻ u : ℂ, ‖u - y‖ₑ ^ (-s) ∂volume).toReal + 1)
      have hle : (∫⁻ u : ℂ, ‖u - y‖ₑ ^ (-s) ∂volume) <
          ENNReal.ofReal ((∫⁻ u : ℂ, ‖u - y‖ₑ ^ (-s) ∂volume).toReal + 1) := by
        nth_rw 1 [← ENNReal.ofReal_toReal hnt]
        exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 (lt_add_one _)
      exact absurd (hK.trans hle) (lt_irrefl _)
    have heq_top : (∫⁻ p : ℂ × ℂ, ‖y - x‖ₑ ^ a / (‖p.2 - y‖ₑ ^ b * ‖p.1 - y‖ₑ ^ c)
        ∂(volume.prod volume)) = ⊤ := by
      rw [lintegral_prod _ hmeas.aemeasurable]
      have hconst : (∫⁻ z : ℂ,
          (∫⁻ w : ℂ, ‖y - x‖ₑ ^ a / (‖w - y‖ₑ ^ b * ‖z - y‖ₑ ^ c) ∂volume) ∂volume) =
          ‖y - x‖ₑ ^ a * (∫⁻ w : ℂ, ‖w - y‖ₑ ^ (-b) ∂volume) *
            (∫⁻ z : ℂ, ‖z - y‖ₑ ^ (-c) ∂volume) := by
        have hinner : ∀ z : ℂ,
            (∫⁻ w : ℂ, ‖y - x‖ₑ ^ a / (‖w - y‖ₑ ^ b * ‖z - y‖ₑ ^ c) ∂volume) =
              (‖y - x‖ₑ ^ a * ‖z - y‖ₑ ^ (-c)) * ∫⁻ w : ℂ, ‖w - y‖ₑ ^ (-b) ∂volume := by
          intro z
          rw [← lintegral_const_mul _ (by fun_prop : Measurable fun w : ℂ ↦ ‖w - y‖ₑ ^ (-b))]
          refine lintegral_congr fun w ↦ ?_
          rw [div_eq_mul_inv, ENNReal.mul_inv
            (Or.inr (ENNReal.rpow_ne_top_of_nonneg hc.le eNorm_ne_top))
            (Or.inl (ENNReal.rpow_ne_top_of_nonneg hb.le eNorm_ne_top)),
            ENNReal.rpow_neg, ENNReal.rpow_neg]
          ring
        simp_rw [hinner]
        rw [lintegral_mul_const _
            (by fun_prop : Measurable fun z : ℂ ↦ ‖y - x‖ₑ ^ a * ‖z - y‖ₑ ^ (-c)),
          lintegral_const_mul _ (by fun_prop : Measurable fun z : ℂ ↦ ‖z - y‖ₑ ^ (-c))]
        ring
      rw [hconst, hinf_onePole hb hb2, hinf_onePole hc hc2]
      have hnum0 : ‖y - x‖ₑ ^ a ≠ 0 :=
        (ENNReal.rpow_pos (by simp [sub_ne_zero.2 hyx]) eNorm_ne_top).ne'
      simp [ENNReal.mul_top hnum0]
    dsimp only [E] at hy
    rw [Set.mem_ofPred_eq, heq_top] at hy
    exact not_lt_of_ge le_top (hy.trans ENNReal.ofReal_lt_top)
  exact ⟨hsub, fun hdens ↦ not_hasFullAreaDensityAt_singleton x (hdens.mono hsub)⟩

/-- **Counterexample (`main.tex:233, 291, 344`):** for the probability measure
`μ = Measure.dirac (x, x)`, if `0 < b`, `0 < c`, `b + c = a`, and `0 < δ ≤ 1`, then the sublevel
set is contained in `{x}` and has area density `0` at `x`. -/
theorem erratum_dirac_diagonal_sublevel {a b c δ : ℝ} (hb : 0 < b) (hc : 0 < c)
    (hbc : b + c = a) (_hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (x : ℂ) :
    let μ : Measure (ℂ × ℂ) := Measure.dirac (x, x)
    let E := {y : ℂ |
      (∫⁻ p : ℂ × ℂ, ‖y - x‖ₑ ^ a / (‖p.2 - y‖ₑ ^ b * ‖p.1 - y‖ₑ ^ c) ∂μ) <
        ENNReal.ofReal δ}
    IsFiniteMeasure μ ∧ E ⊆ {x} ∧ ¬ HasFullAreaDensityAt E x := by
  intro μ E
  have hsub : E ⊆ {x} := fun y hy ↦ by
    by_contra hyx
    have hmeas : Measurable fun p : ℂ × ℂ ↦
        ‖y - x‖ₑ ^ a / (‖p.2 - y‖ₑ ^ b * ‖p.1 - y‖ₑ ^ c) :=
      measurable_const.div
        (((Continuous.eNorm (continuous_snd.sub continuous_const)).measurable.pow_const _).mul
          ((Continuous.eNorm (continuous_fst.sub continuous_const)).measurable.pow_const _))
    dsimp only [E, μ] at hy
    rw [Set.mem_ofPred_eq, lintegral_dirac' _ hmeas] at hy
    dsimp only at hy
    have hy0 : ‖y - x‖ₑ ≠ 0 := by simp [sub_ne_zero.2 hyx]
    have ha0 : 0 ≤ a := by linarith
    have heq1 : ‖y - x‖ₑ ^ a / (‖x - y‖ₑ ^ b * ‖x - y‖ₑ ^ c) = 1 := by
      rw [eNorm_sub_rev x y, ← ENNReal.rpow_add _ _ hy0 eNorm_ne_top, hbc,
        ENNReal.div_self (ENNReal.rpow_pos (by simp [sub_ne_zero.2 hyx]) eNorm_ne_top).ne'
          (ENNReal.rpow_ne_top_of_nonneg ha0 eNorm_ne_top)]
    rw [heq1] at hy
    have hle1 : ENNReal.ofReal δ ≤ 1 := by
      simpa [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hδ1
    exact not_lt_of_ge hle1 hy
  exact ⟨inferInstance, hsub, fun hdens ↦ not_hasFullAreaDensityAt_singleton x (hdens.mono hsub)⟩

/-- **Counterexample (`main.tex:233, 291, 349`):** even for a probability measure
`μ = Measure.dirac (x, w)` with `w ≠ x` (so `μ {(x, x)} = 0`), the Set-1 sublevel set for
`0 < δ ≤ 1` is contained in `{x}` and fails `HasFullAreaDensityAt` at `x` when
`μ ({x} ×ˢ Set.univ) ≠ 0`. -/
theorem erratum_dirac_axis_sublevel₁ {δ : ℝ} (_hδ0 : 0 < δ) (hδ1 : δ ≤ 1) {x w : ℂ}
    (hwx : w ≠ x) :
    let μ : Measure (ℂ × ℂ) := Measure.dirac (x, w)
    let E := exceptionalSublevel₁ μ x δ
    IsFiniteMeasure μ ∧ μ {(x, x)} = 0 ∧ E ⊆ {x} ∧ ¬ HasFullAreaDensityAt E x := by
  intro μ E
  have hdiag : μ {(x, x)} = 0 := by
    dsimp only [μ]
    rw [Measure.dirac_apply' _ (measurableSet_singleton _),
      Set.indicator_of_notMem (by simp [hwx])]
  have hsub : E ⊆ {x} := fun y hy ↦ by
    by_contra hyx
    have hmeas : Measurable fun p : ℂ × ℂ ↦ ‖y - x‖ₑ / ‖p.1 - y‖ₑ :=
      measurable_const.div (Continuous.eNorm (continuous_fst.sub continuous_const)).measurable
    rw [mem_exceptionalSublevel₁] at hy
    dsimp only [μ] at hy
    rw [lintegral_dirac' _ hmeas] at hy
    dsimp only at hy
    have hy0 : ‖y - x‖ₑ ≠ 0 := by simp [sub_ne_zero.2 hyx]
    rw [eNorm_sub_rev x y, ENNReal.div_self hy0 eNorm_ne_top] at hy
    have hle1 : ENNReal.ofReal δ ≤ 1 := by
      simpa [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hδ1
    exact not_lt_of_ge hle1 hy
  exact ⟨inferInstance, hdiag, hsub,
    fun hdens ↦ not_hasFullAreaDensityAt_singleton x (hdens.mono hsub)⟩

/-- **Counterexample (`main.tex:346, 366, 467, 510, 526`):** for the finite measure
`μ = Measure.dirac ((1 : ℂ), (0 : ℂ))` (supported away from both `Set.diagonal ℂ` and
`{(0 : ℂ)} ×ˢ Set.univ`), the point `1 / 4` belongs to `exceptionalSetUnion μ 0 1 (1 / 2) (1 / 4)`
(via Set 5) while failing `exceptionalSublevel₁ μ 0 (1 / 4)` and therefore lying outside
`exceptionalSetInter μ 0 1 (1 / 2) (1 / 4)`. -/
theorem erratum_union_ne_inter :
    let μ : Measure (ℂ × ℂ) := Measure.dirac ((1 : ℂ), (0 : ℂ))
    IsFiniteMeasure μ ∧
      μ (Set.diagonal ℂ) = 0 ∧
      μ ({(0 : ℂ)} ×ˢ Set.univ) = 0 ∧
      ((1 / 4 : ℂ) ∈ exceptionalSetUnion μ 0 1 (1 / 2) (1 / 4) ∧
        (1 / 4 : ℂ) ∉ exceptionalSublevel₁ μ 0 (1 / 4) ∧
        (1 / 4 : ℂ) ∉ exceptionalSetInter μ 0 1 (1 / 2) (1 / 4)) := by
  intro μ
  have hdiag : μ (Set.diagonal ℂ) = 0 := by
    dsimp only [μ]
    rw [Measure.dirac_apply' _ measurableSet_diagonal, Set.indicator_of_notMem]
    simp [Set.mem_diagonal_iff]
  have haxis : μ ({(0 : ℂ)} ×ˢ Set.univ) = 0 := by
    dsimp only [μ]
    rw [Measure.dirac_apply' _ ((measurableSet_singleton _).prod MeasurableSet.univ),
      Set.indicator_of_notMem]
    simp
  have hm₅ : Measurable fun p : ℂ × ℂ ↦
      ‖(1 / 4 : ℂ) - 0‖ₑ ^ ((1 : ℝ) + 1) /
        (‖p.2 - (1 / 4 : ℂ)‖ₑ ^ (1 / 2 : ℝ) * ‖p.1 - (1 / 4 : ℂ)‖ₑ) :=
    measurable_const.div
      (((Continuous.eNorm (continuous_snd.sub continuous_const)).measurable.pow_const _).mul
        (Continuous.eNorm (continuous_fst.sub continuous_const)).measurable)
  have hmem₅ : (1 / 4 : ℂ) ∈ exceptionalSublevel₅ μ 0 1 (1 / 2) (1 / 4) := by
    rw [mem_exceptionalSublevel₅]
    simp only [Nat.cast_one]
    dsimp only [μ]
    rw [lintegral_dirac' _ hm₅]
    dsimp only
    have hnorm14 : ‖(1 / 4 : ℂ) - 0‖ = (1 / 4 : ℝ) := by
      rw [sub_zero, norm_div, norm_one, Complex.norm_ofNat]
    have hnorm014 : ‖(0 : ℂ) - 1 / 4‖ = (1 / 4 : ℝ) := by
      rw [zero_sub, norm_neg, norm_div, norm_one, Complex.norm_ofNat]
    have hnorm114 : ‖(1 : ℂ) - 1 / 4‖ = (3 / 4 : ℝ) := by
      rw [show (1 : ℂ) - 1 / 4 = ((3 / 4 : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have he14 : ‖(1 / 4 : ℂ) - 0‖ₑ = ENNReal.ofReal (1 / 4) := by
      rw [← ofReal_norm, hnorm14]
    have he014 : ‖(0 : ℂ) - 1 / 4‖ₑ = ENNReal.ofReal (1 / 4) := by
      rw [← ofReal_norm, hnorm014]
    have he114 : ‖(1 : ℂ) - 1 / 4‖ₑ = ENNReal.ofReal (3 / 4) := by
      rw [← ofReal_norm, hnorm114]
    have hpow2 : ENNReal.ofReal (1 / 4) ^ ((1 : ℝ) + 1) = ENNReal.ofReal (1 / 16) := by
      rw [ENNReal.ofReal_rpow_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
      norm_num
    have hpow_half : ENNReal.ofReal (1 / 4) ^ (1 / 2 : ℝ) = ENNReal.ofReal (1 / 2) := by
      rw [ENNReal.ofReal_rpow_of_pos (by norm_num : (0 : ℝ) < 1 / 4), ← Real.sqrt_eq_rpow]
      congr 1
      rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [he14, he014, he114, hpow2, hpow_half, ← ENNReal.ofReal_mul (by positivity),
      div_eq_mul_inv, ← ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 1 / 2 * (3 / 4)),
      ← ENNReal.ofReal_mul (by positivity)]
    exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).2 (by norm_num)
  have hm₁ : Measurable fun p : ℂ × ℂ ↦ ‖(1 / 4 : ℂ) - 0‖ₑ / ‖p.1 - (1 / 4 : ℂ)‖ₑ :=
    measurable_const.div (Continuous.eNorm (continuous_fst.sub continuous_const)).measurable
  have hnmem₁ : (1 / 4 : ℂ) ∉ exceptionalSublevel₁ μ 0 (1 / 4) := by
    rw [mem_exceptionalSublevel₁]
    dsimp only [μ]
    rw [lintegral_dirac' _ hm₁]
    dsimp only
    have he14 : ‖(1 / 4 : ℂ) - 0‖ₑ = ENNReal.ofReal (1 / 4) := by
      rw [← ofReal_norm, sub_zero, norm_div, norm_one, Complex.norm_ofNat]
    have he114 : ‖(1 : ℂ) - 1 / 4‖ₑ = ENNReal.ofReal (3 / 4) := by
      rw [← ofReal_norm, show (1 : ℂ) - 1 / 4 = ((3 / 4 : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    rw [he14, he114, div_eq_mul_inv,
      ← ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 3 / 4),
      ← ENNReal.ofReal_mul (by positivity)]
    exact not_lt_of_ge (ENNReal.ofReal_le_ofReal (by norm_num))
  have hmem_union : (1 / 4 : ℂ) ∈ exceptionalSetUnion μ 0 1 (1 / 2) (1 / 4) :=
    mem_exceptionalSetUnion.2 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hmem₅)))))
  have hnmem_inter : (1 / 4 : ℂ) ∉ exceptionalSetInter μ 0 1 (1 / 2) (1 / 4) := by
    intro h
    exact hnmem₁ (mem_exceptionalSetInter.1 h).1
  exact ⟨inferInstance, hdiag, haxis, hmem_union, hnmem₁, hnmem_inter⟩

end ExceptionalErrata

/-! ### 4. Taylor remainder norm inequality vs equality (`main.tex:466`) -/

section TaylorEqualityErratum

/-- **Counterexample (`main.tex:466`):** the proof of Theorem 8 writes
`‖g‖_{Lip_α(U)} = C ‖f‖_{Lip_α(U)}` for the Taylor remainder `g = R_x^t f`, whereas only the
inequality `‖g‖ ≤ C ‖f‖` holds in general: on `U = ball 0 1 \ {0}`, `α = 1 / 2`, `x = 0`, `t = 1`,
no constant `C : ℝ` satisfies `‖taylorRemainder ... f‖ = C * ‖f‖` for all
`f : AnalyticLittleHolder U (1 / 2)`. -/
theorem erratum_taylorRemainder_eq_vs_le :
    let U : Set ℂ := Metric.ball (0 : ℂ) 1 \ {0}
    ∃ (hUop : IsOpen U) (hUbd : Bornology.IsBounded U) (hUne : U.Nonempty)
      (hx : (0 : ℂ) ∈ frontier U) (ht : AdmitsBoundedPointDerivationAt U (1 / 2) 0 1),
      (AnalyticLittleHolder.taylorRemainder hUop hUbd hUne (by norm_num) (by norm_num) hx ht 1 =
        0) ∧
      ((1 : AnalyticLittleHolder U (1 / 2)) ≠ 0) ∧
      (¬ ∃ C : ℝ, ∀ f : AnalyticLittleHolder U (1 / 2),
        ‖AnalyticLittleHolder.taylorRemainder hUop hUbd hUne (by norm_num) (by norm_num) hx ht
          f‖ = C * ‖f‖) := by
  intro U
  obtain ⟨hUne, hUbd, hUop, hx, ht⟩ :=
    admitsBoundedPointDerivationAt_puncturedBall (α := 1 / 2) (by norm_num) (by norm_num) 1
  have h1_ne : (1 : AnalyticLittleHolder U (1 / 2)) ≠ 0 := by
    intro h0
    obtain ⟨z, hz⟩ := hUne
    have hv := congrArg (fun f : AnalyticLittleHolder U (1 / 2) ↦ f ⟨z, hz⟩) h0
    simp at hv
  have hrem1 :
      AnalyticLittleHolder.taylorRemainder hUop hUbd hUne (by norm_num) (by norm_num) hx ht 1 =
        0 := by
    have h0 :
        pointDerivCLM hUop hUne (by norm_num) (by norm_num) hx
          (ht.of_le hUop hUbd (by norm_num) (by norm_num) hx (Nat.zero_le 1)) 1 = 1 := by
      rw [pointDerivCLM_zero_eq_evalClosure,
        AnalyticLittleHolder.evalClosure_one _ (frontier_subset_closure hx)]
    have h1 :
        pointDerivCLM hUop hUne (by norm_num) (by norm_num) hx
          (ht.of_le hUop hUbd (by norm_num) (by norm_num) hx le_rfl) 1 = 0 :=
      pointDerivCLM_one_eq_zero hUop hUne (by norm_num) (by norm_num) hx _ le_rfl
    ext z
    rw [AnalyticLittleHolder.zero_apply,
      ← (AnalyticLittleHolder.taylorRemainder hUop hUbd hUne
        (by norm_num) (by norm_num) hx ht 1).evalClosure_of_mem_U (by norm_num) z.2,
      AnalyticLittleHolder.taylorRemainder_evalClosure hUop hUbd hUne
        (by norm_num) (by norm_num) hx ht 1 (subset_closure z.2),
      Fin.sum_univ_two, AnalyticLittleHolder.evalClosure_one _ (subset_closure z.2)]
    simp only [Fin.val_zero, Fin.val_one, Nat.factorial_zero, Nat.factorial_one, Nat.cast_one,
      div_one, pow_zero, pow_one, mul_one]
    rw [h0, h1, zero_mul, add_zero, sub_self]
  refine ⟨hUop, hUbd, hUne, hx, ht, hrem1, h1_ne, ?_⟩
  rintro ⟨C, hC⟩
  have hC0 : C = 0 := by
    have h1 := hC 1
    rw [hrem1, norm_zero] at h1
    rcases mul_eq_zero.1 h1.symm with hc | hn
    · exact hc
    · exact absurd (norm_eq_zero.1 hn) h1_ne
  let f2 := AnalyticLittleHolder.subPow hUbd (1 / 2) (by norm_num) 0 2
  have hf2_ne : f2 ≠ 0 := by
    intro h0
    have hz : (1 / 2 : ℂ) ∈ U := by
      simp [U, Metric.mem_ball]; norm_num
    have hv := congrArg (fun f : AnalyticLittleHolder U (1 / 2) ↦ f ⟨1 / 2, hz⟩) h0
    simp [f2, AnalyticLittleHolder.subPow_apply] at hv
  have hrem2 :
      AnalyticLittleHolder.taylorRemainder hUop hUbd hUne (by norm_num) (by norm_num) hx ht f2 =
        f2 := by
    have h0 :
        pointDerivCLM hUop hUne (by norm_num) (by norm_num) hx
          (ht.of_le hUop hUbd (by norm_num) (by norm_num) hx (Nat.zero_le 1)) f2 = 0 := by
      dsimp only [f2]
      rw [pointDerivCLM_subPow hUop hUbd hUne (by norm_num) (by norm_num) hx _ 2]
      norm_num
    have h1 :
        pointDerivCLM hUop hUne (by norm_num) (by norm_num) hx
          (ht.of_le hUop hUbd (by norm_num) (by norm_num) hx le_rfl) f2 = 0 := by
      dsimp only [f2]
      rw [pointDerivCLM_subPow hUop hUbd hUne (by norm_num) (by norm_num) hx _ 2]
      norm_num
    ext z
    rw [← (AnalyticLittleHolder.taylorRemainder hUop hUbd hUne
        (by norm_num) (by norm_num) hx ht f2).evalClosure_of_mem_U (by norm_num) z.2,
      AnalyticLittleHolder.taylorRemainder_evalClosure hUop hUbd hUne
        (by norm_num) (by norm_num) hx ht f2 (subset_closure z.2),
      Fin.sum_univ_two, f2.evalClosure_of_mem_U (by norm_num) z.2]
    simp only [Fin.val_zero, Fin.val_one]
    rw [h0, h1, zero_div, zero_div, zero_mul, zero_mul, add_zero, sub_zero]
  have h2 := hC f2
  rw [hC0, zero_mul, hrem2, norm_eq_zero] at h2
  exact hf2_ne h2

end TaylorEqualityErratum

end Papers.arxiv_2408_02522
