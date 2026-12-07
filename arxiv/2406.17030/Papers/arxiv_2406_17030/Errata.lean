/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gary Shiu, Flavio Tonioni, Hung V. Tran,
   "Analytic bounds on late-time axion-scalar cosmologies", arXiv:2406.17030 (v2),
   https://arxiv.org/abs/2406.17030. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Papers.arxiv_2406_17030.Defs
public import Papers.arxiv_2406_17030.PhysicalBridge
public import Papers.arxiv_2406_17030.PrelimAndReparam
public import Papers.arxiv_2406_17030.Antialignment
public import Papers.arxiv_2406_17030.Alignment
public import Papers.arxiv_2406_17030.MisalignmentAndCritical

import PaperLib.Analysis.ODE.AutonomousFlow
import PaperLib.Analysis.ODE.IntegratingFactor
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Data.Matrix.Mul
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Order.LiminfLimsup
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases

/-!
# Counterexamples for Source Discrepancies

Formalizes compiling counterexamples under standard Lean axioms showing that five unguarded
claims in `main.tex` (`arXiv:2406.17030v2`) fail under the
paper's standing assumptions:

1. **Appendix A.1 Corollary (`main.tex:786-791`)**: `erratum_appA1_corollary_counterexample`
   constructs a global `IsAutonomousSol` (`n = m = p = 1`, `c = ![1/2]`, `l = ![1]`) starting at
   `(-1/2, 0, √3 / 2)` with `f 0 = 1`, `y > 0`, and `0 < ‖chMinimal c‖`, passing through
   `x t₁ = 0, w t₁ = 0` at a strictly positive time `t₁ > 0` where `derivWithin f (Ici 0) t₁ = 0`.
2. **Appendix A.2.2 Lemma 3 (`main.tex:953-959`, eq. `981`)**: `erratum_lemma3_counterexample`
   constructs a constant `n = 2, m = 2, p = 3` solution satisfying every standing and Lemma-3
   hypothesis (`rank c = rank lam = 2`, `lInv * couplingMatrix lam = 1`, `q^r ≥ 0`, `w > 0`,
   `y > 0`, `f 0 = 1`), yet `(couplingMatrix lam * lInv) 2 0 = -1 < 0` and
   `limsup (x · lInv · 0) = 1/2 > 1/8 = alignMaxProj c lInv 0`.
3. **Appendix A.2.4 Lemma 6 (`main.tex:1130-1146`)**: four explicit witnesses
   (`erratum_lemma6_neg_w_sq_witness`, `erratum_lemma6_neg_y_sq_witness`,
   `erratum_lemma6_rect_p_lt_n_witness`, and `erratum_lemma6_rect_p_gt_n_witness`) showing
   nonnegativity of `(w_*)^2`, positivity of `(y_*)^2`, and two-sided invertibility
   (`lInv * couplingMatrix l = 1` and `couplingMatrix l * lInv = 1`) are all essential.
4. **Section 4.1 exact axion scaling (`main.tex:630`)**: `zetaExactUnscaled` and
   `erratum_exactScaling_unscaled_counterexample` show that omitting `exp ((1/2) κ ⟪lam r, φ₀⟫)`
   violates `IsPhysicalFLRW` at `d = 4` whenever `φ₀ ≠ 0` and `υ ≠ 0`.
5. **Appendix B.1 F-theory CY4 axion coupling (`main.tex:1198`)**:
   `ftheory_kahler_kinetic_identity` and `erratum_ftheory_couplings_ne` prove the exact canonical
   coupling is `2 √2 / √l_a` (`= 2 √(2 / l_a)`), whereas `2 √(2 l_a)` violates the Kähler kinetic
   identity for every `l_a > 0` with `l_a ≠ 1` (and specifically gives `4 ≠ 2` at `l_a = 2`).
-/

public section

open Filter Set MeasureTheory
open scoped RealInnerProductSpace Matrix Topology

namespace Papers.arxiv_2406_17030

section AppA1CorollaryErratum

private noncomputable def err1VecField (z : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  let ySq := z 2 ^ 2
  WithLp.toLp 2 fun k : Fin 3 ↦ match k with
    | 0 => -ySq * z 0 + (1 / 2 : ℝ) * z 2 ^ 2 - z 1 ^ 2
    | 1 => (-ySq + z 0) * z 1
    | 2 => (1 - ySq - (1 / 2 : ℝ) * z 0) * z 2

private lemma contDiff_err1VecField : ContDiff ℝ 1 err1VecField := by
  let e : (Fin 3 → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).symm
  let p : Fin 3 → EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := fun k ↦
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) k).comp
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).toContinuousLinearMap
  have hp : ∀ k : Fin 3, ContDiff ℝ 1 (fun z : EuclideanSpace ℝ (Fin 3) ↦ z k) := fun k ↦
    (p k).contDiff
  have hySq : ContDiff ℝ 1 (fun z : EuclideanSpace ℝ (Fin 3) ↦ z 2 ^ 2) := (hp 2).pow 2
  have hcoord : ∀ k : Fin 3, ContDiff ℝ 1 (fun z : EuclideanSpace ℝ (Fin 3) ↦
      err1VecField z k) := fun k ↦ by
    fin_cases k
    · exact ((hySq.neg.mul (hp 0)).add (contDiff_const.mul ((hp 2).pow 2))).sub ((hp 1).pow 2)
    · exact (hySq.neg.add (hp 0)).mul (hp 1)
    · exact ((contDiff_const.sub hySq).sub (contDiff_const.mul (hp 0))).mul (hp 2)
  have heq : err1VecField = fun z ↦ e (fun k ↦ err1VecField z k) := by ext z k; rfl
  rw [heq]
  exact e.contDiff.comp (contDiff_pi.mpr hcoord)

private lemma inner_err1VecField (z : EuclideanSpace ℝ (Fin 3)) :
    ⟪z, err1VecField z⟫ = -(z 2 ^ 2) * (‖z‖ ^ 2 - 1) := by
  rw [PiLp.inner_apply, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, Fin.sum_univ_three]
  simp only [RCLike.inner_apply, conj_trivial, err1VecField, PiLp.toLp_apply]
  ring

private lemma integral_hasDerivWithinAt_Ici {t₀ : ℝ} {g : ℝ → ℝ}
    (hg : ContinuousOn g (Ici t₀)) {t : ℝ} (ht : t ∈ Ici t₀) :
    HasDerivWithinAt (fun u ↦ ∫ s in t₀..u, g s) (g t) (Ici t₀) t := by
  have hint : IntervalIntegrable g volume t₀ t :=
    (hg.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc ht
  have hm : StronglyMeasurableAtFilter g (𝓝[Icc t₀ (t + 1)] t) volume :=
    (hg.mono Icc_subset_Ici_self).stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc t
  have hc : ContinuousWithinAt g (Icc t₀ (t + 1)) t := (hg t ht).mono Icc_subset_Ici_self
  have : Fact (t ∈ Icc t₀ (t + 1)) := ⟨⟨ht, by linarith [mem_Ici.mp ht]⟩⟩
  have hd := intervalIntegral.integral_hasDerivWithinAt_right
    (s := Icc t₀ (t + 1)) (t := Icc t₀ (t + 1)) hint hm hc
  have hnhds : Icc t₀ (t + 1) ∈ 𝓝[Ici t₀] t :=
    mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr
      ⟨Iio (t + 1), Iio_mem_nhds (by linarith), fun u hu ↦ ⟨hu.2, hu.1.le⟩⟩
  exact hd.mono_of_mem_nhdsWithin hnhds

private lemma chMinimal_singleton {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) :
    chMinimal (fun _ : Fin 1 ↦ v) = v := by
  have hsub : Set.range (fun _ : Fin 1 ↦ v) ⊆ ({v} : Set (EuclideanSpace ℝ (Fin n))) := by
    rintro _ ⟨_, rfl⟩; exact Set.mem_singleton v
  exact Set.mem_singleton_iff.mp
    (convexHull_min hsub (convex_singleton v) (chMinimal_mem (by decide) (fun _ : Fin 1 ↦ v)))

/-- Counterexample to the unguarded Appendix A.1 Corollary: a global `IsAutonomousSol` with
`n = m = p = 1`, `c 0 = ![1 / 2]`, `l 0 = ![1]`, initial point `(-1 / 2, 0, √3 / 2)`, and
`f 0 = 1 > 0` satisfying all standing assumptions (`0 < ‖chMinimal c‖`, `x ∈ [-1, 1]`,
`w ∈ [-1, 1]`, `y ∈ (0, 1]`, `f > 0`) reaches `x t₁ = 0` and `w t₁ = 0` at a strictly positive
time `t₁ > 0`, where `derivWithin f (Ici 0) t₁ = 0`. -/
theorem erratum_appA1_corollary_counterexample :
    let c : Fin 1 → EuclideanSpace ℝ (Fin 1) := ![WithLp.toLp 2 ![1 / 2]]
    let l : Fin 1 → EuclideanSpace ℝ (Fin 1) := ![WithLp.toLp 2 ![1]]
    0 < ‖chMinimal c‖ ∧
      ∃ (x : ℝ → EuclideanSpace ℝ (Fin 1)) (w : ℝ → Fin 1 → ℝ) (y : ℝ → Fin 1 → ℝ) (f : ℝ → ℝ),
        IsAutonomousSol c l 0 x w y f ∧
        f 0 = 1 ∧
        (∀ t ∈ Ici (0 : ℝ), 0 < f t) ∧
        (∀ t ∈ Ici (0 : ℝ), x t 0 ∈ Icc (-1) 1 ∧ w t 0 ∈ Icc (-1) 1 ∧ y t 0 ∈ Ioc 0 1) ∧
        ∃ t₁ > (0 : ℝ), x t₁ = 0 ∧ w t₁ = 0 ∧ derivWithin f (Ici 0) t₁ = 0 ∧
        ¬ (∀ t > (0 : ℝ), derivWithin f (Ici 0) t < 0) := by
  intro c l
  have hc_eq : c = fun _ : Fin 1 ↦ WithLp.toLp 2 ![1 / 2] := funext fun i ↦ by
    fin_cases i; rfl
  have hch_eq : chMinimal c = WithLp.toLp 2 ![1 / 2] := by
    rw [hc_eq]; exact chMinimal_singleton _
  have hch_pos : 0 < ‖chMinimal c‖ := by
    have hsq : ‖chMinimal c‖ ^ 2 = 1 / 4 := by
      rw [hch_eq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_one]; simp; norm_num
    nlinarith [norm_nonneg (chMinimal c)]
  let z₀ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![-(1 / 2 : ℝ), 0, Real.sqrt 3 / 2]
  have hz₀_norm : ‖z₀‖ = 1 := by
    have hsq : ‖z₀‖ ^ 2 = 1 := by
      have hz₀ : z₀ 0 = -(1 / 2) ∧ z₀ 1 = 0 ∧ z₀ 2 = Real.sqrt 3 / 2 := ⟨rfl, rfl, rfl⟩
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, hz₀.1, hz₀.2.1, hz₀.2.2,
        div_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    nlinarith [norm_nonneg z₀]
  have htrap : ∀ (T : ℝ) (γ : ℝ → EuclideanSpace ℝ (Fin 3)), 0 < T → γ 0 = z₀ →
      (∀ t ∈ Ico 0 T, γ t ∈ (univ : Set (EuclideanSpace ℝ (Fin 3))) ∧
        HasDerivWithinAt γ (err1VecField (γ t)) (Ici 0) t) →
      ∀ t ∈ Ico 0 T, γ t ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
    intro T γ hT hγ0 hγ t ht
    let g : ℝ → ℝ := fun s ↦ ‖γ s‖ ^ 2 - 1
    let a : ℝ → ℝ := fun s ↦ (-2) * (γ s 2 ^ 2)
    have hcont : ContinuousOn (fun s ↦ γ s 2) (Ico 0 T) := fun s hs ↦ by
      have hp : Continuous (fun z : EuclideanSpace ℝ (Fin 3) ↦ z 2) :=
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 2).comp
          (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).toContinuousLinearMap).continuous
      exact hp.continuousAt.comp_continuousWithinAt
        (((hγ s hs).2.continuousWithinAt).mono Ico_subset_Ici_self)
    have ha_cont : ContinuousOn a (Ico 0 T) := (hcont.pow 2).const_mul (-2)
    have hg_d : ∀ s ∈ Ico 0 T,
        HasDerivWithinAt g (a s * g s + (fun _ : ℝ ↦ (0 : ℝ)) s) (Ico 0 T) s := by
      intro s hs
      have hd : HasDerivWithinAt γ (err1VecField (γ s)) (Ico 0 T) s :=
        (hγ s hs).2.mono Ico_subset_Ici_self
      have hi := (HasDerivWithinAt.inner ℝ hd hd).sub_const 1
      have hsq : HasDerivWithinAt g (2 * ⟪γ s, err1VecField (γ s)⟫) (Ico 0 T) s := by
        refine (hi.congr_of_eventuallyEq (Eventually.of_forall fun u ↦ ?_) ?_).congr_deriv ?_
        · dsimp only [g]; rw [real_inner_self_eq_norm_sq]
        · dsimp only [g]; rw [real_inner_self_eq_norm_sq]
        · rw [real_inner_comm (err1VecField (γ s)) (γ s), two_mul]
      refine hsq.congr_deriv ?_
      rw [inner_err1VecField (γ s)]
      dsimp only [a, g]; ring
    have hgeq := ODE.eq_forwardIntegratingFactor_of_hasDerivWithinAt ordConnected_Ico
      (y₀ := 0) (⟨le_rfl, hT⟩ : (0 : ℝ) ∈ Ico 0 T) ha_cont
      (continuousOn_const : ContinuousOn (fun _ : ℝ ↦ (0 : ℝ)) (Ico 0 T))
      (by simp [g, hγ0, hz₀_norm]) hg_d t ht
    have hnorm_sq1 : ‖γ t‖ ^ 2 = 1 := by
      simpa only [g, ODE.forwardIntegratingFactor_apply, zero_mul, mul_zero,
        intervalIntegral.integral_zero, add_zero, sub_eq_zero] using hgeq
    rw [Metric.mem_sphere, dist_zero_right]
    nlinarith [norm_nonneg (γ t)]
  obtain ⟨γ, hγ0, hγ_sol, -⟩ := ODE.existsUnique_globalForward_of_compactTrapping
    isOpen_univ contDiff_err1VecField.contDiffOn (mem_univ z₀)
    (isCompact_sphere 0 1) (subset_univ _) htrap
  let xr : ℝ → EuclideanSpace ℝ (Fin 1) := fun τ ↦ WithLp.toLp 2 ![γ τ 0]
  let wr : ℝ → Fin 1 → ℝ := fun τ _ ↦ γ τ 1
  let yr : ℝ → Fin 1 → ℝ := fun τ _ ↦ γ τ 2
  have hcoord_d : ∀ k : Fin 3, ∀ τ ∈ Ici (0 : ℝ),
      HasDerivWithinAt (fun s ↦ γ s k) (err1VecField (γ τ) k) (Ici 0) τ := fun k τ hτ ↦
    (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) k).comp
      (PiLp.continuousLinearEquiv 2 ℝ
        (fun _ : Fin 3 ↦ ℝ)).toContinuousLinearMap).hasFDerivAt.comp_hasDerivAt
      τ (hγ_sol τ hτ).2.2).hasDerivWithinAt
  have hres : IsRescaledSol c l 0 xr wr yr := by
    intro τ hτ
    have hsph : xiAut (xr τ) (wr τ) + ∑ i : Fin 1, (yr τ i) ^ 2 = 1 := by
      have hmem := (hγ_sol τ hτ).2.1
      rw [Metric.mem_sphere, dist_zero_right] at hmem
      have hsq : ‖γ τ‖ ^ 2 = 1 := by rw [hmem, one_pow]
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three] at hsq
      rw [xiAut_def, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_one, Fin.sum_univ_one,
        Fin.sum_univ_one]
      simp only [xr, wr, yr, Matrix.cons_val_zero]
      exact hsq
    refine ⟨?_, fun r ↦ ?_, fun i ↦ ?_, hsph⟩
    · let e1 : (Fin 1 → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 1) :=
        (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 1 ↦ ℝ)).symm
      have hpi : HasDerivWithinAt (fun s (_ : Fin 1) ↦ γ s 0)
          (fun _ : Fin 1 ↦ err1VecField (γ τ) 0) (Ici 0) τ := by
        rw [hasDerivWithinAt_pi]
        intro _; exact hcoord_d 0 τ hτ
      have he := e1.toContinuousLinearMap.hasFDerivAt.comp_hasDerivWithinAt τ hpi
      refine (he.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ ?_) ?_).congr_deriv ?_
      · ext a; obtain rfl : a = 0 := Subsingleton.elim a 0; simp [e1, xr]
      · ext a; obtain rfl : a = 0 := Subsingleton.elim a 0; simp [e1, xr]
      · ext a; obtain rfl : a = 0 := Subsingleton.elim a 0
        simp only [e1, ContinuousLinearEquiv.coe_coe, PiLp.continuousLinearEquiv_symm_apply,
          err1VecField, xr, wr, yr, Fin.sum_univ_one, PiLp.toLp_apply, PiLp.sub_apply,
          PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, c, l, Matrix.cons_val_zero]
        ring
    · obtain rfl : r = 0 := Subsingleton.elim r 0
      refine (hcoord_d 1 τ hτ).congr_deriv ?_
      simp only [err1VecField, xr, wr, yr, l, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
        Fin.sum_univ_one, PiLp.toLp_apply, Matrix.cons_val_zero]
      ring
    · obtain rfl : i = 0 := Subsingleton.elim i 0
      refine (hcoord_d 2 τ hτ).congr_deriv ?_
      simp only [err1VecField, xr, yr, c, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
        Fin.sum_univ_one, PiLp.toLp_apply, Matrix.cons_val_zero]
      ring
  have hwr_zero : ∀ τ ∈ Ici (0 : ℝ), wr τ 0 = 0 := fun τ hτ ↦
    w_eq_zero_of_init_eq_zero hres (r := 0) (by simp [wr, hγ0, z₀]) hτ
  have hyr_pos : ∀ τ ∈ Ici (0 : ℝ), 0 < yr τ 0 := fun τ hτ ↦
    y_pos_of_init_pos hres (i := 0) (by simp [yr, hγ0, z₀]) hτ
  have hres0 : IsRescaledSol c (Fin.elim0 : Fin 0 → EuclideanSpace ℝ (Fin 1)) 0 xr
      (fun _ ↦ Fin.elim0) yr := fun τ hτ ↦ by
    obtain ⟨hxd, -, hyd, hsph⟩ := hres τ hτ
    refine ⟨hxd.congr_deriv ?_, fun r ↦ r.elim0, hyd, ?_⟩
    · simp [hwr_zero τ hτ]
    · simpa [xiAut_def, hwr_zero τ hτ] using hsph
  have hlim_x : Tendsto xr atTop (𝓝 (chMinimal c)) :=
    tendsto_x_chMinimal (by decide) hres0
      (by rw [hch_eq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_one]; simp; norm_num)
      (fun r ↦ r.elim0)
      (fun i _ ↦ by fin_cases i; exact hyr_pos 0 self_mem_Ici)
  have hlim_x0 : Tendsto (fun τ ↦ xr τ 0) atTop (𝓝 (1 / 2)) := by
    have hp : Continuous (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) :=
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0).comp
        (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 1 ↦ ℝ)).toContinuousLinearMap).continuous
    have hc : Tendsto (fun τ ↦ xr τ 0) atTop (𝓝 (chMinimal c 0)) :=
      (hp.tendsto (chMinimal c)).comp hlim_x
    simpa [hch_eq] using hc
  obtain ⟨τ₂, hτ₂_ge, hτ₂_pos⟩ := ((eventually_ge_atTop (0 : ℝ)).and
    (hlim_x0.eventually (Ioi_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)))).exists
  have hx0_cont : ContinuousOn (fun τ ↦ xr τ 0) (Icc 0 τ₂) := by
    have hp : Continuous (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) :=
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0).comp
        (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 1 ↦ ℝ)).toContinuousLinearMap).continuous
    exact hp.comp_continuousOn (hres.continuousOn_x.mono Icc_subset_Ici_self)
  have hIVT : (0 : ℝ) ∈ Icc (xr 0 0) (xr τ₂ 0) :=
    ⟨by simp [xr, hγ0, z₀], hτ₂_pos.le⟩
  obtain ⟨τ₁, hτ₁_Icc, hτ₁_eq⟩ := intermediate_value_Icc hτ₂_ge hx0_cont hIVT
  have hτ₁_pos : 0 < τ₁ := lt_of_le_of_ne hτ₁_Icc.1 fun h0 ↦ by
    have hval : xr 0 0 = 0 := h0 ▸ hτ₁_eq
    simp [xr, hγ0, z₀] at hval
  let fRes : ℝ → ℝ := fun τ ↦ Real.exp (-∫ u in (0 : ℝ)..τ, xiAut (xr u) (wr u))
  have hfRes_pos : ∀ τ : ℝ, 0 < fRes τ := fun _ ↦ Real.exp_pos _
  have hfRes_le1 : ∀ τ ∈ Ici (0 : ℝ), fRes τ ≤ 1 := fun τ hτ ↦ by
    refine Real.exp_le_one_iff.mpr (neg_nonpos.mpr ?_)
    exact intervalIntegral.integral_nonneg hτ fun u _ ↦ xiAut_nonneg (xr u) (wr u)
  have hfRes_deriv : ∀ τ ∈ Ici (0 : ℝ),
      HasDerivWithinAt fRes (-xiAut (xr τ) (wr τ) * fRes τ) (Ici 0) τ := fun τ hτ ↦
    ((integral_hasDerivWithinAt_Ici hres.continuousOn_xiAut hτ).neg.exp).congr_deriv
      (by dsimp only [fRes, Pi.neg_apply]; ring)
  have hfRes_cont : ContinuousOn fRes (Ici 0) := fun _ hτ ↦
    (hfRes_deriv _ hτ).continuousWithinAt
  let T : ℝ → ℝ := fun τ ↦ ∫ u in (0 : ℝ)..τ, (fRes u)⁻¹
  have hT_init : T 0 = 0 := by simp [T]
  have hT_deriv : ∀ τ ∈ Ici (0 : ℝ), HasDerivWithinAt T (fRes τ)⁻¹ (Ici 0) τ := fun τ hτ ↦
    integral_hasDerivWithinAt_Ici (hfRes_cont.inv₀ fun u _ ↦ (hfRes_pos u).ne') hτ
  have hT_cont : ContinuousOn T (Ici 0) := fun _ hτ ↦ (hT_deriv _ hτ).continuousWithinAt
  have hT_strictMono : StrictMonoOn T (Ici 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici 0) hT_cont fun τ hτ ↦ ?_
    rw [(hT_deriv τ (interior_subset hτ)).hasDerivAt (mem_interior_iff_mem_nhds.mp hτ) |>.deriv]
    exact inv_pos.mpr (hfRes_pos τ)
  have hT_ge_id : ∀ τ ∈ Ici (0 : ℝ), τ ≤ T τ := fun τ hτ ↦ by
    have hinv_cont : ContinuousOn (fun u ↦ (fRes u)⁻¹) (Icc 0 τ) :=
      (hfRes_cont.inv₀ fun u _ ↦ (hfRes_pos u).ne').mono Icc_subset_Ici_self
    have h1 : IntervalIntegrable (fun _ : ℝ ↦ (1 : ℝ)) volume 0 τ := intervalIntegrable_const
    have hmono : ∫ _ in (0 : ℝ)..τ, (1 : ℝ) ≤ ∫ u in (0 : ℝ)..τ, (fRes u)⁻¹ :=
      intervalIntegral.integral_mono_on hτ h1 (hinv_cont.intervalIntegrable_of_Icc hτ)
        fun u hu ↦ (one_le_inv₀ (hfRes_pos u)).mpr (hfRes_le1 u hu.1)
    simpa [T] using hmono
  have hex_T : ∀ t ∈ Ici (0 : ℝ), ∃ τ ∈ Ici (0 : ℝ), T τ = t := fun t ht ↦ by
    obtain ⟨τ, hτ, heq⟩ := intermediate_value_Icc ht (hT_cont.mono Icc_subset_Ici_self)
      ⟨by rw [hT_init]; exact ht, hT_ge_id t ht⟩
    exact ⟨τ, hτ.1, heq⟩
  let τOf : ℝ → ℝ := fun t ↦ if t ∈ Ici (0 : ℝ) then sInf {τ ∈ Ici 0 | t ≤ T τ} else 0
  have hτOf_set : ∀ t ∈ Ici (0 : ℝ), ∀ τ ∈ Ici (0 : ℝ), T τ = t →
      {u ∈ Ici (0 : ℝ) | t ≤ T u} = Ici τ := by
    intro t ht τ hτ hTτ
    ext u
    simp only [mem_ofPred_eq, mem_Ici]
    refine ⟨fun ⟨hu, htu⟩ ↦ ?_, fun hτu ↦
      ⟨hτ.trans hτu, hTτ ▸ hT_strictMono.monotoneOn hτ (hτ.trans hτu) hτu⟩⟩
    by_contra hlt
    push Not at hlt
    linarith [hT_strictMono hu hτ hlt]
  have hτOf_mem : ∀ t ∈ Ici (0 : ℝ), τOf t ∈ Ici 0 := fun t ht ↦ by
    obtain ⟨τ, hτ, hTτ⟩ := hex_T t ht
    rw [show τOf t = sInf {u ∈ Ici 0 | t ≤ T u} from dite_eq_left ht,
      hτOf_set t ht τ hτ hTτ, csInf_Ici]
    exact hτ
  have hT_τOf : ∀ t ∈ Ici (0 : ℝ), T (τOf t) = t := fun t ht ↦ by
    obtain ⟨τ, hτ, hTτ⟩ := hex_T t ht
    rw [show τOf t = sInf {u ∈ Ici 0 | t ≤ T u} from dite_eq_left ht,
      hτOf_set t ht τ hτ hTτ, csInf_Ici]
    exact hTτ
  have hτOf_T : ∀ τ ∈ Ici (0 : ℝ), τOf (T τ) = τ := fun τ hτ ↦ by
    have hTmem : T τ ∈ Ici 0 := by
      change 0 ≤ T τ; exact hT_init ▸ hT_strictMono.monotoneOn self_mem_Ici hτ hτ
    exact hT_strictMono.injOn (hτOf_mem (T τ) hTmem) hτ (hT_τOf (T τ) hTmem)
  have hτOf_init : τOf 0 = 0 := by simpa [hT_init] using hτOf_T 0 self_mem_Ici
  have hτOf_strictMono : StrictMonoOn τOf (Ici 0) := fun t₁ ht₁ t₂ ht₂ hlt ↦ by
    by_contra hnot
    push Not at hnot
    have hle := hT_strictMono.monotoneOn (hτOf_mem t₂ ht₂) (hτOf_mem t₁ ht₁) hnot
    rw [hT_τOf t₁ ht₁, hT_τOf t₂ ht₂] at hle
    linarith
  have hτOf_cont : ContinuousOn τOf (Ici 0) := by
    intro t ht
    have hright : ContinuousWithinAt τOf (Ici t) t := by
      refine (hτOf_strictMono.mono fun u hu ↦ ht.trans hu).continuousWithinAt_right_of_surjOn
        self_mem_nhdsWithin fun s hs ↦ ?_
      have hs0 : s ∈ Ici (0 : ℝ) := (hτOf_mem t ht).trans hs.le
      refine ⟨T s, ?_, hτOf_T s hs0⟩
      change t ≤ T s; rw [← hT_τOf t ht]
      exact (hT_strictMono (hτOf_mem t ht) hs0 hs).le
    rcases eq_or_lt_of_le (mem_Ici.mp ht) with rfl | ht_gt
    · exact hright
    · have hleft : ContinuousWithinAt τOf (Iic t) t := by
        refine (hτOf_strictMono.mono Icc_subset_Ici_self).continuousWithinAt_left_of_exists_between
          (mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr
            ⟨Ioi 0, Ioi_mem_nhds ht_gt, fun u hu ↦ ⟨hu.1.le, hu.2⟩⟩) fun b hb ↦ ?_
        let b' := max 0 b
        have hb'_mem : b' ∈ Ici (0 : ℝ) := le_max_left 0 b
        have hb'_lt : b' < τOf t := max_lt
          (by have h0 := hτOf_strictMono self_mem_Ici ht ht_gt; rwa [hτOf_init] at h0) hb
        have hTb'_le : 0 ≤ T b' := hT_init ▸ hT_strictMono.monotoneOn self_mem_Ici hb'_mem hb'_mem
        have hTb'_lt : T b' < t := by
          rw [← hT_τOf t ht]; exact hT_strictMono hb'_mem (hτOf_mem t ht) hb'_lt
        refine ⟨T b', ⟨hTb'_le, hTb'_lt.le⟩, ?_⟩
        rw [hτOf_T b' hb'_mem]; exact ⟨le_max_right 0 b, hb'_lt⟩
      exact (continuousAt_iff_continuous_left_right.mpr ⟨hleft, hright⟩).continuousWithinAt
  have hτOf_deriv : ∀ t ∈ Ici (0 : ℝ),
      HasDerivWithinAt τOf (fRes (τOf t)) (Ici 0) t := fun t ht ↦ by
    have hτt := hτOf_mem t ht
    have hmap : MapsTo τOf (Ici 0) (Ici 0) := fun u hu ↦ hτOf_mem u hu
    have hslope := hasDerivWithinAt_iff_tendsto_slope.mp (hT_deriv (τOf t) hτt)
    have hne : ∀ u ∈ Ici (0 : ℝ) \ {t}, τOf u ≠ τOf t := fun u hu heq ↦
      hu.2 (hτOf_strictMono.injOn hu.1 ht heq)
    have hcomp : Tendsto (fun u ↦ slope T (τOf t) (τOf u)) (𝓝[Ici 0 \ {t}] t)
        (𝓝 (fRes (τOf t))⁻¹) := hslope.comp <| tendsto_nhdsWithin_iff.mpr
      ⟨(hτOf_cont t ht).mono_left (nhdsWithin_mono t sdiff_subset),
        eventually_nhdsWithin_of_forall fun u hu ↦ ⟨hmap hu.1, hne u hu⟩⟩
    have hinv : Tendsto (slope τOf t) (𝓝[Ici 0 \ {t}] t) (𝓝 (fRes (τOf t))) := by
      have hi := (by simpa only [inv_inv] using hcomp.inv₀ (inv_ne_zero (hfRes_pos _).ne'))
      refine hi.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with u hu
      have hne1 : τOf u - τOf t ≠ 0 := sub_ne_zero.mpr (hne u hu)
      have hut : u - t ≠ 0 := sub_ne_zero.mpr hu.2
      rw [slope_def_field, slope_def_field, hT_τOf u hu.1, hT_τOf t ht]
      field_simp [hne1, hut]
    exact hasDerivWithinAt_iff_tendsto_slope.mpr hinv
  let x : ℝ → EuclideanSpace ℝ (Fin 1) := xr ∘ τOf
  let w : ℝ → Fin 1 → ℝ := wr ∘ τOf
  let y : ℝ → Fin 1 → ℝ := yr ∘ τOf
  let f : ℝ → ℝ := fRes ∘ τOf
  have haut : IsAutonomousSol c l 0 x w y f := fun t ht ↦ by
    have hτ := hτOf_mem t ht
    have hmap : MapsTo τOf (Ici 0) (Ici 0) := fun u hu ↦ hτOf_mem u hu
    have hτd := hτOf_deriv t ht
    obtain ⟨hxd, hwd, hyd, hsph⟩ := hres (τOf t) hτ
    refine ⟨?_, fun r ↦ ?_, fun i ↦ ?_, ?_, hsph⟩
    · exact (hxd.scomp t hτd hmap).congr_deriv rfl
    · exact ((hwd r).comp t hτd hmap).congr_deriv rfl
    · exact ((hyd i).comp t hτd hmap).congr_deriv rfl
    · refine ((hfRes_deriv (τOf t) hτ).comp t hτd hmap).congr_deriv ?_
      dsimp only [x, w, f, Function.comp_apply]; ring
  have hf0 : f 0 = 1 := by simp [f, fRes, hτOf_init]
  have hf_pos : ∀ t ∈ Ici (0 : ℝ), 0 < f t := fun t _ ↦ hfRes_pos (τOf t)
  have hbd : ∀ t ∈ Ici (0 : ℝ), x t 0 ∈ Icc (-1) 1 ∧ w t 0 ∈ Icc (-1) 1 ∧ y t 0 ∈ Ioc 0 1 :=
    fun t ht ↦ by
    have h1 := norm_le_one_of_xiAut_add_sq_eq_one (haut t ht).2.2.2.2
    have hx_le : x t 0 ∈ Icc (-1) 1 := by
      have hsq : (x t 0) ^ 2 ≤ ‖x t‖ ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_one]
      exact abs_le_of_sq_le_sq' (hsq.trans (by nlinarith [h1.1, norm_nonneg (x t)])) zero_le_one
    have hw_le : |w t 0| ≤ 1 := h1.2.1 0
    have hy_le : |y t 0| ≤ 1 := h1.2.2.1 0
    exact ⟨hx_le, abs_le.mp hw_le,
      ⟨hyr_pos (τOf t) (hτOf_mem t ht), (abs_le.mp hy_le).2⟩⟩
  let t₁ : ℝ := T τ₁
  have ht₁_pos : 0 < t₁ := by
    rw [← hT_init]
    exact hT_strictMono self_mem_Ici hτ₁_pos.le hτ₁_pos
  have hx_t₁ : x t₁ = 0 := by
    ext a; fin_cases a
    change xr (τOf (T τ₁)) 0 = 0
    rw [hτOf_T τ₁ hτ₁_pos.le]
    exact hτ₁_eq
  have hw_t₁ : w t₁ = 0 := by
    ext r; fin_cases r
    change wr (τOf (T τ₁)) 0 = 0
    rw [hτOf_T τ₁ hτ₁_pos.le]
    exact hwr_zero τ₁ hτ₁_pos.le
  have hdf_t₁ : derivWithin f (Ici 0) t₁ = 0 := by
    have hd := (haut t₁ ht₁_pos.le).2.2.2.1.derivWithin (uniqueDiffOn_Ici 0 t₁ ht₁_pos.le)
    rw [hd, xiAut_def, hx_t₁, hw_t₁]
    simp
  refine ⟨hch_pos, x, w, y, f, haut, hf0, hf_pos, hbd, t₁, ht₁_pos, hx_t₁, hw_t₁, hdf_t₁, ?_⟩
  intro hneg
  linarith [hneg t₁ ht₁_pos]

end AppA1CorollaryErratum

section Lemma3Erratum

/-- Counterexample to unguarded Appendix A.2.2 Lemma 3: an explicit constant `n = 2, m = 2, p = 3`
solution satisfying every standing and Lemma-3 hypothesis (`0 < ‖chMinimal c‖`, `c ≥ 0`, `lam ≥ 0`,
`rank c = rank lam = 2`, `lInv * couplingMatrix lam = 1`, `∀ r, 0 ≤ alignMinProj c lInv r`,
`∀ r, 0 < wStar r`, `∀ i, 0 < yStar i`, `IsRescaledSol`, and `IsAutonomousSol` with `f 0 = 1`),
for which `(couplingMatrix lam * lInv) 2 0 = -1 < 0` and
`limsup (∑ a, x_a * lInv_{a,0}) = 1 / 2 > 1 / 8 = alignMaxProj c lInv 0`. -/
theorem erratum_lemma3_counterexample :
    let c : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
      ![WithLp.toLp 2 ![1, 7 / 8], WithLp.toLp 2 ![1, 15 / 16]]
    let lam : Fin 3 → EuclideanSpace ℝ (Fin 2) :=
      ![WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![1, 1], WithLp.toLp 2 ![1, 2]]
    let lInv : Matrix (Fin 2) (Fin 3) ℝ := !![1, 0, 0; -1, 1, 0]
    let xStar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 2, 0]
    let wStar : Fin 3 → ℝ := ![1 / 8, 1 / 8, Real.sqrt (7 / 32)]
    let yStar : Fin 2 → ℝ := ![1 / 2, 1 / 2]
    let f : ℝ → ℝ := fun t ↦ (1 / 2 * t + 1)⁻¹
    0 < ‖chMinimal c‖ ∧
      (∀ i a, 0 ≤ c i a) ∧
      (∀ r a, 0 ≤ lam r a) ∧
      (couplingMatrix c).rank = 2 ∧
      (couplingMatrix lam).rank = 2 ∧
      lInv * couplingMatrix lam = 1 ∧
      (∀ r, 0 ≤ alignMinProj c lInv r) ∧
      (∀ r, 0 < wStar r) ∧
      (∀ i, 0 < yStar i) ∧
      IsRescaledSol c lam 0 (fun _ ↦ xStar) (fun _ ↦ wStar) (fun _ ↦ yStar) ∧
      f 0 = 1 ∧
      (∀ t ∈ Ici (0 : ℝ), 0 < f t) ∧
      IsAutonomousSol c lam 0 (fun _ ↦ xStar) (fun _ ↦ wStar) (fun _ ↦ yStar) f ∧
      (couplingMatrix lam * lInv) 2 0 = -1 ∧
      alignMaxProj c lInv 0 = 1 / 8 ∧
      limsup (fun _ : ℝ ↦ ∑ a : Fin 2, xStar a * lInv a 0) atTop = 1 / 2 ∧
      ¬ (limsup (fun _ : ℝ ↦ ∑ a : Fin 2, xStar a * lInv a 0) atTop ≤
          alignMaxProj c lInv 0) := by
  intro c lam lInv xStar wStar yStar f
  have hch_pos : 0 < ‖chMinimal c‖ := by
    let S : Set (EuclideanSpace ℝ (Fin 2)) := {v | v 0 = 1}
    have hconv : Convex ℝ S := fun u hu v hv α β _ _ hsum ↦ by
      change u 0 = 1 at hu
      change v 0 = 1 at hv
      change (α • u + β • v) 0 = 1
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hu, hv]
      linear_combination hsum
    have hsub : Set.range c ⊆ S := by
      rintro _ ⟨i, rfl⟩; fin_cases i <;> simp [S, c]
    have hmem : chMinimal c 0 = 1 :=
      convexHull_min hsub hconv (chMinimal_mem (by decide) c)
    have hsq : 1 ≤ ‖chMinimal c‖ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, hmem]
      nlinarith [sq_nonneg (chMinimal c 1)]
    nlinarith [norm_nonneg (chMinimal c)]
  have hc_nn : ∀ i a, 0 ≤ c i a := fun i a ↦ by
    fin_cases i <;> fin_cases a <;> simp [c] <;> norm_num
  have hlam_nn : ∀ r a, 0 ≤ lam r a := fun r a ↦ by
    fin_cases r <;> fin_cases a <;> simp [lam]
  have hlInv : lInv * couplingMatrix lam = 1 := by
    ext a b; fin_cases a <;> fin_cases b <;>
      simp [lInv, lam, Matrix.mul_apply, Fin.sum_univ_three]
  have hrank_c : (couplingMatrix c).rank = 2 := by
    let cInv : Matrix (Fin 2) (Fin 2) ℝ := !![15, -14; -16, 16]
    have hcInv : cInv * couplingMatrix c = 1 := by
      ext a b; fin_cases a <;> fin_cases b <;>
        simp [cInv, c, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
    have h2 : 2 ≤ (couplingMatrix c).rank := by
      calc (2 : ℕ) = (1 : Matrix (Fin 2) (Fin 2) ℝ).rank := by simp [Matrix.rank_one]
        _ = (cInv * couplingMatrix c).rank := by rw [hcInv]
        _ ≤ (couplingMatrix c).rank := Matrix.rank_mul_le_right cInv (couplingMatrix c)
    exact le_antisymm (by simpa using (couplingMatrix c).rank_le_width) h2
  have hrank_lam : (couplingMatrix lam).rank = 2 := by
    have h2 : 2 ≤ (couplingMatrix lam).rank := by
      calc (2 : ℕ) = (1 : Matrix (Fin 2) (Fin 2) ℝ).rank := by simp [Matrix.rank_one]
        _ = (lInv * couplingMatrix lam).rank := by rw [hlInv]
        _ ≤ (couplingMatrix lam).rank := Matrix.rank_mul_le_right lInv (couplingMatrix lam)
    exact le_antisymm (by simpa using (couplingMatrix lam).rank_le_width) h2
  have hq : ∀ r, 0 ≤ alignMinProj c lInv r := fun r ↦ by
    have : Nonempty (Fin 2) := ⟨0⟩
    have hdef : alignMinProj c lInv r = Finset.univ.inf' Finset.univ_nonempty
        (fun i : Fin 2 ↦ ∑ a : Fin 2, c i a * lInv a r) :=
      dite_eq_left (by decide)
    rw [hdef, Finset.le_inf'_iff]
    intro i _
    fin_cases r <;> fin_cases i <;> simp [c, lInv, Fin.sum_univ_two] <;> norm_num
  have hw_pos : ∀ r, 0 < wStar r := fun r ↦ by
    fin_cases r <;> simp [wStar]
  have hy_pos : ∀ i, 0 < yStar i := fun i ↦ by
    fin_cases i <;> simp [yStar]
  have hw0_eq : wStar 0 = 1 / 8 := rfl
  have hw1_eq : wStar 1 = 1 / 8 := rfl
  have hw2_sq : wStar 2 ^ 2 = 7 / 32 := by
    simp only [wStar, Matrix.cons_val_two]
    exact Real.sq_sqrt (by norm_num)
  have hres : IsRescaledSol c lam 0 (fun _ ↦ xStar) (fun _ ↦ wStar) (fun _ ↦ yStar) := by
    intro t _
    have hx0 : -(∑ i : Fin 2, yStar i ^ 2) • xStar + ∑ i : Fin 2, yStar i ^ 2 • c i -
        ∑ r : Fin 3, wStar r ^ 2 • lam r = 0 := by
      ext a; fin_cases a
      · simp [xStar, yStar, c, lam, Fin.sum_univ_two, Fin.sum_univ_three, hw0_eq, hw1_eq, hw2_sq]
        norm_num
      · simp [xStar, yStar, c, lam, Fin.sum_univ_two, Fin.sum_univ_three, hw0_eq, hw1_eq, hw2_sq]
        norm_num
    have hw0 : ∀ r : Fin 3, (-(∑ i : Fin 2, yStar i ^ 2) + ⟪lam r, xStar⟫) * wStar r = 0 :=
      fun r ↦ by
      fin_cases r <;>
        simp [yStar, lam, xStar, PiLp.inner_apply, Fin.sum_univ_two] <;> norm_num
    have hy0 : ∀ i : Fin 2, (1 - ∑ j : Fin 2, yStar j ^ 2 - ⟪c i, xStar⟫) * yStar i = 0 :=
      fun i ↦ by
      fin_cases i <;>
        simp [yStar, c, xStar, PiLp.inner_apply, Fin.sum_univ_two] <;> norm_num
    have hsph : xiAut xStar wStar + ∑ i : Fin 2, yStar i ^ 2 = 1 := by
      rw [xiAut_def, EuclideanSpace.real_norm_sq_eq]
      simp [xStar, yStar, Fin.sum_univ_two, Fin.sum_univ_three, hw0_eq, hw1_eq, hw2_sq]
      norm_num
    refine ⟨by simpa only [hx0] using hasDerivWithinAt_const t (Ici 0) xStar,
      fun r ↦ by simpa only [hw0 r] using hasDerivWithinAt_const t (Ici 0) (wStar r),
      fun i ↦ by simpa only [hy0 i] using hasDerivWithinAt_const t (Ici 0) (yStar i),
      hsph⟩
  have hf0 : f 0 = 1 := by simp [f]
  have hf_pos : ∀ t ∈ Ici (0 : ℝ), 0 < f t := fun t ht ↦
    inv_pos.mpr (by linarith [mem_Ici.mp ht])
  have haut : IsAutonomousSol c lam 0 (fun _ ↦ xStar) (fun _ ↦ wStar) (fun _ ↦ yStar) f := by
    intro t ht
    obtain ⟨hxd, hwd, hyd, hsph⟩ := hres t ht
    have hden_pos : 0 < 1 / 2 * t + 1 := by linarith [mem_Ici.mp ht]
    have hlin : HasDerivWithinAt (fun s ↦ 1 / 2 * s + 1) (1 / 2) (Ici 0) t := by
      simpa only [mul_one] using
        (((hasDerivAt_id' t).const_mul (1 / 2)).add_const 1).hasDerivWithinAt
    have hfd : HasDerivWithinAt f (-xiAut xStar wStar * f t ^ 2) (Ici 0) t := by
      refine (hlin.inv hden_pos.ne').congr_deriv ?_
      have hxi : xiAut xStar wStar = 1 / 2 := by
        rw [xiAut_def, EuclideanSpace.real_norm_sq_eq]
        simp [xStar, Fin.sum_univ_two, Fin.sum_univ_three, hw0_eq, hw1_eq, hw2_sq]
        norm_num
      rw [hxi]; dsimp only [f]; field_simp [hden_pos.ne']
    have h0_x : f t • (-(∑ i : Fin 2, yStar i ^ 2) • xStar +
        ∑ i : Fin 2, yStar i ^ 2 • c i - ∑ r : Fin 3, wStar r ^ 2 • lam r) = 0 := by
      have h := (uniqueDiffOn_Ici 0 t ht).eq_deriv (Ici 0) hxd (hasDerivWithinAt_const t (Ici 0) _)
      rw [h, smul_zero]
    have h0_w : ∀ r : Fin 3, (-(∑ i : Fin 2, yStar i ^ 2) + ⟪lam r, xStar⟫) * wStar r * f t = 0 :=
      fun r ↦ by
      have h := (uniqueDiffOn_Ici 0 t ht).eq_deriv (Ici 0) (hwd r)
        (hasDerivWithinAt_const t (Ici 0) _)
      rw [h, zero_mul]
    have h0_y : ∀ i : Fin 2, (1 - ∑ j : Fin 2, yStar j ^ 2 - ⟪c i, xStar⟫) * yStar i * f t = 0 :=
      fun i ↦ by
      have h := (uniqueDiffOn_Ici 0 t ht).eq_deriv (Ici 0) (hyd i)
        (hasDerivWithinAt_const t (Ici 0) _)
      rw [h, zero_mul]
    refine ⟨by simpa only [h0_x] using hasDerivWithinAt_const t (Ici 0) xStar,
      fun r ↦ by simpa only [h0_w r] using hasDerivWithinAt_const t (Ici 0) (wStar r),
      fun i ↦ by simpa only [h0_y i] using hasDerivWithinAt_const t (Ici 0) (yStar i),
      hfd, hsph⟩
  have hneg_entry : (couplingMatrix lam * lInv) 2 0 = -1 := by
    simp [lam, lInv, Matrix.mul_apply, Fin.sum_univ_two]; norm_num
  have hQ0 : alignMaxProj c lInv 0 = 1 / 8 := by
    have : Nonempty (Fin 2) := ⟨0⟩
    refine le_antisymm ?_ ?_
    · have hdef : alignMaxProj c lInv 0 = Finset.univ.sup' Finset.univ_nonempty
          (fun i : Fin 2 ↦ ∑ a : Fin 2, c i a * lInv a 0) :=
        dite_eq_left (by decide)
      rw [hdef, Finset.sup'_le_iff]
      intro i _; fin_cases i <;> simp [c, lInv, Fin.sum_univ_two] <;> norm_num
    · have h0 := le_alignMaxProj c lInv 0 0
      simp [c, lInv, Fin.sum_univ_two] at h0
      linarith
  have hdot : ∑ a : Fin 2, xStar a * lInv a 0 = 1 / 2 := by
    simp [xStar, lInv, Fin.sum_univ_two]
  have hlimsup : limsup (fun _ : ℝ ↦ ∑ a : Fin 2, xStar a * lInv a 0) atTop = 1 / 2 := by
    simp only [hdot, limsup_const]
  refine ⟨hch_pos, hc_nn, hlam_nn, hrank_c, hrank_lam, hlInv, hq, hw_pos, hy_pos, hres,
    hf0, hf_pos, haut, hneg_entry, hQ0, hlimsup, ?_⟩
  rw [hlimsup, hQ0]
  norm_num

end Lemma3Erratum

section Lemma6Erratum

/-- Counterexample (a) to unguarded Appendix A.2.4 Lemma 6: even for `n = m = p = 1` with a
two-sided inverse `lInv * couplingMatrix l = 1` and `critYStarSq > 0`, `critWStarSq` can be
strictly negative (`-1 / 2 < 0`), preventing any real critical point. -/
theorem erratum_lemma6_neg_w_sq_witness :
    let c : Fin 1 → EuclideanSpace ℝ (Fin 1) := ![WithLp.toLp 2 ![1 / 2]]
    let l : Fin 1 → EuclideanSpace ℝ (Fin 1) := ![WithLp.toLp 2 ![1 / 2]]
    let lInv : Matrix (Fin 1) (Fin 1) ℝ := !![2]
    0 < ‖chMinimal c‖ ∧
      lInv * couplingMatrix l = 1 ∧
      couplingMatrix l * lInv = 1 ∧
      0 < 1 + ∑ a : Fin 1, ∑ r : Fin 1, c 0 a * lInv a r ∧
      0 < critYStarSq c lInv 0 ∧
      critWStarSq c lInv 0 0 = -(1 / 2) ∧
      critWStarSq c lInv 0 0 < 0 ∧
      ¬ ∃ wStar : Fin 1 → ℝ, ∀ r : Fin 1, (wStar r) ^ 2 = critWStarSq c lInv 0 r := by
  intro c l lInv
  have hch : 0 < ‖chMinimal c‖ := by
    have hce : c = fun _ : Fin 1 ↦ WithLp.toLp 2 ![1 / 2] := funext fun i ↦ by fin_cases i; rfl
    rw [hce, chMinimal_singleton, EuclideanSpace.norm_eq]
    simp
  have hl1 : lInv * couplingMatrix l = 1 := by
    ext a b; fin_cases a; fin_cases b; simp [l, lInv, Matrix.mul_apply]
  have hl2 : couplingMatrix l * lInv = 1 := by
    ext r s; fin_cases r; fin_cases s; simp [l, lInv, Matrix.mul_apply]
  have hden : 0 < 1 + ∑ a : Fin 1, ∑ r : Fin 1, c 0 a * lInv a r := by
    simp [c, lInv]
  have hy : 0 < critYStarSq c lInv 0 := critYStarSq_pos hden
  have hw : critWStarSq c lInv 0 0 = -(1 / 2) := by
    rw [critWStarSq_def, Fin.sum_univ_one, critXStar_apply, critYStarSq_def]
    simp [c, lInv]; norm_num
  refine ⟨hch, hl1, hl2, hden, hy, hw, by rw [hw]; norm_num, ?_⟩
  rintro ⟨wStar, hwStar⟩
  have h0 := hwStar 0
  rw [hw] at h0
  nlinarith [sq_nonneg (wStar 0)]

/-- Counterexample (b) to unguarded Appendix A.2.4 Lemma 6: even for `n = m = p = 1` with a
two-sided inverse, if `1 + ∑ a r, c iStar a * lInv a r < 0`, then `critYStarSq < 0`, preventing
any real critical point. -/
theorem erratum_lemma6_neg_y_sq_witness :
    let c : Fin 1 → EuclideanSpace ℝ (Fin 1) := ![WithLp.toLp 2 ![-1]]
    let l : Fin 1 → EuclideanSpace ℝ (Fin 1) := ![WithLp.toLp 2 ![1 / 2]]
    let lInv : Matrix (Fin 1) (Fin 1) ℝ := !![2]
    0 < ‖chMinimal c‖ ∧
      lInv * couplingMatrix l = 1 ∧
      couplingMatrix l * lInv = 1 ∧
      1 + ∑ a : Fin 1, ∑ r : Fin 1, c 0 a * lInv a r = -1 ∧
      critYStarSq c lInv 0 = -1 ∧
      critYStarSq c lInv 0 < 0 ∧
      ¬ ∃ yStar : Fin 1 → ℝ, (yStar 0) ^ 2 = critYStarSq c lInv 0 := by
  intro c l lInv
  have hch : 0 < ‖chMinimal c‖ := by
    have hce : c = fun _ : Fin 1 ↦ WithLp.toLp 2 ![-1] := funext fun i ↦ by fin_cases i; rfl
    rw [hce, chMinimal_singleton, EuclideanSpace.norm_eq]
    simp
  have hl1 : lInv * couplingMatrix l = 1 := by
    ext a b; fin_cases a; fin_cases b; simp [l, lInv, Matrix.mul_apply]
  have hl2 : couplingMatrix l * lInv = 1 := by
    ext r s; fin_cases r; fin_cases s; simp [l, lInv, Matrix.mul_apply]
  have hden : 1 + ∑ a : Fin 1, ∑ r : Fin 1, c 0 a * lInv a r = -1 := by
    simp [c, lInv]; norm_num
  have hy : critYStarSq c lInv 0 = -1 := by
    rw [critYStarSq_def, hden]; norm_num
  refine ⟨hch, hl1, hl2, hden, hy, by rw [hy]; norm_num, ?_⟩
  rintro ⟨yStar, hyStar⟩
  rw [hy] at hyStar
  nlinarith [sq_nonneg (yStar 0)]

/-- Counterexample (c) to unguarded Appendix A.2.4 Lemma 6: when `p = 1 < n = 2` with a right
inverse `couplingMatrix l * lInv = 1` (hence `lInv * couplingMatrix l ≠ 1`), both `critYStarSq > 0`
and `critWStarSq ≥ 0` hold and satisfy the sphere constraint, yet the ansatz fails the
`x`-equilibrium equation (`¬ IsRescaledSol`). -/
theorem erratum_lemma6_rect_p_lt_n_witness :
    let c : Fin 1 → EuclideanSpace ℝ (Fin 2) := ![WithLp.toLp 2 ![2, 0]]
    let l : Fin 1 → EuclideanSpace ℝ (Fin 2) := ![WithLp.toLp 2 ![1, 1]]
    let lInv : Matrix (Fin 2) (Fin 1) ℝ := !![1; 0]
    0 < ‖chMinimal c‖ ∧
      couplingMatrix l * lInv = 1 ∧
      lInv * couplingMatrix l ≠ 1 ∧
      critYStarSq c lInv 0 = 1 / 3 ∧
      critWStarSq c lInv 0 0 = 5 / 9 ∧
      0 < critYStarSq c lInv 0 ∧
      (∀ r : Fin 1, 0 ≤ critWStarSq c lInv 0 r) ∧
      ¬ IsRescaledSol c l 0 (fun _ ↦ critXStar c lInv 0)
        (fun _ r ↦ Real.sqrt (critWStarSq c lInv 0 r))
        (fun _ i ↦ if i = 0 then Real.sqrt (critYStarSq c lInv 0) else 0) := by
  intro c l lInv
  have hch : 0 < ‖chMinimal c‖ := by
    have hce : c = fun _ : Fin 1 ↦ WithLp.toLp 2 ![2, 0] := funext fun i ↦ by fin_cases i; rfl
    have hsq : ‖chMinimal c‖ ^ 2 = 4 := by
      rw [hce, chMinimal_singleton, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      simp; norm_num
    nlinarith [norm_nonneg (chMinimal c)]
  have hl_right : couplingMatrix l * lInv = 1 := by
    ext r s; fin_cases r; fin_cases s; simp [l, lInv, Matrix.mul_apply, Fin.sum_univ_two]
  have hl_left_ne : lInv * couplingMatrix l ≠ 1 := by
    intro h
    have h11 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 1 1) h
    simp [l, lInv, Matrix.mul_apply] at h11
  have hy : critYStarSq c lInv 0 = 1 / 3 := by
    rw [critYStarSq_def]; simp [c, lInv, Fin.sum_univ_two]; norm_num
  have hw : critWStarSq c lInv 0 0 = 5 / 9 := by
    rw [critWStarSq_def, Fin.sum_univ_two, critXStar_apply, critXStar_apply, hy]
    simp [c, lInv]; norm_num
  refine ⟨hch, hl_right, hl_left_ne, hy, hw, by rw [hy]; norm_num,
    fun r ↦ by obtain rfl : r = 0 := Subsingleton.elim r 0; rw [hw]; norm_num, ?_⟩
  intro hsol
  have hzero := (uniqueDiffOn_Ici (0 : ℝ) 0 self_mem_Ici).eq_deriv (Ici 0)
    (hsol.hasDerivWithinAt_x self_mem_Ici) (hasDerivWithinAt_const 0 (Ici 0) _)
  have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hzero
  simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply,
    Fin.sum_univ_one, ↓reduceIte] at h1
  rw [Real.sq_sqrt (by rw [hy]; norm_num), Real.sq_sqrt (by rw [hw]; norm_num),
    critXStar_apply, hy, hw] at h1
  simp [c, l, lInv] at h1

/-- Counterexample (d) to unguarded Appendix A.2.4 Lemma 6 (`main.tex:1130-1146`): when
`p = 2 > n = 1` with a genuine left inverse `lInv * couplingMatrix l = 1` (literally matching the
left-inverse hypothesis of `main.tex:1146`), full column rank `(couplingMatrix l).rank = 1`,
`critYStarSq = 1 / 4 > 0`, `critWStarSq 0 = 61 / 128 > 0`, and `critWStarSq 1 = 61 / 256 > 0`,
the sphere constraint holds yet `couplingMatrix l * lInv ≠ 1` and the `w`-equilibrium equation
fails (`¬ IsRescaledSol`). -/
theorem erratum_lemma6_rect_p_gt_n_witness :
    let c : Fin 1 → EuclideanSpace ℝ (Fin 1) := ![WithLp.toLp 2 ![4]]
    let l : Fin 2 → EuclideanSpace ℝ (Fin 1) := ![WithLp.toLp 2 ![1], WithLp.toLp 2 ![2]]
    let lInv : Matrix (Fin 1) (Fin 2) ℝ := !![1 / 2, 1 / 4]
    0 < ‖chMinimal c‖ ∧
      (couplingMatrix l).rank = 1 ∧
      lInv * couplingMatrix l = 1 ∧
      couplingMatrix l * lInv ≠ 1 ∧
      critYStarSq c lInv 0 = 1 / 4 ∧
      critWStarSq c lInv 0 0 = 61 / 128 ∧
      critWStarSq c lInv 0 1 = 61 / 256 ∧
      0 < critYStarSq c lInv 0 ∧
      (∀ r : Fin 2, 0 < critWStarSq c lInv 0 r) ∧
      ¬ IsRescaledSol c l 0 (fun _ ↦ critXStar c lInv 0)
        (fun _ r ↦ Real.sqrt (critWStarSq c lInv 0 r))
        (fun _ i ↦ if i = 0 then Real.sqrt (critYStarSq c lInv 0) else 0) := by
  intro c l lInv
  have hch : 0 < ‖chMinimal c‖ := by
    have hce : c = fun _ : Fin 1 ↦ WithLp.toLp 2 ![4] := funext fun i ↦ by fin_cases i; rfl
    rw [hce, chMinimal_singleton, EuclideanSpace.norm_eq]
    simp
  have hl_left : lInv * couplingMatrix l = 1 := by
    ext a b; fin_cases a; fin_cases b
    simp [l, lInv, Matrix.mul_apply, Fin.sum_univ_two]; norm_num
  have hrank : (couplingMatrix l).rank = 1 := by
    have h1 : 1 ≤ (couplingMatrix l).rank := by
      calc (1 : ℕ) = (1 : Matrix (Fin 1) (Fin 1) ℝ).rank := by simp [Matrix.rank_one]
        _ = (lInv * couplingMatrix l).rank := by rw [hl_left]
        _ ≤ (couplingMatrix l).rank := Matrix.rank_mul_le_right lInv (couplingMatrix l)
    exact le_antisymm (by simpa using (couplingMatrix l).rank_le_width) h1
  have hl_right_ne : couplingMatrix l * lInv ≠ 1 := by
    intro h
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) h
    simp [l, lInv, Matrix.mul_apply] at h00
  have hy : critYStarSq c lInv 0 = 1 / 4 := by
    rw [critYStarSq_def]; simp [c, lInv, Fin.sum_univ_two]; norm_num
  have hw0 : critWStarSq c lInv 0 0 = 61 / 128 := by
    rw [critWStarSq_def, Fin.sum_univ_one, critXStar_apply, hy]
    simp [c, lInv, Fin.sum_univ_two]; norm_num
  have hw1 : critWStarSq c lInv 0 1 = 61 / 256 := by
    rw [critWStarSq_def, Fin.sum_univ_one, critXStar_apply, hy]
    simp [c, lInv, Fin.sum_univ_two]; norm_num
  refine ⟨hch, hrank, hl_left, hl_right_ne, hy, hw0, hw1, by rw [hy]; norm_num,
    fun r ↦ by fin_cases r <;> [change 0 < critWStarSq c lInv 0 0;
      change 0 < critWStarSq c lInv 0 1] <;> [rw [hw0]; rw [hw1]] <;> norm_num, ?_⟩
  intro hsol
  have hzero := (uniqueDiffOn_Ici (0 : ℝ) 0 self_mem_Ici).eq_deriv (Ici 0)
    (hsol.hasDerivWithinAt_w self_mem_Ici 0) (hasDerivWithinAt_const 0 (Ici 0) _)
  have hw0_pos : 0 < Real.sqrt (critWStarSq c lInv 0 0) :=
    Real.sqrt_pos.mpr (by rw [hw0]; norm_num)
  have hfac :
      -(∑ i : Fin 1, (if i = (0 : Fin 1) then Real.sqrt (critYStarSq c lInv 0) else 0) ^ 2) +
        ⟪l 0, critXStar c lInv 0⟫ = 0 :=
    (mul_eq_zero.mp hzero).resolve_right hw0_pos.ne'
  simp only [Fin.sum_univ_one, ↓reduceIte, PiLp.inner_apply, RCLike.inner_apply,
    conj_trivial] at hfac
  rw [Real.sq_sqrt (by rw [hy]; norm_num), critXStar_apply, hy] at hfac
  simp [l, lInv, Fin.sum_univ_two] at hfac
  norm_num at hfac

end Lemma6Erratum

section ExactScalingErratum

/-- Unscaled axion scaling ansatz from Section 4.1, omitting the initial-value exponential factor
`exp ((1 / 2) * κ * ⟪lam r, φ₀⟫)` present in `zetaExact`. -/
noncomputable def zetaExactUnscaled {p : ℕ} (d κ ρ : ℝ) (υ : Fin p → ℝ) (t₀ : ℝ)
    (ζ₀ : Fin p → ℝ) (t : ℝ) (r : Fin p) : ℝ :=
  ζ₀ r + (Real.sqrt (1 + ρ) / (κ * Real.sqrt ρ)) *
    (Real.sqrt (d - 2) / Real.sqrt (d - 1)) * υ r * ((t / t₀) ^ ρ - 1)

/-- Definitional equation for `zetaExactUnscaled`. -/
theorem zetaExactUnscaled_def {p : ℕ} (d κ ρ : ℝ) (υ : Fin p → ℝ) (t₀ : ℝ)
    (ζ₀ : Fin p → ℝ) (t : ℝ) (r : Fin p) :
    zetaExactUnscaled d κ ρ υ t₀ ζ₀ t r =
      ζ₀ r + (Real.sqrt (1 + ρ) / (κ * Real.sqrt ρ)) *
        (Real.sqrt (d - 2) / Real.sqrt (d - 1)) * υ r * ((t / t₀) ^ ρ - 1) := by
  rfl

/-- Counterexample to the unscaled Section 4.1 axion formula: on the `d = 4, n = m = p = 1`
witness with `φ₀ = ![1] ≠ 0`, `zetaExact` yields a genuine `IsPhysicalFLRW` solution, whereas
`zetaExactUnscaled` violates the scalar Klein–Gordon equation at `t = t₀`. -/
theorem erratum_exactScaling_unscaled_counterexample :
    let γ : Fin 1 → EuclideanSpace ℝ (Fin 1) := fun _ ↦ WithLp.toLp 2 (fun _ ↦ (3 : ℝ))
    let lam : Fin 1 → EuclideanSpace ℝ (Fin 1) := fun _ ↦ WithLp.toLp 2 (fun _ ↦ (1 : ℝ))
    let lamInv : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of (fun _ _ ↦ (1 : ℝ))
    let t₀ : ℝ := (4 : ℝ) / 9
    let φ₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ (1 : ℝ))
    let Λ : Fin 1 → ℝ := fun _ ↦ (3 : ℝ) / 4 * Real.exp 3
    let ρ : ℝ := rhoStar γ lamInv 0
    let υ : Fin 1 → ℝ := fun r ↦ Real.sqrt (upsilonStarSq 4 γ lamInv 0 r)
    0 < ‖chMinimal γ‖ ∧
      IsPhysicalFLRW 4 1 Λ γ lam t₀ (HExact 1 t₀) (phiExact 1 lamInv ρ t₀ φ₀)
        (zetaExact 4 1 lam ρ υ t₀ φ₀ 0) ∧
      ¬ IsPhysicalFLRW 4 1 Λ γ lam t₀ (HExact 1 t₀) (phiExact 1 lamInv ρ t₀ φ₀)
        (zetaExactUnscaled 4 1 ρ υ t₀ 0) := by
  intro γ lam lamInv t₀ φ₀ Λ ρ υ
  have hch : 0 < ‖chMinimal γ‖ := by
    have hsq : ‖chMinimal γ‖ ^ 2 = 9 := by
      rw [chMinimal_singleton, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_one]
      simp; norm_num
    nlinarith [norm_nonneg (chMinimal γ)]
  have hflrw : IsPhysicalFLRW 4 1 Λ γ lam t₀ (HExact 1 t₀) (phiExact 1 lamInv ρ t₀ φ₀)
      (zetaExact 4 1 lam ρ υ t₀ φ₀ 0) := exactScaling_witness_d4.1
  refine ⟨hch, hflrw, fun hunsc ↦ ?_⟩
  have hkg_true := (hflrw.2.2.2.2.2.2.2 t₀ self_mem_Ici).2.1 0
  have hkg_unsc := (hunsc.2.2.2.2.2.2.2 t₀ self_mem_Ici).2.1 0
  dsimp only at hkg_true hkg_unsc
  simp only [Fin.sum_univ_one] at hkg_true hkg_unsc
  have hsq_eq :
      (derivWithin (fun s ↦ zetaExact 4 1 lam ρ υ t₀ φ₀ 0 s 0) (Ici t₀) t₀) ^ 2 =
        (derivWithin (fun s ↦ zetaExactUnscaled 4 1 ρ υ t₀ 0 s 0) (Ici t₀) t₀) ^ 2 := by
    have hlam : lam 0 0 = 1 := by simp [lam]
    have hexp_pos : 0 < Real.exp (-1 * ⟪lam 0, phiExact 1 lamInv ρ t₀ φ₀ t₀⟫) :=
      Real.exp_pos _
    rw [hlam] at hkg_true hkg_unsc
    have hmul : (1 / 2 : ℝ) * Real.exp (-1 * ⟪lam 0, phiExact 1 lamInv ρ t₀ φ₀ t₀⟫) *
          (derivWithin (fun s ↦ zetaExact 4 1 lam ρ υ t₀ φ₀ 0 s 0) (Ici t₀) t₀) ^ 2 =
        (1 / 2 : ℝ) * Real.exp (-1 * ⟪lam 0, phiExact 1 lamInv ρ t₀ φ₀ t₀⟫) *
          (derivWithin (fun s ↦ zetaExactUnscaled 4 1 ρ υ t₀ 0 s 0) (Ici t₀) t₀) ^ 2 := by
      linarith [hkg_true, hkg_unsc]
    exact mul_left_cancel₀ (mul_ne_zero (by norm_num) hexp_pos.ne') hmul
  have hρ_eq : ρ = 1 / 3 := by dsimp only [ρ]; rw [rhoStar_def]; simp [γ, lamInv, one_div]
  have hυ_eq : υ 0 = Real.sqrt (3 / 2) := by
    dsimp only [υ]; rw [upsilonStarSq_def]; dsimp only [ρ] at hρ_eq
    rw [hρ_eq]; simp [γ, lamInv]; norm_num
  have ht₀_pos : 0 < t₀ := by dsimp only [t₀]; norm_num
  let C : ℝ := (Real.sqrt (1 + ρ) / (1 * Real.sqrt ρ)) *
    (Real.sqrt (4 - 2) / Real.sqrt (4 - 1)) * υ 0
  have hC_eq : C = 2 := by
    dsimp only [C]; rw [hρ_eq, hυ_eq, show (1 : ℝ) + 1 / 3 = 4 / 3 by norm_num,
      show (4 : ℝ) - 2 = 2 by norm_num, show (4 : ℝ) - 1 = 3 by norm_num, one_mul]
    rw [Real.sqrt_div (by norm_num), Real.sqrt_div (by norm_num), Real.sqrt_div (by norm_num)]
    have h4 : Real.sqrt 4 = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num]; simp
    rw [h4]
    have h1 : Real.sqrt 1 = 1 := Real.sqrt_one
    rw [h1]
    field_simp [(Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)).ne',
      (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne']
  have hd_unsc : HasDerivWithinAt (fun s ↦ zetaExactUnscaled 4 1 ρ υ t₀ 0 s 0)
      (C * (ρ / t₀)) (Ici t₀) t₀ := by
    have hdiv_pos : 0 < t₀ / t₀ := div_pos ht₀_pos ht₀_pos
    have hrpow := (((hasDerivAt_id' t₀).div_const t₀).rpow_const (p := ρ)
      (Or.inl hdiv_pos.ne')).sub_const 1
    have hd := (hrpow.const_mul C).hasDerivWithinAt (s := Ici t₀)
    refine (hd.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ ?_) ?_).congr_deriv ?_
    · dsimp only [C]; rw [zetaExactUnscaled_def]; simp
    · dsimp only [C]; rw [zetaExactUnscaled_def]; simp
    · rw [div_self ht₀_pos.ne', Real.one_rpow]; ring
  have hfun_scale : (fun s ↦ zetaExact 4 1 lam ρ υ t₀ φ₀ 0 s 0) =
      fun s ↦ Real.exp (1 / 2) * zetaExactUnscaled 4 1 ρ υ t₀ 0 s 0 := by
    ext s
    rw [zetaExact_def, zetaExactUnscaled_def]
    have hlam_φ : ⟪lam 0, φ₀⟫ = 1 := by rw [PiLp.inner_apply]; simp [lam, φ₀]
    simp [hlam_φ]
    ring
  have hd_true : HasDerivWithinAt (fun s ↦ zetaExact 4 1 lam ρ υ t₀ φ₀ 0 s 0)
      (Real.exp (1 / 2) * (C * (ρ / t₀))) (Ici t₀) t₀ := by
    rw [hfun_scale]; exact hd_unsc.const_mul (Real.exp (1 / 2))
  rw [hd_true.derivWithin (uniqueDiffOn_Ici t₀ t₀ self_mem_Ici),
    hd_unsc.derivWithin (uniqueDiffOn_Ici t₀ t₀ self_mem_Ici)] at hsq_eq
  have hCρ_ne : C * (ρ / t₀) ≠ 0 := by rw [hC_eq, hρ_eq]; dsimp only [t₀]; norm_num
  have hexp_sq : (Real.exp (1 / 2)) ^ 2 = Real.exp 1 := by
    rw [← Real.exp_nat_mul]; congr 1; norm_num
  have hexp1 : Real.exp 1 = 1 := by
    have h := hsq_eq
    rw [mul_pow, hexp_sq] at h
    exact mul_right_cancel₀ (pow_ne_zero 2 hCρ_ne) (by linarith)
  linarith [Real.one_lt_exp_iff.mpr zero_lt_one]

end ExactScalingErratum

section FTheoryCouplingErratum

/-- Exact canonical Kähler kinetic identity for the Appendix B.1 Calabi–Yau fourfold moduli
redefinition `κ₄ φ = √(l_a / 2) ln s` and `κ₄ ζ = √(l_a / 2) θ`, giving the canonical axion
coupling `2 √2 / √l_a` (`= 2 √(2 / l_a)`). -/
theorem ftheory_kahler_kinetic_identity {κ₄ l_a φ φDot zetaDot : ℝ}
    (hκ : 0 < κ₄) (hl : 0 < l_a) :
    let s : ℝ := Real.exp (Real.sqrt (2 / l_a) * κ₄ * φ)
    let sDot : ℝ := Real.sqrt (2 / l_a) * κ₄ * s * φDot
    let thetaDot : ℝ := Real.sqrt (2 / l_a) * κ₄ * zetaDot
    (Real.sqrt (l_a / 2) / κ₄) * Real.log s = φ ∧
      (Real.sqrt (l_a / 2) / κ₄) * (sDot / s) = φDot ∧
      (Real.sqrt (l_a / 2) / κ₄) * thetaDot = zetaDot ∧
      (l_a / (4 * κ₄ ^ 2 * s ^ 2)) * (thetaDot ^ 2 + sDot ^ 2) =
        (1 / 2 : ℝ) * φDot ^ 2 +
          (1 / 2 : ℝ) * Real.exp (-κ₄ * (2 * Real.sqrt 2 / Real.sqrt l_a) * φ) * zetaDot ^ 2 := by
  intro s sDot thetaDot
  have hs_pos : 0 < s := Real.exp_pos _
  have hprod : Real.sqrt (l_a / 2) * Real.sqrt (2 / l_a) = 1 := by
    rw [← Real.sqrt_mul (by positivity), show (l_a / 2) * (2 / l_a) = 1 by field_simp [hl.ne'],
      Real.sqrt_one]
  have hφ : (Real.sqrt (l_a / 2) / κ₄) * Real.log s = φ := by
    dsimp only [s]; rw [Real.log_exp]
    calc (Real.sqrt (l_a / 2) / κ₄) * (Real.sqrt (2 / l_a) * κ₄ * φ)
      _ = (Real.sqrt (l_a / 2) * Real.sqrt (2 / l_a)) * (κ₄ / κ₄) * φ := by ring
      _ = φ := by rw [hprod, div_self hκ.ne', one_mul, one_mul]
  have hφDot : (Real.sqrt (l_a / 2) / κ₄) * (sDot / s) = φDot := by
    dsimp only [sDot]
    calc (Real.sqrt (l_a / 2) / κ₄) * (Real.sqrt (2 / l_a) * κ₄ * s * φDot / s)
      _ = (Real.sqrt (l_a / 2) * Real.sqrt (2 / l_a)) * (κ₄ / κ₄) * (s / s) * φDot := by ring
      _ = φDot := by rw [hprod, div_self hκ.ne', div_self hs_pos.ne', one_mul, one_mul, one_mul]
  have hzetaDot : (Real.sqrt (l_a / 2) / κ₄) * thetaDot = zetaDot := by
    dsimp only [thetaDot]
    calc (Real.sqrt (l_a / 2) / κ₄) * (Real.sqrt (2 / l_a) * κ₄ * zetaDot)
      _ = (Real.sqrt (l_a / 2) * Real.sqrt (2 / l_a)) * (κ₄ / κ₄) * zetaDot := by ring
      _ = zetaDot := by rw [hprod, div_self hκ.ne', one_mul, one_mul]
  have hkin : (l_a / (4 * κ₄ ^ 2 * s ^ 2)) * (thetaDot ^ 2 + sDot ^ 2) =
      (1 / 2 : ℝ) * φDot ^ 2 +
        (1 / 2 : ℝ) * Real.exp (-κ₄ * (2 * Real.sqrt 2 / Real.sqrt l_a) * φ) * zetaDot ^ 2 := by
    have hsqrt_div : 2 * Real.sqrt 2 / Real.sqrt l_a = 2 * Real.sqrt (2 / l_a) := by
      rw [Real.sqrt_div zero_le_two]; ring
    have hexp_inv : Real.exp (-κ₄ * (2 * Real.sqrt 2 / Real.sqrt l_a) * φ) = (s ^ 2)⁻¹ := by
      rw [hsqrt_div, show -κ₄ * (2 * Real.sqrt (2 / l_a)) * φ =
          -(((2 : ℕ) : ℝ) * (Real.sqrt (2 / l_a) * κ₄ * φ)) by norm_num; ring,
        Real.exp_neg]
      dsimp only [s]
      rw [Real.exp_nat_mul]
    have hsq_r : Real.sqrt (2 / l_a) ^ 2 = 2 / l_a := Real.sq_sqrt (div_nonneg zero_le_two hl.le)
    rw [hexp_inv]
    dsimp only [sDot, thetaDot]
    simp_rw [mul_pow, hsq_r]
    field_simp [hκ.ne', hl.ne', hs_pos.ne']
    ring
  exact ⟨hφ, hφDot, hzetaDot, hkin⟩

/-- Counterexample to Appendix B.1 (`2 * √(2 * l_a)`): for any `l_a > 0` with `l_a ≠ 1`
(specifically `l_a = 2`, giving `2 ≠ 4`), the exact canonical axion coupling `2 √2 / √l_a` differs
from `2 √(2 l_a)`, and substituting `2 √(2 l_a)` violates the Kähler kinetic identity whenever
`κ₄ > 0`, `φ ≠ 0`, and `zetaDot ≠ 0`. -/
theorem erratum_ftheory_couplings_ne :
    (∀ {l_a : ℝ}, 0 < l_a → l_a ≠ 1 →
      2 * Real.sqrt 2 / Real.sqrt l_a = 2 * Real.sqrt (2 / l_a) ∧
        2 * Real.sqrt 2 / Real.sqrt l_a ≠ 2 * Real.sqrt (2 * l_a)) ∧
    (2 * Real.sqrt 2 / Real.sqrt 2 = 2 ∧ 2 * Real.sqrt (2 * 2) = 4 ∧ (2 : ℝ) ≠ 4) ∧
    (∀ {κ₄ l_a φ φDot zetaDot : ℝ}, 0 < κ₄ → 0 < l_a → l_a ≠ 1 → φ ≠ 0 → zetaDot ≠ 0 →
      let s : ℝ := Real.exp (Real.sqrt (2 / l_a) * κ₄ * φ)
      let sDot : ℝ := Real.sqrt (2 / l_a) * κ₄ * s * φDot
      let thetaDot : ℝ := Real.sqrt (2 / l_a) * κ₄ * zetaDot
      (l_a / (4 * κ₄ ^ 2 * s ^ 2)) * (thetaDot ^ 2 + sDot ^ 2) ≠
        (1 / 2 : ℝ) * φDot ^ 2 +
          (1 / 2 : ℝ) * Real.exp (-κ₄ * (2 * Real.sqrt (2 * l_a)) * φ) * zetaDot ^ 2) ∧
    (∀ {l_a φ φDot zetaDot : ℝ}, 0 < l_a → l_a ≠ 1 → φ ≠ 0 → zetaDot ≠ 0 →
      let s : ℝ := Real.exp (Real.sqrt (2 / l_a) * φ)
      let sDot : ℝ := Real.sqrt (2 / l_a) * s * φDot
      let thetaDot : ℝ := Real.sqrt (2 / l_a) * zetaDot
      (l_a / (4 * s ^ 2)) * (thetaDot ^ 2 + sDot ^ 2) ≠
        (1 / 2 : ℝ) * φDot ^ 2 +
          (1 / 2 : ℝ) * Real.exp (-(2 * Real.sqrt (2 * l_a)) * φ) * zetaDot ^ 2) := by
  have hne : ∀ {l_a : ℝ}, 0 < l_a → l_a ≠ 1 →
      2 * Real.sqrt 2 / Real.sqrt l_a = 2 * Real.sqrt (2 / l_a) ∧
        2 * Real.sqrt 2 / Real.sqrt l_a ≠ 2 * Real.sqrt (2 * l_a) := fun {l_a} hl hne1 ↦ by
    have heq : 2 * Real.sqrt 2 / Real.sqrt l_a = 2 * Real.sqrt (2 / l_a) := by
      rw [Real.sqrt_div zero_le_two]; ring
    refine ⟨heq, fun hc ↦ ?_⟩
    rw [heq] at hc
    have hsq := congrArg (· ^ 2) (by linarith : Real.sqrt (2 / l_a) = Real.sqrt (2 * l_a))
    rw [Real.sq_sqrt (div_nonneg zero_le_two hl.le),
      Real.sq_sqrt (mul_nonneg zero_le_two hl.le)] at hsq
    have hl2 : l_a ^ 2 = 1 := by
      have : 2 = 2 * l_a ^ 2 := by
        calc (2 : ℝ) = (2 / l_a) * l_a := by field_simp [hl.ne']
          _ = (2 * l_a) * l_a := by rw [hsq]
          _ = 2 * l_a ^ 2 := by ring
      linarith
    have : (l_a - 1) * (l_a + 1) = 0 := by linear_combination hl2
    rcases mul_eq_zero.mp this with h1 | h1
    · exact hne1 (by linarith)
    · linarith
  have h2 : 2 * Real.sqrt 2 / Real.sqrt 2 = 2 ∧ 2 * Real.sqrt (2 * 2) = 4 ∧ (2 : ℝ) ≠ 4 := by
    have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
    have h4 : Real.sqrt (2 * 2) = 2 := by rw [show (2 * 2 : ℝ) = 2 ^ 2 by norm_num]; simp
    exact ⟨by field_simp [hs2], by rw [h4]; norm_num, by norm_num⟩
  have hkin : ∀ {κ₄ l_a φ φDot zetaDot : ℝ}, 0 < κ₄ → 0 < l_a → l_a ≠ 1 → φ ≠ 0 → zetaDot ≠ 0 →
      let s : ℝ := Real.exp (Real.sqrt (2 / l_a) * κ₄ * φ)
      let sDot : ℝ := Real.sqrt (2 / l_a) * κ₄ * s * φDot
      let thetaDot : ℝ := Real.sqrt (2 / l_a) * κ₄ * zetaDot
      (l_a / (4 * κ₄ ^ 2 * s ^ 2)) * (thetaDot ^ 2 + sDot ^ 2) ≠
        (1 / 2 : ℝ) * φDot ^ 2 +
          (1 / 2 : ℝ) * Real.exp (-κ₄ * (2 * Real.sqrt (2 * l_a)) * φ) * zetaDot ^ 2 := by
    intro κ₄ l_a φ φDot zetaDot hκ hl hne1 hφ hζ s sDot thetaDot heq
    have hid := (ftheory_kahler_kinetic_identity (φ := φ) (φDot := φDot) (zetaDot := zetaDot)
      hκ hl).2.2.2
    have hexp_eq : Real.exp (-κ₄ * (2 * Real.sqrt 2 / Real.sqrt l_a) * φ) =
        Real.exp (-κ₄ * (2 * Real.sqrt (2 * l_a)) * φ) := by
      have h1 : (1 / 2 : ℝ) * Real.exp (-κ₄ * (2 * Real.sqrt 2 / Real.sqrt l_a) * φ) *
            zetaDot ^ 2 =
          (1 / 2 : ℝ) * Real.exp (-κ₄ * (2 * Real.sqrt (2 * l_a)) * φ) * zetaDot ^ 2 := by
        linarith [hid, heq]
      exact mul_right_cancel₀ (pow_ne_zero 2 hζ) (by linarith)
    have harg := Real.exp_injective hexp_eq
    have hcoup : 2 * Real.sqrt 2 / Real.sqrt l_a = 2 * Real.sqrt (2 * l_a) :=
      mul_right_cancel₀ hφ (mul_left_cancel₀ (neg_ne_zero.mpr hκ.ne') (by linarith))
    exact (hne hl hne1).2 hcoup
  refine ⟨hne, h2, hkin, fun {l_a φ φDot zetaDot} hl hne1 hφ hζ ↦ ?_⟩
  simpa using hkin (κ₄ := 1) (φ := φ) (φDot := φDot) (zetaDot := zetaDot)
    zero_lt_one hl hne1 hφ hζ

end FTheoryCouplingErratum

end Papers.arxiv_2406_17030
