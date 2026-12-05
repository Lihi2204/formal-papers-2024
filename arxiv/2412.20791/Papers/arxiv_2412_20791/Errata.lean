module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Stańczy, Dorota Bors, "Dynamical
   system describing cloud of particles in relativistic and non-relativistic framework",
   arXiv:2412.20791 (v1), https://arxiv.org/abs/2412.20791. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.CompactExit
public import PaperLib.Analysis.ODE.PlanarEquilibrium
public import Papers.arxiv_2412_20791.Defs
public import Papers.arxiv_2412_20791.LyapunovAndStability

import PaperLib.Analysis.ODE.LyapunovComparison
import PaperLib.Analysis.ODE.PiecewiseSmooth
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Source Discrepancy Counterexamples for Cloud-of-Particles Planar Systems

Compiling genuine-carrier counterexamples for every mathematical discrepancy in
`arXiv:2412.20791v1` documented in `README.md#formalization-notes`.

## Main declarations

* `errata_thm51_neg_b_counterexample`: Section 5 Theorem 5.1 failure when `b < 0`.
* `errata_sec6_example3_printed_b_counterexample`: Section 6 Example 3 printed `8πx / (1 - 8πx)`.
* `errata_sec6_example4_missing_two_counterexample`: Section 6 Example 4 missing factor `2`.
* `errata_thm71_neg_x_nonrel`, `errata_thm71_unrepaired_heteroclinic_counterexample`: Section 7
  Theorem 7.1 third-bullet failures for negative `x` and global `C¹` overshoot.
* `errata_cor3_log_coeff_and_bound_counterexample`: Section 7 Corollary 3 log coefficient and
  `κ = 1 / 3` bound `311 / 500 < X`.
* `errata_remark2_order_counterexample`: Section 7 Remark 2 reversed ordering `w < z < x₀`.
* `errata_sec8_zero_field_not_asymptotically_stable`,
  `errata_sec8_eigenvalue_formula_counterexample`: Section 8 degenerate stability and real-part
  eigenvalue formula discrepancies.
* `errata_sec10_numerical_typos_counterexample`: Section 10 decimal typos (`8 / 9`, `12√2 - 16`).

## Source correspondence

* `pde04-arxiv.tex` (`arXiv:2412.20791v1`), Sections 5--8 and 10.
  All counterexamples are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2412_20791

open Filter MeasureTheory Set Topology

private lemma hasDerivAt_glue_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {v : E → E} {f g : ℝ → E} {a b : ℝ} (h0 : f 0 = g 0)
    (hf : ∀ t ∈ Ioo a 0, HasDerivAt f (v (f t)) t) (hg : ∀ t ∈ Ioo 0 b, HasDerivAt g (v (g t)) t)
    (hf0 : HasDerivWithinAt f (v (g 0)) (Iic 0) 0) (hg0 : HasDerivWithinAt g (v (g 0)) (Ici 0) 0)
    {t : ℝ} (ht : t ∈ Ioo a b) :
    HasDerivAt (fun s ↦ if 0 ≤ s then g s else f s)
      (v ((fun s ↦ if 0 ≤ s then g s else f s) t)) t := by
  let h : ℝ → E := fun s ↦ if 0 ≤ s then g s else f s
  rcases lt_trichotomy 0 t with hlt | rfl | hgt
  · have heq : h =ᶠ[𝓝 t] g :=
      Filter.eventually_of_mem (Ioi_mem_nhds hlt) fun _ hs ↦ ite_eq_left (le_of_lt hs)
    simpa only [h, ite_eq_left hlt.le] using (hg t ⟨hlt, ht.2⟩).congr_of_eventuallyEq heq
  · have hl : EqOn h f (Iic 0) := fun s (hs : s ≤ 0) ↦
      hs.eq_or_lt.elim (fun h_eq ↦ by subst h_eq; simp [h, h0])
        (fun hlt ↦ ite_eq_right (not_le_of_gt hlt))
    have hr : EqOn h g (Ici 0) := fun _ hs ↦ ite_eq_left hs
    have hu := (hf0.congr hl (hl le_rfl)).union (hg0.congr hr (hr le_rfl))
    rw [Iic_union_Ici, hasDerivWithinAt_univ] at hu; simpa [h] using hu
  · have heq : h =ᶠ[𝓝 t] f :=
      Filter.eventually_of_mem (Iio_mem_nhds hgt) fun _ hs ↦ ite_eq_right (not_le.mpr hs)
    simpa only [h, ite_eq_right (not_le_of_gt hgt)] using
      (hf t ⟨ht.1, hgt⟩).congr_of_eventuallyEq heq

private lemma hasDerivAt_if_le {f g f' g' : ℝ → ℝ} {c : ℝ} (hfg : f c = g c) (hd : f' c = g' c)
    (hf : ∀ x ≤ c, HasDerivAt f (f' x) x) (hg : ∀ x ≥ c, HasDerivAt g (g' x) x) (x : ℝ) :
    HasDerivAt (fun s ↦ if s ≤ c then f s else g s) (if x ≤ c then f' x else g' x) x := by
  rcases lt_trichotomy x c with hlt | h_eq | hgt
  · have heq : (fun s ↦ if s ≤ c then f s else g s) =ᶠ[𝓝 x] f :=
      Filter.eventually_of_mem (Iio_mem_nhds hlt) fun _ hs ↦ ite_eq_left hs.le
    simpa [hlt.le] using (hf x hlt.le).congr_of_eventuallyEq heq
  · subst h_eq
    have hl : HasDerivWithinAt (fun s ↦ if s ≤ x then f s else g s) (f' x) (Iic x) x :=
      (hf x le_rfl).hasDerivWithinAt.congr (fun _ hs ↦ ite_eq_left hs) (ite_eq_left le_rfl)
    have hr : HasDerivWithinAt (fun s ↦ if s ≤ x then f s else g s) (f' x) (Ici x) x := by
      have heq : EqOn (fun s ↦ if s ≤ x then f s else g s) g (Ici x) := fun s (hs : x ≤ s) ↦
        hs.eq_or_lt.elim (fun h_eq ↦ by subst h_eq; simp [hfg])
          (fun h ↦ ite_eq_right (not_le_of_gt h))
      exact (hd ▸ (hg x le_rfl).hasDerivWithinAt).congr heq (heq le_rfl)
    have hu := hl.union hr; rw [Iic_union_Ici, hasDerivWithinAt_univ] at hu; simpa using hu
  · have heq : (fun s ↦ if s ≤ c then f s else g s) =ᶠ[𝓝 x] g :=
      Filter.eventually_of_mem (Ioi_mem_nhds hgt) fun _ hs ↦ ite_eq_right (not_le_of_gt hs)
    simpa [not_le_of_gt hgt] using (hg x hgt.le).congr_of_eventuallyEq heq

private lemma contDiff_one_of_hasDerivAt {f f' : ℝ → ℝ}
    (hd : ∀ x, HasDerivAt f (f' x) x) (hc : Continuous f') : ContDiff ℝ 1 f := by
  rw [show (1 : WithTop ℕ∞) = 0 + 1 from rfl, contDiff_succ_iff_deriv]
  exact ⟨fun x ↦ (hd x).differentiableAt, by simp,
    (funext fun x ↦ (hd x).deriv) ▸ contDiff_zero.mpr hc⟩

private lemma invFunOn_mem_Icc_eq {H : ℝ → ℝ} {S : Set ℝ} {a b E : ℝ} (hab : a ≤ b)
    (hsub : Icc a b ⊆ S) (hstrict : StrictMonoOn H S) (hcont : ContinuousOn H (Icc a b))
    (hlo : H a ≤ E) (hhi : E ≤ H b) :
    Function.invFunOn H S E ∈ Icc a b ∧ H (Function.invFunOn H S E) = E := by
  obtain ⟨x, hx, hxeq⟩ := intermediate_value_Icc hab hcont ⟨hlo, hhi⟩
  have hsurj : E ∈ H '' S := ⟨x, hsub hx, hxeq⟩
  have hinv : Function.invFunOn H S E = x := hstrict.injOn (Function.invFunOn_mem hsurj) (hsub hx)
    ((Function.invFunOn_eq hsurj).trans hxeq.symm)
  exact ⟨hinv ▸ hx, hinv ▸ hxeq⟩

private lemma hasDerivAt_fst {γ : ℝ → ℝ × ℝ} {p : ℝ × ℝ} {t : ℝ} (h : HasDerivAt γ p t) :
    HasDerivAt (fun s ↦ (γ s).1) p.1 t :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t h

private lemma hasDerivAt_snd {γ : ℝ → ℝ × ℝ} {p : ℝ × ℝ} {t : ℝ} (h : HasDerivAt γ p t) :
    HasDerivAt (fun s ↦ (γ s).2) p.2 t :=
  (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t h

private lemma hasDerivWithinAt_fst {γ : ℝ → ℝ × ℝ} {p : ℝ × ℝ} {S : Set ℝ} {t : ℝ}
    (h : HasDerivWithinAt γ p S t) : HasDerivWithinAt (fun s ↦ (γ s).1) p.1 S t :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt t h

private lemma hasDerivAt_lyapunovFun_comp {a b A B : ℝ → ℝ} {z t : ℝ} {γ : ℝ → ℝ × ℝ}
    (hz : 0 < z) (hy : 0 < (γ t).2)
    (hA : HasDerivAt A (a (γ t).1) (γ t).1) (hB : HasDerivAt B (b (γ t).1) (γ t).1)
    (hγ : HasDerivAt γ (cloudField a b (γ t)) t) :
    HasDerivAt (fun s ↦ lyapunovFun A B z (γ s))
      (-b (γ t).1 * ((γ t).2 - z) ^ 2 + (z * b (γ t).1 - a (γ t).1) * (z - (γ t).1)) t := by
  rw [cloudField_apply] at hγ
  have hx := hasDerivAt_fst hγ; have hyd := hasDerivAt_snd hγ
  have hAc : HasDerivAt (fun s ↦ A (γ s).1) (a (γ t).1 * ((γ t).2 - (γ t).1)) t := by
    simpa only [Function.comp_def] using hA.comp t hx
  have hBc : HasDerivAt (fun s ↦ B (γ s).1) (b (γ t).1 * ((γ t).2 - (γ t).1)) t := by
    simpa only [Function.comp_def] using hB.comp t hx
  have hlog := (hyd.div_const z).log (div_ne_zero hy.ne' hz.ne')
  have hV : HasDerivAt
      (fun s ↦ z * B (γ s).1 - A (γ s).1 + (γ s).2 - z - z * Real.log ((γ s).2 / z))
      (-b (γ t).1 * ((γ t).2 - z) ^ 2 + (z * b (γ t).1 - a (γ t).1) * (z - (γ t).1)) t :=
    (((((hBc.const_mul z).fun_sub hAc).fun_add hyd).sub_const z).fun_sub
      (hlog.const_mul z)).congr_deriv (by field_simp [hy.ne', hz.ne']; ring)
  simpa only [lyapunovFun_apply] using hV

/-! ## 1. Theorem 5.1: Omitted Nonnegativity `0 ≤ b(x)` -/

/-- Counterexample to Theorem 5.1 without `0 ≤ b(x)` (`pde04-arxiv.tex`, lines 79--91):
`a(x) = -x`, `b(x) = -1`, `A(x) = (1 - x²) / 2`, `B(x) = 1 - x`, `r(x) = 1`, and `z = 1` satisfy
all printed hypotheses of Theorem 5.1, yet there exists a local integral curve `γ` of
`cloudField a b` through `(1, 2)` in `{p | 0 < p.2}` with
`(lyapunovFun A B z ∘ γ)'(0) = 1 > 0`. -/
theorem errata_thm51_neg_b_counterexample :
    let a : ℝ → ℝ := fun x ↦ -x
    let b : ℝ → ℝ := fun _ ↦ -1
    let A : ℝ → ℝ := fun x ↦ (1 - x ^ 2) / 2
    let B : ℝ → ℝ := fun x ↦ 1 - x
    let r : ℝ → ℝ := fun _ ↦ 1
    let z : ℝ := 1
    0 < z ∧ ContDiff ℝ (⊤ : ℕ∞) a ∧ ContDiff ℝ (⊤ : ℕ∞) b ∧
      Continuous r ∧ (∀ x : ℝ, 0 ≤ r x) ∧ (∀ x : ℝ, z * b x - a x = -r x * (z - x)) ∧
      (∀ x : ℝ, HasDerivAt A (a x) x ∧ HasDerivAt B (b x) x) ∧ A z = 0 ∧ B z = 0 ∧
      ∃ δ > (0 : ℝ), ∃ γ : ℝ → ℝ × ℝ,
        IsIntegralCurveOn γ (fun _ ↦ cloudField a b) (Ioo (-δ) δ) ∧ γ 0 = (1, 2) ∧
        (∀ t ∈ Ioo (-δ) δ, 0 < (γ t).2) ∧ HasDerivAt (fun t ↦ lyapunovFun A B z (γ t)) 1 0 := by
  intro a b A B r z
  have hA : ∀ x : ℝ, HasDerivAt A (a x) x := fun x ↦
    (((hasDerivAt_const x (1 : ℝ)).fun_sub ((hasDerivAt_id' x).fun_pow 2)).div_const
      2).congr_deriv (by dsimp [a]; ring)
  have hB : ∀ x : ℝ, HasDerivAt B (b x) x := fun x ↦
    ((hasDerivAt_const x (1 : ℝ)).fun_sub (hasDerivAt_id' x)).congr_deriv (by dsimp [b]; ring)
  refine ⟨zero_lt_one, contDiff_id.neg, contDiff_const, continuous_const, fun _ ↦ zero_le_one,
    fun x ↦ by dsimp [a, b, r, z]; ring, fun x ↦ ⟨hA x, hB x⟩, by norm_num [A, z],
    by norm_num [B, z], ?_⟩
  let Ω : Set (ℝ × ℝ) := univ ×ˢ Ioi (0 : ℝ)
  have hv_cd : ContDiff ℝ 1 (cloudField a b) := by
    rw [cloudField_def]
    exact (contDiff_snd.sub contDiff_fst).prodMk
      ((contDiff_fst.neg.mul contDiff_snd).sub (contDiff_const.mul (contDiff_snd.pow 2)))
  obtain ⟨δ₁, hδ₁, γ₁, hγ₁⟩ := ODE.exists_localForwardODESol (isOpen_univ.prod isOpen_Ioi)
    hv_cd.locallyLipschitz.locallyLipschitzOn (⟨trivial, zero_lt_two⟩ : ((1 : ℝ), (2 : ℝ)) ∈ Ω)
  obtain ⟨δ₂, hδ₂, γ₂, hγ₂⟩ := ODE.exists_localForwardODESol (isOpen_univ.prod isOpen_Ioi)
    hv_cd.neg.locallyLipschitz.locallyLipschitzOn
    (⟨trivial, zero_lt_two⟩ : ((1 : ℝ), (2 : ℝ)) ∈ Ω)
  let δ : ℝ := min δ₁ δ₂; have hδ : 0 < δ := lt_min hδ₁ hδ₂
  let γ : ℝ → ℝ × ℝ := fun t ↦ if 0 ≤ t then γ₁ t else γ₂ (-t)
  have hγ0 : γ 0 = (1, 2) := by simp [γ, hγ₁.apply_zero]
  have hγ_pos : ∀ t ∈ Ioo (-δ) δ, 0 < (γ t).2 := fun t ht ↦ by
    by_cases h0 : 0 ≤ t
    · simpa [γ, h0, Ω] using hγ₁.mem_domain ⟨h0, ht.2.le.trans (min_le_left _ _)⟩
    · simpa [γ, h0, Ω] using hγ₂.mem_domain ⟨by linarith, by linarith [ht.1, min_le_right δ₁ δ₂]⟩
  have hγ_deriv : ∀ t ∈ Ioo (-δ) δ, HasDerivAt γ (cloudField a b (γ t)) t := fun t ht ↦
    hasDerivAt_glue_zero (by simp [hγ₁.apply_zero, hγ₂.apply_zero])
      (fun s hs ↦ by
        simpa [Function.comp_def] using
          (hγ₂.hasDerivAt ⟨by linarith [hs.2], by linarith [hs.1, min_le_right δ₁ δ₂]⟩).scomp s
            (hasDerivAt_neg s))
      (fun s hs ↦ hγ₁.hasDerivAt ⟨hs.1, hs.2.trans_le (min_le_left _ _)⟩)
      (by
        have h2 : HasDerivWithinAt γ₂ (-cloudField a b (γ₂ 0)) (Ici 0) (-(0 : ℝ)) := by
          rw [neg_zero]; exact hγ₂.hasDerivWithinAt_Ici ⟨le_rfl, hδ₂⟩
        simpa [Function.comp_def, hγ₁.apply_zero, hγ₂.apply_zero] using h2.scomp (0 : ℝ)
          ((hasDerivAt_neg (0 : ℝ)).hasDerivWithinAt (s := Iic 0)) (fun _ hs ↦ neg_nonneg.mpr hs))
      (hγ₁.hasDerivWithinAt_Ici ⟨le_rfl, hδ₁⟩) ht
  have h0_mem : (0 : ℝ) ∈ Ioo (-δ) δ := ⟨by linarith, hδ⟩
  refine ⟨δ, hδ, γ, fun t ht ↦ (hγ_deriv t ht).hasDerivWithinAt, hγ0, hγ_pos, ?_⟩
  refine (hasDerivAt_lyapunovFun_comp zero_lt_one (hγ_pos 0 h0_mem)
    (hA (γ 0).1) (hB (γ 0).1) (hγ_deriv 0 h0_mem)).congr_deriv ?_
  rw [hγ0]; norm_num [a, b, z]

/-! ## 2. Section 6 Example 3 & Remark 1: Printed `b(x) = 8πx / (1 - 8πx)` -/

/-- Literal printed coefficient `b(x) = 8πx / (1 - 8πx)` from Section 6, Example 3 (line 102) and
Remark 1 (line 179) of `arXiv:2412.20791v1`. -/
noncomputable def printedRescaledB (x : ℝ) : ℝ := 8 * Real.pi * x / (1 - 8 * Real.pi * x)

theorem printedRescaledB_def :
    printedRescaledB = fun x ↦ 8 * Real.pi * x / (1 - 8 * Real.pi * x) := by rfl

@[simp]
theorem printedRescaledB_apply (x : ℝ) :
    printedRescaledB x = 8 * Real.pi * x / (1 - 8 * Real.pi * x) := by rfl

/-- Counterexample to the printed formula `b(x) = 8πx / (1 - 8πx)` in Section 6, Example 3
(`pde04-arxiv.tex`, lines 102--110) at `z = 1 / (16π)`. -/
theorem errata_sec6_example3_printed_b_counterexample :
    let z : ℝ := 1 / (16 * Real.pi)
    HasDerivAt rescaledRelPrimB (rescaledRelB z) z ∧
      ¬ HasDerivAt rescaledRelPrimB (printedRescaledB z) z ∧
      z * printedRescaledB z ≠ rescaledRelA z ∧
      2 * (1 - 8 * Real.pi * z) * (z * printedRescaledB z - rescaledRelA z) ≠
        3 * (16 * Real.pi * z - 1) := by
  intro z
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  have h8z : 8 * Real.pi * z = 1 / 2 := by dsimp [z]; field_simp [hpi]; ring
  have h16z : 16 * Real.pi * z = 1 := by dsimp [z]; field_simp [hpi]
  have hsub : 1 - 8 * Real.pi * z = 1 / 2 := by linarith
  have hd_in : HasDerivAt (fun x : ℝ ↦ 1 - 8 * Real.pi * x) (-8 * Real.pi) z :=
    ((hasDerivAt_const z (1 : ℝ)).fun_sub
      ((hasDerivAt_id' z).const_mul (8 * Real.pi))).congr_deriv (by ring)
  have hd_true : HasDerivAt rescaledRelPrimB (rescaledRelB z) z := by
    have hneg : HasDerivAt (fun x ↦ -Real.log (1 - 8 * Real.pi * x) - Real.log 2)
        (rescaledRelB z) z :=
      ((hd_in.log (by linarith)).neg.sub_const (Real.log 2)).congr_deriv
        (by rw [rescaledRelB_apply]; field_simp [show 1 - 8 * Real.pi * z ≠ 0 by linarith])
    simpa only [rescaledRelPrimB_def] using hneg
  have h_pb : printedRescaledB z = 1 := by rw [printedRescaledB_apply, h8z]; norm_num
  have h_rb : rescaledRelB z = 16 * Real.pi := by rw [rescaledRelB_apply, hsub]; ring
  have h_ra : rescaledRelA z = 1 := by
    rw [rescaledRelA_apply, show 24 * Real.pi * z = 3 / 2 by linarith, hsub]; norm_num
  have hz_ne1 : z ≠ 1 := fun hz1 ↦ by
    have h1 : (1 : ℝ) = 16 * Real.pi := by simpa [hz1] using h16z.symm
    linarith [Real.two_le_pi]
  refine ⟨hd_true, fun hd ↦ ?_, by rw [h_pb, h_ra, mul_one]; exact hz_ne1, ?_⟩
  · have heq := hd_true.unique hd; rw [h_rb, h_pb] at heq; linarith [Real.two_le_pi]
  · rw [hsub, h_pb, h_ra, h16z]; exact fun h0 ↦ hz_ne1 (by linarith)

/-! ## 3a. Section 7 Theorem 7.1 Third Bullet: Negative-`x` Failure in Corollary 2 -/

/-- For Corollary 2 (`nonrelA x = 2 - x`, `nonrelB x = 0`, `w = 2`), the literal condition
`∀ x ≤ w, (a 0 + 1) * w * b x ≥ a x - a 0` of Theorem 7.1 (`pde04-arxiv.tex`, line 137) fails at
`x = -1 ≤ 2`. -/
theorem errata_thm71_neg_x_nonrel :
    (-1 : ℝ) ≤ 2 ∧ (nonrelA 0 + 1) * 2 * nonrelB (-1) < nonrelA (-1) - nonrelA 0 := by
  norm_num [nonrelA_apply, nonrelB_apply]

/-! ## 3b. Section 7 Theorem 7.1 Third Bullet: Global `C¹` Heteroclinic Counterexample -/

private noncomputable def qCE (x : ℝ) : ℝ := 2 + (12 / 5 : ℝ) * x ^ 2 - (23 / 10 : ℝ) * x ^ 3
private noncomputable def qSafe (x : ℝ) : ℝ := max 1 (qCE x)
private noncomputable def dqCE (x : ℝ) : ℝ := (24 / 5 : ℝ) * x - (69 / 10 : ℝ) * x ^ 2
private noncomputable def psiCE (x : ℝ) : ℝ := x * qCE x
private noncomputable def dpsiCE (x : ℝ) : ℝ := 2 + (36 / 5 : ℝ) * x ^ 2 - (46 / 5 : ℝ) * x ^ 3
private noncomputable def ddpsiCE (x : ℝ) : ℝ := (72 / 5 : ℝ) * x - (138 / 5 : ℝ) * x ^ 2
private noncomputable def bCE (x : ℝ) : ℝ :=
  if x ≤ 0 then 0 else if x ≤ 1 then 45 * x ^ 2 * (1 - x) ^ 2 else 0
private noncomputable def dbCE (x : ℝ) : ℝ :=
  if x ≤ 0 then 0 else if x ≤ 1 then 90 * x * (1 - x) * (1 - 2 * x) else 0
private noncomputable def dmidCE (x : ℝ) : ℝ :=
  dbCE x * psiCE x + bCE x * dpsiCE x + ddpsiCE x * (1 - 1 / qSafe x) +
    dpsiCE x * (dqCE x / (qSafe x) ^ 2)
private noncomputable def aCE (x : ℝ) : ℝ :=
  if x ≤ 0 then 1
  else if x ≤ 1 then bCE x * psiCE x + dpsiCE x * (1 - 1 / qSafe x)
  else (-242 / 35 : ℝ) * (x - 1) - 5000 * (x - 1) ^ 2
private noncomputable def daCE (x : ℝ) : ℝ :=
  if x ≤ 0 then 0 else if x ≤ 1 then dmidCE x else -242 / 35 - 10000 * (x - 1)
private noncomputable def rCE (x : ℝ) : ℝ :=
  if x ≤ 0 then 1 / max (1 / 2) (1 - x)
  else if x ≤ 1 then
    45 * x ^ 2 * (1 - x) * (psiCE x - 1) + (2 + 2 * x + (46 / 5 : ℝ) * x ^ 2) * (1 - 1 / qSafe x)
  else 242 / 35 + 5000 * (x - 1)
private noncomputable def primACE (x : ℝ) : ℝ := ∫ s in (1 : ℝ)..x, aCE s
private noncomputable def primBCE (x : ℝ) : ℝ := ∫ s in (1 : ℝ)..x, bCE s

private lemma qCE_ge_two_of_le_one {x : ℝ} (hx : x ≤ 1) : 2 ≤ qCE x := by
  have h : qCE x - 2 = x ^ 2 * (12 / 5 - (23 / 10 : ℝ) * x) := by dsimp [qCE]; ring
  nlinarith [sq_nonneg x]

private lemma qSafe_eq {x : ℝ} (hx : x ≤ 1) : qSafe x = qCE x :=
  max_eq_right (by linarith [qCE_ge_two_of_le_one hx])

private lemma qSafe_ne_zero (x : ℝ) : qSafe x ≠ 0 := by
  have : (1 : ℝ) ≤ qSafe x := le_max_left 1 (qCE x); linarith

private lemma hasDerivAt_qCE (y : ℝ) : HasDerivAt qCE (dqCE y) y :=
  ((((hasDerivAt_const y (2 : ℝ)).fun_add
    (((hasDerivAt_id' y).fun_pow 2).const_mul (12 / 5 : ℝ))).fun_sub
    (((hasDerivAt_id' y).fun_pow 3).const_mul (23 / 10 : ℝ)))).congr_deriv (by dsimp [dqCE]; ring)

private lemma hasDerivAt_psiCE (y : ℝ) : HasDerivAt psiCE (dpsiCE y) y :=
  ((hasDerivAt_id' y).fun_mul (hasDerivAt_qCE y)).congr_deriv (by dsimp [qCE, dqCE, dpsiCE]; ring)

private lemma continuous_qSafe : Continuous qSafe :=
  continuous_const.max (continuous_iff_continuousAt.mpr fun x ↦ (hasDerivAt_qCE x).continuousAt)

private lemma continuous_psiCE : Continuous psiCE :=
  continuous_iff_continuousAt.mpr fun x ↦ (hasDerivAt_psiCE x).continuousAt

private lemma hasDerivAt_bCE (x : ℝ) : HasDerivAt bCE (dbCE x) x := by
  have hp : ∀ y : ℝ, HasDerivAt (fun s ↦ 45 * s ^ 2 * (1 - s) ^ 2)
      (90 * y * (1 - y) * (1 - 2 * y)) y := fun y ↦
    ((((hasDerivAt_id' y).fun_pow 2).const_mul (45 : ℝ)).fun_mul
      (((hasDerivAt_const y (1 : ℝ)).fun_sub (hasDerivAt_id' y)).fun_pow 2)).congr_deriv (by ring)
  have h_in := hasDerivAt_if_le (c := 1) (by ring) (by ring)
    (fun y _ ↦ hp y) (fun y _ ↦ hasDerivAt_const y 0)
  exact hasDerivAt_if_le (by simp) (by simp) (fun y _ ↦ hasDerivAt_const y 0) (fun y _ ↦ h_in y) x

private lemma continuous_dbCE : Continuous dbCE := by
  refine Continuous.if_le continuous_const
    (Continuous.if_le (by continuity) continuous_const continuous_id continuous_const
      fun x hx ↦ by subst hx; ring)
    continuous_id continuous_const fun x hx ↦ ?_
  subst hx; rw [ite_eq_left zero_le_one]; ring

private lemma contDiff_bCE : ContDiff ℝ 1 bCE :=
  contDiff_one_of_hasDerivAt hasDerivAt_bCE continuous_dbCE

private lemma bCE_nonneg (x : ℝ) : 0 ≤ bCE x := by dsimp [bCE]; split_ifs <;> positivity

private lemma bCE_eq_zero_of_ge_one {x : ℝ} (hx : 1 ≤ x) : bCE x = 0 := by
  dsimp [bCE]
  exact hx.eq_or_lt.elim (fun h ↦ by rw [← h]; norm_num) fun h ↦ by
    rw [ite_eq_right (by linarith), ite_eq_right (not_le_of_gt h)]

private lemma hasDerivAt_aCE (x : ℝ) : HasDerivAt aCE (daCE x) x := by
  have hdpsi_d : ∀ y, HasDerivAt dpsiCE (ddpsiCE y) y := fun y ↦
    ((((hasDerivAt_const y (2 : ℝ)).fun_add
      (((hasDerivAt_id' y).fun_pow 2).const_mul (36 / 5 : ℝ))).fun_sub
      (((hasDerivAt_id' y).fun_pow 3).const_mul (46 / 5 : ℝ)))).congr_deriv
      (by dsimp [ddpsiCE]; ring)
  let mid : ℝ → ℝ := fun s ↦ bCE s * psiCE s + dpsiCE s * (1 - 1 / qSafe s)
  have hmid_d : ∀ y ≤ (1 : ℝ), HasDerivAt mid (dmidCE y) y := fun y hy ↦ by
    have hqy : qCE y ≠ 0 := by linarith [qCE_ge_two_of_le_one hy]
    have hinv_q : HasDerivAt (fun s ↦ 1 - 1 / qCE s) (dqCE y / qCE y ^ 2) y :=
      ((hasDerivAt_const y (1 : ℝ)).fun_sub
        ((hasDerivAt_const y (1 : ℝ)).fun_div (hasDerivAt_qCE y) hqy)).congr_deriv
        (by field_simp [hqy]; ring)
    have h_raw : HasDerivAt (fun s ↦ bCE s * psiCE s + dpsiCE s * (1 - 1 / qCE s))
        (dmidCE y) y :=
      (((hasDerivAt_bCE y).fun_mul (hasDerivAt_psiCE y)).fun_add
        ((hdpsi_d y).fun_mul hinv_q)).congr_deriv (by dsimp [dmidCE]; rw [qSafe_eq hy]; ring)
    have hnh : Iio (11 / 10 : ℝ) ∈ 𝓝 y := Iio_mem_nhds (by linarith)
    refine h_raw.congr_of_eventuallyEq
      (Filter.eventually_of_mem hnh fun s (hs : s < 11 / 10) ↦ ?_)
    have hqs : 1 ≤ qCE s := by
      by_cases hs1 : s ≤ 1
      · linarith [qCE_ge_two_of_le_one hs1]
      · have hc : s ^ 3 < (11 / 10 : ℝ) ^ 3 := pow_lt_pow_left₀ hs (by linarith) (by norm_num)
        have hsq : 1 < s ^ 2 := by nlinarith
        dsimp [qCE]; linarith
    simp [mid, qSafe, max_eq_right hqs]
  let rgt : ℝ → ℝ := fun s ↦ (-242 / 35 : ℝ) * (s - 1) - 5000 * (s - 1) ^ 2
  have hrgt_d : ∀ y, HasDerivAt rgt (-242 / 35 - 10000 * (y - 1)) y := fun y ↦ by
    have hsub : HasDerivAt (fun s : ℝ ↦ s - 1) 1 y := (hasDerivAt_id' y).sub_const 1
    exact ((hsub.const_mul (-242 / 35 : ℝ)).fun_sub
      ((hsub.fun_pow 2).const_mul 5000)).congr_deriv (by ring)
  have h_in := hasDerivAt_if_le (c := 1) (by norm_num [mid, rgt, bCE, psiCE, dpsiCE, qSafe, qCE])
    (by norm_num [dmidCE, bCE, dbCE, psiCE, dpsiCE, ddpsiCE, dqCE, qSafe, qCE])
    hmid_d (fun y _ ↦ hrgt_d y)
  exact hasDerivAt_if_le (by norm_num [mid, bCE, psiCE, dpsiCE, qSafe, qCE])
    (by norm_num [dmidCE, bCE, dbCE, psiCE, dpsiCE, ddpsiCE, dqCE, qSafe, qCE])
    (fun y _ ↦ hasDerivAt_const y 1) (fun y _ ↦ h_in y) x

private lemma contDiff_aCE : ContDiff ℝ 1 aCE := by
  refine contDiff_one_of_hasDerivAt hasDerivAt_aCE ?_
  have hdpsi : Continuous dpsiCE := by
    change Continuous fun x : ℝ ↦ 2 + (36 / 5 : ℝ) * x ^ 2 - (46 / 5 : ℝ) * x ^ 3; continuity
  have hddpsi : Continuous ddpsiCE := by
    change Continuous fun x : ℝ ↦ (72 / 5 : ℝ) * x - (138 / 5 : ℝ) * x ^ 2; continuity
  have hdq : Continuous dqCE := by
    change Continuous fun x : ℝ ↦ (24 / 5 : ℝ) * x - (69 / 10 : ℝ) * x ^ 2; continuity
  have hmid : Continuous dmidCE :=
    (((continuous_dbCE.mul continuous_psiCE).add (contDiff_bCE.continuous.mul hdpsi)).add
      (hddpsi.mul
        (continuous_const.sub (continuous_const.div continuous_qSafe qSafe_ne_zero)))).add
      (hdpsi.mul (hdq.div (continuous_qSafe.pow 2) fun x ↦ pow_ne_zero 2 (qSafe_ne_zero x)))
  refine Continuous.if_le continuous_const
    (Continuous.if_le hmid (by continuity) continuous_id continuous_const fun x hx ↦ ?_)
    continuous_id continuous_const fun x hx ↦ ?_
  · subst hx; norm_num [dmidCE, bCE, dbCE, psiCE, dpsiCE, ddpsiCE, dqCE, qSafe, qCE]
  · subst hx; rw [ite_eq_left zero_le_one]
    norm_num [dmidCE, bCE, dbCE, psiCE, dpsiCE, ddpsiCE, dqCE, qSafe, qCE]

private lemma contDiff_cloudField_ce : ContDiff ℝ 1 (cloudField aCE bCE) := by
  rw [cloudField_def]
  exact (contDiff_snd.sub contDiff_fst).prodMk
    (((contDiff_aCE.comp contDiff_fst).mul contDiff_snd).sub
      ((contDiff_bCE.comp contDiff_fst).mul (contDiff_snd.pow 2)))

private lemma continuous_and_rel_rCE :
    Continuous rCE ∧ (∀ x : ℝ, 1 * bCE x - aCE x = -rCE x * (1 - x)) := by
  refine ⟨?_, fun x ↦ ?_⟩
  · have hc1 : Continuous fun x : ℝ ↦ 1 / max (1 / 2) (1 - x) :=
      continuous_const.div (continuous_const.max (by continuity)) fun x ↦ by
        have : (1 / 2 : ℝ) ≤ max (1 / 2) (1 - x) := le_max_left _ _; linarith
    have hc2 : Continuous fun x : ℝ ↦ 45 * x ^ 2 * (1 - x) * (psiCE x - 1) +
        (2 + 2 * x + (46 / 5 : ℝ) * x ^ 2) * (1 - 1 / qSafe x) :=
      ((by continuity : Continuous fun x : ℝ ↦ 45 * x ^ 2 * (1 - x)).mul
        (continuous_psiCE.sub continuous_const)).add
        ((by continuity : Continuous fun x : ℝ ↦ 2 + 2 * x + (46 / 5 : ℝ) * x ^ 2).mul
          (continuous_const.sub (continuous_const.div continuous_qSafe qSafe_ne_zero)))
    refine Continuous.if_le hc1
      (Continuous.if_le hc2 (by continuity) continuous_id continuous_const fun x hx ↦ ?_)
      continuous_id continuous_const fun x hx ↦ ?_
    · subst hx; norm_num [psiCE, qSafe, qCE]
    · subst hx; rw [ite_eq_left zero_le_one]; norm_num [psiCE, qSafe, qCE]
  · by_cases h0 : x ≤ 0
    · rw [show bCE x = 0 by simp [bCE, h0], show aCE x = 1 by simp [aCE, h0],
        show rCE x = 1 / (1 - x) by
          simp only [rCE, ite_eq_left h0, max_eq_right (by linarith : (1 / 2 : ℝ) ≤ 1 - x)]]
      field_simp [show 1 - x ≠ 0 by linarith]; ring
    · push Not at h0
      by_cases h1 : x ≤ 1
      · simp [rCE, aCE, bCE, not_le_of_gt h0, h1, dpsiCE]; ring
      · simp [rCE, aCE, bCE, not_le_of_gt h0, h1]; ring

private lemma rCE_bounds : (∀ x ≥ 0, (1 / 4 : ℝ) ≤ rCE x) ∧ (∀ x : ℝ, 0 < rCE x) := by
  have hr_ge : ∀ x ≥ 0, (1 / 4 : ℝ) ≤ rCE x := fun x hx ↦ by
    rcases hx.eq_or_lt with rfl | hx_pos; · norm_num [rCE]
    by_cases h1 : x ≤ 1
    · rw [show rCE x = 45 * x ^ 2 * (1 - x) * (psiCE x - 1) +
          (2 + 2 * x + (46 / 5 : ℝ) * x ^ 2) * (1 - 1 / qCE x) by
        simp [rCE, not_le_of_gt hx_pos, h1, qSafe_eq h1]]
      have hq2 := qCE_ge_two_of_le_one h1
      have h1q : 1 / 2 ≤ 1 - 1 / qCE x := by linarith [one_div_le_one_div_of_le zero_lt_two hq2]
      have hquad_lb : 1 + x + (23 / 5 : ℝ) * x ^ 2 ≤
          (2 + 2 * x + (46 / 5 : ℝ) * x ^ 2) * (1 - 1 / qCE x) := by
        linarith [mul_le_mul_of_nonneg_left h1q
          (by nlinarith [sq_nonneg x] : (0 : ℝ) ≤ 2 + 2 * x + (46 / 5 : ℝ) * x ^ 2)]
      have hpsi_lb : 2 * x ≤ psiCE x := by dsimp [psiCE]; nlinarith
      have h_1mx : 0 ≤ 1 - x := by linarith
      by_cases hhalf : x ≤ 1 / 2
      · have hb_lb : 45 * x ^ 2 * (1 - x) * (2 * x - 1) ≤ 45 * x ^ 2 * (1 - x) * (psiCE x - 1) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        let u : ℝ := 2 * x; let w : ℝ := 1 - 2 * x
        have hu : 0 ≤ u := by dsimp [u]; linarith
        have hw : 0 ≤ w := by dsimp [w]; linarith
        have hid : 45 * x ^ 2 * (1 - x) * (2 * x - 1) + 1 + x + (23 / 5 : ℝ) * x ^ 2 - 1 / 4 =
            ((4 / 5 : ℝ) * w ^ 2 - (3 / 2 : ℝ) * u ^ 2) ^ 2 +
            u * w * ((17 / 10 : ℝ) * w - (3 / 4 : ℝ) * u) ^ 2 +
            (11 / 100 : ℝ) * w ^ 4 + (61 / 100 : ℝ) * u * w ^ 3 +
            (17 / 20 : ℝ) * u ^ 2 * w ^ 2 + (49 / 80 : ℝ) * u ^ 3 * w +
            (3 / 20 : ℝ) * u ^ 4 := by dsimp [u, w]; ring
        have hpos_rhs : 0 ≤ 45 * x ^ 2 * (1 - x) * (2 * x - 1) + 1 + x +
            (23 / 5 : ℝ) * x ^ 2 - 1 / 4 := by rw [hid]; positivity
        linarith
      · have hb_nn : 0 ≤ 45 * x ^ 2 * (1 - x) * (psiCE x - 1) :=
          mul_nonneg (by positivity) (by linarith)
        nlinarith [sq_nonneg x]
    · rw [show rCE x = 242 / 35 + 5000 * (x - 1) by simp [rCE, show ¬ x ≤ 0 by linarith, h1]]
      linarith
  refine ⟨hr_ge, fun x ↦ if hx : 0 ≤ x then by linarith [hr_ge x hx] else ?_⟩
  have hlt : x < 0 := not_le.mp hx
  rw [show rCE x = 1 / (1 - x) by
    simp only [rCE, ite_eq_left hlt.le, max_eq_right (by linarith : (1 / 2 : ℝ) ≤ 1 - x)]]
  exact one_div_pos.mpr (by linarith)

private lemma thm71_bullet3_ce (x : ℝ) (hx1 : x ≤ 1) : 2 * bCE x ≥ aCE x - 1 := by
  by_cases h0 : x ≤ 0; · simp [aCE, bCE, h0]
  push Not at h0
  have hq_pos : 0 < qCE x := by linarith [qCE_ge_two_of_le_one hx1]
  rw [show aCE x = bCE x * psiCE x + dpsiCE x * (1 - 1 / qCE x) by
      simp [aCE, not_le_of_gt h0, hx1, qSafe_eq hx1],
    show bCE x = 45 * x ^ 2 * (1 - x) ^ 2 by simp [bCE, not_le_of_gt h0, hx1]]
  let u : ℝ := x; let v : ℝ := 1 - x
  have hu : 0 ≤ u := h0.le; have hv : 0 ≤ v := sub_nonneg.mpr hx1
  let P : ℝ := u ^ 3 * (58 * v ^ 3 - (7 / 5 : ℝ) * u ^ 3) ^ 2 +
    u ^ 4 * v * (44 * v ^ 2 - 2 * u ^ 2) ^ 2 +
    u ^ 6 * v * ((34 / 5 : ℝ) * v - (21 / 10 : ℝ) * u) ^ 2 +
    u ^ 2 * v * (50 * v ^ 3 - (3 / 2 : ℝ) * u ^ 3) ^ 2 +
    (852 / 5 : ℝ) * v ^ 9 + (10051 / 10 : ℝ) * u * v ^ 8 +
    (3628 / 25 : ℝ) * u ^ 2 * v ^ 7 + (2757 / 25 : ℝ) * u ^ 3 * v ^ 6 +
    (321 / 5 : ℝ) * u ^ 4 * v ^ 5 + (16 / 5 : ℝ) * u ^ 5 * v ^ 4 +
    (264 / 25 : ℝ) * u ^ 6 * v ^ 3 + (63 / 100 : ℝ) * u ^ 7 * v ^ 2 +
    (1 / 50 : ℝ) * u ^ 8 * v + (7 / 50 : ℝ) * u ^ 9
  have hP_nn : 0 ≤ P := by dsimp [P]; positivity
  have hnum_eq : 45 * x ^ 2 * (1 - x) ^ 2 * qCE x * (2 - psiCE x) -
      (dpsiCE x * (qCE x - 1) - qCE x) = x ^ 2 * P := by dsimp [P, u, v, psiCE, dpsiCE, qCE]; ring
  have hrew : 2 * (45 * x ^ 2 * (1 - x) ^ 2) -
      (45 * x ^ 2 * (1 - x) ^ 2 * psiCE x + dpsiCE x * (1 - 1 / qCE x) - 1) =
      (x ^ 2 * P) / qCE x := by rw [← hnum_eq]; field_simp [hq_pos.ne']; ring
  linarith [div_nonneg (mul_nonneg (sq_nonneg x) hP_nn) hq_pos.le]

private lemma primCE_properties :
    primACE 1 = 0 ∧ primBCE 1 = 0 ∧
      (∀ x : ℝ, HasDerivAt primACE (aCE x) x ∧ HasDerivAt primBCE (bCE x) x) ∧
      StrictMonoOn (lyapunovPotential primACE primBCE 1) (Ici 1) ∧
      (∀ x : ℝ, 0 ≤ lyapunovPotential primACE primBCE 1 x) ∧
      (∀ x ≥ 1, lyapunovPotential primACE primBCE 1 x =
        (121 / 35 : ℝ) * (x - 1) ^ 2 + (5000 / 3 : ℝ) * (x - 1) ^ 3) ∧
      heteroclinicUpperBound primACE primBCE univ (aCE 0) 1 1 < 2113 / 2000 := by
  have ha_c := contDiff_aCE.continuous; have hb_c := contDiff_bCE.continuous
  have hdA : ∀ x : ℝ, HasDerivAt primACE (aCE x) x := fun x ↦
    intervalIntegral.integral_hasDerivAt_right (ha_c.intervalIntegrable 1 x)
      (ha_c.stronglyMeasurableAtFilter volume (𝓝 x)) ha_c.continuousAt
  have hdB : ∀ x : ℝ, HasDerivAt primBCE (bCE x) x := fun x ↦
    intervalIntegral.integral_hasDerivAt_right (hb_c.intervalIntegrable 1 x)
      (hb_c.stronglyMeasurableAtFilter volume (𝓝 x)) hb_c.continuousAt
  let H : ℝ → ℝ := lyapunovPotential primACE primBCE 1
  have hdH : ∀ x : ℝ, HasDerivAt H (rCE x * (x - 1)) x := fun x ↦ by
    simpa only [H, lyapunovPotential_def] using
      (((hdB x).const_mul 1).fun_sub (hdA x)).congr_deriv
        (by linarith [continuous_and_rel_rCE.2 x])
  have hH1 : H 1 = 0 := by simp [H, primACE, primBCE]
  have hH_cont : Continuous H := continuous_iff_continuousAt.mpr fun x ↦ (hdH x).continuousAt
  have hH_mono : StrictMonoOn H (Ici 1) :=
    strictMonoOn_of_deriv_pos (convex_Ici 1) hH_cont.continuousOn fun x hx ↦ by
      rw [interior_Ici] at hx; rw [(hdH x).deriv]
      exact mul_pos (rCE_bounds.2 x) (by linarith [mem_Ioi.mp hx])
  have hH_nn : ∀ x : ℝ, 0 ≤ H x := fun x ↦
    (le_total 1 x).elim (fun hx ↦ hH1 ▸ hH_mono.monotoneOn self_mem_Ici hx hx) fun hx ↦ by
      have hm : AntitoneOn H (Iic 1) := antitoneOn_of_deriv_nonpos (convex_Iic 1)
        hH_cont.continuousOn (fun y _ ↦ (hdH y).differentiableAt.differentiableWithinAt)
        fun y hy ↦ by
          rw [interior_Iic] at hy; rw [(hdH y).deriv]
          exact mul_nonpos_of_nonneg_of_nonpos (rCE_bounds.2 y).le (by linarith [mem_Iio.mp hy])
      exact hH1 ▸ hm hx self_mem_Iic hx
  have hge1 : ∀ x ≥ 1, H x = (121 / 35 : ℝ) * (x - 1) ^ 2 + (5000 / 3 : ℝ) * (x - 1) ^ 3 := by
    let Q : ℝ → ℝ := fun s ↦ (121 / 35 : ℝ) * (s - 1) ^ 2 + (5000 / 3 : ℝ) * (s - 1) ^ 3
    have hd_diff : ∀ s > 1, HasDerivAt (fun u ↦ H u - Q u) 0 s := fun s hs ↦ by
      have hsub : HasDerivAt (fun u : ℝ ↦ u - 1) 1 s := (hasDerivAt_id' s).sub_const 1
      have hdQ : HasDerivAt Q ((242 / 35 + 5000 * (s - 1)) * (s - 1)) s :=
        (((hsub.fun_pow 2).const_mul (121 / 35 : ℝ)).fun_add
          ((hsub.fun_pow 3).const_mul (5000 / 3 : ℝ))).congr_deriv (by ring)
      exact ((hdH s).fun_sub hdQ).congr_deriv (by
        rw [show rCE s = 242 / 35 + 5000 * (s - 1) by
          simp [rCE, show ¬ s ≤ 0 by linarith, not_le_of_gt hs]]; ring)
    have hcont_d : ContinuousOn (fun u ↦ H u - Q u) (Ici 1) :=
      hH_cont.continuousOn.fun_sub (by dsimp [Q]; fun_prop)
    have hmono := monotoneOn_of_deriv_nonneg (convex_Ici 1) hcont_d
      (fun s hs ↦ by
        rw [interior_Ici] at hs; exact (hd_diff s hs).differentiableAt.differentiableWithinAt)
      (fun s hs ↦ by rw [interior_Ici] at hs; rw [(hd_diff s hs).deriv])
    have hanti := antitoneOn_of_deriv_nonpos (convex_Ici 1) hcont_d
      (fun s hs ↦ by
        rw [interior_Ici] at hs; exact (hd_diff s hs).differentiableAt.differentiableWithinAt)
      (fun s hs ↦ by rw [interior_Ici] at hs; rw [(hd_diff s hs).deriv])
    intro x hx
    have h0 : H 1 - Q 1 = 0 := by norm_num [hH1, Q]
    have hqx : H x - Q x = 0 := by linarith [hmono self_mem_Ici hx hx, hanti self_mem_Ici hx hx]
    exact sub_eq_zero.mp hqx
  refine ⟨by simp [primACE], by simp [primBCE], fun x ↦ ⟨hdA x, hdB x⟩, hH_mono, hH_nn, hge1, ?_⟩
  let E : ℝ := heteroclinicEnergy (aCE 0) 1 1
  have hE : E = 1 - Real.log 2 := by norm_num [E, heteroclinicEnergy_apply, aCE]
  have hE_hi : E < H (2113 / 2000) := by
    rw [hE, hge1 (2113 / 2000) (by norm_num)]; linarith [Real.log_two_gt_d9]
  obtain ⟨hx_Icc, hxeq⟩ := invFunOn_mem_Icc_eq (by norm_num : (1 : ℝ) ≤ 2113 / 2000)
    (fun _ hx ↦ hx.1) hH_mono hH_cont.continuousOn
    (by rw [hH1, hE]; linarith [Real.log_two_lt_d9]) hE_hi.le
  rw [heteroclinicUpperBound_def, univ_inter]
  exact lt_of_le_of_ne hx_Icc.2 fun h ↦ hE_hi.ne (h ▸ hxeq).symm

private lemma exists_ce_backward :
    ∃ γ_back : ℝ → ℝ × ℝ, γ_back 0 = (1, 21 / 10) ∧ Tendsto γ_back atBot (𝓝 (0, 0)) ∧
      ∀ t ≤ 0, HasDerivWithinAt γ_back (cloudField aCE bCE (γ_back t)) (Iic 0) t := by
  let fu : ℝ → ℝ := fun s ↦ -(psiCE s - s)
  have hfu_cd : ContDiff ℝ 1 fu := by
    change ContDiff ℝ 1 fun s : ℝ ↦ -(s * (2 + (12 / 5 : ℝ) * s ^ 2 - (23 / 10 : ℝ) * s ^ 3) - s)
    exact ((contDiff_id.mul ((contDiff_const.add (contDiff_const.mul (contDiff_id.pow 2))).sub
      (contDiff_const.mul (contDiff_id.pow 3)))).sub contDiff_id).neg
  obtain ⟨u, hu_sol, hu_mem⟩ := ODE.exists_globalForwardODESol_of_compact_trap
    (Ω := Ioo (-1 / 2 : ℝ) (6 / 5)) (K := Icc 0 1) isOpen_Ioo
    hfu_cd.locallyLipschitz.locallyLipschitzOn isCompact_Icc
    (fun s hs ↦ ⟨by linarith [hs.1], by linarith [hs.2]⟩) ⟨zero_le_one, le_rfl⟩
    fun T _ u_loc hu_loc t ht ↦ ⟨ODE.nonneg_of_hasDerivWithinAt_nonneg_when_neg_Icc
      hu_loc.continuousOn (by rw [hu_loc.apply_zero]; norm_num)
      (fun s hs ↦ hu_loc.hasDerivWithinAt_Ici hs)
      (fun s _ hus ↦ by
        have hq := qCE_ge_two_of_le_one (by linarith : u_loc s ≤ 1)
        dsimp [fu, psiCE]; nlinarith) t ht, by
      have h1 := ODE.nonneg_of_hasDerivWithinAt_nonneg_when_neg_Icc
        (g := fun s ↦ 1 - u_loc s) (g' := fun s ↦ psiCE (u_loc s) - u_loc s)
        (continuousOn_const.fun_sub hu_loc.continuousOn) (by rw [hu_loc.apply_zero]; norm_num)
        (fun s hs ↦ ((hasDerivWithinAt_const s (Ici s) (1 : ℝ)).fun_sub
          (hu_loc.hasDerivWithinAt_Ici hs)).congr_deriv (by dsimp [fu]; ring))
        (fun s hs hlt ↦ by
          have hdom := hu_loc.mem_domain (Ico_subset_Icc_self hs)
          have hc : (u_loc s) ^ 3 < (6 / 5 : ℝ) ^ 3 :=
            pow_lt_pow_left₀ hdom.2 (by linarith) (by norm_num)
          have hsq : 1 < (u_loc s) ^ 2 := by nlinarith
          have hq1 : 1 < qCE (u_loc s) := by dsimp [qCE]; nlinarith
          dsimp [psiCE]; nlinarith) t ht
      linarith⟩
  have hu_lim : Tendsto u atTop (𝓝 0) := tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot)
    ((eventually_ge_atTop 0).mono fun s hs ↦ (hu_mem s hs).1)
    ((eventually_ge_atTop 0).mono fun s hs ↦ by
      have h := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul (lam := 1) hu_sol.continuousOn
        (fun r hr ↦ hu_sol.hasDerivWithinAt_Ici hr) (fun r hr ↦ by
          have hm_r := hu_mem r hr; have hq := qCE_ge_two_of_le_one hm_r.2
          dsimp [fu, psiCE]; nlinarith [hm_r.1]) hs
      rw [hu_sol.apply_zero, one_mul, neg_one_mul, sub_zero] at h; exact h)
  have hback_id : ∀ x ∈ Icc (0 : ℝ) 1,
      aCE x * psiCE x - bCE x * (psiCE x) ^ 2 = dpsiCE x * (psiCE x - x) := fun x hx ↦
    hx.1.eq_or_lt.elim (fun h ↦ by rw [← h]; norm_num [aCE, bCE, psiCE, dpsiCE]) fun hpos ↦ by
      have hq_ne : qCE x ≠ 0 := by linarith [qCE_ge_two_of_le_one hx.2]
      rw [show aCE x = bCE x * psiCE x + dpsiCE x * (1 - 1 / qCE x) by
        simp [aCE, not_le_of_gt hpos, hx.2, qSafe_eq hx.2]]
      dsimp [psiCE]; field_simp [hq_ne]; ring
  let γ_back : ℝ → ℝ × ℝ := fun t ↦ (u (-t), psiCE (u (-t)))
  have hun : Tendsto (fun t : ℝ ↦ u (-t)) atBot (𝓝 0) := hu_lim.comp tendsto_neg_atBot_atTop
  have hps : Tendsto (fun t : ℝ ↦ psiCE (u (-t))) atBot (𝓝 0) := by
    simpa only [Function.comp_def, show psiCE 0 = 0 by norm_num [psiCE]] using
      (hasDerivAt_psiCE 0).continuousAt.tendsto.comp hun
  refine ⟨γ_back, by simp only [γ_back, neg_zero, hu_sol.apply_zero]; norm_num [psiCE, qCE],
    hun.prodMk_nhds hps, fun t ht ↦ ?_⟩
  have hnt : 0 ≤ -t := neg_nonneg.mpr ht
  have h_uneg : HasDerivWithinAt (fun s : ℝ ↦ u (-s)) (psiCE (u (-t)) - u (-t)) (Iic 0) t :=
    ((hu_sol.hasDerivWithinAt hnt).scomp t
      ((hasDerivAt_neg t).hasDerivWithinAt (s := Iic 0))
      (fun _ hs ↦ neg_nonneg.mpr hs)).congr_deriv (by dsimp [fu]; ring)
  have h_psi : HasDerivWithinAt (fun s : ℝ ↦ psiCE (u (-s)))
      (dpsiCE (u (-t)) * (psiCE (u (-t)) - u (-t))) (Iic 0) t := by
    simpa only [Function.comp_def] using
      (hasDerivAt_psiCE (u (-t))).comp_hasDerivWithinAt t h_uneg
  exact (h_uneg.prodMk h_psi).congr_deriv (by
    simp only [γ_back, cloudField_apply]; rw [hback_id (u (-t)) (hu_mem (-t) hnt)])

private lemma exists_ce_forward :
    ∃ γ_fwd : ℝ → ℝ × ℝ,
      ODE.IsGlobalForwardODESol (cloudField aCE bCE) (univ ×ˢ Ioi 0) (1, 21 / 10) γ_fwd ∧
      ∀ t ≥ 0, γ_fwd t ∈ Icc (1 / 5 : ℝ) 2 ×ˢ Icc (1 / 5 : ℝ) 3 := by
  obtain ⟨hA1, hB1, hdAB, _, hH_nn, hH_ge1, _⟩ := primCE_properties
  have hV0_lt : lyapunovFun primACE primBCE 1 (1, 21 / 10) < 1 / 2 := by
    have hl2 : Real.log 2 < Real.log (21 / 10) := Real.log_lt_log (by norm_num) (by norm_num)
    simp only [lyapunovFun_apply, hA1, hB1]; norm_num; linarith [Real.log_two_gt_d9]
  have hsub_K : ∀ p : ℝ × ℝ, 0 < p.2 →
      lyapunovFun primACE primBCE 1 p ≤ lyapunovFun primACE primBCE 1 (1, 21 / 10) →
      p.1 ≤ 2 ∧ p.2 ∈ Icc (1 / 5 : ℝ) 3 := fun p hyp hVp ↦ by
    have hVp_half : lyapunovFun primACE primBCE 1 p < 1 / 2 := hVp.trans_lt hV0_lt
    have hy_nn : 0 ≤ p.2 - 1 - Real.log p.2 := by linarith [Real.log_le_sub_one_of_pos hyp]
    have hVp_eq : lyapunovFun primACE primBCE 1 p =
        lyapunovPotential primACE primBCE 1 p.1 + (p.2 - 1 - Real.log p.2) := by
      simp only [lyapunovFun_apply, lyapunovPotential_apply, div_one]; ring
    have hx_le2 : p.1 ≤ 2 := not_lt.mp fun hx2 ↦ by
      have hH2 := hH_ge1 p.1 (by linarith)
      have hc : 1 < (p.1 - 1) ^ 3 := by nlinarith
      have hsq : 1 < (p.1 - 1) ^ 2 := by nlinarith
      linarith
    have hy_lt : p.2 - 1 - Real.log p.2 < 1 / 2 := by linarith [hH_nn p.1]
    have hy_ge : 1 / 5 ≤ p.2 := not_lt.mp fun hlt ↦ by
      have hl : Real.log p.2 < -Real.log 5 := by
        simpa [Real.log_inv] using Real.log_lt_log hyp (by linarith : p.2 < (5 : ℝ)⁻¹)
      linarith [Real.log_five_gt_d9]
    have hy_le : p.2 ≤ 3 := not_lt.mp fun hgt ↦ by
      have hl := Real.log_le_sub_one_of_pos (by positivity : 0 < p.2 / 3)
      rw [Real.log_div hyp.ne' (by norm_num)] at hl; linarith [Real.log_three_lt_d9]
    exact ⟨hx_le2, hy_ge, hy_le⟩
  exact ODE.exists_globalForwardODESol_of_compact_trap
    (Ω := univ ×ˢ Ioi (0 : ℝ)) (K := Icc (1 / 5 : ℝ) 2 ×ˢ Icc (1 / 5 : ℝ) 3)
    (isOpen_univ.prod isOpen_Ioi) contDiff_cloudField_ce.locallyLipschitz.locallyLipschitzOn
    (isCompact_Icc.prod isCompact_Icc)
    (by rintro p ⟨_, hy1, _⟩; exact ⟨trivial, show 0 < p.2 by linarith⟩)
    (by norm_num) fun T _ γ_l hγ_l t ht ↦ by
      have hV_cont : ContinuousOn (fun s ↦ lyapunovFun primACE primBCE 1 (γ_l s)) (Icc 0 T) :=
        fun s hs ↦ by
          have hys : 0 < (γ_l s).2 := (hγ_l.mem_domain hs).2
          have hcV : ContinuousAt (lyapunovFun primACE primBCE 1) (γ_l s) := by
            simp only [lyapunovFun_def, lyapunovPotential_def, div_one]
            exact (((continuousAt_const.fun_mul (((hdAB _).2.continuousAt).comp
              continuousAt_fst)).fun_sub (((hdAB _).1.continuousAt).comp
              continuousAt_fst)).fun_add continuousAt_snd).fun_sub continuousAt_const |>.fun_sub
              ((Real.continuousAt_log hys.ne').comp continuousAt_snd |>.const_mul 1)
          exact hcV.comp_continuousWithinAt (hγ_l.continuousOn s hs)
      have hV_anti : AntitoneOn (fun s ↦ lyapunovFun primACE primBCE 1 (γ_l s)) (Icc 0 T) :=
        antitoneOn_of_deriv_nonpos (convex_Icc 0 T) hV_cont
          (fun s hs ↦ by
            rw [interior_Icc] at hs
            exact (hasDerivAt_lyapunovFun_comp zero_lt_one
              (hγ_l.mem_domain (Ioo_subset_Icc_self hs)).2 (hdAB _).1 (hdAB _).2
              (hγ_l.hasDerivAt hs)).differentiableAt.differentiableWithinAt)
          fun s hs ↦ by
            rw [interior_Icc] at hs
            have hd := hasDerivAt_lyapunovFun_comp zero_lt_one
              (hγ_l.mem_domain (Ioo_subset_Icc_self hs)).2 (hdAB _).1 (hdAB _).2
              (hγ_l.hasDerivAt hs)
            rw [hd.deriv, continuous_and_rel_rCE.2 (γ_l s).1]
            nlinarith [bCE_nonneg (γ_l s).1, (rCE_bounds.2 (γ_l s).1).le,
              sq_nonneg ((γ_l s).2 - 1), sq_nonneg (1 - (γ_l s).1)]
      have hall : ∀ s ∈ Icc 0 T, (γ_l s).1 ≤ 2 ∧ (γ_l s).2 ∈ Icc (1 / 5 : ℝ) 3 := fun s hs ↦
        hsub_K (γ_l s) (hγ_l.mem_domain hs).2
          (by simpa [hγ_l.apply_zero] using hV_anti ⟨le_rfl, ht.1.trans ht.2⟩ hs hs.1)
      have h0 := ODE.nonneg_of_hasDerivWithinAt_nonneg_when_neg_Icc
        (g := fun s ↦ (γ_l s).1 - 1 / 5) (g' := fun s ↦ (γ_l s).2 - (γ_l s).1)
        ((continuous_fst.comp_continuousOn hγ_l.continuousOn).fun_sub continuousOn_const)
        (by rw [hγ_l.apply_zero]; norm_num)
        (fun s hs ↦ by
          have hd := hasDerivWithinAt_fst (hγ_l.hasDerivWithinAt_Ici hs)
          rw [cloudField_fst] at hd; exact hd.sub_const (1 / 5))
        (fun s hs hlt ↦ by linarith [(hall s (Ico_subset_Icc_self hs)).2.1]) t ht
      exact ⟨⟨by linarith, (hall t ht).1⟩, (hall t ht).2⟩

private lemma ce_tendsto_and_overshoot {γ : ℝ → ℝ × ℝ} (hγ0 : γ 0 = (1, 21 / 10))
    (hγ_deriv : ∀ t : ℝ, HasDerivAt γ (cloudField aCE bCE (γ t)) t)
    (hγ_K : ∀ t ≥ 0, γ t ∈ Icc (1 / 5 : ℝ) 2 ×ˢ Icc (1 / 5 : ℝ) 3) :
    Tendsto γ atTop (𝓝 (1, 1)) ∧ ∃ t : ℝ, (2113 / 2000 : ℝ) < (γ t).1 := by
  obtain ⟨hA1, hB1, hdAB, hH_mono, hH_nn, hH_ge1, _⟩ := primCE_properties
  let K_p : Set (ℝ × ℝ) := Icc (1 / 5 : ℝ) 2 ×ˢ Icc (1 / 5 : ℝ) 3
  have hK_comp : IsCompact K_p := isCompact_Icc.prod isCompact_Icc
  obtain ⟨M, hM⟩ := (hK_comp.image contDiff_cloudField_ce.continuous).isBounded.exists_norm_le
  have hγ_lip : ∀ s ≥ 0, ∀ t ≥ 0, ‖γ t - γ s‖ ≤ M * |t - s| := fun s hs t ht ↦ by
    simpa only [Real.norm_eq_abs] using
      (convex_Ici (0 : ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun r _ ↦ (hγ_deriv r).hasDerivWithinAt) (fun r hr ↦ hM _ ⟨γ r, hγ_K r hr, rfl⟩) hs ht
  have hγ_uc : UniformContinuousOn γ (Ici 0) := Metric.uniformContinuousOn_iff.mpr fun ε hε ↦
    ⟨ε / (max M 1 + 1), div_pos hε (by positivity), fun s hs t ht hst ↦ by
      rw [dist_eq_norm]; rw [Real.dist_eq, abs_sub_comm] at hst
      have hm1 : 0 < max M 1 + 1 := by linarith [le_max_right M 1]
      calc ‖γ s - γ t‖ ≤ M * |s - t| := hγ_lip t ht s hs
        _ = M * |t - s| := by rw [abs_sub_comm]
        _ ≤ (max M 1 + 1) * |t - s| :=
            mul_le_mul_of_nonneg_right (by linarith [le_max_left M 1]) (abs_nonneg _)
        _ < (max M 1 + 1) * (ε / (max M 1 + 1)) := mul_lt_mul_of_pos_left hst hm1
        _ = ε := mul_div_cancel₀ ε hm1.ne'⟩
  let F : ℝ × ℝ → ℝ := fun p ↦ -bCE p.1 * (p.2 - 1) ^ 2 - rCE p.1 * (p.1 - 1) ^ 2
  have hF_cont : Continuous F :=
    ((contDiff_bCE.continuous.comp continuous_fst).neg.mul
      ((continuous_snd.sub continuous_const).pow 2)).sub
      ((continuous_and_rel_rCE.1.comp continuous_fst).mul
        ((continuous_fst.sub continuous_const).pow 2))
  have hVd : ∀ t ≥ 0, HasDerivAt (fun s ↦ lyapunovFun primACE primBCE 1 (γ s)) (F (γ t)) t :=
    fun t ht ↦ by
      have hrel := continuous_and_rel_rCE.2 (γ t).1
      exact (hasDerivAt_lyapunovFun_comp zero_lt_one (by linarith [(hγ_K t ht).2.1])
        (hdAB _).1 (hdAB _).2 (hγ_deriv t)).congr_deriv
        (by dsimp [F]; linear_combination (1 - (γ t).1) * hrel)
  let Vγ : ℝ → ℝ := fun s ↦ lyapunovFun primACE primBCE 1 (γ s)
  have hV_anti : AntitoneOn Vγ (Ici 0) := antitoneOn_of_deriv_nonpos (convex_Ici 0)
    (fun t ht ↦ (hVd t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ by
      rw [interior_Ici] at ht; exact (hVd t ht.le).differentiableAt.differentiableWithinAt)
    fun t ht ↦ by
      rw [interior_Ici] at ht; rw [(hVd t ht.le).deriv]; dsimp [F]
      nlinarith [bCE_nonneg (γ t).1, (rCE_bounds.2 (γ t).1).le,
        sq_nonneg ((γ t).2 - 1), sq_nonneg ((γ t).1 - 1)]
  have hV_bdd : BddBelow (Vγ '' Ici 0) := ⟨0, by
    rintro _ ⟨t, ht, rfl⟩
    have hlog := Real.log_le_sub_one_of_pos (by linarith [(hγ_K t ht).2.1] : 0 < (γ t).2)
    have hH := hH_nn (γ t).1; simp only [Vγ, lyapunovFun_def, div_one]; linarith⟩
  have hV_ne : (Vγ '' Ici 0).Nonempty := ⟨Vγ 0, 0, le_rfl, rfl⟩
  have hV_lim : Tendsto Vγ atTop (𝓝 (sInf (Vγ '' Ici 0))) := tendsto_order.mpr
    ⟨fun a ha ↦ (eventually_ge_atTop 0).mono fun t ht ↦
        ha.trans_le (csInf_le hV_bdd ⟨t, ht, rfl⟩),
      fun b hb ↦ by
        obtain ⟨_, ⟨t₁, ht₁, rfl⟩, hlt⟩ := exists_lt_of_csInf_lt hV_ne hb
        exact (eventually_ge_atTop t₁).mono fun t ht ↦
          (hV_anti ht₁ (ht₁.trans ht) ht).trans_lt hlt⟩
  have hF_lim : Tendsto (F ∘ γ) atTop (𝓝 0) :=
    ODE.tendsto_zero_of_uniformContinuousOn_of_hasDerivAt hV_lim hVd
      ((hK_comp.uniformContinuousOn_of_continuous hF_cont.continuousOn).comp hγ_uc hγ_K)
  have hx_sq_lim : Tendsto (fun t ↦ ((γ t).1 - 1) ^ 2) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using hF_lim.const_mul (-4 : ℝ)) (Eventually.of_forall fun _ ↦ sq_nonneg _)
      ((eventually_ge_atTop 0).mono fun t ht ↦ by
        have hr4 := rCE_bounds.1 (γ t).1 (by linarith [(hγ_K t ht).1.1])
        dsimp [F]
        nlinarith [bCE_nonneg (γ t).1, sq_nonneg ((γ t).2 - 1), sq_nonneg ((γ t).1 - 1)])
  have hx_lim : Tendsto (fun t ↦ (γ t).1) atTop (𝓝 1) := by
    have h_abs : Tendsto (fun t ↦ |(γ t).1 - 1|) atTop (𝓝 0) := by
      simpa only [Function.comp_def, Real.sqrt_sq_eq_abs, Real.sqrt_zero] using
        Real.continuous_sqrt.continuousAt.tendsto.comp hx_sq_lim
    have h_lim1 : Tendsto (fun t ↦ (γ t).1 - 1 + 1) atTop (𝓝 (0 + 1)) :=
      (tendsto_zero_iff_norm_tendsto_zero.mpr
        (by simpa only [Real.norm_eq_abs] using h_abs)).add_const (1 : ℝ)
    simpa only [sub_add_cancel, zero_add] using h_lim1
  have hdx_lim : Tendsto (fun t ↦ (γ t).2 - (γ t).1) atTop (𝓝 0) :=
    ODE.tendsto_zero_of_uniformContinuousOn_of_hasDerivAt hx_lim
      (fun t _ ↦ by have hd := hasDerivAt_fst (hγ_deriv t); rwa [cloudField_fst] at hd)
      ((hK_comp.uniformContinuousOn_of_continuous
        (continuous_snd.sub continuous_fst).continuousOn).comp hγ_uc hγ_K)
  refine ⟨hx_lim.prodMk_nhds (by simpa using hdx_lim.add hx_lim), ?_⟩
  let X : ℝ := 2113 / 2000
  by_contra hnot; push Not at hnot
  have hγ_cont : Continuous γ := continuous_iff_continuousAt.mpr fun t ↦ (hγ_deriv t).continuousAt
  obtain ⟨T₁, hT₁0, hT₁⟩ : ∃ T₁ ≥ 0, (γ T₁).2 ≤ (γ T₁).1 := by
    by_contra hgt; push Not at hgt
    have hsm : StrictMonoOn (fun t ↦ (γ t).1) (Ici 0) :=
      strictMonoOn_of_deriv_pos (convex_Ici 0) (continuous_fst.comp hγ_cont).continuousOn
        fun t ht ↦ by
          rw [interior_Ici] at ht
          have hd := hasDerivAt_fst (hγ_deriv t); rw [cloudField_fst] at hd
          rw [hd.deriv]; linarith [hgt t ht.le]
    have h01 : 1 < (γ 1).1 := by
      simpa [hγ0] using hsm self_mem_Ici (zero_le_one : (0 : ℝ) ≤ 1) zero_lt_one
    linarith [ge_of_tendsto hx_lim ((eventually_ge_atTop 1).mono fun t ht ↦
      hsm.monotoneOn (zero_le_one : (0 : ℝ) ≤ 1) (zero_le_one.trans ht) ht)]
  let S₂ : Set ℝ := {t ∈ Icc 0 T₁ | (γ t).2 ≤ (γ t).1}
  have hS₂_bdd : BddBelow S₂ := ⟨0, fun _ hs ↦ hs.1.1⟩
  have hS₂_cl : IsClosed S₂ := isClosed_Icc.inter
    (isClosed_le (continuous_snd.comp hγ_cont) (continuous_fst.comp hγ_cont))
  let t₂ : ℝ := sInf S₂
  have ht₂_mem : t₂ ∈ S₂ := hS₂_cl.csInf_mem ⟨T₁, ⟨hT₁0, le_rfl⟩, hT₁⟩ hS₂_bdd
  have ht₂_pos : 0 < t₂ := lt_of_le_of_ne ht₂_mem.1.1 fun h ↦ by
    have hm := h ▸ ht₂_mem.2; rw [hγ0] at hm; norm_num at hm
  have ht₂_eq : (γ t₂).2 = (γ t₂).1 := le_antisymm ht₂_mem.2 <| not_lt.mp fun hlt ↦ by
    obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp
      ((continuous_fst.comp hγ_cont).sub (continuous_snd.comp hγ_cont)).continuousAt
      ((γ t₂).1 - (γ t₂).2) (sub_pos.mpr hlt)
    let s : ℝ := max (t₂ / 2) (t₂ - δ / 2)
    have hs_lt : s < t₂ := max_lt (by linarith) (by linarith)
    have hs_dist : dist s t₂ < δ := by
      rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hs_lt)]
      have : t₂ - δ / 2 ≤ s := le_max_right _ _; linarith
    have hclose := abs_lt.mp (by simpa [Real.dist_eq] using hball hs_dist)
    exact (csInf_le hS₂_bdd ⟨⟨by positivity, hs_lt.le.trans ht₂_mem.1.2⟩, by linarith [hclose.1]⟩
      ).not_gt hs_lt
  have hx_mono : MonotoneOn (fun t ↦ (γ t).1) (Icc 0 t₂) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 t₂) (continuous_fst.comp hγ_cont).continuousOn
      (fun t _ ↦ (hasDerivAt_fst (hγ_deriv t)).differentiableAt.differentiableWithinAt)
      fun t ht ↦ by
        rw [interior_Icc] at ht
        have hd := hasDerivAt_fst (hγ_deriv t); rw [cloudField_fst] at hd; rw [hd.deriv]
        have hgt_t : (γ t).1 < (γ t).2 := not_le.mp fun hle ↦
          (csInf_le hS₂_bdd ⟨⟨ht.1.le, ht.2.le.trans ht₂_mem.1.2⟩, hle⟩).not_gt ht.2
        linarith
  have hx_ge1 : ∀ t ∈ Icc 0 t₂, 1 ≤ (γ t).1 := fun t ht ↦ by
    simpa [hγ0] using hx_mono ⟨le_rfl, ht₂_pos.le⟩ ht ht.1
  let H : ℝ → ℝ := lyapunovPotential primACE primBCE 1
  let J : ℝ → ℝ := fun t ↦ (γ t).2 - X * Real.log (γ t).2 + H (γ t).1
  have hJd : ∀ t ∈ Icc 0 t₂, HasDerivAt J (aCE (γ t).1 * ((γ t).1 - X)) t := fun t ht ↦ by
    have hb0 : bCE (γ t).1 = 0 := bCE_eq_zero_of_ge_one (hx_ge1 t ht)
    have hy_pos : 0 < (γ t).2 := by linarith [(hγ_K t ht.1).2.1]
    have hγt := hγ_deriv t; rw [cloudField_apply] at hγt
    have hxd := hasDerivAt_fst hγt
    have hyd : HasDerivAt (fun s ↦ (γ s).2) (aCE (γ t).1 * (γ t).2) t :=
      (hasDerivAt_snd hγt).congr_deriv (by rw [hb0]; ring)
    have h1 : HasDerivAt H (-aCE (γ t).1) (γ t).1 := by
      simpa only [H, lyapunovPotential_def] using
        (((hdAB (γ t).1).2.const_mul 1).fun_sub (hdAB (γ t).1).1).congr_deriv (by rw [hb0]; ring)
    have hHd : HasDerivAt (fun s ↦ H (γ s).1) (-aCE (γ t).1 * ((γ t).2 - (γ t).1)) t := by
      simpa only [Function.comp_def] using h1.comp t hxd
    exact ((hyd.fun_sub ((hyd.log hy_pos.ne').const_mul X)).fun_add hHd).congr_deriv
      (by field_simp [hy_pos.ne']; ring)
  have hJ_mono : MonotoneOn J (Icc 0 t₂) := monotoneOn_of_deriv_nonneg (convex_Icc 0 t₂)
    (fun t ht ↦ (hJd t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ by
      rw [interior_Icc] at ht
      exact (hJd t (Ioo_subset_Icc_self ht)).differentiableAt.differentiableWithinAt)
    fun t ht ↦ by
      rw [interior_Icc] at ht; rw [(hJd t (Ioo_subset_Icc_self ht)).deriv]
      have hx1 : 1 ≤ (γ t).1 := hx_ge1 t (Ioo_subset_Icc_self ht)
      have ha_np : aCE (γ t).1 ≤ 0 := hx1.eq_or_lt.elim
        (fun heq ↦ by rw [← heq]; norm_num [aCE, bCE, psiCE, dpsiCE, qSafe, qCE]) fun hlt ↦ by
          rw [aCE, ite_eq_right (by linarith), ite_eq_right (not_le_of_gt hlt)]
          nlinarith [sq_nonneg ((γ t).1 - 1)]
      exact mul_nonneg_of_nonpos_of_nonpos ha_np (by dsimp [X]; linarith [hnot t])
  have hJ0_le : J 0 ≤ J t₂ := hJ_mono ⟨le_rfl, ht₂_pos.le⟩ ⟨ht₂_pos.le, le_rfl⟩ ht₂_pos.le
  let s : ℝ := (γ t₂).1
  have hs1 : 1 ≤ s := hx_ge1 t₂ ⟨ht₂_pos.le, le_rfl⟩
  have hsX : s ≤ X := hnot t₂; have hs_pos : 0 < s := by linarith
  have hlog_s : 1 - 1 / s ≤ Real.log s := by
    have h := Real.log_le_sub_one_of_pos (one_div_pos.mpr hs_pos)
    rw [one_div, Real.log_inv] at h; linarith [one_div s]
  have hs_ub : s - X * Real.log s ≤ 1 := by
    have h1 : X * (1 - 1 / s) ≤ X * Real.log s :=
      mul_le_mul_of_nonneg_left hlog_s (by dsimp [X]; positivity)
    have h2 : 1 - (s - X * (1 - 1 / s)) = (s - 1) * (X - s) / s := by
      field_simp [hs_pos.ne']; ring
    have hdiv : 0 ≤ 1 - (s - X * (1 - 1 / s)) :=
      h2.symm ▸ div_nonneg (mul_nonneg (by linarith) (by linarith)) hs_pos.le
    exact (sub_le_sub_left h1 s).trans (sub_nonneg.mp hdiv)
  have hHs_le : H s ≤ H X := hH_mono.monotoneOn hs1 (by dsimp [X]; norm_num) hsX
  have hJt₂_ub : J t₂ ≤ 1 + H X := by dsimp [J]; rw [ht₂_eq]; linarith
  have hlog21 : Real.log (21 / 10) ≤ Real.log 2 + 1 / 20 := by
    have h1 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 21 / 20)
    rw [show (21 / 10 : ℝ) = 2 * (21 / 20) by norm_num, Real.log_mul (by norm_num) (by norm_num)]
    linarith
  have hH1 : H 1 = 0 := by simp [H, hA1, hB1]
  have hHX := hH_ge1 X (by dsimp [X]; norm_num); change H X = _ at hHX
  have hJ0_gt : 1 + H X < J 0 := by
    dsimp [J]; rw [hγ0, hH1, hHX]; dsimp [X]; linarith [Real.log_two_lt_d9]
  linarith

/-- Global `C¹` counterexample to Theorem 7.1 (`pde04-arxiv.tex`, lines 132--145) under its
literal third bullet `∀ x ≤ w, (a 0 + 1) * w * b x ≥ a x - a 0`: with `w = 1` and `z = 1`,
there exist `C¹` functions `a, b`, a continuous `r ≥ 0`, primitives `A, B` normalized at `z`,
and a genuine heteroclinic trajectory `γ` from `(0, 0)` to `(z, z)` satisfying every printed
hypothesis of Theorem 7.1 whose first coordinate strictly exceeds
`heteroclinicUpperBound A B univ (a 0) w z`. -/
theorem errata_thm71_unrepaired_heteroclinic_counterexample :
    let w : ℝ := 1
    let z : ℝ := 1
    0 < w ∧ w ≤ z ∧
      ∃ (a b r A B : ℝ → ℝ) (γ : ℝ → ℝ × ℝ),
        ContDiff ℝ 1 a ∧ ContDiff ℝ 1 b ∧ (∀ x : ℝ, 0 ≤ b x) ∧
        Continuous r ∧ (∀ x : ℝ, 0 ≤ r x) ∧ z < (a 0 + 1) * w ∧
        (∀ x : ℝ, z * b x - a x = -r x * (z - x)) ∧ (a 0 + 1) * w * b w = a w ∧ 0 < a 0 ∧
        (∀ x ≤ w, (a 0 + 1) * w * b x ≥ a x - a 0) ∧
        (∀ x ∈ Icc w z, ∀ y ∈ Icc z ((a 0 + 1) * w), deriv a x - deriv b x * y < 0) ∧
        (∀ x : ℝ, HasDerivAt A (a x) x ∧ HasDerivAt B (b x) x) ∧ A z = 0 ∧ B z = 0 ∧
        IsHeteroclinicTrajectory a b univ z γ ∧
        ∃ t : ℝ, heteroclinicUpperBound A B univ (a 0) w z < (γ t).1 := by
  intro w z
  obtain ⟨hA1, hB1, hdAB, _, _, _, hbound_lt⟩ := primCE_properties
  obtain ⟨γ_back, hb0, hb_bot, hb_d⟩ := exists_ce_backward
  obtain ⟨γ_fwd, hfwd_sol, hfwd_K⟩ := exists_ce_forward
  let γ : ℝ → ℝ × ℝ := fun t ↦ if 0 ≤ t then γ_fwd t else γ_back t
  have hγ0 : γ 0 = (1, 21 / 10) := by simp [γ, hfwd_sol.apply_zero]
  have hγ_deriv : ∀ t : ℝ, HasDerivAt γ (cloudField aCE bCE (γ t)) t := fun t ↦
    hasDerivAt_glue_zero (a := min t 0 - 1) (b := max t 0 + 1)
      (hb0.trans hfwd_sol.apply_zero.symm)
      (fun s hs ↦ (hb_d s hs.2.le).hasDerivAt (Iic_mem_nhds hs.2))
      (fun s hs ↦ hfwd_sol.hasDerivAt hs.1)
      (by simpa [hb0, hfwd_sol.apply_zero] using hb_d 0 le_rfl)
      (hfwd_sol.hasDerivWithinAt le_rfl)
      ⟨by linarith [min_le_left t 0], by linarith [le_max_left t 0]⟩
  have hγ_bot : Tendsto γ atBot (𝓝 (0, 0)) := hb_bot.congr'
    ((eventually_lt_atBot 0).mono fun _ ht ↦ (ite_eq_right (not_le_of_gt ht)).symm)
  obtain ⟨hγ_top, t_pk, ht_pk⟩ := ce_tendsto_and_overshoot hγ0 hγ_deriv
    (fun t ht ↦ by simpa only [γ, ite_eq_left ht] using hfwd_K t ht)
  refine ⟨zero_lt_one, le_rfl, aCE, bCE, rCE, primACE, primBCE, γ, contDiff_aCE, contDiff_bCE,
    bCE_nonneg, continuous_and_rel_rCE.1, fun x ↦ (rCE_bounds.2 x).le,
    by norm_num [aCE, w, z], continuous_and_rel_rCE.2,
    by norm_num [aCE, bCE, psiCE, dpsiCE, qSafe, qCE, w], by norm_num [aCE],
    fun x hx ↦ by
      rw [show aCE 0 = 1 by simp [aCE], show w = 1 from rfl]; linarith [thm71_bullet3_ce x hx],
    fun x hx y _ ↦ ?_, hdAB, hA1, hB1,
    isHeteroclinicTrajectory_iff.mpr ⟨hγ_deriv, fun _ ↦ trivial, hγ_bot, hγ_top⟩,
    t_pk, hbound_lt.trans ht_pk⟩
  obtain rfl : x = 1 := le_antisymm hx.2 hx.1
  rw [(hasDerivAt_aCE 1).deriv, (hasDerivAt_bCE 1).deriv]
  norm_num [daCE, dmidCE, dbCE, bCE, psiCE, dpsiCE, ddpsiCE, dqCE, qSafe, qCE]

/-! ## 4. Section 7 Corollary 3: Printed Logarithmic Coefficient and `κ = 1/3` Bound -/

/-- Literal printed logarithmic coefficient from Section 7, Corollary 3 (`pde04-arxiv.tex`,
line 205). -/
noncomputable def printedCKappa (κ : ℝ) : ℝ :=
  ((1 + κ) / (2 * κ)) * ((4 * κ + (1 + κ) ^ 3) / (4 * κ + (1 + κ) ^ 2))

/-- Literal printed normalization constant `D_κ` from Section 7, Corollary 3 (`pde04-arxiv.tex`,
line 208). -/
noncomputable def printedDKappa (κ : ℝ) : ℝ :=
  ((1 + 5 * κ) / (2 * κ)) * kappaZ κ + printedCKappa κ * Real.log (1 - kappaZ κ)

/-- Literal printed expression for `z B(x) - A(x)` in Section 7, Corollary 3 (`pde04-arxiv.tex`,
line 205). -/
noncomputable def printedKappaPotential (κ x : ℝ) : ℝ :=
  -((1 + 5 * κ) / (2 * κ)) * x - printedCKappa κ * Real.log (1 - x) + printedDKappa κ

@[simp]
theorem printedCKappa_apply (κ : ℝ) :
    printedCKappa κ = ((1 + κ) / (2 * κ)) * ((4 * κ + (1 + κ) ^ 3) / (4 * κ + (1 + κ) ^ 2)) := by
  rfl

@[simp]
theorem printedDKappa_apply (κ : ℝ) :
    printedDKappa κ =
      ((1 + 5 * κ) / (2 * κ)) * kappaZ κ + printedCKappa κ * Real.log (1 - kappaZ κ) := by rfl

@[simp]
theorem printedKappaPotential_apply (κ x : ℝ) :
    printedKappaPotential κ x =
      -((1 + 5 * κ) / (2 * κ)) * x - printedCKappa κ * Real.log (1 - x) + printedDKappa κ := by
  rfl

/-- Counterexample to the printed formulas in Section 7, Corollary 3 (`pde04-arxiv.tex`,
lines 205--239) at `κ = 1 / 3`: `lyapunovPotential` disagrees with `printedKappaPotential` at
`x = 1 / 2`, and the true bound `X` satisfies `311 / 500 < X` (refuting `X < 0.622`). -/
theorem errata_cor3_log_coeff_and_bound_counterexample :
    lyapunovPotential (kappaPrimA (1 / 3)) (kappaPrimB (1 / 3)) (kappaZ (1 / 3)) (1 / 2) ≠
      printedKappaPotential (1 / 3) (1 / 2) ∧
    (311 / 500 : ℝ) <
      heteroclinicUpperBound (kappaPrimA (1 / 3)) (kappaPrimB (1 / 3)) (Iio 1)
        (kappaA (1 / 3) 0) (kappaW (1 / 3)) (kappaZ (1 / 3)) := by
  have hz : kappaZ (1 / 3) = 3 / 7 := by norm_num [kappaZ_apply]
  have hw : kappaW (1 / 3) = 1 / 3 := by norm_num [kappaW_apply]
  have ha0 : kappaA (1 / 3) 0 = 2 := by norm_num [kappaA_apply]
  refine ⟨?_, ?_⟩
  · have hdiff :
        lyapunovPotential (kappaPrimA (1 / 3)) (kappaPrimB (1 / 3)) (kappaZ (1 / 3)) (1 / 2) -
          printedKappaPotential (1 / 3) (1 / 2) =
          (2 / 21 : ℝ) * (Real.log (1 / 2) - Real.log (4 / 7)) := by
      simp only [lyapunovPotential_apply, kappaPrimA_apply, kappaPrimB_apply,
        printedKappaPotential_apply, printedDKappa_apply, printedCKappa_apply, hz]; norm_num; ring
    have hlt : Real.log (1 / 2) < Real.log (4 / 7) := Real.log_lt_log (by norm_num) (by norm_num)
    exact fun heq ↦ by linarith [hdiff, sub_eq_zero.mpr heq]
  · let H : ℝ → ℝ := lyapunovPotential (kappaPrimA (1 / 3)) (kappaPrimB (1 / 3)) (kappaZ (1 / 3))
    let S : Set ℝ := Iio 1 ∩ Ici (kappaZ (1 / 3))
    let E : ℝ := heteroclinicEnergy (kappaA (1 / 3) 0) (kappaW (1 / 3)) (kappaZ (1 / 3))
    have hH_eq : ∀ x : ℝ, H x =
        -4 * (x - 3 / 7) - (16 / 7 : ℝ) * (Real.log (1 - x) - Real.log (4 / 7)) := fun x ↦ by
      simp only [H, lyapunovPotential_apply, kappaPrimA_apply, kappaPrimB_apply, hz]
      norm_num; ring
    have hS_eq : S = Ico (3 / 7 : ℝ) 1 := by
      ext x; simp only [S, mem_inter_iff, mem_Iio, mem_Ici, mem_Ico, hz, and_comm]
    have hdH : ∀ x < (1 : ℝ), HasDerivAt H ((28 * x - 12) / (7 * (1 - x))) x := fun x hx ↦ by
      have h1mx : 0 < 1 - x := by linarith
      have hd_in : HasDerivAt (fun u : ℝ ↦ 1 - u) (-1) x :=
        ((hasDerivAt_const x (1 : ℝ)).fun_sub (hasDerivAt_id' x)).congr_deriv (by ring)
      have hd_log := (hd_in.log h1mx.ne').sub_const (Real.log (4 / 7))
      have hd_lin : HasDerivAt (fun u : ℝ ↦ -4 * (u - 3 / 7)) (-4) x :=
        (((hasDerivAt_id' x).sub_const (3 / 7 : ℝ)).const_mul (-4 : ℝ)).congr_deriv (by ring)
      exact ((hd_lin.fun_sub (hd_log.const_mul (16 / 7 : ℝ))).congr_deriv
        (by field_simp [h1mx.ne']; ring)).congr_of_eventuallyEq (Eventually.of_forall hH_eq)
    have hH_cont : ContinuousOn H S := fun x hx ↦ (hdH x hx.1).continuousAt.continuousWithinAt
    have hH_strict : StrictMonoOn H S := by
      rw [hS_eq]
      refine strictMonoOn_of_deriv_pos (convex_Ico _ _) (hS_eq ▸ hH_cont) fun x hx ↦ ?_
      rw [interior_Ico] at hx; rw [(hdH x hx.2).deriv]
      exact div_pos (by linarith [hx.1]) (by linarith [hx.2])
    have h50_49 : Real.log (50 / 49 : ℝ) = Real.log 2 + 2 * Real.log 5 - 2 * Real.log 7 := by
      rw [Real.log_div (by norm_num) (by norm_num), show (50 : ℝ) = 2 * 5 ^ 2 by norm_num,
        show (49 : ℝ) = 7 ^ 2 by norm_num, Real.log_mul (by norm_num) (by norm_num),
        Real.log_pow, Real.log_pow]; norm_num
    have hlog7_lb : (Real.log 2 + 2 * Real.log 5 - 1 / 49) / 2 ≤ Real.log 7 := by
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 50 / 49), h50_49]
    have hlog7_ub : Real.log 7 ≤ (Real.log 2 + 2 * Real.log 5 - 1 / 50) / 2 := by
      have h49 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 49 / 50)
      rw [show (49 / 50 : ℝ) = (50 / 49 : ℝ)⁻¹ by norm_num, Real.log_inv, h50_49] at h49
      norm_num at h49; linarith
    have hE_eq : E = 4 / 7 - (3 / 7 : ℝ) * (Real.log 7 - Real.log 3) := by
      simp only [E, heteroclinicEnergy_apply, ha0, hw, hz]
      rw [show (2 + 1) * (1 / 3 : ℝ) / (3 / 7) = 7 / 3 by norm_num,
        Real.log_div (by norm_num) (by norm_num)]; ring
    have hH_lo : H (311 / 500) < E := by
      have hlog_a : Real.log (1 - (311 / 500 : ℝ)) - Real.log (4 / 7) =
          3 * Real.log 3 + 2 * Real.log 7 - 4 * Real.log 2 - 3 * Real.log 5 := by
        rw [show (1 : ℝ) - 311 / 500 = 3 ^ 3 * 7 / (2 ^ 2 * 5 ^ 3) by norm_num,
          show (4 / 7 : ℝ) = 2 ^ 2 / 7 by norm_num,
          Real.log_div (by positivity) (by positivity),
          Real.log_div (by positivity) (by positivity),
          Real.log_mul (by positivity) (by positivity),
          Real.log_mul (by positivity) (by positivity),
          Real.log_pow, Real.log_pow, Real.log_pow]; norm_num; ring
      rw [hH_eq, hlog_a, hE_eq]
      linarith [Real.log_two_lt_d9, Real.log_three_gt_d9, Real.log_five_lt_d9, hlog7_lb]
    have hH_hi : E ≤ H (4 / 5) := by
      have hlog_b : Real.log (1 - (4 / 5 : ℝ)) - Real.log (4 / 7) =
          Real.log 7 - 2 * Real.log 2 - Real.log 5 := by
        rw [show (1 : ℝ) - 4 / 5 = 1 / 5 by norm_num, show (4 / 7 : ℝ) = 2 ^ 2 / 7 by norm_num,
          Real.log_div (by norm_num) (by norm_num), Real.log_div (by positivity) (by norm_num),
          Real.log_one, Real.log_pow]; norm_num; ring
      rw [hH_eq, hlog_b, hE_eq]
      linarith [Real.log_two_gt_d9, Real.log_three_lt_d9, Real.log_five_gt_d9, hlog7_ub]
    have hsub_Icc : Icc (311 / 500 : ℝ) (4 / 5) ⊆ S := by
      rw [hS_eq]; exact fun x hx ↦ ⟨by linarith [hx.1], by linarith [hx.2]⟩
    obtain ⟨hx_Icc, hxeq⟩ := invFunOn_mem_Icc_eq (by norm_num : (311 / 500 : ℝ) ≤ 4 / 5)
      hsub_Icc hH_strict (hH_cont.mono hsub_Icc) hH_lo.le hH_hi
    rw [heteroclinicUpperBound_def]
    exact lt_of_le_of_ne hx_Icc.1 fun h ↦ hH_lo.ne (h ▸ hxeq)

/-! ## 5. Remark 2 Reversed Ordering and Section 8 Degenerate Equilibrium -/

/-- Counterexample to the printed order `w ≥ z ≥ x₀` in Section 7, Remark 2 (`pde04-arxiv.tex`,
line 246): for Corollary 1 (`relA`, `relB` on `Iio 1`), `w = 1 / 3 < z = 1 / 2 < x₀ = 2 / 3`. -/
theorem errata_remark2_order_counterexample :
    (∀ x < 1, relA x = 0 ↔ x = 2 / 3) ∧ (1 / 2 : ℝ) * relB (1 / 2) = relA (1 / 2) ∧
      (relA 0 + 1) * (1 / 3 : ℝ) * relB (1 / 3) = relA (1 / 3) ∧
      (1 / 3 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) < 2 / 3 := by
  refine ⟨fun x hx ↦ ?_, by norm_num [relA_apply, relB_apply],
    by norm_num [relA_apply, relB_apply], by norm_num, by norm_num⟩
  rw [relA_apply, div_eq_zero_iff]; simp only [show 1 - x ≠ 0 by linarith, or_false]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Counterexample to Section 8's unqualified claim (`pde04-arxiv.tex`, line 257) that `a(z) > -1`
under `z * b(x) - a(x) = -r(x) * (z - x)` (`r ≥ 0`, `b ≥ 0`, `z > 0`) suffices for asymptotic
stability of `(z, z)`: for `a ≡ 0`, `b ≡ 0`, `r ≡ 0`, and `z = 1`, `(1, 1)` is not locally
asymptotically stable. -/
theorem errata_sec8_zero_field_not_asymptotically_stable :
    let a : ℝ → ℝ := fun _ ↦ 0
    let b : ℝ → ℝ := fun _ ↦ 0
    let r : ℝ → ℝ := fun _ ↦ 0
    let z : ℝ := 1
    0 < z ∧ ContDiff ℝ (⊤ : ℕ∞) a ∧ ContDiff ℝ (⊤ : ℕ∞) b ∧
      Continuous r ∧ (∀ x : ℝ, 0 ≤ b x ∧ 0 ≤ r x) ∧
      (∀ x : ℝ, z * b x - a x = -r x * (z - x)) ∧ -1 < a z ∧
      ¬ ODE.IsLocallyAsymptoticallyStable (cloudField a b) (z, z) := by
  intro a b r z
  refine ⟨zero_lt_one, contDiff_const, contDiff_const, continuous_const,
    fun _ ↦ ⟨le_rfl, le_rfl⟩, fun _ ↦ by simp [a, b, r], by norm_num [a], fun hstab ↦ ?_⟩
  obtain ⟨_, δ, hδ, hattr⟩ := ODE.isLocallyAsymptoticallyStable_iff.mp hstab
  let c : ℝ := 1 + δ / 2; let γ : ℝ → ℝ × ℝ := fun _ ↦ (c, c)
  have hsol : ODE.IsGlobalForwardODESol (cloudField a b) univ (γ 0) γ :=
    ⟨rfl, fun _ _ ↦ trivial, fun t _ ↦ by
      rw [show cloudField a b (γ t) = (0, 0) by simp [γ, a, b]]
      exact hasDerivWithinAt_const t (Ici 0) (c, c)⟩
  have hdist : ‖γ 0 - (z, z)‖ < δ := by
    rw [show γ 0 - (z, z) = (δ / 2, δ / 2) by ext <;> simp [γ, c, z],
      Prod.norm_mk, Real.norm_eq_abs, max_self, abs_of_pos (half_pos hδ)]; linarith
  have hc1 : c = 1 := by
    simpa [z] using
      congrArg Prod.fst (tendsto_nhds_unique tendsto_const_nhds (hattr γ hsol hdist))
  linarith [show c = 1 + δ / 2 from rfl]

/-! ## 6. Section 6 Example 4, Section 8 Eigenvalue Formulas, and Section 10 Numerical Typos -/

/-- Counterexample to Section 6, Example 4 (`pde04-arxiv.tex`, line 121), where the printed
Lyapunov formula omits the factor `2` on the left-hand side: at `κ = 1` and `(x, y) = (0, 2)`,
`lyapunovFun` equals `3 - (5 / 2) * Real.log 2 > 0`, whereas the printed right-hand side equals
`2 * (3 - (5 / 2) * Real.log 2)`. -/
theorem errata_sec6_example4_missing_two_counterexample :
    lyapunovFun (kappaPrimA 1) (kappaPrimB 1) (kappaZ 1) (0, 2) ≠
      2 * 2 - (5 + 1 / 1) * 0 -
        2 * kappaZ 1 * Real.log (2 * (1 - 0) ^ deltaKappa 1) + constCKappa 1 := by
  have h2 := two_mul_kappa_lyapunovFun (κ := 1) (x := 0) (y := 2)
    zero_lt_one zero_lt_one zero_lt_two
  have hV : lyapunovFun (kappaPrimA 1) (kappaPrimB 1) (kappaZ 1) (0, 2) =
      3 - (5 / 2 : ℝ) * Real.log 2 := by
    have hz : kappaZ 1 = 1 / 2 := by norm_num [kappaZ_apply]
    simp only [lyapunovFun_apply, kappaPrimA_apply, kappaPrimB_apply, hz]
    rw [show (1 : ℝ) - 0 = 1 by norm_num, Real.log_one,
      show (1 : ℝ) - 1 / 2 = (2 : ℝ)⁻¹ by norm_num, Real.log_inv,
      show (2 : ℝ) / (1 / 2) = (2 : ℝ) ^ 2 by norm_num, Real.log_pow]
    norm_num; ring
  intro heq
  linarith [h2, heq, hV, Real.log_two_lt_d9]

/-- Counterexample to Section 8 (`pde04-arxiv.tex`, line 257), which claims that the eigenvalues
of `jacobianStationary a z r` satisfy `μ.re = -(1 + a)` when `4 * z * r > (1 - a) ^ 2` (missing
the factor `1 / 2`) and `μ.re < -2 * a` when `4 * z * r ≤ (1 - a) ^ 2`:
(a) for `(az, z, rz) = (1, 1 / 2, 6)` (`4 * z * rz = 12 > 0`), `μ₁ = -1 + i * √3` is a root with
`μ₁.re = -1 ≠ -(1 + 1)`;
(b) for `(az, z, rz) = (1, 1, 0)` (`4 * z * rz = 0 ≤ 0`), `μ₂ = -1` is a root with
`¬ (μ₂.re < -2 * 1)`. -/
theorem errata_sec8_eigenvalue_formula_counterexample :
    let μ₁ : ℂ := -1 + Complex.I * Real.sqrt 3
    let μ₂ : ℂ := -1
    (1 - (1 : ℝ)) ^ 2 < 4 * (1 / 2 : ℝ) * 6 ∧
      ((jacobianStationary 1 (1 / 2) 6).map Complex.ofReal).charpoly.eval μ₁ = 0 ∧
      μ₁.re ≠ -(1 + 1) ∧
    4 * (1 : ℝ) * 0 ≤ (1 - (1 : ℝ)) ^ 2 ∧
      ((jacobianStationary 1 1 0).map Complex.ofReal).charpoly.eval μ₂ = 0 ∧
      ¬ (μ₂.re < -2 * 1) := by
  intro μ₁ μ₂
  have hroot1 :
      ((jacobianStationary 1 (1 / 2) 6).map Complex.ofReal).charpoly.eval μ₁ = 0 := by
    simpa only [rel_stationary_values.1] using (rel_stationary_eigenvalues μ₁).mpr (Or.inl rfl)
  have hroot2 :
      ((jacobianStationary 1 1 0).map Complex.ofReal).charpoly.eval μ₂ = 0 := by
    rw [ODE.isPlanarCharRoot_iff_charpoly, ODE.isPlanarCharRoot_iff]
    norm_num [μ₂, jacobianStationary_apply]
  refine ⟨by norm_num, hroot1, by simp [μ₁], by norm_num, hroot2, by norm_num [μ₂]⟩

/-- Counterexample to the printed numerical decimal values in Section 10 (`pde04-arxiv.tex`,
lines 293--294): `8 / 9 < 0.89 ≠ 0.97` and `0.97 < 12 * √2 - 16 ≠ 0.95`. -/
theorem errata_sec10_numerical_typos_counterexample :
    (8 : ℝ) / 9 < 89 / 100 ∧ (8 : ℝ) / 9 ≠ 97 / 100 ∧
      (97 / 100 : ℝ) < 12 * Real.sqrt 2 - 16 ∧ 12 * Real.sqrt 2 - 16 ≠ 95 / 100 := by
  have h1 : (8 : ℝ) / 9 < 89 / 100 := by norm_num
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h2 : (97 / 100 : ℝ) < 12 * Real.sqrt 2 - 16 := by nlinarith [Real.sqrt_nonneg 2]
  exact ⟨h1, by linarith, h2, by linarith⟩

end Papers.arxiv_2412_20791
