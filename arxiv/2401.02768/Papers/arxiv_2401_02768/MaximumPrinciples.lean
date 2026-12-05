module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thalia D. Jeffres, Leonardo Solanilla,
   "Gauss Curvature Flow on Surfaces of Revolution -- The Noncompact Case", arXiv:2401.02768v1,
   https://arxiv.org/abs/2401.02768v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_02768.HolderFramework
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Whole-Space and Finite-Interval Maximum Principles for the Modified Flow

Formalizes Section 4 of Jeffres & Solanilla (`arXiv:2401.02768`, `main.tex` L194–280),
proven under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):
1. Krylov's `cosh` barrier `krylovUpperBarrier` and the strict subsolution inequality
   `linearizedParabolicOp_krylovUpperBarrier_lt_zero` for `λ > 4 / m` (`L219–226`).
2. The whole-space upper and lower comparison lemmas on `ℝ × [0, T]`
   (`wholeSpace_modifiedOp_le_of_initial_le` and `wholeSpace_modifiedOp_ge_of_initial_ge`,
   `L209–261`).
3. Uniform `C⁰` bounds `0 ≤ u ≤ M_up` for the Schaefer homotopy family `σ ∈ [0, 1]`
   (`wholeSpace_sigma_family_bounds`, `L264–274`) and `m ≤ u ≤ M_up` with `g(u) = u` at `σ = 1`
   (`wholeSpace_sigma_one_bounds_and_trunc_eq`, `L276–280`).
4. Finite-interval comparison and `C⁰` bounds on `[-R, R] × [0, T]`
   (`finiteInterval_modifiedOp_le_of_subsolution`, `finiteInterval_modifiedOp_le_and_ge`).
5. `TauCeti.ParabolicC2HolderSpace` wrappers (`parabolicC2_le_of_initial_le`,
   `parabolicC2_ge_of_initial_ge`, `parabolicC2_sigma_family_bounds`,
   `parabolicC2_sigma_one_bounds`).

## Source correspondence

* Section 4 (`main.tex` L194–280): `P` (`L207`), whole-space lemma (`L209–257`), lower bound
  (`L260–261`), `σ ∈ [0, 1]` bounds (`L264–274`), and `g(u) = u` at `σ = 1` (`L276–280`).

## Formalization notes

None for Section 4 (`main.tex` L194–280).
-/

public section

namespace Papers.arxiv_2401_02768

noncomputable section

open Filter Function Metric Set Topology
open TauCeti (ParabolicC2HolderSpace ParabolicSpaceTime)
open scoped NNReal

/-! ### 1. Krylov Barrier and Modified Operator Symmetry -/

/-- Krylov's spatial `cosh` barrier `M + 2 * (a / cosh R) * exp (lam * t) * cosh x` (`L219`). -/
def krylovUpperBarrier (M a lam R x t : ℝ) : ℝ :=
  M + 2 * (a / Real.cosh R) * Real.exp (lam * t) * Real.cosh x

theorem krylovUpperBarrier_def (M a lam R : ℝ) :
    krylovUpperBarrier M a lam R =
      fun x t ↦ M + 2 * (a / Real.cosh R) * Real.exp (lam * t) * Real.cosh x := by
  rfl

@[simp]
theorem krylovUpperBarrier_apply (M a lam R x t : ℝ) :
    krylovUpperBarrier M a lam R x t =
      M + 2 * (a / Real.cosh R) * Real.exp (lam * t) * Real.cosh x := by
  rfl

private lemma continuous_krylovUpperBarrier (M a lam R : ℝ) :
    Continuous (fun p : ℝ × ℝ ↦ krylovUpperBarrier M a lam R p.1 p.2) := by
  simp only [krylovUpperBarrier_def]
  exact continuous_const.add
    (((continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_snd)))).mul
      (Real.continuous_cosh.comp continuous_fst))

private lemma hasDerivAt_krylovUpperBarrier_t (M a lam R x t : ℝ) :
    HasDerivAt (krylovUpperBarrier M a lam R x)
      (2 * (a / Real.cosh R) * (lam * Real.exp (lam * t)) * Real.cosh x) t := by
  have h1 : HasDerivAt (fun s : ℝ ↦ lam * s) lam t := by
    simpa using (hasDerivAt_id t).const_mul lam
  have h2 : HasDerivAt (fun s : ℝ ↦ Real.exp (lam * s)) (Real.exp (lam * t) * lam) t :=
    (Real.hasDerivAt_exp (lam * t)).comp t h1
  have h3 : HasDerivAt (fun s : ℝ ↦ M + 2 * (a / Real.cosh R) * Real.exp (lam * s) * Real.cosh x)
      (2 * (a / Real.cosh R) * (Real.exp (lam * t) * lam) * Real.cosh x) t :=
    (((h2.const_mul (2 * (a / Real.cosh R))).mul_const (Real.cosh x)).const_add M)
  convert h3 using 1
  · funext s
    rw [krylovUpperBarrier_apply]
  · ring

private lemma differentiableAt_krylovUpperBarrier_x (M a lam R x t : ℝ) :
    DifferentiableAt ℝ (fun y ↦ krylovUpperBarrier M a lam R y t) x := by
  simp only [krylovUpperBarrier_def]
  exact ((Real.differentiableAt_cosh).const_mul _).const_add M

private lemma deriv_krylovUpperBarrier_x (M a lam R y t : ℝ) :
    deriv (fun z ↦ krylovUpperBarrier M a lam R z t) y =
      2 * (a / Real.cosh R) * Real.exp (lam * t) * Real.sinh y := by
  have h1 : HasDerivAt (fun z ↦ M + 2 * (a / Real.cosh R) * Real.exp (lam * t) * Real.cosh z)
      (2 * (a / Real.cosh R) * Real.exp (lam * t) * Real.sinh y) y :=
    ((Real.hasDerivAt_cosh y).const_mul (2 * (a / Real.cosh R) * Real.exp (lam * t))).const_add M
  have hfn : (fun z ↦ krylovUpperBarrier M a lam R z t) =
      fun z ↦ M + 2 * (a / Real.cosh R) * Real.exp (lam * t) * Real.cosh z :=
    funext fun z ↦ krylovUpperBarrier_apply M a lam R z t
  rw [hfn]
  exact h1.deriv

private lemma differentiableAt_deriv_krylovUpperBarrier_x (M a lam R x t : ℝ) :
    DifferentiableAt ℝ (deriv (fun y ↦ krylovUpperBarrier M a lam R y t)) x := by
  have heq : deriv (fun y ↦ krylovUpperBarrier M a lam R y t) =
      fun y ↦ 2 * (a / Real.cosh R) * Real.exp (lam * t) * Real.sinh y :=
    funext fun y ↦ deriv_krylovUpperBarrier_x M a lam R y t
  rw [heq]
  exact (Real.differentiableAt_sinh).const_mul _

private lemma deriv_deriv_krylovUpperBarrier_x (M a lam R x t : ℝ) :
    deriv (deriv (fun y ↦ krylovUpperBarrier M a lam R y t)) x =
      2 * (a / Real.cosh R) * Real.exp (lam * t) * Real.cosh x := by
  have heq : deriv (fun y ↦ krylovUpperBarrier M a lam R y t) =
      fun y ↦ 2 * (a / Real.cosh R) * Real.exp (lam * t) * Real.sinh y :=
    funext fun y ↦ deriv_krylovUpperBarrier_x M a lam R y t
  rw [heq]
  exact ((Real.hasDerivAt_sinh x).const_mul (2 * (a / Real.cosh R) * Real.exp (lam * t))).deriv

/-- Pointwise strict barrier inequality `\overline{P} v < 0` for `lam > 4 / m` (`L221–226`). -/
theorem linearizedParabolicOp_krylovUpperBarrier_lt_zero {m a lam : ℝ}
    (hm : 0 < m) (ha : 0 < a) (hlam : 4 / m < lam)
    (u : ℝ → ℝ → ℝ) (M R x t : ℝ) :
    linearizedParabolicOp m u (krylovUpperBarrier M a lam R) x t < 0 := by
  rw [linearizedParabolicOp_def, (hasDerivAt_krylovUpperBarrier_t M a lam R x t).deriv,
    deriv_deriv_krylovUpperBarrier_x]
  set A : ℝ := 2 * (a / Real.cosh R) * Real.exp (lam * t) * Real.cosh x
  have hA_pos : 0 < A := by
    have h1 : 0 < Real.cosh R := Real.cosh_pos R
    have h2 : 0 < Real.exp (lam * t) := Real.exp_pos _
    have h3 : 0 < Real.cosh x := Real.cosh_pos x
    dsimp only [A]
    positivity
  have hdiff_le :
      modifiedDiffusivity m (u x t) (deriv (fun y ↦ krylovUpperBarrier M a lam R y t) x) ≤
        4 / m :=
    modifiedDiffusivity_le_four_div hm _ _
  have hfac :
      -(2 * (a / Real.cosh R) * (lam * Real.exp (lam * t)) * Real.cosh x) +
          modifiedDiffusivity m (u x t) (deriv (fun y ↦ krylovUpperBarrier M a lam R y t) x) *
            (2 * (a / Real.cosh R) * Real.exp (lam * t) * Real.cosh x) =
        A * (-lam +
          modifiedDiffusivity m (u x t) (deriv (fun y ↦ krylovUpperBarrier M a lam R y t) x)) := by
    dsimp only [A]
    ring
  rw [hfac]
  exact mul_neg_of_pos_of_neg hA_pos (by linarith)

/-- Symmetry of `modifiedParabolicOp` under negation of `u`, using evenness of `g` (`L260`). -/
theorem modifiedParabolicOp_neg (m : ℝ) (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    modifiedParabolicOp m (fun y s ↦ -u y s) x t = -modifiedParabolicOp m u x t := by
  rw [modifiedParabolicOp_def, modifiedParabolicOp_def, modifiedDiffusivity_def,
    modifiedDiffusivity_def, smoothTruncG_even]
  have ht : deriv (fun s ↦ -u x s) t = -deriv (u x) t := deriv.neg
  have hx1 : deriv (fun y ↦ -u y t) x = -deriv (fun y ↦ u y t) x := deriv.neg
  have hx2 : deriv (deriv (fun y ↦ -u y t)) x = -deriv (deriv (fun y ↦ u y t)) x := by
    have hfn : deriv (fun y ↦ -u y t) = fun y ↦ -deriv (fun z ↦ u z t) y :=
      funext fun y ↦ deriv.neg
    rw [hfn]
    exact deriv.neg
  rw [ht, hx1, hx2, neg_sq]
  ring

/-! ### 2. Whole-Space Upper and Lower Maximum Principles (`L209–261`) -/

private lemma le_at_right_endpoint_of_le_Ico {g : ℝ → ℝ} {T C₀ : ℝ} (hT : 0 < T)
    (hg_cont : ContinuousOn g (Set.Icc 0 T))
    (hg_le : ∀ t ∈ Set.Ico (0 : ℝ) T, g t ≤ C₀) :
    g T ≤ C₀ := by
  have hcont_at : ContinuousWithinAt g (Set.Icc 0 T) T := hg_cont T (right_mem_Icc.mpr hT.le)
  have hle_filt : 𝓝[<] T ≤ 𝓝[Set.Icc 0 T] T := by
    rw [nhdsWithin_le_iff]
    filter_upwards [Ioo_mem_nhdsLT hT] with s hs
    exact Set.Ioo_subset_Icc_self hs
  have htend : Tendsto g (𝓝[<] T) (𝓝 (g T)) := hcont_at.tendsto.mono_left hle_filt
  have hev : ∀ᶠ s in 𝓝[<] T, g s ≤ C₀ := by
    filter_upwards [Ioo_mem_nhdsLT hT] with s hs
    exact hg_le s ⟨hs.1.le, hs.2⟩
  exact le_of_tendsto htend hev

/-- **Whole-space parabolic upper maximum principle (`Section 4`, `L209–257`)**:
if `u` is bounded and continuous on `ℝ × [0, T]`, solves `modifiedParabolicOp m u ≥ 0` on
`ℝ × (0, T)`, and `u(·, 0) ≤ M`, then `u ≤ M` on `ℝ × [0, T]`. -/
theorem wholeSpace_modifiedOp_le_of_initial_le {m T M a : ℝ}
    (hm : 0 < m) (hT : 0 < T) {u : ℝ → ℝ → ℝ}
    (hu_bd : ∀ x : ℝ, ∀ t ∈ Set.Icc (0 : ℝ) T, |u x t| ≤ a)
    (hu_cont : ContinuousOn (fun p : ℝ × ℝ ↦ u p.1 p.2) (Set.univ ×ˢ Set.Icc 0 T))
    (hu_x1 : ∀ x : ℝ, ∀ t ∈ Set.Ioo (0 : ℝ) T, DifferentiableAt ℝ (fun y ↦ u y t) x)
    (hu_x2 : ∀ x : ℝ, ∀ t ∈ Set.Ioo (0 : ℝ) T,
      DifferentiableAt ℝ (deriv (fun y ↦ u y t)) x)
    (hu_t : ∀ x : ℝ, ∀ t ∈ Set.Ioo (0 : ℝ) T, DifferentiableAt ℝ (u x) t)
    (hpde : ∀ x : ℝ, ∀ t ∈ Set.Ioo (0 : ℝ) T, 0 ≤ modifiedParabolicOp m u x t)
    (hinit : ∀ x : ℝ, u x 0 ≤ M) :
    ∀ x : ℝ, ∀ t ∈ Set.Icc (0 : ℝ) T, u x t ≤ M := by
  have ha_nonneg : 0 ≤ a := (abs_nonneg (u 0 0)).trans (hu_bd 0 0 (left_mem_Icc.mpr hT.le))
  rcases eq_or_lt_of_le ha_nonneg with ha0 | ha_pos
  · intro x t ht
    have hux : u x t = 0 := abs_nonpos_iff.mp ((hu_bd x t ht).trans_eq ha0.symm)
    have h00 : u 0 0 = 0 := abs_nonpos_iff.mp
      ((hu_bd 0 0 (left_mem_Icc.mpr hT.le)).trans_eq ha0.symm)
    linarith [hinit 0]
  · set lam : ℝ := 4 / m + 1
    have hlam_gt : 4 / m < lam := by dsimp only [lam]; linarith
    have hlam_nn : 0 ≤ lam := by dsimp only [lam]; positivity
    have hM_ge : -a ≤ M := by
      have h0 := abs_le.mp (hu_bd 0 0 (left_mem_Icc.mpr hT.le))
      linarith [hinit 0]
    have hbarrier : ∀ R > 0, ∀ T' ∈ Set.Ioo (0 : ℝ) T, ∀ x ∈ Set.Icc (-R) R,
        ∀ t ∈ Set.Icc (0 : ℝ) T', u x t ≤ krylovUpperBarrier M a lam R x t := by
      intro R hR T' hT' x hx t ht
      let v := krylovUpperBarrier M a lam R
      let w : ℝ → ℝ → ℝ := fun y s ↦ u y s - v y s
      let A : ℝ → ℝ → ℝ := fun y s ↦
        modifiedDiffusivity m (u y s) (deriv (fun z ↦ u z s) y)
      let B : ℝ → ℝ → ℝ := fun y s ↦
        ((modifiedDiffusivity m (u y s) (deriv (fun z ↦ u z s) y) -
            modifiedDiffusivity m (u y s) (deriv (fun z ↦ v z s) y)) /
          (deriv (fun z ↦ u z s) y - deriv (fun z ↦ v z s) y)) *
          deriv (deriv (fun z ↦ v z s)) y
      let wt : ℝ → ℝ → ℝ := fun y s ↦ deriv (u y) s - deriv (v y) s
      have hside : ∀ y : ℝ, Real.cosh y = Real.cosh R → ∀ s ∈ Set.Icc (0 : ℝ) T', w y s ≤ 0 := by
        intro y hy s hs
        have hs_T : s ∈ Set.Icc 0 T := ⟨hs.1, hs.2.trans hT'.2.le⟩
        have hu_le : u y s ≤ a := (abs_le.mp (hu_bd y s hs_T)).2
        have hexp : 1 ≤ Real.exp (lam * s) := Real.one_le_exp (mul_nonneg hlam_nn hs.1)
        have hv_eq : v y s = M + 2 * a * Real.exp (lam * s) := by
          dsimp only [v]
          rw [krylovUpperBarrier_apply, hy]
          have hc : Real.cosh R ≠ 0 := (Real.cosh_pos R).ne'
          field_simp [hc]
        dsimp only [w]
        rw [hv_eq]
        nlinarith
      have hsub_le : w x t ≤ 0 := by
        refine finiteInterval_parabolic_le_of_strict_subsolution (neg_lt_self hR) hT'.1
          (w := w) (A := A) (B := B) (wt := wt) ?_ ?_ ?_ ?_ ?_ ?_ ?_
          (hside (-R) (Real.cosh_neg R)) (hside R rfl) x hx t ht
        · have hsub : Set.Icc (-R) R ×ˢ Set.Icc 0 T' ⊆ Set.univ ×ˢ Set.Icc 0 T :=
            Set.prod_mono (Set.subset_univ _) (Set.Icc_subset_Icc_right hT'.2.le)
          exact (hu_cont.mono hsub).sub (continuous_krylovUpperBarrier M a lam R).continuousOn
        · intro y _ s _
          exact (modifiedDiffusivity_pos hm _ _).le
        · intro y _ s hs
          have hs_oo : s ∈ Set.Ioo 0 T := ⟨hs.1, hs.2.trans_lt hT'.2⟩
          exact (hu_x1 y s hs_oo).sub (differentiableAt_krylovUpperBarrier_x M a lam R y s)
        · intro y _ s hs
          have hs_oo : s ∈ Set.Ioo 0 T := ⟨hs.1, hs.2.trans_lt hT'.2⟩
          have heq : deriv (fun z ↦ w z s) =
              fun z ↦ deriv (fun r ↦ u r s) z - deriv (fun r ↦ v r s) z := funext fun z ↦
            deriv_sub (hu_x1 z s hs_oo) (differentiableAt_krylovUpperBarrier_x M a lam R z s)
          rw [heq]
          exact (hu_x2 y s hs_oo).sub (differentiableAt_deriv_krylovUpperBarrier_x M a lam R y s)
        · intro y _ s hs
          have hs_oo : s ∈ Set.Ioo 0 T := ⟨hs.1, hs.2.trans_lt hT'.2⟩
          have hd := ((hu_t y s hs_oo).hasDerivAt.sub
            (hasDerivAt_krylovUpperBarrier_t M a lam R y s)).hasDerivWithinAt
            (s := Set.Icc 0 T')
          rw [← (hasDerivAt_krylovUpperBarrier_t M a lam R y s).deriv] at hd
          exact hd
        · intro y _ s hs
          have hs_oo : s ∈ Set.Ioo 0 T := ⟨hs.1, hs.2.trans_lt hT'.2⟩
          have hwx : deriv (fun z ↦ w z s) y =
              deriv (fun z ↦ u z s) y - deriv (fun z ↦ v z s) y :=
            deriv_sub (hu_x1 y s hs_oo) (differentiableAt_krylovUpperBarrier_x M a lam R y s)
          have hwxx : deriv (deriv (fun z ↦ w z s)) y =
              deriv (deriv (fun z ↦ u z s)) y - deriv (deriv (fun z ↦ v z s)) y := by
            have heq : deriv (fun z ↦ w z s) =
                fun z ↦ deriv (fun r ↦ u r s) z - deriv (fun r ↦ v r s) z := funext fun z ↦
              deriv_sub (hu_x1 z s hs_oo) (differentiableAt_krylovUpperBarrier_x M a lam R z s)
            rw [heq]
            exact deriv_sub (hu_x2 y s hs_oo)
              (differentiableAt_deriv_krylovUpperBarrier_x M a lam R y s)
          have hwt : wt y s = deriv (u y) s - deriv (v y) s := rfl
          have hBmul :
              B y s * deriv (fun z ↦ w z s) y =
                (modifiedDiffusivity m (u y s) (deriv (fun z ↦ u z s) y) -
                  modifiedDiffusivity m (u y s) (deriv (fun z ↦ v z s) y)) *
                  deriv (deriv (fun z ↦ v z s)) y := by
            rw [hwx]
            dsimp only [B]
            by_cases hdx : deriv (fun z ↦ u z s) y - deriv (fun z ↦ v z s) y = 0
            · have hdeq : deriv (fun z ↦ u z s) y = deriv (fun z ↦ v z s) y :=
                sub_eq_zero.mp hdx
              simp [hdeq]
            · rw [mul_assoc, mul_comm (deriv (deriv (fun z ↦ v z s)) y), ← mul_assoc,
                div_mul_cancel₀ _ hdx]
          have hdecomp :
              -wt y s + A y s * deriv (deriv (fun z ↦ w z s)) y +
                  B y s * deriv (fun z ↦ w z s) y =
                modifiedParabolicOp m u y s - linearizedParabolicOp m u v y s := by
            rw [hwt, hwxx, hBmul, modifiedParabolicOp_def, linearizedParabolicOp_def]
            dsimp only [A]
            ring
          rw [hdecomp]
          have hu_ge := hpde y s hs_oo
          have hv_lt := linearizedParabolicOp_krylovUpperBarrier_lt_zero hm ha_pos hlam_gt u M R y s
          linarith
        · intro y _
          dsimp only [w, v]
          rw [krylovUpperBarrier_apply, mul_zero, Real.exp_zero, mul_one]
          have h1 : 0 < Real.cosh R := Real.cosh_pos R
          have h2 : 0 < Real.cosh y := Real.cosh_pos y
          have hpos : 0 < 2 * (a / Real.cosh R) * Real.cosh y := by positivity
          linarith [hinit y]
      exact sub_nonpos.mp hsub_le
    have h_ico : ∀ x : ℝ, ∀ t ∈ Set.Ico (0 : ℝ) T, u x t ≤ M := by
      intro x t ht
      by_contra! hgt
      let C : ℝ := 4 * a * Real.exp (lam * t) * Real.cosh x
      have hC_pos : 0 < C := by
        have h1 : 0 < Real.exp (lam * t) := Real.exp_pos _
        have h2 : 0 < Real.cosh x := Real.cosh_pos x
        dsimp only [C]
        positivity
      let R : ℝ := max (|x| + 1) (2 * C / (u x t - M))
      have hR_x : |x| + 1 ≤ R := le_max_left _ _
      have hR_pos : 0 < R := by linarith [abs_nonneg x]
      have hx_mem : x ∈ Set.Icc (-R) R := abs_le.mp (by linarith)
      let T' : ℝ := (t + T) / 2
      have hT'_mem : T' ∈ Set.Ioo 0 T := by
        dsimp only [T']
        exact ⟨by linarith [ht.1, ht.2], by linarith [ht.2]⟩
      have ht_mem : t ∈ Set.Icc 0 T' := by
        dsimp only [T']
        exact ⟨ht.1, by linarith [ht.2]⟩
      have hle_v := hbarrier R hR_pos T' hT'_mem x hx_mem t ht_mem
      rw [krylovUpperBarrier_apply] at hle_v
      have hcosh_lb : R / 2 < Real.cosh R := by
        rw [Real.cosh_eq]
        have h1 : R + 1 ≤ Real.exp R := by linarith [Real.add_one_le_exp R]
        have h2 : 0 < Real.exp (-R) := Real.exp_pos _
        linarith
      have hR_C : 2 * C / (u x t - M) ≤ R := le_max_right _ _
      have hterm : 2 * (a / Real.cosh R) * Real.exp (lam * t) * Real.cosh x < u x t - M := by
        have hnum : 2 * (a / Real.cosh R) * Real.exp (lam * t) * Real.cosh x =
            (C / 2) / Real.cosh R := by
          dsimp only [C]
          ring
        rw [hnum, div_lt_iff₀ (Real.cosh_pos R)]
        have hmul : C / 2 < (u x t - M) * (R / 2) := by
          have h1 : C ≤ (u x t - M) * (R / 2) := by
            have hsub : 0 < u x t - M := sub_pos.mpr hgt
            rw [div_le_iff₀ hsub] at hR_C
            linarith
          linarith
        have h2 : (u x t - M) * (R / 2) < (u x t - M) * Real.cosh R :=
          mul_lt_mul_of_pos_left hcosh_lb (sub_pos.mpr hgt)
        linarith
      linarith
    intro x t ht
    rcases eq_or_lt_of_le ht.2 with rfl | ht_lt
    · refine le_at_right_endpoint_of_le_Ico hT ?_ (h_ico x)
      exact hu_cont.comp (continuous_const.prodMk continuous_id).continuousOn
        fun s hs ↦ ⟨Set.mem_univ x, hs⟩
    · exact h_ico x t ⟨ht.1, ht_lt⟩

/-- **Whole-space parabolic lower maximum principle (`Section 4`, `L260–261`)**:
symmetric version obtained by applying `wholeSpace_modifiedOp_le_of_initial_le` to `-u`. -/
theorem wholeSpace_modifiedOp_ge_of_initial_ge {m T M_low a : ℝ}
    (hm : 0 < m) (hT : 0 < T) {u : ℝ → ℝ → ℝ}
    (hu_bd : ∀ x : ℝ, ∀ t ∈ Set.Icc (0 : ℝ) T, |u x t| ≤ a)
    (hu_cont : ContinuousOn (fun p : ℝ × ℝ ↦ u p.1 p.2) (Set.univ ×ˢ Set.Icc 0 T))
    (hu_x1 : ∀ x : ℝ, ∀ t ∈ Set.Ioo (0 : ℝ) T, DifferentiableAt ℝ (fun y ↦ u y t) x)
    (hu_x2 : ∀ x : ℝ, ∀ t ∈ Set.Ioo (0 : ℝ) T,
      DifferentiableAt ℝ (deriv (fun y ↦ u y t)) x)
    (hu_t : ∀ x : ℝ, ∀ t ∈ Set.Ioo (0 : ℝ) T, DifferentiableAt ℝ (u x) t)
    (hpde : ∀ x : ℝ, ∀ t ∈ Set.Ioo (0 : ℝ) T, modifiedParabolicOp m u x t ≤ 0)
    (hinit : ∀ x : ℝ, M_low ≤ u x 0) :
    ∀ x : ℝ, ∀ t ∈ Set.Icc (0 : ℝ) T, M_low ≤ u x t := by
  have hle := wholeSpace_modifiedOp_le_of_initial_le hm hT (M := -M_low) (a := a)
    (u := fun y s ↦ -u y s)
    (fun x t ht ↦ by simpa only [abs_neg] using hu_bd x t ht)
    hu_cont.neg
    (fun x t ht ↦ (hu_x1 x t ht).neg)
    (fun x t ht ↦ by
      have heq : deriv (fun y ↦ -u y t) = fun y ↦ -deriv (fun z ↦ u z t) y :=
        funext fun y ↦ deriv.neg
      rw [heq]
      exact (hu_x2 x t ht).neg)
    (fun x t ht ↦ (hu_t x t ht).neg)
    (fun x t ht ↦ by
      rw [modifiedParabolicOp_neg]
      linarith [hpde x t ht])
    (fun x ↦ neg_le_neg (hinit x))
  intro x t ht
  linarith [hle x t ht]

/-! ### 3. Whole-Space `C⁰` Bounds for `σ ∈ [0, 1]` and `g(u) = u` at `σ = 1` (`L264–280`) -/

/-- **Uniform `C⁰` bounds for `σ ∈ [0, 1]` (`L264–274`)**:
every bounded solution to `modifiedParabolicOp m u = 0` with `u(x, 0) = σ * f x` and
`0 < m ≤ f x ≤ M_up` satisfies `0 ≤ u x t ≤ M_up` on `ℝ × [0, T]`. -/
theorem wholeSpace_sigma_family_bounds {m T M_up a σ : ℝ}
    (hm : 0 < m) (hT : 0 < T) (hσ : σ ∈ Set.Icc (0 : ℝ) 1)
    {f : ℝ → ℝ} (hf_lo : ∀ x : ℝ, m ≤ f x) (hf_hi : ∀ x : ℝ, f x ≤ M_up)
    {u : ℝ → ℝ → ℝ}
    (hu_bd : ∀ x : ℝ, ∀ t ∈ Set.Icc (0 : ℝ) T, |u x t| ≤ a)
    (hu_cont : ContinuousOn (fun p : ℝ × ℝ ↦ u p.1 p.2) (Set.univ ×ˢ Set.Icc 0 T))
    (hu_x1 : ∀ x : ℝ, ∀ t ∈ Set.Ioo (0 : ℝ) T, DifferentiableAt ℝ (fun y ↦ u y t) x)
    (hu_x2 : ∀ x : ℝ, ∀ t ∈ Set.Ioo (0 : ℝ) T,
      DifferentiableAt ℝ (deriv (fun y ↦ u y t)) x)
    (hu_t : ∀ x : ℝ, ∀ t ∈ Set.Ioo (0 : ℝ) T, DifferentiableAt ℝ (u x) t)
    (hpde : ∀ x : ℝ, ∀ t ∈ Set.Ioo (0 : ℝ) T, modifiedParabolicOp m u x t = 0)
    (hinit : ∀ x : ℝ, u x 0 = σ * f x) :
    ∀ x : ℝ, ∀ t ∈ Set.Icc (0 : ℝ) T, 0 ≤ u x t ∧ u x t ≤ M_up := by
  have hge := wholeSpace_modifiedOp_ge_of_initial_ge hm hT (M_low := 0) hu_bd hu_cont
    hu_x1 hu_x2 hu_t (fun x t ht ↦ (hpde x t ht).le) fun x ↦ by
      rw [hinit x]
      exact mul_nonneg hσ.1 (hm.le.trans (hf_lo x))
  have hle := wholeSpace_modifiedOp_le_of_initial_le hm hT (M := M_up) hu_bd hu_cont
    hu_x1 hu_x2 hu_t (fun x t ht ↦ (hpde x t ht).ge) fun x ↦ by
      rw [hinit x]
      have hf_nn : 0 ≤ f x := hm.le.trans (hf_lo x)
      calc
        σ * f x ≤ 1 * f x := mul_le_mul_of_nonneg_right hσ.2 hf_nn
        _ = f x := one_mul _
        _ ≤ M_up := hf_hi x
  intro x t ht
  exact ⟨hge x t ht, hle x t ht⟩

/-- **At `σ = 1`, `m ≤ u ≤ M_up`, `g(u) = u`, and `modifiedParabolicOp m u` reduces to the
original Gauss curvature flow operator (`L276–280`)**. -/
theorem wholeSpace_sigma_one_bounds_and_trunc_eq {m T M_up a : ℝ}
    (hm : 0 < m) (hT : 0 < T)
    {f : ℝ → ℝ} (hf_lo : ∀ x : ℝ, m ≤ f x) (hf_hi : ∀ x : ℝ, f x ≤ M_up)
    {u : ℝ → ℝ → ℝ}
    (hu_bd : ∀ x : ℝ, ∀ t ∈ Set.Icc (0 : ℝ) T, |u x t| ≤ a)
    (hu_cont : ContinuousOn (fun p : ℝ × ℝ ↦ u p.1 p.2) (Set.univ ×ˢ Set.Icc 0 T))
    (hu_x1 : ∀ x : ℝ, ∀ t ∈ Set.Ioo (0 : ℝ) T, DifferentiableAt ℝ (fun y ↦ u y t) x)
    (hu_x2 : ∀ x : ℝ, ∀ t ∈ Set.Ioo (0 : ℝ) T,
      DifferentiableAt ℝ (deriv (fun y ↦ u y t)) x)
    (hu_t : ∀ x : ℝ, ∀ t ∈ Set.Ioo (0 : ℝ) T, DifferentiableAt ℝ (u x) t)
    (hpde : ∀ x : ℝ, ∀ t ∈ Set.Ioo (0 : ℝ) T, modifiedParabolicOp m u x t = 0)
    (hinit : ∀ x : ℝ, u x 0 = f x) :
    ∀ x : ℝ, ∀ t ∈ Set.Icc (0 : ℝ) T,
      (m ≤ u x t ∧ u x t ≤ M_up) ∧
      smoothTruncG m (u x t) = u x t ∧
      modifiedParabolicOp m u x t =
        -deriv (u x) t +
          deriv (deriv (fun y ↦ u y t)) x /
            (u x t * (1 + deriv (fun y ↦ u y t) x ^ 2) ^ (3 / 2 : ℝ)) := by
  have hge := wholeSpace_modifiedOp_ge_of_initial_ge hm hT (M_low := m) hu_bd hu_cont
    hu_x1 hu_x2 hu_t (fun x t ht ↦ (hpde x t ht).le) fun x ↦ by
      rw [hinit x]
      exact hf_lo x
  have hle := wholeSpace_modifiedOp_le_of_initial_le hm hT (M := M_up) hu_bd hu_cont
    hu_x1 hu_x2 hu_t (fun x t ht ↦ (hpde x t ht).ge) fun x ↦ by
      rw [hinit x]
      exact hf_hi x
  intro x t ht
  have hlo : m ≤ u x t := hge x t ht
  have hhi : u x t ≤ M_up := hle x t ht
  have htrunc : smoothTruncG m (u x t) = u x t := smoothTruncG_eq_id hm (by linarith)
  refine ⟨⟨hlo, hhi⟩, htrunc, ?_⟩
  rw [modifiedParabolicOp_def, modifiedDiffusivity_def, htrunc, one_div_mul_eq_div]

/-! ### 4. Finite-Interval `[-R, R] × [0, T]` Comparison and `C⁰` Bounds -/

/-- Finite-interval comparison for `modifiedParabolicOp` on `[a, b] × [0, T]` from interior
subsolution inequality on `(a, b) × (0, T)`. -/
theorem finiteInterval_modifiedOp_le_of_subsolution {a b T C₀ m : ℝ}
    (hab : a < b) (hT : 0 < T) (hm : 0 < m) {u : ℝ → ℝ → ℝ}
    (hu_cont : ContinuousOn (fun p : ℝ × ℝ ↦ u p.1 p.2) (Set.Icc a b ×ˢ Set.Icc 0 T))
    (hu_x1 : ∀ x ∈ Set.Ioo a b, ∀ t ∈ Set.Ioo (0 : ℝ) T,
      DifferentiableAt ℝ (fun y ↦ u y t) x)
    (hu_x2 : ∀ x ∈ Set.Ioo a b, ∀ t ∈ Set.Ioo (0 : ℝ) T,
      DifferentiableAt ℝ (deriv (fun y ↦ u y t)) x)
    (hu_t : ∀ x ∈ Set.Ioo a b, ∀ t ∈ Set.Ioo (0 : ℝ) T, DifferentiableAt ℝ (u x) t)
    (hpde : ∀ x ∈ Set.Ioo a b, ∀ t ∈ Set.Ioo (0 : ℝ) T, 0 ≤ modifiedParabolicOp m u x t)
    (hinit : ∀ x ∈ Set.Icc a b, u x 0 ≤ C₀)
    (hleft : ∀ t ∈ Set.Icc (0 : ℝ) T, u a t ≤ C₀)
    (hright : ∀ t ∈ Set.Icc (0 : ℝ) T, u b t ≤ C₀) :
    ∀ x ∈ Set.Icc a b, ∀ t ∈ Set.Icc (0 : ℝ) T, u x t ≤ C₀ := by
  have h_ico : ∀ x ∈ Set.Icc a b, ∀ t ∈ Set.Ico (0 : ℝ) T, u x t ≤ C₀ := by
    intro x hx t ht
    let T' : ℝ := (t + T) / 2
    have hT'_pos : 0 < T' := by dsimp only [T']; linarith [ht.1, ht.2]
    have hT'_lt : T' < T := by dsimp only [T']; linarith [ht.2]
    have ht_mem : t ∈ Set.Icc 0 T' := ⟨ht.1, by dsimp only [T']; linarith [ht.2]⟩
    refine finiteInterval_parabolic_le_of_subsolution hab hT'_pos
      (w := u)
      (A := fun y s ↦ modifiedDiffusivity m (u y s) (deriv (fun z ↦ u z s) y))
      (B := 0) (wt := fun y s ↦ deriv (u y) s)
      (hu_cont.mono (Set.prod_mono Subset.rfl (Set.Icc_subset_Icc_right hT'_lt.le)))
      (fun y _ s _ ↦ (modifiedDiffusivity_pos hm _ _).le)
      (fun y hy s hs ↦ hu_x1 y hy s ⟨hs.1, hs.2.trans_lt hT'_lt⟩)
      (fun y hy s hs ↦ hu_x2 y hy s ⟨hs.1, hs.2.trans_lt hT'_lt⟩)
      (fun y hy s hs ↦
        (hu_t y hy s ⟨hs.1, hs.2.trans_lt hT'_lt⟩).hasDerivAt.hasDerivWithinAt)
      (fun y hy s hs ↦ by
        have hp := hpde y hy s ⟨hs.1, hs.2.trans_lt hT'_lt⟩
        rw [modifiedParabolicOp_def] at hp
        simpa using hp)
      hinit
      (fun s hs ↦ hleft s ⟨hs.1, hs.2.trans hT'_lt.le⟩)
      (fun s hs ↦ hright s ⟨hs.1, hs.2.trans hT'_lt.le⟩)
      x hx t ht_mem
  intro x hx t ht
  rcases eq_or_lt_of_le ht.2 with rfl | ht_lt
  · refine le_at_right_endpoint_of_le_Ico hT ?_ (h_ico x hx)
    exact hu_cont.comp (continuous_const.prodMk continuous_id).continuousOn
      fun s hs ↦ ⟨hx, hs⟩
  · exact h_ico x hx t ⟨ht.1, ht_lt⟩

/-- **Finite-interval `C⁰` bounds and cutoff identity on `[-R, R] × [0, T]`**:
a continuous solution to `modifiedParabolicOp m u = 0` on `(-R, R) × (0, T)` bounded between
`m` and `M_up` on the parabolic boundary satisfies `m ≤ u ≤ M_up` and `smoothTruncG m u = u`
everywhere on `[-R, R] × [0, T]`. -/
theorem finiteInterval_modifiedOp_le_and_ge {m M_up R T : ℝ}
    (hm : 0 < m) (hR : 0 < R) (hT : 0 < T) {u : ℝ → ℝ → ℝ}
    (hu_cont : ContinuousOn (fun p : ℝ × ℝ ↦ u p.1 p.2) (Set.Icc (-R) R ×ˢ Set.Icc 0 T))
    (hu_x1 : ∀ x ∈ Set.Ioo (-R) R, ∀ t ∈ Set.Ioo (0 : ℝ) T,
      DifferentiableAt ℝ (fun y ↦ u y t) x)
    (hu_x2 : ∀ x ∈ Set.Ioo (-R) R, ∀ t ∈ Set.Ioo (0 : ℝ) T,
      DifferentiableAt ℝ (deriv (fun y ↦ u y t)) x)
    (hu_t : ∀ x ∈ Set.Ioo (-R) R, ∀ t ∈ Set.Ioo (0 : ℝ) T, DifferentiableAt ℝ (u x) t)
    (hpde : ∀ x ∈ Set.Ioo (-R) R, ∀ t ∈ Set.Ioo (0 : ℝ) T, modifiedParabolicOp m u x t = 0)
    (hinit : ∀ x ∈ Set.Icc (-R) R, m ≤ u x 0 ∧ u x 0 ≤ M_up)
    (hleft : ∀ t ∈ Set.Icc (0 : ℝ) T, m ≤ u (-R) t ∧ u (-R) t ≤ M_up)
    (hright : ∀ t ∈ Set.Icc (0 : ℝ) T, m ≤ u R t ∧ u R t ≤ M_up) :
    ∀ x ∈ Set.Icc (-R) R, ∀ t ∈ Set.Icc (0 : ℝ) T,
      (m ≤ u x t ∧ u x t ≤ M_up) ∧ smoothTruncG m (u x t) = u x t := by
  have hle := finiteInterval_modifiedOp_le_of_subsolution (neg_lt_self hR) hT hm (C₀ := M_up)
    hu_cont hu_x1 hu_x2 hu_t (fun x hx t ht ↦ (hpde x hx t ht).ge)
    (fun x hx ↦ (hinit x hx).2) (fun t ht ↦ (hleft t ht).2) (fun t ht ↦ (hright t ht).2)
  have hge := finiteInterval_modifiedOp_le_of_subsolution (neg_lt_self hR) hT hm (C₀ := -m)
    (u := fun y s ↦ -u y s)
    hu_cont.neg
    (fun x hx t ht ↦ (hu_x1 x hx t ht).neg)
    (fun x hx t ht ↦ by
      have heq : deriv (fun y ↦ -u y t) = fun y ↦ -deriv (fun z ↦ u z t) y :=
        funext fun y ↦ deriv.neg
      rw [heq]
      exact (hu_x2 x hx t ht).neg)
    (fun x hx t ht ↦ (hu_t x hx t ht).neg)
    (fun x hx t ht ↦ by
      rw [modifiedParabolicOp_neg]
      linarith [hpde x hx t ht])
    (fun x hx ↦ neg_le_neg (hinit x hx).1)
    (fun t ht ↦ neg_le_neg (hleft t ht).1)
    (fun t ht ↦ neg_le_neg (hright t ht).1)
  intro x hx t ht
  have hlo : m ≤ u x t := by linarith [hge x hx t ht]
  have hhi : u x t ≤ M_up := hle x hx t ht
  exact ⟨⟨hlo, hhi⟩, smoothTruncG_eq_id hm (by linarith)⟩

/-! ### 5. `TauCeti.ParabolicC2HolderSpace` Corollaries -/

private lemma parabolicC2_deriv_x {α : ℝ≥0} {T : ℝ} {hT : 0 < T}
    (u : ParabolicC2HolderSpace α ℝ ℝ hT) (t : Set.Icc (0 : ℝ) T) (x : ℝ) :
    deriv (fun y ↦ ParabolicC2HolderSpace.timeExtension hT.le u y (t : ℝ)) x =
      ParabolicC2HolderSpace.spatialFDerivL u (ParabolicSpaceTime.slabMk x t) 1 := by
  have hfn : (fun y ↦ ParabolicC2HolderSpace.timeExtension hT.le u y (t : ℝ)) =
      fun y ↦ u (ParabolicSpaceTime.slabMk y t) :=
    funext fun y ↦ ParabolicC2HolderSpace.timeExtension_of_mem hT.le u y t
  rw [hfn]
  exact (u.hasSpatialFDerivAt t x).hasDerivAt.deriv

private lemma parabolicC2_deriv_deriv_x {α : ℝ≥0} {T : ℝ} {hT : 0 < T}
    (u : ParabolicC2HolderSpace α ℝ ℝ hT) (t : Set.Icc (0 : ℝ) T) (x : ℝ) :
    deriv (deriv (fun y ↦ ParabolicC2HolderSpace.timeExtension hT.le u y (t : ℝ))) x =
      ParabolicC2HolderSpace.spatialSecondFDerivL u (ParabolicSpaceTime.slabMk x t) 1 1 := by
  have hfn : deriv (fun y ↦ ParabolicC2HolderSpace.timeExtension hT.le u y (t : ℝ)) =
      fun y ↦ ParabolicC2HolderSpace.spatialFDerivL u (ParabolicSpaceTime.slabMk y t) 1 :=
    funext fun y ↦ parabolicC2_deriv_x u t y
  rw [hfn]
  have hfd : HasFDerivAt
      (fun y ↦ ParabolicC2HolderSpace.spatialFDerivL u (ParabolicSpaceTime.slabMk y t) 1)
      ((ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).comp
        (ParabolicC2HolderSpace.spatialSecondFDerivL u (ParabolicSpaceTime.slabMk x t))) x :=
    (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).hasFDerivAt.comp x (u.hasSpatialSecondFDerivAt t x)
  exact hfd.hasDerivAt.deriv

/-- Evaluates `modifiedParabolicOp` on the canonical time extension of a
`TauCeti.ParabolicC2HolderSpace` function in terms of `timeDerivL`, `spatialFDerivL`, and
`spatialSecondFDerivL`. -/
theorem modifiedParabolicOp_timeExtension_eq {α : ℝ≥0} {m T : ℝ} {hT : 0 < T}
    (u : ParabolicC2HolderSpace α ℝ ℝ hT) (x : ℝ) (t : Set.Icc (0 : ℝ) T)
    (ht : (t : ℝ) ∈ Set.Ioo (0 : ℝ) T) :
    modifiedParabolicOp m (ParabolicC2HolderSpace.timeExtension hT.le u) x t =
      -ParabolicC2HolderSpace.timeDerivL u (ParabolicSpaceTime.slabMk x t) +
        modifiedDiffusivity m (u (ParabolicSpaceTime.slabMk x t))
          (ParabolicC2HolderSpace.spatialFDerivL u (ParabolicSpaceTime.slabMk x t) 1) *
          ParabolicC2HolderSpace.spatialSecondFDerivL u (ParabolicSpaceTime.slabMk x t) 1 1 := by
  rw [modifiedParabolicOp_def, u.deriv_eq x t ht, ParabolicC2HolderSpace.timeExtension_of_mem,
    parabolicC2_deriv_x, parabolicC2_deriv_deriv_x]

private lemma parabolicC2_timeExtension_reg {α : ℝ≥0} {T : ℝ} {hT : 0 < T}
    (u : ParabolicC2HolderSpace α ℝ ℝ hT) :
    (∀ x : ℝ, ∀ t ∈ Set.Icc (0 : ℝ) T,
      |ParabolicC2HolderSpace.timeExtension hT.le u x t| ≤
        ‖ParabolicC2HolderSpace.valueL u‖) ∧
    ContinuousOn (fun p : ℝ × ℝ ↦ ParabolicC2HolderSpace.timeExtension hT.le u p.1 p.2)
      (Set.univ ×ˢ Set.Icc 0 T) ∧
    (∀ x : ℝ, ∀ t ∈ Set.Ioo (0 : ℝ) T,
      DifferentiableAt ℝ (fun y ↦ ParabolicC2HolderSpace.timeExtension hT.le u y t) x) ∧
    (∀ x : ℝ, ∀ t ∈ Set.Ioo (0 : ℝ) T,
      DifferentiableAt ℝ
        (deriv (fun y ↦ ParabolicC2HolderSpace.timeExtension hT.le u y t)) x) ∧
    (∀ x : ℝ, ∀ t ∈ Set.Ioo (0 : ℝ) T,
      DifferentiableAt ℝ (ParabolicC2HolderSpace.timeExtension hT.le u x) t) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x t _
    simpa [Real.norm_eq_abs] using
      ParabolicC2HolderSpace.norm_timeExtension_le hT.le (ParabolicC2HolderSpace.valueL u) t x
  · have hcont : Continuous
        (fun p : ℝ × ℝ ↦ ParabolicC2HolderSpace.timeExtension hT.le u p.2 p.1) :=
      ParabolicC2HolderSpace.continuous_timeExtension hT.le
        (ParabolicC2HolderSpace.valueL u).continuous
    exact (hcont.comp continuous_swap).continuousOn
  · intro x t ht
    let ts : Set.Icc (0 : ℝ) T := ⟨t, Set.Ioo_subset_Icc_self ht⟩
    have hfn : (fun y ↦ ParabolicC2HolderSpace.timeExtension hT.le u y t) =
        fun y ↦ u (ParabolicSpaceTime.slabMk y ts) :=
      funext fun y ↦ ParabolicC2HolderSpace.timeExtension_of_mem hT.le u y ts
    rw [hfn]
    exact (u.hasSpatialFDerivAt ts x).differentiableAt
  · intro x t ht
    let ts : Set.Icc (0 : ℝ) T := ⟨t, Set.Ioo_subset_Icc_self ht⟩
    have hfn : deriv (fun y ↦ ParabolicC2HolderSpace.timeExtension hT.le u y t) =
        fun y ↦ ParabolicC2HolderSpace.spatialFDerivL u (ParabolicSpaceTime.slabMk y ts) 1 :=
      funext fun y ↦ parabolicC2_deriv_x u ts y
    rw [hfn]
    exact ((ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).hasFDerivAt.comp x
      (u.hasSpatialSecondFDerivAt ts x)).differentiableAt
  · intro x t ht
    let ts : Set.Icc (0 : ℝ) T := ⟨t, Set.Ioo_subset_Icc_self ht⟩
    exact ((u.hasTimeDerivWithinAt x ts).hasDerivAt (Icc_mem_nhds ht.1 ht.2)).differentiableAt

private lemma continuous_timeExtension_slice {T : ℝ} {hT : 0 < T}
    {g : ParabolicSpaceTime.slab (E := ℝ) 0 T → ℝ} (hg : Continuous g) (x : ℝ) :
    Continuous (fun s : ℝ ↦ ParabolicC2HolderSpace.timeExtension hT.le g x s) :=
  (ParabolicC2HolderSpace.continuous_timeExtension hT.le hg).comp
    (continuous_id.prodMk continuous_const)

/-- Whole-space upper maximum principle for `TauCeti.ParabolicC2HolderSpace`. -/
theorem parabolicC2_le_of_initial_le {α : ℝ≥0} {m T M : ℝ} (hm : 0 < m) (hT : 0 < T)
    {u : ParabolicC2HolderSpace α ℝ ℝ hT}
    (hpde : ∀ (x : ℝ) (t : Set.Icc (0 : ℝ) T), (t : ℝ) ∈ Set.Ioo (0 : ℝ) T →
      ParabolicC2HolderSpace.timeDerivL u (ParabolicSpaceTime.slabMk x t) ≤
        modifiedDiffusivity m (u (ParabolicSpaceTime.slabMk x t))
          (ParabolicC2HolderSpace.spatialFDerivL u (ParabolicSpaceTime.slabMk x t) 1) *
          ParabolicC2HolderSpace.spatialSecondFDerivL u (ParabolicSpaceTime.slabMk x t) 1 1)
    (hinit : ∀ x : ℝ, u (ParabolicSpaceTime.slabMk x ⟨0, left_mem_Icc.mpr hT.le⟩) ≤ M) :
    ∀ (x : ℝ) (t : Set.Icc (0 : ℝ) T), u (ParabolicSpaceTime.slabMk x t) ≤ M := by
  obtain ⟨hbd, hcont, hx1, hx2, ht⟩ := parabolicC2_timeExtension_reg u
  have hle := wholeSpace_modifiedOp_le_of_initial_le hm hT (M := M) hbd hcont hx1 hx2 ht
    (fun x t ht_oo ↦ by
      let ts : Set.Icc (0 : ℝ) T := ⟨t, Set.Ioo_subset_Icc_self ht_oo⟩
      rw [modifiedParabolicOp_timeExtension_eq u x ts ht_oo]
      linarith [hpde x ts ht_oo])
    (fun x ↦ by
      rw [ParabolicC2HolderSpace.timeExtension_of_mem hT.le u x ⟨0, left_mem_Icc.mpr hT.le⟩]
      exact hinit x)
  intro x t
  simpa [ParabolicC2HolderSpace.timeExtension_of_mem] using hle x (t : ℝ) t.2

/-- Whole-space lower maximum principle for `TauCeti.ParabolicC2HolderSpace`. -/
theorem parabolicC2_ge_of_initial_ge {α : ℝ≥0} {m T M_low : ℝ} (hm : 0 < m) (hT : 0 < T)
    {u : ParabolicC2HolderSpace α ℝ ℝ hT}
    (hpde : ∀ (x : ℝ) (t : Set.Icc (0 : ℝ) T), (t : ℝ) ∈ Set.Ioo (0 : ℝ) T →
      modifiedDiffusivity m (u (ParabolicSpaceTime.slabMk x t))
        (ParabolicC2HolderSpace.spatialFDerivL u (ParabolicSpaceTime.slabMk x t) 1) *
        ParabolicC2HolderSpace.spatialSecondFDerivL u (ParabolicSpaceTime.slabMk x t) 1 1 ≤
        ParabolicC2HolderSpace.timeDerivL u (ParabolicSpaceTime.slabMk x t))
    (hinit : ∀ x : ℝ, M_low ≤ u (ParabolicSpaceTime.slabMk x ⟨0, left_mem_Icc.mpr hT.le⟩)) :
    ∀ (x : ℝ) (t : Set.Icc (0 : ℝ) T), M_low ≤ u (ParabolicSpaceTime.slabMk x t) := by
  obtain ⟨hbd, hcont, hx1, hx2, ht⟩ := parabolicC2_timeExtension_reg u
  have hge := wholeSpace_modifiedOp_ge_of_initial_ge hm hT (M_low := M_low) hbd hcont hx1 hx2 ht
    (fun x t ht_oo ↦ by
      let ts : Set.Icc (0 : ℝ) T := ⟨t, Set.Ioo_subset_Icc_self ht_oo⟩
      rw [modifiedParabolicOp_timeExtension_eq u x ts ht_oo]
      linarith [hpde x ts ht_oo])
    (fun x ↦ by
      rw [ParabolicC2HolderSpace.timeExtension_of_mem hT.le u x ⟨0, left_mem_Icc.mpr hT.le⟩]
      exact hinit x)
  intro x t
  simpa [ParabolicC2HolderSpace.timeExtension_of_mem] using hge x (t : ℝ) t.2

/-- Uniform `C⁰` bounds `0 ≤ u ≤ M_up` for `TauCeti.ParabolicC2HolderSpace` solutions of the
`σ ∈ [0, 1]` Schaefer family (`L264–274`). -/
theorem parabolicC2_sigma_family_bounds {α : ℝ≥0} {m T M_up σ : ℝ}
    (hm : 0 < m) (hT : 0 < T) (hσ : σ ∈ Set.Icc (0 : ℝ) 1)
    {f : ℝ → ℝ} (hf_lo : ∀ x : ℝ, m ≤ f x) (hf_hi : ∀ x : ℝ, f x ≤ M_up)
    {u : ParabolicC2HolderSpace α ℝ ℝ hT}
    (hpde : ∀ (x : ℝ) (t : Set.Icc (0 : ℝ) T), (t : ℝ) ∈ Set.Ioo (0 : ℝ) T →
      ParabolicC2HolderSpace.timeDerivL u (ParabolicSpaceTime.slabMk x t) =
        modifiedDiffusivity m (u (ParabolicSpaceTime.slabMk x t))
          (ParabolicC2HolderSpace.spatialFDerivL u (ParabolicSpaceTime.slabMk x t) 1) *
          ParabolicC2HolderSpace.spatialSecondFDerivL u (ParabolicSpaceTime.slabMk x t) 1 1)
    (hinit : ∀ x : ℝ, u (ParabolicSpaceTime.slabMk x ⟨0, left_mem_Icc.mpr hT.le⟩) = σ * f x) :
    ∀ (x : ℝ) (t : Set.Icc (0 : ℝ) T),
      0 ≤ u (ParabolicSpaceTime.slabMk x t) ∧ u (ParabolicSpaceTime.slabMk x t) ≤ M_up := by
  obtain ⟨hbd, hcont, hx1, hx2, ht⟩ := parabolicC2_timeExtension_reg u
  have hb := wholeSpace_sigma_family_bounds hm hT hσ hf_lo hf_hi hbd hcont hx1 hx2 ht
    (fun x t ht_oo ↦ by
      let ts : Set.Icc (0 : ℝ) T := ⟨t, Set.Ioo_subset_Icc_self ht_oo⟩
      rw [modifiedParabolicOp_timeExtension_eq u x ts ht_oo, hpde x ts ht_oo]
      ring)
    (fun x ↦ by
      rw [ParabolicC2HolderSpace.timeExtension_of_mem hT.le u x ⟨0, left_mem_Icc.mpr hT.le⟩]
      exact hinit x)
  intro x t
  simpa [ParabolicC2HolderSpace.timeExtension_of_mem] using hb x (t : ℝ) t.2

/-- At `σ = 1`, a `TauCeti.ParabolicC2HolderSpace` solution satisfies `m ≤ u ≤ M_up`,
`smoothTruncG m u = u`, and the unmodified Gauss curvature flow PDE (`L276–280`). -/
theorem parabolicC2_sigma_one_bounds {α : ℝ≥0} {m T M_up : ℝ}
    (hm : 0 < m) (hT : 0 < T)
    {f : ℝ → ℝ} (hf_lo : ∀ x : ℝ, m ≤ f x) (hf_hi : ∀ x : ℝ, f x ≤ M_up)
    {u : ParabolicC2HolderSpace α ℝ ℝ hT}
    (hpde : ∀ (x : ℝ) (t : Set.Icc (0 : ℝ) T), (t : ℝ) ∈ Set.Ioo (0 : ℝ) T →
      ParabolicC2HolderSpace.timeDerivL u (ParabolicSpaceTime.slabMk x t) =
        modifiedDiffusivity m (u (ParabolicSpaceTime.slabMk x t))
          (ParabolicC2HolderSpace.spatialFDerivL u (ParabolicSpaceTime.slabMk x t) 1) *
          ParabolicC2HolderSpace.spatialSecondFDerivL u (ParabolicSpaceTime.slabMk x t) 1 1)
    (hinit : ∀ x : ℝ, u (ParabolicSpaceTime.slabMk x ⟨0, left_mem_Icc.mpr hT.le⟩) = f x) :
    ∀ (x : ℝ) (t : Set.Icc (0 : ℝ) T),
      (m ≤ u (ParabolicSpaceTime.slabMk x t) ∧ u (ParabolicSpaceTime.slabMk x t) ≤ M_up) ∧
      smoothTruncG m (u (ParabolicSpaceTime.slabMk x t)) = u (ParabolicSpaceTime.slabMk x t) ∧
      ParabolicC2HolderSpace.timeDerivL u (ParabolicSpaceTime.slabMk x t) =
        ParabolicC2HolderSpace.spatialSecondFDerivL u (ParabolicSpaceTime.slabMk x t) 1 1 /
          (u (ParabolicSpaceTime.slabMk x t) *
            (1 + (ParabolicC2HolderSpace.spatialFDerivL u
              (ParabolicSpaceTime.slabMk x t) 1) ^ 2) ^ (3 / 2 : ℝ)) := by
  obtain ⟨hbd, hcont, hx1, hx2, ht⟩ := parabolicC2_timeExtension_reg u
  have hb := wholeSpace_sigma_one_bounds_and_trunc_eq hm hT hf_lo hf_hi hbd hcont hx1 hx2 ht
    (fun x t ht_oo ↦ by
      let ts : Set.Icc (0 : ℝ) T := ⟨t, Set.Ioo_subset_Icc_self ht_oo⟩
      rw [modifiedParabolicOp_timeExtension_eq u x ts ht_oo, hpde x ts ht_oo]
      ring)
    (fun x ↦ by
      rw [ParabolicC2HolderSpace.timeExtension_of_mem hT.le u x ⟨0, left_mem_Icc.mpr hT.le⟩]
      exact hinit x)
  intro x t
  have hmem := hb x (t : ℝ) t.2
  rw [ParabolicC2HolderSpace.timeExtension_of_mem] at hmem
  refine ⟨hmem.1, hmem.2.1, ?_⟩
  let lhs : ℝ → ℝ :=
    fun s ↦ ParabolicC2HolderSpace.timeExtension hT.le (ParabolicC2HolderSpace.timeDerivL u) x s
  let rhs : ℝ → ℝ := fun s ↦
    ParabolicC2HolderSpace.timeExtension hT.le
        (fun p ↦ ParabolicC2HolderSpace.spatialSecondFDerivL u p 1 1) x s /
      (ParabolicC2HolderSpace.timeExtension hT.le u x s *
        (1 + (ParabolicC2HolderSpace.timeExtension hT.le
          (fun p ↦ ParabolicC2HolderSpace.spatialFDerivL u p 1) x s) ^ 2) ^ (3 / 2 : ℝ))
  have hcont_lhs : Continuous lhs :=
    continuous_timeExtension_slice (hT := hT) (ParabolicC2HolderSpace.timeDerivL u).continuous x
  have hcont_rhs : Continuous rhs := by
    have hcont_xx := continuous_timeExtension_slice (hT := hT)
      (((ParabolicC2HolderSpace.spatialSecondFDerivL u).continuous.clm_apply
        (continuous_const : Continuous fun _ ↦ (1 : ℝ))).clm_apply
        (continuous_const : Continuous fun _ ↦ (1 : ℝ))) x
    have hcont_u := continuous_timeExtension_slice (hT := hT)
      (ParabolicC2HolderSpace.valueL u).continuous x
    have hcont_ux := continuous_timeExtension_slice (hT := hT)
      ((ParabolicC2HolderSpace.spatialFDerivL u).continuous.clm_apply
        (continuous_const : Continuous fun _ ↦ (1 : ℝ))) x
    have hcont_den := hcont_u.mul
      ((((continuous_const (y := (1 : ℝ))).add (hcont_ux.pow 2)).rpow_const
        (p := (3 / 2 : ℝ))) fun _ ↦ Or.inr (by norm_num))
    refine hcont_xx.div hcont_den fun s ↦ ?_
    let ts : Set.Icc (0 : ℝ) T := Set.projIcc 0 T hT.le s
    have hmem_s := hb x (ts : ℝ) ts.2
    rw [ParabolicC2HolderSpace.timeExtension_of_mem] at hmem_s
    have hu_pos : 0 < ParabolicC2HolderSpace.timeExtension hT.le u x s := by
      rw [ParabolicC2HolderSpace.timeExtension_def]
      exact lt_of_lt_of_le hm hmem_s.1.1
    have hp_pos : 0 < (1 + (ParabolicC2HolderSpace.timeExtension hT.le
        (fun p ↦ ParabolicC2HolderSpace.spatialFDerivL u p 1) x s) ^ 2) ^ (3 / 2 : ℝ) :=
      Real.rpow_pos_of_pos (by positivity) _
    exact (mul_pos hu_pos hp_pos).ne'
  have heq_on : Set.EqOn lhs rhs (Set.Ioo 0 T) := by
    intro s hs
    let ts : Set.Icc (0 : ℝ) T := ⟨s, Set.Ioo_subset_Icc_self hs⟩
    have hmem_s := hb x (ts : ℝ) ts.2
    rw [ParabolicC2HolderSpace.timeExtension_of_mem] at hmem_s
    dsimp only [lhs, rhs]
    rw [ParabolicC2HolderSpace.timeExtension_of_mem hT.le _ x ts,
      ParabolicC2HolderSpace.timeExtension_of_mem hT.le _ x ts,
      ParabolicC2HolderSpace.timeExtension_of_mem hT.le u x ts,
      ParabolicC2HolderSpace.timeExtension_of_mem hT.le _ x ts]
    rw [hpde x ts hs, modifiedDiffusivity_def, hmem_s.2.1, one_div_mul_eq_div]
  have heq_cl := heq_on.closure hcont_lhs hcont_rhs
  rw [closure_Ioo hT.ne] at heq_cl
  have heq_t := heq_cl t.2
  dsimp only [lhs, rhs] at heq_t
  simpa only [ParabolicC2HolderSpace.timeExtension_of_mem] using heq_t

end

end Papers.arxiv_2401_02768
