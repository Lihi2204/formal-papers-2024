module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Olivia Chandrasekhar, Christopher K. R. T.
   Jones, Blake Barker, Rodman Linn, "The impact of a wind switch on the stability of traveling
   fronts in a reaction-diffusion model of fire propagation", arXiv:2410.19824 (v1),
   https://arxiv.org/abs/2410.19824. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_19824.SturmLiouvilleBridge

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.ODE.Gronwall

/-!
# Prüfer Polar Phase Bridge for Dirichlet Boundary-Value Shooting

Prüfer polar representation and monotone `π`-crossing lemmas for Dirichlet solutions of the
self-adjoint Sturm–Liouville eigenvalue problem on `[-R, R]`, supporting Proposition 2, Case 2
(`type2_exists_pos_eigenvalue`, Section 6.2, `main.tex:477-480`) of Chandrasekhar, Jones, Barker,
and Linn (`arXiv:2410.19824v1`):

1. **Dirichlet fundamental solution**: `dirichletState`, `dirichletSol`, `dirichletQuasi`
   satisfying `(y(a), p(a) y'(a)) = (0, 1)` via `TauCeti.dysonSeriesLeft` and
   `TauCeti.dysonSeries`.
2. **Prüfer phase angle**: `pruferIntegrand`, `pruferPhase`, joint continuity in the spectral
   parameter `ω` (`continuous_pruferPhase_omega`), and polar representation
   `dirichletSol_eq_radius_mul_sin_and_cos`.
3. **Strict upward `π`-lattice crossing**: `pruferPhase_gt_int_mul_pi_of_eq`,
   `pruferPhase_gt_pi_of_exists_zero`, and `pruferPhase_lt_pi_of_ne_zero`.

## Main declarations

* `Papers.arxiv_2410_19824.dirichletState`, `Papers.arxiv_2410_19824.dirichletSol`,
  `Papers.arxiv_2410_19824.dirichletQuasi`,
  `Papers.arxiv_2410_19824.isSturmLiouvilleSolOn_dirichletSol`.
* `Papers.arxiv_2410_19824.pruferIntegrand`, `Papers.arxiv_2410_19824.pruferPhase`,
  `Papers.arxiv_2410_19824.continuous_pruferPhase_omega`,
  `Papers.arxiv_2410_19824.isPruferSolOn_dirichlet`.
* `Papers.arxiv_2410_19824.pruferPhase_gt_pi_of_exists_zero`,
  `Papers.arxiv_2410_19824.pruferPhase_lt_pi_of_ne_zero`.

## Source correspondence

* Section 6.2, Proposition 2, Case 2 (`main.tex:477-480`): Sturm–Liouville oscillation and Prüfer
  phase shooting on finite intervals `[-R, R]`.

## Formalization Notes

None in this Prüfer shooting module.
-/

@[expose] public section

open Filter MeasureTheory Set Topology

noncomputable section

namespace Papers.arxiv_2410_19824

/-! ### 1. Dirichlet-Initialized Sturm–Liouville Solution -/

section DirichletSolution

/-- State `(y(t), p(t) y'(t))` of the Sturm–Liouville solution with `y(a) = 0`, `p(a) y'(a) = 1`. -/
def dirichletState (f : ℝ → ℝ) (α β c : ℝ) (u : ℝ → ℝ) (ω a t : ℝ) : ℝ × ℝ :=
  slFlow f α β c u ω t (TauCeti.dysonSeries (-slOp f α β c u ω) a (0, 1))

/-- First component `y(t)` of `dirichletState`. -/
def dirichletSol (f : ℝ → ℝ) (α β c : ℝ) (u : ℝ → ℝ) (ω a t : ℝ) : ℝ :=
  (dirichletState f α β c u ω a t).1

/-- Quasi-derivative component `p(t) y'(t)` of `dirichletState`. -/
def dirichletQuasi (f : ℝ → ℝ) (α β c : ℝ) (u : ℝ → ℝ) (ω a t : ℝ) : ℝ :=
  (dirichletState f α β c u ω a t).2

private lemma continuous_slOp_neg_uncurry {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) {u : ℝ → ℝ}
    (hu : Continuous u) (α β c : ℝ) :
    Continuous (Function.uncurry fun ω z ↦ -slOp f α β c u ω z) :=
  (continuous_slOp_uncurry hf hu α β c).neg

/-- Initial condition `dirichletState f α β c u ω a a = (0, 1)`. -/
theorem dirichletState_self {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) {u : ℝ → ℝ}
    (hu : Continuous u) (α β c ω a : ℝ) :
    dirichletState f α β c u ω a a = (0, 1) := by
  have hM : Continuous (slOp f α β c u ω) :=
    (continuous_slOp_uncurry hf hu α β c).comp (Continuous.prodMk_right ω)
  have hmul :
      (slFlow f α β c u ω a * TauCeti.dysonSeries (-slOp f α β c u ω) a) (0, 1) = (0, 1) := by
    rw [slFlow_apply, TauCeti.dysonSeriesLeft_mul_dysonSeries_neg hM a]
    simp
  exact hmul

/-- Joint continuity of `(ω, a, t) ↦ dirichletState f α β c u ω a t`. -/
theorem continuous_dirichletState {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) {u : ℝ → ℝ}
    (hu : Continuous u) (α β c : ℝ) :
    Continuous fun q : ℝ × ℝ × ℝ ↦ dirichletState f α β c u q.1 q.2.1 q.2.2 := by
  have hL : Continuous fun q : ℝ × ℝ × ℝ ↦ slFlow f α β c u q.1 q.2.2 :=
    (continuous_slFlow_uncurry hf hu α β c).comp (continuous_fst.prodMk continuous_snd.snd)
  have hR : Continuous fun q : ℝ × ℝ × ℝ ↦
      TauCeti.dysonSeries (-slOp f α β c u q.1) q.2.1 (0, 1) :=
    ((TauCeti.continuous_parametric_dysonSeries
      (continuous_slOp_neg_uncurry hf hu α β c)).comp
      (continuous_fst.prodMk continuous_snd.fst)).clm_apply continuous_const
  exact hL.clm_apply hR

/-- `(dirichletSol, dirichletQuasi)` solves `ODE.IsSturmLiouvilleSolOn` globally on `univ`. -/
theorem isSturmLiouvilleSolOn_dirichletSol {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) {u : ℝ → ℝ}
    (hu : Continuous u) (α β c ω a : ℝ) :
    ODE.IsSturmLiouvilleSolOn (slWeight α β c) (slPotential f α β c ω u)
      (dirichletSol f α β c u ω a) (dirichletQuasi f α β c u ω a) univ :=
  isSturmLiouvilleSolOn_slSol hf hu α β c ω _ _

/-- Nonvanishing of `dirichletSol ^ 2 + dirichletQuasi ^ 2` at every `t ∈ ℝ`. -/
theorem dirichletSol_sq_add_quasi_sq_pos {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) {u : ℝ → ℝ}
    (hu : Continuous u) (α β c ω a t : ℝ) :
    0 < dirichletSol f α β c u ω a t ^ 2 + dirichletQuasi f α β c u ω a t ^ 2 := by
  by_contra hle; push Not at hle
  have hy0 : dirichletSol f α β c u ω a t = 0 := by
    nlinarith [sq_nonneg (dirichletQuasi f α β c u ω a t)]
  have hy₁0 : dirichletQuasi f α β c u ω a t = 0 := by
    nlinarith [sq_nonneg (dirichletSol f α β c u ω a t)]
  have hzero := ODE.eq_zero_on_Icc_of_isSturmLiouvilleSolOn
    (continuous_slWeight α β c).continuousOn
    (continuous_slPotential hf hu α β c ω).continuousOn
    ((isSturmLiouvilleSolOn_dirichletSol hf hu α β c ω a).mono (subset_univ _))
    (t₀ := t) ⟨min_le_right a t, le_max_right a t⟩ hy0 hy₁0
    a ⟨min_le_left a t, le_max_left a t⟩
  have hself := dirichletState_self hf hu α β c ω a
  have h1 : dirichletQuasi f α β c u ω a a = 1 := congrArg Prod.snd hself
  linarith [hzero.2]

end DirichletSolution

/-! ### 2. Prüfer Polar Phase and Lattice Crossing -/

section PruferPhaseBridge

/-- Instantaneous Prüfer phase derivative `(y₁² / p + q y²) / (y² + y₁²)` along `dirichletState`. -/
def pruferIntegrand (f : ℝ → ℝ) (α β c : ℝ) (u : ℝ → ℝ) (ω a s : ℝ) : ℝ :=
  (dirichletQuasi f α β c u ω a s ^ 2 / slWeight α β c s +
      slPotential f α β c ω u s * dirichletSol f α β c u ω a s ^ 2) /
    (dirichletSol f α β c u ω a s ^ 2 + dirichletQuasi f α β c u ω a s ^ 2)

/-- Accumulated Prüfer phase `θ(t) = ∫ s in a..t, pruferIntegrand ... s` with `θ(a) = 0`. -/
def pruferPhase (f : ℝ → ℝ) (α β c : ℝ) (u : ℝ → ℝ) (ω a t : ℝ) : ℝ :=
  ∫ s in a..t, pruferIntegrand f α β c u ω a s

theorem pruferPhase_def (f : ℝ → ℝ) (α β c : ℝ) (u : ℝ → ℝ) (ω a : ℝ) :
    pruferPhase f α β c u ω a = fun t ↦ ∫ s in a..t, pruferIntegrand f α β c u ω a s := rfl

theorem pruferPhase_apply (f : ℝ → ℝ) (α β c : ℝ) (u : ℝ → ℝ) (ω a t : ℝ) :
    pruferPhase f α β c u ω a t = ∫ s in a..t, pruferIntegrand f α β c u ω a s := rfl

@[simp, grind =]
theorem pruferPhase_self (f : ℝ → ℝ) (α β c : ℝ) (u : ℝ → ℝ) (ω a : ℝ) :
    pruferPhase f α β c u ω a a = 0 := by
  simp [pruferPhase]

/-- Joint continuity of `(ω, a, s) ↦ pruferIntegrand f α β c u ω a s`. -/
theorem continuous_pruferIntegrand {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) {u : ℝ → ℝ}
    (hu : Continuous u) (α β c : ℝ) :
    Continuous fun q : ℝ × ℝ × ℝ ↦ pruferIntegrand f α β c u q.1 q.2.1 q.2.2 := by
  have hy : Continuous fun q : ℝ × ℝ × ℝ ↦ dirichletSol f α β c u q.1 q.2.1 q.2.2 :=
    continuous_fst.comp (continuous_dirichletState hf hu α β c)
  have hy₁ : Continuous fun q : ℝ × ℝ × ℝ ↦ dirichletQuasi f α β c u q.1 q.2.1 q.2.2 :=
    continuous_snd.comp (continuous_dirichletState hf hu α β c)
  have hw : Continuous fun q : ℝ × ℝ × ℝ ↦ slWeight α β c q.2.2 :=
    (continuous_slWeight α β c).comp continuous_snd.snd
  have hq : Continuous fun q : ℝ × ℝ × ℝ ↦ slPotential f α β c q.1 u q.2.2 :=
    (((hf.continuous_deriv le_rfl).comp (hu.comp continuous_snd.snd)).sub
      continuous_fst).mul hw
  refine (((hy₁.pow 2).div hw fun q ↦ (slWeight_pos α β c q.2.2).ne').add
    (hq.mul (hy.pow 2))).div ((hy.pow 2).add (hy₁.pow 2)) fun q ↦
      (dirichletSol_sq_add_quasi_sq_pos hf hu α β c q.1 q.2.1 q.2.2).ne'

private lemma continuous_intervalIntegral_param {G : ℝ × ℝ → ℝ} (hG : Continuous G)
    (a b : ℝ) (hab : a ≤ b) : Continuous fun ω : ℝ ↦ ∫ s in a..b, G (ω, s) := by
  rw [continuous_iff_continuousAt]; intro ω₀
  rw [Metric.continuousAt_iff]; intro ε hε
  let K : Set (ℝ × ℝ) := Icc (ω₀ - 1) (ω₀ + 1) ×ˢ Icc a b
  have hK_comp : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hG_ucont : UniformContinuousOn G K :=
    hK_comp.uniformContinuousOn_of_continuous hG.continuousOn
  let η : ℝ := ε / (b - a + 1)
  have hη : 0 < η := div_pos hε (by linarith)
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp hG_ucont η hη
  refine ⟨min δ 1, lt_min hδ_pos zero_lt_one, fun ω hω ↦ ?_⟩
  rw [Real.dist_eq] at hω ⊢
  have hω_mem : ω ∈ Icc (ω₀ - 1) (ω₀ + 1) := by
    have := abs_lt.mp (hω.trans_le (min_le_right δ 1))
    exact ⟨by linarith, by linarith⟩
  have hsub : (∫ s in a..b, G (ω, s)) - (∫ s in a..b, G (ω₀, s)) =
      ∫ s in a..b, (G (ω, s) - G (ω₀, s)) :=
    (intervalIntegral.integral_sub
      ((hG.comp (Continuous.prodMk_right ω)).intervalIntegrable a b)
      ((hG.comp (Continuous.prodMk_right ω₀)).intervalIntegrable a b)).symm
  rw [hsub]
  have hbound : ∀ s ∈ uIoc a b, ‖G (ω, s) - G (ω₀, s)‖ ≤ η := fun s hs ↦ by
    have hs_icc : s ∈ Icc a b := uIoc_subset_uIcc.trans (uIcc_of_le hab).subset hs
    have hdist : dist (ω, s) (ω₀, s) < δ := by
      rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, dist_self]
      exact ⟨hω.trans_le (min_le_left δ 1), hδ_pos⟩
    exact (hδ (ω, s) ⟨hω_mem, hs_icc⟩ (ω₀, s)
      ⟨⟨by linarith, by linarith⟩, hs_icc⟩ hdist).le
  have hint_le := intervalIntegral.norm_integral_le_of_norm_le_const hbound
  rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hab)] at hint_le
  have hmul_lt : η * (b - a) < ε := by
    dsimp [η]; rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]; nlinarith
  exact hint_le.trans_lt hmul_lt

/-- Continuity of `ω ↦ pruferPhase f α β c u ω a b` for `a ≤ b`. -/
theorem continuous_pruferPhase_omega {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) {u : ℝ → ℝ}
    (hu : Continuous u) (α β c a b : ℝ) (hab : a ≤ b) :
    Continuous fun ω : ℝ ↦ pruferPhase f α β c u ω a b :=
  continuous_intervalIntegral_param
    ((continuous_pruferIntegrand hf hu α β c).comp
      (continuous_fst.prodMk (continuous_const.prodMk continuous_snd))) a b hab

private lemma sturmLiouville_polar_aux {p q y y₁ : ℝ → ℝ} (hp : Continuous p) (hq : Continuous q)
    (hsl : ODE.IsSturmLiouvilleSolOn p q y y₁ univ) (a : ℝ) (hya : y a = 0) (hy₁a : y₁ a = 1) :
    let r : ℝ → ℝ := fun s ↦ Real.sqrt (y s ^ 2 + y₁ s ^ 2)
    let θ : ℝ → ℝ := fun s ↦ ∫ x in a..s, (y₁ x ^ 2 / p x + q x * y x ^ 2) / (y x ^ 2 + y₁ x ^ 2)
    (∀ s : ℝ, y s = r s * Real.sin (θ s) ∧ y₁ s = r s * Real.cos (θ s)) ∧
      ODE.IsPruferSolOn p q r θ univ := by
  intro r θ
  have hp_pos : ∀ s : ℝ, 0 < p s := fun s ↦ hsl.pos_weight (mem_univ s)
  have hy_cont : Continuous y := by simpa [continuousOn_univ] using hsl.continuousOn_left
  have hy₁_cont : Continuous y₁ := by simpa [continuousOn_univ] using hsl.continuousOn_right
  have hy_d : ∀ s : ℝ, HasDerivAt y (y₁ s / p s) s := fun s ↦ by
    simpa [hasDerivWithinAt_univ] using hsl.hasDerivWithinAt_left (mem_univ s)
  have hy₁_d : ∀ s : ℝ, HasDerivAt y₁ (-(q s * y s)) s := fun s ↦ by
    simpa [hasDerivWithinAt_univ] using hsl.hasDerivWithinAt_right (mem_univ s)
  have hr2_pos : ∀ s : ℝ, 0 < y s ^ 2 + y₁ s ^ 2 := fun s ↦ by
    by_contra hle; push Not at hle
    have hy0 : y s = 0 := by nlinarith [sq_nonneg (y₁ s)]
    have hy₁0 : y₁ s = 0 := by nlinarith [sq_nonneg (y s)]
    have hzero := ODE.eq_zero_on_Icc_of_isSturmLiouvilleSolOn hp.continuousOn hq.continuousOn
      (hsl.mono (subset_univ _)) (t₀ := s) ⟨min_le_right a s, le_max_right a s⟩ hy0 hy₁0
      a ⟨min_le_left a s, le_max_left a s⟩
    linarith [hzero.2]
  have hr_pos : ∀ s : ℝ, 0 < r s := fun s ↦ Real.sqrt_pos.mpr (hr2_pos s)
  have hr_sq : ∀ s : ℝ, r s ^ 2 = y s ^ 2 + y₁ s ^ 2 := fun s ↦ Real.sq_sqrt (hr2_pos s).le
  let g : ℝ → ℝ := fun x ↦ (y₁ x ^ 2 / p x + q x * y x ^ 2) / (y x ^ 2 + y₁ x ^ 2)
  have hg_cont : Continuous g :=
    (((hy₁_cont.pow 2).div hp fun x ↦ (hp_pos x).ne').add (hq.mul (hy_cont.pow 2))).div
      ((hy_cont.pow 2).add (hy₁_cont.pow 2)) fun x ↦ (hr2_pos x).ne'
  have hθ_d : ∀ s : ℝ, HasDerivAt θ (g s) s := fun s ↦
    intervalIntegral.integral_hasDerivAt_right
      (hg_cont.intervalIntegrable a s) hg_cont.aestronglyMeasurable.stronglyMeasurableAtFilter
      hg_cont.continuousAt
  let A : ℝ → ℝ := fun s ↦ y s * Real.cos (θ s) - y₁ s * Real.sin (θ s)
  let K : ℝ → ℝ := fun s ↦ y s * y₁ s * ((p s)⁻¹ - q s) / (y s ^ 2 + y₁ s ^ 2)
  have hA_d : ∀ s : ℝ, HasDerivAt A (K s * A s) s := fun s ↦ by
    have hd1 : HasDerivAt (fun x ↦ y x * Real.cos (θ x))
        ((y₁ s / p s) * Real.cos (θ s) + y s * (-Real.sin (θ s) * g s)) s :=
      (hy_d s).mul ((Real.hasDerivAt_cos (θ s)).comp s (hθ_d s))
    have hd2 : HasDerivAt (fun x ↦ y₁ x * Real.sin (θ x))
        ((-(q s * y s)) * Real.sin (θ s) + y₁ s * (Real.cos (θ s) * g s)) s :=
      (hy₁_d s).mul ((Real.hasDerivAt_sin (θ s)).comp s (hθ_d s))
    refine (hd1.sub hd2).congr_deriv ?_
    have hr2_ne : y s ^ 2 + y₁ s ^ 2 ≠ 0 := (hr2_pos s).ne'
    have hp_ne : p s ≠ 0 := (hp_pos s).ne'
    dsimp [K, A, g]
    rw [div_eq_mul_inv (y₁ s) (p s), div_eq_mul_inv (y₁ s ^ 2) (p s)]
    field_simp [hr2_ne, hp_ne]
    ring
  have hA_zero : ∀ s : ℝ, A s = 0 := fun s ↦ by
    have hK_cont : Continuous K :=
      ((hy_cont.mul hy₁_cont).mul
        ((hp.inv₀ fun x ↦ (hp_pos x).ne').sub hq)).div
        ((hy_cont.pow 2).add (hy₁_cont.pow 2)) fun x ↦ (hr2_pos x).ne'
    obtain ⟨s₀, _, hs₀_max⟩ := isCompact_Icc.exists_isMaxOn
      (⟨a, ⟨min_le_left a s, le_max_left a s⟩⟩ : (Icc (min a s) (max a s)).Nonempty)
      hK_cont.norm.continuousOn
    have hAa : A a = 0 := by
      have hθ0 : θ a = 0 := intervalIntegral.integral_same
      simp [A, hya, hy₁a, hθ0]
    exact TauCeti.eq_zero_of_norm_deriv_le_mul_norm_self_of_mem_Icc
      (fun x _ ↦ (hA_d x).hasDerivWithinAt)
      (fun x hx ↦ by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (hs₀_max hx) (norm_nonneg _))
      ⟨min_le_left a s, le_max_left a s⟩ hAa s ⟨min_le_right a s, le_max_right a s⟩
  let B : ℝ → ℝ := fun s ↦ y s * Real.sin (θ s) + y₁ s * Real.cos (θ s)
  have hB_sq : ∀ s : ℝ, B s ^ 2 = r s ^ 2 := fun s ↦ by
    have h0 := hA_zero s
    have htrig : Real.sin (θ s) ^ 2 + Real.cos (θ s) ^ 2 = 1 := Real.sin_sq_add_cos_sq (θ s)
    calc B s ^ 2 = A s ^ 2 + B s ^ 2 := by rw [h0]; ring
      _ = (y s ^ 2 + y₁ s ^ 2) * (Real.sin (θ s) ^ 2 + Real.cos (θ s) ^ 2) := by
          dsimp [A, B]; ring
      _ = r s ^ 2 := by rw [htrig, mul_one, hr_sq]
  have hθ_cont : Continuous θ := continuous_iff_continuousAt.mpr fun x ↦ (hθ_d x).continuousAt
  have hB_pos : ∀ s : ℝ, 0 < B s := fun s ↦ by
    have hBa : 0 < B a := by
      have hθ0 : θ a = 0 := intervalIntegral.integral_same
      simp [B, hya, hy₁a, hθ0]
    have hB_ne : ∀ x : ℝ, B x ≠ 0 := fun x hBx ↦ by
      have := hB_sq x; rw [hBx, sq, zero_mul] at this
      linarith [sq_pos_of_pos (hr_pos x)]
    have hB_cont : Continuous B :=
      (hy_cont.mul (Real.continuous_sin.comp hθ_cont)).add
        (hy₁_cont.mul (Real.continuous_cos.comp hθ_cont))
    by_contra hle; push Not at hle
    rcases le_or_gt a s with has | hsa
    · obtain ⟨x, _, hBx⟩ := intermediate_value_Icc' has hB_cont.continuousOn ⟨hle, hBa.le⟩
      exact hB_ne x hBx
    · obtain ⟨x, _, hBx⟩ := intermediate_value_Icc hsa.le hB_cont.continuousOn ⟨hle, hBa.le⟩
      exact hB_ne x hBx
  have hB_eq_r : ∀ s : ℝ, B s = r s := fun s ↦ by
    have hsq := hB_sq s; nlinarith [hB_pos s, hr_pos s]
  have hpol : ∀ s : ℝ, y s = r s * Real.sin (θ s) ∧ y₁ s = r s * Real.cos (θ s) := fun s ↦ by
    have hA := hA_zero s; have hB := hB_eq_r s
    have htrig : Real.sin (θ s) ^ 2 + Real.cos (θ s) ^ 2 = 1 := Real.sin_sq_add_cos_sq (θ s)
    refine ⟨?_, ?_⟩
    · calc y s = y s * (Real.sin (θ s) ^ 2 + Real.cos (θ s) ^ 2) := by rw [htrig, mul_one]
        _ = B s * Real.sin (θ s) + A s * Real.cos (θ s) := by dsimp [A, B]; ring
        _ = r s * Real.sin (θ s) := by rw [hA, hB]; ring
    · calc y₁ s = y₁ s * (Real.sin (θ s) ^ 2 + Real.cos (θ s) ^ 2) := by rw [htrig, mul_one]
        _ = B s * Real.cos (θ s) - A s * Real.sin (θ s) := by dsimp [A, B]; ring
        _ = r s * Real.cos (θ s) := by rw [hA, hB]; ring
  rw [ODE.isPruferSolOn_iff]
  refine ⟨hpol, fun s _ ↦ ?_⟩
  obtain ⟨hy_pol, hy₁_pol⟩ := hpol s
  refine ⟨hp_pos s, hr_pos s, ?_, ?_⟩
  · have hθ_val : g s = Real.cos (θ s) ^ 2 / p s + q s * Real.sin (θ s) ^ 2 := by
      dsimp [g]; rw [hy_pol, hy₁_pol]
      have htrig : Real.sin (θ s) ^ 2 + Real.cos (θ s) ^ 2 = 1 := Real.sin_sq_add_cos_sq (θ s)
      have hr_ne : r s ≠ 0 := (hr_pos s).ne'
      have hp_ne : p s ≠ 0 := (hp_pos s).ne'
      calc ((r s * Real.cos (θ s)) ^ 2 / p s + q s * (r s * Real.sin (θ s)) ^ 2) /
            ((r s * Real.sin (θ s)) ^ 2 + (r s * Real.cos (θ s)) ^ 2)
          = (r s ^ 2 * (Real.cos (θ s) ^ 2 / p s + q s * Real.sin (θ s) ^ 2)) /
              (r s ^ 2 * (Real.sin (θ s) ^ 2 + Real.cos (θ s) ^ 2)) := by ring
        _ = Real.cos (θ s) ^ 2 / p s + q s * Real.sin (θ s) ^ 2 := by
            rw [htrig, mul_one, mul_div_cancel_left₀ _ (pow_ne_zero 2 hr_ne)]
    exact (hθ_val ▸ hθ_d s).hasDerivWithinAt
  · have hr_d : HasDerivAt r (r s * ((p s)⁻¹ - q s) * Real.sin (θ s) * Real.cos (θ s)) s := by
      have hd_sq : HasDerivAt (fun x ↦ y x ^ 2 + y₁ x ^ 2)
          (2 * y s * (y₁ s / p s) + 2 * y₁ s * (-(q s * y s))) s := by
        simpa using ((hy_d s).pow 2).fun_add ((hy₁_d s).pow 2)
      refine (hd_sq.sqrt (hr2_pos s).ne').congr_deriv ?_
      change (2 * y s * (y₁ s / p s) + 2 * y₁ s * (-(q s * y s))) / (2 * r s) =
        r s * ((p s)⁻¹ - q s) * Real.sin (θ s) * Real.cos (θ s)
      rw [hy_pol, hy₁_pol]
      have hr_ne : r s ≠ 0 := (hr_pos s).ne'
      have hp_ne : p s ≠ 0 := (hp_pos s).ne'
      field_simp [hr_ne, hp_ne]
      ring
    exact hr_d.hasDerivWithinAt

/-- Polar coordinate recovery `y(t) = r(t) sin θ(t)` and `y₁(t) = r(t) cos θ(t)`. -/
theorem dirichletSol_eq_radius_mul_sin_and_cos {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) {u : ℝ → ℝ}
    (hu : Continuous u) (α β c ω a t : ℝ) :
    dirichletSol f α β c u ω a t =
      Real.sqrt (dirichletSol f α β c u ω a t ^ 2 + dirichletQuasi f α β c u ω a t ^ 2) *
        Real.sin (pruferPhase f α β c u ω a t) ∧
    dirichletQuasi f α β c u ω a t =
      Real.sqrt (dirichletSol f α β c u ω a t ^ 2 + dirichletQuasi f α β c u ω a t ^ 2) *
        Real.cos (pruferPhase f α β c u ω a t) :=
  (sturmLiouville_polar_aux (continuous_slWeight α β c)
    (continuous_slPotential hf hu α β c ω)
    (isSturmLiouvilleSolOn_dirichletSol hf hu α β c ω a) a
    (congrArg Prod.fst (dirichletState_self hf hu α β c ω a))
    (congrArg Prod.snd (dirichletState_self hf hu α β c ω a))).1 t

/-- The radial-angular pair `(√(y² + y₁²), pruferPhase)` solves `ODE.IsPruferSolOn` on `univ`. -/
theorem isPruferSolOn_dirichlet {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) {u : ℝ → ℝ}
    (hu : Continuous u) (α β c ω a : ℝ) :
    ODE.IsPruferSolOn (slWeight α β c) (slPotential f α β c ω u)
      (fun t ↦ Real.sqrt (dirichletSol f α β c u ω a t ^ 2 + dirichletQuasi f α β c u ω a t ^ 2))
      (pruferPhase f α β c u ω a) univ :=
  (sturmLiouville_polar_aux (continuous_slWeight α β c)
    (continuous_slPotential hf hu α β c ω)
    (isSturmLiouvilleSolOn_dirichletSol hf hu α β c ω a) a
    (congrArg Prod.fst (dirichletState_self hf hu α β c ω a))
    (congrArg Prod.snd (dirichletState_self hf hu α β c ω a))).2

/-- Strict upward crossing of integer multiples of `π`: if `θ(t₀) = k π`, then `θ(t) > k π`
for every `t > t₀`. -/
theorem pruferPhase_gt_int_mul_pi_of_eq {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) {u : ℝ → ℝ}
    (hu : Continuous u) (α β c ω a t₀ t : ℝ) (k : ℤ)
    (ht₀ : pruferPhase f α β c u ω a t₀ = k * Real.pi) (hlt : t₀ < t) :
    (k : ℝ) * Real.pi < pruferPhase f α β c u ω a t := by
  set θ := pruferPhase f α β c u ω a
  have hprufer := isPruferSolOn_dirichlet hf hu α β c ω a
  have hθ_cont : Continuous θ := by
    simpa [continuousOn_univ] using hprufer.continuousOn_phase
  have hstep : ∀ s₀ : ℝ, θ s₀ = (k : ℝ) * Real.pi →
      ∃ δ > 0, ∀ s ∈ Ioo s₀ (s₀ + δ), (k : ℝ) * Real.pi < θ s := fun s₀ hs₀ ↦ by
    have hsin : Real.sin (θ s₀) = 0 := by rw [hs₀]; exact Real.sin_int_mul_pi k
    obtain ⟨hd_w, hpos⟩ := hprufer.hasDerivWithinAt_phase_of_sin_eq_zero (mem_univ s₀) hsin
    have hd : HasDerivAt θ (slWeight α β c s₀)⁻¹ s₀ := by
      simpa [hasDerivWithinAt_univ] using hd_w
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.tendsto_nhdsWithin_nhds.mp
      ((hasDerivAt_iff_tendsto_slope.mp hd).mono_left
        (nhdsWithin_mono s₀ (s := Ioi s₀) (t := {s₀}ᶜ) fun x hx ↦ ne_of_gt hx))
      ((slWeight α β c s₀)⁻¹ / 2) (half_pos hpos)
    refine ⟨δ, hδ_pos, fun s hs ↦ ?_⟩
    have hdist : dist s s₀ < δ := by
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hs.1)]; linarith [hs.2]
    have hsl := (abs_lt.mp (hδ hs.1 hdist)).1
    rw [slope_def_field, hs₀] at hsl
    have hdiv : 0 < (θ s - (k : ℝ) * Real.pi) / (s - s₀) := by linarith
    have := (div_pos_iff.mp hdiv).resolve_right fun h' ↦ (sub_pos.mpr hs.1).not_gt h'.2
    linarith [this.1]
  obtain ⟨δ, hδ_pos, hδ⟩ := hstep t₀ ht₀
  set s₁ : ℝ := t₀ + min (δ / 2) ((t - t₀) / 2)
  have hs₁_gt : t₀ < s₁ := by
    dsimp [s₁]; linarith [lt_min (half_pos hδ_pos) (half_pos (sub_pos.mpr hlt))]
  have hs₁_lt : s₁ < t := by dsimp [s₁]; linarith [min_le_right (δ / 2) ((t - t₀) / 2)]
  have hs₁_mem : s₁ ∈ Ioo t₀ (t₀ + δ) := ⟨hs₁_gt, by
    dsimp [s₁]; linarith [min_le_left (δ / 2) ((t - t₀) / 2)]⟩
  have hθs₁ : (k : ℝ) * Real.pi < θ s₁ := hδ s₁ hs₁_mem
  by_contra hle; push Not at hle
  set S : Set ℝ := {s ∈ Icc s₁ t | θ s ≤ (k : ℝ) * Real.pi}
  have hS_bdd : BddBelow S := ⟨s₁, fun _ hs ↦ hs.1.1⟩
  set s₂ := sInf S
  have hs₂_mem : s₂ ∈ S :=
    (isClosed_Icc.inter (isClosed_le hθ_cont continuous_const)).csInf_mem
      ⟨t, ⟨hs₁_lt.le, le_rfl⟩, hle⟩ hS_bdd
  have hs₁_lt_s₂ : s₁ < s₂ := lt_of_le_of_ne hs₂_mem.1.1 fun h ↦ by
    have := hs₂_mem.2; rw [← h] at this; linarith
  have hθ_ioo : ∀ s ∈ Ioo s₁ s₂, (k : ℝ) * Real.pi < θ s := fun s hs ↦ by
    have hne : θ s ≠ (k : ℝ) * Real.pi := fun h0 ↦
      (csInf_le hS_bdd ⟨⟨hs.1.le, hs.2.le.trans hs₂_mem.1.2⟩, h0.le⟩).not_gt hs.2
    rcases lt_or_gt_of_ne hne with hlt' | hgt'
    · obtain ⟨r, hr, hθr⟩ := intermediate_value_Icc' hs.1.le hθ_cont.continuousOn
        ⟨hlt'.le, hθs₁.le⟩
      exact absurd ((csInf_le hS_bdd ⟨⟨hr.1, hr.2.trans (hs.2.le.trans hs₂_mem.1.2)⟩,
        hθr.le⟩).not_gt (hr.2.trans_lt hs.2)) not_false
    · exact hgt'
  have hne_nhds : (𝓝[Ioo s₁ s₂] s₂).NeBot := by
    rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioo hs₁_lt_s₂.ne]
    exact right_mem_Icc.mpr hs₁_lt_s₂.le
  have hθs₂ : θ s₂ = (k : ℝ) * Real.pi := le_antisymm hs₂_mem.2
    (ge_of_tendsto ((hθ_cont.continuousAt (x := s₂)).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Ioo s₁ s₂)))
      (eventually_of_mem self_mem_nhdsWithin fun s hs ↦ (hθ_ioo s hs).le))
  have hsin₂ : Real.sin (θ s₂) = 0 := by rw [hθs₂]; exact Real.sin_int_mul_pi k
  obtain ⟨hd₂_w, hpos₂⟩ := hprufer.hasDerivWithinAt_phase_of_sin_eq_zero (mem_univ s₂) hsin₂
  have hd₂ : HasDerivAt θ (slWeight α β c s₂)⁻¹ s₂ := by
    simpa [hasDerivWithinAt_univ] using hd₂_w
  obtain ⟨r, hr_slope, hr_ioo⟩ := ((hasDerivAt_iff_tendsto_slope.mp hd₂).mono_left
    (nhdsWithin_mono s₂ (s := Iio s₂) (t := {s₂}ᶜ) fun x hx ↦ ne_of_lt hx) |>.eventually
    (Ioi_mem_nhds hpos₂) |>.and (Ioo_mem_nhdsLT hs₁_lt_s₂)).exists
  rw [slope_def_field, hθs₂] at hr_slope
  have hθr_lt : θ r < (k : ℝ) * Real.pi := by
    have := (div_pos_iff.mp hr_slope).resolve_left fun h' ↦ (sub_neg.mpr hr_ioo.2).not_gt h'.2
    linarith [this.1]
  linarith [hθ_ioo r hr_ioo]

/-- An interior zero `y(t₀) = 0` (`a < t₀ < b`) forces `pruferPhase ... a b > π`. -/
theorem pruferPhase_gt_pi_of_exists_zero {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) {u : ℝ → ℝ}
    (hu : Continuous u) (α β c ω a t₀ b : ℝ) (hat₀ : a < t₀) (ht₀b : t₀ < b)
    (hy0 : dirichletSol f α β c u ω a t₀ = 0) :
    Real.pi < pruferPhase f α β c u ω a b := by
  have hθa : pruferPhase f α β c u ω a a = (0 : ℤ) * Real.pi := by
    simp [pruferPhase]
  have hθt₀_pos : 0 < pruferPhase f α β c u ω a t₀ := by
    simpa using pruferPhase_gt_int_mul_pi_of_eq hf hu α β c ω a a t₀ 0 hθa hat₀
  have hpolar : 0 = Real.sqrt (dirichletSol f α β c u ω a t₀ ^ 2 +
      dirichletQuasi f α β c u ω a t₀ ^ 2) *
      Real.sin (pruferPhase f α β c u ω a t₀) :=
    hy0 ▸ (dirichletSol_eq_radius_mul_sin_and_cos hf hu α β c ω a t₀).1
  have hr_pos : 0 < Real.sqrt (dirichletSol f α β c u ω a t₀ ^ 2 +
      dirichletQuasi f α β c u ω a t₀ ^ 2) :=
    Real.sqrt_pos.mpr (dirichletSol_sq_add_quasi_sq_pos hf hu α β c ω a t₀)
  have hsin : Real.sin (pruferPhase f α β c u ω a t₀) = 0 :=
    (mul_eq_zero.mp hpolar.symm).resolve_left hr_pos.ne'
  obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp hsin
  have hk_pos : (0 : ℝ) < (k : ℝ) * Real.pi := hk ▸ hθt₀_pos
  have hk_ge1 : (1 : ℤ) ≤ k := by
    have : (0 : ℝ) < k := (mul_pos_iff_of_pos_right Real.pi_pos).mp hk_pos
    exact Int.cast_pos.mp this
  have hk_real : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_ge1
  have hpi_le : Real.pi ≤ (k : ℝ) * Real.pi := by nlinarith [Real.pi_pos]
  exact hpi_le.trans_lt
    (pruferPhase_gt_int_mul_pi_of_eq hf hu α β c ω a t₀ b k hk.symm ht₀b)

/-- Nonvanishing of `dirichletSol` on `(a, b]` bounds `pruferPhase ... a b < π`. -/
theorem pruferPhase_lt_pi_of_ne_zero {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) {u : ℝ → ℝ}
    (hu : Continuous u) (α β c ω a b : ℝ) (hab : a < b)
    (hne : ∀ t ∈ Ioc a b, dirichletSol f α β c u ω a t ≠ 0) :
    pruferPhase f α β c u ω a b < Real.pi := by
  set θ := pruferPhase f α β c u ω a
  have hprufer := isPruferSolOn_dirichlet hf hu α β c ω a
  have hθ_cont : Continuous θ := by
    simpa [continuousOn_univ] using hprufer.continuousOn_phase
  have hθa : θ a = 0 := intervalIntegral.integral_same
  by_contra hge; push Not at hge
  obtain ⟨t₀, ht₀, hθt₀⟩ := intermediate_value_Icc hab.le hθ_cont.continuousOn
    ⟨by linarith [Real.pi_pos], hge⟩
  have ht₀_gt : a < t₀ := lt_of_le_of_ne ht₀.1 fun h ↦ by
    rw [← h, hθa] at hθt₀; linarith [Real.pi_pos]
  have hpolar := (dirichletSol_eq_radius_mul_sin_and_cos hf hu α β c ω a t₀).1
  change dirichletSol f α β c u ω a t₀ =
    Real.sqrt (dirichletSol f α β c u ω a t₀ ^ 2 + dirichletQuasi f α β c u ω a t₀ ^ 2) *
      Real.sin (θ t₀) at hpolar
  rw [hθt₀, Real.sin_pi, mul_zero] at hpolar
  exact hne t₀ ⟨ht₀_gt, ht₀.2⟩ hpolar

end PruferPhaseBridge

end Papers.arxiv_2410_19824
