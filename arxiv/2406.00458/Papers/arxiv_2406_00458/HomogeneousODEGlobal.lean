module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Changbing Hu, Junyuan Yang, James D. Johnson, and Jiaxu Li, "Modeling the distribution of insulin
in pancreas", arXiv:2406.00458 (v1), https://arxiv.org/abs/2406.00458v1. Original paper copyright
(c) 2024 the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2406_00458.HomogeneousODE
public import Mathlib.Topology.EMetricSpace.Lipschitz

import PaperLib.Analysis.ODE.CompactExit
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Topology.MetricSpace.Bounded

/-!
# Global Existence, Uniqueness, and Stability for the Spatially Homogeneous ODE

Complements `Papers.arxiv_2406_00458.HomogeneousODE` by establishing local Lipschitz regularity
of the Hill-type reaction vector field `reactionVec p` on `State = EuclideanSpace ℝ (Fin 2)`,
global forward existence and uniqueness of trajectories in the positive quadrant `(0, ∞)²` via
compact sublevel trapping of the Volterra--Hill Lyapunov function `lyapunovV`, and concrete
constant and nonconstant solution witnesses.

## Main declarations

* `Papers.arxiv_2406_00458.reactionVec_lipschitzOn_closedBall`: explicit Lipschitz bound
  `(2 a R + σ / b + d_i)` for `reactionVec p` on `closedBall 0 R ⊆ State`.
* `Papers.arxiv_2406_00458.reactionVec_locallyLipschitz`: `LocallyLipschitz (reactionVec p)`.
* `Papers.arxiv_2406_00458.homogeneousODESol_unique`: uniqueness on `[0, ∞)` of solutions to
  `IsHomogeneousODESol p` with matching initial data.
* `Papers.arxiv_2406_00458.exists_homogeneousODESol`: global existence of a solution
  `(G, I)` on `[0, ∞)` for every positive initial datum `(G₀, I₀) ∈ (0, ∞)²`.
* `Papers.arxiv_2406_00458.existsUnique_homogeneousODESol_global_stability`: combined global
  existence, uniqueness, positive invariance, and convergence to `(G⋆, I⋆)`.
* `Papers.arxiv_2406_00458.eqState_isHomogeneousODESol` and
  `Papers.arxiv_2406_00458.tableOne_homogeneousODESol_nonconst_witness`: constant equilibrium
  and nonconstant physiological solution witnesses.

## Source correspondence

* `PancModel_v04-2019.tex` (`arXiv:2406.00458v1`):
  - Section 3.1:
    global well-posedness and asymptotic stability of the spatially homogeneous ODE system on
    `(0, ∞)²`.

## Formalization notes

None in this module; see `Papers/arxiv_2406_00458/README.md`.
-/

public section

open Filter Set Metric
open scoped NNReal Topology

namespace Papers.arxiv_2406_00458

/-! ### Local Lipschitz regularity of `reactionVec` -/

private lemma norm_state_le_abs_sum (w : State) : ‖w‖ ≤ |w 0| + |w 1| := by
  have hsq : ‖w‖ ^ 2 ≤ (|w 0| + |w 1|) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
    nlinarith [sq_abs (w 0), sq_abs (w 1), abs_nonneg (w 0), abs_nonneg (w 1)]
  nlinarith [norm_nonneg w, abs_nonneg (w 0), abs_nonneg (w 1)]

/-- Explicit Lipschitz bound for the reaction vector field `reactionVec p` on the closed ball
`closedBall 0 R` in `State = EuclideanSpace ℝ (Fin 2)`. -/
theorem reactionVec_lipschitzOn_closedBall (p : Params) {R : ℝ} (hR : 0 ≤ R) :
    ∀ u v : State, ‖u‖ ≤ R → ‖v‖ ≤ R →
      ‖reactionVec p u - reactionVec p v‖ ≤
        (2 * p.a * R + p.σ / p.b + p.dI) * ‖u - v‖ := by
  intro u v hu hv
  have coord_le : ∀ (w : State) (i : Fin 2), |w i| ≤ ‖w‖ := fun w i ↦ by
    simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le w i
  have hu1 : |u 1| ≤ R := (coord_le u 1).trans hu
  have hv0 : |v 0| ≤ R := (coord_le v 0).trans hv
  have hdx0 : |u 0 - v 0| ≤ ‖u - v‖ := coord_le (u - v) 0
  have hdx1 : |u 1 - v 1| ≤ ‖u - v‖ := coord_le (u - v) 1
  have hcomp0 : |(reactionVec p u - reactionVec p v) 0| ≤ 2 * p.a * R * ‖u - v‖ := by
    have hdiff : (reactionVec p u - reactionVec p v) 0 =
        -p.a * (u 0 - v 0) * u 1 - p.a * v 0 * (u 1 - v 1) := by
      simp only [PiLp.sub_apply, reactionVec_apply_zero]; ring
    rw [hdiff]
    calc |-p.a * (u 0 - v 0) * u 1 - p.a * v 0 * (u 1 - v 1)|
        ≤ |-p.a * (u 0 - v 0) * u 1| + |p.a * v 0 * (u 1 - v 1)| := abs_sub _ _
      _ = p.a * |u 0 - v 0| * |u 1| + p.a * |v 0| * |u 1 - v 1| := by
          simp only [abs_mul, abs_neg, abs_of_pos p.ha]
      _ ≤ p.a * ‖u - v‖ * R + p.a * R * ‖u - v‖ := by
          have ha := p.ha.le
          gcongr
      _ = 2 * p.a * R * ‖u - v‖ := by ring
  have hcomp1 : |(reactionVec p u - reactionVec p v) 1| ≤ (p.σ / p.b + p.dI) * ‖u - v‖ := by
    have hdiff : (reactionVec p u - reactionVec p v) 1 =
        (hillSecretion p (u 0) - hillSecretion p (v 0)) - p.dI * (u 1 - v 1) := by
      simp only [PiLp.sub_apply, reactionVec_apply_one]; ring
    rw [hdiff]
    calc |(hillSecretion p (u 0) - hillSecretion p (v 0)) - p.dI * (u 1 - v 1)|
        ≤ |hillSecretion p (u 0) - hillSecretion p (v 0)| + |p.dI * (u 1 - v 1)| := abs_sub _ _
      _ ≤ (p.σ / p.b) * |u 0 - v 0| + p.dI * |u 1 - v 1| := by
          rw [abs_mul, abs_of_pos p.hdI]
          linarith [abs_hillSecretion_sub_le p (u 0) (v 0)]
      _ ≤ (p.σ / p.b) * ‖u - v‖ + p.dI * ‖u - v‖ := by
          have h1 : 0 ≤ p.σ / p.b := div_nonneg p.hσ.le p.hb.le
          have h2 : 0 ≤ p.dI := p.hdI.le
          gcongr
      _ = (p.σ / p.b + p.dI) * ‖u - v‖ := by ring
  linarith [norm_state_le_abs_sum (reactionVec p u - reactionVec p v)]

/-- Local Lipschitz regularity of `reactionVec p` on `State = EuclideanSpace ℝ (Fin 2)`. -/
theorem reactionVec_locallyLipschitz (p : Params) : LocallyLipschitz (reactionVec p) := by
  intro u
  let R : ℝ := ‖u‖ + 1
  have hR : 0 ≤ R := by dsimp [R]; linarith [norm_nonneg u]
  let K : ℝ≥0 := ⟨2 * p.a * R + p.σ / p.b + p.dI,
    by linarith [mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) p.ha.le) hR,
      div_nonneg p.hσ.le p.hb.le, p.hdI]⟩
  refine ⟨K, Metric.closedBall u 1, Metric.closedBall_mem_nhds u zero_lt_one, ?_⟩
  rw [lipschitzOnWith_iff_norm_sub_le]
  intro x hx y hy
  exact reactionVec_lipschitzOn_closedBall p hR x y
    ((norm_le_norm_sub_add x u).trans (by linarith [mem_closedBall_iff_norm.mp hx]))
    ((norm_le_norm_sub_add y u).trans (by linarith [mem_closedBall_iff_norm.mp hy]))

/-! ### Uniqueness of solutions on `[0, ∞)` -/

private lemma mkState_eq_smul_single (g i : ℝ) :
    mkState g i =
      g • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
        i • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
  ext j
  fin_cases j <;> simp [EuclideanSpace.single]

private lemma hasDerivAt_mkState {G I : ℝ → ℝ} {g' i' t : ℝ}
    (hG : HasDerivAt G g' t) (hI : HasDerivAt I i' t) :
    HasDerivAt (fun s ↦ mkState (G s) (I s)) (mkState g' i') t := by
  have hfun : (fun s ↦ mkState (G s) (I s)) =
      fun s ↦ G s • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
        I s • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
    ext s; exact congrArg (fun v : State ↦ v _) (mkState_eq_smul_single (G s) (I s))
  rw [hfun, mkState_eq_smul_single g' i']
  exact (hG.smul_const _).add (hI.smul_const _)

private lemma isGlobalForwardODESol_of_isHomogeneousODESol (p : Params) {G I : ℝ → ℝ}
    (h : IsHomogeneousODESol p G I) :
    ODE.IsGlobalForwardODESol (reactionVec p) Set.univ (mkState (G 0) (I 0))
      (fun t ↦ mkState (G t) (I t)) := by
  refine ⟨rfl, fun _ _ ↦ trivial, fun t ht ↦ ?_⟩
  have hdt := h t ht
  have hd : HasDerivAt (fun s ↦ mkState (G s) (I s))
      (reactionVec p (mkState (G t) (I t))) t := by
    simpa only [reactionVec_def, mkState_apply_zero, mkState_apply_one] using
      hasDerivAt_mkState hdt.1 hdt.2
  exact hd.hasDerivWithinAt

/-- **Uniqueness on `[0, ∞)`**: any two solutions `(G₁, I₁)` and `(G₂, I₂)` of the spatially
homogeneous ODE with the same initial datum `(G₁ 0, I₁ 0) = (G₂ 0, I₂ 0)` coincide for all
`t ≥ 0`. -/
theorem homogeneousODESol_unique (p : Params) {G₁ I₁ G₂ I₂ : ℝ → ℝ}
    (h₁ : IsHomogeneousODESol p G₁ I₁) (h₂ : IsHomogeneousODESol p G₂ I₂)
    (hG0 : G₁ 0 = G₂ 0) (hI0 : I₁ 0 = I₂ 0) :
    Set.EqOn G₁ G₂ (Set.Ici 0) ∧ Set.EqOn I₁ I₂ (Set.Ici 0) := by
  have hlip : LocallyLipschitzOn Set.univ (reactionVec p) :=
    (reactionVec_locallyLipschitz p).locallyLipschitzOn
  have hu₁ := isGlobalForwardODESol_of_isHomogeneousODESol p h₁
  have hu₂ : ODE.IsGlobalForwardODESol (reactionVec p) Set.univ (mkState (G₁ 0) (I₁ 0))
      (fun t ↦ mkState (G₂ t) (I₂ t)) := by
    rw [hG0, hI0]
    exact isGlobalForwardODESol_of_isHomogeneousODESol p h₂
  have heq := ODE.eqOn_Ici_of_locallyLipschitzOn hlip hu₁ hu₂
  refine ⟨fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · simpa only [mkState_apply_zero] using congrArg (fun v : State ↦ v 0) (heq ht)
  · simpa only [mkState_apply_one] using congrArg (fun v : State ↦ v 1) (heq ht)

/-! ### Global forward existence in `(0, ∞)²` via Lyapunov compact sublevel trapping -/

private lemma hasDerivAt_lyapunovGPart (p : Params) {G : ℝ} (hG : 0 < G) :
    HasDerivAt
      (fun x : ℝ ↦
        (p.σ / (2 * p.a)) * Real.log ((p.b ^ 2 + x ^ 2) / (p.b ^ 2 + eqG p ^ 2)) -
          (hillSecretion p (eqG p) / p.a) * Real.log (x / eqG p))
      ((hillSecretion p G - hillSecretion p (eqG p)) / (p.a * G)) G := by
  have h1 : HasDerivAt (fun x : ℝ ↦ (p.b ^ 2 + x ^ 2) / (p.b ^ 2 + eqG p ^ 2))
      ((2 * G) / (p.b ^ 2 + eqG p ^ 2)) G := by
    have hpow : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * G) G := by
      simpa using hasDerivAt_pow 2 G
    simpa using (hpow.const_add (p.b ^ 2)).div_const (p.b ^ 2 + eqG p ^ 2)
  have h1_ne : (p.b ^ 2 + G ^ 2) / (p.b ^ 2 + eqG p ^ 2) ≠ 0 :=
    div_ne_zero (denom_hill_pos p G).ne' (denom_hill_pos p (eqG p)).ne'
  have hlog1 := h1.log h1_ne
  have h2 : HasDerivAt (fun x : ℝ ↦ x / eqG p) (1 / eqG p) G :=
    (hasDerivAt_id G).div_const (eqG p)
  have h2_ne : G / eqG p ≠ 0 := div_ne_zero hG.ne' (eqG_pos p).ne'
  have hlog2 := h2.log h2_ne
  have hcomb := (hlog1.const_mul (p.σ / (2 * p.a))).sub
    (hlog2.const_mul (hillSecretion p (eqG p) / p.a))
  refine hcomb.congr_deriv ?_
  rw [hillSecretion_def, hillSecretion_def]
  have hden : p.b ^ 2 + G ^ 2 ≠ 0 := (denom_hill_pos p G).ne'
  have hdenStar : p.b ^ 2 + eqG p ^ 2 ≠ 0 := (denom_hill_pos p (eqG p)).ne'
  field_simp [hden, hdenStar, p.ha.ne', hG.ne', (eqG_pos p).ne']

private lemma hasFDerivAt_lyapunovV_state (p : Params) {u : State} (hu : 0 < u 0) :
    HasFDerivAt (fun z : State ↦ lyapunovV p (z 0) (z 1))
      (((hillSecretion p (u 0) - hillSecretion p (eqG p)) / (p.a * u 0)) •
          EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) +
        (u 1 - eqI p) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) u := by
  have h0 := (hasDerivAt_lyapunovGPart p hu).comp_hasFDerivAt u
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt
  have hIderiv : HasDerivAt (fun y : ℝ ↦ (1 / 2 : ℝ) * (y - eqI p) ^ 2) (u 1 - eqI p) (u 1) := by
    refine ((((hasDerivAt_id (u 1)).sub_const (eqI p)).pow 2).const_mul (1 / 2 : ℝ)).congr_deriv ?_
    simp only [id_eq, Nat.add_one_sub_one, pow_one, mul_one]; ring
  have h1 := hIderiv.comp_hasFDerivAt u (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt
  convert h0.add h1 using 1; ext z; rfl

private lemma lyapunovV_fderiv_dissipation_nonpos (p : Params) {u : State} (hu : 0 < u 0) :
    (((hillSecretion p (u 0) - hillSecretion p (eqG p)) / (p.a * u 0)) •
        EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) +
      (u 1 - eqI p) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) (reactionVec p u) ≤ 0 := by
  have hval :
      (((hillSecretion p (u 0) - hillSecretion p (eqG p)) / (p.a * u 0)) •
          EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) +
        (u 1 - eqI p) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) (reactionVec p u) =
      -(p.dI * (u 1 - eqI p) ^ 2 +
        (eqI p / u 0) * ((hillSecretion p (u 0) - hillSecretion p (eqG p)) * (u 0 - eqG p))) := by
    change ((hillSecretion p (u 0) - hillSecretion p (eqG p)) / (p.a * u 0)) *
        (reactionVec p u 0) + (u 1 - eqI p) * (reactionVec p u 1) = _
    rw [reactionVec_apply_zero, reactionVec_apply_one, ← eq_G_mul_I p]
    field_simp [p.ha.ne', hu.ne']
    rw [eq_hill_eq p]; ring
  rw [hval]
  have hprod_nn : 0 ≤ (hillSecretion p (u 0) - hillSecretion p (eqG p)) * (u 0 - eqG p) := by
    rcases lt_trichotomy (u 0) (eqG p) with hlt | heq | hgt
    · have hh := hillSecretion_strictMonoOn_Ioi p hu (eqG_pos p) hlt
      exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
    · rw [heq, sub_self, zero_mul]
    · have hh := hillSecretion_strictMonoOn_Ioi p (eqG_pos p) hu hgt
      exact mul_nonneg (by linarith) (by linarith)
  have h1 : 0 ≤ p.dI * (u 1 - eqI p) ^ 2 := mul_nonneg p.hdI.le (sq_nonneg _)
  have h2 : 0 ≤ (eqI p / u 0) *
      ((hillSecretion p (u 0) - hillSecretion p (eqG p)) * (u 0 - eqG p)) :=
    mul_nonneg (div_nonneg (eqI_pos p).le hu.le) hprod_nn
  linarith

private lemma isLocalForwardODESol_lyapunovV_le (p : Params) {x₀ : State} {T : ℝ} {x : ℝ → State}
    (hx : ODE.IsLocalForwardODESol (reactionVec p) {u : State | 0 < u 0 ∧ 0 < u 1} x₀ T x) :
    ∀ t ∈ Icc 0 T, lyapunovV p (x t 0) (x t 1) ≤ lyapunovV p (x₀ 0) (x₀ 1) := by
  let V : State → ℝ := fun z ↦ lyapunovV p (z 0) (z 1)
  have hanti : AntitoneOn (V ∘ x) (Icc 0 T) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 T)
      (fun s hs ↦ (hasFDerivAt_lyapunovV_state p
        (hx.mem_domain hs).1).continuousAt.comp_continuousWithinAt (hx.continuousOn s hs))
      (fun s hs ↦ ?_) (fun s hs ↦ ?_)
    · rw [interior_Icc] at hs
      exact ((hasFDerivAt_lyapunovV_state p
        (hx.mem_domain (Ioo_subset_Icc_self hs)).1).comp_hasDerivAt s
          (hx.hasDerivAt hs)).differentiableAt.differentiableWithinAt
    · rw [interior_Icc] at hs
      have hs0 : 0 < x s 0 := (hx.mem_domain (Ioo_subset_Icc_self hs)).1
      rw [((hasFDerivAt_lyapunovV_state p hs0).comp_hasDerivAt s (hx.hasDerivAt hs)).deriv]
      exact lyapunovV_fderiv_dissipation_nonpos p hs0
  intro t ht
  simpa only [Function.comp_apply, hx.apply_zero] using hanti (left_mem_Icc.mpr hx.nonneg) ht ht.1

private lemma isLocalForwardODESol_I_ge_min (p : Params) {G₀ I₀ Gmin T : ℝ} {x : ℝ → State}
    (hGmin_pos : 0 < Gmin)
    (hx : ODE.IsLocalForwardODESol (reactionVec p) {u : State | 0 < u 0 ∧ 0 < u 1}
      (mkState G₀ I₀) T x)
    (hGge : ∀ s ∈ Icc 0 T, Gmin ≤ x s 0) :
    ∀ t ∈ Icc 0 T, min I₀ (hillSecretion p Gmin / p.dI) ≤ x t 1 := by
  set cI : ℝ := hillSecretion p Gmin / p.dI
  let ψ : ℝ → ℝ := fun s ↦ Real.exp (p.dI * s) * (x s 1 - cI)
  have hψ_deriv : ∀ s ∈ Ioo 0 T,
      HasDerivAt ψ (Real.exp (p.dI * s) * (hillSecretion p (x s 0) - hillSecretion p Gmin)) s := by
    intro s hs
    have hexp : HasDerivAt (fun r : ℝ ↦ Real.exp (p.dI * r)) (Real.exp (p.dI * s) * p.dI) s := by
      simpa [mul_comm] using ((hasDerivAt_id s).const_mul p.dI).exp
    have hI : HasDerivAt (fun r : ℝ ↦ x r 1 - cI) (reactionI p (x s 0) (x s 1)) s :=
      ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt.comp_hasDerivAt s
        (hx.hasDerivAt hs)).sub_const cI
    refine (hexp.mul hI).congr_deriv ?_
    rw [reactionI_def]
    have hcI : p.dI * cI = hillSecretion p Gmin := mul_div_cancel₀ _ p.hdI.ne'
    calc Real.exp (p.dI * s) * p.dI * (x s 1 - cI) +
          Real.exp (p.dI * s) * (hillSecretion p (x s 0) - p.dI * x s 1)
        = Real.exp (p.dI * s) * (hillSecretion p (x s 0) - p.dI * cI) := by ring
      _ = Real.exp (p.dI * s) * (hillSecretion p (x s 0) - hillSecretion p Gmin) := by rw [hcI]
  have hmono : MonotoneOn ψ (Icc 0 T) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 T)
      (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn).mul
        (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp_continuousOn
          hx.continuousOn).sub continuousOn_const))
      (fun s hs ↦ by
        rw [interior_Icc] at hs
        exact (hψ_deriv s hs).differentiableAt.differentiableWithinAt)
      (fun s hs ↦ ?_)
    rw [interior_Icc] at hs
    rw [(hψ_deriv s hs).deriv]
    have hGge_s : Gmin ≤ x s 0 := hGge s (Ioo_subset_Icc_self hs)
    exact mul_nonneg (Real.exp_nonneg _) (sub_nonneg.mpr
      ((hillSecretion_strictMonoOn_Ioi p).monotoneOn hGmin_pos
        (lt_of_lt_of_le hGmin_pos hGge_s) hGge_s))
  intro t ht
  have hle : ψ 0 ≤ ψ t := hmono (left_mem_Icc.mpr hx.nonneg) ht ht.1
  dsimp only [ψ] at hle
  rw [mul_zero, Real.exp_zero, one_mul, hx.apply_zero, mkState_apply_one] at hle
  have hmul := mul_le_mul_of_nonneg_left hle (Real.exp_nonneg (-p.dI * t))
  have hcancel : Real.exp (-p.dI * t) * (Real.exp (p.dI * t) * (x t 1 - cI)) = x t 1 - cI := by
    rw [← mul_assoc, ← Real.exp_add, show -p.dI * t + p.dI * t = 0 by ring, Real.exp_zero, one_mul]
  rw [hcancel] at hmul
  rcases le_or_gt cI I₀ with hcI_le | hI₀_lt
  · exact (min_le_right I₀ cI).trans
      (by linarith [mul_nonneg (Real.exp_nonneg (-p.dI * t)) (sub_nonneg.mpr hcI_le)])
  · have hexp_le : Real.exp (-p.dI * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [p.hdI, ht.1])
    exact (min_le_left I₀ cI).trans (by nlinarith)

/-- **Global existence in the positive quadrant `(0, ∞)²`**: for every positive initial state
`G₀ > 0, I₀ > 0`, there exists a global solution `(G, I)` of the spatially homogeneous ODE on
`[0, ∞)` with `G 0 = G₀` and `I 0 = I₀`. -/
theorem exists_homogeneousODESol (p : Params) {G₀ I₀ : ℝ} (hG₀ : 0 < G₀) (hI₀ : 0 < I₀) :
    ∃ G I : ℝ → ℝ, G 0 = G₀ ∧ I 0 = I₀ ∧ IsHomogeneousODESol p G I := by
  let Ω : Set State := {u : State | 0 < u 0 ∧ 0 < u 1}
  have hΩ : IsOpen Ω :=
    (isOpen_Ioi.preimage (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous).inter
      (isOpen_Ioi.preimage (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous)
  let x₀ : State := mkState G₀ I₀
  obtain ⟨Gmin, Gmax, Imax, hGmin_pos, _, _, hbox⟩ :=
    lyapunovV_sublevel_compact_bounds p (lyapunovV p G₀ I₀)
  let Imin : ℝ := min I₀ (hillSecretion p Gmin / p.dI)
  have hImin_pos : 0 < Imin := lt_min hI₀
    (div_pos (by
      rw [hillSecretion_def]
      exact div_pos (mul_pos p.hσ (sq_pos_of_pos hGmin_pos)) (denom_hill_pos p Gmin)) p.hdI)
  let K : Set State :=
    {u : State | Gmin ≤ u 0 ∧ u 0 ≤ Gmax ∧ Imin ≤ u 1 ∧ |u 1 - eqI p| ≤ Imax}
  have hKΩ : K ⊆ Ω := fun u hu ↦
    ⟨lt_of_lt_of_le hGmin_pos hu.1, lt_of_lt_of_le hImin_pos hu.2.2.1⟩
  have hx₀K : x₀ ∈ K := by
    have h0 := hbox G₀ I₀ hG₀ le_rfl
    exact ⟨h0.1, h0.2.1, min_le_left _ _, h0.2.2⟩
  have hK_closed : IsClosed K :=
    (isClosed_Ici.preimage (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous).inter <|
      (isClosed_Iic.preimage (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous).inter <|
      (isClosed_Ici.preimage (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous).inter <|
      isClosed_Iic.preimage
        (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.sub continuous_const).abs)
  have hK_bdd : Bornology.IsBounded K := by
    refine (Metric.isBounded_closedBall (x := (0 : State)) (r := Gmax + Imax + |eqI p|)).subset
      fun u hu ↦ ?_
    rw [mem_closedBall_zero_iff]
    have habs0 : |u 0| ≤ Gmax := by rw [abs_of_pos (lt_of_lt_of_le hGmin_pos hu.1)]; exact hu.2.1
    have habs1 : |u 1| ≤ Imax + |eqI p| := by
      have htri : |u 1| ≤ |u 1 - eqI p| + |eqI p| := by
        simpa [sub_add_cancel] using abs_add_le (u 1 - eqI p) (eqI p)
      linarith [hu.2.2.2]
    exact (norm_state_le_abs_sum u).trans (by linarith)
  have hK : IsCompact K := Metric.isCompact_of_isClosed_isBounded hK_closed hK_bdd
  have htrap : ∀ T ≥ 0, ∀ x : ℝ → State, ODE.IsLocalForwardODESol (reactionVec p) Ω x₀ T x →
      ∀ t ∈ Icc 0 T, x t ∈ K := by
    intro T _ x hx
    have hVle := isLocalForwardODESol_lyapunovV_le p hx
    have hbox_x : ∀ s ∈ Icc 0 T, Gmin ≤ x s 0 ∧ x s 0 ≤ Gmax ∧ |x s 1 - eqI p| ≤ Imax :=
      fun s hs ↦ hbox (x s 0) (x s 1) (hx.mem_domain hs).1 (hVle s hs)
    have hIge := isLocalForwardODESol_I_ge_min p hGmin_pos hx (fun s hs ↦ (hbox_x s hs).1)
    exact fun t ht ↦ ⟨(hbox_x t ht).1, (hbox_x t ht).2.1, hIge t ht, (hbox_x t ht).2.2⟩
  obtain ⟨u_fwd, hu_fwd, -⟩ := ODE.exists_globalForwardODESol_of_compact_trap hΩ
    (reactionVec_locallyLipschitz p).locallyLipschitzOn hK hKΩ hx₀K htrap
  let u : ℝ → State := fun t ↦
    if 0 ≤ t then u_fwd t else u_fwd 0 + t • reactionVec p (u_fwd 0)
  have hu_eq_fwd : ∀ t : ℝ, 0 ≤ t → u t = u_fwd t := fun t ht ↦ by simp [u, ht]
  have hu0 : u 0 = x₀ := by rw [hu_eq_fwd 0 le_rfl, hu_fwd.apply_zero]
  have hu_deriv : ∀ t : ℝ, 0 ≤ t → HasDerivAt u (reactionVec p (u t)) t := by
    intro t ht
    rcases eq_or_lt_of_le ht with rfl | ht_pos
    · have hright : HasDerivWithinAt u (reactionVec p (u 0)) (Ici 0) 0 := by
        rw [hu_eq_fwd 0 le_rfl]
        exact (hu_fwd.hasDerivWithinAt le_rfl).congr hu_eq_fwd (hu_eq_fwd 0 le_rfl)
      have hleft : HasDerivWithinAt u (reactionVec p (u 0)) (Iic 0) 0 := by
        have hlin : HasDerivAt (fun s : ℝ ↦ u_fwd 0 + s • reactionVec p (u_fwd 0))
            (reactionVec p (u_fwd 0)) 0 := by
          simpa only [one_smul] using
            ((hasDerivAt_id' (0 : ℝ)).smul_const (reactionVec p (u_fwd 0))).const_add (u_fwd 0)
        rw [hu_eq_fwd 0 le_rfl]
        refine hlin.hasDerivWithinAt.congr (fun s hs ↦ ?_) (by simp [u])
        rcases eq_or_lt_of_le hs with rfl | hs_neg
        · simp [u]
        · simp [u, not_le.mpr hs_neg]
      have hunion := hleft.union hright
      rw [Iic_union_Ici] at hunion
      exact hasDerivWithinAt_univ.mp hunion
    · have hev : u =ᶠ[𝓝 t] u_fwd := by
        filter_upwards [Ioi_mem_nhds ht_pos] with s hs
        exact hu_eq_fwd s (le_of_lt hs)
      rw [hu_eq_fwd t ht]
      exact (hu_fwd.hasDerivAt ht_pos).congr_of_eventuallyEq hev
  refine ⟨fun t ↦ u t 0, fun t ↦ u t 1,
    by simpa [x₀] using congrArg (fun v : State ↦ v 0) hu0,
    by simpa [x₀] using congrArg (fun v : State ↦ v 1) hu0, fun t ht ↦ ?_⟩
  exact ⟨(EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt.comp_hasDerivAt t (hu_deriv t ht),
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt.comp_hasDerivAt t (hu_deriv t ht)⟩

/-! ### Combined global well-posedness and asymptotic stability -/

/-- **Combined global existence, uniqueness, positive invariance, and global asymptotic
stability**: for every positive initial state `(G₀, I₀) ∈ (0, ∞)²`, there exists a unique
global solution `(G, I)` of the spatially homogeneous ODE on `[0, ∞)` with `(G 0, I 0) = (G₀, I₀)`;
it remains strictly positive for all `t ≥ 0` and converges to `(G⋆, I⋆)` as `t → +∞`. -/
theorem existsUnique_homogeneousODESol_global_stability (p : Params) {G₀ I₀ : ℝ}
    (hG₀ : 0 < G₀) (hI₀ : 0 < I₀) :
    ∃ G I : ℝ → ℝ,
      G 0 = G₀ ∧ I 0 = I₀ ∧
      IsHomogeneousODESol p G I ∧
      (∀ t : ℝ, 0 ≤ t → 0 < G t ∧ 0 < I t) ∧
      (Filter.Tendsto G Filter.atTop (nhds (eqG p)) ∧
        Filter.Tendsto I Filter.atTop (nhds (eqI p))) ∧
      ∀ G' I' : ℝ → ℝ, G' 0 = G₀ → I' 0 = I₀ → IsHomogeneousODESol p G' I' →
        Set.EqOn G' G (Set.Ici 0) ∧ Set.EqOn I' I (Set.Ici 0) := by
  obtain ⟨G, I, hG0, hI0, hsol⟩ := exists_homogeneousODESol p hG₀ hI₀
  have hG0_pos : 0 < G 0 := hG0.symm ▸ hG₀
  have hI0_pos : 0 < I 0 := hI0.symm ▸ hI₀
  exact ⟨G, I, hG0, hI0, hsol,
    homogeneousODE_pos_invariant p hsol hG0_pos hI0_pos,
    homogeneousODE_global_stability p hsol hG0_pos hI0_pos,
    fun G' I' hG'0 hI'0 hsol' ↦
      homogeneousODESol_unique p hsol' hsol (hG'0.trans hG0.symm) (hI'0.trans hI0.symm)⟩

/-! ### Concrete constant and nonconstant solution witnesses -/

/-- The constant equilibrium trajectory `t ↦ (G⋆, I⋆)` satisfies `IsHomogeneousODESol p`. -/
theorem eqState_isHomogeneousODESol (p : Params) :
    IsHomogeneousODESol p (fun _ ↦ eqG p) (fun _ ↦ eqI p) := by
  intro t _
  have hG0 : reactionG p (eqG p) (eqI p) = 0 := by
    rw [reactionG_def, eq_G_mul_I p, sub_self]
  have hI0 : reactionI p (eqG p) (eqI p) = 0 := by
    rw [reactionI_def, eq_hill_eq p, sub_self]
  rw [hG0, hI0]
  exact ⟨hasDerivAt_const t (eqG p), hasDerivAt_const t (eqI p)⟩

/-- **Nonconstant physiological trajectory witness (Table 1 parameters)**: starting from
`(G₀, I₀) = (2 G⋆, I⋆) ≠ (G⋆, I⋆)`, there exists a global solution `(G, I)` of the spatially
homogeneous ODE for `tableOneParams` that remains strictly positive for all `t ≥ 0` and
converges to `(G⋆, I⋆)` as `t → +∞`. -/
theorem tableOne_homogeneousODESol_nonconst_witness :
    ∃ G I : ℝ → ℝ,
      G 0 = 2 * eqG tableOneParams ∧
      I 0 = eqI tableOneParams ∧
      G 0 ≠ eqG tableOneParams ∧
      IsHomogeneousODESol tableOneParams G I ∧
      (∀ t : ℝ, 0 ≤ t → 0 < G t ∧ 0 < I t) ∧
      (Filter.Tendsto G Filter.atTop (nhds (eqG tableOneParams)) ∧
        Filter.Tendsto I Filter.atTop (nhds (eqI tableOneParams))) := by
  have hGstar : 0 < eqG tableOneParams := eqG_pos tableOneParams
  have hG₀ : 0 < 2 * eqG tableOneParams := mul_pos two_pos hGstar
  have hI₀ : 0 < eqI tableOneParams := eqI_pos tableOneParams
  obtain ⟨G, I, hG0, hI0, hsol, hpos, hstab, -⟩ :=
    existsUnique_homogeneousODESol_global_stability tableOneParams hG₀ hI₀
  refine ⟨G, I, hG0, hI0, ?_, hsol, hpos, hstab⟩
  linarith

end Papers.arxiv_2406_00458
