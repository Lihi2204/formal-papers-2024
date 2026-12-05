module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Yassine Karoui, Remco I. Leine,
   "Extended invariant cones as Nonlinear Normal Modes of inhomogeneous piecewise linear
   systems", arXiv:2407.16096, https://arxiv.org/abs/2407.16096, DOI:
   https://doi.org/10.1016/j.ijnonlinmec.2025.105072. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.AugmentedExponential
public import PaperLib.Dynamics.HybridSystem.PiecewiseLinearCone
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Exponential

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Invariant Cones of Homogeneous `2CPL_n` Systems

Formalization of Section 3 (Equations (12)–(26)) of Karoui & Leine (`arXiv:2407.16096`):

- Homogeneous `2CPL_n` vector fields, state-space decomposition $\mathbb{R}^n = \mathcal{A}^-
  \cup \Sigma \cup \mathcal{A}^+$, continuity across $\Sigma$, and absence of Filippov sliding.
- Crossing subsets $\Sigma^\pm$, first-order transversal crossing criteria, and higher-order
  Lie-derivative crossing criteria along $\Sigma$.
- Closed-form piecewise matrix-exponential trajectories, first return times $t^\pm$, Poincaré
  half-maps $\mathcal{P}^\pm$, full Poincaré map $\mathcal{P}$, and degree-$0$ / degree-$1$
  positive homogeneity.
- Invariant cone nonlinear eigenvalue problem $\mathcal{P}(\xi) = \mu \xi$, recursive iterates
  $\mathcal{P}^{[k]}(\xi_0) = \mu^k \xi_0$, Jacobian eigenvector identity
  $D\mathcal{P}(\bar{\xi})\bar{\xi} = \mu \bar{\xi}$, and the $(n+3)$-dimensional algebraic
  system for numerical invariant cone computation.
-/

namespace Papers.arxiv_2407_16096

open scoped Matrix

section HomogeneousStructure

variable {n : ℕ} [NeZero n]

/-- Homogeneous two-zone piecewise linear (`2CPL_n`) vector field in Lur'e coordinates
(Eq. (12)): $\dot{x} = A^- x$ for $x_0 < 0$ and $\dot{x} = A^+ x$ for $x_0 \ge 0$. -/
public noncomputable def homogPWLField (A_neg A_pos : Matrix (Fin n) (Fin n) ℝ)
    (x : Fin n → ℝ) : Fin n → ℝ :=
  if x 0 < 0 then A_neg *ᵥ x else A_pos *ᵥ x

/-- Switching hyperplane $\Sigma = \{ x \in \mathbb{R}^n \mid x_0 = 0 \}$ (Eq. (13)). -/
public def lureSwitchingHyperplane : Set (Fin n → ℝ) :=
  { x | x 0 = 0 }

/-- Open negative subregion $\mathcal{A}^- = \{ x \in \mathbb{R}^n \mid x_0 < 0 \}$
(Eq. (14)). -/
public def subregionNegLure : Set (Fin n → ℝ) :=
  { x | x 0 < 0 }

/-- Open positive subregion $\mathcal{A}^+ = \{ x \in \mathbb{R}^n \mid x_0 > 0 \}$
(Eq. (14)). -/
public def subregionPosLure : Set (Fin n → ℝ) :=
  { x | 0 < x 0 }

/-- State-space trichotomy $\mathbb{R}^n = \mathcal{A}^- \cup \Sigma \cup \mathcal{A}^+$
(Eq. (14)). -/
public theorem stateSpace_trichotomy :
    (Set.univ : Set (Fin n → ℝ)) =
      subregionNegLure ∪ lureSwitchingHyperplane ∪ subregionPosLure := by
  ext x
  simp only [Set.mem_univ, Set.mem_union, subregionNegLure, lureSwitchingHyperplane,
    subregionPosLure, Set.mem_ofPred_eq, true_iff]
  rcases lt_trichotomy (x 0) 0 with hlt | heq | hgt
  · exact Or.inl (Or.inl hlt)
  · exact Or.inl (Or.inr heq)
  · exact Or.inr hgt

/-- Continuity condition on the switching hyperplane $\Sigma$ (Eq. (13)):
$A^+ x^* = A^- x^*$ for all $x^* \in \Sigma$. -/
public def homogContinuityCond (A_neg A_pos : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ x ∈ lureSwitchingHyperplane, A_pos *ᵥ x = A_neg *ᵥ x

/-- Equivalence of `homogContinuityCond` with equality of all columns $j \neq 0$ of $A^+$ and
$A^-$. -/
public theorem homogContinuityCond_iff_col_eq {A_neg A_pos : Matrix (Fin n) (Fin n) ℝ} :
    homogContinuityCond A_neg A_pos ↔
      ∀ i j : Fin n, j ≠ 0 → A_pos i j = A_neg i j := by
  constructor
  · intro hcont i j hj
    have hmem : Pi.single j (1 : ℝ) ∈ lureSwitchingHyperplane := by
      simp [lureSwitchingHyperplane, Ne.symm hj]
    have hi := congrFun (hcont (Pi.single j 1) hmem) i
    simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using hi
  · intro hcol x hx
    ext i
    simp only [Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hj : j = 0
    · subst hj
      simp [lureSwitchingHyperplane] at hx
      simp [hx]
    · rw [hcol i j hj]

/-- Absence of Filippov sliding on $\Sigma$: under continuity condition (Eq. (13)), the normal
components $(A^- x^*)_0$ and $(A^+ x^*)_0$ across $\Sigma$ agree identically, so trajectories
approaching $\Sigma$ cannot slide along $\Sigma$. -/
public theorem no_sliding_normal_component {A_neg A_pos : Matrix (Fin n) (Fin n) ℝ}
    (hcont : homogContinuityCond A_neg A_pos) {x : Fin n → ℝ}
    (hx : x ∈ lureSwitchingHyperplane) :
    (A_neg *ᵥ x) 0 = (A_pos *ᵥ x) 0 :=
  (congrFun (hcont x hx) 0).symm

/-- Global continuity of `homogPWLField` under the switching hyperplane continuity condition
(Eq. (13)). -/
public theorem continuous_homogPWLField {A_neg A_pos : Matrix (Fin n) (Fin n) ℝ}
    (hcont : homogContinuityCond A_neg A_pos) :
    Continuous (homogPWLField A_neg A_pos) := by
  have heq : homogPWLField A_neg A_pos =
      Dynamics.twoZonePWLField A_neg A_pos 0 0 (Pi.single 0 1) 0 := by
    ext x
    simp [homogPWLField, Dynamics.twoZonePWLField_def, dotProduct, Pi.single_apply]
  rw [heq]
  have hv : (Pi.single (0 : Fin n) (1 : ℝ) : Fin n → ℝ) ≠ 0 := by
    intro h0
    have h00 := congrFun h0 0
    simp at h00
  refine (Dynamics.continuous_twoZonePWLField_iff hv 0).mpr fun x hx ↦ ?_
  have hx0 : x ∈ lureSwitchingHyperplane := by
    simpa [lureSwitchingHyperplane, dotProduct, Pi.single_apply] using hx
  simpa using (hcont x hx0).symm

/-- Degree-$1$ positive homogeneity of the homogeneous `2CPL_n` vector field:
$F(\beta x) = \beta F(x)$ for all $\beta \ge 0$. -/
public theorem homogPWLField_smul (A_neg A_pos : Matrix (Fin n) (Fin n) ℝ)
    (x : Fin n → ℝ) {β : ℝ} (hβ : 0 ≤ β) :
    homogPWLField A_neg A_pos (β • x) = β • homogPWLField A_neg A_pos x := by
  rcases eq_or_lt_of_le hβ with rfl | hβpos
  · simp [homogPWLField]
  · simp only [homogPWLField, Pi.smul_apply, smul_eq_mul, Matrix.mulVec_smul]
    by_cases hx : x 0 < 0
    · have hbx : β * x 0 < 0 := mul_neg_of_pos_of_neg hβpos hx
      simp [hx, hbx]
    · have hbx : ¬(β * x 0 < 0) := not_lt.mpr (mul_nonneg hβ (not_lt.mp hx))
      simp [hx, hbx]

end HomogeneousStructure

section CrossingSets

variable {n : ℕ} [NeZero n]

/-- Negative crossing subset $\Sigma^- \subset \Sigma$ (Eq. (15)): initial states on $\Sigma$
whose forward trajectory enters $\mathcal{A}^-$ on $(0, \tau)$ for some $\tau > 0$. -/
public noncomputable def crossingNeg (A_neg : Matrix (Fin n) (Fin n) ℝ) :
    Set (Fin n → ℝ) :=
  { x ∈ lureSwitchingHyperplane |
    ∃ τ > 0, ∀ t ∈ Set.Ioo (0 : ℝ) τ, (NormedSpace.exp (t • A_neg) *ᵥ x) 0 < 0 }

/-- Positive crossing subset $\Sigma^+ \subset \Sigma$ (Eq. (15)): initial states on $\Sigma$
whose forward trajectory enters $\mathcal{A}^+$ on $(0, \tau)$ for some $\tau > 0$. -/
public noncomputable def crossingPos (A_pos : Matrix (Fin n) (Fin n) ℝ) :
    Set (Fin n → ℝ) :=
  { x ∈ lureSwitchingHyperplane |
    ∃ τ > 0, ∀ t ∈ Set.Ioo (0 : ℝ) τ, 0 < (NormedSpace.exp (t • A_pos) *ᵥ x) 0 }

private lemma hasDerivAt_exp_mulVec_coord_zero (A : Matrix (Fin n) (Fin n) ℝ)
    (x : Fin n → ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (NormedSpace.exp (s • A) *ᵥ x) 0)
      ((A *ᵥ (NormedSpace.exp (t • A) *ᵥ x)) 0) t := by
  have hfull := Matrix.hasDerivAt_exp_mulVec_add_phiOne A x 0 t
  have hsim : (fun u : ℝ ↦ NormedSpace.exp (u • A) *ᵥ x + (u • Matrix.phiOne (u • A)) *ᵥ 0) =
      (fun u : ℝ ↦ NormedSpace.exp (u • A) *ᵥ x) := by
    ext u
    simp
  rw [hsim] at hfull
  have hfull' :
      HasDerivAt (fun u : ℝ ↦ NormedSpace.exp (u • A) *ᵥ x)
        (A *ᵥ (NormedSpace.exp (t • A) *ᵥ x)) t := by
    simpa using hfull
  exact (hasDerivAt_pi.mp hfull') 0

private lemma hasDerivAt_exp_mulVec_coord_zero_at_zero (A : Matrix (Fin n) (Fin n) ℝ)
    (x : Fin n → ℝ) :
    HasDerivAt (fun s : ℝ ↦ (NormedSpace.exp (s • A) *ᵥ x) 0) ((A *ᵥ x) 0) 0 := by
  simpa using hasDerivAt_exp_mulVec_coord_zero A x 0

/-- First-order transversal crossing criterion into $\mathcal{A}^-$ (Eq. (16)):
if $x \in \Sigma$ and $e_1^\top A^- x < 0$, then $x \in \Sigma^-$. -/
public theorem transversal_crossingNeg_of_lt {A_neg : Matrix (Fin n) (Fin n) ℝ}
    {x : Fin n → ℝ} (hx : x ∈ lureSwitchingHyperplane) (hlt : (A_neg *ᵥ x) 0 < 0) :
    x ∈ crossingNeg A_neg := by
  refine ⟨hx, ?_⟩
  have hx0 : x 0 = 0 := hx
  have hderiv := hasDerivAt_exp_mulVec_coord_zero_at_zero A_neg x
  have hslope := hderiv.tendsto_slope_zero
  have hwithin : Filter.Tendsto (fun t : ℝ ↦ t⁻¹ * (NormedSpace.exp (t • A_neg) *ᵥ x) 0)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds ((A_neg *ᵥ x) 0)) := by
    have hle := hslope.mono_left (nhdsWithin_mono (0 : ℝ)
      fun _ (ht : _ ∈ Set.Ioi (0 : ℝ)) ↦ ne_of_gt ht)
    refine hle.congr fun t ↦ ?_
    simp [hx0, smul_eq_mul]
  have hev := hwithin.eventually (Iio_mem_nhds hlt)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  obtain ⟨τ, hτpos, hball⟩ := hev
  refine ⟨τ, hτpos, fun t ht ↦ ?_⟩
  have hdist : dist t 0 < τ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos ht.1]
    exact ht.2
  have hneg := hball hdist ht.1
  have htpos : 0 < t := ht.1
  nlinarith [mul_inv_cancel₀ (ne_of_gt htpos)]

/-- First-order transversal crossing criterion into $\mathcal{A}^+$ (Eq. (16)):
if $x \in \Sigma$ and $e_1^\top A^+ x > 0$, then $x \in \Sigma^+$. -/
public theorem transversal_crossingPos_of_gt {A_pos : Matrix (Fin n) (Fin n) ℝ}
    {x : Fin n → ℝ} (hx : x ∈ lureSwitchingHyperplane) (hgt : 0 < (A_pos *ᵥ x) 0) :
    x ∈ crossingPos A_pos := by
  refine ⟨hx, ?_⟩
  have hx0 : x 0 = 0 := hx
  have hderiv := hasDerivAt_exp_mulVec_coord_zero_at_zero A_pos x
  have hslope := hderiv.tendsto_slope_zero
  have hwithin : Filter.Tendsto (fun t : ℝ ↦ t⁻¹ * (NormedSpace.exp (t • A_pos) *ᵥ x) 0)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds ((A_pos *ᵥ x) 0)) := by
    have hle := hslope.mono_left (nhdsWithin_mono (0 : ℝ)
      fun _ (ht : _ ∈ Set.Ioi (0 : ℝ)) ↦ ne_of_gt ht)
    refine hle.congr fun t ↦ ?_
    simp [hx0, smul_eq_mul]
  have hev := hwithin.eventually (Ioi_mem_nhds hgt)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  obtain ⟨τ, hτpos, hball⟩ := hev
  refine ⟨τ, hτpos, fun t ht ↦ ?_⟩
  have hdist : dist t 0 < τ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos ht.1]
    exact ht.2
  have hpos := hball hdist ht.1
  have htpos : 0 < t := ht.1
  nlinarith [mul_inv_cancel₀ (ne_of_gt htpos)]

/-- Equivalence of first-order crossing conditions using either $A^-$ or $A^+$ on $\Sigma$
under continuity condition (Eq. (13)) (remark following Eq. (17)). -/
public theorem crossing_firstOrder_cond_iff {A_neg A_pos : Matrix (Fin n) (Fin n) ℝ}
    (hcont : homogContinuityCond A_neg A_pos) {x : Fin n → ℝ}
    (hx : x ∈ lureSwitchingHyperplane) :
    ((A_neg *ᵥ x) 0 < 0 ↔ (A_pos *ᵥ x) 0 < 0) ∧
      (0 < (A_neg *ᵥ x) 0 ↔ 0 < (A_pos *ᵥ x) 0) := by
  rw [no_sliding_normal_component hcont hx]
  exact ⟨Iff.rfl, Iff.rfl⟩

omit [NeZero n] in
private lemma exp_smul_comm_mulVec (A : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) (t : ℝ) :
    A *ᵥ (NormedSpace.exp (t • A) *ᵥ x) = NormedSpace.exp (t • A) *ᵥ (A *ᵥ x) := by
  have hcomm : Commute A (NormedSpace.exp (t • A)) :=
    (Commute.smul_right (Commute.refl A) t).exp_right
  rw [Matrix.mulVec_mulVec, hcomm.eq, ← Matrix.mulVec_mulVec]

/-- Higher-order Lie-derivative crossing criterion into $\mathcal{A}^-$ (Eq. (17)):
if $x \in \Sigma$, $(A^-)^m x \in \Sigma$ for all $1 \le m < k$, and
$e_1^\top (A^-)^k x < 0$, then $x \in \Sigma^-$. -/
public theorem higherOrder_crossingNeg_of_lt {A_neg : Matrix (Fin n) (Fin n) ℝ} :
    ∀ (k : ℕ) {x : Fin n → ℝ},
      (∀ m < k, ((A_neg ^ m) *ᵥ x) 0 = 0) →
      ((A_neg ^ k) *ᵥ x) 0 < 0 →
      ∃ τ > 0, ∀ t ∈ Set.Ioo (0 : ℝ) τ, (NormedSpace.exp (t • A_neg) *ᵥ x) 0 < 0
  | 0, x, _, hlt => by
    have hcont : Continuous fun t : ℝ ↦ (NormedSpace.exp (t • A_neg) *ᵥ x) 0 :=
      continuous_iff_continuousAt.mpr fun t ↦
        (hasDerivAt_exp_mulVec_coord_zero A_neg x t).continuousAt
    have h0 : (NormedSpace.exp ((0 : ℝ) • A_neg) *ᵥ x) 0 < 0 := by simpa using hlt
    have hev := hcont.continuousAt.eventually_lt_const h0
    rw [Metric.eventually_nhds_iff] at hev
    obtain ⟨τ, hτpos, hball⟩ := hev
    refine ⟨τ, hτpos, fun t ht ↦ hball ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_pos ht.1]
    exact ht.2
  | k + 1, x, hzero, hlt => by
    have hx0 : x 0 = 0 := by simpa using hzero 0 (Nat.zero_lt_succ k)
    have hzero' : ∀ m < k, ((A_neg ^ m) *ᵥ (A_neg *ᵥ x)) 0 = 0 := by
      intro m hm
      rw [Matrix.mulVec_mulVec, ← pow_succ]
      exact hzero (m + 1) (Nat.succ_lt_succ hm)
    have hlt' : ((A_neg ^ k) *ᵥ (A_neg *ᵥ x)) 0 < 0 := by
      rw [Matrix.mulVec_mulVec, ← pow_succ]
      exact hlt
    obtain ⟨τ, hτpos, hneg⟩ := higherOrder_crossingNeg_of_lt k hzero' hlt'
    refine ⟨τ, hτpos, fun t ht ↦ ?_⟩
    let f : ℝ → ℝ := fun s ↦ (NormedSpace.exp (s • A_neg) *ᵥ x) 0
    have hf_deriv : ∀ s ∈ Set.Icc (0 : ℝ) t,
        HasDerivAt f ((NormedSpace.exp (s • A_neg) *ᵥ (A_neg *ᵥ x)) 0) s := by
      intro s _
      rw [← exp_smul_comm_mulVec]
      exact hasDerivAt_exp_mulVec_coord_zero A_neg x s
    have hf_cont : ContinuousOn f (Set.Icc (0 : ℝ) t) :=
      fun s hs ↦ (hf_deriv s hs).continuousAt.continuousWithinAt
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f _ ht.1 hf_cont
      (fun s hs ↦ hf_deriv s (Set.Ioo_subset_Icc_self hs))
    have hc_mem : c ∈ Set.Ioo (0 : ℝ) τ := ⟨hc.1, lt_trans hc.2 ht.2⟩
    have hc_neg := hneg c hc_mem
    have hf0 : f 0 = 0 := by simp [f, hx0]
    rw [hf0, sub_zero, sub_zero] at hslope
    have htpos : 0 < t := ht.1
    have hft : f t < 0 := by
      have hdiv : f t / t < 0 := hslope ▸ hc_neg
      exact (div_neg_iff.mp hdiv).resolve_left (fun h ↦ by linarith) |>.1
    exact hft

end CrossingSets

section PiecewiseFlowAndPoincare

variable {n : ℕ} [NeZero n]

/-- Closed-form piecewise matrix-exponential trajectory across switching instant $t_1$
(Eq. (18)). -/
public noncomputable def piecewiseHomogTrajectory
    (A_neg A_pos : Matrix (Fin n) (Fin n) ℝ)
    (x₀ : Fin n → ℝ) (t₀ t₁ t : ℝ) : Fin n → ℝ :=
  if t ≤ t₁ then
    NormedSpace.exp ((t - t₀) • A_neg) *ᵥ x₀
  else
    NormedSpace.exp ((t - t₁) • A_pos) *ᵥ (NormedSpace.exp ((t₁ - t₀) • A_neg) *ᵥ x₀)

omit [NeZero n] in
/-- Initial condition $x(t_0) = x_0$ when $t_0 \le t_1$ (Eq. (18)). -/
public theorem piecewiseHomogTrajectory_at_t₀
    (A_neg A_pos : Matrix (Fin n) (Fin n) ℝ)
    (x₀ : Fin n → ℝ) {t₀ t₁ : ℝ} (ht : t₀ ≤ t₁) :
    piecewiseHomogTrajectory A_neg A_pos x₀ t₀ t₁ t₀ = x₀ := by
  simp [piecewiseHomogTrajectory, ht]

omit [NeZero n] in
/-- Continuity at the switching instant $t_1$ (Eq. (18)). -/
public theorem piecewiseHomogTrajectory_at_t₁
    (A_neg A_pos : Matrix (Fin n) (Fin n) ℝ)
    (x₀ : Fin n → ℝ) (t₀ t₁ : ℝ) :
    piecewiseHomogTrajectory A_neg A_pos x₀ t₀ t₁ t₁ =
      NormedSpace.exp ((t₁ - t₀) • A_neg) *ᵥ x₀ := by
  simp [piecewiseHomogTrajectory]

/-- First return time $t^-(\xi)$ in the $\ominus$ subsystem (Eq. (20)). -/
public noncomputable def firstReturnTimeNeg (A_neg : Matrix (Fin n) (Fin n) ℝ)
    (ξ : Fin n → ℝ) : ℝ :=
  Dynamics.firstReturnTime' A_neg ξ

/-- First return time $t^+(\eta)$ in the $\oplus$ subsystem (Eq. (20)). -/
public noncomputable def firstReturnTimePos (A_pos : Matrix (Fin n) (Fin n) ℝ)
    (η : Fin n → ℝ) : ℝ :=
  Dynamics.firstReturnTime' A_pos η

/-- Poincaré half-map $\mathcal{P}^-(\xi) = \exp(t^-(\xi) A^-)\xi$ (Eq. (19)). -/
public noncomputable def poincareHalfNeg (A_neg : Matrix (Fin n) (Fin n) ℝ)
    (ξ : Fin n → ℝ) : Fin n → ℝ :=
  Dynamics.pwlHalfMap A_neg ξ

/-- Poincaré half-map $\mathcal{P}^+(\eta) = \exp(t^+(\eta) A^+)\eta$ (Eq. (19)). -/
public noncomputable def poincareHalfPos (A_pos : Matrix (Fin n) (Fin n) ℝ)
    (η : Fin n → ℝ) : Fin n → ℝ :=
  Dynamics.pwlHalfMap A_pos η

/-- Full Poincaré return map $\mathcal{P}(\xi) = \mathcal{P}^+(\mathcal{P}^-(\xi))$
(Eq. (19)). -/
public noncomputable def poincareMap (A_neg A_pos : Matrix (Fin n) (Fin n) ℝ)
    (ξ : Fin n → ℝ) : Fin n → ℝ :=
  Dynamics.pwlPoincareMap' A_neg A_pos ξ

/-- Explicit matrix-exponential expansion of the full Poincaré map (Eq. (19)):
$\mathcal{P}(\xi) = \exp(t^+(\mathcal{P}^-(\xi)) A^+) \exp(t^-(\xi) A^-) \xi$. -/
public theorem poincareMap_eq_exp_mulVec (A_neg A_pos : Matrix (Fin n) (Fin n) ℝ)
    (ξ : Fin n → ℝ) :
    poincareMap A_neg A_pos ξ =
      (NormedSpace.exp (firstReturnTimePos A_pos (poincareHalfNeg A_neg ξ) • A_pos) *
        NormedSpace.exp (firstReturnTimeNeg A_neg ξ • A_neg)) *ᵥ ξ := by
  simp [poincareMap, Dynamics.pwlPoincareMap_def', poincareHalfNeg,
    Dynamics.pwlHalfMap_def, firstReturnTimePos, firstReturnTimeNeg, Matrix.mulVec_mulVec]

/-- Degree-$0$ positive homogeneity of first return times $t^\pm$ (Eq. (21)). -/
public theorem firstReturnTimes_smul (A_neg A_pos : Matrix (Fin n) (Fin n) ℝ)
    (ξ η : Fin n → ℝ) {β : ℝ} (hβ : 0 < β) :
    firstReturnTimeNeg A_neg (β • ξ) = firstReturnTimeNeg A_neg ξ ∧
      firstReturnTimePos A_pos (β • η) = firstReturnTimePos A_pos η :=
  ⟨Dynamics.firstReturnTime_smul A_neg ξ hβ, Dynamics.firstReturnTime_smul A_pos η hβ⟩

/-- Degree-$1$ positive homogeneity of $\mathcal{P}^-$, $\mathcal{P}^+$, and $\mathcal{P}$
(Eq. (21)). -/
public theorem poincareMaps_smul (A_neg A_pos : Matrix (Fin n) (Fin n) ℝ)
    (ξ η : Fin n → ℝ) {β : ℝ} (hβ : 0 < β) :
    poincareHalfNeg A_neg (β • ξ) = β • poincareHalfNeg A_neg ξ ∧
      poincareHalfPos A_pos (β • η) = β • poincareHalfPos A_pos η ∧
      poincareMap A_neg A_pos (β • ξ) = β • poincareMap A_neg A_pos ξ :=
  ⟨Dynamics.pwlHalfMap_smul A_neg ξ hβ, Dynamics.pwlHalfMap_smul A_pos η hβ,
    Dynamics.pwlPoincareMap_smul' A_neg A_pos ξ hβ⟩

end PiecewiseFlowAndPoincare

section InvariantCones

variable {n : ℕ} [NeZero n]

/-- Invariant cone generator condition (Eq. (22)): a point $\xi \in \Sigma$ and multiplier
$\mu > 0$ solving the nonlinear eigenvalue problem $\mathcal{P}(\xi) = \mu \xi$. -/
public def IsInvariantConeGenerator (A_neg A_pos : Matrix (Fin n) (Fin n) ℝ)
    (ξ : Fin n → ℝ) (μ : ℝ) : Prop :=
  ξ 0 = 0 ∧ 0 < μ ∧ poincareMap A_neg A_pos ξ = μ • ξ

/-- Ray invariance: every positive scalar multiple $\beta \xi$ ($\beta > 0$) of an invariant cone
generator $\xi$ lies on $\Sigma$ and satisfies $\mathcal{P}(\beta \xi) = \mu (\beta \xi)$
(Eq. (22)). -/
public theorem invariantCone_ray_invariant {A_neg A_pos : Matrix (Fin n) (Fin n) ℝ}
    {ξ : Fin n → ℝ} {μ : ℝ} (hcone : IsInvariantConeGenerator A_neg A_pos ξ μ)
    {β : ℝ} (hβ : 0 < β) :
    (β • ξ) 0 = 0 ∧ poincareMap A_neg A_pos (β • ξ) = μ • (β • ξ) := by
  refine ⟨by simp [hcone.1], ?_⟩
  rw [poincareMap, Dynamics.pwlPoincareMap_smul' A_neg A_pos ξ hβ, ← poincareMap,
    hcone.2.2, smul_comm]

/-- Recursive Poincaré iterates along an invariant cone (Eq. (23)):
$\mathcal{P}^{[k]}(\xi_0) = \mu^k \xi_0$ and $\mathcal{P}^{[k]}(\beta \xi_0) = (\mu^k \beta)\xi_0$
for all $k \in \mathbb{N}$ and $\beta > 0$. -/
public theorem invariantCone_recursive_iterates {A_neg A_pos : Matrix (Fin n) (Fin n) ℝ}
    {ξ₀ : Fin n → ℝ} {μ : ℝ} (hcone : IsInvariantConeGenerator A_neg A_pos ξ₀ μ) (k : ℕ) :
    (poincareMap A_neg A_pos)^[k] ξ₀ = (μ ^ k) • ξ₀ ∧
      ∀ {β : ℝ}, 0 < β → (poincareMap A_neg A_pos)^[k] (β • ξ₀) = (μ ^ k * β) • ξ₀ := by
  refine ⟨?_, fun hβ ↦ Dynamics.iterate_pwlPoincareMap_smul_of_eigenray hcone.2.1 hcone.2.2 hβ k⟩
  have h1 := Dynamics.iterate_pwlPoincareMap_smul_of_eigenray hcone.2.1 hcone.2.2 zero_lt_one k
  change (Dynamics.pwlPoincareMap' A_neg A_pos)^[k] ξ₀ = (μ ^ k) • ξ₀
  simpa using h1

/-- Periodic orbit foliation for $\mu = 1$: when $\mu = 1$, every point $\beta \xi_0$ ($\beta > 0$)
on the invariant half-line generates a fixed point $\mathcal{P}^{[k]}(\beta \xi_0) = \beta \xi_0$
for all $k \in \mathbb{N}$ (Section 3, Eq. (23)). -/
public theorem invariantCone_periodic_foliation {A_neg A_pos : Matrix (Fin n) (Fin n) ℝ}
    {ξ₀ : Fin n → ℝ} (hcone : IsInvariantConeGenerator A_neg A_pos ξ₀ 1)
    {β : ℝ} (hβ : 0 < β) (k : ℕ) :
    (poincareMap A_neg A_pos)^[k] (β • ξ₀) = β • ξ₀ := by
  have h := (invariantCone_recursive_iterates hcone k).2 hβ
  simpa using h

/-- Ray derivative identity (Eq. (24)): differentiating $\beta \mapsto \mathcal{P}(\beta \xi)$ at
any $\beta > 0$ yields $\mathcal{P}(\xi)$. -/
public theorem hasDerivAt_poincareMap_ray (A_neg A_pos : Matrix (Fin n) (Fin n) ℝ)
    (ξ : Fin n → ℝ) {β : ℝ} (hβ : 0 < β) :
    HasDerivAt (fun s : ℝ ↦ poincareMap A_neg A_pos (s • ξ)) (poincareMap A_neg A_pos ξ) β := by
  have hlin : HasDerivAt (fun s : ℝ ↦ s • poincareMap A_neg A_pos ξ)
      (poincareMap A_neg A_pos ξ) β := by
    simpa using (hasDerivAt_id β).smul_const (poincareMap A_neg A_pos ξ)
  refine hlin.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hβ] with s hs
  exact Dynamics.pwlPoincareMap_smul' A_neg A_pos ξ hs

/-- Jacobian eigenvector theorem (Eq. (25)): if $\mathcal{P}$ is Fréchet differentiable at an
invariant cone generator $\bar{\xi}$ with multiplier $\mu$, then $\bar{\xi}$ is an eigenvector of
the Jacobian $D\mathcal{P}(\bar{\xi})$ with eigenvalue $\mu$:
$D\mathcal{P}(\bar{\xi})\bar{\xi} = \mathcal{P}(\bar{\xi}) = \mu \bar{\xi}$. -/
public theorem fderiv_poincareMap_apply_self {A_neg A_pos : Matrix (Fin n) (Fin n) ℝ}
    {ξbar : Fin n → ℝ} {μ : ℝ} (hcone : IsInvariantConeGenerator A_neg A_pos ξbar μ)
    (hdiff : DifferentiableAt ℝ (poincareMap A_neg A_pos) ξbar) :
    fderiv ℝ (poincareMap A_neg A_pos) ξbar ξbar = poincareMap A_neg A_pos ξbar ∧
      fderiv ℝ (poincareMap A_neg A_pos) ξbar ξbar = μ • ξbar := by
  have hray : HasDerivAt (fun s : ℝ ↦ s • ξbar) ξbar 1 := by
    simpa using (hasDerivAt_id (1 : ℝ)).smul_const ξbar
  have hdiff' : HasFDerivAt (poincareMap A_neg A_pos)
      (fderiv ℝ (poincareMap A_neg A_pos) ((1 : ℝ) • ξbar)) ((1 : ℝ) • ξbar) := by
    simpa using hdiff.hasFDerivAt
  have hcomp' := (hdiff'.comp (1 : ℝ) hray.hasFDerivAt).hasDerivAt
  change HasDerivAt (fun s : ℝ ↦ poincareMap A_neg A_pos (s • ξbar)) _ 1 at hcomp'
  have hcomp : HasDerivAt (fun s : ℝ ↦ poincareMap A_neg A_pos (s • ξbar))
      (fderiv ℝ (poincareMap A_neg A_pos) ((1 : ℝ) • ξbar) ξbar) 1 := by
    simpa using hcomp'
  simp only [one_smul] at hcomp
  have huniq : fderiv ℝ (poincareMap A_neg A_pos) ξbar ξbar = poincareMap A_neg A_pos ξbar :=
    hcomp.unique (hasDerivAt_poincareMap_ray A_neg A_pos ξbar zero_lt_one)
  exact ⟨huniq, huniq.trans hcone.2.2⟩

/-- Residual of the $(n+3)$-dimensional nonlinear algebraic system defining an invariant cone
of a homogeneous `2CPL_n` system (Eq. (26)). -/
public noncomputable def homogConeNonlinearResidual
    (A_neg A_pos : Matrix (Fin n) (Fin n) ℝ)
    (ξ : Fin n → ℝ) (t_neg t_pos μ : ℝ) :
    (Fin n → ℝ) × ℝ × ℝ × ℝ :=
  ((NormedSpace.exp (t_pos • A_pos) * NormedSpace.exp (t_neg • A_neg)) *ᵥ ξ - μ • ξ,
   (NormedSpace.exp (t_neg • A_neg) *ᵥ ξ) 0,
   ξ 0,
   dotProduct ξ ξ - 1)

/-- Characterization of zeros of the $(n+3)$-dimensional invariant cone system (Eq. (26)). -/
public theorem homogConeNonlinearResidual_eq_zero_iff
    {A_neg A_pos : Matrix (Fin n) (Fin n) ℝ}
    {ξ : Fin n → ℝ} {t_neg t_pos μ : ℝ} :
    homogConeNonlinearResidual A_neg A_pos ξ t_neg t_pos μ = 0 ↔
      (NormedSpace.exp (t_pos • A_pos) * NormedSpace.exp (t_neg • A_neg)) *ᵥ ξ = μ • ξ ∧
      (NormedSpace.exp (t_neg • A_neg) *ᵥ ξ) 0 = 0 ∧
      ξ 0 = 0 ∧
      dotProduct ξ ξ = 1 := by
  simp only [homogConeNonlinearResidual, Prod.mk_eq_zero, sub_eq_zero]

end InvariantCones

end Papers.arxiv_2407_16096
