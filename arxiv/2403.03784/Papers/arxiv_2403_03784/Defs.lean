/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuqing Wang, Yuan Zhou, "A quantitative
   second order Sobolev regularity for (inhmogeneous) normalized $p(\cdot)$-Laplace equations",
   arXiv:2403.03784v1, https://arxiv.org/abs/2403.03784. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.PDE.NormalizedPLaplace.BallGehring
public import PaperLib.Analysis.PDE.NormalizedPLaplace.HessianAlgebra
public import PaperLib.Analysis.PDE.NormalizedPLaplace.Sigma2IBP
public import PaperLib.Analysis.PDE.NormalizedPLaplace.Viscosity
public import TauCeti.Analysis.Sobolev.W1p.Basic

import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Domain Setup and Section 2 Preliminaries for Normalized $p(\cdot)$-Laplace Equations

Paper-level domain and variable-exponent predicates (`IsDomain`, `IsSubdomain`,
`LocallyLipschitzExponent`, `pMinus`, `pPlus`, `conjugateVec2`) matching Section 1 of Wang–Zhou
(`arXiv:2403.03784v1`), together with all definitions and preliminary lemmas of Section 2:

* **Definition 2.1** (`def2_1_viscositySupersolution_iff`, `def2_1_viscositySubsolution_iff`,
  `def2_1_viscositySolution_iff`, and the formalization-notes witness
  `def2_1_unnegated_subsolution_counterexample` for `README.md#formalization-notes`).
* **Lemma 2.1** (`lem2_1_fundamental_eq_dim2`, `lem2_1_fundamental_ineq_dim_ge3`): fundamental
  Hessian–gradient algebraic identity ($n = 2$) and inequality ($n \ge 3$).
* **Lemma 2.2** (`lem2_2_sigma2_powerGradient_id`): structural $\sigma_2$ identity for
  $(\|\nabla v\|^2 + \varepsilon)^{\beta/2} \nabla v$.
* **Lemma 2.3** (`lem2_3_sigma2_ibp_smooth`): smooth integration-by-parts identity for $\sigma_2$.
* **Lemma 2.4** (`lem2_4_sigma2_ibp_weak`): $W^{1,2}$ integration-by-parts identity for $\sigma_2$.
* **Lemma 2.5** (`lem2_5_gehring_ball`): concentric-ball Gehring reverse-Hölder lemma.

## Source correspondence

* Section 1 (`\label{loclip}`, `main.tex` L289–403) and Section 2 (`\label{def2-1}`,
  `\label{lem2.1}`, `\label{lem2.2}`, `\label{lem2.3}`, `\label{id2.4-1}`, `\label{lem4}`,
  `main.tex` L717–934) of `arXiv:2403.03784v1`.

## Formalization notes

* Definition 2.1 (`main.tex` L743) states that $u$ is a viscosity subsolution to
  $-\Delta^N_{p(\cdot)} u = f$ if $-u$ is a viscosity supersolution, omitting the negation $-f$ on
  the right-hand side; see `def2_1_unnegated_subsolution_counterexample` and
  `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2403_03784

open Filter InnerProductSpace MeasureTheory Metric NormalizedPLaplace PaperLib
  PaperLib.Curvilinear PaperLib.NormalizedPLaplace Set TauCeti TauCeti.PDE
open scoped ContDiff ENNReal Gradient Laplacian Matrix.Norms.Frobenius NNReal
  RealInnerProductSpace Topology

noncomputable section

section DomainAndExponent

/-- A domain $\Omega \subseteq \mathbb{R}^n$: open, nonempty, and connected. -/
def IsDomain {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  IsOpen Ω ∧ IsConnected Ω

/-- Equivalence unfolding `IsDomain`. -/
@[simp, grind =]
theorem isDomain_iff {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))} :
    IsDomain Ω ↔ IsOpen Ω ∧ IsConnected Ω := by
  rw [IsDomain]

theorem IsDomain.isOpen {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsDomain Ω) :
    IsOpen Ω :=
  hΩ.1

theorem IsDomain.nonempty {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsDomain Ω) :
    Ω.Nonempty :=
  hΩ.2.nonempty

/-- A subdomain $U \Subset \Omega$: a bounded domain whose closure lies in $\Omega$. -/
def IsSubdomain {n : ℕ} (U Ω : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  IsOpen U ∧ IsConnected U ∧ Bornology.IsBounded U ∧ closure U ⊆ Ω

/-- Equivalence unfolding `IsSubdomain`. -/
@[simp, grind =]
theorem isSubdomain_iff {n : ℕ} {U Ω : Set (EuclideanSpace ℝ (Fin n))} :
    IsSubdomain U Ω ↔ IsOpen U ∧ IsConnected U ∧ Bornology.IsBounded U ∧ closure U ⊆ Ω := by
  rw [IsSubdomain]

theorem IsSubdomain.isDomain {n : ℕ} {U Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hU : IsSubdomain U Ω) : IsDomain U :=
  ⟨hU.1, hU.2.1⟩

theorem IsSubdomain.isOpen {n : ℕ} {U Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hU : IsSubdomain U Ω) : IsOpen U :=
  hU.1

theorem IsSubdomain.nonempty {n : ℕ} {U Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hU : IsSubdomain U Ω) : U.Nonempty :=
  hU.2.1.nonempty

theorem IsSubdomain.isBounded {n : ℕ} {U Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hU : IsSubdomain U Ω) : Bornology.IsBounded U :=
  hU.2.2.1

theorem IsSubdomain.isCompact_closure {n : ℕ} {U Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hU : IsSubdomain U Ω) : IsCompact (closure U) :=
  hU.2.2.1.isCompact_closure

theorem IsSubdomain.subset {n : ℕ} {U Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hU : IsSubdomain U Ω) : U ⊆ Ω :=
  subset_closure.trans hU.2.2.2

/-- Local Lipschitz exponent $p \in C^{0,1}(\Omega; (1, \infty))$: strictly above $1$ everywhere
on $\Omega$ and Lipschitz on every subdomain $U \Subset \Omega$. -/
def LocallyLipschitzExponent {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (p : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  (∀ x ∈ Ω, 1 < p x) ∧ ∀ U, IsSubdomain U Ω → ∃ L : ℝ≥0, LipschitzOnWith L p U

/-- Equivalence unfolding `LocallyLipschitzExponent`. -/
@[simp, grind =]
theorem locallyLipschitzExponent_iff {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {p : EuclideanSpace ℝ (Fin n) → ℝ} :
    LocallyLipschitzExponent Ω p ↔
      (∀ x ∈ Ω, 1 < p x) ∧ ∀ U, IsSubdomain U Ω → ∃ L : ℝ≥0, LipschitzOnWith L p U := by
  rw [LocallyLipschitzExponent]

/-- Infimum $p_-^E = \inf_{x \in E} p(x)$ of the variable exponent on $E \subseteq \mathbb{R}^n$. -/
def pMinus {n : ℕ} (p : EuclideanSpace ℝ (Fin n) → ℝ)
    (E : Set (EuclideanSpace ℝ (Fin n))) : ℝ :=
  sInf (p '' E)

/-- Definitional unfolding of `pMinus`. -/
theorem pMinus_def {n : ℕ} (p : EuclideanSpace ℝ (Fin n) → ℝ)
    (E : Set (EuclideanSpace ℝ (Fin n))) :
    pMinus p E = sInf (p '' E) := by
  rw [pMinus]

/-- Supremum $p_+^E = \sup_{x \in E} p(x)$ of the variable exponent on $E \subseteq \mathbb{R}^n$.
-/
def pPlus {n : ℕ} (p : EuclideanSpace ℝ (Fin n) → ℝ)
    (E : Set (EuclideanSpace ℝ (Fin n))) : ℝ :=
  sSup (p '' E)

/-- Definitional unfolding of `pPlus`. -/
theorem pPlus_def {n : ℕ} (p : EuclideanSpace ℝ (Fin n) → ℝ)
    (E : Set (EuclideanSpace ℝ (Fin n))) :
    pPlus p E = sSup (p '' E) := by
  rw [pPlus]

theorem isSubdomain_ball_of_closedBall_subset {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (z : EuclideanSpace ℝ (Fin n)) {R : ℝ} (hR : 0 < R)
    (hBR : closedBall z R ⊆ Ω) :
    IsSubdomain (ball z R) Ω := by
  refine ⟨isOpen_ball, (convex_ball z R).isConnected (nonempty_ball.mpr hR),
    isBounded_ball, ?_⟩
  exact closure_ball_subset_closedBall.trans hBR

theorem LocallyLipschitzExponent.continuousOn {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsOpen Ω) {p : EuclideanSpace ℝ (Fin n) → ℝ}
    (hp : LocallyLipschitzExponent Ω p) :
    ContinuousOn p Ω := by
  intro x hx
  obtain ⟨r, hr, hrΩ⟩ := Metric.isOpen_iff.mp hΩ x hx
  have hsub : IsSubdomain (ball x (r / 2)) Ω :=
    isSubdomain_ball_of_closedBall_subset x (half_pos hr)
      (closedBall_subset_ball (half_lt_self hr) |>.trans hrΩ)
  obtain ⟨L, hLip⟩ := hp.2 (ball x (r / 2)) hsub
  exact (hLip.continuousOn.continuousAt
    (isOpen_ball.mem_nhds (mem_ball_self (half_pos hr)))).continuousWithinAt

theorem one_lt_sInf_image_subdomain {n : ℕ} {Ω U : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsOpen Ω) (hU : IsSubdomain U Ω) {p : EuclideanSpace ℝ (Fin n) → ℝ}
    (hp : LocallyLipschitzExponent Ω p) :
    1 < sInf (p '' U) := by
  have hp_cont : ContinuousOn p (closure U) := (hp.continuousOn hΩ).mono hU.2.2.2
  obtain ⟨x₀, hx₀_cl, hx₀_min⟩ :=
    hU.isCompact_closure.exists_isMinOn (hU.nonempty.mono subset_closure) hp_cont
  have hx₀_lt : 1 < p x₀ := hp.1 x₀ (hU.2.2.2 hx₀_cl)
  have hle : p x₀ ≤ sInf (p '' U) := by
    refine le_csInf (hU.nonempty.image p) ?_
    rintro _ ⟨x, hx, rfl⟩
    exact hx₀_min (subset_closure hx)
  exact hx₀_lt.trans_le hle

theorem sInf_image_le_sSup_image_subdomain {n : ℕ} {Ω U : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsOpen Ω) (hU : IsSubdomain U Ω) {p : EuclideanSpace ℝ (Fin n) → ℝ}
    (hp : LocallyLipschitzExponent Ω p) :
    sInf (p '' U) ≤ sSup (p '' U) := by
  have hp_cont : ContinuousOn p (closure U) := (hp.continuousOn hΩ).mono hU.2.2.2
  have hbdd_below : BddBelow (p '' U) :=
    (hU.isCompact_closure.image_of_continuousOn hp_cont).bddBelow.mono
      (Set.image_mono subset_closure)
  have hbdd_above : BddAbove (p '' U) :=
    (hU.isCompact_closure.image_of_continuousOn hp_cont).bddAbove.mono
      (Set.image_mono subset_closure)
  obtain ⟨x, hx⟩ := hU.nonempty
  exact (csInf_le hbdd_below ⟨x, hx, rfl⟩).trans (le_csSup hbdd_above ⟨x, hx, rfl⟩)

theorem mem_Icc_sInf_sSup_subdomain {n : ℕ} {Ω U : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsOpen Ω) (hU : IsSubdomain U Ω) {p : EuclideanSpace ℝ (Fin n) → ℝ}
    (hp : LocallyLipschitzExponent Ω p) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ U) :
    sInf (p '' U) ≤ p x ∧ p x ≤ sSup (p '' U) := by
  have hp_cont : ContinuousOn p (closure U) := (hp.continuousOn hΩ).mono hU.2.2.2
  have hbdd_below : BddBelow (p '' U) :=
    (hU.isCompact_closure.image_of_continuousOn hp_cont).bddBelow.mono
      (Set.image_mono subset_closure)
  have hbdd_above : BddAbove (p '' U) :=
    (hU.isCompact_closure.image_of_continuousOn hp_cont).bddAbove.mono
      (Set.image_mono subset_closure)
  exact ⟨csInf_le hbdd_below ⟨x, hx, rfl⟩, le_csSup hbdd_above ⟨x, hx, rfl⟩⟩

theorem one_lt_pMinus_subdomain {n : ℕ} {Ω U : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsOpen Ω) (hU : IsSubdomain U Ω) {p : EuclideanSpace ℝ (Fin n) → ℝ}
    (hp : LocallyLipschitzExponent Ω p) :
    1 < pMinus p U := by
  rw [pMinus_def]
  exact one_lt_sInf_image_subdomain hΩ hU hp

theorem pMinus_le_pPlus_subdomain {n : ℕ} {Ω U : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsOpen Ω) (hU : IsSubdomain U Ω) {p : EuclideanSpace ℝ (Fin n) → ℝ}
    (hp : LocallyLipschitzExponent Ω p) :
    pMinus p U ≤ pPlus p U := by
  rw [pMinus_def, pPlus_def]
  exact sInf_image_le_sSup_image_subdomain hΩ hU hp

theorem mem_Icc_pMinus_pPlus_subdomain {n : ℕ} {Ω U : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsOpen Ω) (hU : IsSubdomain U Ω) {p : EuclideanSpace ℝ (Fin n) → ℝ}
    (hp : LocallyLipschitzExponent Ω p) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ U) :
    pMinus p U ≤ p x ∧ p x ≤ pPlus p U := by
  rw [pMinus_def, pPlus_def]
  exact mem_Icc_sInf_sSup_subdomain hΩ hU hp hx

/-- For $n \ge 3$, any subdomain $U \Subset \Omega_n^\ast$ is also a subdomain of $\Omega$ and
satisfies $\beta_\star(n, p_+^U) < 0$. -/
theorem betaStar_pPlus_lt_zero_of_isSubdomain_subcritical {n : ℕ} (hn : 3 ≤ n)
    {Ω U : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    {p : EuclideanSpace ℝ (Fin n) → ℝ} (hp : LocallyLipschitzExponent Ω p)
    (hU : IsSubdomain U (subcriticalNormalizedSet n Ω p)) :
    IsSubdomain U Ω ∧ betaStar n (pPlus p U) < 0 := by
  refine ⟨⟨hU.1, hU.2.1, hU.2.2.1, hU.2.2.2.trans (subcriticalNormalizedSet_subset n Ω p)⟩, ?_⟩
  rw [pPlus_def]
  exact betaStar_sSup_lt_zero_of_closure_subset hn (hp.continuousOn hΩ) hU.nonempty
    hU.isCompact_closure hU.2.2.2

/-- Planar reflection $(q_0, q_1) \mapsto (q_0, -q_1)$ on `EuclideanSpace ℝ (Fin 2)` used to
define the planar conjugate-gradient vector field. -/
def conjugateVec2 (q : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![q 0, -q 1]

/-- First coordinate of `conjugateVec2`. -/
@[simp, grind =]
theorem conjugateVec2_apply_zero (q : EuclideanSpace ℝ (Fin 2)) :
    conjugateVec2 q 0 = q 0 := by
  simp [conjugateVec2]

/-- Second coordinate of `conjugateVec2`. -/
@[simp, grind =]
theorem conjugateVec2_apply_one (q : EuclideanSpace ℝ (Fin 2)) :
    conjugateVec2 q 1 = -q 1 := by
  simp [conjugateVec2]

/-- `conjugateVec2` is an isometry of `EuclideanSpace ℝ (Fin 2)`. -/
@[simp]
theorem norm_conjugateVec2 (q : EuclideanSpace ℝ (Fin 2)) :
    ‖conjugateVec2 q‖ = ‖q‖ := by
  have hsq : ‖conjugateVec2 q‖ ^ 2 = ‖q‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
    simp
  exact nonneg_le_nonneg_of_sq_le_sq (norm_nonneg _) (by linarith) |>.antisymm
    (nonneg_le_nonneg_of_sq_le_sq (norm_nonneg _) (by linarith))

end DomainAndExponent

section Definition2_1

/-- Characterization of viscosity supersolutions to $-\Delta^N_{p(\cdot)} u = f$ on an open set
$\Omega \subseteq \mathbb{R}^n$ via lower semicontinuity and the piecewise eigenvalue /
normalized-$p(x_0)$-Laplace inequalities at local minima of $u - \varphi$ for
$\varphi \in C^2(\Omega)$. -/
theorem def2_1_viscositySupersolution_iff {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    {p f u : EuclideanSpace ℝ (Fin n) → ℝ} :
    IsNormalizedPLaplaceViscositySupersolution Ω p f u ↔
      LowerSemicontinuousOn u Ω ∧
        ∀ x₀ ∈ Ω, ∀ φ : EuclideanSpace ℝ (Fin n) → ℝ, ContDiffOn ℝ 2 φ Ω →
          IsLocalMin (fun x ↦ u x - φ x) x₀ →
            (∇ φ x₀ ≠ 0 →
              f x₀ ≤ -(Δ φ x₀) - (p x₀ - 2) * (infinityLaplacian φ x₀ / ‖∇ φ x₀‖ ^ 2)) ∧
            (∇ φ x₀ = 0 → 2 ≤ p x₀ →
              f x₀ ≤ -(Δ φ x₀) - (p x₀ - 2) * symmMinEigenvalue (TauCeti.hessianOperator φ x₀)) ∧
            (∇ φ x₀ = 0 → p x₀ < 2 →
              f x₀ ≤ -(Δ φ x₀) -
                (p x₀ - 2) * symmMaxEigenvalue (TauCeti.hessianOperator φ x₀)) := by
  rw [isNormalizedPLaplaceViscositySupersolution_iff_isLocalMin hΩ]
  refine and_congr_right fun _ ↦ forall₂_congr fun x₀ hx₀ ↦ forall₂_congr fun φ hφ ↦
    imp_congr_right fun _ ↦ ?_
  have hφ_at : ContDiffAt ℝ 2 φ x₀ := hφ.contDiffAt (hΩ.mem_nhds hx₀)
  have htr : LinearMap.trace ℝ (EuclideanSpace ℝ (Fin n))
      (TauCeti.hessianOperator φ x₀).toLinearMap = Δ φ x₀ := by
    rw [← trace_hessianMatrix_eq_trace_hessianOperator hφ_at,
      trace_hessianMatrix_eq_laplacian hφ_at]
  by_cases hq : ∇ φ x₀ = 0
  · rw [hq]
    rcases le_or_gt 2 (p x₀) with hp2 | hp2
    · rw [negNormalizedPLaplaceUpper_zero_of_two_le hp2, htr]
      exact ⟨fun h ↦ ⟨fun hne ↦ (hne rfl).elim, fun _ _ ↦ h,
        fun _ hlt ↦ (not_lt_of_ge hp2 hlt).elim⟩, fun h ↦ h.2.1 rfl hp2⟩
    · rw [negNormalizedPLaplaceUpper_zero_of_lt_two hp2, htr]
      exact ⟨fun h ↦ ⟨fun hne ↦ (hne rfl).elim, fun _ hge ↦ (not_le_of_gt hp2 hge).elim,
        fun _ _ ↦ h⟩, fun h ↦ h.2.2 rfl hp2⟩
  · rw [negNormalizedPLaplaceUpper_of_ne_zero _ hq, regNormalizedPLaplaceOp_def, add_zero, htr,
      ← infinityLaplacian_def]
    exact ⟨fun h ↦ ⟨fun _ ↦ h, fun hz _ ↦ (hq hz).elim, fun hz _ ↦ (hq hz).elim⟩,
      fun h ↦ h.1 hq⟩

/-- Characterization of viscosity subsolutions to $-\Delta^N_{p(\cdot)} u = f$ on an open set
$\Omega \subseteq \mathbb{R}^n$: $u$ is a viscosity subsolution if and only if $u$ is upper
semicontinuous on $\Omega$ and $-u$ is a viscosity supersolution to
$-\Delta^N_{p(\cdot)} (-u) = -f$, equivalently via the dual local-maximum inequalities. -/
theorem def2_1_viscositySubsolution_iff {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    {p f u : EuclideanSpace ℝ (Fin n) → ℝ} :
    (IsNormalizedPLaplaceViscositySubsolution Ω p f u ↔
      UpperSemicontinuousOn u Ω ∧
        IsNormalizedPLaplaceViscositySupersolution Ω p (-f) (-u)) ∧
    (IsNormalizedPLaplaceViscositySubsolution Ω p f u ↔
      UpperSemicontinuousOn u Ω ∧
        ∀ x₀ ∈ Ω, ∀ φ : EuclideanSpace ℝ (Fin n) → ℝ, ContDiffOn ℝ 2 φ Ω →
          IsLocalMax (fun x ↦ u x - φ x) x₀ →
            (∇ φ x₀ ≠ 0 →
              -(Δ φ x₀) - (p x₀ - 2) * (infinityLaplacian φ x₀ / ‖∇ φ x₀‖ ^ 2) ≤ f x₀) ∧
            (∇ φ x₀ = 0 → 2 ≤ p x₀ →
              -(Δ φ x₀) - (p x₀ - 2) * symmMaxEigenvalue (TauCeti.hessianOperator φ x₀) ≤ f x₀) ∧
            (∇ φ x₀ = 0 → p x₀ < 2 →
              -(Δ φ x₀) -
                (p x₀ - 2) * symmMinEigenvalue (TauCeti.hessianOperator φ x₀) ≤ f x₀)) := by
  have hgrad_neg : ∀ (ψ : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)),
      ∇ (-ψ) x = -∇ ψ x := fun ψ x ↦ by simp [gradient, fderiv_neg]
  have hhess_neg : ∀ (ψ : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)),
      TauCeti.hessianOperator (-ψ) x = -TauCeti.hessianOperator ψ x := fun ψ x ↦ by
    rw [← TauCeti.fderiv_gradient, ← TauCeti.fderiv_gradient,
      show ∇ (-ψ) = -∇ ψ from funext (hgrad_neg ψ), fderiv_neg]
  have hlow_eq : ∀ (px : ℝ) (q : EuclideanSpace ℝ (Fin n))
      (X : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)),
      negNormalizedPLaplaceLower px q X = -negNormalizedPLaplaceUpper px (-q) (-X) := by
    intro px q X
    by_cases hq : q = 0
    · subst hq
      rcases le_or_gt 2 px with hp2 | hp2
      · rw [negNormalizedPLaplaceLower_zero_of_two_le hp2, neg_zero,
          negNormalizedPLaplaceUpper_zero_of_two_le hp2, symmMinEigenvalue_neg,
          ContinuousLinearMap.toLinearMap_neg, map_neg]
        ring
      · rw [negNormalizedPLaplaceLower_zero_of_lt_two hp2, neg_zero,
          negNormalizedPLaplaceUpper_zero_of_lt_two hp2, symmMaxEigenvalue_neg,
          ContinuousLinearMap.toLinearMap_neg, map_neg]
        ring
    · rw [negNormalizedPLaplaceLower_of_ne_zero _ hq,
        negNormalizedPLaplaceUpper_of_ne_zero _ (neg_ne_zero.mpr hq), regNormalizedPLaplaceOp_neg,
        neg_neg]
  refine ⟨?_, ?_⟩
  · rw [isNormalizedPLaplaceViscositySubsolution_iff_localMax hΩ,
      isNormalizedPLaplaceViscositySupersolution_iff_isLocalMin hΩ]
    refine ⟨fun ⟨husc, hsub⟩ ↦ ⟨husc, husc.neg, fun x₀ hx₀ ψ hψ hmin ↦ ?_⟩,
      fun ⟨husc, _, hsup⟩ ↦ ⟨husc, fun x₀ hx₀ φ hφ hmax ↦ ?_⟩⟩
    · have hmax : IsLocalMax (fun y ↦ u y - (-ψ) y) x₀ :=
        hmin.mono fun y hy ↦ by dsimp at hy ⊢; linarith
      have hres := hsub x₀ hx₀ (-ψ) hψ.neg hmax
      rw [hgrad_neg, hhess_neg, hlow_eq, neg_neg, neg_neg] at hres
      change -f x₀ ≤ negNormalizedPLaplaceUpper (p x₀) (∇ ψ x₀) (TauCeti.hessianOperator ψ x₀)
      linarith
    · have hmin : IsLocalMin (fun y ↦ (-u) y - (-φ) y) x₀ :=
        hmax.mono fun y hy ↦ by dsimp at hy ⊢; linarith
      have hres := hsup x₀ hx₀ (-φ) hφ.neg hmin
      rw [Pi.neg_apply, hgrad_neg, hhess_neg] at hres
      rw [hlow_eq]
      linarith
  · rw [isNormalizedPLaplaceViscositySubsolution_iff_localMax hΩ]
    refine and_congr_right fun _ ↦ forall₂_congr fun x₀ hx₀ ↦ forall₂_congr fun φ hφ ↦
      imp_congr_right fun _ ↦ ?_
    have hφ_at : ContDiffAt ℝ 2 φ x₀ := hφ.contDiffAt (hΩ.mem_nhds hx₀)
    have htr : LinearMap.trace ℝ (EuclideanSpace ℝ (Fin n))
        (TauCeti.hessianOperator φ x₀).toLinearMap = Δ φ x₀ := by
      rw [← trace_hessianMatrix_eq_trace_hessianOperator hφ_at,
        trace_hessianMatrix_eq_laplacian hφ_at]
    by_cases hq : ∇ φ x₀ = 0
    · rw [hq]
      rcases le_or_gt 2 (p x₀) with hp2 | hp2
      · rw [negNormalizedPLaplaceLower_zero_of_two_le hp2, htr]
        exact ⟨fun h ↦ ⟨fun hne ↦ (hne rfl).elim, fun _ _ ↦ h,
          fun _ hlt ↦ (not_lt_of_ge hp2 hlt).elim⟩, fun h ↦ h.2.1 rfl hp2⟩
      · rw [negNormalizedPLaplaceLower_zero_of_lt_two hp2, htr]
        exact ⟨fun h ↦ ⟨fun hne ↦ (hne rfl).elim, fun _ hge ↦ (not_le_of_gt hp2 hge).elim,
          fun _ _ ↦ h⟩, fun h ↦ h.2.2 rfl hp2⟩
    · rw [negNormalizedPLaplaceLower_of_ne_zero _ hq, regNormalizedPLaplaceOp_def, add_zero, htr,
        ← infinityLaplacian_def]
      exact ⟨fun h ↦ ⟨fun _ ↦ h, fun hz _ ↦ (hq hz).elim, fun hz _ ↦ (hq hz).elim⟩,
        fun h ↦ h.1 hq⟩

/-- Characterization of viscosity solutions to $-\Delta^N_{p(\cdot)} u = f$ in $\Omega$ as
functions continuous on $\Omega$ that are simultaneously viscosity supersolutions and viscosity
subsolutions. -/
theorem def2_1_viscositySolution_iff {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {p f u : EuclideanSpace ℝ (Fin n) → ℝ} :
    IsNormalizedPLaplaceViscositySolution Ω p f u ↔
      ContinuousOn u Ω ∧
        IsNormalizedPLaplaceViscositySupersolution Ω p f u ∧
        IsNormalizedPLaplaceViscositySubsolution Ω p f u :=
  isNormalizedPLaplaceViscositySolution_iff

/-- Planar quadratic witness on $\Omega = B(0, 1) \subset \mathbb{R}^2$ with $p \equiv 2$ and
$f \equiv 2$: $u(x) = -\frac{1}{2}\|x\|^2$ is a classical and viscosity solution (hence
subsolution) to $-\Delta^N_2 u = 2$ in $\Omega$, and $-u$ is a viscosity supersolution for the
negated right-hand side $-f \equiv -2$, whereas $-u$ is not a viscosity supersolution for the
unnegated right-hand side $f \equiv 2$. -/
theorem def2_1_unnegated_subsolution_counterexample :
    let Ω : Set (EuclideanSpace ℝ (Fin 2)) := ball 0 1
    let p : EuclideanSpace ℝ (Fin 2) → ℝ := fun _ ↦ 2
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun _ ↦ 2
    let u : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ -(1 / 2 : ℝ) * ‖x‖ ^ 2
    IsDomain Ω ∧ Bornology.IsBounded Ω ∧ LocallyLipschitzExponent Ω p ∧ ContinuousOn f Ω ∧
      IsNormalizedPLaplaceViscositySolution Ω p f u ∧
      IsNormalizedPLaplaceViscositySubsolution Ω p f u ∧
      IsNormalizedPLaplaceViscositySupersolution Ω p (-f) (-u) ∧
      ¬ IsNormalizedPLaplaceViscositySupersolution Ω p f (-u) := by
  let Ω₀ : Set (EuclideanSpace ℝ (Fin 2)) := ball (0 : EuclideanSpace ℝ (Fin 2)) 1
  let p₀ : EuclideanSpace ℝ (Fin 2) → ℝ := fun _ ↦ 2
  let f₀ : EuclideanSpace ℝ (Fin 2) → ℝ := fun _ ↦ 2
  let u₀ : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ -(1 / 2 : ℝ) * ‖x‖ ^ 2
  change IsDomain Ω₀ ∧ Bornology.IsBounded Ω₀ ∧ LocallyLipschitzExponent Ω₀ p₀ ∧
    ContinuousOn f₀ Ω₀ ∧ IsNormalizedPLaplaceViscositySolution Ω₀ p₀ f₀ u₀ ∧
    IsNormalizedPLaplaceViscositySubsolution Ω₀ p₀ f₀ u₀ ∧
    IsNormalizedPLaplaceViscositySupersolution Ω₀ p₀ (-f₀) (-u₀) ∧
    ¬ IsNormalizedPLaplaceViscositySupersolution Ω₀ p₀ f₀ (-u₀)
  have hdom : IsDomain Ω₀ :=
    ⟨isOpen_ball, (convex_ball (0 : EuclideanSpace ℝ (Fin 2)) 1).isConnected
      (nonempty_ball.mpr one_pos)⟩
  have hlip : LocallyLipschitzExponent Ω₀ p₀ :=
    ⟨fun _ _ ↦ one_lt_two, fun _ _ ↦ ⟨0, fun _ _ _ _ ↦ by simp [p₀]⟩⟩
  have hu_cd : ContDiff ℝ 2 u₀ := contDiff_const.mul (contDiff_norm_sq ℝ)
  have hgrad : ∀ x : EuclideanSpace ℝ (Fin 2), ∇ u₀ x = -x := fun x ↦ by
    have heq : u₀ = fun y : EuclideanSpace ℝ (Fin 2) ↦ (-1 : ℝ) / 2 * ‖y‖ ^ 2 + 0 := by
      ext y; dsimp [u₀]; ring
    rw [heq]
    simpa using TauCeti.gradient_mul_norm_sq_add (-1 : ℝ) 0 x
  have hhess : ∀ x : EuclideanSpace ℝ (Fin 2),
      TauCeti.hessianOperator u₀ x = -ContinuousLinearMap.id ℝ _ := fun x ↦ by
    rw [← TauCeti.fderiv_gradient, show ∇ u₀ = fun y ↦ -y from funext hgrad]
    exact ContinuousLinearMap.hasFDerivAt (-(ContinuousLinearMap.id ℝ _)) |>.fderiv
  have htr_neg : LinearMap.trace ℝ (EuclideanSpace ℝ (Fin 2))
      (-(ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)))).toLinearMap = -2 := by
    rw [ContinuousLinearMap.toLinearMap_neg, map_neg, ContinuousLinearMap.coe_id,
      LinearMap.trace_id, finrank_euclideanSpace_fin]
    norm_num
  have hsol : IsNormalizedPLaplaceViscositySolution Ω₀ p₀ f₀ u₀ := by
    refine isNormalizedPLaplaceViscositySolution_of_contDiffOn isOpen_ball
      (fun _ _ ↦ one_lt_two) hu_cd.contDiffOn fun x _ ↦ ?_
    rw [hgrad x, hhess x]
    by_cases hx : x = 0
    · subst hx
      simp [p₀, f₀, negNormalizedPLaplaceUpper_zero_of_two_le,
        negNormalizedPLaplaceLower_zero_of_two_le]
    · have hnx : -x ≠ 0 := neg_ne_zero.mpr hx
      rw [negNormalizedPLaplaceUpper_of_ne_zero _ hnx, negNormalizedPLaplaceLower_of_ne_zero _ hnx,
        regNormalizedPLaplaceOp_def, htr_neg]
      dsimp [p₀, f₀]
      norm_num
  have hsol_iff := (def2_1_viscositySolution_iff.mp hsol)
  have hsub : IsNormalizedPLaplaceViscositySubsolution Ω₀ p₀ f₀ u₀ := hsol_iff.2.2
  have hsup_neg : IsNormalizedPLaplaceViscositySupersolution Ω₀ p₀ (-f₀) (-u₀) :=
    ((def2_1_viscositySubsolution_iff isOpen_ball).1.mp hsub).2
  refine ⟨hdom, isBounded_ball, hlip, continuousOn_const, hsol, hsub, hsup_neg, ?_⟩
  intro hbad
  rw [isNormalizedPLaplaceViscositySupersolution_iff_isLocalMin isOpen_ball] at hbad
  let φ : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2
  have hφ : ContDiff ℝ 2 φ := contDiff_const.mul (contDiff_norm_sq ℝ)
  have hmin : IsLocalMin (fun x ↦ (-u₀) x - φ x) 0 := by
    have heq : (fun x : EuclideanSpace ℝ (Fin 2) ↦ (-u₀) x - φ x) = fun _ ↦ 0 := by
      ext x; dsimp [u₀, φ]; ring
    rw [heq]
    exact isLocalMin_const
  have hres := hbad.2 0 (mem_ball_self one_pos) φ hφ.contDiffOn hmin
  have hgrad_φ : ∀ x : EuclideanSpace ℝ (Fin 2), ∇ φ x = x := fun x ↦ by
    have heq : φ = fun y : EuclideanSpace ℝ (Fin 2) ↦ (1 : ℝ) / 2 * ‖y‖ ^ 2 + 0 := by
      ext y; dsimp [φ]; ring
    rw [heq]
    simpa using TauCeti.gradient_mul_norm_sq_add (1 : ℝ) 0 x
  have hhess_φ0 : TauCeti.hessianOperator φ 0 = ContinuousLinearMap.id ℝ _ := by
    rw [← TauCeti.fderiv_gradient, show ∇ φ = id from funext hgrad_φ]
    exact fderiv_id
  have htr_pos : LinearMap.trace ℝ (EuclideanSpace ℝ (Fin 2))
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))).toLinearMap = 2 := by
    rw [ContinuousLinearMap.coe_id, LinearMap.trace_id, finrank_euclideanSpace_fin]
    norm_num
  rw [hgrad_φ 0, hhess_φ0, negNormalizedPLaplaceUpper_zero_of_two_le (by dsimp [p₀]; exact le_rfl),
    htr_pos] at hres
  dsimp [p₀, f₀] at hres
  norm_num at hres

end Definition2_1

section Section2Preliminaries

/-- Planar Hessian–gradient algebraic identity: for any planar domain $U \subseteq \mathbb{R}^2$
and smooth $v \in C^\infty(U)$,
$(|D^2 v|_F^2 - (\Delta v)^2)\|\nabla v\|^2 = 2\|D^2 v \nabla v\|^2 - 2 \Delta_\infty v \Delta v$
everywhere in $U$. -/
theorem lem2_1_fundamental_eq_dim2 {U : Set (EuclideanSpace ℝ (Fin 2))} (hU : IsDomain U)
    {v : EuclideanSpace ℝ (Fin 2) → ℝ} (hv : ContDiffOn ℝ ∞ v U) :
    ∀ x ∈ U,
      (frobeniusNorm (euclidHessian v x) ^ 2 - (Δ v x) ^ 2) * ‖∇ v x‖ ^ 2 =
        2 * (∑ i : Fin 2, (∑ j : Fin 2, euclidHessian v x i j * ∇ v x j) ^ 2) -
          2 * infinityLaplacian v x * Δ v x := by
  intro x hx
  have hv2 : ContDiffAt ℝ 2 v x := (hv.of_le (by simp)).contDiffAt (hU.isOpen.mem_nhds hx)
  linarith [hessian_gradient_eq_fin_two hv2]

/-- Higher-dimensional Hessian–gradient inequality: for any domain $U \subseteq \mathbb{R}^n$ with
$n \ge 3$ and smooth $v \in C^\infty(U)$, the fundamental fourth-order Hessian–gradient inequality
holds everywhere in $U$. -/
theorem lem2_1_fundamental_ineq_dim_ge3 {n : ℕ} (hn : 3 ≤ n)
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsDomain U)
    {v : EuclideanSpace ℝ (Fin n) → ℝ} (hv : ContDiffOn ℝ ∞ v U) :
    ∀ x ∈ U,
      (n : ℝ) / ((n : ℝ) - 1) *
          (∑ i : Fin n, (∑ j : Fin n, euclidHessian v x i j * ∇ v x j) ^ 2) * ‖∇ v x‖ ^ 2 -
        ((n : ℝ) - 2) / ((n : ℝ) - 1) * (Δ v x) ^ 2 * ‖∇ v x‖ ^ 4 -
        2 / ((n : ℝ) - 1) * infinityLaplacian v x * Δ v x * ‖∇ v x‖ ^ 2 +
        ((n : ℝ) - 2) / ((n : ℝ) - 1) *
          ((∑ i : Fin n, (∑ j : Fin n, euclidHessian v x i j * ∇ v x j) ^ 2) * ‖∇ v x‖ ^ 2 -
            (infinityLaplacian v x) ^ 2) ≤
      (frobeniusNorm (euclidHessian v x) ^ 2 - (Δ v x) ^ 2) * ‖∇ v x‖ ^ 4 := by
  intro x hx
  have hv2 : ContDiffAt ℝ 2 v x := (hv.of_le (by simp)).contDiffAt (hU.isOpen.mem_nhds hx)
  linarith [hessian_gradient_ineq_of_three_le hn hv2]

/-- Pointwise algebraic identity for
$\sigma_2(D[(\|\nabla v\|^2 + \varepsilon)^{\beta/2} \nabla v])$ for any $\beta \in \mathbb{R}$,
$\varepsilon > 0$, domain $U \subseteq \mathbb{R}^n$, and smooth $v \in C^\infty(U)$. -/
theorem lem2_2_sigma2_powerGradient_id {n : ℕ} (β : ℝ) {ε : ℝ} (hε : 0 < ε)
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsDomain U)
    {v : EuclideanSpace ℝ (Fin n) → ℝ} (hv : ContDiffOn ℝ ∞ v U) :
    ∀ x ∈ U,
      sigma2Matrix (jacobianMatrix (fun y ↦ powerGradient β ε (∇ v y)) x) =
        (1 / 2 : ℝ) * (‖∇ v x‖ ^ 2 + ε) ^ β *
            (frobeniusNorm (euclidHessian v x) ^ 2 - (Δ v x) ^ 2) +
          β * (‖∇ v x‖ ^ 2 + ε) ^ (β - 1) *
            ((∑ i : Fin n, (∑ j : Fin n, euclidHessian v x i j * ∇ v x j) ^ 2) -
              Δ v x * infinityLaplacian v x) := by
  intro x hx
  have hv2 : ContDiffAt ℝ 2 v x := (hv.of_le (by simp)).contDiffAt (hU.isOpen.mem_nhds hx)
  exact sigma2Matrix_jacobianMatrix_powerGradient_gradient β hε hv2

/-- Smooth integration-by-parts identity for
$\sigma_2(D[(\|\nabla v\|^2 + \varepsilon)^{\beta/2} \nabla v])$ on a domain
$U \subseteq \mathbb{R}^n$ with $v \in C^\infty(U)$ and $\psi \in C^\infty_c(U)$. -/
theorem lem2_3_sigma2_ibp_smooth {n : ℕ} (β : ℝ) {ε : ℝ} (hε : 0 < ε)
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsDomain U)
    {v : EuclideanSpace ℝ (Fin n) → ℝ} (hv : ContDiffOn ℝ ∞ v U)
    {ψ : EuclideanSpace ℝ (Fin n) → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ)
    (hψU : tsupport ψ ⊆ U) (c : EuclideanSpace ℝ (Fin n)) :
    let F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
      fun y ↦ powerGradient β ε (∇ v y)
    ∫ x in U, sigma2Matrix (jacobianMatrix F x) * ψ x =
      (∫ x in U, ∑ i : Fin n, ∑ j : Fin n,
        if i < j then (F x i - c i) * jacobianMatrix F x j j * ∇ ψ x i else 0) -
      (∫ x in U, ∑ i : Fin n, ∑ j : Fin n,
        if i < j then (F x i - c i) * jacobianMatrix F x j i * ∇ ψ x j else 0) :=
  setIntegral_sigma2Matrix_powerGradient_mul_eq β hε hU.isOpen (hv.of_le (by simp))
    (hψ.of_le (by simp)) hψc hψU c

/-- Lemma 2.4 (`\label{id2.4-1}`): weak $W^{1,2}(U)$ integration-by-parts identity for
$\sigma_2(D[\|\nabla v\|^\beta \nabla v])$ when $v \in W^{1,2}(U)$ has power-weighted gradient
components in $W^{1,2}(U)$ and $\psi \in C^\infty_c(U)$. -/
theorem lem2_4_sigma2_ibp_weak {n : ℕ} (β : ℝ)
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsDomain U)
    (v : W1p volume ⟨U, hU.isOpen⟩ 2)
    (hFv : ∀ i : Fin n, ∃ w : W1p volume ⟨U, hU.isOpen⟩ 2,
      W1p.value w =ᵐ[volume.restrict U] fun x ↦ powerGradient β 0 (W1p.gradient v x) i)
    {ψ : EuclideanSpace ℝ (Fin n) → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ)
    (hψU : tsupport ψ ⊆ U) (c : EuclideanSpace ℝ (Fin n)) :
    let F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
      fun x ↦ powerGradient β 0 (W1p.gradient v x)
    MemW1pLoc volume ⟨U, hU.isOpen⟩ 2 F ∧
      ∫ x in U, sigma2Matrix (weakJacobianMatrix U F x) * ψ x =
        (∫ x in U, ∑ i : Fin n, ∑ j : Fin n,
          if i < j then (F x i - c i) * weakJacobianMatrix U F x j j * ∇ ψ x i else 0) -
        (∫ x in U, ∑ i : Fin n, ∑ j : Fin n,
          if i < j then (F x i - c i) * weakJacobianMatrix U F x j i * ∇ ψ x j else 0) := by
  intro F
  have hF_loc : MemW1pLoc volume ⟨U, hU.isOpen⟩ 2 F := by
    choose w_coord hw_coord using hFv
    rw [memW1pLoc_iff]
    refine ⟨memLpLocOn_piLp_iff.mpr fun i ↦
      (memLpLocOn_of_memLp (Lp.memLp (W1p.value (w_coord i)))).congr_ae (hw_coord i), ?_⟩
    let Du : EuclideanSpace ℝ (Fin n) → PiLp 2 (fun _ : Fin n ↦ EuclideanSpace ℝ (Fin n)) :=
      fun x ↦ WithLp.toLp 2 fun i ↦ W1p.gradient (w_coord i) x
    refine ⟨Du, hasWeakGradOn_iff.mpr fun i ↦ ?_,
      memLpLocOn_piLp_iff.mpr fun i ↦
        memLpLocOn_of_memLp (Lp.memLp (W1p.gradient (w_coord i)))⟩
    exact (W1p.hasWeakFDerivOn (w_coord i)).congr_ae (hw_coord i)
  exact ⟨hF_loc,
    setIntegral_sigma2Matrix_weakJacobianMatrix_mul_eq hU.isOpen hF_loc (hψ.of_le (by simp)) hψc
      hψU c⟩

/-- Concentric-ball Gehring reverse-Hölder lemma: for $n \ge 1$, $1 < r < s$, and $K \ge 1$, there
exist $\delta \in (0, s - r)$ and $C \ge 1$ depending only on $(K, r, s, n)$ such that for any
subdomain $U \Subset \Omega$ and nonnegative $F \in L^r(U)$, $G \in L^s(U)$ satisfying the
reverse-Hölder inequality on all concentric balls $B \Subset 2B \Subset U$, $F \in L^{r+\delta}(B)$
with uniform reverse-Hölder control. -/
theorem lem2_5_gehring_ball {n : ℕ} (hn : 1 ≤ n) {r s : ℝ} (hr : 1 < r) (hrs : r < s)
    {K : ℝ} (hK : 1 ≤ K) :
    ∃ δ ∈ Set.Ioo 0 (s - r), ∃ C ≥ 1,
      ∀ (Ω U : Set (EuclideanSpace ℝ (Fin n))), IsSubdomain U Ω →
      ∀ (F G : EuclideanSpace ℝ (Fin n) → ℝ),
        MemLp F (ENNReal.ofReal r) (volume.restrict U) →
        MemLp G (ENNReal.ofReal s) (volume.restrict U) →
        (∀ x ∈ U, 0 ≤ F x) →
        (∀ x ∈ U, 0 ≤ G x) →
        (∀ (y : EuclideanSpace ℝ (Fin n)) (ρ : ℝ),
          0 < ρ → closedBall y (2 * ρ) ⊆ U →
            ⨍ x in ball y ρ, F x ^ r ∂volume ≤
              K * (⨍ x in ball y (2 * ρ), F x ∂volume) ^ r +
              K * ⨍ x in ball y (2 * ρ), G x ^ r ∂volume) →
        ∀ (z : EuclideanSpace ℝ (Fin n)) (R : ℝ),
          0 < R → closedBall z (2 * R) ⊆ U →
            IntegrableOn (fun x ↦ F x ^ (r + δ)) (ball z R) volume ∧
            (⨍ x in ball z R, F x ^ (r + δ) ∂volume) ^ (1 / (r + δ)) ≤
              C * (⨍ x in ball z (2 * R), F x ^ r ∂volume) ^ (1 / r) +
              C * (⨍ x in ball z (2 * R), G x ^ (r + δ) ∂volume) ^ (1 / (r + δ)) := by
  obtain ⟨δ, hδ, C, hC, hgeh⟩ := gehring_reverseHolder_ball_of_memLp hn hr hrs hK
  exact ⟨δ, hδ, C, hC, fun _ U hU ↦ hgeh U hU.isOpen⟩

end Section2Preliminaries

end

end Papers.arxiv_2403_03784
