module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yurij Salmaniw, Alexander P Browning,
   "Structural identifiability of linear-in-parameter parabolic PDEs through auxiliary elliptic
   operators", arXiv:2411.17553, https://arxiv.org/abs/2411.17553. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.PDE.LogisticElliptic.IntervalPeriodic
public import PaperLib.Analysis.PDE.SturmLiouville.RobinPeriodic
public import Papers.arxiv_2411_17553.Interval1DBridge
public import Papers.arxiv_2411_17553.NonlinearSystems

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.ODE.Gronwall.TwoSided

/-!
# Quadratic Distortion Identifiability and Logistic Counterexamples

Formalizes the boundary case $b_1 = b_2 \neq 0$, $d_1 \neq d_2$ both in general $n$D and across
all four 1D boundary conditions, together with the logistic counterexamples and steady-state ratio
verification of Section 4.1 (`arXiv:2411.17553`, Examples 4.1--4.2) under standard Lean axioms:

1. **Quadratic distortion ($b_1 = b_2 \neq 0$, $d_1 \neq d_2$)**:
   general $n$D gradient-vanishing and identifiability theorems
   (`logistic_quad_distortion_grad_zero_nD`,
   `logistic_quad_distortion_identifiable_of_nonconst_nD`,
   `logistic_quad_distortion_identifiable_of_dirichlet_nD`,
   `logistic_quad_distortion_identifiable_of_robin_nD`), together with 1D refinements
   `logistic_quad_distortion_identifiable_of_dirichlet_1D`,
   `logistic_quad_distortion_identifiable_of_neumann_1D`,
   `logistic_quad_distortion_identifiable_of_robin_1D` ($\sigma > 0$), and
   `logistic_quad_distortion_identifiable_of_periodic_1D` ($L$-periodic).
2. **Logistic counterexamples and steady-state ratio witness**:
   `logistic_neumann_periodic_const_nonidentifiable_counterexample` (spatially homogeneous
   trajectory $y(t) = 1 / (1 + \mathrm{e}^{-t})$ with $d_1 = 1 \neq 2 = d_2$),
   `logistic_periodic_signChanging_nonunique_witness` (sign-changing periodic Hamiltonian continuum
   for $b = 1 > 0$), `logistic_periodic_pos_superlinear_nonunique_witness` (strictly positive
   periodic translates for $b = -1 < 0$), and `hetero_logistic_const_steady_state_ratio`
   ($\psi \equiv m / b$ rather than $b / m$).

## Main declarations

* `Papers.«arxiv-2411.17553».logistic_quad_distortion_grad_zero_nD`,
  `Papers.«arxiv-2411.17553».logistic_quad_distortion_identifiable_of_nonconst_nD`,
  `Papers.«arxiv-2411.17553».logistic_quad_distortion_identifiable_of_dirichlet_nD`,
  `Papers.«arxiv-2411.17553».logistic_quad_distortion_identifiable_of_robin_nD`,
  `Papers.«arxiv-2411.17553».logistic_quad_distortion_identifiable_of_dirichlet_1D`,
  `Papers.«arxiv-2411.17553».logistic_quad_distortion_identifiable_of_neumann_1D`,
  `Papers.«arxiv-2411.17553».logistic_quad_distortion_identifiable_of_robin_1D`,
  `Papers.«arxiv-2411.17553».logistic_quad_distortion_identifiable_of_periodic_1D`.
* `Papers.«arxiv-2411.17553».logistic_neumann_periodic_const_nonidentifiable_counterexample`,
  `Papers.«arxiv-2411.17553».logistic_periodic_signChanging_nonunique_witness`,
  `Papers.«arxiv-2411.17553».logistic_periodic_pos_superlinear_nonunique_witness`,
  `Papers.«arxiv-2411.17553».hetero_logistic_const_steady_state_ratio`.

## Source correspondence

Formalizes `arXiv:2411.17553` (`main.tex`), Section 4.1
(Examples 4.1--4.2, `main.tex:734--751`).

## Formalization notes

See `README.md#formalization-notes` items #9 and #10:
* Case $b_1 = b_2 \neq 0$ (`main.tex:737`) is identifiable for non-stationary / spatially
  nonconstant trajectories (`logistic_quad_distortion_identifiable_of_*_1D`), whereas spatially
  constant Neumann/periodic solutions fail identifiability
  (`logistic_neumann_periodic_const_nonidentifiable_counterexample`).
* Dropping sign admissibility admits continuous periodic translates for both $b > 0$
  (`logistic_periodic_signChanging_nonunique_witness`) and $b < 0$
  (`logistic_periodic_pos_superlinear_nonunique_witness`).
* Constant steady state for constant $m \neq 0$ (`main.tex:749`) is $m / b$ rather than $b / m$
  (`hetero_logistic_const_steady_state_ratio`).
-/

public section
noncomputable section
namespace Papers.arxiv_2411_17553
open InnerProductSpace Laplacian Filter MeasureTheory Set
open scoped RealInnerProductSpace Gradient Topology

private lemma nonlinear_deriv_zero_of_const_Ioo' {u : ℝ → ℝ} {T t₀ : ℝ} (ht₀ : t₀ ∈ Ioo 0 T)
    (hconst : ∀ t ∈ Ioo 0 T, u t = u t₀) : deriv u t₀ = 0 :=
  ((hasDerivAt_const t₀ (u t₀)).congr_of_eventuallyEq
    (eventually_of_mem (isOpen_Ioo.mem_nhds ht₀) hconst)).deriv

private lemma logistic_quad_distortion_ker_slice {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {T d₁ d₂ a₁ a₂ b₁ : ℝ} {bc : (EuclideanSpace ℝ (Fin n) → ℝ) → Prop}
    {u₀ : EuclideanSpace ℝ (Fin n) → ℝ} {u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (h₁ : IsNonlinearRDSol Ω T bc (fun _ z B ↦ logisticReaction B z) d₁ (a₁, b₁) u₀ u)
    (h₂ : IsNonlinearRDSol Ω T bc (fun _ z B ↦ logisticReaction B z) d₂ (a₂, b₁) u₀ u)
    {s : ℝ} (hs : s ∈ Ioo 0 T) (hx_eq : ∀ x ∈ Ω,
      ellipticOp (d₁ - d₂, (0 : EuclideanSpace ℝ (Fin n)), a₁ - a₂) (fun y ↦ u y s) x =
        (d₁ - d₂) * Δ (fun y ↦ u y s) x + (a₁ - a₂) * u x s) :
    MemEllipticKer Ω bc (d₁ - d₂, (0 : EuclideanSpace ℝ (Fin n)), a₁ - a₂) (fun y ↦ u y s) := by
  have haux := auxNonlinearEllipticSol_slice_of_common_sol isLinearInParam_logisticReaction h₁ h₂ hs
  rw [isAuxNonlinearEllipticSol_iff] at haux
  rw [memEllipticKer_iff]
  refine ⟨haux.1, haux.2.1, haux.2.2.1, fun x hx ↦ ?_⟩
  rw [hx_eq x hx]
  have hp := haux.2.2.2 x hx
  simp only [Prod.fst_sub, Prod.snd_sub, logisticReaction_apply, sub_self, zero_mul, sub_zero] at hp
  linarith

private lemma logistic_quad_distortion_ratio_contradiction {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {T d₁ d₂ a₁ a₂ b₁ c : ℝ}
    {bc : (EuclideanSpace ℝ (Fin n) → ℝ) → Prop} {u₀ : EuclideanSpace ℝ (Fin n) → ℝ}
    {u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (h₁ : IsNonlinearRDSol Ω T bc (fun _ z B ↦ logisticReaction B z) d₁ (a₁, b₁) u₀ u)
    (h₂ : IsNonlinearRDSol Ω T bc (fun _ z B ↦ logisticReaction B z) d₂ (a₂, b₁) u₀ u)
    (hd : d₁ - d₂ ≠ 0) (hb₁ : b₁ ≠ 0) (hc0 : c ≠ 0) (hc1 : c ≠ 1)
    {x₁ x₂ : EuclideanSpace ℝ (Fin n)} (hx₁ : x₁ ∈ Ω) (hx₂ : x₂ ∈ Ω)
    {t₀ : ℝ} (ht₀ : t₀ ∈ Ioo 0 T) (hrel : ∀ s ∈ Ioo 0 T, u x₂ s = c * u x₁ s)
    (hux₁ : u x₁ t₀ ≠ 0) : False := by
  have hev : u x₂ =ᶠ[nhds t₀] fun s ↦ c * u x₁ s :=
    eventually_of_mem (isOpen_Ioo.mem_nhds ht₀) hrel
  have haux := ((isAuxNonlinearEllipticSol_iff ..).mp (auxNonlinearEllipticSol_slice_of_common_sol
    isLinearInParam_logisticReaction h₁ h₂ ht₀)).2.2.2
  rw [isNonlinearRDSol_iff] at h₁
  have hdt := (h₁.2.2.1 x₂ hx₂ t₀ ht₀).unique
    (((h₁.2.2.1 x₁ hx₁ t₀ ht₀).const_mul c).congr_of_eventuallyEq hev)
  have hp₁ := haux x₁ hx₁; have hp₂ := haux x₂ hx₂
  simp only [Prod.fst_sub, Prod.snd_sub, logisticReaction_apply, sub_self, zero_mul, sub_zero]
    at hp₁ hp₂
  have hu₂ : u x₂ t₀ = c * u x₁ t₀ := hrel t₀ ht₀
  have hlap : Δ (fun y ↦ u y t₀) x₂ = c * Δ (fun y ↦ u y t₀) x₁ :=
    mul_left_cancel₀ (neg_ne_zero.mpr hd) (by rw [hp₂, hu₂]; linear_combination -c * hp₁)
  rw [hu₂, hlap, logisticReaction_apply, logisticReaction_apply] at hdt
  have hquad : b₁ * c * (c - 1) * (u x₁ t₀) ^ 2 = 0 := by linear_combination -hdt
  have hcoef : b₁ * c * (c - 1) ≠ 0 := mul_ne_zero (mul_ne_zero hb₁ hc0) (sub_ne_zero.mpr hc1)
  exact hux₁ (sq_eq_zero_iff.mp ((mul_eq_zero.mp hquad).resolve_left hcoef))

private lemma logistic_quad_distortion_slice_extend {ℓ T d₁ d₂ a₁ a₂ b₁ : ℝ}
    (hℓ : 0 < ℓ) (hd : 0 < d₁ - d₂) {bc : (EuclideanSpace ℝ (Fin 1) → ℝ) → Prop}
    {u₀ : EuclideanSpace ℝ (Fin 1) → ℝ} {u : EuclideanSpace ℝ (Fin 1) → ℝ → ℝ}
    (h₁ : IsNonlinearRDSol (openInterval1D ℓ) T bc (fun _ z B ↦ logisticReaction B z) d₁ (a₁, b₁)
      u₀ u)
    (h₂ : IsNonlinearRDSol (openInterval1D ℓ) T bc (fun _ z B ↦ logisticReaction B z) d₂ (a₂, b₁)
      u₀ u)
    {s : ℝ} (hs : s ∈ Ioo 0 T) :
    ∃ g : ℝ → ℝ, ContDiff ℝ 2 g ∧ Set.EqOn (unlift1D fun y ↦ u y s) g (Icc 0 ℓ) ∧
      (∀ r : ℝ, SturmLiouville.advDiffOp1D (d₁ - d₂) 0 (a₁ - a₂) g r = 0) ∧
      bc (lift1D (unlift1D fun y ↦ u y s)) := by
  have hparam_eq : (d₁ - d₂, (0 : EuclideanSpace ℝ (Fin 1)), a₁ - a₂) =
      param1D (d₁ - d₂) 0 (a₁ - a₂) := by
    refine Prod.ext (param1D_fst ..).symm (Prod.ext ?_ (param1D_growth ..).symm)
    ext i; fin_cases i; exact (param1D_drift_zero ..).symm
  have hker := logistic_quad_distortion_ker_slice h₁ h₂ hs fun x _ ↦ by
    simp [ellipticOp_apply]
  rw [hparam_eq] at hker
  obtain ⟨g, hg_cd, hg_eq, hg_ode⟩ :=
    memEllipticKer_openInterval1D_eqOn_contDiff hℓ (Or.inl hd.ne') hker
  have hbc : bc (lift1D (unlift1D fun y ↦ u y s)) := by
    rw [lift1D_unlift1D]; exact ((memEllipticKer_iff ..).mp hker).2.2.1
  exact ⟨g, hg_cd, hg_eq, hg_ode, hbc⟩

/-- Boundary case $b_1 = b_2 \neq 0$, $d_1 \neq d_2$ under 1D Dirichlet BCs on `openInterval1D ℓ`:
quadratic distortion precludes any non-stationary common logistic trajectory (using only classical
$C^2(\Omega) \cap C(\overline{\Omega})$ regularity). -/
theorem logistic_quad_distortion_identifiable_of_dirichlet_1D {ℓ T d₁ d₂ a₁ a₂ b₁ : ℝ}
    (hℓ : 0 < ℓ) (hb₁ : b₁ ≠ 0) (hd_ne : d₁ ≠ d₂)
    {u₀ : EuclideanSpace ℝ (Fin 1) → ℝ} {u : EuclideanSpace ℝ (Fin 1) → ℝ → ℝ}
    (h₁ : IsNonlinearRDSol (openInterval1D ℓ) T (dirichletBC (boundary1D ℓ))
      (fun _ z B ↦ logisticReaction B z) d₁ (a₁, b₁) u₀ u)
    (h₂ : IsNonlinearRDSol (openInterval1D ℓ) T (dirichletBC (boundary1D ℓ))
      (fun _ z B ↦ logisticReaction B z) d₂ (a₂, b₁) u₀ u)
    (hut : ∃ x₀ ∈ openInterval1D ℓ, ∃ t₀ ∈ Ioo 0 T, deriv (u x₀) t₀ ≠ 0) : False := by
  wlog hd_lt : d₂ < d₁ generalizing d₁ d₂ a₁ a₂
  · exact this hd_ne.symm h₂ h₁ (lt_of_le_of_ne (le_of_not_gt hd_lt) hd_ne)
  have hd : 0 < d₁ - d₂ := sub_pos.mpr hd_lt
  obtain ⟨x₀, hx₀, t₀, ht₀, hderiv_ne⟩ := hut
  have hslice (s) (hs : s ∈ Ioo 0 T) : ∃ g : ℝ → ℝ, ContDiff ℝ 2 g ∧
      Set.EqOn (unlift1D fun y ↦ u y s) g (Icc 0 ℓ) ∧
      (∀ r : ℝ, SturmLiouville.advDiffOp1D (d₁ - d₂) 0 (a₁ - a₂) g r = 0) ∧
      g 0 = 0 ∧ g ℓ = 0 := by
    obtain ⟨g, hg_cd, hg_eq, hg_ode, hbc⟩ :=
      logistic_quad_distortion_slice_extend hℓ hd h₁ h₂ hs
    obtain ⟨h0, hℓ'⟩ := (dirichletBC_lift1D_iff ℓ _).mp hbc
    exact ⟨g, hg_cd, hg_eq, hg_ode, (hg_eq ⟨le_rfl, hℓ.le⟩).symm.trans h0,
      (hg_eq ⟨hℓ.le, le_rfl⟩).symm.trans hℓ'⟩
  refine hderiv_ne (nonlinear_deriv_zero_of_const_Ioo' ht₀ fun s hs ↦ ?_)
  suffices h0 : ∀ q ∈ Ioo 0 T, u x₀ q = 0 from (h0 s hs).trans (h0 t₀ ht₀).symm
  by_cases heig : SturmLiouville.IsDirichletEigenvalue1D ℓ (d₁ - d₂) 0 (a₁ - a₂)
  · obtain ⟨k, hk_pos, ha_eq⟩ := (SturmLiouville.isDirichletEigenvalue1D_iff hd hℓ).mp heig
    have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk_pos.ne'
    have hk1 : (1 : ℝ) ≤ k := Nat.one_le_cast.mpr hk_pos
    have hr_oo (c : ℝ) (hc : 1 < c) : ℓ / (c * k) ∈ Ioo 0 ℓ := ⟨by positivity,
      (div_lt_iff₀ (by positivity)).mpr (by nlinarith [show 1 < c * k by nlinarith])⟩
    let r₁ : ℝ := ℓ / (2 * k); let r₂ : ℝ := ℓ / (6 * k)
    have hr₁_oo := hr_oo 2 one_lt_two; have hr₂_oo := hr_oo 6 (by norm_num)
    have hsin₁ : SturmLiouville.dirichletEigenfun1D ℓ (d₁ - d₂) 0 k r₁ = 1 := by
      rw [SturmLiouville.dirichletEigenfun1D_apply]
      simp [show (k : ℝ) * Real.pi * r₁ / ℓ = Real.pi / 2 by dsimp [r₁]; field_simp [hℓ.ne', hk_ne]]
    have hsin₂ : SturmLiouville.dirichletEigenfun1D ℓ (d₁ - d₂) 0 k r₂ = 1 / 2 := by
      rw [SturmLiouville.dirichletEigenfun1D_apply]
      simp [show (k : ℝ) * Real.pi * r₂ / ℓ = Real.pi / 6 by
        dsimp [r₂]; field_simp [hℓ.ne', hk_ne], Real.sin_pi_div_six]
    have hmode (q) (hq : q ∈ Ioo 0 T) : ∀ r ∈ Icc 0 ℓ,
        u (euclideanFin1EquivReal.symm r) q = u (euclideanFin1EquivReal.symm r₁) q *
          SturmLiouville.dirichletEigenfun1D ℓ (d₁ - d₂) 0 k r := by
      obtain ⟨g, hg_cd, hg_eq, hg_ode, hg0, hgℓ⟩ := hslice q hq
      have hval (r) (hr : r ∈ Icc 0 ℓ) : u (euclideanFin1EquivReal.symm r) q = g r := by
        simpa [unlift1D_apply] using hg_eq hr
      by_cases htriv : ∃ z ∈ Ioo 0 ℓ, g z ≠ 0
      · have hode (r : ℝ) : SturmLiouville.advDiffOp1D (d₁ - d₂) 0
            (SturmLiouville.dirichletEigenval1D ℓ (d₁ - d₂) 0 k) g r = 0 := by
          rw [← ha_eq]; exact hg_ode r
        have hpair : SturmLiouville.IsDirichletEigenpair1D ℓ (d₁ - d₂) 0
            (SturmLiouville.dirichletEigenval1D ℓ (d₁ - d₂) 0 k) g :=
          (SturmLiouville.isDirichletEigenpair1D_iff ..).mpr
            ⟨hg_cd, fun r _ ↦ hode r, hg0, hgℓ, htriv⟩
        obtain ⟨α, _, hα⟩ := SturmLiouville.eq_const_mul_dirichletEigenfun1D hd hℓ hk_pos hpair
        have hα_val := hα r₁ (Ioo_subset_Icc_self hr₁_oo); rw [hsin₁, mul_one] at hα_val
        intro r hr; rw [hval r hr, hval r₁ (Ioo_subset_Icc_self hr₁_oo), hα r hr, hα_val]
      · push Not at htriv
        have hz (z) (hz_cc : z ∈ Icc 0 ℓ) : g z = 0 :=
          (eq_or_lt_of_le hz_cc.1).elim (fun h ↦ h ▸ hg0) fun h0 ↦
            (eq_or_lt_of_le hz_cc.2).elim (fun h ↦ h ▸ hgℓ) fun hℓ' ↦ htriv z ⟨h0, hℓ'⟩
        intro r hr; rw [hval r hr, hval r₁ (Ioo_subset_Icc_self hr₁_oo),
          hz r hr, hz r₁ (Ioo_subset_Icc_self hr₁_oo), zero_mul]
    have hzero (q) (hq : q ∈ Ioo 0 T) : u (euclideanFin1EquivReal.symm r₁) q = 0 := by
      by_contra hne
      let x₁ := euclideanFin1EquivReal.symm r₁; let x₂ := euclideanFin1EquivReal.symm r₂
      have hx₁ : x₁ ∈ openInterval1D ℓ := mem_openInterval1D_iff.mpr (by simpa [x₁] using hr₁_oo)
      have hx₂ : x₂ ∈ openInterval1D ℓ := mem_openInterval1D_iff.mpr (by simpa [x₂] using hr₂_oo)
      exact logistic_quad_distortion_ratio_contradiction (c := 1 / 2) h₁ h₂ hd.ne' hb₁
        (by norm_num) (by norm_num) hx₁ hx₂ hq (fun r hr ↦ by
          have hm := hmode r hr r₂ (Ioo_subset_Icc_self hr₂_oo); rw [hsin₂] at hm
          dsimp [x₁, x₂]; linarith) hne
    intro q hq
    have hm := hmode q hq (x₀ 0) (Ioo_subset_Icc_self (mem_openInterval1D_iff.mp hx₀))
    rwa [← euclideanFin1EquivReal_apply x₀, euclideanFin1EquivReal.symm_apply_apply,
      hzero q hq, zero_mul] at hm
  · intro q hq; by_contra hne_q
    obtain ⟨g, hg_cd, hg_eq, hg_ode, hg0, hgℓ⟩ := hslice q hq
    have hx₀_oo := mem_openInterval1D_iff.mp hx₀
    have hg_ne : g (x₀ 0) ≠ 0 := by
      rw [← hg_eq (Ioo_subset_Icc_self hx₀_oo), unlift1D_apply,
        ← euclideanFin1EquivReal_apply x₀, euclideanFin1EquivReal.symm_apply_apply]
      exact hne_q
    exact heig ((SturmLiouville.isDirichletEigenvalue1D_iff_exists ..).mpr ⟨g,
      (SturmLiouville.isDirichletEigenpair1D_iff ..).mpr
        ⟨hg_cd, fun r _ ↦ hg_ode r, hg0, hgℓ, x₀ 0, hx₀_oo, hg_ne⟩⟩)

/-- Boundary case $b_1 = b_2 \neq 0$, $d_1 \neq d_2$ under 1D homogeneous Neumann BCs on
`openInterval1D ℓ`: quadratic distortion precludes any spatially nonconstant common logistic
trajectory (no $u_t \not\equiv 0$ assumption needed). -/
theorem logistic_quad_distortion_identifiable_of_neumann_1D {ℓ T d₁ d₂ a₁ a₂ b₁ : ℝ}
    (hℓ : 0 < ℓ) (hb₁ : b₁ ≠ 0) (hd_ne : d₁ ≠ d₂)
    {u₀ : EuclideanSpace ℝ (Fin 1) → ℝ} {u : EuclideanSpace ℝ (Fin 1) → ℝ → ℝ}
    (h₁ : IsNonlinearRDSol (openInterval1D ℓ) T (neumannBC (boundary1D ℓ) (outwardNormal1D ℓ))
      (fun _ z B ↦ logisticReaction B z) d₁ (a₁, b₁) u₀ u)
    (h₂ : IsNonlinearRDSol (openInterval1D ℓ) T (neumannBC (boundary1D ℓ) (outwardNormal1D ℓ))
      (fun _ z B ↦ logisticReaction B z) d₂ (a₂, b₁) u₀ u)
    (hnonconst : ∃ t₀ ∈ Ioo 0 T, ∃ x₁ ∈ openInterval1D ℓ, ∃ x₂ ∈ openInterval1D ℓ,
      u x₁ t₀ ≠ u x₂ t₀) : False := by
  wlog hd_lt : d₂ < d₁ generalizing d₁ d₂ a₁ a₂
  · exact this hd_ne.symm h₂ h₁ (lt_of_le_of_ne (le_of_not_gt hd_lt) hd_ne)
  have hd : 0 < d₁ - d₂ := sub_pos.mpr hd_lt
  obtain ⟨t₀, ht₀, xₐ, hxₐ, x_b, hx_b, hne_x⟩ := hnonconst
  have hslice (s) (hs : s ∈ Ioo 0 T) : ∃ g : ℝ → ℝ, ContDiff ℝ 2 g ∧
      Set.EqOn (unlift1D fun y ↦ u y s) g (Icc 0 ℓ) ∧
      (∀ r : ℝ, SturmLiouville.advDiffOp1D (d₁ - d₂) 0 (a₁ - a₂) g r = 0) ∧
      deriv g 0 = 0 ∧ deriv g ℓ = 0 := by
    obtain ⟨g, hg_cd, hg_eq, hg_ode, hbc⟩ :=
      logistic_quad_distortion_slice_extend hℓ hd h₁ h₂ hs
    obtain ⟨⟨hd0, h0⟩, ⟨hdℓ, hℓ'⟩⟩ := (neumannBC_lift1D_iff hℓ _).mp hbc
    exact ⟨g, hg_cd, hg_eq, hg_ode,
      (deriv_eq_of_eqOn_Icc_left hℓ hg_eq hd0 (hg_cd.differentiable (by norm_num) 0)).symm.trans h0,
      (deriv_eq_of_eqOn_Icc_right hℓ hg_eq hdℓ
        (hg_cd.differentiable (by norm_num) ℓ)).symm.trans hℓ'⟩
  obtain ⟨g₀, hg₀_cd, hg₀_eq, hg₀_ode, hg₀_d0, hg₀_dℓ⟩ := hslice t₀ ht₀
  have hne_g₀ : g₀ (xₐ 0) ≠ g₀ (x_b 0) := by
    have ha := hg₀_eq (Ioo_subset_Icc_self (mem_openInterval1D_iff.mp hxₐ))
    have hb := hg₀_eq (Ioo_subset_Icc_self (mem_openInterval1D_iff.mp hx_b))
    simp only [unlift1D_apply, ← euclideanFin1EquivReal_apply,
      euclideanFin1EquivReal.symm_apply_apply] at ha hb
    rw [euclideanFin1EquivReal_apply] at ha hb
    rw [← ha, ← hb]; exact hne_x
  have hnz_g₀ : ∃ r ∈ Icc 0 ℓ, g₀ r ≠ 0 := by
    by_cases h : g₀ (xₐ 0) = 0
    · exact ⟨x_b 0, Ioo_subset_Icc_self (mem_openInterval1D_iff.mp hx_b), fun hb0 ↦
        hne_g₀ (h.trans hb0.symm)⟩
    · exact ⟨xₐ 0, Ioo_subset_Icc_self (mem_openInterval1D_iff.mp hxₐ), h⟩
  have heig : SturmLiouville.IsNeumannEigenvalue1D ℓ (d₁ - d₂) 0 (a₁ - a₂) :=
    (SturmLiouville.isNeumannEigenvalue1D_iff_exists ..).mpr ⟨g₀,
      (SturmLiouville.isNeumannEigenpair1D_iff ..).mpr
        ⟨hg₀_cd, fun r _ ↦ hg₀_ode r, hg₀_d0, hg₀_dℓ, hnz_g₀⟩⟩
  rcases (SturmLiouville.isNeumannEigenvalue1D_iff hd hℓ).mp heig with ha0 | ⟨k, hk_pos, ha_eq⟩
  · have hode0 (r : ℝ) : SturmLiouville.advDiffOp1D (d₁ - d₂) 0 0 g₀ r = 0 := by
      have h := hg₀_ode r; rwa [ha0] at h
    have hconst := SturmLiouville.eq_const_of_isNeumannEigenpair1D_zero hd hℓ
      ((SturmLiouville.isNeumannEigenpair1D_iff ..).mpr
        ⟨hg₀_cd, fun r _ ↦ hode0 r, hg₀_d0, hg₀_dℓ, hnz_g₀⟩)
    exact hne_g₀ ((hconst (xₐ 0) (Ioo_subset_Icc_self (mem_openInterval1D_iff.mp hxₐ))).trans
      (hconst (x_b 0) (Ioo_subset_Icc_self (mem_openInterval1D_iff.mp hx_b))).symm)
  · have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk_pos.ne'
    have hk1 : (1 : ℝ) ≤ k := Nat.one_le_cast.mpr hk_pos
    let r₁ : ℝ := ℓ / (3 * k); let r₂ : ℝ := 2 * ℓ / (3 * k)
    have hr₁_oo : r₁ ∈ Ioo 0 ℓ := ⟨by positivity,
      (div_lt_iff₀ (by positivity)).mpr (by nlinarith [show 1 < 3 * (k : ℝ) by nlinarith])⟩
    have hr₂_oo : r₂ ∈ Ioo 0 ℓ := ⟨by positivity,
      (div_lt_iff₀ (by positivity)).mpr (by nlinarith [show 2 < 3 * (k : ℝ) by nlinarith])⟩
    have hfun_eq (t : ℝ) : SturmLiouville.neumannEigenfun1D ℓ (d₁ - d₂) 0 k t =
        ((d₁ - d₂) * k * Real.pi / ℓ) * Real.cos (k * Real.pi * t / ℓ) := by
      rw [SturmLiouville.neumannEigenfun1D_apply, ite_eq_right hk_pos.ne']; simp
    have hne_val : SturmLiouville.neumannEigenfun1D ℓ (d₁ - d₂) 0 k r₁ ≠ 0 := by
      rw [hfun_eq r₁, show (k : ℝ) * Real.pi * r₁ / ℓ = Real.pi / 3 by
          dsimp [r₁]; field_simp [hℓ.ne', hk_ne], Real.cos_pi_div_three]
      positivity
    have hneg_val : SturmLiouville.neumannEigenfun1D ℓ (d₁ - d₂) 0 k r₂ =
        -SturmLiouville.neumannEigenfun1D ℓ (d₁ - d₂) 0 k r₁ := by
      rw [hfun_eq r₁, hfun_eq r₂, show (k : ℝ) * Real.pi * r₁ / ℓ = Real.pi / 3 by
          dsimp [r₁]; field_simp [hℓ.ne', hk_ne],
        show (k : ℝ) * Real.pi * r₂ / ℓ = Real.pi - Real.pi / 3 by
          dsimp [r₂]; field_simp [hℓ.ne', hk_ne]; ring,
        Real.cos_pi_div_three, Real.cos_pi_sub, Real.cos_pi_div_three]
      ring
    have hmode (s) (hs : s ∈ Ioo 0 T) : ∃ α : ℝ, ∀ r ∈ Icc 0 ℓ,
        u (euclideanFin1EquivReal.symm r) s =
          α * SturmLiouville.neumannEigenfun1D ℓ (d₁ - d₂) 0 k r := by
      obtain ⟨g, hg_cd, hg_eq, hg_ode, hg_d0, hg_dℓ⟩ := hslice s hs
      have hval (r) (hr : r ∈ Icc 0 ℓ) : u (euclideanFin1EquivReal.symm r) s = g r := by
        simpa [unlift1D_apply] using hg_eq hr
      by_cases htriv : ∃ z ∈ Icc 0 ℓ, g z ≠ 0
      · have hode (r : ℝ) : SturmLiouville.advDiffOp1D (d₁ - d₂) 0
            (SturmLiouville.dirichletEigenval1D ℓ (d₁ - d₂) 0 k) g r = 0 := by
          rw [← ha_eq]; exact hg_ode r
        have hpair : SturmLiouville.IsNeumannEigenpair1D ℓ (d₁ - d₂) 0
            (SturmLiouville.dirichletEigenval1D ℓ (d₁ - d₂) 0 k) g :=
          (SturmLiouville.isNeumannEigenpair1D_iff ..).mpr
            ⟨hg_cd, fun r _ ↦ hode r, hg_d0, hg_dℓ, htriv⟩
        obtain ⟨α, _, hα⟩ := SturmLiouville.eq_const_mul_neumannEigenfun1D hd hℓ hk_pos hpair
        exact ⟨α, fun r hr ↦ (hval r hr).trans (hα r hr)⟩
      · push Not at htriv
        exact ⟨0, fun r hr ↦ by rw [hval r hr, htriv r hr, zero_mul]⟩
    let y₁ := euclideanFin1EquivReal.symm r₁; let y₂ := euclideanFin1EquivReal.symm r₂
    have hy₁ : y₁ ∈ openInterval1D ℓ := mem_openInterval1D_iff.mpr (by simpa [y₁] using hr₁_oo)
    have hy₂ : y₂ ∈ openInterval1D ℓ := mem_openInterval1D_iff.mpr (by simpa [y₂] using hr₂_oo)
    have hrel (s) (hs : s ∈ Ioo 0 T) : u y₂ s = (-1 : ℝ) * u y₁ s := by
      obtain ⟨α, hα⟩ := hmode s hs
      dsimp [y₁, y₂]
      rw [hα r₁ (Ioo_subset_Icc_self hr₁_oo), hα r₂ (Ioo_subset_Icc_self hr₂_oo), hneg_val]
      ring
    have hu_y₁_ne : u y₁ t₀ ≠ 0 := by
      obtain ⟨α, hα⟩ := hmode t₀ ht₀
      intro h0
      have hy₁_eq := hα r₁ (Ioo_subset_Icc_self hr₁_oo)
      rw [show euclideanFin1EquivReal.symm r₁ = y₁ from rfl, h0] at hy₁_eq
      have hα0 : α = 0 := (mul_eq_zero.mp hy₁_eq.symm).resolve_right hne_val
      have ha0 : u (euclideanFin1EquivReal.symm (xₐ 0)) t₀ = 0 := by
        rw [hα (xₐ 0) (Ioo_subset_Icc_self (mem_openInterval1D_iff.mp hxₐ)), hα0, zero_mul]
      have hb0 : u (euclideanFin1EquivReal.symm (x_b 0)) t₀ = 0 := by
        rw [hα (x_b 0) (Ioo_subset_Icc_self (mem_openInterval1D_iff.mp hx_b)), hα0, zero_mul]
      simp only [← euclideanFin1EquivReal_apply, euclideanFin1EquivReal.symm_apply_apply] at ha0 hb0
      exact hne_x (ha0.trans hb0.symm)
    exact logistic_quad_distortion_ratio_contradiction (c := -1) h₁ h₂ hd.ne' hb₁
      (by norm_num) (by norm_num) hy₁ hy₂ ht₀ hrel hu_y₁_ne

/-- Boundary case $b_1 = b_2 \neq 0$, $d_1 \neq d_2$ under 1D outward-normal Robin BCs
($\sigma > 0$) on `openInterval1D ℓ`: quadratic distortion precludes any non-stationary common
logistic trajectory. -/
theorem logistic_quad_distortion_identifiable_of_robin_1D {ℓ σ T d₁ d₂ a₁ a₂ b₁ : ℝ}
    (hℓ : 0 < ℓ) (hσ : 0 < σ) (hb₁ : b₁ ≠ 0) (hd_ne : d₁ ≠ d₂)
    {u₀ : EuclideanSpace ℝ (Fin 1) → ℝ} {u : EuclideanSpace ℝ (Fin 1) → ℝ → ℝ}
    (h₁ : IsNonlinearRDSol (openInterval1D ℓ) T (robinBC (boundary1D ℓ) (outwardNormal1D ℓ) σ)
      (fun _ z B ↦ logisticReaction B z) d₁ (a₁, b₁) u₀ u)
    (h₂ : IsNonlinearRDSol (openInterval1D ℓ) T (robinBC (boundary1D ℓ) (outwardNormal1D ℓ) σ)
      (fun _ z B ↦ logisticReaction B z) d₂ (a₂, b₁) u₀ u)
    (hut : ∃ x₀ ∈ openInterval1D ℓ, ∃ t₀ ∈ Ioo 0 T, deriv (u x₀) t₀ ≠ 0) : False := by
  wlog hd_lt : d₂ < d₁ generalizing d₁ d₂ a₁ a₂
  · exact this hd_ne.symm h₂ h₁ (lt_of_le_of_ne (le_of_not_gt hd_lt) hd_ne)
  have hd : 0 < d₁ - d₂ := sub_pos.mpr hd_lt
  obtain ⟨x₀, hx₀, t₀, ht₀, hderiv_ne⟩ := hut
  have hs₀_ex : ∃ s₀ ∈ Ioo 0 T, u x₀ s₀ ≠ 0 := by
    by_contra! hall
    exact hderiv_ne (nonlinear_deriv_zero_of_const_Ioo' ht₀ fun s hs ↦
      (hall s hs).trans (hall t₀ ht₀).symm)
  obtain ⟨s₀, hs₀, hu_s₀⟩ := hs₀_ex
  have hslice (s) (hs : s ∈ Ioo 0 T) : ∃ g : ℝ → ℝ, ContDiff ℝ 2 g ∧
      Set.EqOn (unlift1D fun y ↦ u y s) g (Icc 0 ℓ) ∧
      (∀ r : ℝ, SturmLiouville.advDiffOp1D (d₁ - d₂) 0 (a₁ - a₂) g r = 0) ∧
      g 0 - σ * deriv g 0 = 0 ∧ g ℓ + σ * deriv g ℓ = 0 := by
    obtain ⟨g, hg_cd, hg_eq, hg_ode, hbc⟩ :=
      logistic_quad_distortion_slice_extend hℓ hd h₁ h₂ hs
    obtain ⟨⟨hd0, h0⟩, ⟨hdℓ, hℓ'⟩⟩ := (robinBC_outward_lift1D_iff hℓ σ _).mp hbc
    have hg0 : g 0 - σ * deriv g 0 = 0 := by
      rw [← hg_eq ⟨le_rfl, hℓ.le⟩,
        ← deriv_eq_of_eqOn_Icc_left hℓ hg_eq (hd0 hσ.ne') (hg_cd.differentiable (by norm_num) 0)]
      exact h0
    have hgℓ : g ℓ + σ * deriv g ℓ = 0 := by
      rw [← hg_eq ⟨hℓ.le, le_rfl⟩,
        ← deriv_eq_of_eqOn_Icc_right hℓ hg_eq (hdℓ hσ.ne') (hg_cd.differentiable (by norm_num) ℓ)]
      exact hℓ'
    exact ⟨g, hg_cd, hg_eq, hg_ode, hg0, hgℓ⟩
  obtain ⟨g₀, hg₀_cd, hg₀_eq, hg₀_ode, hg₀_0, hg₀_ℓ⟩ := hslice s₀ hs₀
  let r₁ : ℝ := x₀ 0
  have hr₁_oo : r₁ ∈ Ioo 0 ℓ := mem_openInterval1D_iff.mp hx₀
  have hg₀_r₁ : g₀ r₁ ≠ 0 := by
    rw [← hg₀_eq (Ioo_subset_Icc_self hr₁_oo), unlift1D_apply]
    dsimp only [r₁]
    rw [← euclideanFin1EquivReal_apply x₀, euclideanFin1EquivReal.symm_apply_apply]
    exact hu_s₀
  have hpair₀ : SturmLiouville.IsRobinEigenpair1D ℓ σ (d₁ - d₂) 0 (a₁ - a₂) g₀ :=
    (SturmLiouville.isRobinEigenpair1D_iff ..).mpr
      ⟨hg₀_cd, fun r _ ↦ hg₀_ode r, hg₀_0, hg₀_ℓ, r₁, Ioo_subset_Icc_self hr₁_oo, hg₀_r₁⟩
  have ha_pos : 0 < a₁ - a₂ := SturmLiouville.pos_of_isRobinEigenvalue1D hℓ hσ hd
    ((SturmLiouville.isRobinEigenvalue1D_iff ..).mpr ⟨g₀, hpair₀⟩)
  have hopen_nz : IsOpen (Ioo 0 ℓ ∩ g₀ ⁻¹' {0}ᶜ) :=
    isOpen_Ioo.inter (isOpen_compl_singleton.preimage hg₀_cd.continuous)
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.mem_nhds_iff.mp
    (hopen_nz.mem_nhds ⟨hr₁_oo, by simpa using hg₀_r₁⟩)
  have hr₂_ex : ∃ r₂ ∈ Metric.ball r₁ δ, g₀ r₂ ≠ g₀ r₁ := by
    by_contra! hconst
    have hd1 : deriv g₀ =ᶠ[nhds r₁] 0 := by
      filter_upwards [Metric.ball_mem_nhds r₁ hδ_pos] with r hr
      exact ((hasDerivAt_const r (g₀ r₁)).congr_of_eventuallyEq
        (eventually_of_mem (Metric.isOpen_ball.mem_nhds hr) hconst) :
        HasDerivAt g₀ 0 r).deriv
    have hid2 : iteratedDeriv 2 g₀ r₁ = 0 := by
      rw [iteratedDeriv_succ, iteratedDeriv_one, hd1.deriv_eq]; simp
    have hode := hg₀_ode r₁
    rw [SturmLiouville.advDiffOp1D_apply, hid2, mul_zero, zero_mul, zero_add, zero_add] at hode
    exact mul_ne_zero ha_pos.ne' hg₀_r₁ hode
  obtain ⟨r₂, hr₂_ball, hr₂_ne⟩ := hr₂_ex
  have hr₂_oo : r₂ ∈ Ioo 0 ℓ := (hδ hr₂_ball).1
  have hg₀_r₂ : g₀ r₂ ≠ 0 := by simpa using (hδ hr₂_ball).2
  let y₁ := euclideanFin1EquivReal.symm r₁; let y₂ := euclideanFin1EquivReal.symm r₂
  have hy₁ : y₁ ∈ openInterval1D ℓ := mem_openInterval1D_iff.mpr (by simpa [y₁] using hr₁_oo)
  have hy₂ : y₂ ∈ openInterval1D ℓ := mem_openInterval1D_iff.mpr (by simpa [y₂] using hr₂_oo)
  let c : ℝ := g₀ r₂ / g₀ r₁
  have hc0 : c ≠ 0 := div_ne_zero hg₀_r₂ hg₀_r₁
  have hc1 : c ≠ 1 := fun h1 ↦ hr₂_ne (div_eq_one_iff_eq hg₀_r₁ |>.mp h1)
  have hrel (s) (hs : s ∈ Ioo 0 T) : u y₂ s = c * u y₁ s := by
    obtain ⟨g, hg_cd, hg_eq, hg_ode, hg0, hgℓ⟩ := hslice s hs
    have hval (r) (hr : r ∈ Icc 0 ℓ) : u (euclideanFin1EquivReal.symm r) s = g r := by
      simpa [unlift1D_apply] using hg_eq hr
    have hval₀ (r) (hr : r ∈ Icc 0 ℓ) : u (euclideanFin1EquivReal.symm r) s₀ = g₀ r := by
      simpa [unlift1D_apply] using hg₀_eq hr
    by_cases htriv : ∃ z ∈ Icc 0 ℓ, g z ≠ 0
    · have hpair : SturmLiouville.IsRobinEigenpair1D ℓ σ (d₁ - d₂) 0 (a₁ - a₂) g :=
        (SturmLiouville.isRobinEigenpair1D_iff ..).mpr
          ⟨hg_cd, fun r _ ↦ hg_ode r, hg0, hgℓ, htriv⟩
      obtain ⟨α, hα⟩ := SturmLiouville.exists_smul_eq_of_isRobinEigenpair1D hℓ hd hpair₀ hpair
      dsimp [y₁, y₂]
      rw [hval r₁ (Ioo_subset_Icc_self hr₁_oo), hval r₂ (Ioo_subset_Icc_self hr₂_oo),
        hα r₁ (Ioo_subset_Icc_self hr₁_oo), hα r₂ (Ioo_subset_Icc_self hr₂_oo)]
      dsimp [c]; field_simp [hg₀_r₁]
    · push Not at htriv
      dsimp [y₁, y₂]
      rw [hval r₁ (Ioo_subset_Icc_self hr₁_oo), hval r₂ (Ioo_subset_Icc_self hr₂_oo),
        htriv r₁ (Ioo_subset_Icc_self hr₁_oo), htriv r₂ (Ioo_subset_Icc_self hr₂_oo), mul_zero]
  have hu_y₁_s₀ : u y₁ s₀ ≠ 0 := by
    have h := hg₀_eq (Ioo_subset_Icc_self hr₁_oo)
    rw [unlift1D_apply] at h
    change u y₁ s₀ = g₀ r₁ at h
    rw [h]; exact hg₀_r₁
  exact logistic_quad_distortion_ratio_contradiction h₁ h₂ hd.ne' hb₁ hc0 hc1 hy₁ hy₂ hs₀ hrel
    hu_y₁_s₀

/-- Boundary case $b_1 = b_2 \neq 0$, $d_1 \neq d_2$ under $L$-periodic BCs ($L > 0$) on
$\mathbb{R}^1$: quadratic distortion precludes any spatially nonconstant common logistic trajectory
(no $u_t \not\equiv 0$ assumption needed). -/
theorem logistic_quad_distortion_identifiable_of_periodic_1D {L T d₁ d₂ a₁ a₂ b₁ : ℝ}
    (hL : 0 < L) (hb₁ : b₁ ≠ 0) (hd_ne : d₁ ≠ d₂)
    {u₀ : EuclideanSpace ℝ (Fin 1) → ℝ} {u : EuclideanSpace ℝ (Fin 1) → ℝ → ℝ}
    (h₁ : IsNonlinearRDSol univ T (periodicBC (fun _ : Fin 1 ↦ L))
      (fun _ z B ↦ logisticReaction B z) d₁ (a₁, b₁) u₀ u)
    (h₂ : IsNonlinearRDSol univ T (periodicBC (fun _ : Fin 1 ↦ L))
      (fun _ z B ↦ logisticReaction B z) d₂ (a₂, b₁) u₀ u)
    (hnonconst : ∃ t₀ ∈ Ioo 0 T, ∃ x₁ x₂ : EuclideanSpace ℝ (Fin 1), u x₁ t₀ ≠ u x₂ t₀) :
    False := by
  wlog hd_lt : d₂ < d₁ generalizing d₁ d₂ a₁ a₂
  · exact this hd_ne.symm h₂ h₁ (lt_of_le_of_ne (le_of_not_gt hd_lt) hd_ne)
  have hd : 0 < d₁ - d₂ := sub_pos.mpr hd_lt
  obtain ⟨t₀, ht₀, xₐ, x_b, hne_x⟩ := hnonconst
  let κ : ℝ := L / (2 * Real.pi)
  have hκ : 0 < κ := div_pos hL (by positivity)
  let Φ : ℝ → ℝ → ℝ := fun s θ ↦ unlift1D (fun y ↦ u y s) (κ * θ)
  have hΦ_props (s) (hs : s ∈ Ioo 0 T) : ContDiff ℝ 2 (Φ s) ∧
      Function.Periodic (Φ s) (2 * Real.pi) ∧
      ∀ θ : ℝ, SturmLiouville.advDiffOp1D (d₁ - d₂) 0 (κ ^ 2 * (a₁ - a₂)) (Φ s) θ = 0 := by
    have hker := logistic_quad_distortion_ker_slice h₁ h₂ hs fun x _ ↦ by
      simp [ellipticOp_apply]
    rw [memEllipticKer_iff] at hker
    let φ : ℝ → ℝ := unlift1D fun y ↦ u y s
    have hφ_cd : ContDiff ℝ 2 φ := contDiff_lift1D_iff.mp (by
      rw [lift1D_unlift1D]; exact contDiffOn_univ.mp hker.2.1)
    have hφ_per : Function.Periodic φ L :=
      (periodicBC_lift1D_iff L φ).mp (by rw [lift1D_unlift1D]; exact hker.2.2.1)
    have hφ_ode : ∀ r : ℝ, -(d₁ - d₂) * iteratedDeriv 2 φ r = (a₁ - a₂) * φ r := fun r ↦ by
      let x := euclideanFin1EquivReal.symm r
      have hx := hker.2.2.2 x (mem_univ _)
      have hparam_eq : (d₁ - d₂, (0 : EuclideanSpace ℝ (Fin 1)), a₁ - a₂) =
          param1D (d₁ - d₂) 0 (a₁ - a₂) := by
        refine Prod.ext (param1D_fst ..).symm (Prod.ext ?_ (param1D_growth ..).symm)
        ext i; fin_cases i; exact (param1D_drift_zero ..).symm
      rw [hparam_eq, ← lift1D_unlift1D (fun y ↦ u y s), ellipticOp_param1D_lift1D,
        SturmLiouville.advDiffOp1D_apply, zero_mul, add_zero] at hx
      change (d₁ - d₂) * iteratedDeriv 2 φ (x 0) + (a₁ - a₂) * φ (x 0) = 0 at hx
      have hx0 : x 0 = r := euclideanFin1EquivReal_symm_apply r 0
      rw [hx0] at hx; linarith
    have hΦ_d1 : deriv (Φ s) = fun θ : ℝ ↦ κ * deriv φ (κ * θ) := funext fun θ ↦ by
      have hd_in : HasDerivAt (fun t : ℝ ↦ κ * t) κ θ := by
        simpa only [mul_one] using (hasDerivAt_id' θ).const_mul κ
      exact ((hφ_cd.differentiable (by norm_num) (κ * θ)).hasDerivAt.comp θ hd_in).congr_deriv
        (mul_comm _ _) |>.deriv
    have hΦ_d2 (θ : ℝ) : iteratedDeriv 2 (Φ s) θ = κ ^ 2 * iteratedDeriv 2 φ (κ * θ) := by
      rw [iteratedDeriv_succ, iteratedDeriv_one, hΦ_d1]
      have hd_in : HasDerivAt (fun t : ℝ ↦ κ * t) κ θ := by
        simpa only [mul_one] using (hasDerivAt_id' θ).const_mul κ
      have hd_φ' : HasDerivAt (deriv φ) (iteratedDeriv 2 φ (κ * θ)) (κ * θ) := by
        rw [iteratedDeriv_succ, iteratedDeriv_one]
        exact ((hφ_cd.deriv' (n := 1)).differentiable one_ne_zero (κ * θ)).hasDerivAt
      have hd_rhs := ((hd_φ'.comp θ hd_in).const_mul κ).deriv
      change deriv (fun y ↦ κ * deriv φ (κ * y)) θ = _ at hd_rhs
      rw [hd_rhs]; ring
    refine ⟨hφ_cd.comp (contDiff_const.mul contDiff_id), fun θ ↦ ?_, fun θ ↦ ?_⟩
    · dsimp [Φ, φ]
      rw [show κ * (θ + 2 * Real.pi) = κ * θ + L by dsimp [κ]; field_simp [Real.pi_ne_zero]]
      exact hφ_per (κ * θ)
    · rw [SturmLiouville.advDiffOp1D_apply, hΦ_d2 θ, zero_mul, add_zero]
      have h' := congrArg (κ ^ 2 * ·) (hφ_ode (κ * θ))
      dsimp only [Φ, φ] at h' ⊢; linarith
  obtain ⟨hΦ₀_cd, hΦ₀_per, hΦ₀_ode⟩ := hΦ_props t₀ ht₀
  have hΦ₀_nonconst : ∃ θ : ℝ, Φ t₀ θ ≠ Φ t₀ 0 := by
    by_contra! hconst
    have hx_val (x : EuclideanSpace ℝ (Fin 1)) : u x t₀ = Φ t₀ (x 0 / κ) := by
      dsimp [Φ]
      rw [unlift1D_apply, mul_div_cancel₀ _ hκ.ne', ← euclideanFin1EquivReal_apply x,
        euclideanFin1EquivReal.symm_apply_apply]
    exact hne_x (by rw [hx_val xₐ, hx_val x_b, hconst (xₐ 0 / κ), hconst (x_b 0 / κ)])
  have hΦ₀_nz : ∃ θ : ℝ, Φ t₀ θ ≠ 0 := by
    by_contra! hz
    obtain ⟨θ, hne⟩ := hΦ₀_nonconst
    exact hne ((hz θ).trans (hz 0).symm)
  have heig : SturmLiouville.IsPeriodicEigenvalue1D (2 * Real.pi) (d₁ - d₂) 0
      (κ ^ 2 * (a₁ - a₂)) :=
    (SturmLiouville.isPeriodicEigenvalue1D_iff ..).mpr ⟨Φ t₀,
      (SturmLiouville.isPeriodicEigenpair1D_iff ..).mpr ⟨hΦ₀_cd, hΦ₀_per, hΦ₀_ode, hΦ₀_nz⟩⟩
  obtain ⟨k, hk_eq⟩ := (SturmLiouville.isPeriodicEigenvalue1D_noDrift_iff hd).mp heig
  rcases Nat.eq_or_lt_of_le (Nat.zero_le k) with rfl | hk_pos
  · simp only [CharP.cast_eq_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      mul_zero] at hk_eq
    have hconst := SturmLiouville.eq_const_of_isPeriodicEigenpair1D_zero (by positivity) hd
      ((SturmLiouville.isPeriodicEigenpair1D_iff ..).mpr
        ⟨hΦ₀_cd, hΦ₀_per, fun θ ↦ by simpa [hk_eq] using hΦ₀_ode θ, hΦ₀_nz⟩)
    obtain ⟨θ, hne⟩ := hΦ₀_nonconst
    exact hne (hconst θ)
  · have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk_pos.ne'
    have hanti (s) (hs : s ∈ Ioo 0 T) (θ : ℝ) : Φ s (θ + Real.pi / k) = -Φ s θ := by
      by_cases hnz : ∃ η : ℝ, Φ s η ≠ 0
      · obtain ⟨hcd, hper, hode⟩ := hΦ_props s hs
        obtain ⟨α, β, _, hform⟩ := SturmLiouville.exists_cos_sin_of_isPeriodicEigenpair1D hd hk_pos
          ((SturmLiouville.isPeriodicEigenpair1D_iff ..).mpr
            ⟨hcd, hper, fun r ↦ by simpa [hk_eq] using hode r, hnz⟩)
        rw [hform (θ + Real.pi / k), hform θ, mul_add, mul_div_cancel₀ _ hk_ne,
          Real.cos_add_pi, Real.sin_add_pi]
        ring
      · push Not at hnz; rw [hnz (θ + Real.pi / k), hnz θ, neg_zero]
    obtain ⟨α₀, β₀, hαβ₀, hform₀⟩ := SturmLiouville.exists_cos_sin_of_isPeriodicEigenpair1D hd
      hk_pos ((SturmLiouville.isPeriodicEigenpair1D_iff ..).mpr
        ⟨hΦ₀_cd, hΦ₀_per, fun r ↦ by simpa [hk_eq] using hΦ₀_ode r, hΦ₀_nz⟩)
    let θ₁ : ℝ := if α₀ ≠ 0 then 0 else Real.pi / (2 * k)
    have hΦ₀_θ₁ : Φ t₀ θ₁ ≠ 0 := by
      rcases eq_or_ne α₀ 0 with rfl | hα_ne
      · have hβ_ne : β₀ ≠ 0 := hαβ₀.resolve_left (not_not.mpr rfl)
        have hθ₁ : θ₁ = Real.pi / (2 * k) := ite_eq_right (not_not.mpr rfl)
        rw [hθ₁, hform₀, show (k : ℝ) * (Real.pi / (2 * k)) = Real.pi / 2 by field_simp [hk_ne],
          Real.cos_pi_div_two, Real.sin_pi_div_two]
        simpa using hβ_ne
      · have hθ₁ : θ₁ = 0 := ite_eq_left hα_ne
        rw [hθ₁, hform₀]; simpa using hα_ne
    let y₁ := euclideanFin1EquivReal.symm (κ * θ₁)
    let y₂ := euclideanFin1EquivReal.symm (κ * (θ₁ + Real.pi / k))
    have hrel (s) (hs : s ∈ Ioo 0 T) : u y₂ s = (-1 : ℝ) * u y₁ s := by
      have ha := hanti s hs θ₁
      dsimp [Φ] at ha
      rw [unlift1D_apply, unlift1D_apply] at ha
      dsimp [y₁, y₂]; linarith
    have hu_y₁ : u y₁ t₀ ≠ 0 := by
      dsimp [y₁, Φ] at hΦ₀_θ₁ ⊢
      rw [unlift1D_apply] at hΦ₀_θ₁
      exact hΦ₀_θ₁
    exact logistic_quad_distortion_ratio_contradiction h₁ h₂ hd.ne' hb₁ (by norm_num) (by norm_num)
      (mem_univ y₁) (mem_univ y₂) ht₀ hrel hu_y₁

/-- Spatially homogeneous logistic ODE solution $y(t) = 1 / (1 + \mathrm{e}^{-t})$ showing $d$
is non-identifiable when $b_1 = b_2 = 1$ under Neumann and periodic BCs ($d_1 = 1 \neq 2 = d_2$). -/
theorem logistic_neumann_periodic_const_nonidentifiable_counterexample {n : ℕ}
    (Ω dΩ : Set (EuclideanSpace ℝ (Fin n))) (hΩ : Ω.Nonempty)
    (ν : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (periods : Fin n → ℝ)
    {T : ℝ} (hT : 0 < T) :
    let y : ℝ → ℝ := fun t ↦ 1 / (1 + Real.exp (-t))
    let u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ := fun _ t ↦ y t
    let u₀ : EuclideanSpace ℝ (Fin n) → ℝ := fun _ ↦ y 0
    (∀ t : ℝ, 0 < y t ∧ y t < 1 ∧ HasDerivAt y (y t - y t ^ 2) t ∧ 0 < deriv y t) ∧
    (∃ x₀ ∈ Ω, ∃ t₀ ∈ Ioo 0 T, deriv (u x₀) t₀ ≠ 0) ∧
    (∀ d : ℝ,
      IsNonlinearRDSol Ω T (neumannBC dΩ ν) (fun _ z B ↦ logisticReaction B z) d (1, 1) u₀ u ∧
      IsNonlinearRDSol univ T (periodicBC periods)
        (fun _ z B ↦ logisticReaction B z) d (1, 1) u₀ u) ∧ ((1 : ℝ) ≠ 2) := by
  dsimp only; let y : ℝ → ℝ := fun t ↦ 1 / (1 + Real.exp (-t))
  have hy (t : ℝ) : 0 < y t ∧ y t < 1 ∧ HasDerivAt y (y t - y t ^ 2) t ∧ 0 < deriv y t := by
    have hden : 0 < 1 + Real.exp (-t) := by linarith [Real.exp_pos (-t)]
    have hd_exp : HasDerivAt (fun s : ℝ ↦ 1 + Real.exp (-s)) (-Real.exp (-t)) t :=
      ((hasDerivAt_const t (1 : ℝ)).add ((Real.hasDerivAt_exp (-t)).comp t
        (hasDerivAt_id t).neg)).congr_deriv (by ring)
    have hd_y : HasDerivAt y (y t - y t ^ 2) t :=
      ((hasDerivAt_const t (1 : ℝ)).div hd_exp hden.ne').congr_deriv
        (by dsimp [y]; field_simp [hden.ne']; ring)
    have hy0 : 0 < y t := div_pos zero_lt_one hden
    have hy1 : y t < 1 := (div_lt_one hden).mpr (by linarith [Real.exp_pos (-t)])
    exact ⟨hy0, hy1, hd_y, by rw [hd_y.deriv]; nlinarith⟩
  have hy_cont : Continuous y := continuous_iff_continuousAt.mpr fun t ↦ (hy t).2.2.1.continuousAt
  obtain ⟨x₀, hx₀⟩ := hΩ
  refine ⟨hy, ⟨x₀, hx₀, T / 2, ⟨half_pos hT, half_lt_self hT⟩, (hy (T / 2)).2.2.2.ne'⟩,
    fun d ↦ ?_, by norm_num⟩
  have hcu (S : Set (EuclideanSpace ℝ (Fin n))) :
      ContinuousOn (Function.uncurry fun (_ : EuclideanSpace ℝ (Fin n)) t ↦ y t)
        (closure S ×ˢ Ico 0 T) :=
    (hy_cont.comp continuous_snd).continuousOn
  have hpde (S : Set (EuclideanSpace ℝ (Fin n))) (x) (_ : x ∈ S) (t) (_ : t ∈ Ioo 0 T) :
      HasDerivAt y (d * Δ (fun _ : EuclideanSpace ℝ (Fin n) ↦ y t) x +
        logisticReaction (1, 1) (y t)) t :=
    (hy t).2.2.1.congr_deriv <| by rw [laplacian_const]; simp [logisticReaction_apply]
  have hic (S : Set (EuclideanSpace ℝ (Fin n))) (x) (_ : x ∈ closure S) :
      y 0 = y 0 ∧ ContinuousWithinAt y (Ici 0) 0 :=
    ⟨rfl, (hy 0).2.2.1.continuousAt.continuousWithinAt⟩
  exact ⟨(isNonlinearRDSol_iff ..).mpr ⟨hcu Ω, fun _ _ ↦ ⟨continuousOn_const, contDiffOn_const⟩,
      hpde Ω, fun _ _ ↦ (neumannBC_iff _ _ _).mpr fun _ _ ↦
        ⟨differentiableAt_const _, by simp [gradient_fun_const]⟩, hic Ω⟩,
    (isNonlinearRDSol_iff ..).mpr ⟨hcu univ, fun _ _ ↦ ⟨continuousOn_const, contDiffOn_const⟩,
      hpde univ, fun _ _ ↦ (periodicBC_iff _ _).mpr fun _ _ ↦ rfl, hic univ⟩⟩

/-- Sign-changing periodic Hamiltonian non-uniqueness witness: on unconstrained $P$-periodic
profiles on $\mathbb{R}^1$, $(1, (1, 1)) \in \mathcal{A}_{\mathrm{NI}}$. -/
theorem logistic_periodic_signChanging_nonunique_witness :
    ∃ P > 0, let bc := periodicBC (fun _ : Fin 1 ↦ P)
      let adm : Set (EuclideanSpace ℝ (Fin 1) → ℝ) := Set.univ
      (1, ((1 : ℝ), (1 : ℝ))) ∈
        nonlinearContinuousSet univ bc adm (fun _ z B ↦ logisticReaction B z) := by
  obtain ⟨ψ, P, hP_pos, _, _, _, _, _, _, _, _, htrans, hcont_joint, hdistinct⟩ :=
    SemilinearElliptic.exists_signChanging_periodic_logistic_solution
  refine ⟨P, hP_pos, ?_⟩
  let bc := periodicBC (fun _ : Fin 1 ↦ P)
  let adm : Set (EuclideanSpace ℝ (Fin 1) → ℝ) := Set.univ
  let f := fun (_ : EuclideanSpace ℝ (Fin 1)) z B ↦ logisticReaction B z
  let γ : ℝ → auxNonlinearSolProfiles univ bc adm f 1 (1, 1) := fun θ ↦
    ⟨fun x ↦ ψ (x.1 0 - θ), mem_auxNonlinearSolProfiles_iff.mpr (by
      obtain ⟨hcd, hper, hpde⟩ := htrans θ
      let Ψ : EuclideanSpace ℝ (Fin 1) → ℝ := lift1D (fun r ↦ ψ (r - θ))
      have hΨ_cd : ContDiff ℝ 2 Ψ := contDiff_lift1D_iff.mpr hcd
      have hΨ_pde : ∀ y ∈ (univ : Set (EuclideanSpace ℝ (Fin 1))),
          -(1 : ℝ) * Δ Ψ y = f y (Ψ y) (1, 1) := fun y _ ↦ by
        have hop := ellipticOp_param1D_lift1D 1 0 0 (fun r ↦ ψ (r - θ)) y
        have hdrift : (param1D 1 0 0).2.1 = 0 := by
          ext i; fin_cases i; exact param1D_drift_zero 1 0 0 0
        rw [ellipticOp_apply, param1D_fst, hdrift, param1D_growth] at hop
        simp only [one_mul, inner_zero_left, add_zero, zero_mul,
          SturmLiouville.advDiffOp1D_apply] at hop
        change -(1 : ℝ) * Δ Ψ y = f y (Ψ y) (1, 1)
        rw [hop]; simp only [f, logisticReaction_apply, Ψ, lift1D_apply]
        linarith [hpde (y 0)]
      exact ⟨Ψ, mem_univ _, (isAuxNonlinearEllipticSol_iff ..).mpr
        ⟨hΨ_cd.continuous.continuousOn, hΨ_cd.contDiffOn,
          (periodicBC_lift1D_iff P (fun r ↦ ψ (r - θ))).mpr hper, hΨ_pde⟩,
        fun x ↦ (lift1D_apply (fun r ↦ ψ (r - θ)) x.1).symm⟩)⟩
  have hγ_cont : Continuous γ := Continuous.subtype_mk
    (continuous_pi fun _ ↦ hcont_joint.comp (Continuous.prodMk continuous_id continuous_const)) _
  have hγ_ne : γ 0 ≠ γ (P / 2) := fun heq ↦ hdistinct 0 ⟨le_rfl, hP_pos⟩ (P / 2)
    ⟨(half_pos hP_pos).le, half_lt_self hP_pos⟩ (half_pos hP_pos).ne <| funext fun r ↦ by
      simpa [γ] using congrFun (congrArg Subtype.val heq)
        ⟨euclideanFin1EquivReal.symm r, mem_univ _⟩
  rw [mem_nonlinearContinuousSet_iff]
  refine ⟨zero_le_one,
    fun hR ↦ hγ_ne (Subtype.ext ((mem_nonlinearUniqueSet_iff.mp hR).2 (γ 0).2 (γ (P / 2)).2)),
    fun hAI ↦ ?_⟩
  have _hdisc : DiscreteTopology (auxNonlinearSolProfiles univ bc adm f 1 (1, 1)) :=
    (mem_nonlinearDiscreteSet_iff.mp hAI).2.2
  exact hγ_ne (hγ_cont.isConst_of_preconnectedSpace 0 (P / 2))

/-- Positive periodic superlinear non-uniqueness witness ($d = 1, a = -1, b = -1 < 0$). -/
theorem logistic_periodic_pos_superlinear_nonunique_witness :
    ∃ (ψ_pos : ℝ → ℝ) (P : ℝ), 0 < P ∧ ContDiff ℝ 2 ψ_pos ∧ (∀ x : ℝ, 0 < ψ_pos x) ∧
      Function.Periodic ψ_pos P ∧
      (∀ x : ℝ, -(1 : ℝ) * iteratedDeriv 2 ψ_pos x = logisticReaction (-1, -1) (ψ_pos x)) ∧
      (∀ θ₁ ∈ Ico 0 P, ∀ θ₂ ∈ Ico 0 P, θ₁ ≠ θ₂ →
        (fun x ↦ ψ_pos (x - θ₁)) ≠ (fun x ↦ ψ_pos (x - θ₂))) := by
  obtain ⟨ψ, P, hP, hcd, hpos, hpde, hper, hdist⟩ :=
    SemilinearElliptic.exists_pos_periodic_superlinear_logistic_solution
  exact ⟨ψ, P, hP, hcd, hpos, hper,
    fun x ↦ by rw [logisticReaction_apply]; linarith [hpde x], hdist⟩

/-- Constant steady-state ratio verification for $-d \psi'' = m \psi - b \psi^2$: $\psi \equiv C$
solves iff $C = 0$ or $b C = m$, giving $\psi \equiv 2 = m / b$ (refuting $1 / 2$) at $m = 2,
b = 1$. -/
theorem hetero_logistic_const_steady_state_ratio :
    (∀ d m b C : ℝ,
      (∀ x : ℝ, -d * iteratedDeriv 2 (fun _ : ℝ ↦ C) x = m * C - b * C ^ 2) ↔ C = 0 ∨ b * C = m) ∧
    (∀ ψ : ℝ → ℝ, ContDiff ℝ 2 ψ → (∀ x ∈ Icc 0 Real.pi, 0 ≤ ψ x) →
      (∃ x₀ ∈ Ioo 0 Real.pi, ψ x₀ ≠ 0) →
      (∀ x ∈ Icc 0 Real.pi, -(1 : ℝ) * iteratedDeriv 2 ψ x = 2 * ψ x - 1 * ψ x ^ 2) →
      (deriv ψ 0 = 0 ∧ deriv ψ Real.pi = 0) → ∀ x ∈ Icc 0 Real.pi, ψ x = 2) ∧
    ¬ (∀ x ∈ Icc 0 Real.pi,
      -(1 : ℝ) * iteratedDeriv 2 (fun _ : ℝ ↦ (1 / 2 : ℝ)) x =
        2 * (1 / 2 : ℝ) - 1 * (1 / 2 : ℝ) ^ 2) :=
  ⟨SemilinearElliptic.const_logistic_steady_state_iff,
    SemilinearElliptic.logistic_1d_const_steady_state_witness.2.1,
    SemilinearElliptic.logistic_1d_const_steady_state_witness.2.2⟩

private lemma logistic_ode_eq_on_Icc {α b₁ t₀ δ : ℝ} (hδ : 0 ≤ δ)
    {y z : ℝ → ℝ} (hy_cont : ContinuousOn y (Icc t₀ (t₀ + δ)))
    (hz_cont : ContinuousOn z (Icc t₀ (t₀ + δ)))
    (hy_deriv : ∀ t ∈ Icc t₀ (t₀ + δ), HasDerivAt y (α * y t - b₁ * y t ^ 2) t)
    (hz_deriv : ∀ t ∈ Icc t₀ (t₀ + δ), HasDerivAt z (α * z t - b₁ * z t ^ 2) t)
    (hinit : y t₀ = z t₀) :
    ∀ t ∈ Icc t₀ (t₀ + δ), y t = z t := by
  let g : ℝ → ℝ := fun t ↦ y t - z t
  let g' : ℝ → ℝ := fun t ↦ (α - b₁ * (y t + z t)) * g t
  have hg_deriv : ∀ t ∈ Icc t₀ (t₀ + δ), HasDerivWithinAt g (g' t) (Icc t₀ (t₀ + δ)) t :=
    fun t ht ↦ (((hy_deriv t ht).sub (hz_deriv t ht)).congr_deriv
      (by dsimp [g, g']; ring)).hasDerivWithinAt
  have hcoeff_cont : ContinuousOn (fun t ↦ |α - b₁ * (y t + z t)|) (Icc t₀ (t₀ + δ)) :=
    (continuousOn_const.sub (continuousOn_const.mul (hy_cont.add hz_cont))).abs
  obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn hcoeff_cont
  have hbound : ∀ t ∈ Icc t₀ (t₀ + δ), ‖g' t‖ ≤ K * ‖g t‖ + 0 := fun t ht ↦ by
    have hKt : |α - b₁ * (y t + z t)| ≤ K := by simpa [Real.norm_eq_abs] using hK t ht
    rw [Real.norm_eq_abs, Real.norm_eq_abs, add_zero]
    calc |g' t| = |α - b₁ * (y t + z t)| * |g t| := abs_mul _ _
      _ ≤ K * |g t| := mul_le_mul_of_nonneg_right hKt (abs_nonneg _)
  have hinit' : ‖g t₀‖ ≤ 0 := by simp [g, hinit]
  intro t ht
  have hgr := TauCeti.norm_le_gronwallBound_of_norm_derivWithin_le
    ⟨le_rfl, by linarith⟩ hg_deriv hinit' hbound t ht
  rw [gronwallBound_ε0_δ0] at hgr
  exact sub_eq_zero.mp (norm_le_zero_iff.mp hgr)

/-- General $n$D quadratic-distortion gradient vanishing ($b_1 = b_2 \neq 0$, $d_1 \neq d_2$):
on any open $\Omega \subseteq \mathbb{R}^n$, any shared classical logistic trajectory satisfies
$\nabla_x u(x, t) = 0$ and $(a_1 - a_2)\, u(x, t) = 0$ everywhere on $\Omega \times (0, T)$. -/
theorem logistic_quad_distortion_grad_zero_nD {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ_open : IsOpen Ω) {T d₁ d₂ a₁ a₂ b₁ : ℝ}
    {bc : (EuclideanSpace ℝ (Fin n) → ℝ) → Prop} (hb₁ : b₁ ≠ 0) (hd_ne : d₁ ≠ d₂)
    {u₀ : EuclideanSpace ℝ (Fin n) → ℝ} {u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (h₁ : IsNonlinearRDSol Ω T bc (fun _ z B ↦ logisticReaction B z) d₁ (a₁, b₁) u₀ u)
    (h₂ : IsNonlinearRDSol Ω T bc (fun _ z B ↦ logisticReaction B z) d₂ (a₂, b₁) u₀ u)
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ Ω) {t₀ : ℝ} (ht₀ : t₀ ∈ Ioo 0 T) :
    ∇ (fun y ↦ u y t₀) x₀ = 0 ∧ (a₁ - a₂) * u x₀ t₀ = 0 := by
  have hd_sub : d₁ - d₂ ≠ 0 := sub_ne_zero.mpr hd_ne
  let lam : ℝ := (a₁ - a₂) / (d₁ - d₂)
  let α : ℝ := a₁ - d₁ * lam
  have hlap : ∀ x ∈ Ω, ∀ t ∈ Ioo 0 T, Δ (fun y ↦ u y t) x = -lam * u x t := by
    intro x hx t ht
    have haux := ((isAuxNonlinearEllipticSol_iff ..).mp
      (auxNonlinearEllipticSol_slice_of_common_sol isLinearInParam_logisticReaction h₁ h₂ ht)).2.2.2
      x hx
    simp only [Prod.fst_sub, Prod.snd_sub, logisticReaction_apply, sub_self, zero_mul,
      sub_zero] at haux
    dsimp only [lam]; field_simp [hd_sub]; linarith
  have hode : ∀ x ∈ Ω, ∀ t ∈ Ioo 0 T,
      HasDerivAt (u x) (α * u x t - b₁ * (u x t) ^ 2) t := by
    intro x hx t ht
    have hd_u := ((isNonlinearRDSol_iff ..).mp h₁).2.2.1 x hx t ht
    refine hd_u.congr_deriv ?_
    rw [hlap x hx t ht, logisticReaction_apply]
    dsimp only [α]; ring
  let w : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ u y t₀
  have hw_cd : ContDiffAt ℝ 2 w x₀ :=
    (((isNonlinearRDSol_iff ..).mp h₁).2.1 t₀ ht₀).2.contDiffAt (hΩ_open.mem_nhds hx₀)
  obtain ⟨r₁, hr₁, hball₁⟩ := Metric.isOpen_iff.mp hΩ_open x₀ hx₀
  obtain ⟨r₂, hr₂, hball₂⟩ := Metric.continuousAt_iff.mp hw_cd.continuousAt 1 zero_lt_one
  let r : ℝ := min r₁ r₂
  have hr : 0 < r := lt_min hr₁ hr₂
  have hball_sub : Metric.ball x₀ r ⊆ Ω := (Metric.ball_subset_ball (min_le_left _ _)).trans hball₁
  let M : ℝ := |w x₀| + 1
  have hw_bdd : ∀ y ∈ Metric.ball x₀ r, |w y| < M := fun y hy ↦ by
    have hdist : |w y - w x₀| < 1 := by
      simpa [Real.dist_eq] using hball₂ (Metric.ball_subset_ball (min_le_right _ _) hy)
    have h1 := abs_add_le (w y - w x₀) (w x₀)
    have h2 : w y = (w y - w x₀) + w x₀ := by ring
    dsimp [M]; linarith [h2.symm ▸ h1]
  have hM_pos : 0 < M := by dsimp [M]; positivity
  have hfinal : lam * (w x₀) ^ 2 = 0 ∧ ‖∇ w x₀‖ = 0 := by
    by_cases hα : α = 0
    · let Φ : ℝ → ℝ → ℝ := fun s z ↦ z / (1 + b₁ * s * z)
      let δ : ℝ := min ((T - t₀) / 2) (1 / (2 * (|b₁| * M + 1)))
      have hδ_pos : 0 < δ := lt_min (by linarith [ht₀.2]) (by positivity)
      have hδ_T : t₀ + δ < T := by linarith [min_le_left ((T - t₀) / 2) (1 / (2 * (|b₁| * M + 1))),
        ht₀.2]
      have hden_pos : ∀ s ∈ Icc 0 δ, ∀ z, |z| < M → 0 < 1 + b₁ * s * z := fun s hs z hz ↦ by
        have h1 : |b₁ * s * z| ≤ |b₁| * δ * M := by
          calc |b₁ * s * z| = |b₁| * s * |z| := by rw [abs_mul, abs_mul, abs_of_nonneg hs.1]
            _ ≤ |b₁| * δ * M := mul_le_mul (mul_le_mul_of_nonneg_left hs.2 (abs_nonneg b₁))
              hz.le (abs_nonneg z) (mul_nonneg (abs_nonneg b₁) hδ_pos.le)
        have h2 : |b₁| * δ * M ≤ 1 / 2 := by
          have hδ_le : δ ≤ 1 / (2 * (|b₁| * M + 1)) := min_le_right _ _
          calc |b₁| * δ * M = (|b₁| * M) * δ := by ring
            _ ≤ (|b₁| * M) * (1 / (2 * (|b₁| * M + 1))) :=
              mul_le_mul_of_nonneg_left hδ_le (by positivity)
            _ ≤ 1 / 2 := by
              rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
              linarith
        linarith [neg_abs_le (b₁ * s * z)]
      have hu_eq : ∀ y ∈ Metric.ball x₀ r, ∀ t ∈ Icc t₀ (t₀ + δ),
          u y t = Φ (t - t₀) (w y) := fun y hy ↦ by
        have hwy : |w y| < M := hw_bdd y hy
        have hz_den : ∀ t ∈ Icc t₀ (t₀ + δ), 0 < 1 + b₁ * (t - t₀) * w y := fun t ht ↦
          hden_pos (t - t₀) ⟨by linarith [ht.1], by linarith [ht.2]⟩ (w y) hwy
        have hz_deriv : ∀ t ∈ Icc t₀ (t₀ + δ),
            HasDerivAt (fun s ↦ Φ (s - t₀) (w y))
              (α * Φ (t - t₀) (w y) - b₁ * (Φ (t - t₀) (w y)) ^ 2) t := fun t ht ↦ by
          have hne := (hz_den t ht).ne'
          have hd_lin : HasDerivAt (fun s : ℝ ↦ 1 + b₁ * (s - t₀) * w y) (b₁ * w y) t := by
            have := ((hasDerivAt_id' t).sub_const t₀).const_mul b₁ |>.mul_const (w y)
              |>.const_add 1
            exact this.congr_deriv (by ring)
          refine ((hasDerivAt_const t (w y)).div hd_lin hne).congr_deriv ?_
          dsimp [Φ]; rw [hα, zero_mul, zero_sub]; field_simp [hne]; ring
        have hu_deriv : ∀ t ∈ Icc t₀ (t₀ + δ),
            HasDerivAt (u y) (α * u y t - b₁ * (u y t) ^ 2) t := fun t ht ↦
          hode y (hball_sub hy) t ⟨by linarith [ht₀.1, ht.1], by linarith [ht.2, hδ_T]⟩
        exact logistic_ode_eq_on_Icc hδ_pos.le
          (fun t ht ↦ (hu_deriv t ht).continuousAt.continuousWithinAt)
          (fun t ht ↦ (hz_deriv t ht).continuousAt.continuousWithinAt)
          hu_deriv hz_deriv (by simp [Φ, w])
      have h_alg : ∀ s ∈ Ioo 0 δ,
          2 * ‖∇ w x₀‖ ^ 2 = lam * (w x₀) ^ 2 * (1 + b₁ * s * w x₀) := fun s hs ↦ by
        have hts : t₀ + s ∈ Ioo 0 T := ⟨by linarith [ht₀.1, hs.1], by linarith [hs.2, hδ_T]⟩
        have hev : (fun y ↦ u y (t₀ + s)) =ᶠ[𝓝 x₀] (Φ s ∘ w) := by
          filter_upwards [Metric.ball_mem_nhds x₀ hr] with y hy
          simpa [Function.comp_apply] using
            hu_eq y hy (t₀ + s) ⟨by linarith [hs.1], by linarith [hs.2]⟩
        have hlap_eq : Δ (fun y ↦ u y (t₀ + s)) x₀ = Δ (Φ s ∘ w) x₀ :=
          (InnerProductSpace.laplacian_congr_nhds hev).eq_of_nhds
        have hs_cc : s ∈ Icc 0 δ := Ioo_subset_Icc_self hs
        have hw0 : |w x₀| < M := hw_bdd x₀ (Metric.mem_ball_self hr)
        have hD_pos : 0 < 1 + b₁ * s * w x₀ := hden_pos s hs_cc (w x₀) hw0
        have hD_ne : 1 + b₁ * s * w x₀ ≠ 0 := hD_pos.ne'
        have hΦ_cd : ContDiffAt ℝ 2 (Φ s) (w x₀) :=
          contDiffAt_id.div (contDiffAt_const.add (contDiffAt_const.mul contDiffAt_id)) hD_ne
        have hcomp := hΦ_cd.laplacian_comp hw_cd
        have hD_open : IsOpen {z : ℝ | 1 + b₁ * s * z ≠ 0} :=
          isOpen_ne.preimage (continuous_const.add (continuous_const.mul continuous_id))
        have hderiv1 : ∀ z ∈ {z : ℝ | 1 + b₁ * s * z ≠ 0},
            HasDerivAt (Φ s) (1 / (1 + b₁ * s * z) ^ 2) z := fun z hz ↦ by
          have hd_den : HasDerivAt (fun r : ℝ ↦ 1 + b₁ * s * r) (b₁ * s) z :=
            (((hasDerivAt_id' z).const_mul (b₁ * s)).const_add 1).congr_deriv (by ring)
          refine ((hasDerivAt_id' z).div hd_den hz).congr_deriv ?_
          field_simp [hz]; ring
        have hderiv1_eq : deriv (Φ s) =ᶠ[𝓝 (w x₀)] fun z ↦ 1 / (1 + b₁ * s * z) ^ 2 := by
          filter_upwards [hD_open.mem_nhds hD_ne] with z hz
          exact (hderiv1 z hz).deriv
        have hderiv2 : HasDerivAt (fun z ↦ 1 / (1 + b₁ * s * z) ^ 2)
            (-(2 * b₁ * s) / (1 + b₁ * s * w x₀) ^ 3) (w x₀) := by
          have hd_den : HasDerivAt (fun z : ℝ ↦ 1 + b₁ * s * z) (b₁ * s) (w x₀) :=
            (((hasDerivAt_id' (w x₀)).const_mul (b₁ * s)).const_add 1).congr_deriv (by ring)
          have hd_sq : HasDerivAt (fun z : ℝ ↦ (1 + b₁ * s * z) ^ 2)
              (2 * (1 + b₁ * s * w x₀) ^ (2 - 1) * (b₁ * s)) (w x₀) := hd_den.pow 2
          refine ((hasDerivAt_const (w x₀) (1 : ℝ)).div hd_sq
            (pow_ne_zero 2 hD_ne)).congr_deriv ?_
          field_simp [hD_ne]; ring
        have hd1 : deriv (Φ s) (w x₀) = 1 / (1 + b₁ * s * w x₀) ^ 2 :=
          (hderiv1 (w x₀) hD_ne).deriv
        have hd2 : deriv (deriv (Φ s)) (w x₀) = -(2 * b₁ * s) / (1 + b₁ * s * w x₀) ^ 3 :=
          (hderiv2.congr_of_eventuallyEq hderiv1_eq).deriv
        have h_lhs : Δ (fun y ↦ u y (t₀ + s)) x₀ = -lam * Φ s (w x₀) := by
          rw [hlap x₀ hx₀ (t₀ + s) hts, hu_eq x₀ (Metric.mem_ball_self hr) (t₀ + s)
            ⟨by linarith [hs.1], by linarith [hs.2]⟩]
          simp
        rw [← hlap_eq, h_lhs, hlap x₀ hx₀ t₀ ht₀, hd1, hd2] at hcomp
        change -lam * (w x₀ / (1 + b₁ * s * w x₀)) =
          -(2 * b₁ * s) / (1 + b₁ * s * w x₀) ^ 3 * ‖∇ w x₀‖ ^ 2 +
            1 / (1 + b₁ * s * w x₀) ^ 2 * (-lam * w x₀) at hcomp
        have hpoly : -lam * w x₀ * (1 + b₁ * s * w x₀) ^ 2 =
            -(2 * b₁ * s) * ‖∇ w x₀‖ ^ 2 + (1 + b₁ * s * w x₀) * (-lam * w x₀) := by
          have h3 : (-lam * w x₀ * (1 + b₁ * s * w x₀) ^ 2) / (1 + b₁ * s * w x₀) ^ 3 =
              (-(2 * b₁ * s) * ‖∇ w x₀‖ ^ 2 + (1 + b₁ * s * w x₀) * (-lam * w x₀)) /
                (1 + b₁ * s * w x₀) ^ 3 := by
            calc (-lam * w x₀ * (1 + b₁ * s * w x₀) ^ 2) / (1 + b₁ * s * w x₀) ^ 3
                = -lam * (w x₀ / (1 + b₁ * s * w x₀)) := by field_simp [hD_ne]
              _ = -(2 * b₁ * s) / (1 + b₁ * s * w x₀) ^ 3 * ‖∇ w x₀‖ ^ 2 +
                    1 / (1 + b₁ * s * w x₀) ^ 2 * (-lam * w x₀) := hcomp
              _ = (-(2 * b₁ * s) * ‖∇ w x₀‖ ^ 2 + (1 + b₁ * s * w x₀) * (-lam * w x₀)) /
                    (1 + b₁ * s * w x₀) ^ 3 := by field_simp [hD_ne]
          exact (div_left_inj₀ (pow_ne_zero 3 hD_ne)).mp h3
        have hfac : b₁ * s * (2 * ‖∇ w x₀‖ ^ 2) =
            b₁ * s * (lam * (w x₀) ^ 2 * (1 + b₁ * s * w x₀)) := by linarith
        exact mul_left_cancel₀ (mul_ne_zero hb₁ hs.1.ne') hfac
      have hs₁ : δ / 3 ∈ Ioo 0 δ := ⟨by positivity, by linarith⟩
      have hs₂ : 2 * δ / 3 ∈ Ioo 0 δ := ⟨by positivity, by linarith⟩
      have he1 := h_alg (δ / 3) hs₁
      have he2 := h_alg (2 * δ / 3) hs₂
      have hdiff : lam * b₁ * (2 * δ / 3 - δ / 3) * (w x₀) ^ 3 = 0 := by linarith
      have hcoeff_ne : b₁ * (2 * δ / 3 - δ / 3) ≠ 0 := mul_ne_zero hb₁ (by linarith)
      have hlam_w3 : lam * (w x₀) ^ 3 = 0 :=
        mul_left_cancel₀ hcoeff_ne (by linarith)
      have hlam_w2 : lam * (w x₀) ^ 2 = 0 := by
        rcases eq_or_ne (w x₀) 0 with hwz | hwnz
        · simp [hwz]
        · exact mul_right_cancel₀ hwnz (by linear_combination hlam_w3)
      rw [hlam_w2, zero_mul] at he1
      exact ⟨hlam_w2, sq_eq_zero_iff.mp (by linarith)⟩
    · let Φ : ℝ → ℝ → ℝ := fun s z ↦
        (α * Real.exp (α * s) * z) / (α + b₁ * z * (Real.exp (α * s) - 1))
      have hcont_exp : ContinuousAt (fun s : ℝ ↦ |b₁| * M * |Real.exp (α * s) - 1|) 0 :=
        ((continuous_const.mul ((Real.continuous_exp.comp
          (continuous_const.mul continuous_id)).sub continuous_const).abs)).continuousAt
      obtain ⟨δ₁, hδ₁, hsmall⟩ := Metric.continuousAt_iff.mp hcont_exp (|α| / 2)
        (half_pos (abs_pos.mpr hα))
      let δ : ℝ := min ((T - t₀) / 2) (δ₁ / 2)
      have hδ_pos : 0 < δ := lt_min (by linarith [ht₀.2]) (half_pos hδ₁)
      have hδ_T : t₀ + δ < T := by linarith [min_le_left ((T - t₀) / 2) (δ₁ / 2), ht₀.2]
      have hden_ne : ∀ s ∈ Icc 0 δ, ∀ z, |z| < M →
          α + b₁ * z * (Real.exp (α * s) - 1) ≠ 0 := fun s hs z hz ↦ by
        have hs_d1 : dist s 0 < δ₁ := by
          rw [Real.dist_eq, sub_zero, abs_of_nonneg hs.1]
          exact hs.2.trans_lt ((min_le_right _ _).trans_lt (half_lt_self hδ₁))
        have hsm := hsmall hs_d1
        simp only [mul_zero, Real.exp_zero, sub_self, abs_zero, dist_zero_right,
          Real.norm_eq_abs] at hsm
        have hsm' : |b₁| * M * |Real.exp (α * s) - 1| < |α| / 2 := by
          simpa [abs_of_nonneg (mul_nonneg (mul_nonneg (abs_nonneg b₁) hM_pos.le) (abs_nonneg _))]
            using hsm
        have hbd : |b₁ * z * (Real.exp (α * s) - 1)| ≤ |b₁| * M * |Real.exp (α * s) - 1| := by
          rw [abs_mul, abs_mul]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hz.le (abs_nonneg b₁)) (abs_nonneg _)
        intro heq
        have hα_eq : α = -(b₁ * z * (Real.exp (α * s) - 1)) := by linarith
        have h1 : |α| = |b₁ * z * (Real.exp (α * s) - 1)| := by
          rw [← abs_neg (b₁ * z * (Real.exp (α * s) - 1))]
          exact congrArg abs hα_eq
        linarith [abs_pos.mpr hα]
      have hu_eq : ∀ y ∈ Metric.ball x₀ r, ∀ t ∈ Icc t₀ (t₀ + δ),
          u y t = Φ (t - t₀) (w y) := fun y hy ↦ by
        have hwy : |w y| < M := hw_bdd y hy
        have hz_den : ∀ t ∈ Icc t₀ (t₀ + δ),
            α + b₁ * w y * (Real.exp (α * (t - t₀)) - 1) ≠ 0 := fun t ht ↦
          hden_ne (t - t₀) ⟨by linarith [ht.1], by linarith [ht.2]⟩ (w y) hwy
        have hz_deriv : ∀ t ∈ Icc t₀ (t₀ + δ),
            HasDerivAt (fun s ↦ Φ (s - t₀) (w y))
              (α * Φ (t - t₀) (w y) - b₁ * (Φ (t - t₀) (w y)) ^ 2) t := fun t ht ↦ by
          have hne := hz_den t ht
          have hd_exp : HasDerivAt (fun s : ℝ ↦ Real.exp (α * (s - t₀)))
              (α * Real.exp (α * (t - t₀))) t := by
            have := ((hasDerivAt_id' t).sub_const t₀).const_mul α |>.exp
            exact this.congr_deriv (by ring)
          have hd_num : HasDerivAt (fun s : ℝ ↦ α * Real.exp (α * (s - t₀)) * w y)
              (α ^ 2 * Real.exp (α * (t - t₀)) * w y) t := by
            have := (hd_exp.const_mul α).mul_const (w y)
            exact this.congr_deriv (by ring)
          have hd_den : HasDerivAt (fun s : ℝ ↦ α + b₁ * w y * (Real.exp (α * (s - t₀)) - 1))
              (b₁ * w y * (α * Real.exp (α * (t - t₀)))) t :=
            ((hd_exp.sub_const 1).const_mul (b₁ * w y)).const_add α
          refine (hd_num.div hd_den hne).congr_deriv ?_
          dsimp [Φ]; field_simp [hne]
        have hu_deriv : ∀ t ∈ Icc t₀ (t₀ + δ),
            HasDerivAt (u y) (α * u y t - b₁ * (u y t) ^ 2) t := fun t ht ↦
          hode y (hball_sub hy) t ⟨by linarith [ht₀.1, ht.1], by linarith [ht.2, hδ_T]⟩
        exact logistic_ode_eq_on_Icc hδ_pos.le
          (fun t ht ↦ (hu_deriv t ht).continuousAt.continuousWithinAt)
          (fun t ht ↦ (hz_deriv t ht).continuousAt.continuousWithinAt)
          hu_deriv hz_deriv (by simp [Φ, w, hα])
      have h_alg : ∀ s ∈ Ioo 0 δ, 2 * α * ‖∇ w x₀‖ ^ 2 =
          lam * (w x₀) ^ 2 * (α + b₁ * w x₀ * (Real.exp (α * s) - 1)) := fun s hs ↦ by
        have hts : t₀ + s ∈ Ioo 0 T := ⟨by linarith [ht₀.1, hs.1], by linarith [hs.2, hδ_T]⟩
        have hev : (fun y ↦ u y (t₀ + s)) =ᶠ[𝓝 x₀] (Φ s ∘ w) := by
          filter_upwards [Metric.ball_mem_nhds x₀ hr] with y hy
          simpa [Function.comp_apply] using
            hu_eq y hy (t₀ + s) ⟨by linarith [hs.1], by linarith [hs.2]⟩
        have hlap_eq : Δ (fun y ↦ u y (t₀ + s)) x₀ = Δ (Φ s ∘ w) x₀ :=
          (InnerProductSpace.laplacian_congr_nhds hev).eq_of_nhds
        have hs_cc : s ∈ Icc 0 δ := Ioo_subset_Icc_self hs
        have hw0 : |w x₀| < M := hw_bdd x₀ (Metric.mem_ball_self hr)
        have hD_ne : α + b₁ * w x₀ * (Real.exp (α * s) - 1) ≠ 0 := hden_ne s hs_cc (w x₀) hw0
        have hΦ_cd : ContDiffAt ℝ 2 (Φ s) (w x₀) :=
          (contDiffAt_const.mul contDiffAt_id).div
            (contDiffAt_const.add ((contDiffAt_const.mul contDiffAt_id).mul contDiffAt_const))
            hD_ne
        have hcomp := hΦ_cd.laplacian_comp hw_cd
        have hD_open : IsOpen {z : ℝ | α + b₁ * z * (Real.exp (α * s) - 1) ≠ 0} :=
          isOpen_ne.preimage (continuous_const.add
            ((continuous_const.mul continuous_id).mul continuous_const))
        let e : ℝ := Real.exp (α * s)
        have he_ne : e ≠ 0 := Real.exp_ne_zero _
        have he1_ne : e - 1 ≠ 0 := sub_ne_zero.mpr (by
          intro he1
          rcases (by simpa [e] using he1 : α = 0 ∨ s = 0) with hα0 | hs0
          · exact hα hα0
          · exact hs.1.ne' hs0)
        have hderiv1 : ∀ z ∈ {z : ℝ | α + b₁ * z * (e - 1) ≠ 0},
            HasDerivAt (Φ s) (α ^ 2 * e / (α + b₁ * z * (e - 1)) ^ 2) z := fun z hz ↦ by
          have hd_num : HasDerivAt (fun r : ℝ ↦ α * e * r) (α * e) z := by
            simpa using (hasDerivAt_id' z).const_mul (α * e)
          have hd_den : HasDerivAt (fun r : ℝ ↦ α + b₁ * r * (e - 1)) (b₁ * (e - 1)) z := by
            have := ((hasDerivAt_id' z).const_mul b₁).mul_const (e - 1) |>.const_add α
            exact this.congr_deriv (by ring)
          refine (hd_num.div hd_den hz).congr_deriv ?_
          field_simp [hz]; ring
        have hderiv1_eq : deriv (Φ s) =ᶠ[𝓝 (w x₀)]
            fun z ↦ α ^ 2 * e / (α + b₁ * z * (e - 1)) ^ 2 := by
          filter_upwards [hD_open.mem_nhds hD_ne] with z hz
          exact (hderiv1 z hz).deriv
        have hderiv2 : HasDerivAt (fun z ↦ α ^ 2 * e / (α + b₁ * z * (e - 1)) ^ 2)
            (-(2 * α ^ 2 * e * b₁ * (e - 1)) / (α + b₁ * w x₀ * (e - 1)) ^ 3) (w x₀) := by
          have hd_den : HasDerivAt (fun z : ℝ ↦ α + b₁ * z * (e - 1)) (b₁ * (e - 1)) (w x₀) := by
            have := ((hasDerivAt_id' (w x₀)).const_mul b₁).mul_const (e - 1) |>.const_add α
            exact this.congr_deriv (by ring)
          have hd_sq : HasDerivAt (fun z : ℝ ↦ (α + b₁ * z * (e - 1)) ^ 2)
              (2 * (α + b₁ * w x₀ * (e - 1)) ^ (2 - 1) * (b₁ * (e - 1))) (w x₀) := hd_den.pow 2
          refine ((hasDerivAt_const (w x₀) (α ^ 2 * e)).div hd_sq
            (pow_ne_zero 2 hD_ne)).congr_deriv ?_
          have hdiv_alg : ∀ A B d : ℝ, d ≠ 0 →
              (0 * (d ^ 2) - A * (2 * d ^ (2 - 1) * B)) / (d ^ 2) ^ 2 = -(2 * A * B) / d ^ 3 := by
            intro A B d hd; field_simp [hd]; ring
          rw [hdiv_alg (α ^ 2 * e) (b₁ * (e - 1)) (α + b₁ * w x₀ * (e - 1)) hD_ne]; ring
        have hd1 : deriv (Φ s) (w x₀) = α ^ 2 * e / (α + b₁ * w x₀ * (e - 1)) ^ 2 :=
          (hderiv1 (w x₀) hD_ne).deriv
        have hd2 : deriv (deriv (Φ s)) (w x₀) =
            -(2 * α ^ 2 * e * b₁ * (e - 1)) / (α + b₁ * w x₀ * (e - 1)) ^ 3 :=
          (hderiv2.congr_of_eventuallyEq hderiv1_eq).deriv
        have h_lhs : Δ (fun y ↦ u y (t₀ + s)) x₀ = -lam * Φ s (w x₀) := by
          rw [hlap x₀ hx₀ (t₀ + s) hts, hu_eq x₀ (Metric.mem_ball_self hr) (t₀ + s)
            ⟨by linarith [hs.1], by linarith [hs.2]⟩]
          simp
        rw [← hlap_eq, h_lhs, hlap x₀ hx₀ t₀ ht₀, hd1, hd2] at hcomp
        change -lam * (α * e * w x₀ / (α + b₁ * w x₀ * (e - 1))) =
          -(2 * α ^ 2 * e * b₁ * (e - 1)) / (α + b₁ * w x₀ * (e - 1)) ^ 3 * ‖∇ w x₀‖ ^ 2 +
            α ^ 2 * e / (α + b₁ * w x₀ * (e - 1)) ^ 2 * (-lam * w x₀) at hcomp
        have hDe_ne : α + b₁ * w x₀ * (e - 1) ≠ 0 := hD_ne
        let D : ℝ := α + b₁ * w x₀ * (e - 1)
        have hpoly : -lam * α * e * w x₀ * D ^ 2 =
            -(2 * α ^ 2 * e * b₁ * (e - 1)) * ‖∇ w x₀‖ ^ 2 +
              D * (α ^ 2 * e * (-lam * w x₀)) := by
          have h3 : (-lam * α * e * w x₀ * D ^ 2) / D ^ 3 =
              (-(2 * α ^ 2 * e * b₁ * (e - 1)) * ‖∇ w x₀‖ ^ 2 +
                D * (α ^ 2 * e * (-lam * w x₀))) / D ^ 3 := by
            calc (-lam * α * e * w x₀ * D ^ 2) / D ^ 3
                = -lam * (α * e * w x₀ / D) := by field_simp [hDe_ne]
              _ = -(2 * α ^ 2 * e * b₁ * (e - 1)) / D ^ 3 * ‖∇ w x₀‖ ^ 2 +
                    α ^ 2 * e / D ^ 2 * (-lam * w x₀) := hcomp
              _ = (-(2 * α ^ 2 * e * b₁ * (e - 1)) * ‖∇ w x₀‖ ^ 2 +
                    D * (α ^ 2 * e * (-lam * w x₀))) / D ^ 3 := by field_simp [hDe_ne]
          exact (div_left_inj₀ (pow_ne_zero 3 hDe_ne)).mp h3
        have hfac : α * e * b₁ * (e - 1) * (2 * α * ‖∇ w x₀‖ ^ 2) =
            α * e * b₁ * (e - 1) * (lam * (w x₀) ^ 2 * (α + b₁ * w x₀ * (e - 1))) := by
          dsimp [D] at hpoly; linarith
        exact mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (mul_ne_zero hα he_ne) hb₁) he1_ne) hfac
      have hs₁ : δ / 3 ∈ Ioo 0 δ := ⟨by positivity, by linarith⟩
      have hs₂ : 2 * δ / 3 ∈ Ioo 0 δ := ⟨by positivity, by linarith⟩
      have he1 := h_alg (δ / 3) hs₁
      have he2 := h_alg (2 * δ / 3) hs₂
      have hexp_ne : Real.exp (α * (2 * δ / 3)) - Real.exp (α * (δ / 3)) ≠ 0 := by
        intro h
        have hinj := Real.exp_injective (sub_eq_zero.mp h)
        have : α * (2 * δ / 3 - δ / 3) = 0 := by linarith
        rcases mul_eq_zero.mp this with h' | h'
        · exact hα h'
        · linarith
      have hdiff : lam * b₁ * (Real.exp (α * (2 * δ / 3)) - Real.exp (α * (δ / 3))) *
          (w x₀) ^ 3 = 0 := by linarith
      have hcoeff_ne : b₁ * (Real.exp (α * (2 * δ / 3)) - Real.exp (α * (δ / 3))) ≠ 0 :=
        mul_ne_zero hb₁ hexp_ne
      have hlam_w3 : lam * (w x₀) ^ 3 = 0 :=
        mul_left_cancel₀ hcoeff_ne (by linarith)
      have hlam_w2 : lam * (w x₀) ^ 2 = 0 := by
        rcases eq_or_ne (w x₀) 0 with hwz | hwnz
        · simp [hwz]
        · exact mul_right_cancel₀ hwnz (by linear_combination hlam_w3)
      rw [hlam_w2, zero_mul] at he1
      have hnorm_sq : ‖∇ w x₀‖ ^ 2 = 0 := mul_left_cancel₀ (mul_ne_zero two_ne_zero hα)
        (by linarith)
      exact ⟨hlam_w2, sq_eq_zero_iff.mp hnorm_sq⟩
  refine ⟨norm_eq_zero.mp hfinal.2, ?_⟩
  rcases eq_or_ne (w x₀) 0 with hwz | hwnz
  · dsimp [w] at hwz; rw [hwz, mul_zero]
  · have hlam0 : lam = 0 := (mul_eq_zero.mp hfinal.1).resolve_right (pow_ne_zero 2 hwnz)
    dsimp [lam] at hlam0
    exact mul_eq_zero_of_left (div_eq_zero_iff.mp hlam0 |>.resolve_right hd_sub) _

/-- General $n$D quadratic-distortion identifiability on connected open domains
($b_1 = b_2 \neq 0$, $d_1 \neq d_2$): no boundary condition is even needed to rule out any
spatially nonconstant common logistic trajectory. -/
theorem logistic_quad_distortion_identifiable_of_nonconst_nD {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ_open : IsOpen Ω) (hΩ_pre : IsPreconnected Ω)
    {T d₁ d₂ a₁ a₂ b₁ : ℝ} {bc : (EuclideanSpace ℝ (Fin n) → ℝ) → Prop}
    (hb₁ : b₁ ≠ 0) (hd_ne : d₁ ≠ d₂)
    {u₀ : EuclideanSpace ℝ (Fin n) → ℝ} {u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (h₁ : IsNonlinearRDSol Ω T bc (fun _ z B ↦ logisticReaction B z) d₁ (a₁, b₁) u₀ u)
    (h₂ : IsNonlinearRDSol Ω T bc (fun _ z B ↦ logisticReaction B z) d₂ (a₂, b₁) u₀ u)
    (hnonconst : ∃ t₀ ∈ Ioo 0 T, ∃ x₁ ∈ Ω, ∃ x₂ ∈ Ω, u x₁ t₀ ≠ u x₂ t₀) : False := by
  obtain ⟨t₀, ht₀, x₁, hx₁, x₂, hx₂, hne⟩ := hnonconst
  have hdiff : DifferentiableOn ℝ (fun y ↦ u y t₀) Ω :=
    (((isNonlinearRDSol_iff ..).mp h₁).2.1 t₀ ht₀).2.differentiableOn (by norm_num)
  have hfderiv0 : Ω.EqOn (fderiv ℝ (fun y ↦ u y t₀)) 0 := fun x hx ↦ by
    have hgrad0 := (logistic_quad_distortion_grad_zero_nD hΩ_open hb₁ hd_ne h₁ h₂ hx ht₀).1
    ext v
    rw [← inner_gradient_left, hgrad0, inner_zero_left]
    simp only [Pi.zero_apply, zero_apply]
  exact hne (IsOpen.is_const_of_fderiv_eq_zero hΩ_open hΩ_pre hdiff hfderiv0 hx₁ hx₂)

private lemma logistic_quad_distortion_frontier_of_bounded {n : ℕ} (hn : 0 < n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    {T d₁ d₂ a₁ a₂ b₁ : ℝ} {bc : (EuclideanSpace ℝ (Fin n) → ℝ) → Prop}
    (hb₁ : b₁ ≠ 0) (hd_ne : d₁ ≠ d₂)
    {u₀ : EuclideanSpace ℝ (Fin n) → ℝ} {u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (h₁ : IsNonlinearRDSol Ω T bc (fun _ z B ↦ logisticReaction B z) d₁ (a₁, b₁) u₀ u)
    (h₂ : IsNonlinearRDSol Ω T bc (fun _ z B ↦ logisticReaction B z) d₂ (a₂, b₁) u₀ u)
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ Ω) :
    ∃ U : Set (EuclideanSpace ℝ (Fin n)), U ⊆ Ω ∧ ∃ y₀ ∈ frontier Ω, y₀ ∈ closure U ∧
      ∀ s ∈ Ioo 0 T, u y₀ s = u x₀ s ∧ ∀ x ∈ U, ∇ (fun y ↦ u y s) x = 0 := by
  let U : Set (EuclideanSpace ℝ (Fin n)) := connectedComponentIn Ω x₀
  have hU_sub : U ⊆ Ω := connectedComponentIn_subset Ω x₀
  have hU_open : IsOpen U := hΩ_open.connectedComponentIn
  have hU_pre : IsPreconnected U := isPreconnected_connectedComponentIn
  have hx₀_U : x₀ ∈ U := mem_connectedComponentIn hx₀
  have hU_bdd : Bornology.IsBounded U := hΩ_bdd.subset hU_sub
  have hU_fr_sub : frontier U ⊆ frontier Ω := by
    intro y hy
    refine ⟨closure_mono hU_sub hy.1, ?_⟩
    intro hy_int
    have hyΩ : y ∈ Ω := interior_subset hy_int
    have hyU_open : IsOpen (connectedComponentIn Ω y) := hΩ_open.connectedComponentIn
    have hy_mem : y ∈ connectedComponentIn Ω y := mem_connectedComponentIn hyΩ
    obtain ⟨z, hz_y, hz_U⟩ := (mem_closure_iff_nhds.mp hy.1) (connectedComponentIn Ω y)
      (hyU_open.mem_nhds hy_mem)
    have hyz : connectedComponentIn Ω y = connectedComponentIn Ω z := connectedComponentIn_eq hz_y
    have hxz : connectedComponentIn Ω x₀ = connectedComponentIn Ω z :=
      connectedComponentIn_eq (show z ∈ connectedComponentIn Ω x₀ from hz_U)
    have heq_comp : connectedComponentIn Ω y = U := hyz.trans hxz.symm
    exact hy.2 (hU_open.interior_eq.symm ▸ (heq_comp ▸ hy_mem))
  have hU_fr_ne : (frontier U).Nonempty := by
    by_contra hfr_empty
    rw [Set.not_nonempty_iff_eq_empty, frontier_eq_empty_iff] at hfr_empty
    rcases hfr_empty with hU_empty | hU_univ
    · rw [hU_empty] at hx₀_U; exact hx₀_U
    · obtain ⟨R, hR⟩ := Metric.isBounded_iff_subset_ball (0 : EuclideanSpace ℝ (Fin n)) |>.mp
        (hU_univ ▸ hU_bdd)
      let e₀ : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun _ ↦ 1)
      have he₀_ne : e₀ ≠ 0 := fun h ↦ by
        have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v ⟨0, hn⟩) h
        simp [e₀] at h0
      have he₀_pos : 0 < ‖e₀‖ := norm_pos_iff.mpr he₀_ne
      have hmem := hR (mem_univ (((|R| + 1) / ‖e₀‖) • e₀))
      rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs,
        abs_of_pos (div_pos (by positivity) he₀_pos), div_mul_cancel₀ _ he₀_pos.ne'] at hmem
      linarith [le_abs_self R]
  obtain ⟨y₀, hy₀_fr⟩ := hU_fr_ne
  refine ⟨U, hU_sub, y₀, hU_fr_sub hy₀_fr, hy₀_fr.1, fun s hs ↦ ?_⟩
  have hgrad_U : ∀ x ∈ U, ∇ (fun y ↦ u y s) x = 0 := fun x hx ↦
    (logistic_quad_distortion_grad_zero_nD hΩ_open hb₁ hd_ne h₁ h₂ (hU_sub hx) hs).1
  have hdiff : DifferentiableOn ℝ (fun y ↦ u y s) U :=
    ((((isNonlinearRDSol_iff ..).mp h₁).2.1 s hs).2.differentiableOn (by norm_num)).mono hU_sub
  have hfderiv0 : U.EqOn (fderiv ℝ (fun y ↦ u y s)) 0 := fun x hx ↦ by
    ext v
    rw [← inner_gradient_left, hgrad_U x hx, inner_zero_left]
    simp only [Pi.zero_apply, zero_apply]
  have hconst_U : Set.EqOn (fun y ↦ u y s) (fun _ ↦ u x₀ s) U := fun x hx ↦
    IsOpen.is_const_of_fderiv_eq_zero hU_open hU_pre hdiff hfderiv0 hx hx₀_U
  have hcont_cl : ContinuousOn (fun y ↦ u y s) (closure U) :=
    (((isNonlinearRDSol_iff ..).mp h₁).2.1 s hs).1.mono (closure_mono hU_sub)
  have hconst_cl : Set.EqOn (fun y ↦ u y s) (fun _ ↦ u x₀ s) (closure U) :=
    hconst_U.of_subset_closure hcont_cl continuousOn_const subset_closure subset_rfl
  exact ⟨hconst_cl hy₀_fr.1, hgrad_U⟩

/-- General $n$D quadratic-distortion Dirichlet identifiability ($n \ge 1$,
$b_1 = b_2 \neq 0$, $d_1 \neq d_2$): on any bounded open $\Omega \subseteq \mathbb{R}^n$ with
`dirichletBC (frontier Ω)`, no non-stationary common logistic trajectory exists. -/
theorem logistic_quad_distortion_identifiable_of_dirichlet_nD {n : ℕ} (hn : 0 < n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    {T d₁ d₂ a₁ a₂ b₁ : ℝ} (hb₁ : b₁ ≠ 0) (hd_ne : d₁ ≠ d₂)
    {u₀ : EuclideanSpace ℝ (Fin n) → ℝ} {u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (h₁ : IsNonlinearRDSol Ω T (dirichletBC (frontier Ω))
      (fun _ z B ↦ logisticReaction B z) d₁ (a₁, b₁) u₀ u)
    (h₂ : IsNonlinearRDSol Ω T (dirichletBC (frontier Ω))
      (fun _ z B ↦ logisticReaction B z) d₂ (a₂, b₁) u₀ u)
    (hut : ∃ x₀ ∈ Ω, ∃ t₀ ∈ Ioo 0 T, deriv (u x₀) t₀ ≠ 0) : False := by
  obtain ⟨x₀, hx₀, t₀, ht₀, hderiv_ne⟩ := hut
  obtain ⟨_, _, y₀, hy₀_Ω, _, hslice⟩ :=
    logistic_quad_distortion_frontier_of_bounded hn hΩ_open hΩ_bdd hb₁ hd_ne h₁ h₂ hx₀
  refine hderiv_ne (nonlinear_deriv_zero_of_const_Ioo' ht₀ fun t ht ↦ ?_)
  suffices h0 : ∀ s ∈ Ioo 0 T, u x₀ s = 0 from (h0 t ht).trans (h0 t₀ ht₀).symm
  intro s hs
  have hy₀_eq := (hslice s hs).1
  have hy₀_bc : u y₀ s = 0 :=
    (dirichletBC_iff _ _).mp (((isNonlinearRDSol_iff ..).mp h₁).2.2.2.1 s hs) y₀ hy₀_Ω
  exact hy₀_eq.symm.trans hy₀_bc

/-- General $n$D quadratic-distortion Robin identifiability ($n \ge 1$, $b_1 = b_2 \neq 0$,
$d_1 \neq d_2$): on any bounded open $\Omega \subseteq \mathbb{R}^n$ with
`robinBC (frontier Ω) ν σ` (including $\sigma > 0$), no non-stationary common logistic trajectory
with spatial $C^1(\overline{\Omega})$ gradients exists. -/
theorem logistic_quad_distortion_identifiable_of_robin_nD {n : ℕ} (hn : 0 < n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    {ν : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {σ : ℝ}
    {T d₁ d₂ a₁ a₂ b₁ : ℝ} (hb₁ : b₁ ≠ 0) (hd_ne : d₁ ≠ d₂)
    {u₀ : EuclideanSpace ℝ (Fin n) → ℝ} {u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (h₁ : IsNonlinearRDSol Ω T (robinBC (frontier Ω) ν σ)
      (fun _ z B ↦ logisticReaction B z) d₁ (a₁, b₁) u₀ u)
    (h₂ : IsNonlinearRDSol Ω T (robinBC (frontier Ω) ν σ)
      (fun _ z B ↦ logisticReaction B z) d₂ (a₂, b₁) u₀ u)
    (hgrad_cont : ∀ s ∈ Ioo 0 T, ContinuousOn (∇ (fun y ↦ u y s)) (closure Ω))
    (hut : ∃ x₀ ∈ Ω, ∃ t₀ ∈ Ioo 0 T, deriv (u x₀) t₀ ≠ 0) : False := by
  obtain ⟨x₀, hx₀, t₀, ht₀, hderiv_ne⟩ := hut
  obtain ⟨U, hU_sub, y₀, hy₀_Ω, hy₀_cl, hslice⟩ :=
    logistic_quad_distortion_frontier_of_bounded hn hΩ_open hΩ_bdd hb₁ hd_ne h₁ h₂ hx₀
  refine hderiv_ne (nonlinear_deriv_zero_of_const_Ioo' ht₀ fun t ht ↦ ?_)
  suffices h0 : ∀ s ∈ Ioo 0 T, u x₀ s = 0 from (h0 t ht).trans (h0 t₀ ht₀).symm
  intro s hs
  have hgrad_cl : Set.EqOn (∇ (fun y ↦ u y s)) 0 (closure U) :=
    Set.EqOn.of_subset_closure (hslice s hs).2 ((hgrad_cont s hs).mono (closure_mono hU_sub))
      continuousOn_const subset_closure subset_rfl
  have hgrad_y₀ : ∇ (fun y ↦ u y s) y₀ = 0 := hgrad_cl hy₀_cl
  have hy₀_bc := ((robinBC_iff _ _ _ _).mp
    (((isNonlinearRDSol_iff ..).mp h₁).2.2.2.1 s hs) y₀ hy₀_Ω).2
  rw [hgrad_y₀, inner_zero_left, mul_zero, add_zero] at hy₀_bc
  exact (hslice s hs).1.symm.trans hy₀_bc

end Papers.arxiv_2411_17553
end
