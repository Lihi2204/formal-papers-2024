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
public import Papers.arxiv_2411_17553.Interval1DBridge
public import Papers.arxiv_2411_17553.NonlinearSystems

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# One-Dimensional and Periodic Sign-Constrained Logistic Identifiability

Formalizes the sign-constrained 1D interval and $L$-periodic logistic identifiability theorems of
Section 4.1 (`arXiv:2411.17553`, `\label{ex:constant_logistic}`, `\label{ex:hetero_logistic}`) on
unified `Interval1DBridge` carriers and closure regularity under standard Lean axioms:

1. **Global $C^2(\mathbb{R})$ extension on $[0, \ell]$**: `logistic_1d_contDiff_extend_Icc` upgrades
   any classical $C([0, \ell]) \cap C^2((0, \ell))$ solution of $-d\psi'' = m(x)\psi - b\psi^2$
   with $m \in C([0, \ell])$ and $d \neq 0$ to a global $C^2(\mathbb{R})$ representative agreeing on
   $[0, \ell]$.
2. **Nonnegative ($b > 0$) and nonpositive ($b < 0$) 1D / periodic identifiability**:
   `logistic_1D_nonneg_identifiable`, `logistic_1D_nonneg_parabolic_identifiable`,
   `logistic_1D_nonpos_identifiable`, and `logistic_1D_nonpos_parabolic_identifiable` across
   Dirichlet, outward Neumann, outward Robin ($\sigma > 0$), and $L$-periodic boundary conditions.

## Main declarations

* `Papers.«arxiv-2411.17553».logisticNonnegIntervalAdm1D`,
  `Papers.«arxiv-2411.17553».logisticNonposIntervalAdm1D`,
  `Papers.«arxiv-2411.17553».logisticNonnegPeriodicAdm1D`,
  `Papers.«arxiv-2411.17553».logisticNonposPeriodicAdm1D`.
* `Papers.«arxiv-2411.17553».logistic_1d_contDiff_extend_Icc`,
  `Papers.«arxiv-2411.17553».logistic_1D_nonneg_identifiable`,
  `Papers.«arxiv-2411.17553».logistic_1D_nonneg_parabolic_identifiable`,
  `Papers.«arxiv-2411.17553».logistic_1D_nonpos_identifiable`,
  `Papers.«arxiv-2411.17553».logistic_1D_nonpos_parabolic_identifiable`.

## Source correspondence

Formalizes `arXiv:2411.17553` (`main.tex`), Section 4.1
(Examples 4.1--4.2, `main.tex:734--751`).
-/

public section
noncomputable section
namespace Papers.arxiv_2411_17553
open InnerProductSpace Laplacian Filter MeasureTheory Set
open scoped RealInnerProductSpace Gradient Topology

/-- Admissible nonnegative profiles on $[0, \ell]$ (continuity/interior $C^2$ regularity comes from
`IsAuxNonlinearEllipticSol`). -/
def logisticNonnegIntervalAdm1D (ℓ : ℝ) : Set (EuclideanSpace ℝ (Fin 1) → ℝ) :=
  {ψ | ∀ x ∈ closure (openInterval1D ℓ), 0 ≤ ψ x}

/-- Admissible nonpositive profiles on $[0, \ell]$. -/
def logisticNonposIntervalAdm1D (ℓ : ℝ) : Set (EuclideanSpace ℝ (Fin 1) → ℝ) :=
  {ψ | ∀ x ∈ closure (openInterval1D ℓ), ψ x ≤ 0}

/-- Admissible globally nonnegative profiles on $\mathbb{R}^1$. -/
def logisticNonnegPeriodicAdm1D : Set (EuclideanSpace ℝ (Fin 1) → ℝ) :=
  {ψ | ∀ x : EuclideanSpace ℝ (Fin 1), 0 ≤ ψ x}

/-- Admissible globally nonpositive profiles on $\mathbb{R}^1$. -/
def logisticNonposPeriodicAdm1D : Set (EuclideanSpace ℝ (Fin 1) → ℝ) :=
  {ψ | ∀ x : EuclideanSpace ℝ (Fin 1), ψ x ≤ 0}

private lemma logistic_mem_unique_or_discrete {n : ℕ} {P_B : Type*}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {bc : (EuclideanSpace ℝ (Fin n) → ℝ) → Prop}
    {adm : Set (EuclideanSpace ℝ (Fin n) → ℝ)} {f : EuclideanSpace ℝ (Fin n) → ℝ → P_B → ℝ}
    {d : ℝ} {B : P_B} (hd : 0 < d) (h : ∀ g₁ ∈ auxNonlinearSolProfiles Ω bc adm f d B,
      ∀ g₂ ∈ auxNonlinearSolProfiles Ω bc adm f d B, g₁ ≠ 0 → g₂ ≠ 0 → g₁ = g₂) :
    (d, B) ∈ nonlinearUniqueSet Ω bc adm f ∪ nonlinearDiscreteSet Ω bc adm f := by
  by_cases hsub : (auxNonlinearSolProfiles Ω bc adm f d B).Subsingleton
  · exact Or.inl (mem_nonlinearUniqueSet_iff.mpr ⟨hd.le, hsub⟩)
  refine Or.inr (mem_nonlinearDiscreteSet_iff.mpr ⟨hd.le,
    fun hR ↦ hsub (mem_nonlinearUniqueSet_iff.mp hR).2, ?_⟩)
  have _hfin : Finite (auxNonlinearSolProfiles Ω bc adm f d B) := by
    classical
    by_cases hex : ∃ p ∈ auxNonlinearSolProfiles Ω bc adm f d B, p ≠ 0
    · refine Finite.of_injective (fun s ↦ decide (s.1 = 0)) fun s₁ s₂ heq ↦ Subtype.ext ?_
      by_cases h1 : s₁.1 = 0 <;> by_cases h2 : s₂.1 = 0
      · exact h1.trans h2.symm
      · simp [h1, h2] at heq
      · simp [h1, h2] at heq
      · exact h s₁.1 s₁.2 s₂.1 s₂.2 h1 h2
    · push Not at hex; exact Finite.of_injective (fun _ ↦ ()) fun s₁ s₂ _ ↦
        Subtype.ext ((hex s₁.1 s₁.2).trans (hex s₂.1 s₂.2).symm)
  exact DiscreteTopology.of_finite_of_isClosed_singleton fun _ ↦ isClosed_singleton

/-- Global $C^2(\mathbb{R})$ extension on $[0, \ell]$ ($\ell > 0, d \neq 0$) for any classical
$C(\overline{(0,\ell)}) \cap C^2((0,\ell))$ solution of the 1D heterogeneous logistic elliptic PDE
$-d \Delta \psi = m(x)\psi - b\psi^2$ with $m \in C(\overline{(0,\ell)})$. -/
theorem logistic_1d_contDiff_extend_Icc {ℓ d b : ℝ} (hℓ : 0 < ℓ) (hd : d ≠ 0)
    {m ψ : EuclideanSpace ℝ (Fin 1) → ℝ} (hm : ContinuousOn m (closure (openInterval1D ℓ)))
    (hψ_cont : ContinuousOn ψ (closure (openInterval1D ℓ)))
    (hψ_cd : ContDiffOn ℝ 2 ψ (openInterval1D ℓ))
    (hpde : ∀ x ∈ openInterval1D ℓ, -d * Δ ψ x = heteroLogisticReaction (m, b) x (ψ x)) :
    ∃ g : ℝ → ℝ, ContDiff ℝ 2 g ∧ Set.EqOn (unlift1D ψ) g (Icc 0 ℓ) ∧
      ∀ r ∈ Icc 0 ℓ, -d * iteratedDeriv 2 g r = unlift1D m r * g r - b * g r ^ 2 := by
  let φ : ℝ → ℝ := unlift1D ψ
  let m₁ : ℝ → ℝ := unlift1D m
  have hcl_map : ∀ s ∈ Icc 0 ℓ, euclideanFin1EquivReal.symm s ∈ closure (openInterval1D ℓ) :=
    fun s hs ↦ by rw [closure_openInterval1D hℓ]; simpa using hs
  have hm₁_cc : ContinuousOn m₁ (Icc 0 ℓ) := by
    change ContinuousOn (unlift1D m) (Icc 0 ℓ); rw [unlift1D_def]
    exact hm.comp euclideanFin1EquivReal.symm.continuous.continuousOn hcl_map
  have hφ_cc : ContinuousOn φ (Icc 0 ℓ) := by
    change ContinuousOn (unlift1D ψ) (Icc 0 ℓ); rw [unlift1D_def]
    exact hψ_cont.comp euclideanFin1EquivReal.symm.continuous.continuousOn hcl_map
  have hφ_cd : ContDiffOn ℝ 2 φ (Ioo 0 ℓ) := by
    change ContDiffOn ℝ 2 (unlift1D ψ) (Ioo 0 ℓ); rw [unlift1D_def]
    exact hψ_cd.comp euclideanFin1EquivReal.symm.toContinuousLinearEquiv.contDiff.contDiffOn
      fun s (hs : s ∈ Ioo 0 ℓ) ↦ mem_openInterval1D_iff.mpr (by simpa using hs)
  have hpde_Ioo : ∀ s ∈ Ioo 0 ℓ,
      iteratedDeriv 2 φ s = (m₁ s * φ s - b * φ s ^ 2) / (-d) := fun s hs ↦ by
    let x := euclideanFin1EquivReal.symm s
    have hx : x ∈ openInterval1D ℓ := mem_openInterval1D_iff.mpr (by simpa [x] using hs)
    have hop := ellipticOp_param1D_lift1D 1 0 0 φ x
    have hdrift : (param1D 1 0 0).2.1 = 0 := by
      ext i; fin_cases i; exact param1D_drift_zero 1 0 0 0
    have hψ_lift : lift1D φ = ψ := lift1D_unlift1D ψ
    rw [hψ_lift, ellipticOp_apply, param1D_fst, hdrift, param1D_growth,
      SturmLiouville.advDiffOp1D_apply] at hop
    simp only [one_mul, inner_zero_left, add_zero, zero_mul, x,
      euclideanFin1EquivReal_symm_apply] at hop
    have hpx := hpde x hx
    rw [heteroLogisticReaction_apply, hop] at hpx
    dsimp only at hpx
    have hm_s : m x = m₁ s := (unlift1D_apply m s).symm
    have hψ_s : ψ x = φ s := (unlift1D_apply ψ s).symm
    rw [hm_s, hψ_s] at hpx
    exact eq_div_of_mul_eq (neg_ne_zero.mpr hd) (by rw [mul_comm]; exact hpx)
  let q₀ : ℝ → ℝ := fun s ↦ (m₁ s * φ s - b * φ s ^ 2) / (-d)
  let q : ℝ → ℝ := fun t ↦ q₀ (Set.projIcc 0 ℓ hℓ.le t : ℝ)
  have hq₀_cc : ContinuousOn q₀ (Icc 0 ℓ) :=
    ((hm₁_cc.mul hφ_cc).sub (continuousOn_const.mul (hφ_cc.pow 2))).div_const (-d)
  have hq_cont : Continuous q := (continuousOn_iff_continuous_domRestrict.mp hq₀_cc).comp
    continuous_projIcc
  have hq_Icc : ∀ s ∈ Icc 0 ℓ, q s = q₀ s := fun s hs ↦ by
    dsimp only [q]; rw [congrArg Subtype.val (Set.projIcc_of_mem hℓ.le hs)]
  let s₀ : ℝ := ℓ / 2
  have hs₀ : s₀ ∈ Ioo 0 ℓ := ⟨half_pos hℓ, half_lt_self hℓ⟩
  let g₁ : ℝ → ℝ := fun s ↦ deriv φ s₀ + ∫ t in s₀..s, q t
  let g : ℝ → ℝ := fun s ↦ φ s₀ + ∫ t in s₀..s, g₁ t
  have hg₁_deriv : ∀ s : ℝ, HasDerivAt g₁ (q s) s := fun s ↦
    (intervalIntegral.integral_hasDerivAt_right (hq_cont.intervalIntegrable s₀ s)
      hq_cont.stronglyMeasurable.stronglyMeasurableAtFilter hq_cont.continuousAt).const_add
      (deriv φ s₀)
  have hg₁_cont : Continuous g₁ := continuous_iff_continuousAt.mpr fun s ↦
    (hg₁_deriv s).continuousAt
  have hg_deriv : ∀ s : ℝ, HasDerivAt g (g₁ s) s := fun s ↦
    (intervalIntegral.integral_hasDerivAt_right (hg₁_cont.intervalIntegrable s₀ s)
      hg₁_cont.stronglyMeasurable.stronglyMeasurableAtFilter hg₁_cont.continuousAt).const_add
      (φ s₀)
  have hg_d1 : deriv g = g₁ := funext fun s ↦ (hg_deriv s).deriv
  have hg₁_d1 : deriv g₁ = q := funext fun s ↦ (hg₁_deriv s).deriv
  have hg_cd : ContDiff ℝ 2 g := by
    rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl, contDiff_succ_iff_deriv]
    refine ⟨fun s ↦ (hg_deriv s).differentiableAt, by simp, contDiff_one_iff_deriv.mpr ⟨?_, ?_⟩⟩
    · rw [hg_d1]; exact fun s ↦ (hg₁_deriv s).differentiableAt
    · rw [hg_d1, hg₁_d1]; exact hq_cont
  have hg_d2 : ∀ s : ℝ, iteratedDeriv 2 g s = q s := fun s ↦ by
    rw [iteratedDeriv_succ, iteratedDeriv_one, hg_d1, hg₁_d1]
  have hg_s₀ : g s₀ = φ s₀ := by simp [g]
  have hg'_s₀ : deriv g s₀ = deriv φ s₀ := by simp [hg_d1, g₁]
  have hderiv_diff : ∀ s ∈ Ioo 0 ℓ, DifferentiableAt ℝ (fun t ↦ deriv φ t - deriv g t) s :=
    fun s hs ↦ (((hφ_cd.contDiffAt (isOpen_Ioo.mem_nhds hs)).derivWithin le_rfl).differentiableAt
      one_ne_zero).sub ((hg₁_deriv s).differentiableAt.congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ hg_d1 ▸ rfl))
  have hderiv_eq0 : ∀ s ∈ Ioo 0 ℓ, deriv (fun t ↦ deriv φ t - deriv g t) s = 0 := fun s hs ↦ by
    have hdφ := (((hφ_cd.contDiffAt (isOpen_Ioo.mem_nhds hs)).derivWithin le_rfl).differentiableAt
      one_ne_zero).hasDerivAt
    have hdg : HasDerivAt (deriv g) (iteratedDeriv 2 g s) s := by
      rw [hg_d1, hg_d2 s]; exact hg₁_deriv s
    have hd2φ : deriv (deriv φ) s = iteratedDeriv 2 φ s := by
      rw [iteratedDeriv_succ, iteratedDeriv_one]
    rw [(hdφ.fun_sub hdg).deriv, hd2φ, hpde_Ioo s hs, hg_d2 s, hq_Icc s (Ioo_subset_Icc_self hs),
      sub_self]
  have hd_const : ∀ s ∈ Ioo 0 ℓ, deriv φ s - deriv g s = 0 := fun s hs ↦
    (IsOpen.is_const_of_deriv_eq_zero isOpen_Ioo isPreconnected_Ioo
      (fun t ht ↦ (hderiv_diff t ht).differentiableWithinAt) hderiv_eq0
      hs hs₀).trans (sub_eq_zero.mpr hg'_s₀.symm)
  have hdiff_oo : ∀ s ∈ Ioo 0 ℓ, DifferentiableAt ℝ (fun t ↦ φ t - g t) s := fun s hs ↦
    ((hφ_cd.contDiffAt (isOpen_Ioo.mem_nhds hs)).differentiableAt (by norm_num)).sub
      (hg_deriv s).differentiableAt
  have heq0_oo : ∀ s ∈ Ioo 0 ℓ, deriv (fun t ↦ φ t - g t) s = 0 := fun s hs ↦ by
    have hdφ := ((hφ_cd.contDiffAt (isOpen_Ioo.mem_nhds hs)).differentiableAt
      (by norm_num)).hasDerivAt
    rw [(hdφ.fun_sub (hg_deriv s)).deriv, ← hg_d1]; exact hd_const s hs
  have heq_Ioo : Set.EqOn φ g (Ioo 0 ℓ) := fun s hs ↦ sub_eq_zero.mp <|
    (IsOpen.is_const_of_deriv_eq_zero isOpen_Ioo isPreconnected_Ioo
      (fun t ht ↦ (hdiff_oo t ht).differentiableWithinAt) heq0_oo
      hs hs₀).trans (sub_eq_zero.mpr hg_s₀.symm)
  have heq_Icc : Set.EqOn φ g (Icc 0 ℓ) := heq_Ioo.of_subset_closure hφ_cc
    hg_cd.continuous.continuousOn Ioo_subset_Icc_self (closure_Ioo hℓ.ne).ge
  refine ⟨g, hg_cd, heq_Icc, fun r hr ↦ ?_⟩
  rw [hg_d2 r, hq_Icc r hr, ← heq_Icc hr]
  dsimp [q₀, m₁, φ]; field_simp [hd]

private lemma logistic_exists_ne_zero_of_ne {Ω : Set (EuclideanSpace ℝ (Fin 1))} {g : Ω → ℝ}
    {ψ : EuclideanSpace ℝ (Fin 1) → ℝ} (hg : ∀ x, g x = ψ x.1) (hn : g ≠ 0) :
    ∃ x ∈ Ω, unlift1D ψ (x 0) ≠ 0 := by
  have hex : ∃ x : Ω, g x ≠ 0 := by by_contra! h; exact hn (funext h)
  obtain ⟨⟨x, hx⟩, hgx⟩ := hex
  refine ⟨x, hx, ?_⟩
  rw [unlift1D_apply, ← euclideanFin1EquivReal_apply x, euclideanFin1EquivReal.symm_apply_apply,
    ← hg ⟨x, hx⟩]
  exact hgx

private lemma logistic_1d_interval_identifiable {ℓ d b : ℝ} (hℓ : 0 < ℓ) (hd : 0 < d)
    {m : EuclideanSpace ℝ (Fin 1) → ℝ} (hm : ContinuousOn m (closure (openInterval1D ℓ)))
    (P : ℝ → Prop) (bc : (EuclideanSpace ℝ (Fin 1) → ℝ) → Prop)
    (hU : ∀ ⦃ψ₁ ψ₂ : ℝ → ℝ⦄, ContDiff ℝ 2 ψ₁ → ContDiff ℝ 2 ψ₂ →
      (∀ r ∈ Icc 0 ℓ, P (ψ₁ r)) → (∀ r ∈ Icc 0 ℓ, P (ψ₂ r)) →
      (∃ r₀ ∈ Ioo 0 ℓ, ψ₁ r₀ ≠ 0) → (∃ r₀ ∈ Ioo 0 ℓ, ψ₂ r₀ ≠ 0) →
      (∀ r ∈ Icc 0 ℓ, -d * iteratedDeriv 2 ψ₁ r = unlift1D m r * ψ₁ r - b * ψ₁ r ^ 2) →
      (∀ r ∈ Icc 0 ℓ, -d * iteratedDeriv 2 ψ₂ r = unlift1D m r * ψ₂ r - b * ψ₂ r ^ 2) →
      bc (lift1D ψ₁) → bc (lift1D ψ₂) → ∀ r ∈ Icc 0 ℓ, ψ₁ r = ψ₂ r)
    (hbc_eqOn : ∀ ⦃φ g : ℝ → ℝ⦄, Set.EqOn φ g (Icc 0 ℓ) →
      ContDiff ℝ 2 g → bc (lift1D φ) → bc (lift1D g)) :
    (d, (m, b)) ∈ nonlinearUniqueSet (openInterval1D ℓ) bc
        {ψ | ∀ x ∈ closure (openInterval1D ℓ), P (ψ x)}
        (fun x z B ↦ heteroLogisticReaction B x z) ∪
      nonlinearDiscreteSet (openInterval1D ℓ) bc
        {ψ | ∀ x ∈ closure (openInterval1D ℓ), P (ψ x)}
        (fun x z B ↦ heteroLogisticReaction B x z) :=
  logistic_mem_unique_or_discrete hd fun g₁ hm₁ g₂ hm₂ hn₁ hn₂ ↦ by
    obtain ⟨ψ₁, hP₁, hsol₁, hg₁⟩ := mem_auxNonlinearSolProfiles_iff.mp hm₁
    obtain ⟨ψ₂, hP₂, hsol₂, hg₂⟩ := mem_auxNonlinearSolProfiles_iff.mp hm₂
    obtain ⟨hc₁, hcd₁, b₁, p₁⟩ := (isAuxNonlinearEllipticSol_iff ..).mp hsol₁
    obtain ⟨hc₂, hcd₂, b₂, p₂⟩ := (isAuxNonlinearEllipticSol_iff ..).mp hsol₂
    obtain ⟨x₁, hx₁, hne₁⟩ := logistic_exists_ne_zero_of_ne hg₁ hn₁
    obtain ⟨x₂, hx₂, hne₂⟩ := logistic_exists_ne_zero_of_ne hg₂ hn₂
    obtain ⟨γ₁, hγ₁_cd, hγ₁_eq, hγ₁_pde⟩ :=
      logistic_1d_contDiff_extend_Icc hℓ hd.ne' hm hc₁ hcd₁ p₁
    obtain ⟨γ₂, hγ₂_cd, hγ₂_eq, hγ₂_pde⟩ :=
      logistic_1d_contDiff_extend_Icc hℓ hd.ne' hm hc₂ hcd₂ p₂
    have hP_Icc : ∀ {ψ : EuclideanSpace ℝ (Fin 1) → ℝ} {γ : ℝ → ℝ},
        (∀ x ∈ closure (openInterval1D ℓ), P (ψ x)) →
        Set.EqOn (unlift1D ψ) γ (Icc 0 ℓ) → ∀ r ∈ Icc 0 ℓ, P (γ r) := by
      intro ψ γ hP heq r hr
      rw [← heq hr, unlift1D_apply]
      exact hP _ (by rw [closure_openInterval1D hℓ]; simpa using hr)
    have hbc_l : ∀ {ψ : EuclideanSpace ℝ (Fin 1) → ℝ}, bc ψ → bc (lift1D (unlift1D ψ)) :=
      fun h ↦ by rwa [lift1D_unlift1D]
    have hres := hU hγ₁_cd hγ₂_cd (hP_Icc hP₁ hγ₁_eq) (hP_Icc hP₂ hγ₂_eq)
      ⟨x₁ 0, mem_openInterval1D_iff.mp hx₁,
        by rwa [← hγ₁_eq (Ioo_subset_Icc_self (mem_openInterval1D_iff.mp hx₁))]⟩
      ⟨x₂ 0, mem_openInterval1D_iff.mp hx₂,
        by rwa [← hγ₂_eq (Ioo_subset_Icc_self (mem_openInterval1D_iff.mp hx₂))]⟩
      hγ₁_pde hγ₂_pde (hbc_eqOn hγ₁_eq hγ₁_cd (hbc_l b₁)) (hbc_eqOn hγ₂_eq hγ₂_cd (hbc_l b₂))
    ext ⟨x, hx⟩
    have hx_cc := Ioo_subset_Icc_self (mem_openInterval1D_iff.mp hx)
    have hx_eq (ψ : EuclideanSpace ℝ (Fin 1) → ℝ) : ψ x = unlift1D ψ (x 0) := by
      rw [unlift1D_apply, ← euclideanFin1EquivReal_apply x, euclideanFin1EquivReal.symm_apply_apply]
    rw [hg₁, hg₂]; dsimp only
    rw [hx_eq ψ₁, hx_eq ψ₂, hγ₁_eq hx_cc, hγ₂_eq hx_cc]
    exact hres (x 0) hx_cc

private lemma logistic_dirichlet_eqOn {ℓ : ℝ} (hℓ : 0 < ℓ) {φ g : ℝ → ℝ}
    (heq : Set.EqOn φ g (Icc 0 ℓ)) (_ : ContDiff ℝ 2 g)
    (hbc : dirichletBC (boundary1D ℓ) (lift1D φ)) : dirichletBC (boundary1D ℓ) (lift1D g) := by
  rw [dirichletBC_lift1D_iff] at hbc ⊢
  exact ⟨(heq ⟨le_rfl, hℓ.le⟩).symm.trans hbc.1, (heq ⟨hℓ.le, le_rfl⟩).symm.trans hbc.2⟩

private lemma logistic_neumann_eqOn {ℓ : ℝ} (hℓ : 0 < ℓ) {φ g : ℝ → ℝ}
    (heq : Set.EqOn φ g (Icc 0 ℓ)) (hg : ContDiff ℝ 2 g)
    (hbc : neumannBC (boundary1D ℓ) (outwardNormal1D ℓ) (lift1D φ)) :
    neumannBC (boundary1D ℓ) (outwardNormal1D ℓ) (lift1D g) := by
  obtain ⟨⟨hd0, h0⟩, ⟨hdℓ, hℓ'⟩⟩ := (neumannBC_lift1D_iff hℓ φ).mp hbc
  have hg0 := hg.differentiable (by norm_num) 0
  have hgℓ := hg.differentiable (by norm_num) ℓ
  rw [neumannBC_lift1D_iff_of_diff hℓ hg0 hgℓ]
  exact ⟨(deriv_eq_of_eqOn_Icc_left hℓ heq hd0 hg0).symm.trans h0,
    (deriv_eq_of_eqOn_Icc_right hℓ heq hdℓ hgℓ).symm.trans hℓ'⟩

private lemma logistic_robin_eqOn {ℓ σ : ℝ} (hℓ : 0 < ℓ) (hσ : 0 < σ) {φ g : ℝ → ℝ}
    (heq : Set.EqOn φ g (Icc 0 ℓ)) (hg : ContDiff ℝ 2 g)
    (hbc : robinBC (boundary1D ℓ) (outwardNormal1D ℓ) σ (lift1D φ)) :
    robinBC (boundary1D ℓ) (outwardNormal1D ℓ) σ (lift1D g) := by
  obtain ⟨⟨hd0, h0⟩, ⟨hdℓ, hℓ'⟩⟩ := (robinBC_outward_lift1D_iff hℓ σ φ).mp hbc
  have hg0 := hg.differentiable (by norm_num) 0
  have hgℓ := hg.differentiable (by norm_num) ℓ
  rw [robinBC_outward_lift1D_iff_of_diff hℓ σ hg0 hgℓ]
  rw [← heq ⟨le_rfl, hℓ.le⟩, ← deriv_eq_of_eqOn_Icc_left hℓ heq (hd0 hσ.ne') hg0]
  rw [← heq ⟨hℓ.le, le_rfl⟩, ← deriv_eq_of_eqOn_Icc_right hℓ heq (hdℓ hσ.ne') hgℓ]
  exact ⟨h0, hℓ'⟩

private lemma logistic_periodic_elliptic_eq {L d b : ℝ} (P : ℝ → Prop)
    {m ψ₁ ψ₂ : EuclideanSpace ℝ (Fin 1) → ℝ}
    (hP₁ : ∀ x : EuclideanSpace ℝ (Fin 1), P (ψ₁ x))
    (hP₂ : ∀ x : EuclideanSpace ℝ (Fin 1), P (ψ₂ x))
    (hU : ∀ ⦃φ₁ φ₂ : ℝ → ℝ⦄, ContDiff ℝ 2 φ₁ → ContDiff ℝ 2 φ₂ →
      Function.Periodic φ₁ L → Function.Periodic φ₂ L →
      (∀ r : ℝ, P (φ₁ r)) → (∀ r : ℝ, P (φ₂ r)) →
      (∃ x₀ : ℝ, φ₁ x₀ ≠ 0) → (∃ x₀ : ℝ, φ₂ x₀ ≠ 0) →
      (∀ r : ℝ, -d * iteratedDeriv 2 φ₁ r = unlift1D m r * φ₁ r - b * φ₁ r ^ 2) →
      (∀ r : ℝ, -d * iteratedDeriv 2 φ₂ r = unlift1D m r * φ₂ r - b * φ₂ r ^ 2) →
      ∀ r : ℝ, φ₁ r = φ₂ r)
    {g₁ g₂ : ↥(univ : Set (EuclideanSpace ℝ (Fin 1))) → ℝ}
    (h₁ : ContDiffOn ℝ 2 ψ₁ univ ∧ periodicBC (fun _ : Fin 1 ↦ L) ψ₁ ∧
      ∀ x ∈ univ, -d * Δ ψ₁ x = heteroLogisticReaction (m, b) x (ψ₁ x))
    (h₂ : ContDiffOn ℝ 2 ψ₂ univ ∧ periodicBC (fun _ : Fin 1 ↦ L) ψ₂ ∧
      ∀ x ∈ univ, -d * Δ ψ₂ x = heteroLogisticReaction (m, b) x (ψ₂ x))
    (hg₁ : ∀ x : ↥(univ : Set (EuclideanSpace ℝ (Fin 1))), g₁ x = ψ₁ x.1)
    (hg₂ : ∀ x : ↥(univ : Set (EuclideanSpace ℝ (Fin 1))), g₂ x = ψ₂ x.1)
    (hn₁ : g₁ ≠ 0) (hn₂ : g₂ ≠ 0) : g₁ = g₂ := by
  obtain ⟨x₁, _, hne₁⟩ := logistic_exists_ne_zero_of_ne hg₁ hn₁
  obtain ⟨x₂, _, hne₂⟩ := logistic_exists_ne_zero_of_ne hg₂ hn₂
  have hpde {ψ : EuclideanSpace ℝ (Fin 1) → ℝ}
      (hp : ∀ x ∈ (univ : Set (EuclideanSpace ℝ (Fin 1))),
        -d * Δ ψ x = heteroLogisticReaction (m, b) x (ψ x)) r :
      -d * iteratedDeriv 2 (unlift1D ψ) r = unlift1D m r * unlift1D ψ r - b * unlift1D ψ r ^ 2 := by
    let x := euclideanFin1EquivReal.symm r
    have hx := hp x (mem_univ _)
    have hop := ellipticOp_param1D_lift1D 1 0 0 (unlift1D ψ) x
    have hdrift : (param1D 1 0 0).2.1 = 0 := by
      ext i; fin_cases i; exact param1D_drift_zero 1 0 0 0
    have hψ_lift : lift1D (unlift1D ψ) = ψ := lift1D_unlift1D ψ
    rw [hψ_lift, ellipticOp_apply, param1D_fst, hdrift, param1D_growth,
      SturmLiouville.advDiffOp1D_apply] at hop
    simp only [one_mul, inner_zero_left, add_zero, zero_mul, x,
      euclideanFin1EquivReal_symm_apply] at hop
    rw [hop, heteroLogisticReaction_apply] at hx
    dsimp only at hx
    rw [← unlift1D_apply m r, ← unlift1D_apply ψ r] at hx
    exact hx
  have hper {ψ : EuclideanSpace ℝ (Fin 1) → ℝ} (hb : periodicBC (fun _ : Fin 1 ↦ L) ψ) :
      Function.Periodic (unlift1D ψ) L :=
    (periodicBC_lift1D_iff L (unlift1D ψ)).mp (by rwa [lift1D_unlift1D])
  have hcd {ψ : EuclideanSpace ℝ (Fin 1) → ℝ} (hc : ContDiffOn ℝ 2 ψ univ) :
      ContDiff ℝ 2 (unlift1D ψ) :=
    contDiff_lift1D_iff.mp (by rw [lift1D_unlift1D]; exact contDiffOn_univ.mp hc)
  have heq := hU (hcd h₁.1) (hcd h₂.1) (hper h₁.2.1) (hper h₂.2.1)
    (fun r ↦ by rw [unlift1D_apply]; exact hP₁ _)
    (fun r ↦ by rw [unlift1D_apply]; exact hP₂ _)
    ⟨x₁ 0, hne₁⟩ ⟨x₂ 0, hne₂⟩ (hpde h₁.2.2) (hpde h₂.2.2)
  ext ⟨x, _⟩
  rw [hg₁, hg₂]; dsimp only
  have hx_eq (ψ : EuclideanSpace ℝ (Fin 1) → ℝ) : ψ x = unlift1D ψ (x 0) := by
    rw [unlift1D_apply, ← euclideanFin1EquivReal_apply x, euclideanFin1EquivReal.symm_apply_apply]
  rw [hx_eq ψ₁, hx_eq ψ₂]; exact heq (x 0)

private lemma logistic_1d_interval_three_bcs {ℓ σ d b : ℝ} (hℓ : 0 < ℓ) (hσ : 0 < σ)
    (hd : 0 < d) (P : ℝ → Prop) {m : EuclideanSpace ℝ (Fin 1) → ℝ}
    (hm_int : ContinuousOn m (closure (openInterval1D ℓ)))
    (hD : ∀ ⦃ψ₁ ψ₂ : ℝ → ℝ⦄, ContDiff ℝ 2 ψ₁ → ContDiff ℝ 2 ψ₂ →
      (∀ r ∈ Icc 0 ℓ, P (ψ₁ r)) → (∀ r ∈ Icc 0 ℓ, P (ψ₂ r)) →
      (∃ r₀ ∈ Ioo 0 ℓ, ψ₁ r₀ ≠ 0) → (∃ r₀ ∈ Ioo 0 ℓ, ψ₂ r₀ ≠ 0) →
      (∀ r ∈ Icc 0 ℓ, -d * iteratedDeriv 2 ψ₁ r = unlift1D m r * ψ₁ r - b * ψ₁ r ^ 2) →
      (∀ r ∈ Icc 0 ℓ, -d * iteratedDeriv 2 ψ₂ r = unlift1D m r * ψ₂ r - b * ψ₂ r ^ 2) →
      ψ₁ 0 = 0 ∧ ψ₁ ℓ = 0 → ψ₂ 0 = 0 ∧ ψ₂ ℓ = 0 → ∀ r ∈ Icc 0 ℓ, ψ₁ r = ψ₂ r)
    (hN : ∀ ⦃ψ₁ ψ₂ : ℝ → ℝ⦄, ContDiff ℝ 2 ψ₁ → ContDiff ℝ 2 ψ₂ →
      (∀ r ∈ Icc 0 ℓ, P (ψ₁ r)) → (∀ r ∈ Icc 0 ℓ, P (ψ₂ r)) →
      (∃ r₀ ∈ Ioo 0 ℓ, ψ₁ r₀ ≠ 0) → (∃ r₀ ∈ Ioo 0 ℓ, ψ₂ r₀ ≠ 0) →
      (∀ r ∈ Icc 0 ℓ, -d * iteratedDeriv 2 ψ₁ r = unlift1D m r * ψ₁ r - b * ψ₁ r ^ 2) →
      (∀ r ∈ Icc 0 ℓ, -d * iteratedDeriv 2 ψ₂ r = unlift1D m r * ψ₂ r - b * ψ₂ r ^ 2) →
      deriv ψ₁ 0 = 0 ∧ deriv ψ₁ ℓ = 0 → deriv ψ₂ 0 = 0 ∧ deriv ψ₂ ℓ = 0 →
      ∀ r ∈ Icc 0 ℓ, ψ₁ r = ψ₂ r)
    (hR : ∀ ⦃ψ₁ ψ₂ : ℝ → ℝ⦄, ContDiff ℝ 2 ψ₁ → ContDiff ℝ 2 ψ₂ →
      (∀ r ∈ Icc 0 ℓ, P (ψ₁ r)) → (∀ r ∈ Icc 0 ℓ, P (ψ₂ r)) →
      (∃ r₀ ∈ Ioo 0 ℓ, ψ₁ r₀ ≠ 0) → (∃ r₀ ∈ Ioo 0 ℓ, ψ₂ r₀ ≠ 0) →
      (∀ r ∈ Icc 0 ℓ, -d * iteratedDeriv 2 ψ₁ r = unlift1D m r * ψ₁ r - b * ψ₁ r ^ 2) →
      (∀ r ∈ Icc 0 ℓ, -d * iteratedDeriv 2 ψ₂ r = unlift1D m r * ψ₂ r - b * ψ₂ r ^ 2) →
      ψ₁ 0 - σ * deriv ψ₁ 0 = 0 ∧ ψ₁ ℓ + σ * deriv ψ₁ ℓ = 0 →
      ψ₂ 0 - σ * deriv ψ₂ 0 = 0 ∧ ψ₂ ℓ + σ * deriv ψ₂ ℓ = 0 →
      ∀ r ∈ Icc 0 ℓ, ψ₁ r = ψ₂ r) :
    ∀ bc ∈ ({dirichletBC (boundary1D ℓ), neumannBC (boundary1D ℓ) (outwardNormal1D ℓ),
        robinBC (boundary1D ℓ) (outwardNormal1D ℓ) σ} :
          Set ((EuclideanSpace ℝ (Fin 1) → ℝ) → Prop)),
      (d, (m, b)) ∈ nonlinearUniqueSet (openInterval1D ℓ) bc
          {ψ | ∀ x ∈ closure (openInterval1D ℓ), P (ψ x)}
          (fun x z B ↦ heteroLogisticReaction B x z) ∪
        nonlinearDiscreteSet (openInterval1D ℓ) bc
          {ψ | ∀ x ∈ closure (openInterval1D ℓ), P (ψ x)}
          (fun x z B ↦ heteroLogisticReaction B x z) := by
  intro bc hbc
  rcases hbc with rfl | rfl | rfl
  · exact logistic_1d_interval_identifiable hℓ hd hm_int P (dirichletBC (boundary1D ℓ))
      (fun _ _ h₁ h₂ n₁ n₂ e₁ e₂ p₁ p₂ b₁ b₂ ↦
        hD h₁ h₂ n₁ n₂ e₁ e₂ p₁ p₂
          ((dirichletBC_lift1D_iff ℓ _).mp b₁) ((dirichletBC_lift1D_iff ℓ _).mp b₂))
      (fun _ _ heq hcd ↦ logistic_dirichlet_eqOn hℓ heq hcd)
  · exact logistic_1d_interval_identifiable hℓ hd hm_int P
      (neumannBC (boundary1D ℓ) (outwardNormal1D ℓ))
      (fun _ _ h₁ h₂ n₁ n₂ e₁ e₂ p₁ p₂ b₁ b₂ ↦
        hN h₁ h₂ n₁ n₂ e₁ e₂ p₁ p₂
          ((neumannBC_lift1D_iff_of_diff hℓ (h₁.differentiable (by norm_num) 0)
            (h₁.differentiable (by norm_num) ℓ)).mp b₁)
          ((neumannBC_lift1D_iff_of_diff hℓ (h₂.differentiable (by norm_num) 0)
            (h₂.differentiable (by norm_num) ℓ)).mp b₂))
      (fun _ _ heq hcd ↦ logistic_neumann_eqOn hℓ heq hcd)
  · exact logistic_1d_interval_identifiable hℓ hd hm_int P
      (robinBC (boundary1D ℓ) (outwardNormal1D ℓ) σ)
      (fun _ _ h₁ h₂ n₁ n₂ e₁ e₂ p₁ p₂ b₁ b₂ ↦
        hR h₁ h₂ n₁ n₂ e₁ e₂ p₁ p₂
          ((robinBC_outward_lift1D_iff_of_diff hℓ σ (h₁.differentiable (by norm_num) 0)
            (h₁.differentiable (by norm_num) ℓ)).mp b₁)
          ((robinBC_outward_lift1D_iff_of_diff hℓ σ (h₂.differentiable (by norm_num) 0)
            (h₂.differentiable (by norm_num) ℓ)).mp b₂))
      (fun _ _ heq hcd ↦ logistic_robin_eqOn hℓ hσ heq hcd)

private lemma logistic_unlift_continuousOn {ℓ : ℝ} (hℓ : 0 < ℓ)
    {m : EuclideanSpace ℝ (Fin 1) → ℝ} (hm_int : ContinuousOn m (closure (openInterval1D ℓ))) :
    ContinuousOn (unlift1D m) (Icc 0 ℓ) := by
  rw [unlift1D_def]
  exact hm_int.comp euclideanFin1EquivReal.symm.continuous.continuousOn fun s hs ↦ by
    rw [closure_openInterval1D hℓ]; simpa using hs

private lemma logistic_1D_nonneg_interval_bcs {ℓ σ d b : ℝ} (hℓ : 0 < ℓ) (hσ : 0 < σ)
    (hd : 0 < d) (hb : 0 < b) {m : EuclideanSpace ℝ (Fin 1) → ℝ}
    (hm_int : ContinuousOn m (closure (openInterval1D ℓ))) :
    ∀ bc ∈ ({dirichletBC (boundary1D ℓ), neumannBC (boundary1D ℓ) (outwardNormal1D ℓ),
        robinBC (boundary1D ℓ) (outwardNormal1D ℓ) σ} :
          Set ((EuclideanSpace ℝ (Fin 1) → ℝ) → Prop)),
      (d, (m, b)) ∈ nonlinearUniqueSet (openInterval1D ℓ) bc (logisticNonnegIntervalAdm1D ℓ)
          (fun x z B ↦ heteroLogisticReaction B x z) ∪
        nonlinearDiscreteSet (openInterval1D ℓ) bc (logisticNonnegIntervalAdm1D ℓ)
          (fun x z B ↦ heteroLogisticReaction B x z) :=
  let hm_r := logistic_unlift_continuousOn hℓ hm_int
  logistic_1d_interval_three_bcs hℓ hσ hd (0 ≤ ·) hm_int
    (fun _ _ ↦ SemilinearElliptic.unique_nonneg_dirichlet_logistic_1D hℓ hd hb hm_r)
    (fun _ _ ↦ SemilinearElliptic.unique_nonneg_neumann_logistic_1D hℓ hd hb hm_r)
    (fun _ _ ↦ SemilinearElliptic.unique_nonneg_robin_logistic_1D hℓ hd hb hσ hm_r)

private lemma logistic_1D_nonneg_periodic_only {L d b : ℝ} (hL : 0 < L) (hd : 0 < d) (hb : 0 < b)
    {m : EuclideanSpace ℝ (Fin 1) → ℝ} (hm_per : Continuous m) :
    (d, (m, b)) ∈ nonlinearUniqueSet univ (periodicBC fun _ ↦ L) logisticNonnegPeriodicAdm1D
        (fun x z B ↦ heteroLogisticReaction B x z) ∪
      nonlinearDiscreteSet univ (periodicBC fun _ ↦ L) logisticNonnegPeriodicAdm1D
        (fun x z B ↦ heteroLogisticReaction B x z) := by
  have hm_per_r : ContinuousOn (unlift1D m) (Icc 0 L) := by
    rw [unlift1D_def]
    exact (hm_per.comp euclideanFin1EquivReal.symm.continuous).continuousOn
  refine logistic_mem_unique_or_discrete hd fun g₁ hm₁ g₂ hm₂ hn₁ hn₂ ↦ ?_
  obtain ⟨ψ₁, hnn₁, hsol₁, hg₁⟩ := mem_auxNonlinearSolProfiles_iff.mp hm₁
  obtain ⟨ψ₂, hnn₂, hsol₂, hg₂⟩ := mem_auxNonlinearSolProfiles_iff.mp hm₂
  obtain ⟨_, hcd₁, hb₁, hp₁⟩ := (isAuxNonlinearEllipticSol_iff ..).mp hsol₁
  obtain ⟨_, hcd₂, hb₂, hp₂⟩ := (isAuxNonlinearEllipticSol_iff ..).mp hsol₂
  exact logistic_periodic_elliptic_eq (0 ≤ ·) hnn₁ hnn₂
    (fun {_ _} hφ₁ hφ₂ hp₁' hp₂' hnn₁' hnn₂' hn₁' hn₂' he₁ he₂ ↦
      SemilinearElliptic.unique_nonneg_periodic_logistic_1D hL hd hb hm_per_r hφ₁ hφ₂ hp₁' hp₂'
        hnn₁' hnn₂' hn₁' hn₂' he₁ he₂)
    ⟨hcd₁, hb₁, hp₁⟩ ⟨hcd₂, hb₂, hp₂⟩ hg₁ hg₂ hn₁ hn₂

/-- One-dimensional nonnegative logistic identifiability across Dirichlet, Neumann, Robin
($\sigma > 0$), and $L$-periodic BCs: $(d, m, b)$ with $d, b > 0$ lies in
$\mathcal{R} \cup \mathcal{A}_{\mathrm{I}}$. -/
theorem logistic_1D_nonneg_identifiable {ℓ L σ d b : ℝ} (hℓ : 0 < ℓ) (hL : 0 < L)
    (hσ : 0 < σ) (hd : 0 < d) (hb : 0 < b)
    {m : EuclideanSpace ℝ (Fin 1) → ℝ} (hm_int : ContinuousOn m (closure (openInterval1D ℓ)))
    (hm_per : Continuous m) :
    let Ω := openInterval1D ℓ; let dΩ := boundary1D ℓ; let ν := outwardNormal1D ℓ
    let f := fun x z B ↦ heteroLogisticReaction B x z
    ((d, (m, b)) ∈ nonlinearUniqueSet Ω (dirichletBC dΩ) (logisticNonnegIntervalAdm1D ℓ) f ∪
        nonlinearDiscreteSet Ω (dirichletBC dΩ) (logisticNonnegIntervalAdm1D ℓ) f) ∧
    ((d, (m, b)) ∈ nonlinearUniqueSet Ω (neumannBC dΩ ν) (logisticNonnegIntervalAdm1D ℓ) f ∪
        nonlinearDiscreteSet Ω (neumannBC dΩ ν) (logisticNonnegIntervalAdm1D ℓ) f) ∧
    ((d, (m, b)) ∈ nonlinearUniqueSet Ω (robinBC dΩ ν σ) (logisticNonnegIntervalAdm1D ℓ) f ∪
        nonlinearDiscreteSet Ω (robinBC dΩ ν σ) (logisticNonnegIntervalAdm1D ℓ) f) ∧
    ((d, (m, b)) ∈ nonlinearUniqueSet univ (periodicBC fun _ ↦ L) logisticNonnegPeriodicAdm1D f ∪
        nonlinearDiscreteSet univ (periodicBC fun _ ↦ L) logisticNonnegPeriodicAdm1D f) :=
  let hI := logistic_1D_nonneg_interval_bcs hℓ hσ hd hb hm_int
  ⟨hI _ (by simp), hI _ (by simp), hI _ (by simp),
    logistic_1D_nonneg_periodic_only hL hd hb hm_per⟩

/-- Parabolic identifiability for 1D nonnegative logistic trajectories across Dirichlet, Neumann,
Robin ($\sigma > 0$), and $L$-periodic BCs whenever $(d_2 \le d_1 \land b_2 < b_1)$ or
$(d_1 \le d_2 \land b_1 < b_2)$ and $u_t \not\equiv 0$. -/
theorem logistic_1D_nonneg_parabolic_identifiable {ℓ L σ T d₁ d₂ : ℝ}
    {B₁ B₂ : (EuclideanSpace ℝ (Fin 1) → ℝ) × ℝ}
    {u₀ : EuclideanSpace ℝ (Fin 1) → ℝ} {u : EuclideanSpace ℝ (Fin 1) → ℝ → ℝ}
    (hℓ : 0 < ℓ) (hL : 0 < L) (hσ : 0 < σ)
    (hpar : (d₂ ≤ d₁ ∧ B₂.2 < B₁.2) ∨ (d₁ ≤ d₂ ∧ B₁.2 < B₂.2)) :
    let f := fun x z B ↦ heteroLogisticReaction B x z
    (∀ bc ∈ ({dirichletBC (boundary1D ℓ), neumannBC (boundary1D ℓ) (outwardNormal1D ℓ),
        robinBC (boundary1D ℓ) (outwardNormal1D ℓ) σ} :
          Set ((EuclideanSpace ℝ (Fin 1) → ℝ) → Prop)),
      ContinuousOn (B₁.1 - B₂.1) (closure (openInterval1D ℓ)) →
      IsNonlinearRDSol (openInterval1D ℓ) T bc f d₁ B₁ u₀ u →
      IsNonlinearRDSol (openInterval1D ℓ) T bc f d₂ B₂ u₀ u →
      (∀ t ∈ Ioo 0 T, (fun x ↦ u x t) ∈ logisticNonnegIntervalAdm1D ℓ) →
      (∃ x₀ ∈ openInterval1D ℓ, ∃ t₀ ∈ Ioo 0 T, deriv (u x₀) t₀ ≠ 0) → False) ∧
    (Continuous (B₁.1 - B₂.1) →
      IsNonlinearRDSol univ T (periodicBC fun _ ↦ L) f d₁ B₁ u₀ u →
      IsNonlinearRDSol univ T (periodicBC fun _ ↦ L) f d₂ B₂ u₀ u →
      (∀ t ∈ Ioo 0 T, (fun x ↦ u x t) ∈ logisticNonnegPeriodicAdm1D) →
      (∃ x₀ : EuclideanSpace ℝ (Fin 1), ∃ t₀ ∈ Ioo 0 T, deriv (u x₀) t₀ ≠ 0) → False) := by
  refine ⟨fun bc hbc hm h₁ h₂ hadm hut ↦ ?_, fun hm h₁ h₂ hadm hut ↦ ?_⟩
  · rcases hpar with ⟨hd_le, hb_lt⟩ | ⟨hd_le, hb_lt⟩
    · rcases eq_or_lt_of_le hd_le with rfl | hd_lt
      · exact logistic_identifiable_zero_diff h₁ h₂ hut (Or.inl hb_lt.ne')
      · exact thm_nonlinear_scalar (isLinearInParam_heteroLogisticReaction 1) h₁ h₂ hadm hut
          (Or.inl ⟨hd_le, logistic_1D_nonneg_interval_bcs hℓ hσ (sub_pos.mpr hd_lt)
            (sub_pos.mpr hb_lt) hm bc hbc⟩)
    · rcases eq_or_lt_of_le hd_le with rfl | hd_lt
      · exact logistic_identifiable_zero_diff h₁ h₂ hut (Or.inl hb_lt.ne)
      · have hm' : ContinuousOn (B₂.1 - B₁.1) (closure (openInterval1D ℓ)) := by
          simpa only [← neg_sub B₁.1 B₂.1] using hm.neg
        exact thm_nonlinear_scalar (isLinearInParam_heteroLogisticReaction 1) h₁ h₂ hadm hut
          (Or.inr ⟨hd_le, logistic_1D_nonneg_interval_bcs hℓ hσ (sub_pos.mpr hd_lt)
            (sub_pos.mpr hb_lt) hm' bc hbc⟩)
  · have hut' : ∃ x₀ ∈ (univ : Set (EuclideanSpace ℝ (Fin 1))), ∃ t₀ ∈ Ioo 0 T,
        deriv (u x₀) t₀ ≠ 0 := by
      obtain ⟨x₀, t₀, ht₀, hd0⟩ := hut; exact ⟨x₀, mem_univ _, t₀, ht₀, hd0⟩
    rcases hpar with ⟨hd_le, hb_lt⟩ | ⟨hd_le, hb_lt⟩
    · rcases eq_or_lt_of_le hd_le with rfl | hd_lt
      · exact logistic_identifiable_zero_diff h₁ h₂ hut' (Or.inl hb_lt.ne')
      · exact thm_nonlinear_scalar (isLinearInParam_heteroLogisticReaction 1) h₁ h₂ hadm hut'
          (Or.inl ⟨hd_le, logistic_1D_nonneg_periodic_only hL (sub_pos.mpr hd_lt)
            (sub_pos.mpr hb_lt) hm⟩)
    · rcases eq_or_lt_of_le hd_le with rfl | hd_lt
      · exact logistic_identifiable_zero_diff h₁ h₂ hut' (Or.inl hb_lt.ne)
      · have hm' : Continuous (B₂.1 - B₁.1) := by
          simpa only [← neg_sub B₁.1 B₂.1] using hm.neg
        exact thm_nonlinear_scalar (isLinearInParam_heteroLogisticReaction 1) h₁ h₂ hadm hut'
          (Or.inr ⟨hd_le, logistic_1D_nonneg_periodic_only hL (sub_pos.mpr hd_lt)
            (sub_pos.mpr hb_lt) hm'⟩)

private lemma logistic_1D_nonpos_interval_bcs {ℓ σ d b : ℝ} (hℓ : 0 < ℓ) (hσ : 0 < σ)
    (hd : 0 < d) (hb : b < 0) {m : EuclideanSpace ℝ (Fin 1) → ℝ}
    (hm_int : ContinuousOn m (closure (openInterval1D ℓ))) :
    ∀ bc ∈ ({dirichletBC (boundary1D ℓ), neumannBC (boundary1D ℓ) (outwardNormal1D ℓ),
        robinBC (boundary1D ℓ) (outwardNormal1D ℓ) σ} :
          Set ((EuclideanSpace ℝ (Fin 1) → ℝ) → Prop)),
      (d, (m, b)) ∈ nonlinearUniqueSet (openInterval1D ℓ) bc (logisticNonposIntervalAdm1D ℓ)
          (fun x z B ↦ heteroLogisticReaction B x z) ∪
        nonlinearDiscreteSet (openInterval1D ℓ) bc (logisticNonposIntervalAdm1D ℓ)
          (fun x z B ↦ heteroLogisticReaction B x z) :=
  let hm_r := logistic_unlift_continuousOn hℓ hm_int
  logistic_1d_interval_three_bcs hℓ hσ hd (· ≤ 0) hm_int
    (fun _ _ ↦ SemilinearElliptic.unique_nonpos_dirichlet_logistic_1D hℓ hd hb hm_r)
    (fun _ _ ↦ SemilinearElliptic.unique_nonpos_neumann_logistic_1D hℓ hd hb hm_r)
    (fun _ _ ↦ SemilinearElliptic.unique_nonpos_robin_logistic_1D hℓ hd hb hσ hm_r)

private lemma logistic_1D_nonpos_periodic_only {L d b : ℝ} (hL : 0 < L) (hd : 0 < d) (hb : b < 0)
    {m : EuclideanSpace ℝ (Fin 1) → ℝ} (hm_per : Continuous m) :
    (d, (m, b)) ∈ nonlinearUniqueSet univ (periodicBC fun _ ↦ L) logisticNonposPeriodicAdm1D
        (fun x z B ↦ heteroLogisticReaction B x z) ∪
      nonlinearDiscreteSet univ (periodicBC fun _ ↦ L) logisticNonposPeriodicAdm1D
        (fun x z B ↦ heteroLogisticReaction B x z) := by
  have hm_per_r : ContinuousOn (unlift1D m) (Icc 0 L) := by
    rw [unlift1D_def]
    exact (hm_per.comp euclideanFin1EquivReal.symm.continuous).continuousOn
  refine logistic_mem_unique_or_discrete hd fun g₁ hm₁ g₂ hm₂ hn₁ hn₂ ↦ ?_
  obtain ⟨ψ₁, hnp₁, hsol₁, hg₁⟩ := mem_auxNonlinearSolProfiles_iff.mp hm₁
  obtain ⟨ψ₂, hnp₂, hsol₂, hg₂⟩ := mem_auxNonlinearSolProfiles_iff.mp hm₂
  obtain ⟨_, hcd₁, hb₁, hp₁⟩ := (isAuxNonlinearEllipticSol_iff ..).mp hsol₁
  obtain ⟨_, hcd₂, hb₂, hp₂⟩ := (isAuxNonlinearEllipticSol_iff ..).mp hsol₂
  exact logistic_periodic_elliptic_eq (· ≤ 0) hnp₁ hnp₂
    (fun {_ _} hφ₁ hφ₂ hp₁' hp₂' hnp₁' hnp₂' hn₁' hn₂' he₁ he₂ ↦
      SemilinearElliptic.unique_nonpos_periodic_logistic_1D hL hd hb hm_per_r hφ₁ hφ₂ hp₁' hp₂'
        hnp₁' hnp₂' hn₁' hn₂' he₁ he₂)
    ⟨hcd₁, hb₁, hp₁⟩ ⟨hcd₂, hb₂, hp₂⟩ hg₁ hg₂ hn₁ hn₂

/-- One-dimensional nonpositive logistic identifiability ($b < 0$) across Dirichlet, Neumann,
Robin ($\sigma > 0$), and $L$-periodic BCs: $(d, m, b)$ with $d > 0, b < 0$ lies in
$\mathcal{R} \cup \mathcal{A}_{\mathrm{I}}$ over `logisticNonposIntervalAdm1D` /
`logisticNonposPeriodicAdm1D`. -/
theorem logistic_1D_nonpos_identifiable {ℓ L σ d b : ℝ} (hℓ : 0 < ℓ) (hL : 0 < L)
    (hσ : 0 < σ) (hd : 0 < d) (hb : b < 0)
    {m : EuclideanSpace ℝ (Fin 1) → ℝ} (hm_int : ContinuousOn m (closure (openInterval1D ℓ)))
    (hm_per : Continuous m) :
    let Ω := openInterval1D ℓ; let dΩ := boundary1D ℓ; let ν := outwardNormal1D ℓ
    let f := fun x z B ↦ heteroLogisticReaction B x z
    ((d, (m, b)) ∈ nonlinearUniqueSet Ω (dirichletBC dΩ) (logisticNonposIntervalAdm1D ℓ) f ∪
        nonlinearDiscreteSet Ω (dirichletBC dΩ) (logisticNonposIntervalAdm1D ℓ) f) ∧
    ((d, (m, b)) ∈ nonlinearUniqueSet Ω (neumannBC dΩ ν) (logisticNonposIntervalAdm1D ℓ) f ∪
        nonlinearDiscreteSet Ω (neumannBC dΩ ν) (logisticNonposIntervalAdm1D ℓ) f) ∧
    ((d, (m, b)) ∈ nonlinearUniqueSet Ω (robinBC dΩ ν σ) (logisticNonposIntervalAdm1D ℓ) f ∪
        nonlinearDiscreteSet Ω (robinBC dΩ ν σ) (logisticNonposIntervalAdm1D ℓ) f) ∧
    ((d, (m, b)) ∈ nonlinearUniqueSet univ (periodicBC fun _ ↦ L) logisticNonposPeriodicAdm1D f ∪
        nonlinearDiscreteSet univ (periodicBC fun _ ↦ L) logisticNonposPeriodicAdm1D f) :=
  let hI := logistic_1D_nonpos_interval_bcs hℓ hσ hd hb hm_int
  ⟨hI _ (by simp), hI _ (by simp), hI _ (by simp),
    logistic_1D_nonpos_periodic_only hL hd hb hm_per⟩

/-- Parabolic identifiability for 1D nonpositive logistic trajectories ($b < 0$ difference)
across Dirichlet, Neumann, Robin ($\sigma > 0$), and $L$-periodic BCs whenever
$(d_2 \le d_1 \land b_1 < b_2)$ or $(d_1 \le d_2 \land b_2 < b_1)$ and $u_t \not\equiv 0$. -/
theorem logistic_1D_nonpos_parabolic_identifiable {ℓ L σ T d₁ d₂ : ℝ}
    {B₁ B₂ : (EuclideanSpace ℝ (Fin 1) → ℝ) × ℝ}
    {u₀ : EuclideanSpace ℝ (Fin 1) → ℝ} {u : EuclideanSpace ℝ (Fin 1) → ℝ → ℝ}
    (hℓ : 0 < ℓ) (hL : 0 < L) (hσ : 0 < σ)
    (hpar : (d₂ ≤ d₁ ∧ B₁.2 < B₂.2) ∨ (d₁ ≤ d₂ ∧ B₂.2 < B₁.2)) :
    let f := fun x z B ↦ heteroLogisticReaction B x z
    (∀ bc ∈ ({dirichletBC (boundary1D ℓ), neumannBC (boundary1D ℓ) (outwardNormal1D ℓ),
        robinBC (boundary1D ℓ) (outwardNormal1D ℓ) σ} :
          Set ((EuclideanSpace ℝ (Fin 1) → ℝ) → Prop)),
      ContinuousOn (B₁.1 - B₂.1) (closure (openInterval1D ℓ)) →
      IsNonlinearRDSol (openInterval1D ℓ) T bc f d₁ B₁ u₀ u →
      IsNonlinearRDSol (openInterval1D ℓ) T bc f d₂ B₂ u₀ u →
      (∀ t ∈ Ioo 0 T, (fun x ↦ u x t) ∈ logisticNonposIntervalAdm1D ℓ) →
      (∃ x₀ ∈ openInterval1D ℓ, ∃ t₀ ∈ Ioo 0 T, deriv (u x₀) t₀ ≠ 0) → False) ∧
    (Continuous (B₁.1 - B₂.1) →
      IsNonlinearRDSol univ T (periodicBC fun _ ↦ L) f d₁ B₁ u₀ u →
      IsNonlinearRDSol univ T (periodicBC fun _ ↦ L) f d₂ B₂ u₀ u →
      (∀ t ∈ Ioo 0 T, (fun x ↦ u x t) ∈ logisticNonposPeriodicAdm1D) →
      (∃ x₀ : EuclideanSpace ℝ (Fin 1), ∃ t₀ ∈ Ioo 0 T, deriv (u x₀) t₀ ≠ 0) → False) := by
  refine ⟨fun bc hbc hm h₁ h₂ hadm hut ↦ ?_, fun hm h₁ h₂ hadm hut ↦ ?_⟩
  · rcases hpar with ⟨hd_le, hb_lt⟩ | ⟨hd_le, hb_lt⟩
    · rcases eq_or_lt_of_le hd_le with rfl | hd_lt
      · exact logistic_identifiable_zero_diff h₁ h₂ hut (Or.inl hb_lt.ne)
      · exact thm_nonlinear_scalar (isLinearInParam_heteroLogisticReaction 1) h₁ h₂ hadm hut
          (Or.inl ⟨hd_le, logistic_1D_nonpos_interval_bcs hℓ hσ (sub_pos.mpr hd_lt)
            (sub_neg.mpr hb_lt) hm bc hbc⟩)
    · rcases eq_or_lt_of_le hd_le with rfl | hd_lt
      · exact logistic_identifiable_zero_diff h₁ h₂ hut (Or.inl hb_lt.ne')
      · have hm' : ContinuousOn (B₂.1 - B₁.1) (closure (openInterval1D ℓ)) := by
          simpa only [← neg_sub B₁.1 B₂.1] using hm.neg
        exact thm_nonlinear_scalar (isLinearInParam_heteroLogisticReaction 1) h₁ h₂ hadm hut
          (Or.inr ⟨hd_le, logistic_1D_nonpos_interval_bcs hℓ hσ (sub_pos.mpr hd_lt)
            (sub_neg.mpr hb_lt) hm' bc hbc⟩)
  · have hut' : ∃ x₀ ∈ (univ : Set (EuclideanSpace ℝ (Fin 1))), ∃ t₀ ∈ Ioo 0 T,
        deriv (u x₀) t₀ ≠ 0 := by
      obtain ⟨x₀, t₀, ht₀, hd0⟩ := hut; exact ⟨x₀, mem_univ _, t₀, ht₀, hd0⟩
    rcases hpar with ⟨hd_le, hb_lt⟩ | ⟨hd_le, hb_lt⟩
    · rcases eq_or_lt_of_le hd_le with rfl | hd_lt
      · exact logistic_identifiable_zero_diff h₁ h₂ hut' (Or.inl hb_lt.ne)
      · exact thm_nonlinear_scalar (isLinearInParam_heteroLogisticReaction 1) h₁ h₂ hadm hut'
          (Or.inl ⟨hd_le, logistic_1D_nonpos_periodic_only hL (sub_pos.mpr hd_lt)
            (sub_neg.mpr hb_lt) hm⟩)
    · rcases eq_or_lt_of_le hd_le with rfl | hd_lt
      · exact logistic_identifiable_zero_diff h₁ h₂ hut' (Or.inl hb_lt.ne')
      · have hm' : Continuous (B₂.1 - B₁.1) := by
          simpa only [← neg_sub B₁.1 B₂.1] using hm.neg
        exact thm_nonlinear_scalar (isLinearInParam_heteroLogisticReaction 1) h₁ h₂ hadm hut'
          (Or.inr ⟨hd_le, logistic_1D_nonpos_periodic_only hL (sub_pos.mpr hd_lt)
            (sub_neg.mpr hb_lt) hm'⟩)

end Papers.arxiv_2411_17553
end
