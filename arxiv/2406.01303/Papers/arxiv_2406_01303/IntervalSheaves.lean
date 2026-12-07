module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonas Kirchhoff, "A behavioural approach to
   port-controlled systems", arXiv:2406.01303, https://arxiv.org/abs/2406.01303v1. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.CategoryTheory.Category.Preorder
public import Mathlib.CategoryTheory.Types.Basic
public import Mathlib.Order.Interval.Set.OrdConnected
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Order.Interval.Set.ProjIcc
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.ContinuousMap.Interval
import Mathlib.Topology.Order.OrderClosed

/-!
# Interval Sheaves and Classical Behavioural Foundations

This module formalizes the classical Willems behavioural foundations, the open-interval ODE
presheaf, the Schultz--Spivak--Vasilakopoulou category $\mathbf{Int}$ of continuous intervals,
continuous interval sheaves and their morphisms (including binary products and the
characterization of monomorphisms), and continuous curve sheaves from Section 2 (Definitions 2.1,
2.2, 2.5, Remark 2.3, and Example 2.4) of Jonas Kirchhoff, *"A behavioural approach to
port-controlled systems"* (`arXiv:2406.01303v1`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2406_01303.WillemsSystem`: classical behavioural dynamical system
  $(\mathbb{T}, \mathbb{W}, \mathfrak{B})$ on a single time axis.
- `Papers.arxiv_2406_01303.riccatiBlowupSol`,
  `Papers.arxiv_2406_01303.riccatiMaxInterval`,
  `Papers.arxiv_2406_01303.riccatiBlowupSol_unique_and_maximal`,
  `Papers.arxiv_2406_01303.not_exists_common_timeAxis_riccati`: explicit maximal solutions of
  $\dot{x} = x^2$, $x(0) = x_0$ and non-existence of a common nontrivial time axis.
- `Papers.arxiv_2406_01303.ZeroOpenInterval`,
  `Papers.arxiv_2406_01303.openIntervalODEPresheaf`: category of open intervals containing $0$
  and the local $C^1$ ODE solution presheaf $\mathfrak{B}_{f,0}$.
- `Papers.arxiv_2406_01303.ContInterval`,
  `Papers.arxiv_2406_01303.ContIntervalHom`,
  `Papers.arxiv_2406_01303.IsContIntervalSheaf`,
  `Papers.arxiv_2406_01303.ContIntervalSheaf`: the category $\mathbf{Int}$ of continuous
  intervals and the category of continuous interval sheaves, with binary products and
  `ContIntervalSheaf.mono_iff_injective`.
- `Papers.arxiv_2406_01303.ContCurve`,
  `Papers.arxiv_2406_01303.contCurveSheaf`,
  `Papers.arxiv_2406_01303.contCurveShiftSheaf`: continuous $\mathbb{R}^n$-valued curve sheaves
  with and without time-offset tracking.

## Source correspondence

- Definition 2.1 (`Behavioural_arxiv.tex:113-115`): `WillemsSystem`.
- Equation (2.1) (`Behavioural_arxiv.tex:118-126`): `riccatiBlowupSol`, `riccatiMaxInterval`,
  `hasDerivAt_riccatiBlowupSol`, `riccatiBlowupSol_unique_and_maximal`,
  `not_exists_common_timeAxis_riccati`.
- Definition 2.2 and Remark 2.3 (`Behavioural_arxiv.tex:129-153`): Mathlib
  `CategoryTheory.SmallCategory`, `CategoryTheory.Functor`, and
  `presheaf_natTrans_naturality_apply`.
- Example 2.4 (`Behavioural_arxiv.tex:155-165`): `ZeroOpenInterval`,
  `IsOpenIntervalODESol`, `openIntervalODEPresheaf`.
- Definition 2.5 (`Behavioural_arxiv.tex:169-188`): `ContInterval`, `ContIntervalHom`,
  `IsContIntervalSheaf`, `ContIntervalSheaf`, `ContIntervalSheaf.mono_iff_injective`,
  `ContIntervalSheaf.prod`.

## Formalization Notes

- **Section 2, line 123 (`arXiv:2406.01303v1`)**: For $x_0 \neq 0$, the displayed domain of the
  maximal solution $t \mapsto (x_0^{-1} - t)^{-1}$ of $\dot{x} = x^2$, $x(0) = x_0$ is written
  symmetrically as $(-1/|x_0|, 1/|x_0|)$. In fact, the maximal open interval containing $0$ is
  one-sided: $(-\infty, 1/x_0)$ for $x_0 > 0$ and $(1/x_0, \infty)$ for $x_0 < 0$. This is
  formalized via `riccatiMaxInterval` and witnessed at $x_0 = 1$ by
  `riccati_symmetric_interval_not_maximal`.
- **Definition 2.5, line 178 (`arXiv:2406.01303v1`)**: The first sheaf (locality) axiom is printed
  with $\varphi_{t,\tau,0}(x) = \varphi_{t,\tau,0}(x)$ instead of
  $\varphi_{t,\tau,0}(x) = \varphi_{t,\tau,0}(y)$ (and line 186 omits $= x_2$ on the second
  gluing conjunct). `IsContIntervalSheaf` formalizes the standard corrected conditions from
  Schultz--Spivak--Vasilakopoulou, and `not_literal_typo_locality_contCurveShiftSheaf` witnesses
  that the literal line-178 antecedent fails to imply $x = y$ on `contCurveShiftSheaf 1`.
-/

public section

namespace Papers.arxiv_2406_01303

open CategoryTheory Opposite

/-! ### Classical Willems dynamical systems and the Riccati blow-up initial value problem -/

/-- A dynamical system in Willems' classical behavioural sense, consisting of a time axis
$\mathbb{T} \subseteq \mathbb{R}$, a signal space $\mathbb{W}$, and a behaviour
$\mathfrak{B} \subseteq \mathbb{W}^{\mathbb{T}}$ of trajectories defined on all of $\mathbb{T}$. -/
structure WillemsSystem where
  /-- The underlying subset of real times on which every trajectory is defined. -/
  timeAxis : Set ℝ
  /-- The space of instantaneous signal values. -/
  Signal : Type
  /-- The admissible trajectories $\mathbb{T} \to \mathbb{W}$ of the system. -/
  behaviour : Set (timeAxis → Signal)

/-- Explicit maximal solution of the scalar Riccati initial value problem $\dot{x} = x^2$,
$x(0) = x_0$, equal to $0$ for $x_0 = 0$ and $(x_0^{-1} - t)^{-1}$ for $x_0 \neq 0$. -/
@[expose] noncomputable def riccatiBlowupSol (x₀ t : ℝ) : ℝ :=
  if x₀ = 0 then 0 else (x₀⁻¹ - t)⁻¹

/-- Definitional unfolding of `riccatiBlowupSol`. -/
theorem riccatiBlowupSol_def (x₀ t : ℝ) :
    riccatiBlowupSol x₀ t = if x₀ = 0 then 0 else (x₀⁻¹ - t)⁻¹ := rfl

/-- Maximal open existence interval containing $0$ for the scalar Riccati initial value problem
$\dot{x} = x^2$, $x(0) = x_0$: $(-\infty, x_0^{-1})$ when $x_0 > 0$, $(x_0^{-1}, \infty)$ when
$x_0 < 0$, and $\mathbb{R}$ when $x_0 = 0$. -/
@[expose] noncomputable def riccatiMaxInterval (x₀ : ℝ) : Set ℝ :=
  if 0 < x₀ then Set.Iio x₀⁻¹ else if x₀ < 0 then Set.Ioi x₀⁻¹ else Set.univ

/-- Definitional unfolding of `riccatiMaxInterval`. -/
theorem riccatiMaxInterval_def (x₀ : ℝ) :
    riccatiMaxInterval x₀ =
      if 0 < x₀ then Set.Iio x₀⁻¹ else if x₀ < 0 then Set.Ioi x₀⁻¹ else Set.univ := rfl

/-- At initial value $0$, the Riccati solution vanishes identically. -/
@[simp]
theorem riccatiBlowupSol_zero_left (t : ℝ) : riccatiBlowupSol 0 t = 0 := by
  simp [riccatiBlowupSol]

/-- Every Riccati blow-up solution satisfies the initial condition $x(0) = x_0$. -/
@[simp]
theorem riccatiBlowupSol_zero_right (x₀ : ℝ) : riccatiBlowupSol x₀ 0 = x₀ := by
  by_cases hx : x₀ = 0 <;> simp [riccatiBlowupSol, hx]

/-- At initial value $0$, the maximal existence interval is all of $\mathbb{R}$. -/
@[simp]
theorem riccatiMaxInterval_zero : riccatiMaxInterval 0 = Set.univ := by
  simp [riccatiMaxInterval]

/-- For $x_0 > 0$, the maximal existence interval containing $0$ is $(-\infty, x_0^{-1})$. -/
theorem riccatiMaxInterval_of_pos {x₀ : ℝ} (hx : 0 < x₀) :
    riccatiMaxInterval x₀ = Set.Iio x₀⁻¹ := by
  simp [riccatiMaxInterval, hx]

/-- For $x_0 < 0$, the maximal existence interval containing $0$ is $(x_0^{-1}, \infty)$. -/
theorem riccatiMaxInterval_of_neg {x₀ : ℝ} (hx : x₀ < 0) :
    riccatiMaxInterval x₀ = Set.Ioi x₀⁻¹ := by
  have hnot : ¬ (0 < x₀) := not_lt.mpr hx.le
  simp [riccatiMaxInterval, hnot, hx]

/-- The maximal existence interval `riccatiMaxInterval x₀` is an open subset of $\mathbb{R}$. -/
theorem isOpen_riccatiMaxInterval (x₀ : ℝ) : IsOpen (riccatiMaxInterval x₀) := by
  unfold riccatiMaxInterval; split_ifs
  · exact isOpen_Iio
  · exact isOpen_Ioi
  · exact isOpen_univ

/-- The maximal existence interval `riccatiMaxInterval x₀` is order-connected (an interval). -/
theorem ordConnected_riccatiMaxInterval (x₀ : ℝ) :
    Set.OrdConnected (riccatiMaxInterval x₀) := by
  unfold riccatiMaxInterval; split_ifs
  · exact Set.ordConnected_Iio
  · exact Set.ordConnected_Ioi
  · exact Set.ordConnected_univ

/-- The initial time $0$ belongs to `riccatiMaxInterval x₀` for every initial state $x_0$. -/
theorem zero_mem_riccatiMaxInterval (x₀ : ℝ) : (0 : ℝ) ∈ riccatiMaxInterval x₀ := by
  unfold riccatiMaxInterval; split_ifs with hpos hneg
  · exact inv_pos.mpr hpos
  · exact inv_lt_zero.mpr hneg
  · trivial

/-- On `riccatiMaxInterval x₀`, `riccatiBlowupSol x₀` satisfies $\dot{x}(t) = x(t)^2$. -/
theorem hasDerivAt_riccatiBlowupSol (x₀ : ℝ) ⦃t : ℝ⦄ (ht : t ∈ riccatiMaxInterval x₀) :
    HasDerivAt (riccatiBlowupSol x₀) ((riccatiBlowupSol x₀ t) ^ 2) t := by
  by_cases hx : x₀ = 0
  · subst hx
    have hfun : riccatiBlowupSol 0 = fun _ : ℝ ↦ (0 : ℝ) := funext riccatiBlowupSol_zero_left
    rw [hfun]; simpa using hasDerivAt_const t (0 : ℝ)
  · have hsub_ne : x₀⁻¹ - t ≠ 0 := by
      rcases lt_trichotomy 0 x₀ with hpos | rfl | hneg
      · rw [riccatiMaxInterval_of_pos hpos, Set.mem_Iio] at ht; linarith
      · exact absurd rfl hx
      · rw [riccatiMaxInterval_of_neg hneg, Set.mem_Ioi] at ht; linarith
    have hinner : HasDerivAt (fun s : ℝ ↦ x₀⁻¹ - s) (-1) t := by
      simpa using (hasDerivAt_id t).const_sub x₀⁻¹
    have hinv : HasDerivAt (fun s : ℝ ↦ (x₀⁻¹ - s)⁻¹) (-(-1) / (x₀⁻¹ - t) ^ 2) t :=
      hinner.inv hsub_ne
    have heq : riccatiBlowupSol x₀ = fun s : ℝ ↦ (x₀⁻¹ - s)⁻¹ := by
      ext s; simp [riccatiBlowupSol, hx]
    rw [heq]; convert hinv using 1; field_simp [hsub_ne]

/-- Uniqueness of solutions of $\dot{x} = x^2$ on compact forward intervals $[0, r]$ contained
inside the maximal domain of `riccatiBlowupSol x₀`. -/
private theorem riccati_eq_on_nonneg {x₀ r : ℝ} (hr : 0 ≤ r)
    (hrmax : r ∈ riccatiMaxInterval x₀) {x : ℝ → ℝ} (hx0 : x 0 = x₀)
    (hx : ∀ t ∈ Set.Icc 0 r, HasDerivAt x (x t ^ 2) t) :
    x r = riccatiBlowupSol x₀ r := by
  let y := riccatiBlowupSol x₀
  have hy_mem : ∀ t ∈ Set.Icc 0 r, t ∈ riccatiMaxInterval x₀ :=
    (ordConnected_riccatiMaxInterval x₀).out (zero_mem_riccatiMaxInterval x₀) hrmax
  have hy : ∀ t ∈ Set.Icc 0 r, HasDerivAt y (y t ^ 2) t :=
    fun t ht ↦ hasDerivAt_riccatiBlowupSol x₀ (hy_mem t ht)
  obtain ⟨Cx, hCx⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (f := x) (fun t ht ↦ (hx t ht).continuousAt.continuousWithinAt)
  obtain ⟨Cy, hCy⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (f := y) (fun t ht ↦ (hy t ht).continuousAt.continuousWithinAt)
  let K : ℝ := |Cx| + |Cy| + 1
  have hK_bound : ∀ t ∈ Set.Icc 0 r, x t + y t ≤ K := fun t ht ↦ by
    have h1 : x t ≤ |Cx| := (le_abs_self (x t)).trans
      ((Real.norm_eq_abs (x t) ▸ hCx t ht).trans (le_abs_self Cx))
    have h2 : y t ≤ |Cy| := (le_abs_self (y t)).trans
      ((Real.norm_eq_abs (y t) ▸ hCy t ht).trans (le_abs_self Cy))
    linarith
  let φ : ℝ → ℝ := fun t ↦ Real.exp (-2 * K * t) * (x t - y t) ^ 2
  have hφ_deriv : ∀ t ∈ Set.Icc 0 r,
      HasDerivAt φ (2 * Real.exp (-2 * K * t) * (x t - y t) ^ 2 * (x t + y t - K)) t := by
    intro t ht
    have hlin : HasDerivAt (fun s : ℝ ↦ -2 * K * s) (-2 * K) t := by
      simpa using (hasDerivAt_id t).const_mul (-2 * K)
    have hexp : HasDerivAt (fun s ↦ Real.exp (-2 * K * s)) (Real.exp (-2 * K * t) * (-2 * K)) t :=
      (Real.hasDerivAt_exp (-2 * K * t)).comp t hlin
    have hsq : HasDerivAt (fun s ↦ (x s - y s) ^ 2)
        (2 * (x t - y t) ^ 1 * (x t ^ 2 - y t ^ 2)) t := ((hx t ht).sub (hy t ht)).pow 2
    convert hexp.mul hsq using 1; ring
  have hφ_anti : AntitoneOn φ (Set.Icc 0 r) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 r)
      (fun t ht ↦ (hφ_deriv t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hφ_deriv t (interior_subset ht)).hasDerivWithinAt) fun t ht ↦ ?_
    have hnonneg : 0 ≤ 2 * Real.exp (-2 * K * t) * (x t - y t) ^ 2 := by positivity
    exact mul_nonpos_of_nonneg_of_nonpos hnonneg (sub_nonpos.mpr (hK_bound t (interior_subset ht)))
  have hφ0 : φ 0 = 0 := by simp [φ, y, hx0]
  have hφr_le : φ r ≤ 0 := hφ0 ▸ hφ_anti ⟨le_refl 0, hr⟩ ⟨hr, le_refl r⟩ hr
  have hφr_nonneg : 0 ≤ φ r := by dsimp [φ]; positivity
  rcases mul_eq_zero.mp (le_antisymm hφr_le hφr_nonneg) with hexp0 | hsq0
  · exact absurd hexp0 (Real.exp_pos _).ne'
  · exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq0)

/-- Forward blow-up obstruction: when $x_0 > 0$, no solution of $\dot{x} = x^2$, $x(0) = x_0$ on
an interval containing $[0, x_0^{-1}]$ can exist. -/
private theorem riccati_not_mem_inv_of_pos {x₀ : ℝ} (hx₀ : 0 < x₀) {I : Set ℝ}
    (hI_ord : Set.OrdConnected I) (h0 : (0 : ℝ) ∈ I) {x : ℝ → ℝ} (hx0 : x 0 = x₀)
    (hx : ∀ t ∈ I, HasDerivAt x (x t ^ 2) t) : x₀⁻¹ ∉ I := by
  intro hinv
  have hpos_inv : 0 < x₀⁻¹ := inv_pos.mpr hx₀
  have hsub : Set.Icc 0 x₀⁻¹ ⊆ I := hI_ord.out h0 hinv
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (f := x) (fun t ht ↦ (hx t (hsub ht)).continuousAt.continuousWithinAt)
  let B : ℝ := max M 0 + 1
  have hB_pos : 0 < B := by positivity
  let δ : ℝ := min (x₀⁻¹ / 2) (B⁻¹ / 2)
  have hδ_pos : 0 < δ := lt_min (half_pos hpos_inv) (half_pos (inv_pos.mpr hB_pos))
  have hδ_lt : δ < x₀⁻¹ := (min_le_left _ _).trans_lt (half_lt_self hpos_inv)
  let r : ℝ := x₀⁻¹ - δ
  have hr_nonneg : 0 ≤ r := sub_nonneg.mpr hδ_lt.le
  have hr_lt : r < x₀⁻¹ := sub_lt_self x₀⁻¹ hδ_pos
  have hr_mem_max : r ∈ riccatiMaxInterval x₀ := by
    rw [riccatiMaxInterval_of_pos hx₀]; exact hr_lt
  have hxr_eq : x r = riccatiBlowupSol x₀ r :=
    riccati_eq_on_nonneg hr_nonneg hr_mem_max hx0
      (fun t ht ↦ hx t ((Set.Icc_subset_Icc_right hr_lt.le).trans hsub ht))
  have hxr_val : x r = δ⁻¹ := by
    rw [hxr_eq, riccatiBlowupSol, ite_eq_right hx₀.ne']; congr 1; ring
  have hxr_le_M : x r ≤ M :=
    (le_abs_self (x r)).trans (Real.norm_eq_abs (x r) ▸ hM r ⟨hr_nonneg, hr_lt.le⟩)
  have hB_lt_δinv : B < δ⁻¹ :=
    (lt_inv_comm₀ hB_pos hδ_pos).mpr
      ((min_le_right _ _).trans_lt (half_lt_self (inv_pos.mpr hB_pos)))
  have hM_lt_B : M < B := by dsimp [B]; linarith [le_max_left M 0]
  linarith [hxr_val]

/-- Every solution of $\dot{x} = x^2$, $x(0) = x_0$ on an order-connected interval $I$ containing
$0$ has domain contained in `riccatiMaxInterval x₀` and agrees there with `riccatiBlowupSol x₀`. -/
theorem riccatiBlowupSol_unique_and_maximal (x₀ : ℝ) {I : Set ℝ}
    (hI_ord : Set.OrdConnected I) (h0 : (0 : ℝ) ∈ I) {x : ℝ → ℝ} (hx0 : x 0 = x₀)
    (hx : ∀ t ∈ I, HasDerivAt x (x t ^ 2) t) :
    I ⊆ riccatiMaxInterval x₀ ∧ ∀ t ∈ I, x t = riccatiBlowupSol x₀ t := by
  have hsub_max : I ⊆ riccatiMaxInterval x₀ := by
    intro t ht
    rcases lt_trichotomy 0 x₀ with hpos | rfl | hneg
    · rw [riccatiMaxInterval_of_pos hpos, Set.mem_Iio]
      by_contra hge; push Not at hge
      exact riccati_not_mem_inv_of_pos hpos hI_ord h0 hx0 hx
        (hI_ord.out h0 ht ⟨(inv_pos.mpr hpos).le, hge⟩)
    · simp
    · rw [riccatiMaxInterval_of_neg hneg, Set.mem_Ioi]
      by_contra hle; push Not at hle
      let J : Set ℝ := (fun s : ℝ ↦ -s) ⁻¹' I
      have hJ_ord : Set.OrdConnected J := hI_ord.preimage_anti fun _ _ hab ↦ neg_le_neg hab
      let y : ℝ → ℝ := fun s ↦ -x (-s)
      have hy : ∀ s ∈ J, HasDerivAt y (y s ^ 2) s := by
        intro s hs
        have hcomp : HasDerivAt (fun r : ℝ ↦ -x (-r)) (-(x (-s) ^ 2 * (-1))) s :=
          ((hx (-s) hs).comp s (hasDerivAt_id s).neg).neg
        convert hcomp using 1; dsimp [y]; ring
      have hinvJ : (-x₀)⁻¹ ∈ J := by
        simpa [J, inv_neg] using hI_ord.out ht h0 ⟨hle, (inv_lt_zero.mpr hneg).le⟩
      exact riccati_not_mem_inv_of_pos (neg_pos.mpr hneg) hJ_ord (by simpa [J] using h0)
        (by simp [y, hx0]) hy hinvJ
  refine ⟨hsub_max, fun t ht ↦ ?_⟩
  rcases le_or_gt 0 t with ht_nonneg | ht_neg
  · exact riccati_eq_on_nonneg ht_nonneg (hsub_max ht) hx0 (fun s hs ↦ hx s (hI_ord.out h0 ht hs))
  · let y : ℝ → ℝ := fun s ↦ -x (-s)
    have hy_max : -t ∈ riccatiMaxInterval (-x₀) := by
      have ht_max := hsub_max ht
      rcases lt_trichotomy 0 x₀ with hpos | rfl | hneg
      · rw [riccatiMaxInterval_of_neg (neg_lt_zero.mpr hpos), Set.mem_Ioi, inv_neg]
        linarith [inv_pos.mpr hpos]
      · simp
      · rw [riccatiMaxInterval_of_pos (neg_pos.mpr hneg), Set.mem_Iio, inv_neg]
        rw [riccatiMaxInterval_of_neg hneg, Set.mem_Ioi] at ht_max; linarith
    have hy_deriv : ∀ s ∈ Set.Icc 0 (-t), HasDerivAt y (y s ^ 2) s := by
      intro s hs
      have hms : -s ∈ I := hI_ord.out ht h0 ⟨by linarith [hs.2], by linarith [hs.1]⟩
      have hcomp : HasDerivAt (fun r : ℝ ↦ -x (-r)) (-(x (-s) ^ 2 * (-1))) s :=
        ((hx (-s) hms).comp s (hasDerivAt_id s).neg).neg
      convert hcomp using 1; dsimp [y]; ring
    have heq := riccati_eq_on_nonneg (by linarith : 0 ≤ -t) hy_max (by simp [y, hx0]) hy_deriv
    have hxt : x t = -riccatiBlowupSol (-x₀) (-t) := by
      have hy_val : y (-t) = -x t := by dsimp [y]; rw [neg_neg]
      linarith
    rw [hxt]
    by_cases hx0_zero : x₀ = 0
    · simp [hx0_zero]
    · have hnx0 : -x₀ ≠ 0 := neg_ne_zero.mpr hx0_zero
      simp only [riccatiBlowupSol, ite_eq_right hx0_zero, ite_eq_right hnx0, inv_neg]
      have hneg_denom : (-x₀⁻¹ - -t) = -(x₀⁻¹ - t) := by ring
      rw [hneg_denom, inv_neg, neg_neg]

/-- Counterexample showing that at $x_0 = 1$ the symmetric interval $(-1, 1)$ is a strict subset
of $(-\infty, 1)$, on all of which `riccatiBlowupSol 1` solves $\dot{x} = x^2$ with $x(0) = 1$. -/
theorem riccati_symmetric_interval_not_maximal :
    Set.Ioo (-1 : ℝ) 1 ⊂ Set.Iio (1 : ℝ) ∧
      riccatiBlowupSol 1 0 = 1 ∧
      ∀ t ∈ Set.Iio (1 : ℝ), HasDerivAt (riccatiBlowupSol 1) ((riccatiBlowupSol 1 t) ^ 2) t := by
  refine ⟨⟨fun t ht ↦ ht.2, fun hsub ↦ ?_⟩, riccatiBlowupSol_zero_right 1, fun t ht ↦ ?_⟩
  · have hcontra := (hsub (by norm_num : (-2 : ℝ) ∈ Set.Iio (1 : ℝ))).1; linarith
  · apply hasDerivAt_riccatiBlowupSol 1
    rwa [riccatiMaxInterval_of_pos zero_lt_one, inv_one]

/-- There exists no subset $T \subseteq \mathbb{R}$ strictly larger than $\{0\}$ such that for
every initial value $x_0 \in \mathbb{R}$, the initial value problem $\dot{x} = x^2$, $x(0) = x_0$
admits a solution on some open interval $I \supseteq T$. -/
theorem not_exists_common_timeAxis_riccati :
    ¬ ∃ T : Set ℝ, ((0 : ℝ) ∈ T ∧ ∃ tStar ∈ T, tStar ≠ 0) ∧
      ∀ x₀ : ℝ, ∃ (I : Set ℝ) (x : ℝ → ℝ),
        IsOpen I ∧ Set.OrdConnected I ∧ T ⊆ I ∧
        x 0 = x₀ ∧ ∀ t ∈ I, HasDerivAt x (x t ^ 2) t := by
  rintro ⟨T, ⟨h0T, tStar, htStarT, htStarNe⟩, hAll⟩
  obtain ⟨I, x, _, hI_ord, hTI, hx0, hxDeriv⟩ := hAll tStar⁻¹
  have hmax :=
    (riccatiBlowupSol_unique_and_maximal tStar⁻¹ hI_ord (hTI h0T) hx0 hxDeriv).1 (hTI htStarT)
  rcases lt_trichotomy 0 tStar with hpos | rfl | hneg
  · rw [riccatiMaxInterval_of_pos (inv_pos.mpr hpos), inv_inv, Set.mem_Iio] at hmax
    exact lt_irrefl tStar hmax
  · exact htStarNe rfl
  · rw [riccatiMaxInterval_of_neg (inv_lt_zero.mpr hneg), inv_inv, Set.mem_Ioi] at hmax
    exact lt_irrefl tStar hmax

/-! ### Presheaf naturality and the open-interval ODE presheaf -/

/-- Naturality square for a morphism of `Type`-valued presheaves: for $\psi : Y \to X$ in $C$,
restriction along $\psi$ commutes with the components of $\varphi : F \to G$. -/
theorem presheaf_natTrans_naturality {C : Type} [SmallCategory C]
    {F G : Cᵒᵖ ⥤ Type} (φ : F ⟶ G) {X Y : C} (ψ : Y ⟶ X) :
    φ.app (op X) ≫ G.map ψ.op = F.map ψ.op ≫ φ.app (op Y) := (φ.naturality ψ.op).symm

/-- Elementwise naturality square for a morphism of `Type`-valued presheaves. -/
theorem presheaf_natTrans_naturality_apply {C : Type} [SmallCategory C]
    {F G : Cᵒᵖ ⥤ Type} (φ : F ⟶ G) {X Y : C} (ψ : Y ⟶ X) (s : F.obj (op X)) :
    G.map ψ.op (φ.app (op X) s) = φ.app (op Y) (F.map ψ.op s) :=
  congr_fun (congr_arg TypeCat.homEquiv (presheaf_natTrans_naturality φ ψ)) s

/-- An open, order-connected subset of $\mathbb{R}$ (an open interval) containing $0$. -/
@[ext]
structure ZeroOpenInterval where
  /-- The underlying open interval in $\mathbb{R}$. -/
  carrier : Set ℝ
  /-- Openness of the interval. -/
  isOpen : IsOpen carrier
  /-- Order-connectedness of the interval. -/
  ordConnected : Set.OrdConnected carrier
  /-- Membership of the initial time $0$ in the interval. -/
  zero_mem : (0 : ℝ) ∈ carrier

/-- Partial order on `ZeroOpenInterval` given by set inclusion of underlying intervals. -/
instance : PartialOrder ZeroOpenInterval where
  le I J := I.carrier ⊆ J.carrier
  le_refl _ := Set.Subset.rfl
  le_trans _ _ _ hIJ hJK := hIJ.trans hJK
  le_antisymm _ _ hIJ hJI := ZeroOpenInterval.ext (Set.Subset.antisymm hIJ hJI)

/-- Ordering characterization on `ZeroOpenInterval`. -/
@[simp]
theorem ZeroOpenInterval.le_iff {I J : ZeroOpenInterval} : I ≤ J ↔ I.carrier ⊆ J.carrier := Iff.rfl

/-- The whole real line $\mathbb{R}$ as an open interval containing $0$. -/
@[expose] def ZeroOpenInterval.univ : ZeroOpenInterval where
  carrier := Set.univ
  isOpen := by exact isOpen_univ
  ordConnected := by exact Set.ordConnected_univ
  zero_mem := by trivial

/-- `ZeroOpenInterval` is inhabited by $\mathbb{R}$. -/
instance : Inhabited ZeroOpenInterval := ⟨ZeroOpenInterval.univ⟩

/-- Predicate stating that $x : I \to \mathbb{R}^n$ is a $C^1$ curve on the open interval $I$
solving the ordinary differential equation $\dot{x}(t) = f(t, x(t))$ at every $t \in I$. -/
@[expose] def IsOpenIntervalODESol (n : ℕ) (f : ℝ × (Fin n → ℝ) → (Fin n → ℝ))
    (I : ZeroOpenInterval) (x : I.carrier → (Fin n → ℝ)) : Prop :=
  ∃ xExt : ℝ → (Fin n → ℝ), ContDiffOn ℝ 1 xExt I.carrier ∧
    (∀ t : I.carrier, xExt t.1 = x t) ∧
    ∀ t : I.carrier, derivWithin xExt I.carrier t.1 = f (t.1, x t)

/-- Definitional unfolding of `IsOpenIntervalODESol`. -/
theorem IsOpenIntervalODESol_def (n : ℕ) (f : ℝ × (Fin n → ℝ) → (Fin n → ℝ))
    (I : ZeroOpenInterval) (x : I.carrier → (Fin n → ℝ)) :
    IsOpenIntervalODESol n f I x ↔
      ∃ xExt : ℝ → (Fin n → ℝ), ContDiffOn ℝ 1 xExt I.carrier ∧
        (∀ t : I.carrier, xExt t.1 = x t) ∧
        ∀ t : I.carrier, derivWithin xExt I.carrier t.1 = f (t.1, x t) := by rfl

/-- Restricting a $C^1$ open-interval ODE solution from $I$ to a subinterval $J \subseteq I$
yields a $C^1$ ODE solution on $J$. -/
theorem IsOpenIntervalODESol.restrict {n : ℕ} {f : ℝ × (Fin n → ℝ) → (Fin n → ℝ)}
    {I J : ZeroOpenInterval} (hJI : J ≤ I) {x : I.carrier → (Fin n → ℝ)}
    (hx : IsOpenIntervalODESol n f I x) :
    IsOpenIntervalODESol n f J (fun t ↦ x ⟨t.1, hJI t.2⟩) := by
  obtain ⟨xExt, hC1, heq, hderiv⟩ := hx
  refine ⟨xExt, hC1.mono hJI, fun t ↦ heq ⟨t.1, hJI t.2⟩, fun t ↦ ?_⟩
  rw [derivWithin_of_isOpen J.isOpen t.2, ← derivWithin_of_isOpen I.isOpen (hJI t.2)]
  exact hderiv ⟨t.1, hJI t.2⟩

/-- The `Type`-valued presheaf $\mathfrak{B}_{f,0}$ over `ZeroOpenInterval` assigning to each
open interval $I \ni 0$ the set of $C^1$ solutions of $\dot{x}(t) = f(t, x(t))$ on $I$, with
restriction maps given by restriction of functions to subintervals. -/
@[expose] def openIntervalODEPresheaf (n : ℕ)
    (f : ℝ × (Fin n → ℝ) → (Fin n → ℝ)) : ZeroOpenIntervalᵒᵖ ⥤ Type where
  obj I := { x : I.unop.carrier → (Fin n → ℝ) // IsOpenIntervalODESol n f I.unop x }
  map ψ := TypeCat.ofHom fun x ↦
    ⟨fun t ↦ x.1 ⟨t.1, (leOfHom ψ.unop) t.2⟩, x.2.restrict (leOfHom ψ.unop)⟩
  map_id _ := by ext x t; rfl
  map_comp _ _ := by ext x t; rfl

/-- Evaluation of restriction maps in `openIntervalODEPresheaf`. -/
@[simp]
theorem openIntervalODEPresheaf_map_apply_coe (n : ℕ)
    (f : ℝ × (Fin n → ℝ) → (Fin n → ℝ)) {I J : ZeroOpenInterval} (hJI : J ⟶ I)
    (x : (openIntervalODEPresheaf n f).obj (op I)) (t : J.carrier) :
    (((openIntervalODEPresheaf n f).map hJI.op x).1 t) = x.1 ⟨t.1, (leOfHom hJI) t.2⟩ := rfl

/-! ### The category $\mathbf{Int}$ of continuous intervals and continuous interval sheaves -/

/-- An object of the category $\mathbf{Int}$ of continuous intervals, represented by its
nonnegative length $a \in \mathbb{R}_{\ge 0}$ (modeling the compact interval $[0, a]$). -/
@[ext]
structure ContInterval where
  /-- Length of the compact interval $[0, \mathrm{val}]$. -/
  val : ℝ
  /-- Nonnegativity of the interval length. -/
  nonneg : 0 ≤ val

/-- The degenerate continuous interval $[0, 0]$ of length $0$. -/
@[expose] def zeroInterval : ContInterval where
  val := 0
  nonneg := by exact le_refl 0

/-- Length of `zeroInterval` is $0$. -/
@[simp]
theorem zeroInterval_val : zeroInterval.val = 0 := rfl

/-- `ContInterval` is inhabited by `zeroInterval`. -/
instance : Inhabited ContInterval := ⟨zeroInterval⟩

/-- Complementary continuous interval of length $t - \tau$ for $0 \le \tau \le t$. -/
@[expose] def subInterval (t τ : ContInterval) (h : τ.val ≤ t.val) : ContInterval where
  val := t.val - τ.val
  nonneg := by exact sub_nonneg.mpr h

/-- Length of `subInterval t τ h` is $t - \tau$. -/
@[simp]
theorem subInterval_val (t τ : ContInterval) (h : τ.val ≤ t.val) :
    (subInterval t τ h).val = t.val - τ.val := rfl

/-- A morphism $a \to b$ in the category $\mathbf{Int}$ of continuous intervals, given by a
translation offset $\sigma \in [0, b - a]$ embedding $[0, a]$ into $[0, b]$ as
$[\sigma, \sigma + a]$. -/
@[ext]
structure ContIntervalHom (a b : ContInterval) where
  /-- Translation offset of the subinterval embedding. -/
  offset : ℝ
  /-- Nonnegativity of the translation offset. -/
  offset_nonneg : 0 ≤ offset
  /-- Upper bound ensuring $[\mathrm{offset}, \mathrm{offset} + a] \subseteq [0, b]$. -/
  offset_le : offset ≤ b.val - a.val

/-- A morphism $a \to b$ in $\mathbf{Int}$ exists if and only if $a \le b$. -/
theorem contIntervalHom_nonempty_iff (a b : ContInterval) :
    Nonempty (ContIntervalHom a b) ↔ a.val ≤ b.val :=
  ⟨fun ⟨f⟩ ↦ by linarith [f.offset_nonneg, f.offset_le],
   fun hab ↦ ⟨⟨0, le_refl 0, sub_nonneg.mpr hab⟩⟩⟩

/-- Translating $s \in [0, a]$ by the offset of $f : a \to b$ lands in $[0, b]$. -/
theorem ContIntervalHom.add_offset_mem_Icc {a b : ContInterval} (f : ContIntervalHom a b)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) a.val) : s + f.offset ∈ Set.Icc (0 : ℝ) b.val :=
  ⟨add_nonneg hs.1 f.offset_nonneg, by linarith [hs.2, f.offset_le]⟩

/-- Small category structure on `ContInterval` ($\mathbf{Int}$), with identity offset $0$ and
composition given by addition of offsets. -/
instance : SmallCategory ContInterval where
  Hom := ContIntervalHom
  id _ := ⟨0, by exact le_refl 0, by linarith⟩
  comp f g := ⟨f.offset + g.offset, by exact add_nonneg f.offset_nonneg g.offset_nonneg,
    by linarith [f.offset_le, g.offset_le]⟩
  id_comp f := by exact ContIntervalHom.ext (zero_add f.offset)
  comp_id f := by exact ContIntervalHom.ext (add_zero f.offset)
  assoc f g h := by exact ContIntervalHom.ext (add_assoc f.offset g.offset h.offset)

/-- Extensionality of morphisms in `ContInterval` via their real offsets. -/
@[ext]
theorem contInterval_hom_ext {a b : ContInterval} {f g : a ⟶ b} (h : f.offset = g.offset) :
    f = g := ContIntervalHom.ext h

/-- The identity morphism in `ContInterval` has offset $0$. -/
@[simp]
theorem contInterval_id_offset (a : ContInterval) : (𝟙 a : a ⟶ a).offset = 0 := rfl

/-- Composition of morphisms in `ContInterval` adds their offsets. -/
@[simp]
theorem contInterval_comp_offset {a b c : ContInterval} (f : a ⟶ b) (g : b ⟶ c) :
    (f ≫ g).offset = f.offset + g.offset := rfl

/-- Left subinterval inclusion $[0, \tau] \hookrightarrow [0, t]$ at offset $0$. -/
@[expose] def leftHom (τ t : ContInterval) (h : τ.val ≤ t.val) : τ ⟶ t where
  offset := 0
  offset_nonneg := by exact le_refl 0
  offset_le := by exact sub_nonneg.mpr h

/-- Offset of `leftHom` is $0$. -/
@[simp]
theorem leftHom_offset (τ t : ContInterval) (h : τ.val ≤ t.val) :
    (leftHom τ t h).offset = 0 := rfl

/-- Right subinterval inclusion $[0, t - \tau] \hookrightarrow [0, t]$ at offset $\tau$. -/
@[expose] def rightHom (τ t : ContInterval) (h : τ.val ≤ t.val) : subInterval t τ h ⟶ t where
  offset := τ.val
  offset_nonneg := by exact τ.nonneg
  offset_le := by simp [subInterval]

/-- Offset of `rightHom` is $\tau$. -/
@[simp]
theorem rightHom_offset (τ t : ContInterval) (h : τ.val ≤ t.val) :
    (rightHom τ t h).offset = τ.val := rfl

/-- Left endpoint inclusion $[0, 0] \hookrightarrow [0, a]$ at offset $0$. -/
@[expose] def startPtHom (a : ContInterval) : zeroInterval ⟶ a where
  offset := 0
  offset_nonneg := by exact le_refl 0
  offset_le := by simp [zeroInterval, a.nonneg]

/-- Offset of `startPtHom` is $0$. -/
@[simp]
theorem startPtHom_offset (a : ContInterval) : (startPtHom a).offset = 0 := rfl

/-- Right endpoint inclusion $[0, 0] \hookrightarrow [0, a]$ at offset $a$. -/
@[expose] def endPtHom (a : ContInterval) : zeroInterval ⟶ a where
  offset := a.val
  offset_nonneg := by exact a.nonneg
  offset_le := by simp [zeroInterval]

/-- Offset of `endPtHom` is $a$. -/
@[simp]
theorem endPtHom_offset (a : ContInterval) : (endPtHom a).offset = a.val := rfl

/-- Commutative square in $\mathbf{Int}$ identifying the start point of $[0, t - \tau]$ at offset
$\tau$ with the end point of $[0, \tau]$ inside $[0, t]$. -/
theorem startPtHom_comp_rightHom_eq_endPtHom_comp_leftHom
    (t τ : ContInterval) (h : τ.val ≤ t.val) :
    startPtHom (subInterval t τ h) ≫ rightHom τ t h = endPtHom τ ≫ leftHom τ t h := by
  ext; simp

/-- Continuous interval sheaf condition on a `Type`-valued presheaf over $\mathbf{Int}$,
requiring locality and gluing across every decomposition $[0, t] = [0, \tau] \cup [\tau, t]$. -/
structure IsContIntervalSheaf (F : ContIntervalᵒᵖ ⥤ Type) : Prop where
  /-- Two sections over $[0, t]$ whose restrictions to $[0, \tau]$ and $[\tau, t]$ coincide are
  equal. -/
  locality :
    ∀ (t τ : ContInterval) (h : τ.val ≤ t.val) (x y : F.obj (op t)),
      F.map (leftHom τ t h).op x = F.map (leftHom τ t h).op y →
      F.map (rightHom τ t h).op x = F.map (rightHom τ t h).op y →
      x = y
  /-- Any pair of sections on $[0, \tau]$ and $[0, t - \tau]$ agreeing at the junction glues to a
  section on $[0, t]$. -/
  gluing :
    ∀ (t τ : ContInterval) (h : τ.val ≤ t.val)
      (x₁ : F.obj (op τ)) (x₂ : F.obj (op (subInterval t τ h))),
      F.map (startPtHom (subInterval t τ h)).op x₂ = F.map (endPtHom τ).op x₁ →
      ∃ x₀ : F.obj (op t),
        F.map (leftHom τ t h).op x₀ = x₁ ∧
        F.map (rightHom τ t h).op x₀ = x₂

/-- Unique gluing property for a continuous interval sheaf: any compatible pair of sections on
$[0, \tau]$ and $[0, t - \tau]$ glues to a unique section on $[0, t]$. -/
theorem IsContIntervalSheaf.existsUnique_gluing {F : ContIntervalᵒᵖ ⥤ Type}
    (hF : IsContIntervalSheaf F) (t τ : ContInterval) (h : τ.val ≤ t.val)
    (x₁ : F.obj (op τ)) (x₂ : F.obj (op (subInterval t τ h)))
    (hcompat : F.map (startPtHom (subInterval t τ h)).op x₂ = F.map (endPtHom τ).op x₁) :
    ∃! x₀ : F.obj (op t),
      F.map (leftHom τ t h).op x₀ = x₁ ∧ F.map (rightHom τ t h).op x₀ = x₂ := by
  obtain ⟨x₀, hx₁, hx₂⟩ := hF.gluing t τ h x₁ x₂ hcompat
  exact ⟨x₀, ⟨hx₁, hx₂⟩, fun y ⟨hy₁, hy₂⟩ ↦
    hF.locality t τ h y x₀ (hy₁.trans hx₁.symm) (hy₂.trans hx₂.symm)⟩

/-- A continuous interval sheaf over $\mathbf{Int}$ with values in `Type`. -/
structure ContIntervalSheaf where
  /-- The underlying `Type`-valued presheaf on $\mathbf{Int}$. -/
  presheaf : ContIntervalᵒᵖ ⥤ Type
  /-- Proof that `presheaf` satisfies continuous-interval locality and gluing. -/
  isSheaf : IsContIntervalSheaf presheaf

/-- A morphism of continuous interval sheaves is a natural transformation between their underlying
presheaves. -/
@[ext]
structure ContIntervalSheafHom (F G : ContIntervalSheaf) where
  /-- Underlying natural transformation of `Type`-valued presheaves. -/
  natTrans : F.presheaf ⟶ G.presheaf

/-- Component of a continuous interval sheaf morphism at $X \in \mathbf{Int}^{\mathrm{op}}$. -/
abbrev ContIntervalSheafHom.app {F G : ContIntervalSheaf} (f : ContIntervalSheafHom F G)
    (X : ContIntervalᵒᵖ) : F.presheaf.obj X ⟶ G.presheaf.obj X :=
  f.natTrans.app X

/-- Category structure on `ContIntervalSheaf` with morphisms given by `ContIntervalSheafHom`. -/
instance : Category ContIntervalSheaf where
  Hom := ContIntervalSheafHom
  id F := ⟨𝟙 F.presheaf⟩
  comp f g := ⟨f.natTrans ≫ g.natTrans⟩
  id_comp f := by exact ContIntervalSheafHom.ext (Category.id_comp f.natTrans)
  comp_id f := by exact ContIntervalSheafHom.ext (Category.comp_id f.natTrans)
  assoc f g h := by exact ContIntervalSheafHom.ext (Category.assoc f.natTrans g.natTrans h.natTrans)

namespace ContIntervalSheaf

/-- Pointwise extensionality for morphisms of continuous interval sheaves. -/
@[ext]
theorem hom_ext {F G : ContIntervalSheaf} {f g : F ⟶ G}
    (h : ∀ (τ : ContInterval) (x : F.presheaf.obj (op τ)), f.app (op τ) x = g.app (op τ) x) :
    f = g := by
  apply ContIntervalSheafHom.ext; apply NatTrans.ext; funext X; ext x; exact h X.unop x

/-- Underlying natural transformation of the identity sheaf morphism. -/
@[simp]
theorem id_natTrans (F : ContIntervalSheaf) : (𝟙 F : F ⟶ F).natTrans = 𝟙 F.presheaf := rfl

/-- Underlying natural transformation of a composition of sheaf morphisms. -/
@[simp]
theorem comp_natTrans {F G H : ContIntervalSheaf} (f : F ⟶ G) (g : G ⟶ H) :
    (f ≫ g).natTrans = f.natTrans ≫ g.natTrans := rfl

/-- Identity morphism component on a continuous interval sheaf. -/
@[simp]
theorem id_app_apply (F : ContIntervalSheaf) (X : ContIntervalᵒᵖ) (x : F.presheaf.obj X) :
    (𝟙 F : F ⟶ F).app X x = x := rfl

/-- Composition of morphisms on a continuous interval sheaf evaluated on a section. -/
@[simp]
theorem comp_app_apply {F G H : ContIntervalSheaf} (f : F ⟶ G) (g : G ⟶ H)
    (X : ContIntervalᵒᵖ) (x : F.presheaf.obj X) :
    (f ≫ g).app X x = g.app X (f.app X x) := rfl

/-- Naturality of a continuous interval sheaf morphism on elements. -/
theorem hom_naturality_apply {F G : ContIntervalSheaf} (f : F ⟶ G) {τ₁ τ₀ : ContInterval}
    (s : τ₀ ⟶ τ₁) (x : F.presheaf.obj (op τ₁)) :
    G.presheaf.map s.op (f.app (op τ₁) x) = f.app (op τ₀) (F.presheaf.map s.op x) :=
  presheaf_natTrans_naturality_apply f.natTrans s x

/-- Every representable presheaf $a \mapsto \mathrm{Hom}_{\mathbf{Int}}(a, \tau)$ on
`ContInterval` is a continuous interval sheaf. -/
private def yonedaSheaf (τ : ContInterval) : ContIntervalSheaf where
  presheaf :=
    { obj := fun A ↦ A.unop ⟶ τ
      map := fun f ↦ TypeCat.ofHom fun g ↦ f.unop ≫ g
      map_id := by intro A; ext g; simp
      map_comp := by intro A B C f h; ext g; simp }
  isSheaf := by
    refine ⟨fun t σ h x y hleft _ ↦ ?_, fun t σ h x₁ x₂ hcompat ↦ ?_⟩
    · ext; simpa using congr_arg ContIntervalHom.offset hleft
    · have hoff : x₂.offset = σ.val + x₁.offset := by
        simpa using congr_arg ContIntervalHom.offset hcompat
      refine ⟨⟨x₁.offset, x₁.offset_nonneg, ?_⟩, ?_, ?_⟩
      · have hx₂ := x₂.offset_le; simp only [subInterval_val] at hx₂; linarith
      · ext; simp
      · ext; simpa [add_comm] using hoff.symm

/-- Yoneda morphism from `yonedaSheaf τ` to `F` representing a section `x ∈ F(τ)`. -/
private def yonedaLift (F : ContIntervalSheaf) (τ : ContInterval)
    (x : F.presheaf.obj (op τ)) : yonedaSheaf τ ⟶ F where
  natTrans :=
    { app := fun A ↦ TypeCat.ofHom fun g ↦ F.presheaf.map g.op x
      naturality := fun {A B} s ↦ by
        ext (g : unop A ⟶ τ)
        change F.presheaf.map (s.unop ≫ g).op x = F.presheaf.map s (F.presheaf.map g.op x)
        have hcomp : F.presheaf.map (s.unop ≫ g).op = F.presheaf.map g.op ≫ F.presheaf.map s := by
          have hs : s = s.unop.op := (Quiver.Hom.op_unop s).symm
          rw [op_comp, F.presheaf.map_comp, ← hs]
        exact congr_fun (congr_arg TypeCat.homEquiv hcomp) x }

/-- A morphism $f : F \to G$ in `ContIntervalSheaf` is a categorical monomorphism if and only if
each component $f_\tau : F(\tau) \to G(\tau)$ is injective. -/
theorem mono_iff_injective {F G : ContIntervalSheaf} (f : F ⟶ G) :
    Mono f ↔ ∀ τ : ContInterval, Function.Injective (f.app (op τ)) := by
  constructor
  · intro hf τ x₁ x₂ hfx
    have hcomm : yonedaLift F τ x₁ ≫ f = yonedaLift F τ x₂ ≫ f := by
      ext σ (g : σ ⟶ τ)
      change f.app (op σ) (F.presheaf.map g.op x₁) = f.app (op σ) (F.presheaf.map g.op x₂)
      rw [← hom_naturality_apply f g x₁, ← hom_naturality_apply f g x₂, hfx]
    have heq : yonedaLift F τ x₁ = yonedaLift F τ x₂ := (cancel_mono f).mp hcomm
    have heval := congr_fun (congr_arg TypeCat.homEquiv
      (congr_arg (fun η : yonedaSheaf τ ⟶ F ↦ η.app (op τ)) heq)) (𝟙 τ)
    change F.presheaf.map (𝟙 τ).op x₁ = F.presheaf.map (𝟙 τ).op x₂ at heval
    simpa using heval
  · intro hinj
    refine ⟨fun {H} g₁ g₂ hcomp ↦ ?_⟩
    ext τ z
    apply hinj τ
    exact congr_fun (congr_arg TypeCat.homEquiv
      (congr_arg (fun η : H ⟶ G ↦ η.app (op τ)) hcomp)) z

/-- Binary product $A \times E$ of two continuous interval sheaves, computed sectionwise. -/
@[expose] def prod (A E : ContIntervalSheaf) : ContIntervalSheaf where
  presheaf :=
    { obj := fun X ↦ A.presheaf.obj X × E.presheaf.obj X
      map := fun f ↦ TypeCat.ofHom fun p ↦ (A.presheaf.map f p.1, E.presheaf.map f p.2)
      map_id := by intro X; ext ⟨a, e⟩ <;> simp
      map_comp := by intro X Y Z f g; ext ⟨a, e⟩ <;> simp }
  isSheaf :=
    { locality := fun t τ h x y hleft hright ↦ Prod.ext
        (A.isSheaf.locality t τ h x.1 y.1 (congr_arg Prod.fst hleft) (congr_arg Prod.fst hright))
        (E.isSheaf.locality t τ h x.2 y.2 (congr_arg Prod.snd hleft) (congr_arg Prod.snd hright))
      gluing := fun t τ h x₁ x₂ hcompat ↦ by
        obtain ⟨a₀, ha₁, ha₂⟩ := A.isSheaf.gluing t τ h x₁.1 x₂.1 (congr_arg Prod.fst hcompat)
        obtain ⟨e₀, he₁, he₂⟩ := E.isSheaf.gluing t τ h x₁.2 x₂.2 (congr_arg Prod.snd hcompat)
        exact ⟨(a₀, e₀), Prod.ext ha₁ he₁, Prod.ext ha₂ he₂⟩ }

/-- Object sections of `A.prod E` are Cartesian products of sections of `A` and `E`. -/
theorem prod_presheaf_obj (A E : ContIntervalSheaf) (X : ContIntervalᵒᵖ) :
    (A.prod E).presheaf.obj X = (A.presheaf.obj X × E.presheaf.obj X) := rfl

/-- Restriction maps of `A.prod E` act coordinatewise. -/
@[simp]
theorem prod_presheaf_map_apply (A E : ContIntervalSheaf) {X Y : ContIntervalᵒᵖ} (f : X ⟶ Y)
    (p : A.presheaf.obj X × E.presheaf.obj X) :
    (A.prod E).presheaf.map f p = (A.presheaf.map f p.1, E.presheaf.map f p.2) := rfl

/-- First projection morphism $A \times E \to A$ of continuous interval sheaves. -/
@[expose] def prodFst {A E : ContIntervalSheaf} : A.prod E ⟶ A where
  natTrans :=
    { app := fun _ ↦ TypeCat.ofHom Prod.fst
      naturality := fun {X Y} f ↦ by ext ⟨a, e⟩; rfl }

/-- Evaluation of `prodFst` on a pair of sections. -/
@[simp]
theorem prodFst_app_apply {A E : ContIntervalSheaf} (X : ContIntervalᵒᵖ)
    (p : A.presheaf.obj X × E.presheaf.obj X) :
    (prodFst (A := A) (E := E)).app X p = p.1 := rfl

/-- Second projection morphism $A \times E \to E$ of continuous interval sheaves. -/
@[expose] def prodSnd {A E : ContIntervalSheaf} : A.prod E ⟶ E where
  natTrans :=
    { app := fun _ ↦ TypeCat.ofHom Prod.snd
      naturality := fun {X Y} f ↦ by ext ⟨a, e⟩; rfl }

/-- Evaluation of `prodSnd` on a pair of sections. -/
@[simp]
theorem prodSnd_app_apply {A E : ContIntervalSheaf} (X : ContIntervalᵒᵖ)
    (p : A.presheaf.obj X × E.presheaf.obj X) :
    (prodSnd (A := A) (E := E)).app X p = p.2 := rfl

/-- Universal pairing morphism $\langle f, g \rangle : B \to A \times E$ into the binary product
of continuous interval sheaves. -/
@[expose] def prodLift {B A E : ContIntervalSheaf} (f : B ⟶ A) (g : B ⟶ E) : B ⟶ A.prod E where
  natTrans :=
    { app := fun X ↦ TypeCat.ofHom fun b ↦ (f.app X b, g.app X b)
      naturality := fun {X Y} s ↦ by
        ext b
        exact Prod.ext (hom_naturality_apply f s.unop b).symm
          (hom_naturality_apply g s.unop b).symm }

/-- Evaluation of `prodLift` on a section. -/
@[simp]
theorem prodLift_app_apply {B A E : ContIntervalSheaf} (f : B ⟶ A) (g : B ⟶ E)
    (X : ContIntervalᵒᵖ) (b : B.presheaf.obj X) :
    (prodLift f g).app X b = (f.app X b, g.app X b) := rfl

/-- Composing `prodLift f g` with `prodFst` recovers `f`. -/
@[simp]
theorem prodLift_comp_prodFst {B A E : ContIntervalSheaf} (f : B ⟶ A) (g : B ⟶ E) :
    prodLift f g ≫ prodFst = f := by
  ext τ b; change ((prodLift f g).app (op τ) b).1 = f.app (op τ) b; rfl

/-- Composing `prodLift f g` with `prodSnd` recovers `g`. -/
@[simp]
theorem prodLift_comp_prodSnd {B A E : ContIntervalSheaf} (f : B ⟶ A) (g : B ⟶ E) :
    prodLift f g ≫ prodSnd = g := by
  ext τ b; change ((prodLift f g).app (op τ) b).2 = g.app (op τ) b; rfl

/-- Two morphisms into `A.prod E` are equal if their compositions with both projections agree. -/
theorem prod_hom_ext {B A E : ContIntervalSheaf} {h₁ h₂ : B ⟶ A.prod E}
    (hfst : h₁ ≫ prodFst = h₂ ≫ prodFst) (hsnd : h₁ ≫ prodSnd = h₂ ≫ prodSnd) :
    h₁ = h₂ := by
  ext τ b
  have h1 := congr_fun (congr_arg TypeCat.homEquiv
    (congr_arg (fun η : B ⟶ A ↦ η.app (op τ)) hfst)) b
  have h2 := congr_fun (congr_arg TypeCat.homEquiv
    (congr_arg (fun η : B ⟶ E ↦ η.app (op τ)) hsnd)) b
  exact Prod.ext h1 h2

end ContIntervalSheaf

/-! ### Continuous curve sheaves and locality typo counterexample -/

/-- A continuous curve $[0, \tau] \to \mathbb{R}^n$ over a continuous interval $\tau$. -/
@[ext]
structure ContCurve (n : ℕ) (τ : ContInterval) where
  /-- Underlying function on the compact interval $[0, \tau]$. -/
  toFun : Set.Icc (0 : ℝ) τ.val → (Fin n → ℝ)
  /-- Continuity of the curve on $[0, \tau]$. -/
  continuous_toFun : Continuous toFun

namespace ContCurve

/-- Coercion of a `ContCurve` to its underlying function on $[0, \tau]$. -/
instance (n : ℕ) (τ : ContInterval) :
    CoeFun (ContCurve n τ) (fun _ ↦ Set.Icc (0 : ℝ) τ.val → (Fin n → ℝ)) :=
  ⟨ContCurve.toFun⟩

/-- Applying a constructed `ContCurve` evaluates `toFun`. -/
@[simp]
theorem mk_apply {n : ℕ} {τ : ContInterval}
    (u : Set.Icc (0 : ℝ) τ.val → (Fin n → ℝ)) (hu : Continuous u)
    (t : Set.Icc (0 : ℝ) τ.val) : (⟨u, hu⟩ : ContCurve n τ) t = u t := rfl

/-- Pointwise extensionality for `ContCurve`. -/
theorem ext_apply {n : ℕ} {τ : ContInterval} {u v : ContCurve n τ}
    (h : ∀ t : Set.Icc (0 : ℝ) τ.val, u t = v t) : u = v := ContCurve.ext (funext h)

/-- Zero curve on $[0, \tau]$. -/
instance (n : ℕ) (τ : ContInterval) : Zero (ContCurve n τ) where
  zero := ⟨0, by exact continuous_const⟩

/-- Pointwise addition of continuous curves on $[0, \tau]$. -/
instance (n : ℕ) (τ : ContInterval) : Add (ContCurve n τ) where
  add u v := ⟨u.toFun + v.toFun, by exact u.continuous_toFun.add v.continuous_toFun⟩

/-- Pointwise negation of a continuous curve on $[0, \tau]$. -/
instance (n : ℕ) (τ : ContInterval) : Neg (ContCurve n τ) where
  neg u := ⟨-u.toFun, by exact u.continuous_toFun.neg⟩

/-- Pointwise subtraction of continuous curves on $[0, \tau]$. -/
instance (n : ℕ) (τ : ContInterval) : Sub (ContCurve n τ) where
  sub u v := ⟨u.toFun - v.toFun, by exact u.continuous_toFun.sub v.continuous_toFun⟩

/-- Pointwise scalar multiplication by $r \in \mathbb{R}$ on continuous curves. -/
instance (n : ℕ) (τ : ContInterval) : SMul ℝ (ContCurve n τ) where
  smul r u := ⟨r • u.toFun, by exact continuous_const.smul u.continuous_toFun⟩

/-- Pointwise natural-number scalar multiplication on continuous curves. -/
instance (n : ℕ) (τ : ContInterval) : SMul ℕ (ContCurve n τ) where
  smul k u := ⟨k • u.toFun, by exact continuous_const.smul u.continuous_toFun⟩

/-- Pointwise integer scalar multiplication on continuous curves. -/
instance (n : ℕ) (τ : ContInterval) : SMul ℤ (ContCurve n τ) where
  smul k u := ⟨k • u.toFun, by exact continuous_const.smul u.continuous_toFun⟩

/-- Abelian group structure on `ContCurve n τ` under pointwise operations. -/
instance (n : ℕ) (τ : ContInterval) : AddCommGroup (ContCurve n τ) where
  add_assoc u v w := by apply ContCurve.ext; exact add_assoc u.toFun v.toFun w.toFun
  zero_add u := by apply ContCurve.ext; exact zero_add u.toFun
  add_zero u := by apply ContCurve.ext; exact add_zero u.toFun
  nsmul k u := k • u
  nsmul_zero u := by apply ContCurve.ext; exact zero_smul ℕ u.toFun
  nsmul_succ k u := by apply ContCurve.ext; exact succ_nsmul u.toFun k
  zsmul k u := k • u
  zsmul_zero' u := by apply ContCurve.ext; exact zero_zsmul u.toFun
  zsmul_succ' k u := by apply ContCurve.ext; exact SubNegMonoid.zsmul_succ' k u.toFun
  zsmul_neg' k u := by apply ContCurve.ext; exact SubNegMonoid.zsmul_neg' k u.toFun
  neg_add_cancel u := by apply ContCurve.ext; exact neg_add_cancel u.toFun
  add_comm u v := by apply ContCurve.ext; exact add_comm u.toFun v.toFun
  sub_eq_add_neg u v := by apply ContCurve.ext; exact sub_eq_add_neg u.toFun v.toFun

/-- Real vector space structure on `ContCurve n τ` under pointwise operations. -/
instance (n : ℕ) (τ : ContInterval) : Module ℝ (ContCurve n τ) where
  one_smul u := by apply ContCurve.ext; exact one_smul ℝ u.toFun
  mul_smul r s u := by apply ContCurve.ext; exact mul_smul r s u.toFun
  smul_zero r := by apply ContCurve.ext; exact smul_zero r
  smul_add r u v := by apply ContCurve.ext; exact smul_add r u.toFun v.toFun
  add_smul r s u := by apply ContCurve.ext; exact add_smul r s u.toFun
  zero_smul u := by apply ContCurve.ext; exact zero_smul ℝ u.toFun

/-- Restriction (shift) of a continuous curve $u \in \mathcal{C}([0, \tau_1], \mathbb{R}^n)$ along
a morphism $f : \tau_0 \to \tau_1$ in $\mathbf{Int}$, sending $t \mapsto u(t + f.\mathrm{offset})$.
-/
@[expose] def shift {n : ℕ} {τ₁ τ₀ : ContInterval} (f : τ₀ ⟶ τ₁) (u : ContCurve n τ₁) :
    ContCurve n τ₀ where
  toFun t := u.toFun ⟨t.1 + f.offset, f.add_offset_mem_Icc t.2⟩
  continuous_toFun := by
    exact u.continuous_toFun.comp
      ((continuous_subtype_val.add continuous_const).subtype_mk fun t ↦ f.add_offset_mem_Icc t.2)

/-- Evaluation of `ContCurve.shift` at $t \in [0, \tau_0]$. -/
@[simp]
theorem shift_apply {n : ℕ} {τ₁ τ₀ : ContInterval} (f : τ₀ ⟶ τ₁) (u : ContCurve n τ₁)
    (t : Set.Icc (0 : ℝ) τ₀.val) :
    u.shift f t = u ⟨t.1 + f.offset, f.add_offset_mem_Icc t.2⟩ := rfl

/-- Shifting a continuous curve along the identity morphism leaves it unchanged. -/
@[simp]
theorem shift_id {n : ℕ} {τ : ContInterval} (u : ContCurve n τ) :
    u.shift (𝟙 τ) = u := ext_apply fun t ↦ congr_arg u.toFun (Subtype.ext (add_zero t.1))

/-- Shifting along a composite morphism in `ContInterval` composes shifts contravariantly. -/
@[simp]
theorem shift_comp {n : ℕ} {τ₂ τ₁ τ₀ : ContInterval} (f : τ₀ ⟶ τ₁) (g : τ₁ ⟶ τ₂)
    (u : ContCurve n τ₂) :
    u.shift (f ≫ g) = (u.shift g).shift f :=
  ext_apply fun t ↦ congr_arg u.toFun (Subtype.ext (add_assoc t.1 f.offset g.offset).symm)

/-- `ContCurve.shift f` bundled as an $\mathbb{R}$-linear map. -/
@[expose] def shiftLinearMap {n : ℕ} {τ₁ τ₀ : ContInterval} (f : τ₀ ⟶ τ₁) :
    ContCurve n τ₁ →ₗ[ℝ] ContCurve n τ₀ where
  toFun := shift f
  map_add' _ _ := by apply ContCurve.ext; rfl
  map_smul' _ _ := by apply ContCurve.ext; rfl

/-- Applying `shiftLinearMap` agrees with `shift`. -/
@[simp]
theorem shiftLinearMap_apply {n : ℕ} {τ₁ τ₀ : ContInterval} (f : τ₀ ⟶ τ₁) (u : ContCurve n τ₁) :
    shiftLinearMap f u = u.shift f := rfl

end ContCurve

/-- Gluing continuous curves on $[0, \tau]$ and $[0, t - \tau]$ agreeing at the junction point
$\tau$. -/
theorem exists_glued_continuous_curve {n : ℕ} (t τ : ContInterval) (h : τ.val ≤ t.val)
    (x₁ : ContCurve n τ) (x₂ : ContCurve n (subInterval t τ h))
    (hmatch : x₂ ⟨0, le_refl 0, (subInterval t τ h).nonneg⟩ =
      x₁ ⟨τ.val, τ.nonneg, le_refl τ.val⟩) :
    ∃ x₀ : ContCurve n t,
      x₀.shift (leftHom τ t h) = x₁ ∧ x₀.shift (rightHom τ t h) = x₂ := by
  let zRaw : ℝ → (Fin n → ℝ) := fun s ↦
    if s ≤ τ.val then x₁ (Set.projIcc 0 τ.val τ.nonneg s)
    else x₂ (Set.projIcc 0 (subInterval t τ h).val (subInterval t τ h).nonneg (s - τ.val))
  have hzRaw_cont : Continuous zRaw := by
    refine Continuous.if_le
      (x₁.continuous_toFun.comp continuous_projIcc)
      (x₂.continuous_toFun.comp (continuous_projIcc.comp (continuous_id.sub continuous_const)))
      continuous_id continuous_const (fun s hs ↦ ?_)
    subst hs
    rw [Set.projIcc_of_mem τ.nonneg ⟨τ.nonneg, le_refl _⟩, sub_self,
      Set.projIcc_of_mem (subInterval t τ h).nonneg ⟨le_refl 0, (subInterval t τ h).nonneg⟩]
    exact hmatch.symm
  refine ⟨⟨fun s ↦ zRaw s.1, hzRaw_cont.comp continuous_subtype_val⟩, ?_, ?_⟩
  · refine ContCurve.ext_apply fun s ↦ ?_
    change zRaw (s.1 + (leftHom τ t h).offset) = x₁ s
    rw [leftHom_offset, add_zero]; dsimp [zRaw]
    rw [ite_eq_left s.2.2, Set.projIcc_of_mem τ.nonneg s.2]
  · refine ContCurve.ext_apply fun s ↦ ?_
    change zRaw (s.1 + (rightHom τ t h).offset) = x₂ s
    rw [rightHom_offset]; dsimp [zRaw]
    by_cases hs0 : s.1 = 0
    · have hs_eq : s = ⟨0, le_refl 0, (subInterval t τ h).nonneg⟩ := Subtype.ext hs0
      rw [hs0, zero_add, ite_eq_left (le_refl τ.val),
        Set.projIcc_of_mem τ.nonneg ⟨τ.nonneg, le_refl τ.val⟩, hs_eq]
      exact hmatch.symm
    · have hs_pos : 0 < s.1 := lt_of_le_of_ne s.2.1 (Ne.symm hs0)
      have hnot : ¬ (s.1 + τ.val ≤ τ.val) := by linarith
      rw [ite_eq_right hnot, add_sub_cancel_right]
      exact congr_arg x₂.toFun (Set.projIcc_of_mem (subInterval t τ h).nonneg s.2)

/-- Continuous interval sheaf of continuous curves $\tau \mapsto \mathcal{C}([0, \tau],
\mathbb{R}^n)$ with restriction by translation. -/
@[expose] def contCurveSheaf (n : ℕ) : ContIntervalSheaf where
  presheaf :=
    { obj := fun A ↦ ContCurve n A.unop
      map := fun f ↦ TypeCat.ofHom (ContCurve.shift f.unop)
      map_id := by intro A; ext u; simp
      map_comp := by intro A B C f g; ext u; simp }
  isSheaf :=
    { locality := fun t τ h x y hleft hright ↦ ContCurve.ext_apply fun s ↦ by
        rcases le_total s.1 τ.val with hs | hs
        · have hval := congr_arg (fun u : ContCurve n τ ↦ u ⟨s.1, s.2.1, hs⟩) hleft
          simpa [ContCurve.shift] using hval
        · have hs_sub : s.1 - τ.val ∈ Set.Icc (0 : ℝ) (subInterval t τ h).val :=
            ⟨sub_nonneg.mpr hs, by simp [subInterval, s.2.2]⟩
          have hval := congr_arg
            (fun u : ContCurve n (subInterval t τ h) ↦ u ⟨s.1 - τ.val, hs_sub⟩) hright
          simpa [ContCurve.shift, sub_add_cancel] using hval
      gluing := fun t τ h x₁ x₂ hcompat ↦ by
        have hmatch : x₂ ⟨0, le_refl 0, (subInterval t τ h).nonneg⟩ =
            x₁ ⟨τ.val, τ.nonneg, le_refl τ.val⟩ := by
          have hval := congr_arg (fun u : ContCurve n zeroInterval ↦ u ⟨0, le_refl 0, le_refl 0⟩)
            hcompat
          simpa [ContCurve.shift] using hval
        exact exists_glued_continuous_curve t τ h x₁ x₂ hmatch }

/-- Evaluation of restriction maps on `contCurveSheaf`. -/
@[simp]
theorem contCurveSheaf_map_apply (n : ℕ) {τ₁ τ₀ : ContInterval} (f : τ₀ ⟶ τ₁)
    (u : ContCurve n τ₁) : (contCurveSheaf n).presheaf.map f.op u = u.shift f := rfl

/-- Continuous interval sheaf $\tau \mapsto \mathcal{C}([0, \tau], \mathbb{R}^n) \times \mathbb{R}$
shifting pairs by $(u, \vartheta) \mapsto (u(\cdot + \sigma), \vartheta - \sigma)$. -/
@[expose] def contCurveShiftSheaf (n : ℕ) : ContIntervalSheaf where
  presheaf :=
    { obj := fun A ↦ ContCurve n A.unop × ℝ
      map := fun f ↦ TypeCat.ofHom fun p ↦ (p.1.shift f.unop, p.2 - f.unop.offset)
      map_id := by
        intro A; ext ⟨u, ϑ⟩
        · exact congr_arg (fun c : ContCurve n A.unop ↦ c.toFun _ _) u.shift_id
        · exact sub_zero ϑ
      map_comp := by
        intro A B C f g; ext ⟨u, ϑ⟩
        · exact congr_arg (fun c : ContCurve n C.unop ↦ c.toFun _ _) (u.shift_comp g.unop f.unop)
        · change ϑ - (g.unop.offset + f.unop.offset) = ϑ - f.unop.offset - g.unop.offset; ring }
  isSheaf :=
    { locality := fun t τ h x y hleft hright ↦ Prod.ext
        ((contCurveSheaf n).isSheaf.locality t τ h x.1 y.1
          (congr_arg Prod.fst hleft) (congr_arg Prod.fst hright))
        (by simpa using congr_arg Prod.snd hleft)
      gluing := fun t τ h x₁ x₂ hcompat ↦ by
        have hϑ : x₂.2 = x₁.2 - τ.val := by simpa using congr_arg Prod.snd hcompat
        obtain ⟨u₀, hu₁, hu₂⟩ := (contCurveSheaf n).isSheaf.gluing t τ h x₁.1 x₂.1
          (congr_arg Prod.fst hcompat)
        exact ⟨(u₀, x₁.2), Prod.ext hu₁ (sub_zero x₁.2), Prod.ext hu₂ hϑ.symm⟩ }

/-- Object sections of `contCurveShiftSheaf n` over $\tau$ are `ContCurve n τ × ℝ`. -/
theorem contCurveShiftSheaf_obj (n : ℕ) (τ : ContInterval) :
    (contCurveShiftSheaf n).presheaf.obj (op τ) = (ContCurve n τ × ℝ) := rfl

/-- Restriction maps of `contCurveShiftSheaf n` shift the curve forward and subtract the offset
from the time-reference parameter. -/
theorem contCurveShiftSheaf_map_apply (n : ℕ) {τ₁ τ₀ : ContInterval} (f : τ₀ ⟶ τ₁)
    (p : ContCurve n τ₁ × ℝ) :
    (contCurveShiftSheaf n).presheaf.map f.op p = (p.1.shift f, p.2 - f.offset) := rfl

/-- Counterexample witnessing that the literal typo $\varphi_{t,\tau,0}(x) = \varphi_{t,\tau,0}(x)$
in the locality hypothesis fails to imply $x = y$ on `contCurveShiftSheaf 1` at $t = \tau = 1$. -/
theorem not_literal_typo_locality_contCurveShiftSheaf :
    let F := (contCurveShiftSheaf 1).presheaf
    let t : ContInterval := ⟨1, zero_le_one⟩
    let h : t.val ≤ t.val := le_refl t.val
    ∃ x y : F.obj (op t),
      F.map (leftHom t t h).op x = F.map (leftHom t t h).op x ∧
      F.map (rightHom t t h).op x = F.map (rightHom t t h).op y ∧
      x ≠ y := by
  intro F t h
  let u₀ : ContCurve 1 t := ⟨fun _ _ ↦ 0, continuous_const⟩
  let u₁ : ContCurve 1 t :=
    ⟨fun s _ ↦ s.1 * (1 - s.1),
      continuous_pi fun _ ↦
        continuous_subtype_val.mul (continuous_const.sub continuous_subtype_val)⟩
  let x : F.obj (op t) := (u₀, (0 : ℝ))
  let y : F.obj (op t) := (u₁, (0 : ℝ))
  refine ⟨x, y, rfl, ?_, ?_⟩
  · change (u₀.shift (rightHom t t h), (0 : ℝ) - (rightHom t t h).offset) =
      (u₁.shift (rightHom t t h), (0 : ℝ) - (rightHom t t h).offset)
    refine Prod.ext (ContCurve.ext_apply fun s ↦ ?_) rfl
    ext i
    have hs0 : s.1 = 0 := le_antisymm (by simpa [t, subInterval] using s.2.2) s.2.1
    simp [u₀, u₁, ContCurve.shift, t, hs0]
  · intro heq
    have h1 := congr_arg
      (fun p : ContCurve 1 t × ℝ ↦ p.1 ⟨1 / 2, by norm_num, by norm_num [t]⟩) heq
    have hval := congr_fun h1 0
    dsimp [x, y, u₀, u₁] at hval; norm_num at hval

end Papers.arxiv_2406_01303
