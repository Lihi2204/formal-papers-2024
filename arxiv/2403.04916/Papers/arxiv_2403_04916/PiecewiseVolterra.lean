module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luigi Brugnano, Gianmarco Gurioli, Felice
   Iavernaro, "Numerical solution of FDE-IVPs by using Fractional HBVMs: the fhbvm code",
   arXiv:2403.04916 (v1), https://arxiv.org/abs/2403.04916, DOI:
   https://doi.org/10.1007/s11075-024-01884-y. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.RiemannLiouville

/-!
# Caputo FDE-IVPs, Time Meshes, and Piecewise Volterra Integral Decompositions

Formalizes Sections 1 and 2 (lines 263–367) of L. Brugnano, G. Gurioli, and F. Iavernaro,
*Numerical solution of FDE-IVPs by using Fractional HBVMs: the `fhbvm` code*
(`arXiv:2403.04916v1`, `fhbvm_code1.tex`):

1. **Caputo FDE-IVP & Volterra equivalence (Section 1)**:
   nonautonomous and autonomous Caputo IVPs and Volterra integral formulations over arbitrary
   real Banach spaces via `MeasureTheory.caputoDeriv` and
   `MeasureTheory.riemannLiouvilleIntegral`, with bidirectional equivalence theorems.
2. **Time meshes & piecewise Volterra decomposition (Section 2)**:
   general variable-step `TimeMesh N`, graded mesh `gradedMesh`, uniform mesh `uniformMesh`,
   exact piecewise Volterra decomposition `\label{ynch}`, and graded/uniform history terms and
   decompositions `\label{grad}` and `\label{cost}`.

## Main declarations

- `Papers.arxiv_2403_04916.IsCaputoIVPSolution`,
  `Papers.arxiv_2403_04916.IsAutoCaputoIVPSolution`,
  `Papers.arxiv_2403_04916.IsVolterraIVPSolution`,
  `Papers.arxiv_2403_04916.IsAutoVolterraIVPSolution`,
  `Papers.arxiv_2403_04916.isVolterraIVPSolution_of_isCaputoIVPSolution`,
  `Papers.arxiv_2403_04916.isCaputoIVPSolution_of_isVolterraIVPSolution`,
  `Papers.arxiv_2403_04916.isCaputoIVPSolution_iff_isVolterraIVPSolution`.
- `Papers.arxiv_2403_04916.TimeMesh`, `Papers.arxiv_2403_04916.TimeMesh.node`,
  `Papers.arxiv_2403_04916.TimeMesh.totalTime`,
  `Papers.arxiv_2403_04916.TimeMesh.piecewiseRestrict`,
  `Papers.arxiv_2403_04916.volterra_piecewise_decomp`,
  `Papers.arxiv_2403_04916.gradedMesh`,
  `Papers.arxiv_2403_04916.gradedHistoryTerm`,
  `Papers.arxiv_2403_04916.volterra_graded_decomp`,
  `Papers.arxiv_2403_04916.uniformMesh`,
  `Papers.arxiv_2403_04916.uniformHistoryTerm`,
  `Papers.arxiv_2403_04916.volterra_uniform_decomp`.

## Source correspondence

* `fhbvm_code1.tex`:
  - Section 1: Caputo and
    Volterra IVP definitions and equivalence theorems.
  - Section 2: `TimeMesh`, `gradedMesh`,
    `uniformMesh`, and piecewise Volterra integral decompositions.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2403_04916

open Filter MeasureTheory Set
open scoped ContDiff Interval Topology

/-! ### 1. Caputo FDE-IVPs and Volterra Integral Equivalence -/

section CaputoVolterra

section BanachDefs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Solution predicate for the Caputo fractional initial value problem
$D^\alpha y(t) = f(t, y(t))$ on $(0, T]$ with $y(0) = y_0$. -/
def IsCaputoIVPSolution (α T : ℝ) (f : ℝ → E → E) (y₀ : E) (y : ℝ → E) : Prop :=
  y 0 = y₀ ∧ ∀ t ∈ Ioc 0 T, caputoDeriv α 0 y t = f t (y t)

/-- Definitional equality unfolding `IsCaputoIVPSolution`. -/
lemma isCaputoIVPSolution_def (α T : ℝ) (f : ℝ → E → E) (y₀ : E) (y : ℝ → E) :
    IsCaputoIVPSolution α T f y₀ y =
      (y 0 = y₀ ∧ ∀ t ∈ Ioc 0 T, caputoDeriv α 0 y t = f t (y t)) := rfl

/-- Characterization of `IsCaputoIVPSolution`. -/
@[simp, grind =] theorem isCaputoIVPSolution_iff {α T : ℝ} {f : ℝ → E → E} {y₀ : E}
    {y : ℝ → E} :
    IsCaputoIVPSolution α T f y₀ y ↔
      y 0 = y₀ ∧ ∀ t ∈ Ioc 0 T, caputoDeriv α 0 y t = f t (y t) := Iff.rfl

/-- Solution predicate for the autonomous Caputo fractional initial value problem
$D^\alpha y(t) = f(y(t))$ on $(0, T]$ with $y(0) = y_0$. -/
def IsAutoCaputoIVPSolution (α T : ℝ) (f : E → E) (y₀ : E) (y : ℝ → E) : Prop :=
  IsCaputoIVPSolution α T (fun _ ↦ f) y₀ y

/-- Definitional equality unfolding `IsAutoCaputoIVPSolution`. -/
lemma isAutoCaputoIVPSolution_def (α T : ℝ) (f : E → E) (y₀ : E) (y : ℝ → E) :
    IsAutoCaputoIVPSolution α T f y₀ y = IsCaputoIVPSolution α T (fun _ ↦ f) y₀ y := rfl

/-- Characterization of `IsAutoCaputoIVPSolution`. -/
@[simp, grind =] theorem isAutoCaputoIVPSolution_iff {α T : ℝ} {f : E → E} {y₀ : E}
    {y : ℝ → E} :
    IsAutoCaputoIVPSolution α T f y₀ y ↔
      y 0 = y₀ ∧ ∀ t ∈ Ioc 0 T, caputoDeriv α 0 y t = f (y t) := Iff.rfl

/-- Volterra integral formulation $y(t) = y_0 + I^\alpha(x \mapsto f(x, y(x)))(t)$ for
$t \in [0, T]$. -/
def IsVolterraIVPSolution (α T : ℝ) (f : ℝ → E → E) (y₀ : E) (y : ℝ → E) : Prop :=
  ∀ t ∈ Icc 0 T, y t = y₀ + riemannLiouvilleIntegral α 0 (fun x ↦ f x (y x)) t

/-- Definitional equality unfolding `IsVolterraIVPSolution`. -/
lemma isVolterraIVPSolution_def (α T : ℝ) (f : ℝ → E → E) (y₀ : E) (y : ℝ → E) :
    IsVolterraIVPSolution α T f y₀ y =
      ∀ t ∈ Icc 0 T, y t = y₀ + riemannLiouvilleIntegral α 0 (fun x ↦ f x (y x)) t := rfl

/-- Characterization of `IsVolterraIVPSolution`. -/
@[simp, grind =] theorem isVolterraIVPSolution_iff {α T : ℝ} {f : ℝ → E → E} {y₀ : E}
    {y : ℝ → E} :
    IsVolterraIVPSolution α T f y₀ y ↔
      ∀ t ∈ Icc 0 T, y t = y₀ + riemannLiouvilleIntegral α 0 (fun x ↦ f x (y x)) t := Iff.rfl

/-- Autonomous Volterra integral formulation $y(t) = y_0 + I^\alpha(x \mapsto f(y(x)))(t)$ for
$t \in [0, T]$. -/
def IsAutoVolterraIVPSolution (α T : ℝ) (f : E → E) (y₀ : E) (y : ℝ → E) : Prop :=
  IsVolterraIVPSolution α T (fun _ ↦ f) y₀ y

/-- Definitional equality unfolding `IsAutoVolterraIVPSolution`. -/
lemma isAutoVolterraIVPSolution_def (α T : ℝ) (f : E → E) (y₀ : E) (y : ℝ → E) :
    IsAutoVolterraIVPSolution α T f y₀ y = IsVolterraIVPSolution α T (fun _ ↦ f) y₀ y := rfl

/-- Characterization of `IsAutoVolterraIVPSolution`. -/
@[simp, grind =] theorem isAutoVolterraIVPSolution_iff {α T : ℝ} {f : E → E} {y₀ : E}
    {y : ℝ → E} :
    IsAutoVolterraIVPSolution α T f y₀ y ↔
      ∀ t ∈ Icc 0 T, y t = y₀ + riemannLiouvilleIntegral α 0 (fun x ↦ f (y x)) t := Iff.rfl

end BanachDefs

section Equivalence

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Every $C^1$ solution of the Caputo IVP on $[0, T]$ satisfies the Volterra integral equation
on $[0, T]$ for $0 < \alpha < 1$. -/
theorem isVolterraIVPSolution_of_isCaputoIVPSolution {α T : ℝ} {f : ℝ → E → E} {y₀ : E}
    {y : ℝ → E} (hα0 : 0 < α) (hα1 : α < 1) (hy : ContDiffOn ℝ 1 y (Icc 0 T))
    (hcap : IsCaputoIVPSolution α T f y₀ y) : IsVolterraIVPSolution α T f y₀ y := by
  rcases hcap with ⟨hy0, hode⟩
  intro t ht
  rcases eq_or_lt_of_le ht.1 with rfl | _
  · simp [hy0]
  · have hcongr : riemannLiouvilleIntegral α 0 (fun x ↦ f x (y x)) t =
        riemannLiouvilleIntegral α 0 (caputoDeriv α 0 y) t := by
      refine riemannLiouvilleIntegral_congr fun x hx ↦ ?_
      exact (hode x ⟨hx.1, hx.2.le.trans ht.2⟩).symm
    have hinv := riemannLiouvilleIntegral_caputoDeriv (a := 0) (b := T) hα0 hα1 hy ht
    rw [hcongr, hinv, hy0, add_sub_cancel]

/-- Every $C^1$ solution of the Volterra integral equation with continuous forcing
$x \mapsto f(x, y(x))$ on $[0, T]$ satisfies the Caputo IVP for $0 < \alpha < 1$ and $0 \le T$. -/
theorem isCaputoIVPSolution_of_isVolterraIVPSolution {α T : ℝ} {f : ℝ → E → E} {y₀ : E}
    {y : ℝ → E} (hα0 : 0 < α) (hα1 : α < 1) (hT : 0 ≤ T) (hy : ContDiffOn ℝ 1 y (Icc 0 T))
    (hf : ContinuousOn (fun x ↦ f x (y x)) (Icc 0 T))
    (hvol : IsVolterraIVPSolution α T f y₀ y) : IsCaputoIVPSolution α T f y₀ y := by
  have hy0 : y 0 = y₀ := by
    have h := hvol 0 ⟨le_rfl, hT⟩
    simpa using h
  let g : ℝ → E := fun x ↦ f x (y x)
  have hIoo : ∀ t ∈ Ioo 0 T, caputoDeriv α 0 y t = g t := fun t ht ↦ by
    have hev_int : riemannLiouvilleIntegral (1 - α) 0
          (fun x ↦ y₀ + riemannLiouvilleIntegral α 0 g x) =ᶠ[𝓝 t]
        fun s ↦ riemannLiouvilleIntegral (1 - α) 0 (fun _ ↦ y₀) s +
          riemannLiouvilleIntegral (1 - α) 0 (riemannLiouvilleIntegral α 0 g) s := by
      filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
      have h1 : RiemannLiouvilleIntegrable (1 - α) 0 (fun _ : ℝ ↦ y₀) s :=
        ContinuousOn.riemannLiouvilleIntegrable (by linarith) continuousOn_const
      have h2 : RiemannLiouvilleIntegrable (1 - α) 0 (riemannLiouvilleIntegral α 0 g) s :=
        ContinuousOn.riemannLiouvilleIntegrable (by linarith)
          ((continuousOn_riemannLiouvilleIntegral hα0 hT hf).mono (Icc_subset_Icc_right hs.2.le))
      exact riemannLiouvilleIntegral_add h1 h2
    have hd1 : DifferentiableAt ℝ (riemannLiouvilleIntegral (1 - α) 0 (fun _ ↦ y₀)) t := by
      have hev_c : riemannLiouvilleIntegral (1 - α) 0 (fun _ ↦ y₀) =ᶠ[𝓝 t]
          fun s ↦ (s ^ (1 - α) / Real.Gamma (2 - α)) • y₀ := by
        filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
        rw [riemannLiouvilleIntegral_const (by linarith) hs.1.le y₀, sub_zero,
          show (1 : ℝ) - α + 1 = 2 - α by ring]
      refine DifferentiableAt.congr_of_eventuallyEq ?_ hev_c
      have hpow : DifferentiableAt ℝ (fun s : ℝ ↦ s ^ (1 - α)) t :=
        ((hasDerivAt_id' t).rpow_const (p := 1 - α) (Or.inl ht.1.ne')).differentiableAt
      exact (hpow.div_const _).smul_const y₀
    have hd2 : DifferentiableAt ℝ
        (riemannLiouvilleIntegral (1 - α) 0 (riemannLiouvilleIntegral α 0 g)) t := by
      have hev_g : riemannLiouvilleIntegral (1 - α) 0 (riemannLiouvilleIntegral α 0 g) =ᶠ[𝓝 t]
          fun s ↦ ∫ u in Ioo 0 s, g u := by
        filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
        rw [riemannLiouvilleIntegral_riemannLiouvilleIntegral (by linarith) hα0 hf
          (Ioo_subset_Icc_self hs), sub_add_cancel, riemannLiouvilleIntegral_one]
      have hd_int : HasDerivAt (fun s ↦ ∫ u in Ioo 0 s, g u) (g t) t := by
        have hg_ext : ContinuousAt g t :=
          (hf.continuousWithinAt (Ioo_subset_Icc_self ht)).continuousAt
            (Icc_mem_nhds ht.1 ht.2)
        have hloc : HasDerivAt (fun s ↦ ∫ u in (0 : ℝ)..s, g u) (g t) t := by
          refine intervalIntegral.integral_hasDerivAt_right ?_ ?_ hg_ext
          · rw [intervalIntegrable_iff_integrableOn_Icc_of_le ht.1.le]
            exact (hf.mono (Icc_subset_Icc_right ht.2.le)).integrableOn_Icc
          · exact ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo
              (hf.mono Ioo_subset_Icc_self) t ht
        refine hloc.congr_of_eventuallyEq ?_
        filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
        rw [intervalIntegral.integral_of_le hs.1.le, integral_Ioc_eq_integral_Ioo]
      exact (hd_int.congr_of_eventuallyEq hev_g).differentiableAt
    have hrhs_deriv : riemannLiouvilleDeriv α 0 (fun x ↦ y₀ + riemannLiouvilleIntegral α 0 g x) t =
        riemannLiouvilleDeriv α 0 (fun _ ↦ y₀) t +
          riemannLiouvilleDeriv α 0 (riemannLiouvilleIntegral α 0 g) t := by
      rw [riemannLiouvilleDeriv_def, riemannLiouvilleDeriv_def, riemannLiouvilleDeriv_def,
        Filter.EventuallyEq.deriv_eq hev_int]
      exact deriv_add hd1 hd2
    have hrl_y : riemannLiouvilleDeriv α 0 y t =
        riemannLiouvilleDeriv α 0 (fun x ↦ y₀ + riemannLiouvilleIntegral α 0 g x) t := by
      have hev_y : riemannLiouvilleIntegral (1 - α) 0 y =ᶠ[𝓝 t]
          riemannLiouvilleIntegral (1 - α) 0 (fun x ↦ y₀ + riemannLiouvilleIntegral α 0 g x) := by
        filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
        exact riemannLiouvilleIntegral_congr fun x hx ↦
          hvol x ⟨hx.1.le, hx.2.le.trans hs.2.le⟩
      rw [riemannLiouvilleDeriv_def, riemannLiouvilleDeriv_def, Filter.EventuallyEq.deriv_eq hev_y]
    have hrl_const : riemannLiouvilleDeriv α 0 (fun _ ↦ y₀) t =
        ((t - 0) ^ (-α) / Real.Gamma (1 - α)) • y₀ := by
      rw [riemannLiouvilleDeriv_eq_caputoDeriv_add hα1 contDiffOn_const ht,
        caputoDeriv_const, zero_add]
    have hrl_def := riemannLiouvilleDeriv_eq_caputoDeriv_add hα1 hy ht
    have hrl_inv := riemannLiouvilleDeriv_riemannLiouvilleIntegral hα0 hα1 hf ht
    rw [hrl_y, hrhs_deriv, hrl_const, hrl_inv, hy0] at hrl_def
    exact eq_of_sub_eq_zero (by
      calc caputoDeriv α 0 y t - g t
          = (caputoDeriv α 0 y t + ((t - 0) ^ (-α) / Real.Gamma (1 - α)) • y₀) -
              (((t - 0) ^ (-α) / Real.Gamma (1 - α)) • y₀ + g t) := by abel
        _ = 0 := by rw [← hrl_def, sub_self])
  refine ⟨hy0, fun t ht ↦ ?_⟩
  rcases lt_or_eq_of_le ht.2 with htT | rfl
  · exact hIoo t ⟨ht.1, htT⟩
  · have hd_cont : ContinuousOn (derivWithin y (Icc 0 t)) (Icc 0 t) :=
      hy.continuousOn_derivWithin (uniqueDiffOn_Icc ht.1) le_rfl
    have hcap_eq : ∀ s ∈ Ioc 0 t, caputoDeriv α 0 y s =
        riemannLiouvilleIntegral (1 - α) 0 (derivWithin y (Icc 0 t)) s := fun s hs ↦ by
      rw [caputoDeriv_def]
      exact riemannLiouvilleIntegral_congr fun u hu ↦
        (derivWithin_of_mem_nhds (Icc_mem_nhds hu.1 (hu.2.trans_le hs.2))).symm
    have hrl_cont : ContinuousOn
        (riemannLiouvilleIntegral (1 - α) 0 (derivWithin y (Icc 0 t))) (Icc 0 t) :=
      continuousOn_riemannLiouvilleIntegral (sub_pos.mpr hα1) ht.1.le hd_cont
    have heq_Icc : EqOn (riemannLiouvilleIntegral (1 - α) 0 (derivWithin y (Icc 0 t))) g
        (Icc 0 t) :=
      EqOn.of_subset_closure (fun s hs ↦ by
        rw [← hcap_eq s ⟨hs.1, hs.2.le⟩]; exact hIoo s hs) hrl_cont hf Ioo_subset_Icc_self
        (closure_Ioo ht.1.ne).symm.subset
    rw [hcap_eq t ht]
    exact heq_Icc ⟨ht.1.le, le_rfl⟩

/-- Equivalence between `IsCaputoIVPSolution` and `IsVolterraIVPSolution` for $C^1$ trajectories
with continuous forcing $x \mapsto f(x, y(x))$ on $[0, T]$. -/
theorem isCaputoIVPSolution_iff_isVolterraIVPSolution {α T : ℝ} {f : ℝ → E → E} {y₀ : E}
    {y : ℝ → E} (hα0 : 0 < α) (hα1 : α < 1) (hT : 0 ≤ T) (hy : ContDiffOn ℝ 1 y (Icc 0 T))
    (hf : ContinuousOn (fun x ↦ f x (y x)) (Icc 0 T)) :
    IsCaputoIVPSolution α T f y₀ y ↔ IsVolterraIVPSolution α T f y₀ y :=
  ⟨isVolterraIVPSolution_of_isCaputoIVPSolution hα0 hα1 hy,
    isCaputoIVPSolution_of_isVolterraIVPSolution hα0 hα1 hT hy hf⟩

/-- Autonomous Caputo-to-Volterra implication. -/
theorem isAutoVolterraIVPSolution_of_isAutoCaputoIVPSolution {α T : ℝ} {f : E → E} {y₀ : E}
    {y : ℝ → E} (hα0 : 0 < α) (hα1 : α < 1) (hy : ContDiffOn ℝ 1 y (Icc 0 T))
    (hcap : IsAutoCaputoIVPSolution α T f y₀ y) : IsAutoVolterraIVPSolution α T f y₀ y :=
  isVolterraIVPSolution_of_isCaputoIVPSolution hα0 hα1 hy hcap

/-- Autonomous Volterra-to-Caputo implication. -/
theorem isAutoCaputoIVPSolution_of_isAutoVolterraIVPSolution {α T : ℝ} {f : E → E} {y₀ : E}
    {y : ℝ → E} (hα0 : 0 < α) (hα1 : α < 1) (hT : 0 ≤ T) (hy : ContDiffOn ℝ 1 y (Icc 0 T))
    (hf : ContinuousOn (fun x ↦ f (y x)) (Icc 0 T))
    (hvol : IsAutoVolterraIVPSolution α T f y₀ y) : IsAutoCaputoIVPSolution α T f y₀ y :=
  isCaputoIVPSolution_of_isVolterraIVPSolution hα0 hα1 hT hy hf hvol

/-- Autonomous Caputo–Volterra equivalence for $C^1$ trajectories with continuous vector field
composition $x \mapsto f(y(x))$ on $[0, T]$. -/
theorem isAutoCaputoIVPSolution_iff_isAutoVolterraIVPSolution {α T : ℝ} {f : E → E} {y₀ : E}
    {y : ℝ → E} (hα0 : 0 < α) (hα1 : α < 1) (hT : 0 ≤ T) (hy : ContDiffOn ℝ 1 y (Icc 0 T))
    (hf : ContinuousOn (fun x ↦ f (y x)) (Icc 0 T)) :
    IsAutoCaputoIVPSolution α T f y₀ y ↔ IsAutoVolterraIVPSolution α T f y₀ y :=
  isCaputoIVPSolution_iff_isVolterraIVPSolution hα0 hα1 hT hy hf

end Equivalence

end CaputoVolterra

/-! ### 2. Time Meshes and Piecewise Volterra Integral Decomposition -/

section TimeMeshSection

/-- A variable-step time mesh on $[0, T]$ with $N$ subintervals of strictly positive step sizes
$h_1, \dots, h_N > 0$. -/
@[ext]
structure TimeMesh (N : ℕ) where
  /-- Step sizes $h_1, \dots, h_N$ indexed by `Fin N`. -/
  step : Fin N → ℝ
  /-- Every step size is strictly positive. -/
  step_pos : ∀ i : Fin N, 0 < step i

namespace TimeMesh

variable {N : ℕ}

/-- Cumulative mesh nodes $t_n = \sum_{i < n} h_i$ for $n \in \{0, \dots, N\}$. -/
def node (M : TimeMesh N) (n : Fin (N + 1)) : ℝ :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ i.1 < n.1), M.step i

/-- Definitional unfolding of `TimeMesh.node`. -/
lemma node_def (M : TimeMesh N) (n : Fin (N + 1)) :
    M.node n = ∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ i.1 < n.1), M.step i := rfl

/-- Total integration horizon $T = \sum_{i = 0}^{N - 1} h_i$. -/
def totalTime (M : TimeMesh N) : ℝ :=
  ∑ i : Fin N, M.step i

/-- Definitional unfolding of `TimeMesh.totalTime`. -/
lemma totalTime_def (M : TimeMesh N) : M.totalTime = ∑ i : Fin N, M.step i := rfl

/-- Local restriction $y_n(s) = y(t_{n-1} + s)$ on subinterval $n$. -/
def piecewiseRestrict {E : Type*} (M : TimeMesh N) (y : ℝ → E) (n : Fin N) (s : ℝ) : E :=
  y (M.node n.castSucc + s)

/-- Definitional unfolding of `TimeMesh.piecewiseRestrict`. -/
lemma piecewiseRestrict_def {E : Type*} (M : TimeMesh N) (y : ℝ → E) (n : Fin N) (s : ℝ) :
    M.piecewiseRestrict y n s = y (M.node n.castSucc + s) := rfl

/-- Evaluation formula for `TimeMesh.piecewiseRestrict`. -/
@[simp, grind =] lemma piecewiseRestrict_apply {E : Type*} (M : TimeMesh N) (y : ℝ → E)
    (n : Fin N) (s : ℝ) : M.piecewiseRestrict y n s = y (M.node n.castSucc + s) := rfl

/-- Initial mesh node $t_0 = 0$. -/
@[simp, grind =] theorem node_zero (M : TimeMesh N) : M.node 0 = 0 := by
  simp [node_def]

/-- Recurrence $t_{n+1} = t_n + h_n$ for $n \in \{0, \dots, N - 1\}$. -/
theorem node_succ_eq_add_step (M : TimeMesh N) (i : Fin N) :
    M.node i.succ = M.node i.castSucc + M.step i := by
  have hsub : Finset.univ.filter (fun j : Fin N ↦ j.1 < i.succ.1) =
      insert i (Finset.univ.filter (fun j : Fin N ↦ j.1 < i.castSucc.1)) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Fin.val_succ, Fin.val_castSucc, Fin.ext_iff]
    omega
  have hnot : i ∉ Finset.univ.filter (fun j : Fin N ↦ j.1 < i.castSucc.1) := by
    simp [Fin.val_castSucc]
  rw [node_def, node_def, hsub, Finset.sum_insert hnot, add_comm]

/-- Terminal node $t_N = T$. -/
@[simp, grind =] theorem node_last_eq_totalTime (M : TimeMesh N) :
    M.node (Fin.last N) = M.totalTime := by
  have hsub : Finset.univ.filter (fun j : Fin N ↦ j.1 < (Fin.last N).1) = Finset.univ := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, Fin.val_last, true_and, iff_true]
    exact j.2
  rw [node_def, totalTime_def, hsub]

/-- Mesh nodes are strictly increasing in the index. -/
theorem strictMono_node (M : TimeMesh N) : StrictMono M.node := by
  have hsucc : ∀ k : ℕ, (hk : k < N) → M.node ⟨k, Nat.lt_succ_of_lt hk⟩ <
      M.node ⟨k + 1, Nat.succ_lt_succ hk⟩ := by
    intro k hk
    have hstep := M.node_succ_eq_add_step ⟨k, hk⟩
    have h1 : (⟨k, hk⟩ : Fin N).castSucc = ⟨k, Nat.lt_succ_of_lt hk⟩ := rfl
    have h2 : (⟨k, hk⟩ : Fin N).succ = ⟨k + 1, Nat.succ_lt_succ hk⟩ := rfl
    rw [h1, h2] at hstep
    linarith [M.step_pos ⟨k, hk⟩]
  have hnat : ∀ d : ℕ, ∀ x : ℕ, (hxd : x + d < N + 1) → 0 < d →
      M.node ⟨x, by omega⟩ < M.node ⟨x + d, hxd⟩ := by
    intro d
    induction d with
    | zero => intro x _ hd; omega
    | succ d ih =>
      intro x hxd _
      rcases eq_or_lt_of_le (Nat.zero_le d) with rfl | hd
      · exact hsucc x (by omega)
      · have h1 := ih x (by omega) hd
        have h2 := hsucc (x + d) (by omega)
        exact h1.trans (by simpa [Nat.add_assoc] using h2)
  intro a b hab
  have hlt : a.1 < b.1 := hab
  rcases Nat.exists_eq_add_of_lt hlt with ⟨d, hd⟩
  have hsub : M.node a < M.node ⟨a.1 + (d + 1), by omega⟩ :=
    hnat (d + 1) a.1 (by omega) (Nat.succ_pos d)
  have hb_eq : b = ⟨a.1 + (d + 1), by omega⟩ := Fin.ext (by omega)
  simpa [hb_eq] using hsub

/-- Nonnegativity of every mesh node. -/
theorem node_nonneg (M : TimeMesh N) (n : Fin (N + 1)) : 0 ≤ M.node n := by
  simpa using (M.strictMono_node.monotone (Fin.zero_le n))

/-- Every mesh node is bounded above by the total time. -/
theorem node_le_totalTime (M : TimeMesh N) (n : Fin (N + 1)) : M.node n ≤ M.totalTime := by
  simpa using (M.strictMono_node.monotone (Fin.le_last n))

/-- Difference between two mesh nodes as a sum of intermediate steps. -/
theorem node_sub_node_eq_sum (M : TimeMesh N) {ν n : Fin (N + 1)} (hνn : ν ≤ n) :
    M.node n - M.node ν =
      ∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ ν.1 ≤ i.1 ∧ i.1 < n.1), M.step i := by
  have hpart : Finset.univ.filter (fun i : Fin N ↦ i.1 < n.1) =
      Finset.univ.filter (fun i : Fin N ↦ i.1 < ν.1) ∪
        Finset.univ.filter (fun i : Fin N ↦ ν.1 ≤ i.1 ∧ i.1 < n.1) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    have : ν.1 ≤ n.1 := hνn
    omega
  have hdisj : Disjoint (Finset.univ.filter (fun i : Fin N ↦ i.1 < ν.1))
      (Finset.univ.filter (fun i : Fin N ↦ ν.1 ≤ i.1 ∧ i.1 < n.1)) := by
    rw [Finset.disjoint_left]
    intro i hi1 hi2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi1 hi2
    omega
  rw [node_def, node_def, hpart, Finset.sum_union hdisj, add_sub_cancel_left]

/-- Total time is nonneg on any mesh, and strictly positive whenever $N \ge 1$. -/
theorem totalTime_nonneg (M : TimeMesh N) : 0 ≤ M.totalTime :=
  Finset.sum_nonneg fun i _ ↦ (M.step_pos i).le

/-- Total time is strictly positive whenever $0 < N$. -/
theorem totalTime_pos (M : TimeMesh N) (hN : 0 < N) : 0 < M.totalTime := by
  rw [totalTime_def]
  exact Finset.sum_pos (fun i _ ↦ M.step_pos i) ⟨⟨0, hN⟩, Finset.mem_univ _⟩

end TimeMesh

section PiecewiseDecomp

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma intervalIntegrable_rpow_sub_mul {α a b T_end t_end : ℝ} {g : ℝ → E}
    (hα : 0 < α) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ t_end) (ht : t_end ≤ T_end)
    (hg : ContinuousOn g (Icc 0 T_end)) :
    IntervalIntegrable (fun x : ℝ ↦ (t_end - x) ^ (α - 1) • g x) volume a b := by
  have hc_sub : Icc a b ⊆ Icc 0 T_end := Icc_subset_Icc ha (hb.trans ht)
  have hg_ab : ContinuousOn g (Icc a b) := hg.mono hc_sub
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hg_ab
  have hI0 : IntervalIntegrable (fun u : ℝ ↦ u ^ (α - 1)) volume (t_end - b) (t_end - a) := by
    rcases lt_or_eq_of_le hb with hbc | hbeq
    · have hcba : 0 < t_end - b := sub_pos.mpr hbc
      have hcont : ContinuousOn (fun u : ℝ ↦ u ^ (α - 1)) (uIcc (t_end - b) (t_end - a)) := by
        rw [uIcc_of_le (by linarith)]
        exact ContinuousOn.rpow_const continuousOn_id fun u hu ↦
          Or.inl (lt_of_lt_of_le hcba hu.1).ne'
      exact hcont.intervalIntegrable
    · rw [hbeq, sub_self]
      exact intervalIntegral.intervalIntegrable_rpow' (by linarith)
  have hdom : IntervalIntegrable (fun x : ℝ ↦ M * (t_end - x) ^ (α - 1)) volume a b := by
    have hcomp : IntervalIntegrable (fun x : ℝ ↦ (t_end - x) ^ (α - 1)) volume a b := by
      simpa using (hI0.comp_sub_left t_end).symm
    exact hcomp.const_mul M
  have hmeas : AEStronglyMeasurable (fun x : ℝ ↦ (t_end - x) ^ (α - 1) • g x)
      (volume.restrict (Ι a b)) := by
    rw [uIoc_of_le hab]
    have hae : (Ioo a b : Set ℝ) =ᵐ[volume] Ioc a b := Ioo_ae_eq_Ioc
    rw [Measure.restrict_congr_set hae.symm]
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioo
    have h1 : ContinuousOn (fun x : ℝ ↦ (t_end - x) ^ (α - 1)) (Ioo a b) :=
      ContinuousOn.rpow_const ((continuousOn_const (s := Ioo a b)).sub continuousOn_id)
        fun x hx ↦ Or.inl (sub_pos.mpr (hx.2.trans_le hb)).ne'
    exact h1.smul (hg.mono (Ioo_subset_Icc_self.trans hc_sub))
  refine hdom.mono_fun' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_uIoc] with x hx
  rw [uIoc_of_le hab] at hx
  have hcx : 0 ≤ t_end - x := sub_nonneg.mpr (hx.2.trans hb)
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hcx _), mul_comm]
  exact mul_le_mul_of_nonneg_right (hM x ⟨hx.1.le, hx.2⟩) (Real.rpow_nonneg hcx _)

private lemma riemannLiouvilleIntegral_split_mesh {α : ℝ} {N : ℕ} (M : TimeMesh N)
    (n : Fin N) {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1) {g : ℝ → E}
    (hα : 0 < α) (hg : ContinuousOn g (Icc 0 M.totalTime)) :
    let t := M.node n.castSucc + c * M.step n
    riemannLiouvilleIntegral α 0 g t =
      (Real.Gamma α)⁻¹ •
        ((∑ ν : Fin n.1,
            ∫ x in M.node ⟨ν.1, Nat.lt_succ_of_lt (Nat.lt_trans ν.2 n.isLt)⟩..
              M.node ⟨ν.1 + 1, Nat.succ_lt_succ (Nat.lt_trans ν.2 n.isLt)⟩,
              (t - x) ^ (α - 1) • g x) +
          ∫ x in M.node n.castSucc..t, (t - x) ^ (α - 1) • g x) := by
  intro t
  have ht_ge : 0 ≤ t := add_nonneg (M.node_nonneg n.castSucc)
    (mul_nonneg hc.1 (M.step_pos n).le)
  have ht_le_succ : t ≤ M.node n.succ := by
    rw [M.node_succ_eq_add_step n]
    nlinarith [hc.2, M.step_pos n]
  have ht_le : t ≤ M.totalTime := ht_le_succ.trans (M.node_le_totalTime n.succ)
  let F : ℝ → E := fun x ↦ (t - x) ^ (α - 1) • g x
  have hsum_int :
      ∑ ν : Fin n.1,
        ∫ x in M.node ⟨ν.1, Nat.lt_succ_of_lt (Nat.lt_trans ν.2 n.isLt)⟩..
          M.node ⟨ν.1 + 1, Nat.succ_lt_succ (Nat.lt_trans ν.2 n.isLt)⟩, F x =
      ∫ x in (0 : ℝ)..M.node n.castSucc, F x := by
    let a : ℕ → ℝ := fun k ↦ if hk : k < N + 1 then M.node ⟨k, hk⟩ else M.totalTime
    have ha0 : a 0 = 0 := by simp [a]
    have han : a n.1 = M.node n.castSucc := by
      have hn1 : n.1 < N + 1 := Nat.lt_succ_of_lt n.2
      simp only [a, hn1, ↓reduceDIte]
      rfl
    have hsum_range :
        ∑ k ∈ Finset.range n.1, ∫ x in a k..a (k + 1), F x =
          ∫ x in a 0..a n.1, F x := by
      refine intervalIntegral.sum_integral_adjacent_intervals fun k hk ↦ ?_
      have hkN : k < N := hk.trans n.2
      have hk1 : k < N + 1 := Nat.lt_succ_of_lt hkN
      have hk2 : k + 1 < N + 1 := Nat.succ_lt_succ hkN
      have h1 : a k = M.node ⟨k, hk1⟩ := by simp only [a, hk1, ↓reduceDIte]
      have h2 : a (k + 1) = M.node ⟨k + 1, hk2⟩ := by simp only [a, hk2, ↓reduceDIte]
      rw [h1, h2]
      refine intervalIntegrable_rpow_sub_mul hα (M.node_nonneg ⟨k, hk1⟩) ?_ ?_ ht_le hg
      · exact M.strictMono_node.monotone (by simp [Fin.le_def])
      · have hle_n : (⟨k + 1, hk2⟩ : Fin (N + 1)) ≤ n.castSucc := by
          simp [Fin.le_def, Nat.succ_le_of_lt hk]
        exact (M.strictMono_node.monotone hle_n).trans
          (le_add_of_nonneg_right (mul_nonneg hc.1 (M.step_pos n).le))
    rw [ha0, han] at hsum_range
    rw [← hsum_range]
    refine Finset.sum_bij'
      (fun ν _ ↦ ν.1)
      (fun k hk ↦ ⟨k, Finset.mem_range.mp hk⟩)
      ?_ ?_ ?_ ?_ ?_
    · intro ν _; exact Finset.mem_range.mpr ν.2
    · intro k _; exact Finset.mem_univ _
    · intro _ _; exact Fin.ext rfl
    · intro _ _; rfl
    · intro ν _
      have hkN : ν.1 < N := ν.2.trans n.2
      have hk1 : ν.1 < N + 1 := Nat.lt_succ_of_lt hkN
      have hk2 : ν.1 + 1 < N + 1 := Nat.succ_lt_succ hkN
      have h1 : a ν.1 = M.node ⟨ν.1, hk1⟩ := by simp only [a, hk1, ↓reduceDIte]
      have h2 : a (ν.1 + 1) = M.node ⟨ν.1 + 1, hk2⟩ := by simp only [a, hk2, ↓reduceDIte]
      rw [h1, h2]
  have hadd : (∫ x in (0 : ℝ)..M.node n.castSucc, F x) + ∫ x in M.node n.castSucc..t, F x =
      ∫ x in (0 : ℝ)..t, F x := by
    refine intervalIntegral.integral_add_adjacent_intervals ?_ ?_
    · exact intervalIntegrable_rpow_sub_mul hα le_rfl (M.node_nonneg n.castSucc)
        (le_add_of_nonneg_right (mul_nonneg hc.1 (M.step_pos n).le)) ht_le hg
    · exact intervalIntegrable_rpow_sub_mul hα (M.node_nonneg n.castSucc)
        (le_add_of_nonneg_right (mul_nonneg hc.1 (M.step_pos n).le)) le_rfl ht_le hg
  rw [hsum_int, hadd, riemannLiouvilleIntegral_def]
  have hpull : ∫ x in Ioo (0 : ℝ) t, ((t - x) ^ (α - 1) / Real.Gamma α) • g x =
      (Real.Gamma α)⁻¹ • ∫ x in (0 : ℝ)..t, F x := by
    have hpull_set : ∫ x in Ioo (0 : ℝ) t, ((t - x) ^ (α - 1) / Real.Gamma α) • g x =
        (Real.Gamma α)⁻¹ • ∫ x in Ioo (0 : ℝ) t, F x := by
      rw [← integral_smul]
      refine setIntegral_congr_fun measurableSet_Ioo fun x _ ↦ ?_
      dsimp only [F]
      rw [smul_smul, div_eq_inv_mul]
    rw [hpull_set, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ht_ge]
  exact hpull

/-- **General piecewise Volterra integral decomposition**: for $\alpha > 0$,
a general variable-step mesh $M$, subinterval $n$, $c \in [0, 1]$, and $g$ continuous on $[0, T]$,
$y_0 + I^\alpha g(t_n + c h_n)$ decomposes into the past-subinterval history sum and the local
integral over $[0, c]$. -/
theorem volterra_piecewise_decomp {α : ℝ} {N : ℕ} (M : TimeMesh N) (n : Fin N)
    {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1) (y₀ : E) {g : ℝ → E}
    (hα : 0 < α) (hg : ContinuousOn g (Icc 0 M.totalTime)) :
    y₀ + riemannLiouvilleIntegral α 0 g (M.node n.castSucc + c * M.step n) =
      y₀ + (Real.Gamma α)⁻¹ •
        (∑ ν ∈ Finset.univ.filter (fun ν : Fin N ↦ ν < n),
          (M.step ν) ^ α • ∫ τ in (0 : ℝ)..1,
            ((∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ ν ≤ i ∧ i < n),
                M.step i / M.step ν) + c * (M.step n / M.step ν) - τ) ^ (α - 1) •
              g (M.node ν.castSucc + τ * M.step ν)) +
        ((M.step n) ^ α / Real.Gamma α) • ∫ τ in (0 : ℝ)..c,
          (c - τ) ^ (α - 1) • g (M.node n.castSucc + τ * M.step n) := by
  let t := M.node n.castSucc + c * M.step n
  have hsplit := riemannLiouvilleIntegral_split_mesh M n hc hα hg
  dsimp only at hsplit
  change y₀ + riemannLiouvilleIntegral α 0 g t = _
  rw [hsplit]
  have hterm_hist : ∀ ν : Fin n.1,
      ∫ x in M.node ⟨ν.1, Nat.lt_succ_of_lt (Nat.lt_trans ν.2 n.isLt)⟩..
          M.node ⟨ν.1 + 1, Nat.succ_lt_succ (Nat.lt_trans ν.2 n.isLt)⟩,
          (t - x) ^ (α - 1) • g x =
        (M.step ⟨ν.1, Nat.lt_trans ν.2 n.isLt⟩) ^ α • ∫ τ in (0 : ℝ)..1,
          ((∑ i ∈ Finset.univ.filter
              (fun i : Fin N ↦ (⟨ν.1, Nat.lt_trans ν.2 n.isLt⟩ : Fin N) ≤ i ∧ i < n),
              M.step i / M.step ⟨ν.1, Nat.lt_trans ν.2 n.isLt⟩) +
            c * (M.step n / M.step ⟨ν.1, Nat.lt_trans ν.2 n.isLt⟩) - τ) ^ (α - 1) •
            g (M.node (⟨ν.1, Nat.lt_trans ν.2 n.isLt⟩ : Fin N).castSucc +
              τ * M.step ⟨ν.1, Nat.lt_trans ν.2 n.isLt⟩) := by
    intro ν
    let ν' : Fin N := ⟨ν.1, Nat.lt_trans ν.2 n.isLt⟩
    have hcast : (⟨ν.1, Nat.lt_succ_of_lt (Nat.lt_trans ν.2 n.isLt)⟩ : Fin (N + 1)) =
        ν'.castSucc := rfl
    have hsucc : (⟨ν.1 + 1, Nat.succ_lt_succ (Nat.lt_trans ν.2 n.isLt)⟩ : Fin (N + 1)) =
        ν'.succ := rfl
    change ∫ x in M.node ⟨ν.1, Nat.lt_succ_of_lt (Nat.lt_trans ν.2 n.isLt)⟩..
        M.node ⟨ν.1 + 1, Nat.succ_lt_succ (Nat.lt_trans ν.2 n.isLt)⟩,
        (t - x) ^ (α - 1) • g x =
      (M.step ν') ^ α • ∫ τ in (0 : ℝ)..1,
        ((∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ ν' ≤ i ∧ i < n),
            M.step i / M.step ν') + c * (M.step n / M.step ν') - τ) ^ (α - 1) •
          g (M.node ν'.castSucc + τ * M.step ν')
    rw [hcast, hsucc]
    have hstep_pos : 0 < M.step ν' := M.step_pos ν'
    have hstep_ne : M.step ν' ≠ 0 := hstep_pos.ne'
    rw [M.node_succ_eq_add_step ν']
    have hcomp := intervalIntegral.smul_integral_comp_mul_add
      (fun x : ℝ ↦ (t - x) ^ (α - 1) • g x) (M.step ν') (M.node ν'.castSucc) (a := 0) (b := 1)
    simp only [mul_zero, zero_add, mul_one] at hcomp
    have hscaled : ∫ x in M.node ν'.castSucc..M.node ν'.castSucc + M.step ν',
          (t - x) ^ (α - 1) • g x =
        M.step ν' • ∫ τ in (0 : ℝ)..1,
          (t - (M.node ν'.castSucc + τ * M.step ν')) ^ (α - 1) •
            g (M.node ν'.castSucc + τ * M.step ν') := by
      rw [add_comm (M.node ν'.castSucc), ← hcomp]
      congr 1
      refine intervalIntegral.integral_congr fun τ _ ↦ ?_
      rw [mul_comm (M.step ν') τ, add_comm (M.node ν'.castSucc)]
    rw [hscaled]
    have hdiff_sum : t - M.node ν'.castSucc =
        M.step ν' * ((∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ ν' ≤ i ∧ i < n),
          M.step i / M.step ν') + c * (M.step n / M.step ν')) := by
      have hνn : ν'.castSucc ≤ n.castSucc := Fin.le_def.mpr ν.2.le
      have hnd := M.node_sub_node_eq_sum hνn
      have hfilt : Finset.univ.filter (fun i : Fin N ↦ ν'.castSucc.1 ≤ i.1 ∧ i.1 < n.castSucc.1) =
          Finset.univ.filter (fun i : Fin N ↦ ν' ≤ i ∧ i < n) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_castSucc]
        rfl
      rw [hfilt] at hnd
      have hmul_sum : M.step ν' * ∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ ν' ≤ i ∧ i < n),
            M.step i / M.step ν' =
          ∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ ν' ≤ i ∧ i < n), M.step i := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        field_simp [hstep_ne]
      dsimp only [t]
      calc M.node n.castSucc + c * M.step n - M.node ν'.castSucc
          = (M.node n.castSucc - M.node ν'.castSucc) + c * M.step n := by ring
        _ = (∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ ν' ≤ i ∧ i < n), M.step i) +
              c * M.step n := by rw [hnd]
        _ = M.step ν' * ((∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ ν' ≤ i ∧ i < n),
              M.step i / M.step ν') + c * (M.step n / M.step ν')) := by
            rw [mul_add, hmul_sum]; field_simp [hstep_ne]
    let S := (∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ ν' ≤ i ∧ i < n),
        M.step i / M.step ν') + c * (M.step n / M.step ν')
    have hfactor : ∫ τ in (0 : ℝ)..1,
          (t - (M.node ν'.castSucc + τ * M.step ν')) ^ (α - 1) •
            g (M.node ν'.castSucc + τ * M.step ν') =
        (M.step ν') ^ (α - 1) • ∫ τ in (0 : ℝ)..1,
          (S - τ) ^ (α - 1) • g (M.node ν'.castSucc + τ * M.step ν') := by
      rw [← intervalIntegral.integral_smul]
      refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
      rw [uIcc_of_le zero_le_one] at hτ
      have hτ_le : τ ≤ S := by
        have hmem_self : ν' ∈ Finset.univ.filter (fun i : Fin N ↦ ν' ≤ i ∧ i < n) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl, Fin.lt_def.mpr ν.2⟩
        have h1_le_sum : 1 ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ ν' ≤ i ∧ i < n),
            M.step i / M.step ν' := by
          calc (1 : ℝ) = M.step ν' / M.step ν' := (div_self hstep_ne).symm
            _ ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ ν' ≤ i ∧ i < n),
                M.step i / M.step ν' :=
              Finset.single_le_sum (fun i _ ↦ div_nonneg (M.step_pos i).le hstep_pos.le) hmem_self
        have hc_nn : 0 ≤ c * (M.step n / M.step ν') :=
          mul_nonneg hc.1 (div_nonneg (M.step_pos n).le hstep_pos.le)
        linarith [hτ.2]
      have hrew : t - (M.node ν'.castSucc + τ * M.step ν') = M.step ν' * (S - τ) := by
        calc t - (M.node ν'.castSucc + τ * M.step ν')
            = (t - M.node ν'.castSucc) - τ * M.step ν' := by ring
          _ = M.step ν' * S - τ * M.step ν' := by rw [hdiff_sum]
          _ = M.step ν' * (S - τ) := by ring
      rw [hrew, Real.mul_rpow hstep_pos.le (sub_nonneg.mpr hτ_le), smul_smul]
    rw [hfactor, smul_smul, ← Real.rpow_one_add' hstep_pos.le (by linarith : 1 + (α - 1) ≠ 0),
      add_sub_cancel]
  have hhist_sum :
      ∑ ν : Fin n.1,
        ∫ x in M.node ⟨ν.1, Nat.lt_succ_of_lt (Nat.lt_trans ν.2 n.isLt)⟩..
          M.node ⟨ν.1 + 1, Nat.succ_lt_succ (Nat.lt_trans ν.2 n.isLt)⟩,
          (t - x) ^ (α - 1) • g x =
      ∑ ν ∈ Finset.univ.filter (fun ν : Fin N ↦ ν < n),
        (M.step ν) ^ α • ∫ τ in (0 : ℝ)..1,
          ((∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ ν ≤ i ∧ i < n),
              M.step i / M.step ν) + c * (M.step n / M.step ν) - τ) ^ (α - 1) •
            g (M.node ν.castSucc + τ * M.step ν) := by
    have hleft :
        ∑ ν : Fin n.1,
          ∫ x in M.node ⟨ν.1, Nat.lt_succ_of_lt (Nat.lt_trans ν.2 n.isLt)⟩..
            M.node ⟨ν.1 + 1, Nat.succ_lt_succ (Nat.lt_trans ν.2 n.isLt)⟩,
            (t - x) ^ (α - 1) • g x =
        ∑ ν : Fin n.1,
          (M.step ⟨ν.1, Nat.lt_trans ν.2 n.isLt⟩) ^ α • ∫ τ in (0 : ℝ)..1,
            ((∑ i ∈ Finset.univ.filter
                (fun i : Fin N ↦ (⟨ν.1, Nat.lt_trans ν.2 n.isLt⟩ : Fin N) ≤ i ∧ i < n),
                M.step i / M.step ⟨ν.1, Nat.lt_trans ν.2 n.isLt⟩) +
              c * (M.step n / M.step ⟨ν.1, Nat.lt_trans ν.2 n.isLt⟩) - τ) ^ (α - 1) •
              g (M.node (⟨ν.1, Nat.lt_trans ν.2 n.isLt⟩ : Fin N).castSucc +
                τ * M.step ⟨ν.1, Nat.lt_trans ν.2 n.isLt⟩) :=
      Finset.sum_congr rfl fun ν _ ↦ hterm_hist ν
    rw [hleft]
    symm
    refine Finset.sum_bij'
      (fun ν hν ↦ (⟨ν.1, by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def] at hν
        exact hν⟩ : Fin n.1))
      (fun ν _ ↦ (⟨ν.1, Nat.lt_trans ν.2 n.isLt⟩ : Fin N)) ?_ ?_ ?_ ?_ ?_
    · intro ν _; exact Finset.mem_univ _
    · intro ν _
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.lt_def.mpr ν.2⟩
    · intro ν _; exact Fin.ext rfl
    · intro ν _; exact Fin.ext rfl
    · intro ν _; rfl
  have hloc_int :
      ∫ x in M.node n.castSucc..t, (t - x) ^ (α - 1) • g x =
        (M.step n) ^ α • ∫ τ in (0 : ℝ)..c,
          (c - τ) ^ (α - 1) • g (M.node n.castSucc + τ * M.step n) := by
    have hn_pos : 0 < M.step n := M.step_pos n
    have hn_ne : M.step n ≠ 0 := hn_pos.ne'
    have hcomp := intervalIntegral.smul_integral_comp_mul_add
      (fun x : ℝ ↦ (t - x) ^ (α - 1) • g x) (M.step n) (M.node n.castSucc) (a := 0) (b := c)
    simp only [mul_zero, zero_add] at hcomp
    have hscaled : ∫ x in M.node n.castSucc..t, (t - x) ^ (α - 1) • g x =
        M.step n • ∫ τ in (0 : ℝ)..c,
          (t - (M.node n.castSucc + τ * M.step n)) ^ (α - 1) •
            g (M.node n.castSucc + τ * M.step n) := by
      have ht_eq : M.step n * c + M.node n.castSucc = t := by
        dsimp only [t]; ring
      rw [ht_eq] at hcomp
      rw [← hcomp]
      congr 1
      refine intervalIntegral.integral_congr fun τ _ ↦ ?_
      rw [mul_comm (M.step n) τ, add_comm (M.node n.castSucc)]
    rw [hscaled]
    have hfactor : ∫ τ in (0 : ℝ)..c,
          (t - (M.node n.castSucc + τ * M.step n)) ^ (α - 1) •
            g (M.node n.castSucc + τ * M.step n) =
        (M.step n) ^ (α - 1) • ∫ τ in (0 : ℝ)..c,
          (c - τ) ^ (α - 1) • g (M.node n.castSucc + τ * M.step n) := by
      rw [← intervalIntegral.integral_smul]
      refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
      rw [uIcc_of_le hc.1] at hτ
      have hrew : t - (M.node n.castSucc + τ * M.step n) = M.step n * (c - τ) := by
        dsimp only [t]; ring
      rw [hrew, Real.mul_rpow hn_pos.le (sub_nonneg.mpr hτ.2), smul_smul]
    rw [hfactor, smul_smul, ← Real.rpow_one_add' hn_pos.le (by linarith : 1 + (α - 1) ≠ 0),
      add_sub_cancel]
  rw [hhist_sum, hloc_int, smul_add, smul_smul, mul_comm (Real.Gamma α)⁻¹ ((M.step n) ^ α),
    ← div_eq_mul_inv, add_assoc]

/-- Corollary of `volterra_piecewise_decomp` for any `IsVolterraIVPSolution` whose forcing
$x \mapsto f(x, y(x))$ is continuous on $[0, T]$. -/
theorem isVolterraIVPSolution_piecewise_decomp {α : ℝ} {N : ℕ} (M : TimeMesh N) (n : Fin N)
    {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1) {f : ℝ → E → E} {y₀ : E} {y : ℝ → E}
    (hα : 0 < α) (hf : ContinuousOn (fun x ↦ f x (y x)) (Icc 0 M.totalTime))
    (hvol : IsVolterraIVPSolution α M.totalTime f y₀ y) :
    M.piecewiseRestrict y n (c * M.step n) =
      y₀ + (Real.Gamma α)⁻¹ •
        (∑ ν ∈ Finset.univ.filter (fun ν : Fin N ↦ ν < n),
          (M.step ν) ^ α • ∫ τ in (0 : ℝ)..1,
            ((∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ ν ≤ i ∧ i < n),
                M.step i / M.step ν) + c * (M.step n / M.step ν) - τ) ^ (α - 1) •
              f (M.node ν.castSucc + τ * M.step ν)
                (M.piecewiseRestrict y ν (τ * M.step ν))) +
        ((M.step n) ^ α / Real.Gamma α) • ∫ τ in (0 : ℝ)..c,
          (c - τ) ^ (α - 1) •
            f (M.node n.castSucc + τ * M.step n) (M.piecewiseRestrict y n (τ * M.step n)) := by
  have ht_mem : M.node n.castSucc + c * M.step n ∈ Icc 0 M.totalTime := by
    refine ⟨add_nonneg (M.node_nonneg n.castSucc) (mul_nonneg hc.1 (M.step_pos n).le), ?_⟩
    have hsucc : M.node n.castSucc + c * M.step n ≤ M.node n.succ := by
      rw [M.node_succ_eq_add_step n]
      nlinarith [hc.2, M.step_pos n]
    exact hsucc.trans (M.node_le_totalTime n.succ)
  rw [TimeMesh.piecewiseRestrict_apply, hvol _ ht_mem]
  simpa only [TimeMesh.piecewiseRestrict_apply] using
    volterra_piecewise_decomp M n hc y₀ hα hf

/-- Corollary of `volterra_piecewise_decomp` for any autonomous `IsAutoVolterraIVPSolution`
with continuous composition $x \mapsto f(y(x))$ on $[0, T]$. -/
theorem isAutoVolterraIVPSolution_piecewise_decomp {α : ℝ} {N : ℕ} (M : TimeMesh N) (n : Fin N)
    {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1) {f : E → E} {y₀ : E} {y : ℝ → E}
    (hα : 0 < α) (hf : ContinuousOn (fun x ↦ f (y x)) (Icc 0 M.totalTime))
    (hvol : IsAutoVolterraIVPSolution α M.totalTime f y₀ y) :
    M.piecewiseRestrict y n (c * M.step n) =
      y₀ + (Real.Gamma α)⁻¹ •
        (∑ ν ∈ Finset.univ.filter (fun ν : Fin N ↦ ν < n),
          (M.step ν) ^ α • ∫ τ in (0 : ℝ)..1,
            ((∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ ν ≤ i ∧ i < n),
                M.step i / M.step ν) + c * (M.step n / M.step ν) - τ) ^ (α - 1) •
              f (M.piecewiseRestrict y ν (τ * M.step ν))) +
        ((M.step n) ^ α / Real.Gamma α) • ∫ τ in (0 : ℝ)..c,
          (c - τ) ^ (α - 1) • f (M.piecewiseRestrict y n (τ * M.step n)) := by
  exact isVolterraIVPSolution_piecewise_decomp (f := fun _ ↦ f) M n hc hα hf hvol

end PiecewiseDecomp

section GradedAndUniform

/-- Geometrically graded mesh with initial step $h_1 > 0$, grading ratio $r > 0$, and $N$
subintervals of step sizes $h_n = r^{n - 1} h_1$. -/
def gradedMesh (h₁ r : ℝ) (N : ℕ) (hh₁ : 0 < h₁) (hr : 0 < r) : TimeMesh N where
  step n := r ^ (n : ℕ) * h₁
  step_pos n := mul_pos (pow_pos hr n.1) hh₁

/-- Evaluation formula for `gradedMesh` step sizes. -/
@[simp, grind =] theorem gradedMesh_step {h₁ r : ℝ} {N : ℕ} (hh₁ : 0 < h₁) (hr : 0 < r)
    (n : Fin N) : (gradedMesh h₁ r N hh₁ hr).step n = r ^ (n : ℕ) * h₁ := rfl

/-- Total time of a graded mesh when $r \ne 1$: $T = h_1 \frac{r^N - 1}{r - 1}$. -/
theorem gradedMesh_totalTime_of_ne_one {h₁ r : ℝ} {N : ℕ} (hh₁ : 0 < h₁) (hr : 0 < r)
    (hr1 : r ≠ 1) :
    (gradedMesh h₁ r N hh₁ hr).totalTime = h₁ * (r ^ N - 1) / (r - 1) := by
  rw [TimeMesh.totalTime_def]
  simp only [gradedMesh_step]
  rw [← Finset.sum_mul, Fin.sum_univ_eq_sum_range, geom_sum_eq hr1]
  ring

/-- Node formula for a graded mesh when $r \ne 1$:
$t_n = h_1 \frac{r^n - 1}{r - 1}$. -/
theorem gradedMesh_node_of_ne_one {h₁ r : ℝ} {N : ℕ} (hh₁ : 0 < h₁) (hr : 0 < r)
    (hr1 : r ≠ 1) (n : Fin (N + 1)) :
    (gradedMesh h₁ r N hh₁ hr).node n = h₁ * (r ^ (n : ℕ) - 1) / (r - 1) := by
  rw [TimeMesh.node_def]
  have hsum :
      ∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ i.1 < n.1), (gradedMesh h₁ r N hh₁ hr).step i =
        ∑ j ∈ Finset.range n.1, r ^ j * h₁ := by
    refine Finset.sum_bij'
      (fun i _ ↦ i.1)
      (fun j hj ↦ ⟨j, Nat.lt_of_lt_of_le (Finset.mem_range.mp hj) (Nat.le_of_lt_succ n.isLt)⟩)
      ?_ ?_ ?_ ?_ ?_
    · intro i hi
      exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
    · intro j hj
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hj⟩
    · intro _ _; exact Fin.ext rfl
    · intro _ _; rfl
    · intro _ _; rfl
  rw [hsum, ← Finset.sum_mul, geom_sum_eq hr1]
  ring

/-- Graded history memory term $\phi_{n-1}^\alpha(c; h_1, r, y)$. -/
noncomputable def gradedHistoryTerm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {N : ℕ} (α h₁ r c : ℝ) (hh₁ : 0 < h₁) (hr : 0 < r) (f : E → E) (y : ℝ → E) (n : Fin N) : E :=
  let M := gradedMesh h₁ r N hh₁ hr
  y 0 + (h₁ ^ α / Real.Gamma α) •
    (∑ ν ∈ Finset.univ.filter (fun ν : Fin N ↦ ν < n),
      r ^ (α * (ν : ℝ)) • ∫ τ in (0 : ℝ)..1,
        ((r ^ (n.1 - ν.1) - 1) / (r - 1) + c * r ^ (n.1 - ν.1) - τ) ^ (α - 1) •
          f (M.piecewiseRestrict y ν (τ * r ^ (ν : ℕ) * h₁)))

/-- Definitional unfolding of `gradedHistoryTerm`. -/
lemma gradedHistoryTerm_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {N : ℕ} (α h₁ r c : ℝ) (hh₁ : 0 < h₁) (hr : 0 < r) (f : E → E) (y : ℝ → E) (n : Fin N) :
    gradedHistoryTerm α h₁ r c hh₁ hr f y n =
      y 0 + (h₁ ^ α / Real.Gamma α) •
        (∑ ν ∈ Finset.univ.filter (fun ν : Fin N ↦ ν < n),
          r ^ (α * (ν : ℝ)) • ∫ τ in (0 : ℝ)..1,
            ((r ^ (n.1 - ν.1) - 1) / (r - 1) + c * r ^ (n.1 - ν.1) - τ) ^ (α - 1) •
              f ((gradedMesh h₁ r N hh₁ hr).piecewiseRestrict y ν (τ * r ^ (ν : ℕ) * h₁))) :=
  rfl

/-- **Graded piecewise Volterra integral decomposition**: for $\alpha > 0$,
$h_1 > 0$, $r > 1$, $c \in [0, 1]$, and any continuous autonomous Volterra solution on $[0, T]$,
$y_n(c h_n)$ decomposes into $\phi_{n-1}^\alpha(c; h_1, r, y)$ plus the local subinterval
fractional integral. -/
theorem volterra_graded_decomp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {α h₁ r : ℝ} {N : ℕ} (hh₁ : 0 < h₁) (hr1 : 1 < r) (n : Fin N)
    {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1) {f : E → E} {y₀ : E} {y : ℝ → E}
    (hα : 0 < α) (hf : ContinuousOn (fun x ↦ f (y x)) (Icc 0 (gradedMesh h₁ r N hh₁
      (zero_lt_one.trans hr1)).totalTime))
    (hvol : IsAutoVolterraIVPSolution α (gradedMesh h₁ r N hh₁
      (zero_lt_one.trans hr1)).totalTime f y₀ y) :
    (gradedMesh h₁ r N hh₁ (zero_lt_one.trans hr1)).piecewiseRestrict y n
        (c * (gradedMesh h₁ r N hh₁ (zero_lt_one.trans hr1)).step n) =
      gradedHistoryTerm α h₁ r c hh₁ (zero_lt_one.trans hr1) f y n +
        (h₁ ^ α * r ^ (α * (n : ℝ)) / Real.Gamma α) • ∫ τ in (0 : ℝ)..c,
          (c - τ) ^ (α - 1) •
            f ((gradedMesh h₁ r N hh₁ (zero_lt_one.trans hr1)).piecewiseRestrict y n
              (τ * r ^ (n : ℕ) * h₁)) := by
  have hr : 0 < r := zero_lt_one.trans hr1
  have hr_ne : r ≠ 1 := hr1.ne'
  let M := gradedMesh h₁ r N hh₁ hr
  have hy0 : y 0 = y₀ := by
    have h := hvol 0 ⟨le_rfl, M.totalTime_nonneg⟩
    simpa using h
  have hbase := isAutoVolterraIVPSolution_piecewise_decomp M n hc hα hf hvol
  change M.piecewiseRestrict y n (c * M.step n) =
    gradedHistoryTerm α h₁ r c hh₁ hr f y n +
      (h₁ ^ α * r ^ (α * (n : ℝ)) / Real.Gamma α) • ∫ τ in (0 : ℝ)..c,
        (c - τ) ^ (α - 1) • f (M.piecewiseRestrict y n (τ * r ^ (n : ℕ) * h₁))
  rw [hbase]
  have hhist_eq : y₀ + (Real.Gamma α)⁻¹ •
        (∑ ν ∈ Finset.univ.filter (fun ν : Fin N ↦ ν < n),
          (M.step ν) ^ α • ∫ τ in (0 : ℝ)..1,
            ((∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ ν ≤ i ∧ i < n),
                M.step i / M.step ν) + c * (M.step n / M.step ν) - τ) ^ (α - 1) •
              f (M.piecewiseRestrict y ν (τ * M.step ν))) =
      gradedHistoryTerm α h₁ r c hh₁ hr f y n := by
    rw [gradedHistoryTerm_def, hy0]
    congr 1
    have hsum_eq :
        ∑ ν ∈ Finset.univ.filter (fun ν : Fin N ↦ ν < n),
          (M.step ν) ^ α • ∫ τ in (0 : ℝ)..1,
            ((∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ ν ≤ i ∧ i < n),
                M.step i / M.step ν) + c * (M.step n / M.step ν) - τ) ^ (α - 1) •
              f (M.piecewiseRestrict y ν (τ * M.step ν)) =
        h₁ ^ α • ∑ ν ∈ Finset.univ.filter (fun ν : Fin N ↦ ν < n),
          r ^ (α * (ν : ℝ)) • ∫ τ in (0 : ℝ)..1,
            ((r ^ (n.1 - ν.1) - 1) / (r - 1) + c * r ^ (n.1 - ν.1) - τ) ^ (α - 1) •
              f (M.piecewiseRestrict y ν (τ * r ^ (ν : ℕ) * h₁)) := by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun ν hν ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def] at hν
      have hstep_pow : (M.step ν) ^ α = h₁ ^ α * r ^ (α * (ν : ℝ)) := by
        simp only [M, gradedMesh_step]
        rw [Real.mul_rpow (pow_nonneg hr.le ν.1) hh₁.le, ← Real.rpow_natCast r ν.1,
          ← Real.rpow_mul hr.le, mul_comm (ν : ℝ) α, mul_comm]
      have hsum_ratio :
          ∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ ν ≤ i ∧ i < n), M.step i / M.step ν =
            (r ^ (n.1 - ν.1) - 1) / (r - 1) := by
        have hstep_div : ∀ i : Fin N, M.step i / M.step ν = r ^ (i : ℕ) / r ^ (ν : ℕ) := by
          intro i
          simp only [M, gradedMesh_step]
          field_simp [hh₁.ne']
        have hbij :
            ∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ ν ≤ i ∧ i < n), M.step i / M.step ν =
              ∑ j ∈ Finset.range (n.1 - ν.1), r ^ j := by
          refine Finset.sum_bij'
            (fun i _ ↦ i.1 - ν.1)
            (fun j hj ↦ ⟨ν.1 + j, by
              have hjn : j < n.1 - ν.1 := Finset.mem_range.mp hj
              exact lt_trans (by omega : ν.1 + j < n.1) n.2⟩)
            ?_ ?_ ?_ ?_ ?_
          · intro i hi
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def,
              Fin.lt_def] at hi
            rw [Finset.mem_range]; omega
          · intro j hj
            rw [Finset.mem_range] at hj
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def, Fin.lt_def]
            omega
          · intro i hi
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def] at hi
            exact Fin.ext (Nat.add_sub_of_le hi.1)
          · intro j _; exact Nat.add_sub_cancel_left ν.1 j
          · intro i hi
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def] at hi
            rw [hstep_div]
            have hadd : i.1 = ν.1 + (i.1 - ν.1) := (Nat.add_sub_of_le hi.1).symm
            nth_rw 1 [hadd]
            rw [pow_add, mul_div_cancel_left₀ _ (pow_ne_zero _ hr.ne')]
        rw [hbij, geom_sum_eq hr_ne]
      have hlast_ratio : M.step n / M.step ν = r ^ (n.1 - ν.1) := by
        simp only [M, gradedMesh_step]
        have hsub : n.1 = ν.1 + (n.1 - ν.1) := (Nat.add_sub_of_le hν.le).symm
        rw [mul_div_mul_right _ _ hh₁.ne']
        nth_rw 1 [hsub]
        rw [pow_add, mul_div_cancel_left₀ _ (pow_ne_zero _ hr.ne')]
      have harg_eq :
          ∫ τ in (0 : ℝ)..1,
            ((∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ ν ≤ i ∧ i < n),
                M.step i / M.step ν) + c * (M.step n / M.step ν) - τ) ^ (α - 1) •
              f (M.piecewiseRestrict y ν (τ * M.step ν)) =
          ∫ τ in (0 : ℝ)..1,
            ((r ^ (n.1 - ν.1) - 1) / (r - 1) + c * r ^ (n.1 - ν.1) - τ) ^ (α - 1) •
              f (M.piecewiseRestrict y ν (τ * r ^ (ν : ℕ) * h₁)) := by
        rw [hsum_ratio, hlast_ratio]
        refine intervalIntegral.integral_congr fun τ _ ↦ ?_
        simp only [M, gradedMesh_step, mul_assoc]
      rw [hstep_pow, smul_smul, harg_eq]
    rw [hsum_eq, smul_smul, ← div_eq_inv_mul]
  have hloc_eq : ((M.step n) ^ α / Real.Gamma α) • ∫ τ in (0 : ℝ)..c,
        (c - τ) ^ (α - 1) • f (M.piecewiseRestrict y n (τ * M.step n)) =
      (h₁ ^ α * r ^ (α * (n : ℝ)) / Real.Gamma α) • ∫ τ in (0 : ℝ)..c,
        (c - τ) ^ (α - 1) • f (M.piecewiseRestrict y n (τ * r ^ (n : ℕ) * h₁)) := by
    have hstep_pow : (M.step n) ^ α = h₁ ^ α * r ^ (α * (n : ℝ)) := by
      simp only [M, gradedMesh_step]
      rw [Real.mul_rpow (pow_nonneg hr.le n.1) hh₁.le, ← Real.rpow_natCast r n.1,
        ← Real.rpow_mul hr.le, mul_comm (n : ℝ) α, mul_comm]
    rw [hstep_pow]
    congr 1
    refine intervalIntegral.integral_congr fun τ _ ↦ ?_
    simp only [M, gradedMesh_step, mul_assoc]
  rw [hhist_eq, hloc_eq]

/-- Uniform mesh on $[0, T]$ with $N \ge 1$ subintervals of constant step size
$h_1 = T / N$. -/
noncomputable def uniformMesh (T : ℝ) (N : ℕ) (hT : 0 < T) (hN : 0 < N) : TimeMesh N where
  step _ := T / (N : ℝ)
  step_pos _ := div_pos hT (Nat.cast_pos.mpr hN)

/-- Evaluation formula for `uniformMesh` step sizes. -/
@[simp, grind =] theorem uniformMesh_step {T : ℝ} {N : ℕ} (hT : 0 < T) (hN : 0 < N)
    (n : Fin N) : (uniformMesh T N hT hN).step n = T / (N : ℝ) := rfl

/-- Uniform mesh node formula $t_n = n \cdot (T / N)$. -/
@[simp, grind =] theorem uniformMesh_node {T : ℝ} {N : ℕ} (hT : 0 < T) (hN : 0 < N)
    (n : Fin (N + 1)) : (uniformMesh T N hT hN).node n = (n : ℝ) * (T / (N : ℝ)) := by
  rw [TimeMesh.node_def]
  simp only [uniformMesh_step, Finset.sum_const, nsmul_eq_mul]
  congr 1
  have hcard : (Finset.univ.filter (fun i : Fin N ↦ i.1 < n.1)).card = n.1 := by
    have hbij : (Finset.univ.filter (fun i : Fin N ↦ i.1 < n.1)).card =
        (Finset.range n.1).card := by
      refine Finset.card_bij (fun i _ ↦ i.1) ?_ ?_ ?_
      · intro i hi
        exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
      · intro _ _ _ _ hab
        exact Fin.ext hab
      · intro k hk
        refine ⟨⟨k, Nat.lt_of_lt_of_le (Finset.mem_range.mp hk) (Nat.le_of_lt_succ n.isLt)⟩,
          ?_, rfl⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hk⟩
    rw [hbij, Finset.card_range]
  rw [hcard]

/-- Total time of a uniform mesh on $[0, T]$ equals $T$. -/
@[simp, grind =] theorem uniformMesh_totalTime {T : ℝ} {N : ℕ} (hT : 0 < T) (hN : 0 < N) :
    (uniformMesh T N hT hN).totalTime = T := by
  rw [TimeMesh.totalTime_def]
  simp only [uniformMesh_step, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  exact mul_div_cancel₀ T (Nat.cast_ne_zero.mpr hN.ne')

/-- Uniform-mesh history term $\phi_{n-1}^\alpha(c; h_1, 1, y)$. -/
noncomputable def uniformHistoryTerm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {N : ℕ} (α T c : ℝ) (hT : 0 < T) (hN : 0 < N) (f : E → E) (y : ℝ → E) (n : Fin N) : E :=
  let M := uniformMesh T N hT hN
  let h₁ := T / (N : ℝ)
  y 0 + (h₁ ^ α / Real.Gamma α) •
    (∑ ν ∈ Finset.univ.filter (fun ν : Fin N ↦ ν < n),
      ∫ τ in (0 : ℝ)..1,
        ((n.1 : ℝ) - (ν.1 : ℝ) + c - τ) ^ (α - 1) • f (M.piecewiseRestrict y ν (τ * h₁)))

/-- Definitional unfolding of `uniformHistoryTerm`. -/
lemma uniformHistoryTerm_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {N : ℕ} (α T c : ℝ) (hT : 0 < T) (hN : 0 < N) (f : E → E) (y : ℝ → E) (n : Fin N) :
    uniformHistoryTerm α T c hT hN f y n =
      y 0 + ((T / (N : ℝ)) ^ α / Real.Gamma α) •
        (∑ ν ∈ Finset.univ.filter (fun ν : Fin N ↦ ν < n),
          ∫ τ in (0 : ℝ)..1,
            ((n.1 : ℝ) - (ν.1 : ℝ) + c - τ) ^ (α - 1) •
              f ((uniformMesh T N hT hN).piecewiseRestrict y ν (τ * (T / (N : ℝ))))) := rfl

/-- **Uniform piecewise Volterra integral decomposition**: for $\alpha > 0$,
$T > 0$, $N > 0$, $c \in [0, 1]$, and any continuous autonomous Volterra solution on $[0, T]$,
$y_n(c h_1)$ decomposes into $\phi_{n-1}^\alpha(c; h_1, 1, y)$ plus the local integral over
$[0, c]$. -/
theorem volterra_uniform_decomp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {α T : ℝ} {N : ℕ} (hT : 0 < T) (hN : 0 < N) (n : Fin N)
    {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1) {f : E → E} {y₀ : E} {y : ℝ → E}
    (hα : 0 < α) (hf : ContinuousOn (fun x ↦ f (y x)) (Icc 0 T))
    (hvol : IsAutoVolterraIVPSolution α T f y₀ y) :
    let M := uniformMesh T N hT hN
    let h₁ := T / (N : ℝ)
    M.piecewiseRestrict y n (c * h₁) =
      uniformHistoryTerm α T c hT hN f y n +
        (h₁ ^ α / Real.Gamma α) • ∫ τ in (0 : ℝ)..c,
          (c - τ) ^ (α - 1) • f (M.piecewiseRestrict y n (τ * h₁)) := by
  let M := uniformMesh T N hT hN
  let h₁ := T / (N : ℝ)
  have hh₁ : 0 < h₁ := div_pos hT (Nat.cast_pos.mpr hN)
  have hh₁_ne : h₁ ≠ 0 := hh₁.ne'
  have htot : M.totalTime = T := uniformMesh_totalTime hT hN
  have hf' : ContinuousOn (fun x ↦ f (y x)) (Icc 0 M.totalTime) := by simpa [htot] using hf
  have hvol' : IsAutoVolterraIVPSolution α M.totalTime f y₀ y := by simpa [htot] using hvol
  have hy0 : y 0 = y₀ := by
    have h := hvol 0 ⟨le_rfl, hT.le⟩
    simpa using h
  have hbase := isAutoVolterraIVPSolution_piecewise_decomp M n hc hα hf' hvol'
  simp only [M, uniformMesh_step] at hbase ⊢
  rw [hbase]
  congr 1
  rw [uniformHistoryTerm_def, hy0]
  congr 1
  have hsum_eq :
      ∑ ν ∈ Finset.univ.filter (fun ν : Fin N ↦ ν < n),
        (T / (N : ℝ)) ^ α • ∫ τ in (0 : ℝ)..1,
          ((∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ ν ≤ i ∧ i < n),
              (T / (N : ℝ)) / (T / (N : ℝ))) + c * ((T / (N : ℝ)) / (T / (N : ℝ))) - τ) ^
                (α - 1) •
            f ((uniformMesh T N hT hN).piecewiseRestrict y ν (τ * (T / (N : ℝ)))) =
      (T / (N : ℝ)) ^ α • ∑ ν ∈ Finset.univ.filter (fun ν : Fin N ↦ ν < n),
        ∫ τ in (0 : ℝ)..1,
          ((n.1 : ℝ) - (ν.1 : ℝ) + c - τ) ^ (α - 1) •
            f ((uniformMesh T N hT hN).piecewiseRestrict y ν (τ * (T / (N : ℝ)))) := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun ν hν ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def] at hν
    congr 1
    have hcard : (Finset.univ.filter (fun i : Fin N ↦ ν ≤ i ∧ i < n)).card = n.1 - ν.1 := by
      have hcard_eq : (Finset.univ.filter (fun i : Fin N ↦ ν ≤ i ∧ i < n)).card =
          (Finset.Ico ν.1 n.1).card := by
        refine Finset.card_bij (fun i _ ↦ i.1) ?_ ?_ ?_
        · intro i hi
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def, Fin.lt_def] at hi
          exact Finset.mem_Ico.mpr hi
        · intro a _ b _ hab
          exact Fin.ext hab
        · intro k hk
          rw [Finset.mem_Ico] at hk
          refine ⟨⟨k, hk.2.trans n.2⟩, ?_, rfl⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩
      rw [hcard_eq, Nat.card_Ico]
    have hsum_val :
        (∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ ν ≤ i ∧ i < n),
          (T / (N : ℝ)) / (T / (N : ℝ))) = (n.1 : ℝ) - (ν.1 : ℝ) := by
      rw [div_self hh₁_ne, Finset.sum_const, nsmul_eq_mul, mul_one, hcard,
        Nat.cast_sub hν.le]
    rw [hsum_val, div_self hh₁_ne, mul_one]
  rw [hsum_eq, smul_smul, ← div_eq_inv_mul]

end GradedAndUniform

end TimeMeshSection

end Papers.arxiv_2403_04916
