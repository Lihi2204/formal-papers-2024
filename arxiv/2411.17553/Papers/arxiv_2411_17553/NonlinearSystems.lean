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

public import PaperLib.Analysis.PDE.LogisticElliptic.PiconeUniqueness
public import Papers.arxiv_2411_17553.HomogeneousOperator

import PaperLib.Analysis.PDE.SturmLiouville.RobinPeriodic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Connected.TotallyDisconnected
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.ODE.Gronwall.TwoSided

/-!
# Nonlinear Scalar Reaction--Diffusion Equations and Gauss--Green Logistic Identifiability

Formalizes the abstract nonlinear scalar reaction--diffusion framework of Section 4.1
(`arXiv:2411.17553`, Section 4, Theorem 4.1) and
Gauss--Green logistic identifiability (Examples 4.1--4.2)
under standard Lean axioms. One-dimensional and periodic logistic identifiability are proved in
`LogisticInterval1D` and `LogisticQuadDistortion`, and Section 4.2 in `CellMotility`:

1. **Nonlinear scalar framework (Theorem 4.1)**: `IsNonlinearRDSol` (space-time
   joint continuity on $\overline{\Omega} \times [0, T)$ and $C^2(\Omega) \cap C(\overline{\Omega})$
   spatial slices), `IsAuxNonlinearEllipticSol`, `nonlinearUniqueSet`, `nonlinearDiscreteSet`,
   `nonlinearContinuousSet`, `zero_mem_nonlinearContinuousSet_of_nonstationary`,
   `thm_nonlinear_scalar`, `thm_nonlinear_scalar_global_of_continuous_empty`,
   `thm_nonlinear_scalar_global_nonvacuity_witness`, and `remark_nonlinear_initial_ne_aux_sol`.
2. **Logistic reaction and Gauss--Green identifiability**: `logisticReaction`,
   `heteroLogisticReaction`, `logistic_identifiable_zero_diff` ($d_1 = d_2$),
   `hetero_logistic_gaussGreen_identifiable` ($b > 0$),
   `hetero_logistic_neg_gaussGreen_identifiable` ($b < 0$),
   `hetero_logistic_adm_eq_diff_b_identifiable` ($d_1 = d_2, b_1 = b_2$), and
   `logistic_ball3_gaussGreen_witness`.

## Main declarations

* `Papers.«arxiv-2411.17553».IsNonlinearRDSol`,
  `Papers.«arxiv-2411.17553».IsAuxNonlinearEllipticSol`,
  `Papers.«arxiv-2411.17553».auxNonlinearSolProfiles`,
  `Papers.«arxiv-2411.17553».nonlinearUniqueSet`,
  `Papers.«arxiv-2411.17553».nonlinearDiscreteSet`,
  `Papers.«arxiv-2411.17553».nonlinearContinuousSet`,
  `Papers.«arxiv-2411.17553».nonlinearPartition_properties`,
  `Papers.«arxiv-2411.17553».auxNonlinearEllipticSol_slice_of_common_sol`,
  `Papers.«arxiv-2411.17553».zero_mem_nonlinearContinuousSet_of_nonstationary`,
  `Papers.«arxiv-2411.17553».thm_nonlinear_scalar`,
  `Papers.«arxiv-2411.17553».thm_nonlinear_scalar_global_of_continuous_empty`,
  `Papers.«arxiv-2411.17553».thm_nonlinear_scalar_global_nonvacuity_witness`,
  `Papers.«arxiv-2411.17553».remark_nonlinear_initial_ne_aux_sol`.
* `Papers.«arxiv-2411.17553».logisticReaction`,
  `Papers.«arxiv-2411.17553».isLinearInParam_logisticReaction`,
  `Papers.«arxiv-2411.17553».heteroLogisticReaction`,
  `Papers.«arxiv-2411.17553».isLinearInParam_heteroLogisticReaction`,
  `Papers.«arxiv-2411.17553».logistic_identifiable_zero_diff`,
  `Papers.«arxiv-2411.17553».logisticPosGaussGreenAdm`,
  `Papers.«arxiv-2411.17553».logisticNegGaussGreenAdm`,
  `Papers.«arxiv-2411.17553».hetero_logistic_gaussGreen_identifiable`,
  `Papers.«arxiv-2411.17553».hetero_logistic_neg_gaussGreen_identifiable`,
  `Papers.«arxiv-2411.17553».hetero_logistic_adm_eq_diff_b_identifiable`,
  `Papers.«arxiv-2411.17553».logistic_ball3_gaussGreen_witness`.

## Source correspondence

Formalizes `arXiv:2411.17553` (`main.tex`), Section 4.1
(`main.tex:689--751`; the `\iffalse ... \fi` block at lines 774--841 is uncompiled and excluded):
* Eqs. (4.1)--(4.3), Theorem 4.1 -- `IsNonlinearRDSol`,
  `IsAuxNonlinearEllipticSol`, `nonlinearUniqueSet`, `nonlinearDiscreteSet`,
  `nonlinearContinuousSet`, `zero_mem_nonlinearContinuousSet_of_nonstationary`,
  `thm_nonlinear_scalar`, `thm_nonlinear_scalar_global_of_continuous_empty`,
  `thm_nonlinear_scalar_global_nonvacuity_witness`, `remark_nonlinear_initial_ne_aux_sol`.
* Examples 4.1--4.2 -- `logisticReaction`,
  `heteroLogisticReaction`, `logistic_identifiable_zero_diff`,
  `hetero_logistic_gaussGreen_identifiable`, `hetero_logistic_neg_gaussGreen_identifiable`,
  `hetero_logistic_adm_eq_diff_b_identifiable`, `logistic_ball3_gaussGreen_witness`.

## Formalization notes

See `LogisticInterval1D`, `LogisticQuadDistortion`, `CellMotility`, and
`README.md#formalization-notes` for Section 4.1–4.2 statement clarifications.
-/

public section
noncomputable section
namespace Papers.arxiv_2411_17553
open InnerProductSpace Laplacian Filter MeasureTheory Set
open scoped RealInnerProductSpace Gradient Topology

/-! ### Section 1: Nonlinear Scalar Reaction--Diffusion Framework and Theorem 4.1 -/

section
variable {n : ℕ} {P_B : Type*} (Ω : Set (EuclideanSpace ℝ (Fin n))) (T : ℝ)
  (bc : (EuclideanSpace ℝ (Fin n) → ℝ) → Prop) (adm : Set (EuclideanSpace ℝ (Fin n) → ℝ))
  (f : EuclideanSpace ℝ (Fin n) → ℝ → P_B → ℝ) (d : ℝ) (B : P_B)
  (u₀ : EuclideanSpace ℝ (Fin n) → ℝ) (u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ)
  (ψ : EuclideanSpace ℝ (Fin n) → ℝ)

/-- Classical solution predicate for $u_t - d \Delta u = f(x, u; B)$ on $\Omega \times (0, T)$
with joint continuity on $\overline{\Omega} \times [0, T)$ and
$C^2(\Omega) \cap C(\overline{\Omega})$ spatial slices. -/
def IsNonlinearRDSol : Prop :=
  ContinuousOn (Function.uncurry u) (closure Ω ×ˢ Ico 0 T) ∧
    (∀ t ∈ Ioo 0 T,
      ContinuousOn (fun x ↦ u x t) (closure Ω) ∧ ContDiffOn ℝ 2 (fun x ↦ u x t) Ω) ∧
    (∀ x ∈ Ω, ∀ t ∈ Ioo 0 T,
      HasDerivAt (u x) (d * Δ (fun y ↦ u y t) x + f x (u x t) B) t) ∧
    (∀ t ∈ Ioo 0 T, bc (fun x ↦ u x t)) ∧
    (∀ x ∈ closure Ω, u x 0 = u₀ x ∧ ContinuousWithinAt (u x) (Ici 0) 0)

/-- Unapplied definitional equality for `IsNonlinearRDSol`. -/
theorem isNonlinearRDSol_def : IsNonlinearRDSol Ω T bc f d B u₀ u =
    (ContinuousOn (Function.uncurry u) (closure Ω ×ˢ Ico 0 T) ∧
      (∀ t ∈ Ioo 0 T,
        ContinuousOn (fun x ↦ u x t) (closure Ω) ∧ ContDiffOn ℝ 2 (fun x ↦ u x t) Ω) ∧
      (∀ x ∈ Ω, ∀ t ∈ Ioo 0 T,
        HasDerivAt (u x) (d * Δ (fun y ↦ u y t) x + f x (u x t) B) t) ∧
      (∀ t ∈ Ioo 0 T, bc (fun x ↦ u x t)) ∧
      (∀ x ∈ closure Ω, u x 0 = u₀ x ∧ ContinuousWithinAt (u x) (Ici 0) 0)) := by rfl

@[simp, grind =] theorem isNonlinearRDSol_iff : IsNonlinearRDSol Ω T bc f d B u₀ u ↔
    ContinuousOn (Function.uncurry u) (closure Ω ×ˢ Ico 0 T) ∧
      (∀ t ∈ Ioo 0 T,
        ContinuousOn (fun x ↦ u x t) (closure Ω) ∧ ContDiffOn ℝ 2 (fun x ↦ u x t) Ω) ∧
      (∀ x ∈ Ω, ∀ t ∈ Ioo 0 T,
        HasDerivAt (u x) (d * Δ (fun y ↦ u y t) x + f x (u x t) B) t) ∧
      (∀ t ∈ Ioo 0 T, bc (fun x ↦ u x t)) ∧
      (∀ x ∈ closure Ω, u x 0 = u₀ x ∧ ContinuousWithinAt (u x) (Ici 0) 0) := by
  exact Iff.rfl

/-- Auxiliary nonlinear elliptic solution predicate $-d \Delta \psi = f(x, \psi; B)$ on $\Omega$
with $\psi \in C^2(\Omega) \cap C(\overline{\Omega})$ satisfying `bc`. -/
def IsAuxNonlinearEllipticSol : Prop :=
  ContinuousOn ψ (closure Ω) ∧ ContDiffOn ℝ 2 ψ Ω ∧ bc ψ ∧
    ∀ x ∈ Ω, -d * Δ ψ x = f x (ψ x) B

/-- Unapplied definitional equality for `IsAuxNonlinearEllipticSol`. -/
theorem isAuxNonlinearEllipticSol_def : IsAuxNonlinearEllipticSol Ω bc f d B ψ =
    (ContinuousOn ψ (closure Ω) ∧ ContDiffOn ℝ 2 ψ Ω ∧ bc ψ ∧
      ∀ x ∈ Ω, -d * Δ ψ x = f x (ψ x) B) := by rfl

@[simp, grind =] theorem isAuxNonlinearEllipticSol_iff : IsAuxNonlinearEllipticSol Ω bc f d B ψ ↔
    ContinuousOn ψ (closure Ω) ∧ ContDiffOn ℝ 2 ψ Ω ∧ bc ψ ∧
      ∀ x ∈ Ω, -d * Δ ψ x = f x (ψ x) B := by exact Iff.rfl

/-- Admissible spatial profiles $g : \Omega \to \mathbb{R}$ solving the auxiliary elliptic PDE. -/
def auxNonlinearSolProfiles : Set (Ω → ℝ) :=
  {g | ∃ ψ ∈ adm, IsAuxNonlinearEllipticSol Ω bc f d B ψ ∧ ∀ x : Ω, g x = ψ x.1}

/-- Uniqueness set $\mathcal{R}$: $d \ge 0$ with subsingleton admissible elliptic profiles. -/
def nonlinearUniqueSet : Set (ℝ × P_B) :=
  {p | 0 ≤ p.1 ∧ (auxNonlinearSolProfiles Ω bc adm f p.1 p.2).Subsingleton}

/-- Discrete-spectrum set $\mathcal{A}_{\mathrm{I}}$: $d \ge 0$, outside $\mathcal{R}$,
discrete pointwise. -/
def nonlinearDiscreteSet : Set (ℝ × P_B) := {p | 0 ≤ p.1 ∧ p ∉ nonlinearUniqueSet Ω bc adm f ∧
  DiscreteTopology (auxNonlinearSolProfiles Ω bc adm f p.1 p.2)}

/-- Continuous-spectrum set $\mathcal{A}_{\mathrm{NI}}$: $[0,\infty)\times P_B \setminus
(\mathcal{R} \cup \mathcal{A}_{\mathrm{I}})$. -/
def nonlinearContinuousSet : Set (ℝ × P_B) :=
  {p : ℝ × P_B | 0 ≤ p.1} \ (nonlinearUniqueSet Ω bc adm f ∪ nonlinearDiscreteSet Ω bc adm f)

/-- Disjointness and union partition for $\mathcal{R}$, $\mathcal{A}_{\mathrm{I}}$, and
$\mathcal{A}_{\mathrm{NI}}$. -/
theorem nonlinearPartition_properties : Disjoint (nonlinearUniqueSet Ω bc adm f)
    (nonlinearDiscreteSet Ω bc adm f) ∧ Disjoint (nonlinearUniqueSet Ω bc adm f)
    (nonlinearContinuousSet Ω bc adm f) ∧ Disjoint (nonlinearDiscreteSet Ω bc adm f)
    (nonlinearContinuousSet Ω bc adm f) ∧ nonlinearUniqueSet Ω bc adm f ∪
    nonlinearDiscreteSet Ω bc adm f ∪ nonlinearContinuousSet Ω bc adm f =
      {p : ℝ × P_B | 0 ≤ p.1} :=
  ⟨disjoint_left.mpr fun _ _ hq ↦ hq.2.1 ‹_›, disjoint_left.mpr fun _ hp hq ↦ hq.2 (Or.inl hp),
    disjoint_left.mpr fun _ hp hq ↦ hq.2 (Or.inr hp),
    union_sdiff_cancel fun _ hp ↦ hp.elim (·.1) (·.1)⟩
end

section
variable {n : ℕ} {P_B : Type*} {Ω : Set (EuclideanSpace ℝ (Fin n))}
  {bc : (EuclideanSpace ℝ (Fin n) → ℝ) → Prop} {adm : Set (EuclideanSpace ℝ (Fin n) → ℝ)}
  {f : EuclideanSpace ℝ (Fin n) → ℝ → P_B → ℝ}

@[simp, grind =] theorem mem_auxNonlinearSolProfiles_iff {d : ℝ} {B : P_B} {g : Ω → ℝ} :
    g ∈ auxNonlinearSolProfiles Ω bc adm f d B ↔
      ∃ ψ ∈ adm, IsAuxNonlinearEllipticSol Ω bc f d B ψ ∧ ∀ x : Ω, g x = ψ x.1 := by
  exact Iff.rfl

@[simp, grind =] theorem mem_nonlinearUniqueSet_iff {p : ℝ × P_B} :
    p ∈ nonlinearUniqueSet Ω bc adm f ↔
      0 ≤ p.1 ∧ (auxNonlinearSolProfiles Ω bc adm f p.1 p.2).Subsingleton := by exact Iff.rfl

@[simp, grind =] theorem mem_nonlinearDiscreteSet_iff {p : ℝ × P_B} :
    p ∈ nonlinearDiscreteSet Ω bc adm f ↔ 0 ≤ p.1 ∧ p ∉ nonlinearUniqueSet Ω bc adm f ∧
      DiscreteTopology (auxNonlinearSolProfiles Ω bc adm f p.1 p.2) := by exact Iff.rfl

@[simp, grind =] theorem mem_nonlinearContinuousSet_iff {p : ℝ × P_B} :
    p ∈ nonlinearContinuousSet Ω bc adm f ↔ 0 ≤ p.1 ∧ p ∉ nonlinearUniqueSet Ω bc adm f ∧
      p ∉ nonlinearDiscreteSet Ω bc adm f := by simp [nonlinearContinuousSet]

/-- PDE subtraction lemma: shared `IsNonlinearRDSol` slices solve `IsAuxNonlinearEllipticSol`. -/
theorem auxNonlinearEllipticSol_slice_of_common_sol [AddCommGroup P_B] {T : ℝ}
    (hlin : IsLinearInParam (fun B x u ↦ f x u B)) {d₁ d₂ : ℝ} {B₁ B₂ : P_B}
    {u₀ : EuclideanSpace ℝ (Fin n) → ℝ} {u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (h₁ : IsNonlinearRDSol Ω T bc f d₁ B₁ u₀ u) (h₂ : IsNonlinearRDSol Ω T bc f d₂ B₂ u₀ u)
    {t : ℝ} (ht : t ∈ Ioo 0 T) :
    IsAuxNonlinearEllipticSol Ω bc f (d₁ - d₂) (B₁ - B₂) (fun x ↦ u x t) := by
  rw [isNonlinearRDSol_iff] at h₁ h₂; rw [isLinearInParam_iff] at hlin
  refine ⟨(h₁.2.1 t ht).1, (h₁.2.1 t ht).2, h₁.2.2.2.1 t ht, fun x hx ↦ ?_⟩
  have hderiv_eq := (h₁.2.2.1 x hx t ht).unique (h₂.2.2.1 x hx t ht)
  have hf_add := hlin.2 (B₁ - B₂) B₂ x (u x t); rw [sub_add_cancel] at hf_add; linarith

private lemma nonlinear_slice_const_of_common_sol [AddCommGroup P_B] {T : ℝ}
    (hlin : IsLinearInParam (fun B x u ↦ f x u B)) {d₁ d₂ : ℝ} {B₁ B₂ : P_B}
    {u₀ : EuclideanSpace ℝ (Fin n) → ℝ} {u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (h₁ : IsNonlinearRDSol Ω T bc f d₁ B₁ u₀ u) (h₂ : IsNonlinearRDSol Ω T bc f d₂ B₂ u₀ u)
    (hadm : ∀ t ∈ Ioo 0 T, (fun x ↦ u x t) ∈ adm)
    (hmem : (d₁ - d₂, B₁ - B₂) ∈ nonlinearUniqueSet Ω bc adm f ∪ nonlinearDiscreteSet Ω bc adm f) :
    ∀ x ∈ Ω, ∀ t₁ ∈ Ioo 0 T, ∀ t₂ ∈ Ioo 0 T, u x t₁ = u x t₂ := by
  have _hdisc : DiscreteTopology (auxNonlinearSolProfiles Ω bc adm f (d₁ - d₂) (B₁ - B₂)) :=
    hmem.elim (fun hR ↦ discreteTopology_iff_isOpen_singleton.mpr fun a ↦ by
      convert isOpen_univ; exact eq_univ_of_forall fun b ↦ Subtype.ext (hR.2 b.2 a.2)) (·.2.2)
  let γ : Ioo (0 : ℝ) T → auxNonlinearSolProfiles Ω bc adm f (d₁ - d₂) (B₁ - B₂) := fun t ↦
    ⟨fun x ↦ u x.1 t.1, _, hadm t.1 t.2,
      auxNonlinearEllipticSol_slice_of_common_sol hlin h₁ h₂ t.2, fun _ ↦ rfl⟩
  have hγ_cont : Continuous γ := Continuous.subtype_mk (continuous_pi fun x ↦
    continuousOn_iff_continuous_domRestrict.mp fun t ht ↦
      ((isNonlinearRDSol_iff ..).mp h₁).2.2.1 x.1 x.2 t ht |>.continuousAt.continuousWithinAt) _
  have _hpre : PreconnectedSpace (Ioo (0 : ℝ) T) :=
    isPreconnected_iff_preconnectedSpace.mp isPreconnected_Ioo
  exact fun x hx t₁ ht₁ t₂ ht₂ ↦ congrFun (congrArg Subtype.val
    (hγ_cont.isConst_of_preconnectedSpace ⟨t₁, ht₁⟩ ⟨t₂, ht₂⟩)) ⟨x, hx⟩

private lemma nonlinear_deriv_zero_of_const_Ioo {u : ℝ → ℝ} {T t₀ : ℝ} (ht₀ : t₀ ∈ Ioo 0 T)
    (hconst : ∀ t ∈ Ioo 0 T, u t = u t₀) : deriv u t₀ = 0 :=
  ((hasDerivAt_const t₀ (u t₀)).congr_of_eventuallyEq
    (eventually_of_mem (isOpen_Ioo.mem_nhds ht₀) hconst)).deriv

/-- Unconditional identifiability of nonlinear scalar reaction--diffusion models on
$\mathcal{R} \cup \mathcal{A}_{\mathrm{I}}$ when $u_t \not\equiv 0$. -/
theorem thm_nonlinear_scalar [AddCommGroup P_B] {T : ℝ}
    (hlin : IsLinearInParam (fun B x u ↦ f x u B)) {d₁ d₂ : ℝ} {B₁ B₂ : P_B}
    {u₀ : EuclideanSpace ℝ (Fin n) → ℝ} {u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (h₁ : IsNonlinearRDSol Ω T bc f d₁ B₁ u₀ u) (h₂ : IsNonlinearRDSol Ω T bc f d₂ B₂ u₀ u)
    (hadm : ∀ t ∈ Ioo 0 T, (fun x ↦ u x t) ∈ adm)
    (hut : ∃ x₀ ∈ Ω, ∃ t₀ ∈ Ioo 0 T, deriv (u x₀) t₀ ≠ 0)
    (hmem : (d₂ ≤ d₁ ∧ (d₁ - d₂, B₁ - B₂) ∈
        nonlinearUniqueSet Ω bc adm f ∪ nonlinearDiscreteSet Ω bc adm f) ∨ (d₁ ≤ d₂ ∧
        (d₂ - d₁, B₂ - B₁) ∈ nonlinearUniqueSet Ω bc adm f ∪ nonlinearDiscreteSet Ω bc adm f)) :
    False := by
  obtain ⟨x₀, hx₀, t₀, ht₀, hne⟩ := hut; rcases hmem with ⟨_, hsub⟩ | ⟨_, hsub⟩
  · exact hne (nonlinear_deriv_zero_of_const_Ioo ht₀ fun t ht ↦
      nonlinear_slice_const_of_common_sol hlin h₁ h₂ hadm hsub x₀ hx₀ t ht t₀ ht₀)
  · exact hne (nonlinear_deriv_zero_of_const_Ioo ht₀ fun t ht ↦
      nonlinear_slice_const_of_common_sol hlin h₂ h₁ hadm hsub x₀ hx₀ t ht t₀ ht₀)

/-- For any parameter-linear reaction over `[AddCommGroup P_B]`, any admissible non-stationary
classical solution forces $(0, 0) \in \mathcal{A}_{\mathrm{NI}}$, because $f(x, z; 0) = 0$ puts
every spatial slice in `auxNonlinearSolProfiles Ω bc adm f 0 0`. -/
theorem zero_mem_nonlinearContinuousSet_of_nonstationary [AddCommGroup P_B] {T : ℝ}
    (hlin : IsLinearInParam (fun B x u ↦ f x u B)) {d : ℝ} {B : P_B}
    {u₀ : EuclideanSpace ℝ (Fin n) → ℝ} {u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hu : IsNonlinearRDSol Ω T bc f d B u₀ u)
    (hadm : ∀ t ∈ Ioo 0 T, (fun x ↦ u x t) ∈ adm)
    (hut : ∃ x₀ ∈ Ω, ∃ t₀ ∈ Ioo 0 T, deriv (u x₀) t₀ ≠ 0) :
    (0, (0 : P_B)) ∈ nonlinearContinuousSet Ω bc adm f := by
  have hf0 : ∀ x z, f x z (0 : P_B) = 0 := fun x z ↦ by
    have hadd := ((isLinearInParam_iff _).mp hlin).2 0 0 x z
    rw [add_zero] at hadd
    linarith
  have hmem_slice : ∀ t ∈ Ioo 0 T,
      IsAuxNonlinearEllipticSol Ω bc f 0 (0 : P_B) (fun x ↦ u x t) := fun t ht ↦ by
    have hu' := (isNonlinearRDSol_iff ..).mp hu
    exact ⟨(hu'.2.1 t ht).1, (hu'.2.1 t ht).2, hu'.2.2.2.1 t ht,
      fun x _ ↦ by simp [hf0]⟩
  obtain ⟨x₀, hx₀, t₀, ht₀, hne⟩ := hut
  by_contra hnot
  have hcov :
      (0, (0 : P_B)) ∈ nonlinearUniqueSet Ω bc adm f ∪ nonlinearDiscreteSet Ω bc adm f := by
    have hpart := (nonlinearPartition_properties Ω bc adm f).2.2.2.superset
      (Set.mem_ofPred_eq.mpr (le_rfl : (0 : ℝ) ≤ 0) :
        (0, (0 : P_B)) ∈ {p : ℝ × P_B | 0 ≤ p.1})
    exact hpart.elim id fun h ↦ False.elim (hnot h)
  have _hdisc : DiscreteTopology (auxNonlinearSolProfiles Ω bc adm f 0 (0 : P_B)) :=
    hcov.elim (fun hR ↦ discreteTopology_iff_isOpen_singleton.mpr fun a ↦ by
      convert isOpen_univ; exact eq_univ_of_forall fun b ↦ Subtype.ext (hR.2 b.2 a.2)) (·.2.2)
  let γ : Ioo (0 : ℝ) T → auxNonlinearSolProfiles Ω bc adm f 0 (0 : P_B) := fun t ↦
    ⟨fun x ↦ u x.1 t.1, _, hadm t.1 t.2, hmem_slice t.1 t.2, fun _ ↦ rfl⟩
  have hγ_cont : Continuous γ := Continuous.subtype_mk (continuous_pi fun x ↦
    continuousOn_iff_continuous_domRestrict.mp fun t ht ↦
      ((isNonlinearRDSol_iff ..).mp hu).2.2.1 x.1 x.2 t ht |>.continuousAt.continuousWithinAt) _
  have _hpre : PreconnectedSpace (Ioo (0 : ℝ) T) :=
    isPreconnected_iff_preconnectedSpace.mp isPreconnected_Ioo
  exact hne (nonlinear_deriv_zero_of_const_Ioo ht₀ fun t ht ↦
    congrFun (congrArg Subtype.val (hγ_cont.isConst_of_preconnectedSpace ⟨t, ht⟩ ⟨t₀, ht₀⟩))
      ⟨x₀, hx₀⟩)

/-- Global unconditional identifiability corollary when $\mathcal{A}_{\mathrm{NI}} \subseteq
\{(0, 0)\}$ (note `(0, 0) ∈ nonlinearContinuousSet` for every non-stationary admissible solution
by `zero_mem_nonlinearContinuousSet_of_nonstationary`). -/
theorem thm_nonlinear_scalar_global_of_continuous_empty [AddCommGroup P_B] {T : ℝ}
    (hlin : IsLinearInParam (fun B x u ↦ f x u B))
    (hempty : nonlinearContinuousSet Ω bc adm f ⊆ {(0, (0 : P_B))})
    {d₁ d₂ : ℝ} {B₁ B₂ : P_B} (hne : (d₁, B₁) ≠ (d₂, B₂))
    {u₀ : EuclideanSpace ℝ (Fin n) → ℝ} {u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (h₁ : IsNonlinearRDSol Ω T bc f d₁ B₁ u₀ u) (h₂ : IsNonlinearRDSol Ω T bc f d₂ B₂ u₀ u)
    (hadm : ∀ t ∈ Ioo 0 T, (fun x ↦ u x t) ∈ adm)
    (hut : ∃ x₀ ∈ Ω, ∃ t₀ ∈ Ioo 0 T, deriv (u x₀) t₀ ≠ 0) : False := by
  have hcov (p : ℝ × P_B) (hp : 0 ≤ p.1) (hp0 : p ≠ (0, (0 : P_B))) :
      p ∈ nonlinearUniqueSet Ω bc adm f ∪ nonlinearDiscreteSet Ω bc adm f := by
    have hpart := (nonlinearPartition_properties Ω bc adm f).2.2.2.superset hp
    exact hpart.elim id fun hc ↦ False.elim (hp0 (Set.mem_singleton_iff.mp (hempty hc)))
  have hdiff₁ : (d₁ - d₂, B₁ - B₂) ≠ (0, (0 : P_B)) := fun h ↦ hne (Prod.ext
    (sub_eq_zero.mp (congrArg Prod.fst h)) (sub_eq_zero.mp (congrArg Prod.snd h)))
  have hdiff₂ : (d₂ - d₁, B₂ - B₁) ≠ (0, (0 : P_B)) := fun h ↦ hdiff₁ (Prod.ext
    (neg_eq_zero.mp (by rw [neg_sub]; exact congrArg Prod.fst h))
    (neg_eq_zero.mp (by rw [neg_sub]; exact congrArg Prod.snd h)))
  rcases le_total d₂ d₁ with hle | hle
  · exact thm_nonlinear_scalar hlin h₁ h₂ hadm hut
      (Or.inl ⟨hle, hcov _ (sub_nonneg.mpr hle) hdiff₁⟩)
  · exact thm_nonlinear_scalar hlin h₁ h₂ hadm hut
      (Or.inr ⟨hle, hcov _ (sub_nonneg.mpr hle) hdiff₂⟩)

/-- Initial-condition avoidance on $\mathcal{R} \cup \mathcal{A}_{\mathrm{I}}$: if $u_0$ avoids
all `adm`-admissible auxiliary elliptic solutions on $\Omega$, no shared solution exists. -/
theorem remark_nonlinear_initial_ne_aux_sol [AddCommGroup P_B] {T : ℝ} (hT : 0 < T)
    (hlin : IsLinearInParam (fun B x u ↦ f x u B)) {d₁ d₂ : ℝ} {B₁ B₂ : P_B}
    {u₀ : EuclideanSpace ℝ (Fin n) → ℝ} {u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (h₁ : IsNonlinearRDSol Ω T bc f d₁ B₁ u₀ u) (h₂ : IsNonlinearRDSol Ω T bc f d₂ B₂ u₀ u)
    (hadm : ∀ t ∈ Ioo 0 T, (fun x ↦ u x t) ∈ adm)
    (hmem : (d₁ - d₂, B₁ - B₂) ∈ nonlinearUniqueSet Ω bc adm f ∪ nonlinearDiscreteSet Ω bc adm f)
    (hu₀ : ∀ ψ ∈ adm, IsAuxNonlinearEllipticSol Ω bc f (d₁ - d₂) (B₁ - B₂) ψ →
      ∃ x ∈ Ω, u₀ x ≠ ψ x) : False := by
  have hconst := nonlinear_slice_const_of_common_sol hlin h₁ h₂ hadm hmem
  have ht₁ : T / 2 ∈ Ioo (0 : ℝ) T := ⟨half_pos hT, half_lt_self hT⟩
  obtain ⟨x, hx, hne⟩ := hu₀ (fun y ↦ u y (T / 2)) (hadm (T / 2) ht₁)
    (auxNonlinearEllipticSol_slice_of_common_sol hlin h₁ h₂ ht₁)
  obtain ⟨hu0, hcont⟩ := ((isNonlinearRDSol_iff ..).mp h₁).2.2.2.2 x (subset_closure hx)
  have _hneBot : NeBot (nhdsWithin (0 : ℝ) (Ioi 0)) := nhdsGT_neBot_of_exists_gt ⟨T, hT⟩
  exact hne (tendsto_nhds_unique
    (hu0 ▸ hcont.tendsto.mono_left (nhdsWithin_mono 0 Ioi_subset_Ici_self))
    (tendsto_const_nhds.congr' <| eventually_of_mem
      (inter_mem_nhdsWithin _ (isOpen_Iio.mem_nhds hT)) fun t ht ↦ (hconst x hx t ht _ ht₁).symm))
end

/-! ### Section 2: Logistic Reactions and Gauss--Green Logistic Identifiability -/

/-- Constant-coefficient logistic reaction $f(u; (a, b)) = a u - b u^2$. -/
def logisticReaction (B : ℝ × ℝ) (u : ℝ) : ℝ := B.1 * u - B.2 * u ^ 2

@[simp, grind =] theorem logisticReaction_apply (B : ℝ × ℝ) (u : ℝ) :
    logisticReaction B u = B.1 * u - B.2 * u ^ 2 := by rfl

/-- Parameter linearity of `logisticReaction`. -/
theorem isLinearInParam_logisticReaction {X_sp : Type*} :
    IsLinearInParam (fun (B : ℝ × ℝ) (_ : X_sp) (u : ℝ) ↦ logisticReaction B u) :=
  isLinearInParam_logistic X_sp

/-- Spatially heterogeneous logistic reaction $f(x, u; (m, b)) = m(x) u - b u^2$. -/
def heteroLogisticReaction {n : ℕ} (B : (EuclideanSpace ℝ (Fin n) → ℝ) × ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (u : ℝ) : ℝ := B.1 x * u - B.2 * u ^ 2

@[simp, grind =] theorem heteroLogisticReaction_apply {n : ℕ}
    (B : (EuclideanSpace ℝ (Fin n) → ℝ) × ℝ) (x : EuclideanSpace ℝ (Fin n)) (u : ℝ) :
    heteroLogisticReaction B x u = B.1 x * u - B.2 * u ^ 2 := by rfl

/-- Parameter linearity of `heteroLogisticReaction`. -/
theorem isLinearInParam_heteroLogisticReaction (n : ℕ) :
    IsLinearInParam (fun (B : (EuclideanSpace ℝ (Fin n) → ℝ) × ℝ)
      (x : EuclideanSpace ℝ (Fin n)) (u : ℝ) ↦ heteroLogisticReaction B x u) :=
  (isLinearInParam_iff _).mpr ⟨fun _ _ ↦ by simp, fun _ _ _ _ ↦ by
    simp only [heteroLogisticReaction_apply, Prod.fst_add, Prod.snd_add, Pi.add_apply]; ring⟩

/-- Zero-diffusion-difference ($d_1 = d_2$) identifiability for logistic reaction--diffusion:
$b_1 \neq b_2$ or ($b_1 = b_2$ with either everywhere-distinct $m_1 \neq m_2$ or nonvanishing $u$
at one distinguishing point $m_1(x) \neq m_2(x)$) separates any non-stationary common trajectory. -/
theorem logistic_identifiable_zero_diff {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))} {T : ℝ}
    {bc : (EuclideanSpace ℝ (Fin n) → ℝ) → Prop} {d₁ : ℝ}
    {B₁ B₂ : (EuclideanSpace ℝ (Fin n) → ℝ) × ℝ} {u₀ : EuclideanSpace ℝ (Fin n) → ℝ}
    {u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (h₁ : IsNonlinearRDSol Ω T bc (fun x z B ↦ heteroLogisticReaction B x z) d₁ B₁ u₀ u)
    (h₂ : IsNonlinearRDSol Ω T bc (fun x z B ↦ heteroLogisticReaction B x z) d₁ B₂ u₀ u)
    (hut : ∃ x₀ ∈ Ω, ∃ t₀ ∈ Ioo 0 T, deriv (u x₀) t₀ ≠ 0)
    (hpar : B₁.2 ≠ B₂.2 ∨ (B₁.2 = B₂.2 ∧
      ((∀ x ∈ Ω, B₁.1 x ≠ B₂.1 x) ∨ ∃ x ∈ Ω, B₁.1 x ≠ B₂.1 x ∧ ∀ t ∈ Ioo 0 T, u x t ≠ 0))) :
    False := by
  obtain ⟨x₀, hx₀, t₀, ht₀, hne⟩ := hut
  have haux (x) (hx : x ∈ Ω) (t) (ht : t ∈ Ioo 0 T) :
      (B₁.1 x - B₂.1 x) * u x t - (B₁.2 - B₂.2) * (u x t) ^ 2 = 0 := by
    have hx' := ((isAuxNonlinearEllipticSol_iff ..).mp (auxNonlinearEllipticSol_slice_of_common_sol
      (isLinearInParam_heteroLogisticReaction n) h₁ h₂ ht)).2.2.2 x hx
    simpa [heteroLogisticReaction_apply] using hx'.symm
  have hcont : ContinuousOn (u x₀) (Ioo 0 T) := fun t ht ↦
    ((isNonlinearRDSol_iff ..).mp h₁).2.2.1 x₀ hx₀ t ht |>.continuousAt.continuousWithinAt
  rcases hpar with hb_ne | ⟨hb_eq, hm_every | ⟨x₁, hx₁, hm_ne, hu_ne⟩⟩
  · refine hne (nonlinear_deriv_zero_of_const_Ioo ht₀ fun t ht ↦ ?_)
    have hvals (s) (hs : s ∈ Ioo 0 T) :
        u x₀ s = 0 ∨ u x₀ s = (B₁.1 x₀ - B₂.1 x₀) / (B₁.2 - B₂.2) :=
      (mul_eq_zero.mp (by linarith [haux x₀ hx₀ s hs] :
        u x₀ s * ((B₁.1 x₀ - B₂.1 x₀) - (B₁.2 - B₂.2) * u x₀ s) = 0)).imp id fun hl ↦
        (eq_div_iff (sub_ne_zero.mpr hb_ne)).mpr (by linarith)
    have hnot {a b : ℝ} (ha : a ∈ Ioo 0 T) (hb : b ∈ Ioo 0 T) (hlt : u x₀ a < u x₀ b) : False := by
      have ⟨s, hs, _⟩ : ∃ s ∈ Ioo 0 T, u x₀ s = (u x₀ a + u x₀ b) / 2 := by
        rcases le_total a b with hab | hba
        · exact (intermediate_value_Icc hab (hcont.mono fun _ hx ↦ ⟨ha.1.trans_le hx.1,
            hx.2.trans_lt hb.2⟩) ⟨by linarith, by linarith⟩).imp
            fun _ hx ↦ ⟨⟨ha.1.trans_le hx.1.1, hx.1.2.trans_lt hb.2⟩, hx.2⟩
        · exact (intermediate_value_Icc' hba (hcont.mono fun _ hx ↦ ⟨hb.1.trans_le hx.1,
            hx.2.trans_lt ha.2⟩) ⟨by linarith, by linarith⟩).imp
            fun _ hx ↦ ⟨⟨hb.1.trans_le hx.1.1, hx.1.2.trans_lt ha.2⟩, hx.2⟩
      rcases hvals a ha with _ | _ <;> rcases hvals b hb with _ | _ <;>
        rcases hvals s hs with _ | _ <;> linarith
    by_contra hne_v; rcases lt_or_gt_of_ne hne_v with h | h
    · exact hnot ht ht₀ h
    · exact hnot ht₀ ht h
  · refine hne (nonlinear_deriv_zero_of_const_Ioo ht₀ fun t ht ↦ ?_)
    have h0 (s) (hs : s ∈ Ioo 0 T) : u x₀ s = 0 :=
      (mul_eq_zero.mp (by have := haux x₀ hx₀ s hs; rwa [hb_eq, sub_self, zero_mul, sub_zero] at
        this)).resolve_left (sub_ne_zero.mpr (hm_every x₀ hx₀))
    exact (h0 t ht).trans (h0 t₀ ht₀).symm
  · have h0 := haux x₁ hx₁ t₀ ht₀
    rw [hb_eq, sub_self, zero_mul, sub_zero] at h0
    exact (mul_ne_zero (sub_ne_zero.mpr hm_ne) (hu_ne t₀ ht₀)) h0

/-- Admissible $C^2(\overline{\Omega})$ profiles (twice continuously differentiable on an open
neighborhood of $\overline{\Omega}$) nonnegative on $\overline{\Omega}$ and positive in $\Omega$.
-/
def logisticPosGaussGreenAdm {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n))) :
    Set (EuclideanSpace ℝ (Fin n) → ℝ) :=
  {ψ | (∀ x ∈ closure Ω, ContDiffAt ℝ 2 ψ x) ∧ (∀ x ∈ closure Ω, 0 ≤ ψ x) ∧ ∀ x ∈ Ω, 0 < ψ x}

/-- Unapplied definitional equality for `logisticPosGaussGreenAdm`. -/
theorem logisticPosGaussGreenAdm_def {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n))) :
    logisticPosGaussGreenAdm Ω =
      {ψ | (∀ x ∈ closure Ω, ContDiffAt ℝ 2 ψ x) ∧ (∀ x ∈ closure Ω, 0 ≤ ψ x) ∧
        ∀ x ∈ Ω, 0 < ψ x} := by rfl

@[simp, grind =]
theorem mem_logisticPosGaussGreenAdm_iff {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {ψ : EuclideanSpace ℝ (Fin n) → ℝ} :
    ψ ∈ logisticPosGaussGreenAdm Ω ↔
      (∀ x ∈ closure Ω, ContDiffAt ℝ 2 ψ x) ∧ (∀ x ∈ closure Ω, 0 ≤ ψ x) ∧
        ∀ x ∈ Ω, 0 < ψ x := by
  exact Iff.rfl

/-- Admissible $C^2(\overline{\Omega})$ profiles (twice continuously differentiable on an open
neighborhood of $\overline{\Omega}$) nonpositive on $\overline{\Omega}$ and negative in $\Omega$.
-/
def logisticNegGaussGreenAdm {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n))) :
    Set (EuclideanSpace ℝ (Fin n) → ℝ) :=
  {ψ | (∀ x ∈ closure Ω, ContDiffAt ℝ 2 ψ x) ∧ (∀ x ∈ closure Ω, ψ x ≤ 0) ∧ ∀ x ∈ Ω, ψ x < 0}

/-- Unapplied definitional equality for `logisticNegGaussGreenAdm`. -/
theorem logisticNegGaussGreenAdm_def {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n))) :
    logisticNegGaussGreenAdm Ω =
      {ψ | (∀ x ∈ closure Ω, ContDiffAt ℝ 2 ψ x) ∧ (∀ x ∈ closure Ω, ψ x ≤ 0) ∧
        ∀ x ∈ Ω, ψ x < 0} := by rfl

@[simp, grind =]
theorem mem_logisticNegGaussGreenAdm_iff {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {ψ : EuclideanSpace ℝ (Fin n) → ℝ} :
    ψ ∈ logisticNegGaussGreenAdm Ω ↔
      (∀ x ∈ closure Ω, ContDiffAt ℝ 2 ψ x) ∧ (∀ x ∈ closure Ω, ψ x ≤ 0) ∧
        ∀ x ∈ Ω, ψ x < 0 := by
  exact Iff.rfl

private lemma contDiff_cutoff_of_contDiffAt_closure {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ_bdd : Bornology.IsBounded Ω)
    {ψ : EuclideanSpace ℝ (Fin n) → ℝ} (hψ : ∀ x ∈ closure Ω, ContDiffAt ℝ 2 ψ x) :
    ∃ φ : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ 2 φ ∧ ∀ x ∈ closure Ω, φ =ᶠ[𝓝 x] ψ := by
  let U : Set (EuclideanSpace ℝ (Fin n)) := interior {x | ContDiffAt ℝ 2 ψ x}
  have hU_open : IsOpen U := isOpen_interior
  have hclU : closure Ω ⊆ U := fun x hx ↦ mem_interior_iff_mem_nhds.mpr
    ((hψ x hx).eventually (by decide))
  obtain ⟨χ, hχ_cd, -, hχ_one, -, hχ_tsupp⟩ :=
    hΩ_bdd.isCompact_closure.exists_contDiff_cutoff_eventuallyEq_one hU_open hclU
  refine ⟨fun x ↦ χ x * ψ x, contDiff_iff_contDiffAt.mpr fun x ↦ ?_, fun x hx ↦ ?_⟩
  · by_cases hx_s : x ∈ tsupport χ
    · exact ((hχ_cd.of_le (by simp)).contDiffAt).mul (interior_subset (hχ_tsupp hx_s))
    · have hχ0 : χ =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp hx_s
      exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
        (by filter_upwards [hχ0] with y hy; simp [hy])
  · filter_upwards [hχ_one x hx] with y hy; simp [hy]

/-- On a bounded open $C^1$ Gauss--Green domain $D$, $(d, m, b)$ ($d, b > 0$,
$m \in C(\overline{\Omega})$) lies in `nonlinearUniqueSet` under Dirichlet, Neumann, and Robin
($\sigma > 0$) BCs, and any two distinct-diffusivity trajectories with matching parameter ordering
$(d_2 < d_1 \land b_2 < b_1)$ or $(d_1 < d_2 \land b_1 < b_2)$ are distinguishable. -/
theorem hetero_logistic_gaussGreen_identifiable {n : ℕ} {D : GaussGreenBundle n}
    (hΩ_open : IsOpen D.interiorSet) (hΩ_bdd : Bornology.IsBounded D.interiorSet)
    (hD : IsGaussGreenBoundaryDomain D.interiorSet D) {σ : ℝ} (hσ : 0 < σ) :
    let Ω := D.interiorSet; let adm := logisticPosGaussGreenAdm Ω
    let f := fun x z B ↦ heteroLogisticReaction B x z
    (∀ d b : ℝ, ∀ m : EuclideanSpace ℝ (Fin n) → ℝ, 0 < d → 0 < b → ContinuousOn m (closure Ω) →
      (d, (m, b)) ∈ nonlinearUniqueSet Ω (dirichletBC D.boundarySet) adm f ∧
      (d, (m, b)) ∈ nonlinearUniqueSet Ω (neumannBC D.boundarySet D.outwardNormal) adm f ∧
      (d, (m, b)) ∈ nonlinearUniqueSet Ω (robinBC D.boundarySet D.outwardNormal σ) adm f) ∧
    (∀ bc ∈ ({dirichletBC D.boundarySet, neumannBC D.boundarySet D.outwardNormal,
        robinBC D.boundarySet D.outwardNormal σ} : Set ((EuclideanSpace ℝ (Fin n) → ℝ) → Prop)),
      ∀ {T d₁ d₂ : ℝ} {B₁ B₂ : (EuclideanSpace ℝ (Fin n) → ℝ) × ℝ}
        {u₀ : EuclideanSpace ℝ (Fin n) → ℝ} {u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ},
      ((d₂ < d₁ ∧ B₂.2 < B₁.2) ∨ (d₁ < d₂ ∧ B₁.2 < B₂.2)) →
      ContinuousOn (B₁.1 - B₂.1) (closure Ω) →
      IsNonlinearRDSol Ω T bc f d₁ B₁ u₀ u → IsNonlinearRDSol Ω T bc f d₂ B₂ u₀ u →
      (∀ t ∈ Ioo 0 T, (fun x ↦ u x t) ∈ adm) →
      (∃ x₀ ∈ Ω, ∃ t₀ ∈ Ioo 0 T, deriv (u x₀) t₀ ≠ 0) → False) := by
  dsimp only; set Ω := D.interiorSet; set adm := logisticPosGaussGreenAdm Ω
  set f : EuclideanSpace ℝ (Fin n) → ℝ → (EuclideanSpace ℝ (Fin n) → ℝ) × ℝ → ℝ :=
    fun x z B ↦ heteroLogisticReaction B x z
  have hBnd : D.boundarySet = frontier Ω := (isGaussGreenBoundaryDomain_iff.mp hD).2.1
  have hmem (d b : ℝ) (m : EuclideanSpace ℝ (Fin n) → ℝ) (hd : 0 < d) (hb : 0 < b)
      (hm : ContinuousOn m (closure Ω)) :
      (d, (m, b)) ∈ nonlinearUniqueSet Ω (dirichletBC D.boundarySet) adm f ∧
      (d, (m, b)) ∈ nonlinearUniqueSet Ω (neumannBC D.boundarySet D.outwardNormal) adm f ∧
      (d, (m, b)) ∈ nonlinearUniqueSet Ω (robinBC D.boundarySet D.outwardNormal σ) adm f := by
    have hsub {bc : (EuclideanSpace ℝ (Fin n) → ℝ) → Prop}
        (hU : ∀ ⦃φ₁ φ₂ ψ₁ ψ₂ : EuclideanSpace ℝ (Fin n) → ℝ⦄,
          ContDiff ℝ 2 φ₁ → ContDiff ℝ 2 φ₂ →
          (∀ y ∈ closure Ω, 0 ≤ φ₁ y ∧ 0 ≤ φ₂ y) → (∀ y ∈ Ω, 0 < φ₁ y ∧ 0 < φ₂ y) →
          (∀ y ∈ Ω, -d * Δ φ₁ y = f y (φ₁ y) (m, b)) →
          (∀ y ∈ Ω, -d * Δ φ₂ y = f y (φ₂ y) (m, b)) →
          bc ψ₁ → bc ψ₂ →
          (∀ y ∈ D.boundarySet, φ₁ y = ψ₁ y ∧ ∇ φ₁ y = ∇ ψ₁ y ∧
            φ₂ y = ψ₂ y ∧ ∇ φ₂ y = ∇ ψ₂ y) →
          ∀ x ∈ Ω, φ₁ x = φ₂ x) :
        (d, (m, b)) ∈ nonlinearUniqueSet Ω bc adm f := ⟨hd.le, by
      rintro g₁ ⟨ψ₁, ⟨h₁, n₁, p₁⟩, ⟨_, _, b₁, e₁⟩, hg₁⟩
        g₂ ⟨ψ₂, ⟨h₂, n₂, p₂⟩, ⟨_, _, b₂, e₂⟩, hg₂⟩
      obtain ⟨φ₁, hφ₁_cd, hφ₁_ev⟩ := contDiff_cutoff_of_contDiffAt_closure hΩ_bdd h₁
      obtain ⟨φ₂, hφ₂_cd, hφ₂_ev⟩ := contDiff_cutoff_of_contDiffAt_closure hΩ_bdd h₂
      have heq_cl₁ : ∀ y ∈ closure Ω, φ₁ y = ψ₁ y := fun y hy ↦ (hφ₁_ev y hy).eq_of_nhds
      have heq_cl₂ : ∀ y ∈ closure Ω, φ₂ y = ψ₂ y := fun y hy ↦ (hφ₂_ev y hy).eq_of_nhds
      have hpde₁ : ∀ y ∈ Ω, -d * Δ φ₁ y = f y (φ₁ y) (m, b) := fun y hy ↦ by
        have hlap := (InnerProductSpace.laplacian_congr_nhds
          (hφ₁_ev y (subset_closure hy))).eq_of_nhds
        rw [hlap, heq_cl₁ y (subset_closure hy)]; exact e₁ y hy
      have hpde₂ : ∀ y ∈ Ω, -d * Δ φ₂ y = f y (φ₂ y) (m, b) := fun y hy ↦ by
        have hlap := (InnerProductSpace.laplacian_congr_nhds
          (hφ₂_ev y (subset_closure hy))).eq_of_nhds
        rw [hlap, heq_cl₂ y (subset_closure hy)]; exact e₂ y hy
      have hbd : ∀ y ∈ D.boundarySet, φ₁ y = ψ₁ y ∧ ∇ φ₁ y = ∇ ψ₁ y ∧
          φ₂ y = ψ₂ y ∧ ∇ φ₂ y = ∇ ψ₂ y := fun y hy ↦ by
        have hy_cl : y ∈ closure Ω := frontier_subset_closure (hBnd ▸ hy)
        exact ⟨heq_cl₁ y hy_cl, (hφ₁_ev y hy_cl).gradient_eq,
          heq_cl₂ y hy_cl, (hφ₂_ev y hy_cl).gradient_eq⟩
      ext x; rw [hg₁ x, hg₂ x]
      rw [← heq_cl₁ x.1 (subset_closure x.2), ← heq_cl₂ x.1 (subset_closure x.2)]
      exact hU hφ₁_cd hφ₂_cd
        (fun y hy ↦ ⟨(heq_cl₁ y hy).symm ▸ n₁ y hy, (heq_cl₂ y hy).symm ▸ n₂ y hy⟩)
        (fun y hy ↦ ⟨(heq_cl₁ y (subset_closure hy)).symm ▸ p₁ y hy,
          (heq_cl₂ y (subset_closure hy)).symm ▸ p₂ y hy⟩)
        hpde₁ hpde₂ b₁ b₂ hbd x.1 x.2⟩
    refine ⟨hsub fun _ _ _ _ h₁ h₂ hn hp e₁ e₂ b₁ b₂ hbd ↦
        SemilinearElliptic.unique_pos_dirichlet_logistic_elliptic hΩ_open hΩ_bdd hD hd hb hm h₁ h₂
          hn hp e₁ e₂ fun y hy ↦
            ⟨(hbd y hy).1.trans ((dirichletBC_iff _ _).mp b₁ y hy),
             (hbd y hy).2.2.1.trans ((dirichletBC_iff _ _).mp b₂ y hy)⟩,
      hsub fun _ _ _ _ h₁ h₂ hn hp e₁ e₂ b₁ b₂ hbd ↦
        SemilinearElliptic.unique_pos_neumann_logistic_elliptic hΩ_open hΩ_bdd hD hd hb hm h₁ h₂
          hn hp e₁ e₂ fun y hy ↦
            ⟨(hbd y hy).2.1 ▸ ((neumannBC_iff _ _ _).mp b₁ y hy).2,
             (hbd y hy).2.2.2 ▸ ((neumannBC_iff _ _ _).mp b₂ y hy).2⟩,
      hsub fun _ _ _ _ h₁ h₂ hn hp e₁ e₂ b₁ b₂ hbd ↦
        SemilinearElliptic.unique_pos_robin_logistic_elliptic hΩ_open hΩ_bdd hD hd hb hσ hm h₁ h₂
          hn hp e₁ e₂ fun y hy ↦
            ⟨by rw [(hbd y hy).1, (hbd y hy).2.1]; exact ((robinBC_iff _ _ _ _).mp b₁ y hy).2,
             by rw [(hbd y hy).2.2.1, (hbd y hy).2.2.2]
                exact ((robinBC_iff _ _ _ _).mp b₂ y hy).2⟩⟩
  refine ⟨hmem, fun bc hbc_mem T d₁ d₂ B₁ B₂ u₀ u hord hm h₁ h₂ hadm hut ↦ ?_⟩
  rcases hord with ⟨hd, hb⟩ | ⟨hd, hb⟩
  · have htr := hmem (d₁ - d₂) (B₁.2 - B₂.2) (B₁.1 - B₂.1) (sub_pos.mpr hd) (sub_pos.mpr hb) hm
    rcases hbc_mem with rfl | rfl | rfl <;>
      exact thm_nonlinear_scalar (isLinearInParam_heteroLogisticReaction n) h₁ h₂ hadm hut
        (Or.inl ⟨hd.le, Or.inl (by first | exact htr.1 | exact htr.2.1 | exact htr.2.2)⟩)
  · have hm_neg : ContinuousOn (B₂.1 - B₁.1) (closure Ω) := by
      simpa only [← neg_sub (B₁.1) (B₂.1)] using hm.neg
    have htr := hmem (d₂ - d₁) (B₂.2 - B₁.2) (B₂.1 - B₁.1) (sub_pos.mpr hd) (sub_pos.mpr hb)
      hm_neg
    rcases hbc_mem with rfl | rfl | rfl <;>
      exact thm_nonlinear_scalar (isLinearInParam_heteroLogisticReaction n) h₁ h₂ hadm hut
        (Or.inr ⟨hd.le, Or.inl (by first | exact htr.1 | exact htr.2.1 | exact htr.2.2)⟩)

/-- Gauss--Green negation symmetry ($b < 0$): on a bounded open $C^1$ Gauss--Green domain $D$,
$(d, m, b)$ ($d > 0, b < 0$, $m \in C(\overline{\Omega})$) lies in `nonlinearUniqueSet` over
`logisticNegGaussGreenAdm` under Dirichlet, Neumann, and Robin ($\sigma > 0$) BCs, separating
$(d_2 < d_1 \land b_1 < b_2)$ and $(d_1 < d_2 \land b_2 < b_1)$. -/
theorem hetero_logistic_neg_gaussGreen_identifiable {n : ℕ} {D : GaussGreenBundle n}
    (hΩ_open : IsOpen D.interiorSet) (hΩ_bdd : Bornology.IsBounded D.interiorSet)
    (hD : IsGaussGreenBoundaryDomain D.interiorSet D) {σ : ℝ} (hσ : 0 < σ) :
    let Ω := D.interiorSet; let adm := logisticNegGaussGreenAdm Ω
    let f := fun x z B ↦ heteroLogisticReaction B x z
    (∀ d b : ℝ, ∀ m : EuclideanSpace ℝ (Fin n) → ℝ, 0 < d → b < 0 → ContinuousOn m (closure Ω) →
      (d, (m, b)) ∈ nonlinearUniqueSet Ω (dirichletBC D.boundarySet) adm f ∧
      (d, (m, b)) ∈ nonlinearUniqueSet Ω (neumannBC D.boundarySet D.outwardNormal) adm f ∧
      (d, (m, b)) ∈ nonlinearUniqueSet Ω (robinBC D.boundarySet D.outwardNormal σ) adm f) ∧
    (∀ bc ∈ ({dirichletBC D.boundarySet, neumannBC D.boundarySet D.outwardNormal,
        robinBC D.boundarySet D.outwardNormal σ} : Set ((EuclideanSpace ℝ (Fin n) → ℝ) → Prop)),
      ∀ {T d₁ d₂ : ℝ} {B₁ B₂ : (EuclideanSpace ℝ (Fin n) → ℝ) × ℝ}
        {u₀ : EuclideanSpace ℝ (Fin n) → ℝ} {u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ},
      ((d₂ < d₁ ∧ B₁.2 < B₂.2) ∨ (d₁ < d₂ ∧ B₂.2 < B₁.2)) →
      ContinuousOn (B₁.1 - B₂.1) (closure Ω) →
      IsNonlinearRDSol Ω T bc f d₁ B₁ u₀ u → IsNonlinearRDSol Ω T bc f d₂ B₂ u₀ u →
      (∀ t ∈ Ioo 0 T, (fun x ↦ u x t) ∈ adm) →
      (∃ x₀ ∈ Ω, ∃ t₀ ∈ Ioo 0 T, deriv (u x₀) t₀ ≠ 0) → False) := by
  dsimp only; set Ω := D.interiorSet; set adm := logisticNegGaussGreenAdm Ω
  set f : EuclideanSpace ℝ (Fin n) → ℝ → (EuclideanSpace ℝ (Fin n) → ℝ) × ℝ → ℝ :=
    fun x z B ↦ heteroLogisticReaction B x z
  have hBnd : D.boundarySet = frontier Ω := (isGaussGreenBoundaryDomain_iff.mp hD).2.1
  have hlap_neg {ψ : EuclideanSpace ℝ (Fin n) → ℝ} {y : EuclideanSpace ℝ (Fin n)}
      (hψ : ContDiffAt ℝ 2 ψ y) : Δ (-ψ) y = -Δ ψ y := by
    have hsm : Δ ((-1 : ℝ) • ψ) y = (-1 : ℝ) * Δ ψ y :=
      InnerProductSpace.laplacian_smul (-1) hψ
    simpa [neg_one_smul] using hsm
  have hgrad_neg {ψ : EuclideanSpace ℝ (Fin n) → ℝ} (y) : ∇ (-ψ) y = -∇ ψ y := by
    rw [show -ψ = (-1 : ℝ) • ψ from (neg_one_smul ℝ ψ).symm,
      TauCeti.gradient_const_smul (-1 : ℝ)]
    simp
  have hpde_neg {d b : ℝ} {m ψ : EuclideanSpace ℝ (Fin n) → ℝ}
      (hψ : ∀ y ∈ closure Ω, ContDiffAt ℝ 2 ψ y)
      (he : ∀ y ∈ Ω, -d * Δ ψ y = f y (ψ y) (m, b)) :
      ∀ y ∈ Ω, -d * Δ (-ψ) y = m y * (-ψ y) - (-b) * (-ψ y) ^ 2 := fun y hy ↦ by
    rw [hlap_neg (hψ y (subset_closure hy))]; have h' := he y hy; dsimp [f] at h'
    rw [heteroLogisticReaction_apply] at h'; linarith
  have hmem (d b : ℝ) (m : EuclideanSpace ℝ (Fin n) → ℝ) (hd : 0 < d) (hb : b < 0)
      (hm : ContinuousOn m (closure Ω)) :
      (d, (m, b)) ∈ nonlinearUniqueSet Ω (dirichletBC D.boundarySet) adm f ∧
      (d, (m, b)) ∈ nonlinearUniqueSet Ω (neumannBC D.boundarySet D.outwardNormal) adm f ∧
      (d, (m, b)) ∈ nonlinearUniqueSet Ω (robinBC D.boundarySet D.outwardNormal σ) adm f := by
    have hneg_adm {bc : (EuclideanSpace ℝ (Fin n) → ℝ) → Prop}
        (hU : ∀ ⦃φ₁ φ₂ ψ₁ ψ₂ : EuclideanSpace ℝ (Fin n) → ℝ⦄,
          ContDiff ℝ 2 φ₁ → ContDiff ℝ 2 φ₂ →
          (∀ y ∈ closure Ω, 0 ≤ φ₁ y ∧ 0 ≤ φ₂ y) →
          (∀ y ∈ Ω, 0 < φ₁ y ∧ 0 < φ₂ y) →
          (∀ y ∈ Ω, -d * Δ φ₁ y = m y * φ₁ y - (-b) * φ₁ y ^ 2) →
          (∀ y ∈ Ω, -d * Δ φ₂ y = m y * φ₂ y - (-b) * φ₂ y ^ 2) →
          bc ψ₁ → bc ψ₂ →
          (∀ y ∈ D.boundarySet, φ₁ y = (-ψ₁) y ∧ ∇ φ₁ y = ∇ (-ψ₁) y ∧
            φ₂ y = (-ψ₂) y ∧ ∇ φ₂ y = ∇ (-ψ₂) y) →
          ∀ x ∈ Ω, φ₁ x = φ₂ x) :
        (d, (m, b)) ∈ nonlinearUniqueSet Ω bc adm f := ⟨hd.le, by
      rintro g₁ ⟨ψ₁, ⟨h₁, n₁, p₁⟩, ⟨_, _, b₁, e₁⟩, hg₁⟩
        g₂ ⟨ψ₂, ⟨h₂, n₂, p₂⟩, ⟨_, _, b₂, e₂⟩, hg₂⟩
      obtain ⟨φ₁, hφ₁_cd, hφ₁_ev⟩ :=
        contDiff_cutoff_of_contDiffAt_closure hΩ_bdd fun y hy ↦ (h₁ y hy).neg
      obtain ⟨φ₂, hφ₂_cd, hφ₂_ev⟩ :=
        contDiff_cutoff_of_contDiffAt_closure hΩ_bdd fun y hy ↦ (h₂ y hy).neg
      have heq_cl₁ : ∀ y ∈ closure Ω, φ₁ y = (-ψ₁) y := fun y hy ↦ (hφ₁_ev y hy).eq_of_nhds
      have heq_cl₂ : ∀ y ∈ closure Ω, φ₂ y = (-ψ₂) y := fun y hy ↦ (hφ₂_ev y hy).eq_of_nhds
      have hpde₁ : ∀ y ∈ Ω, -d * Δ φ₁ y = m y * φ₁ y - (-b) * φ₁ y ^ 2 := fun y hy ↦ by
        have hlap := (InnerProductSpace.laplacian_congr_nhds
          (hφ₁_ev y (subset_closure hy))).eq_of_nhds
        rw [hlap, heq_cl₁ y (subset_closure hy)]; exact hpde_neg h₁ e₁ y hy
      have hpde₂ : ∀ y ∈ Ω, -d * Δ φ₂ y = m y * φ₂ y - (-b) * φ₂ y ^ 2 := fun y hy ↦ by
        have hlap := (InnerProductSpace.laplacian_congr_nhds
          (hφ₂_ev y (subset_closure hy))).eq_of_nhds
        rw [hlap, heq_cl₂ y (subset_closure hy)]; exact hpde_neg h₂ e₂ y hy
      have hbd : ∀ y ∈ D.boundarySet, φ₁ y = (-ψ₁) y ∧ ∇ φ₁ y = ∇ (-ψ₁) y ∧
          φ₂ y = (-ψ₂) y ∧ ∇ φ₂ y = ∇ (-ψ₂) y := fun y hy ↦ by
        have hy_cl : y ∈ closure Ω := frontier_subset_closure (hBnd ▸ hy)
        exact ⟨heq_cl₁ y hy_cl, (hφ₁_ev y hy_cl).gradient_eq,
          heq_cl₂ y hy_cl, (hφ₂_ev y hy_cl).gradient_eq⟩
      ext x; rw [hg₁ x, hg₂ x]
      exact neg_inj.mp (by
        change (-ψ₁) x.1 = (-ψ₂) x.1
        rw [← heq_cl₁ x.1 (subset_closure x.2), ← heq_cl₂ x.1 (subset_closure x.2)]
        exact hU hφ₁_cd hφ₂_cd
          (fun y hy ↦ ⟨(heq_cl₁ y hy).symm ▸ neg_nonneg.mpr (n₁ y hy),
            (heq_cl₂ y hy).symm ▸ neg_nonneg.mpr (n₂ y hy)⟩)
          (fun y hy ↦ ⟨(heq_cl₁ y (subset_closure hy)).symm ▸ neg_pos.mpr (p₁ y hy),
            (heq_cl₂ y (subset_closure hy)).symm ▸ neg_pos.mpr (p₂ y hy)⟩)
          hpde₁ hpde₂ b₁ b₂ hbd x.1 x.2)⟩
    refine ⟨hneg_adm fun _ _ _ _ h₁ h₂ hn hp e₁ e₂ b₁ b₂ hbd ↦
        SemilinearElliptic.unique_pos_dirichlet_logistic_elliptic hΩ_open hΩ_bdd hD hd
          (neg_pos.mpr hb) hm h₁ h₂ hn hp e₁ e₂ fun y hy ↦
            ⟨(hbd y hy).1.trans (neg_eq_zero.mpr ((dirichletBC_iff _ _).mp b₁ y hy)),
             (hbd y hy).2.2.1.trans (neg_eq_zero.mpr ((dirichletBC_iff _ _).mp b₂ y hy))⟩,
      hneg_adm fun _ _ _ _ h₁ h₂ hn hp e₁ e₂ b₁ b₂ hbd ↦
        SemilinearElliptic.unique_pos_neumann_logistic_elliptic hΩ_open hΩ_bdd hD hd
          (neg_pos.mpr hb) hm h₁ h₂ hn hp e₁ e₂ fun y hy ↦
            ⟨by rw [(hbd y hy).2.1, hgrad_neg, inner_neg_left,
                  ((neumannBC_iff _ _ _).mp b₁ y hy).2, neg_zero],
             by rw [(hbd y hy).2.2.2, hgrad_neg, inner_neg_left,
                  ((neumannBC_iff _ _ _).mp b₂ y hy).2, neg_zero]⟩,
      hneg_adm fun _ _ _ _ h₁ h₂ hn hp e₁ e₂ b₁ b₂ hbd ↦
        SemilinearElliptic.unique_pos_robin_logistic_elliptic hΩ_open hΩ_bdd hD hd
          (neg_pos.mpr hb) hσ hm h₁ h₂ hn hp e₁ e₂ fun y hy ↦
            ⟨by
              rw [(hbd y hy).1, (hbd y hy).2.1, Pi.neg_apply, hgrad_neg, inner_neg_left]
              linear_combination -((robinBC_iff _ _ _ _).mp b₁ y hy).2,
             by
              rw [(hbd y hy).2.2.1, (hbd y hy).2.2.2, Pi.neg_apply, hgrad_neg, inner_neg_left]
              linear_combination -((robinBC_iff _ _ _ _).mp b₂ y hy).2⟩⟩
  refine ⟨hmem, fun bc hbc_mem T d₁ d₂ B₁ B₂ u₀ u hord hm h₁ h₂ hadm hut ↦ ?_⟩
  rcases hord with ⟨hd, hb⟩ | ⟨hd, hb⟩
  · have htr := hmem (d₁ - d₂) (B₁.2 - B₂.2) (B₁.1 - B₂.1) (sub_pos.mpr hd) (sub_neg.mpr hb) hm
    rcases hbc_mem with rfl | rfl | rfl <;>
      exact thm_nonlinear_scalar (isLinearInParam_heteroLogisticReaction n) h₁ h₂ hadm hut
        (Or.inl ⟨hd.le, Or.inl (by first | exact htr.1 | exact htr.2.1 | exact htr.2.2)⟩)
  · have hm_neg : ContinuousOn (B₂.1 - B₁.1) (closure Ω) := by
      simpa only [← neg_sub (B₁.1) (B₂.1)] using hm.neg
    have htr := hmem (d₂ - d₁) (B₂.2 - B₁.2) (B₂.1 - B₁.1) (sub_pos.mpr hd) (sub_neg.mpr hb)
      hm_neg
    rcases hbc_mem with rfl | rfl | rfl <;>
      exact thm_nonlinear_scalar (isLinearInParam_heteroLogisticReaction n) h₁ h₂ hadm hut
        (Or.inr ⟨hd.le, Or.inl (by first | exact htr.1 | exact htr.2.1 | exact htr.2.2)⟩)

/-- Equal-diffusivity, equal-$b$ heterogeneous logistic identifiability on positive or negative
admissible trajectories: if $d_1 = d_2$, $b_1 = b_2$, $T > 0$, and $m_1(x) \neq m_2(x)$ at a single
point $x \in \Omega$, then no shared `IsNonlinearRDSol` in `logisticPosGaussGreenAdm Ω` or
`logisticNegGaussGreenAdm Ω` exists. -/
theorem hetero_logistic_adm_eq_diff_b_identifiable {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {T : ℝ} {bc : (EuclideanSpace ℝ (Fin n) → ℝ) → Prop} {d₁ : ℝ}
    {B₁ B₂ : (EuclideanSpace ℝ (Fin n) → ℝ) × ℝ} {u₀ : EuclideanSpace ℝ (Fin n) → ℝ}
    {u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ} (hT : 0 < T) (hb_eq : B₁.2 = B₂.2)
    (hm_ne : ∃ x ∈ Ω, B₁.1 x ≠ B₂.1 x)
    (h₁ : IsNonlinearRDSol Ω T bc (fun x z B ↦ heteroLogisticReaction B x z) d₁ B₁ u₀ u)
    (h₂ : IsNonlinearRDSol Ω T bc (fun x z B ↦ heteroLogisticReaction B x z) d₁ B₂ u₀ u)
    (hadm : (∀ t ∈ Ioo 0 T, (fun x ↦ u x t) ∈ logisticPosGaussGreenAdm Ω) ∨
      (∀ t ∈ Ioo 0 T, (fun x ↦ u x t) ∈ logisticNegGaussGreenAdm Ω)) : False := by
  obtain ⟨x, hx, hm_x⟩ := hm_ne
  have ht : T / 2 ∈ Ioo 0 T := ⟨half_pos hT, half_lt_self hT⟩
  have haux := ((isAuxNonlinearEllipticSol_iff ..).mp (auxNonlinearEllipticSol_slice_of_common_sol
    (isLinearInParam_heteroLogisticReaction n) h₁ h₂ ht)).2.2.2 x hx
  simp only [sub_self, neg_zero, zero_mul, heteroLogisticReaction_apply, Prod.fst_sub,
    Prod.snd_sub, Pi.sub_apply, hb_eq] at haux
  have hu_ne : u x (T / 2) ≠ 0 :=
    hadm.elim (fun hp ↦ (hp (T / 2) ht).2.2 x hx |>.ne')
      (fun hn ↦ (hn (T / 2) ht).2.2 x hx |>.ne)
  exact mul_ne_zero (sub_ne_zero.mpr hm_x) hu_ne (by linarith)

/-- Concrete 3D unit-ball witness for `hetero_logistic_gaussGreen_identifiable`
($\psi \equiv 1$). -/
theorem logistic_ball3_gaussGreen_witness :
    let D := ballGaussGreenBundle3 (0 : EuclideanSpace ℝ (Fin 3)) 1
    (1, ((fun _ : EuclideanSpace ℝ (Fin 3) ↦ (1 : ℝ)), (1 : ℝ))) ∈
      nonlinearUniqueSet D.interiorSet (neumannBC D.boundarySet D.outwardNormal)
        (logisticPosGaussGreenAdm D.interiorSet) (fun x z B ↦ heteroLogisticReaction B x z) ∧
      (fun _ : D.interiorSet ↦ (1 : ℝ)) ∈
        auxNonlinearSolProfiles D.interiorSet (neumannBC D.boundarySet D.outwardNormal)
          (logisticPosGaussGreenAdm D.interiorSet) (fun x z B ↦ heteroLogisticReaction B x z)
          1 ((fun _ ↦ 1), 1) := by
  dsimp only; set D := ballGaussGreenBundle3 (0 : EuclideanSpace ℝ (Fin 3)) 1
  have hGG : IsGaussGreenBoundaryDomain D.interiorSet D :=
    ballGaussGreenBundle3_interiorSet 0 1 ▸ isGaussGreenBoundaryDomain_ball3 0 zero_lt_one
  obtain ⟨hpsi1, _, _⟩ := SemilinearElliptic.logistic_ball3_witness
  exact ⟨((hetero_logistic_gaussGreen_identifiable
      (ballGaussGreenBundle3_interiorSet 0 1 ▸ Metric.isOpen_ball)
      (ballGaussGreenBundle3_interiorSet 0 1 ▸ Metric.isBounded_ball) hGG zero_lt_one).1
      1 1 (fun _ ↦ 1) zero_lt_one zero_lt_one continuousOn_const).2.1,
    ⟨fun _ ↦ 1, ⟨fun _ _ ↦ hpsi1.1.contDiffAt, hpsi1.2.1, hpsi1.2.2.1⟩,
      ⟨hpsi1.1.continuous.continuousOn, hpsi1.1.contDiffOn,
        (neumannBC_iff _ _ _).mpr fun x hx ↦
          ⟨hpsi1.1.differentiable (by norm_num) x, hpsi1.2.2.2.2 x hx⟩,
        hpsi1.2.2.2.1⟩, fun _ ↦ rfl⟩⟩

private lemma robin_witness_poly_ge_one {s : ℝ} (hs : s ∈ Icc 0 1) :
    1 ≤ 1 + s - s ^ 2 := by
  nlinarith [hs.1, hs.2]

private lemma robin_witness_contDiff_extend {d b : ℝ} (hd : 0 < d)
    {ψ : EuclideanSpace ℝ (Fin 1) → ℝ} (hcont : ContinuousOn ψ (closure (openInterval1D 1)))
    (hcd : ContDiffOn ℝ 2 ψ (openInterval1D 1))
    (hbc : robinBC (boundary1D 1) (outwardNormal1D 1) 1 ψ)
    (hpde : ∀ x ∈ openInterval1D 1,
      -d * Δ ψ x = b * ((2 * ψ x - ψ x ^ 2) / (1 + x 0 - x 0 ^ 2))) :
    ∃ g : ℝ → ℝ, ContDiff ℝ 2 g ∧ Set.EqOn (unlift1D ψ) g (Icc 0 1) ∧
      (g 0 - deriv g 0 = 0 ∧ g 1 + deriv g 1 = 0) ∧
      ∀ s ∈ Icc 0 1,
        -d * iteratedDeriv 2 g s = b * ((2 * g s - g s ^ 2) / (1 + s - s ^ 2)) := by
  let φ : ℝ → ℝ := unlift1D ψ
  have hcl : ∀ s ∈ Icc 0 1, euclideanFin1EquivReal.symm s ∈ closure (openInterval1D 1) :=
    fun s hs ↦ by rw [closure_openInterval1D zero_lt_one]; simpa using hs
  have hφ_cc : ContinuousOn φ (Icc 0 1) := by
    dsimp only [φ]
    rw [unlift1D_def]
    exact hcont.comp euclideanFin1EquivReal.symm.continuous.continuousOn hcl
  have hφ_cd : ContDiffOn ℝ 2 φ (Ioo 0 1) := by
    dsimp only [φ]
    rw [unlift1D_def]
    exact hcd.comp euclideanFin1EquivReal.symm.toContinuousLinearEquiv.contDiff.contDiffOn
      fun s (hs : s ∈ Ioo 0 1) ↦ mem_openInterval1D_iff.mpr (by simpa using hs)
  have hpde_Ioo : ∀ s ∈ Ioo 0 1,
      iteratedDeriv 2 φ s = -(b * ((2 * φ s - φ s ^ 2) / (1 + s - s ^ 2))) / d := fun s hs ↦ by
    let x := euclideanFin1EquivReal.symm s
    have hx : x ∈ openInterval1D 1 := mem_openInterval1D_iff.mpr (by simpa [x] using hs)
    have hop := ellipticOp_param1D_lift1D 1 0 0 φ x
    have hdrift : (param1D 1 0 0).2.1 = 0 := by
      ext i; fin_cases i; exact param1D_drift_zero 1 0 0 0
    rw [lift1D_unlift1D ψ, ellipticOp_apply, param1D_fst, hdrift, param1D_growth,
      SturmLiouville.advDiffOp1D_apply] at hop
    simp only [one_mul, inner_zero_left, add_zero, zero_mul, x,
      euclideanFin1EquivReal_symm_apply] at hop
    have hpx := hpde x hx
    rw [hop] at hpx
    have hx0 : x 0 = s := euclideanFin1EquivReal_symm_apply s 0
    have hφs : ψ x = φ s := (unlift1D_apply ψ s).symm
    rw [hx0, hφs] at hpx
    exact eq_div_of_mul_eq hd.ne' (by linarith)
  let q₀ : ℝ → ℝ := fun s ↦ -(b * ((2 * φ s - φ s ^ 2) / (1 + s - s ^ 2))) / d
  let q : ℝ → ℝ := fun t ↦ q₀ (Set.projIcc 0 1 zero_le_one t : ℝ)
  have hden_cc : ContinuousOn (fun s : ℝ ↦ 1 + s - s ^ 2) (Icc 0 1) :=
    ((continuousOn_const.add continuousOn_id).sub (continuousOn_id.pow 2))
  have hq₀_cc : ContinuousOn q₀ (Icc 0 1) :=
    ((continuousOn_const.mul (((continuousOn_const.mul hφ_cc).sub (hφ_cc.pow 2)).div hden_cc
      fun s hs ↦ (zero_lt_one.trans_le (robin_witness_poly_ge_one hs)).ne')).neg).div_const d
  have hq_cont : Continuous q := (continuousOn_iff_continuous_domRestrict.mp hq₀_cc).comp
    continuous_projIcc
  have hq_Icc : ∀ s ∈ Icc 0 1, q s = q₀ s := fun s hs ↦ by
    dsimp only [q]; rw [congrArg Subtype.val (Set.projIcc_of_mem zero_le_one hs)]
  let s₀ : ℝ := 1 / 2
  have hs₀ : s₀ ∈ Ioo 0 1 := ⟨by norm_num, by norm_num⟩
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
  have hd_const : ∀ s ∈ Ioo 0 1, deriv φ s - deriv g s = 0 := fun s hs ↦
    (IsOpen.is_const_of_deriv_eq_zero isOpen_Ioo isPreconnected_Ioo
      (fun t ht ↦ ((((hφ_cd.contDiffAt (isOpen_Ioo.mem_nhds ht)).derivWithin
        le_rfl).differentiableAt one_ne_zero).sub
          ((hg₁_deriv t).differentiableAt.congr_of_eventuallyEq
            (Eventually.of_forall fun _ ↦ hg_d1 ▸ rfl))).differentiableWithinAt)
      (fun t ht ↦ by
        have hdφ := (((hφ_cd.contDiffAt (isOpen_Ioo.mem_nhds ht)).derivWithin
          le_rfl).differentiableAt one_ne_zero).hasDerivAt
        have hdg : HasDerivAt (deriv g) (iteratedDeriv 2 g t) t := by
          rw [hg_d1, hg_d2 t]; exact hg₁_deriv t
        have hd2φ : deriv (deriv φ) t = iteratedDeriv 2 φ t := by
          rw [iteratedDeriv_succ, iteratedDeriv_one]
        rw [(hdφ.sub hdg).deriv, hd2φ, hpde_Ioo t ht, hg_d2 t,
          hq_Icc t (Ioo_subset_Icc_self ht), sub_self]; rfl)
      hs hs₀).trans (sub_eq_zero.mpr (by simp [hg_d1, g₁]))
  have heq_Ioo : Set.EqOn φ g (Ioo 0 1) := fun s hs ↦ sub_eq_zero.mp <|
    (IsOpen.is_const_of_deriv_eq_zero isOpen_Ioo isPreconnected_Ioo
      (fun t ht ↦ (((hφ_cd.contDiffAt (isOpen_Ioo.mem_nhds ht)).differentiableAt
        (by norm_num)).sub (hg_deriv t).differentiableAt).differentiableWithinAt)
      (fun t ht ↦ by
        have hdφ := ((hφ_cd.contDiffAt (isOpen_Ioo.mem_nhds ht)).differentiableAt
          (by norm_num)).hasDerivAt
        rw [(hdφ.sub (hg_deriv t)).deriv, ← hg_d1]; exact hd_const t ht)
      hs hs₀).trans (sub_eq_zero.mpr (by simp [g]))
  have heq_Icc : Set.EqOn φ g (Icc 0 1) := heq_Ioo.of_subset_closure hφ_cc
    hg_cd.continuous.continuousOn Ioo_subset_Icc_self (closure_Ioo zero_ne_one).ge
  rw [← lift1D_unlift1D ψ, robinBC_outward_lift1D_iff zero_lt_one 1 φ] at hbc
  have hde0 := deriv_eq_of_eqOn_Icc_left zero_lt_one heq_Icc (hbc.1.1 one_ne_zero)
    (hg_cd.differentiable (by norm_num) 0)
  have hde1 := deriv_eq_of_eqOn_Icc_right zero_lt_one heq_Icc (hbc.2.1 one_ne_zero)
    (hg_cd.differentiable (by norm_num) 1)
  refine ⟨g, hg_cd, heq_Icc,
    ⟨by rw [← heq_Icc ⟨le_rfl, zero_le_one⟩, ← hde0]; simpa only [one_mul] using hbc.1.2,
     by rw [← heq_Icc ⟨zero_le_one, le_rfl⟩, ← hde1]; simpa only [one_mul] using hbc.2.2⟩,
    fun s hs ↦ ?_⟩
  rw [hg_d2 s, hq_Icc s hs, ← heq_Icc hs]
  dsimp [q₀]; field_simp [hd.ne']

private lemma robin_witness_pos_of_nonneg {d b : ℝ} (hd : 0 < d) {g : ℝ → ℝ} (hg : ContDiff ℝ 2 g)
    (hnn : ∀ s ∈ Icc 0 1, 0 ≤ g s) (hbc0 : g 0 - deriv g 0 = 0) (hbc1 : g 1 + deriv g 1 = 0)
    (hpde : ∀ s ∈ Icc 0 1, -d * iteratedDeriv 2 g s = b * ((2 * g s - g s ^ 2) / (1 + s - s ^ 2)))
    (hne : ∃ s₀ ∈ Ioo 0 1, g s₀ ≠ 0) : ∀ s ∈ Icc 0 1, 0 < g s := by
  intro s₁ hs₁
  rcases eq_or_lt_of_le (hnn s₁ hs₁) with h0 | hpos
  · exfalso
    have hderiv0 : deriv g s₁ = 0 := by
      rcases eq_or_lt_of_le hs₁.1 with rfl | hgt0
      · linarith
      · rcases eq_or_lt_of_le hs₁.2 with rfl | hlt1
        · linarith
        · exact IsLocalMin.deriv_eq_zero (Filter.eventually_of_mem (Icc_mem_nhds hgt0 hlt1)
            fun y hy ↦ by rw [← h0]; exact hnn y hy)
    have hcoeff_cont : ContinuousOn (fun s : ℝ ↦ |b * (g s - 2) / (d * (1 + s - s ^ 2))|)
        (Icc 0 1) := by
      refine (ContinuousOn.div (continuousOn_const.mul (hg.continuous.continuousOn.sub
        continuousOn_const)) (continuousOn_const.mul ((continuousOn_const.add
        continuousOn_id).sub (continuousOn_id.pow 2))) fun s hs ↦ mul_ne_zero hd.ne'
        (zero_lt_one.trans_le (robin_witness_poly_ge_one hs)).ne').abs
    obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn hcoeff_cont
    let f : ℝ → ℝ × ℝ := fun s ↦ (g s, deriv g s)
    let f' : ℝ → ℝ × ℝ := fun s ↦ (deriv g s, iteratedDeriv 2 g s)
    have hg1 : ContDiff ℝ 1 (deriv g) := hg.deriv'
    have hf' : ∀ s ∈ Icc 0 1, HasDerivWithinAt f (f' s) (Icc 0 1) s := fun s _ ↦ by
      have hd1 : HasDerivAt g (deriv g s) s := (hg.differentiable (by norm_num) s).hasDerivAt
      have hd2 : HasDerivAt (deriv g) (iteratedDeriv 2 g s) s := by
        rw [iteratedDeriv_succ, iteratedDeriv_one]
        exact (hg1.differentiable (by norm_num) s).hasDerivAt
      exact (hd1.prodMk hd2).hasDerivWithinAt
    have hinit : ‖f s₁‖ ≤ 0 := by simp [f, Prod.norm_def, h0.symm, hderiv0]
    have hbound : ∀ s ∈ Icc 0 1, ‖f' s‖ ≤ max 1 K * ‖f s‖ + 0 := fun s hs ↦ by
      have hp_pos : 0 < 1 + s - s ^ 2 := zero_lt_one.trans_le (robin_witness_poly_ge_one hs)
      have hid : iteratedDeriv 2 g s = (b * (g s - 2) / (d * (1 + s - s ^ 2))) * g s := by
        have hp := hpde s hs
        rw [div_mul_eq_mul_div, eq_div_iff (mul_ne_zero hd.ne' hp_pos.ne')]
        have h1 : iteratedDeriv 2 g s * d = -(b * ((2 * g s - g s ^ 2) / (1 + s - s ^ 2))) := by
          linarith
        rw [show iteratedDeriv 2 g s * (d * (1 + s - s ^ 2)) =
          (iteratedDeriv 2 g s * d) * (1 + s - s ^ 2) by ring, h1]
        field_simp [hp_pos.ne']
        ring
      have hKs : |b * (g s - 2) / (d * (1 + s - s ^ 2))| ≤ K := by
        have := hK s hs; rwa [Real.norm_eq_abs, abs_abs] at this
      have habs : |iteratedDeriv 2 g s| ≤ K * |g s| := by
        rw [hid, abs_mul]; exact mul_le_mul_of_nonneg_right hKs (abs_nonneg _)
      simp only [f, f', Prod.norm_def, Real.norm_eq_abs, add_zero]
      exact max_le ((le_max_right _ _).trans (le_mul_of_one_le_left
          (le_max_of_le_left (abs_nonneg _)) (le_max_left 1 K)))
        (habs.trans ((mul_le_mul_of_nonneg_right (le_max_right 1 K) (abs_nonneg _)).trans
          (mul_le_mul_of_nonneg_left (le_max_left _ _) (zero_le_one.trans (le_max_left 1 K)))))
    obtain ⟨s₀, hs₀, hne₀⟩ := hne
    have hgr := TauCeti.norm_le_gronwallBound_of_norm_derivWithin_le hs₁ hf' hinit hbound s₀
      (Ioo_subset_Icc_self hs₀)
    rw [gronwallBound_ε0_δ0] at hgr
    exact hne₀ (congrArg Prod.fst (norm_le_zero_iff.mp hgr))
  · exact hpos

private lemma robin_witness_picone_unique {d b : ℝ} (hd : 0 < d) (hb : 0 < b) {u₁ u₂ : ℝ → ℝ}
    (hu₁ : ContDiff ℝ 2 u₁) (hu₂ : ContDiff ℝ 2 u₂)
    (hpos₁ : ∀ s ∈ Icc 0 1, 0 < u₁ s) (hpos₂ : ∀ s ∈ Icc 0 1, 0 < u₂ s)
    (hbc₁ : u₁ 0 - deriv u₁ 0 = 0 ∧ u₁ 1 + deriv u₁ 1 = 0)
    (hbc₂ : u₂ 0 - deriv u₂ 0 = 0 ∧ u₂ 1 + deriv u₂ 1 = 0)
    (hpde₁ : ∀ s ∈ Icc 0 1,
      -d * iteratedDeriv 2 u₁ s = b * ((2 * u₁ s - u₁ s ^ 2) / (1 + s - s ^ 2)))
    (hpde₂ : ∀ s ∈ Icc 0 1,
      -d * iteratedDeriv 2 u₂ s = b * ((2 * u₂ s - u₂ s ^ 2) / (1 + s - s ^ 2))) :
    ∀ s ∈ Icc 0 1, u₁ s = u₂ s := by
  let F : ℝ → ℝ := fun s ↦
    (u₁ s - u₂ s ^ 2 / u₁ s) * deriv u₁ s + (u₂ s - u₁ s ^ 2 / u₂ s) * deriv u₂ s
  let F' : ℝ → ℝ := fun s ↦
    (deriv u₁ s - (u₁ s / u₂ s) * deriv u₂ s) ^ 2 +
      (deriv u₂ s - (u₂ s / u₁ s) * deriv u₁ s) ^ 2 +
      (b / (d * (1 + s - s ^ 2))) * (u₁ s + u₂ s) * (u₁ s - u₂ s) ^ 2
  have hF0 : F 0 = 0 := by
    have h01 := hpos₁ 0 ⟨le_rfl, zero_le_one⟩; have h02 := hpos₂ 0 ⟨le_rfl, zero_le_one⟩
    have hd01 : deriv u₁ 0 = u₁ 0 := by linarith [hbc₁.1]
    have hd02 : deriv u₂ 0 = u₂ 0 := by linarith [hbc₂.1]
    dsimp [F]; rw [hd01, hd02]; field_simp [h01.ne', h02.ne']; ring
  have hF1 : F 1 = 0 := by
    have h11 := hpos₁ 1 ⟨zero_le_one, le_rfl⟩; have h12 := hpos₂ 1 ⟨zero_le_one, le_rfl⟩
    have hd11 : deriv u₁ 1 = -u₁ 1 := by linarith [hbc₁.2]
    have hd12 : deriv u₂ 1 = -u₂ 1 := by linarith [hbc₂.2]
    dsimp [F]; rw [hd11, hd12]; field_simp [h11.ne', h12.ne']; ring
  have hF_deriv : ∀ s ∈ Icc 0 1, HasDerivAt F (F' s) s := fun s hs ↦ by
    have hu1s : u₁ s ≠ 0 := (hpos₁ s hs).ne'
    have hu2s : u₂ s ≠ 0 := (hpos₂ s hs).ne'
    have hps : 1 + s - s ^ 2 ≠ 0 := (zero_lt_one.trans_le (robin_witness_poly_ge_one hs)).ne'
    have hd1 : HasDerivAt u₁ (deriv u₁ s) s := (hu₁.differentiable (by norm_num) s).hasDerivAt
    have hd2 : HasDerivAt u₂ (deriv u₂ s) s := (hu₂.differentiable (by norm_num) s).hasDerivAt
    have hd1_cd : ContDiff ℝ 1 (deriv u₁) := hu₁.deriv'
    have hd2_cd : ContDiff ℝ 1 (deriv u₂) := hu₂.deriv'
    have hd2_1 : HasDerivAt (deriv u₁) (iteratedDeriv 2 u₁ s) s := by
      rw [iteratedDeriv_succ, iteratedDeriv_one]
      exact (hd1_cd.differentiable (by norm_num) s).hasDerivAt
    have hd2_2 : HasDerivAt (deriv u₂) (iteratedDeriv 2 u₂ s) s := by
      rw [iteratedDeriv_succ, iteratedDeriv_one]
      exact (hd2_cd.differentiable (by norm_num) s).hasDerivAt
    have hdiv1 : HasDerivAt (fun t ↦ u₂ t ^ 2 / u₁ t)
        (((2 * u₂ s ^ 1 * deriv u₂ s) * u₁ s - u₂ s ^ 2 * deriv u₁ s) / u₁ s ^ 2) s := by
      simpa using (hd2.pow 2).fun_div hd1 hu1s
    have hdiv2 : HasDerivAt (fun t ↦ u₁ t ^ 2 / u₂ t)
        (((2 * u₁ s ^ 1 * deriv u₁ s) * u₂ s - u₁ s ^ 2 * deriv u₂ s) / u₂ s ^ 2) s := by
      simpa using (hd1.pow 2).fun_div hd2 hu2s
    have hq1 := hd1.sub hdiv1
    have hq2 := hd2.sub hdiv2
    have hcomb := (hq1.mul hd2_1).add (hq2.mul hd2_2)
    refine hcomb.congr_deriv ?_
    have hi1 : iteratedDeriv 2 u₁ s = -(b * ((2 * u₁ s - u₁ s ^ 2) / (1 + s - s ^ 2))) / d :=
      eq_div_of_mul_eq hd.ne' (by linarith [hpde₁ s hs])
    have hi2 : iteratedDeriv 2 u₂ s = -(b * ((2 * u₂ s - u₂ s ^ 2) / (1 + s - s ^ 2))) / d :=
      eq_div_of_mul_eq hd.ne' (by linarith [hpde₂ s hs])
    rw [hi1, hi2]
    dsimp [F']
    field_simp [hu1s, hu2s, hd.ne', hps]
    ring
  have hF'_cont : ContinuousOn F' (Icc 0 1) := by
    have h1 : ContinuousOn u₁ (Icc 0 1) := hu₁.continuous.continuousOn
    have h2 : ContinuousOn u₂ (Icc 0 1) := hu₂.continuous.continuousOn
    have hd1 : ContinuousOn (deriv u₁) (Icc 0 1) :=
      (hu₁.deriv' : ContDiff ℝ 1 (deriv u₁)).continuous.continuousOn
    have hd2 : ContinuousOn (deriv u₂) (Icc 0 1) :=
      (hu₂.deriv' : ContDiff ℝ 1 (deriv u₂)).continuous.continuousOn
    have hden : ContinuousOn (fun s : ℝ ↦ d * (1 + s - s ^ 2)) (Icc 0 1) :=
      continuousOn_const.mul ((continuousOn_const.add continuousOn_id).sub (continuousOn_id.pow 2))
    refine (((hd1.sub ((h1.div h2 fun s hs ↦ (hpos₂ s hs).ne').mul hd2)).pow 2).add
      ((hd2.sub ((h2.div h1 fun s hs ↦ (hpos₁ s hs).ne').mul hd1)).pow 2)).add
      (((continuousOn_const.div hden fun s hs ↦ mul_ne_zero hd.ne'
        (zero_lt_one.trans_le (robin_witness_poly_ge_one hs)).ne').mul (h1.add h2)).mul
        ((h1.sub h2).pow 2))
  have hF'_int : IntervalIntegrable F' volume 0 1 := hF'_cont.intervalIntegrable_of_Icc zero_le_one
  have hint0 : ∫ s in Ioc 0 1, F' s = 0 := by
    rw [← intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun s hs ↦ hF_deriv s (by rwa [Set.uIcc_of_le zero_le_one] at hs)) hF'_int,
      hF1, hF0, sub_self]
  by_contra hne
  push Not at hne
  obtain ⟨s₀, hs₀, hne₀⟩ := hne
  have hne_oo : ∃ s₁ ∈ Ioo 0 1, u₁ s₁ ≠ u₂ s₁ := by
    by_contra! hall
    exact hne₀ (Set.EqOn.of_subset_closure hall hu₁.continuous.continuousOn
      hu₂.continuous.continuousOn Ioo_subset_Icc_self (closure_Ioo zero_ne_one).ge hs₀)
  obtain ⟨s₁, hs₁, hne₁⟩ := hne_oo
  have hF'_nn : ∀ s ∈ Ioc 0 1, 0 ≤ F' s := fun s hs ↦ by
    have hs_cc : s ∈ Icc 0 1 := Ioc_subset_Icc_self hs
    have hp_pos : 0 < 1 + s - s ^ 2 := zero_lt_one.trans_le (robin_witness_poly_ge_one hs_cc)
    have hu_pos : 0 < u₁ s + u₂ s := add_pos (hpos₁ s hs_cc) (hpos₂ s hs_cc)
    have hcoeff : 0 ≤ b / (d * (1 + s - s ^ 2)) * (u₁ s + u₂ s) := by positivity
    exact add_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (mul_nonneg hcoeff (sq_nonneg _))
  have hF'_s₁ : 0 < F' s₁ := by
    have hs_cc : s₁ ∈ Icc 0 1 := Ioo_subset_Icc_self hs₁
    have hp_pos : 0 < 1 + s₁ - s₁ ^ 2 := zero_lt_one.trans_le (robin_witness_poly_ge_one hs_cc)
    have hsq : 0 < (u₁ s₁ - u₂ s₁) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hne₁)
    have hterm : 0 < (b / (d * (1 + s₁ - s₁ ^ 2))) * (u₁ s₁ + u₂ s₁) * (u₁ s₁ - u₂ s₁) ^ 2 :=
      mul_pos (mul_pos (div_pos hb (mul_pos hd hp_pos))
        (add_pos (hpos₁ s₁ hs_cc) (hpos₂ s₁ hs_cc))) hsq
    dsimp [F']; linarith [sq_nonneg (deriv u₁ s₁ - u₁ s₁ / u₂ s₁ * deriv u₂ s₁),
      sq_nonneg (deriv u₂ s₁ - u₂ s₁ / u₁ s₁ * deriv u₁ s₁)]
  have hcont_at : ContinuousAt F' s₁ :=
    (hF'_cont.mono Ioo_subset_Icc_self).continuousAt (isOpen_Ioo.mem_nhds hs₁)
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.mem_nhds_iff.mp
    (hcont_at.eventually (isOpen_Ioi.mem_nhds hF'_s₁))
  let U : Set ℝ := Ioo 0 1 ∩ Metric.ball s₁ δ
  have hU_open : IsOpen U := isOpen_Ioo.inter Metric.isOpen_ball
  have hU_ne : U.Nonempty := ⟨s₁, hs₁, Metric.mem_ball_self hδ_pos⟩
  have hU_sub : U ⊆ Function.support F' ∩ Ioc 0 1 := fun s hs ↦
    ⟨Function.mem_support.mpr (ne_of_gt (hδ hs.2)), Ioo_subset_Ioc_self hs.1⟩
  have hpos_int : 0 < ∫ s in Ioc 0 1, F' s :=
    (setIntegral_pos_iff_support_of_nonneg_ae
      (ae_restrict_of_forall_mem measurableSet_Ioc hF'_nn) hF'_int.1).mpr
      ((hU_open.measure_pos volume hU_ne).trans_le (measure_mono hU_sub))
  linarith

private lemma robin_witness_mem_unique_or_discrete {P_B : Type*}
    {Ω : Set (EuclideanSpace ℝ (Fin 1))} {bc : (EuclideanSpace ℝ (Fin 1) → ℝ) → Prop}
    {adm : Set (EuclideanSpace ℝ (Fin 1) → ℝ)} {f : EuclideanSpace ℝ (Fin 1) → ℝ → P_B → ℝ}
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

/-- Joint intended-domain non-vacuity witness for `thm_nonlinear_scalar_global_of_continuous_empty`
on `Ω = openInterval1D 1` with outward Robin BC ($\sigma = 1$), `adm = {ψ | 0 ≤ ψ ≤ 2}`,
$f(x, z; b) = b (2z - z^2) / (1 + x_0 - x_0^2)$, $(d_1, b_1) = (1, 1) \neq (1, 2)$, and
$u(x, t) = (1 + x_0 - x_0^2)/(1 + t)$, proving $\mathcal{A}_{\mathrm{NI}} = \{(0, 0)\}$ along
with all realizable PDE, admissibility, and non-stationarity hypotheses. -/
theorem thm_nonlinear_scalar_global_nonvacuity_witness :
    let Ω := openInterval1D 1
    let bc := robinBC (boundary1D 1) (outwardNormal1D 1) 1
    let adm : Set (EuclideanSpace ℝ (Fin 1) → ℝ) := {ψ | ∀ x ∈ closure Ω, 0 ≤ ψ x ∧ ψ x ≤ 2}
    let f : EuclideanSpace ℝ (Fin 1) → ℝ → ℝ → ℝ :=
      fun x z b ↦ b * ((2 * z - z ^ 2) / (1 + x 0 - x 0 ^ 2))
    let u₀ : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ 1 + x 0 - x 0 ^ 2
    let u : EuclideanSpace ℝ (Fin 1) → ℝ → ℝ := fun x t ↦ (1 + x 0 - x 0 ^ 2) / (1 + t)
    IsLinearInParam (fun b x z ↦ f x z b) ∧
      nonlinearContinuousSet Ω bc adm f ⊆ {(0, (0 : ℝ))} ∧
      nonlinearContinuousSet Ω bc adm f = {(0, (0 : ℝ))} ∧
      ((1 : ℝ), (1 : ℝ)) ≠ ((1 : ℝ), (2 : ℝ)) ∧
      IsNonlinearRDSol Ω 1 bc f 1 1 u₀ u ∧
      (∀ t ∈ Ioo 0 1, (fun x ↦ u x t) ∈ adm) ∧
      (∃ x₀ ∈ Ω, ∃ t₀ ∈ Ioo 0 1, deriv (u x₀) t₀ ≠ 0) := by
  intro Ω bc adm f u₀ u
  have hlin : IsLinearInParam (fun b x z ↦ f x z b) := (isLinearInParam_iff _).mpr
    ⟨fun b x ↦ by simp [f], fun b₁ b₂ x z ↦ by dsimp [f]; ring⟩
  have hsub : nonlinearContinuousSet Ω bc adm f ⊆ {(0, (0 : ℝ))} := by
    rintro ⟨d, b⟩ hp
    rw [Set.mem_singleton_iff]
    by_contra hne0
    have hd_nn : 0 ≤ d := ((nonlinearPartition_properties Ω bc adm f).2.2.2.subset
      (Or.inr hp)).out
    have hnot_cont : (d, b) ∈
        nonlinearUniqueSet Ω bc adm f ∪ nonlinearDiscreteSet Ω bc adm f := by
      rcases eq_or_lt_of_le hd_nn with rfl | hd_pos
      · have hb_ne : b ≠ 0 := fun hb ↦ hne0 (Prod.ext rfl hb)
        refine Or.inl (mem_nonlinearUniqueSet_iff.mpr ⟨le_rfl, ?_⟩)
        have hzero : ∀ g ∈ auxNonlinearSolProfiles Ω bc adm f 0 b, g = 0 := by
          rintro g ⟨ψ, hψ_adm, hψ_sol, hg⟩
          obtain ⟨hψ_cc, _, hψ_bc, hψ_pde⟩ := (isAuxNonlinearEllipticSol_iff ..).mp hψ_sol
          let φ : ℝ → ℝ := unlift1D ψ
          have hφ_cc : ContinuousOn φ (Icc 0 1) := by
            dsimp only [φ]
            rw [unlift1D_def]
            exact hψ_cc.comp euclideanFin1EquivReal.symm.continuous.continuousOn fun s hs ↦ by
              rw [closure_openInterval1D zero_lt_one]; simpa using hs
          have hvals : ∀ s ∈ Ioo 0 1, φ s = 0 ∨ φ s = 2 := fun s hs ↦ by
            let x := euclideanFin1EquivReal.symm s
            have hx : x ∈ Ω := mem_openInterval1D_iff.mpr (by simpa [x] using hs)
            have hx0 : x 0 = s := euclideanFin1EquivReal_symm_apply s 0
            have hpe := hψ_pde x hx
            dsimp [f] at hpe
            rw [neg_zero, zero_mul, hx0, show ψ x = φ s from (unlift1D_apply ψ s).symm] at hpe
            have hp_pos : 0 < 1 + s - s ^ 2 :=
              zero_lt_one.trans_le (robin_witness_poly_ge_one (Ioo_subset_Icc_self hs))
            have hquad : 2 * φ s - φ s ^ 2 = 0 :=
              (div_eq_zero_iff.mp ((mul_eq_zero.mp hpe.symm).resolve_left hb_ne)).resolve_right
                hp_pos.ne'
            have hfac : φ s * (2 - φ s) = 0 := by linarith
            exact (mul_eq_zero.mp hfac).imp id fun h2 ↦ by linarith
          have hall_eq : (∀ s ∈ Ioo 0 1, φ s = 0) ∨ (∀ s ∈ Ioo 0 1, φ s = 2) := by
            by_contra! hboth
            obtain ⟨⟨s₀, hs₀, h0'⟩, ⟨s₁, hs₁, h2'⟩⟩ := hboth
            have hs₀_2 : φ s₀ = 2 := (hvals s₀ hs₀).resolve_left h0'
            have hs₁_0 : φ s₁ = 0 := (hvals s₁ hs₁).resolve_right h2'
            obtain ⟨s₂, hs₂, h1⟩ : ∃ s₂ ∈ Ioo 0 1, φ s₂ = 1 := by
              rcases le_total s₁ s₀ with hle | hle
              · exact (intermediate_value_Icc hle (hφ_cc.mono fun s hs ↦
                    ⟨hs₁.1.le.trans hs.1, hs.2.trans hs₀.2.le⟩)
                    ⟨by linarith, by linarith⟩).imp fun _ hx ↦
                    ⟨⟨hs₁.1.trans_le hx.1.1, hx.1.2.trans_lt hs₀.2⟩, hx.2⟩
              · exact (intermediate_value_Icc' hle (hφ_cc.mono fun s hs ↦
                    ⟨hs₀.1.le.trans hs.1, hs.2.trans hs₁.2.le⟩)
                    ⟨by linarith, by linarith⟩).imp fun _ hx ↦
                    ⟨⟨hs₀.1.trans_le hx.1.1, hx.1.2.trans_lt hs₁.2⟩, hx.2⟩
            rcases hvals s₂ hs₂ with h | h <;> linarith
          rcases hall_eq with hφ0 | hφ2
          · ext ⟨x, hx⟩
            rw [hg ⟨x, hx⟩, Pi.zero_apply, ← lift1D_unlift1D ψ, lift1D_apply]
            exact hφ0 (x 0) (mem_openInterval1D_iff.mp hx)
          · exfalso
            have hφ2_cc : Set.EqOn φ (fun _ ↦ 2) (Icc 0 1) :=
              Set.EqOn.of_subset_closure hφ2 hφ_cc continuousOn_const Ioo_subset_Icc_self
                (closure_Ioo zero_ne_one).ge
            dsimp only [bc] at hψ_bc
            rw [← lift1D_unlift1D ψ, robinBC_outward_lift1D_iff zero_lt_one 1 φ] at hψ_bc
            have hd0 := deriv_eq_of_eqOn_Icc_left zero_lt_one hφ2_cc (hψ_bc.1.1 one_ne_zero)
              (differentiableAt_const (2 : ℝ))
            rw [deriv_const] at hd0
            have hval0 : φ 0 = 2 := hφ2_cc ⟨le_rfl, zero_le_one⟩
            linarith [hψ_bc.1.2]
        intro g₁ hg₁ g₂ hg₂
        exact (hzero g₁ hg₁).trans (hzero g₂ hg₂).symm
      · rcases lt_trichotomy b 0 with hb_neg | rfl | hb_pos
        · refine Or.inl (mem_nonlinearUniqueSet_iff.mpr ⟨hd_pos.le, ?_⟩)
          have hzero : ∀ g ∈ auxNonlinearSolProfiles Ω bc adm f d b, g = 0 := by
            rintro g ⟨ψ, hψ_adm, hψ_sol, hg⟩
            obtain ⟨hψ_cc, hψ_cd, hψ_bc, hψ_pde⟩ := (isAuxNonlinearEllipticSol_iff ..).mp hψ_sol
            obtain ⟨u₁, hu₁_cd, hu₁_eq, hbc₁, hu₁_pde⟩ :=
              robin_witness_contDiff_extend hd_pos hψ_cc hψ_cd hψ_bc hψ_pde
            have hu₁_adm : ∀ s ∈ Icc 0 1, 0 ≤ u₁ s ∧ u₁ s ≤ 2 := fun s hs ↦ by
              rw [← hu₁_eq hs, unlift1D_apply]
              exact hψ_adm _ (by rw [closure_openInterval1D zero_lt_one]; simpa using hs)
            have hu₁''_nn : ∀ s ∈ Icc 0 1, 0 ≤ iteratedDeriv 2 u₁ s := fun s hs ↦ by
              have hp_pos : 0 < 1 + s - s ^ 2 := zero_lt_one.trans_le (robin_witness_poly_ge_one hs)
              have hq_nn : 0 ≤ (2 * u₁ s - u₁ s ^ 2) / (1 + s - s ^ 2) :=
                div_nonneg (by nlinarith [(hu₁_adm s hs).1, (hu₁_adm s hs).2]) hp_pos.le
              have hle : b * ((2 * u₁ s - u₁ s ^ 2) / (1 + s - s ^ 2)) ≤ 0 :=
                mul_nonpos_of_nonpos_of_nonneg hb_neg.le hq_nn
              have hde := hu₁_pde s hs
              nlinarith
            have hu₁'_cd : ContDiff ℝ 1 (deriv u₁) := hu₁_cd.deriv'
            have hderiv_mono : MonotoneOn (deriv u₁) (Icc 0 1) :=
              monotoneOn_of_deriv_nonneg (convex_Icc (0 : ℝ) 1) hu₁'_cd.continuous.continuousOn
                (fun s _ ↦ (hu₁'_cd.differentiable (by norm_num) s).differentiableWithinAt)
                fun s hs ↦ by
                  have h := hu₁''_nn s (interior_subset hs)
                  rwa [iteratedDeriv_succ, iteratedDeriv_one] at h
            have hd0_le1 : deriv u₁ 0 ≤ deriv u₁ 1 :=
              hderiv_mono ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_le_one
            have h0_nn : 0 ≤ u₁ 0 := (hu₁_adm 0 ⟨le_rfl, zero_le_one⟩).1
            have h1_nn : 0 ≤ u₁ 1 := (hu₁_adm 1 ⟨zero_le_one, le_rfl⟩).1
            have hd0_eq0 : deriv u₁ 0 = 0 := by linarith [hbc₁.1, hbc₁.2]
            have hu0_eq0 : u₁ 0 = 0 := by linarith [hbc₁.1]
            have hd1_eq0 : deriv u₁ 1 = 0 := by linarith [hbc₁.2]
            have hderiv_eq0 : ∀ s ∈ Icc 0 1, deriv u₁ s = 0 := fun s hs ↦ by
              have hle1 : deriv u₁ 0 ≤ deriv u₁ s :=
                hderiv_mono ⟨le_rfl, zero_le_one⟩ hs hs.1
              have hle2 : deriv u₁ s ≤ deriv u₁ 1 :=
                hderiv_mono hs ⟨zero_le_one, le_rfl⟩ hs.2
              linarith
            have hu₁_eq0 : ∀ s ∈ Icc 0 1, u₁ s = 0 := fun s hs ↦ by
              have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
                (fun t _ ↦ (hu₁_cd.differentiable (by norm_num) t).hasDerivAt)
                (hu₁'_cd.continuous.intervalIntegrable 0 s)
              have hzero_int : ∫ t in (0 : ℝ)..s, deriv u₁ t = 0 := by
                rw [intervalIntegral.integral_congr fun t ht ↦
                  hderiv_eq0 t (by
                    rw [Set.uIcc_of_le hs.1] at ht; exact ⟨ht.1, ht.2.trans hs.2⟩)]
                simp
              linarith
            ext ⟨x, hx⟩
            rw [hg ⟨x, hx⟩, Pi.zero_apply, ← lift1D_unlift1D ψ, lift1D_apply,
              hu₁_eq (Ioo_subset_Icc_self (mem_openInterval1D_iff.mp hx))]
            exact hu₁_eq0 (x 0) (Ioo_subset_Icc_self (mem_openInterval1D_iff.mp hx))
          intro g₁ hg₁ g₂ hg₂
          exact (hzero g₁ hg₁).trans (hzero g₂ hg₂).symm
        · refine Or.inl (mem_nonlinearUniqueSet_iff.mpr ⟨hd_pos.le, ?_⟩)
          have hzero : ∀ g ∈ auxNonlinearSolProfiles Ω bc adm f d 0, g = 0 := by
            rintro g ⟨ψ, _, hψ_sol, hg⟩
            obtain ⟨hψ_cc, hψ_cd, hψ_bc, hψ_pde⟩ := (isAuxNonlinearEllipticSol_iff ..).mp hψ_sol
            have hker : MemEllipticKer Ω bc (param1D d 0 0) ψ :=
              (memEllipticKer_iff ..).mpr ⟨hψ_cc, hψ_cd, hψ_bc, fun x hx ↦ by
                have hdrift : (param1D d 0 0).2.1 = 0 := by
                  ext i; fin_cases i; exact param1D_drift_zero d 0 0 0
                rw [ellipticOp_apply, param1D_fst, hdrift, param1D_growth]
                simp only [inner_zero_left, add_zero, zero_mul]
                have hpx := hψ_pde x hx
                dsimp [f] at hpx
                rw [zero_mul] at hpx
                linarith⟩
            obtain ⟨φ, hφ_cd, hφ_eq, hφ_ode⟩ :=
              memEllipticKer_openInterval1D_eqOn_contDiff zero_lt_one (Or.inl hd_pos.ne') hker
            dsimp only [bc] at hψ_bc
            rw [← lift1D_unlift1D ψ,
              robinBC_outward_lift1D_iff zero_lt_one 1 (unlift1D ψ)] at hψ_bc
            have hde0 := deriv_eq_of_eqOn_Icc_left zero_lt_one hφ_eq (hψ_bc.1.1 one_ne_zero)
              (hφ_cd.differentiable (by norm_num) 0)
            have hde1 := deriv_eq_of_eqOn_Icc_right zero_lt_one hφ_eq (hψ_bc.2.1 one_ne_zero)
              (hφ_cd.differentiable (by norm_num) 1)
            by_contra hg_ne
            have hex : ∃ x₀ ∈ Ω, φ (x₀ 0) ≠ 0 := by
              by_contra! hall
              exact hg_ne (funext fun ⟨x, hx⟩ ↦ by
                rw [hg ⟨x, hx⟩, Pi.zero_apply, ← lift1D_unlift1D ψ, lift1D_apply,
                  hφ_eq (Ioo_subset_Icc_self (mem_openInterval1D_iff.mp hx))]
                exact hall x hx)
            obtain ⟨x₀, hx₀, hx₀_ne⟩ := hex
            exact SturmLiouville.not_isRobinEigenvalue1D_zero zero_lt_one zero_lt_one hd_pos
              ((SturmLiouville.isRobinEigenvalue1D_iff 1 1 d 0 0).mpr
                ⟨φ, (SturmLiouville.isRobinEigenpair1D_iff 1 1 d 0 0 φ).mpr
                  ⟨hφ_cd, fun s _ ↦ hφ_ode s,
                    by rw [← hφ_eq ⟨le_rfl, zero_le_one⟩, ← hde0]; exact hψ_bc.1.2,
                    by rw [← hφ_eq ⟨zero_le_one, le_rfl⟩, ← hde1]; exact hψ_bc.2.2,
                    x₀ 0, Ioo_subset_Icc_self (mem_openInterval1D_iff.mp hx₀), hx₀_ne⟩⟩)
          intro g₁ hg₁ g₂ hg₂
          exact (hzero g₁ hg₁).trans (hzero g₂ hg₂).symm
        · refine robin_witness_mem_unique_or_discrete hd_pos fun g₁ hg₁ g₂ hg₂ hn₁ hn₂ ↦ ?_
          obtain ⟨ψ₁, hψ₁_adm, hψ₁_sol, hval₁⟩ := mem_auxNonlinearSolProfiles_iff.mp hg₁
          obtain ⟨ψ₂, hψ₂_adm, hψ₂_sol, hval₂⟩ := mem_auxNonlinearSolProfiles_iff.mp hg₂
          obtain ⟨hψ₁_cc, hψ₁_cd, hψ₁_bc, hψ₁_pde⟩ := (isAuxNonlinearEllipticSol_iff ..).mp hψ₁_sol
          obtain ⟨hψ₂_cc, hψ₂_cd, hψ₂_bc, hψ₂_pde⟩ := (isAuxNonlinearEllipticSol_iff ..).mp hψ₂_sol
          obtain ⟨u₁, hu₁_cd, hu₁_eq, hbc₁, hu₁_pde⟩ :=
            robin_witness_contDiff_extend hd_pos hψ₁_cc hψ₁_cd hψ₁_bc hψ₁_pde
          obtain ⟨u₂, hu₂_cd, hu₂_eq, hbc₂, hu₂_pde⟩ :=
            robin_witness_contDiff_extend hd_pos hψ₂_cc hψ₂_cd hψ₂_bc hψ₂_pde
          have hne_s : ∀ {g : Ω → ℝ} {ψ : EuclideanSpace ℝ (Fin 1) → ℝ} {u' : ℝ → ℝ}
              (hgval : ∀ x : Ω, g x = ψ x.1) (hu_eq : Set.EqOn (unlift1D ψ) u' (Icc 0 1))
              (hgn : g ≠ 0), ∃ s₀ ∈ Ioo 0 1, u' s₀ ≠ 0 := by
            intro g ψ u' hgval hu_eq hgn
            by_contra! hall
            apply hgn; ext ⟨x, hx⟩
            rw [hgval ⟨x, hx⟩, Pi.zero_apply, ← lift1D_unlift1D ψ, lift1D_apply,
              hu_eq (Ioo_subset_Icc_self (mem_openInterval1D_iff.mp hx))]
            exact hall (x 0) (mem_openInterval1D_iff.mp hx)
          have hnn₁ : ∀ s ∈ Icc 0 1, 0 ≤ u₁ s := fun s hs ↦ by
            rw [← hu₁_eq hs, unlift1D_apply]
            exact (hψ₁_adm _ (by rw [closure_openInterval1D zero_lt_one]; simpa using hs)).1
          have hnn₂ : ∀ s ∈ Icc 0 1, 0 ≤ u₂ s := fun s hs ↦ by
            rw [← hu₂_eq hs, unlift1D_apply]
            exact (hψ₂_adm _ (by rw [closure_openInterval1D zero_lt_one]; simpa using hs)).1
          have hpos₁ := robin_witness_pos_of_nonneg hd_pos hu₁_cd hnn₁ hbc₁.1 hbc₁.2 hu₁_pde
            (hne_s hval₁ hu₁_eq hn₁)
          have hpos₂ := robin_witness_pos_of_nonneg hd_pos hu₂_cd hnn₂ hbc₂.1 hbc₂.2 hu₂_pde
            (hne_s hval₂ hu₂_eq hn₂)
          have heq_u := robin_witness_picone_unique hd_pos hb_pos hu₁_cd hu₂_cd hpos₁ hpos₂ hbc₁
            hbc₂ hu₁_pde hu₂_pde
          ext ⟨x, hx⟩
          have hx_cc : x 0 ∈ Icc 0 1 := Ioo_subset_Icc_self (mem_openInterval1D_iff.mp hx)
          rw [hval₁ ⟨x, hx⟩, hval₂ ⟨x, hx⟩, ← lift1D_unlift1D ψ₁, ← lift1D_unlift1D ψ₂,
            lift1D_apply, lift1D_apply, hu₁_eq hx_cc, hu₂_eq hx_cc, heq_u (x 0) hx_cc]
    exact (mem_nonlinearContinuousSet_iff.mp hp).elim fun _ hrest ↦
      hnot_cont.elim (fun hR ↦ False.elim (hrest.1 hR)) (fun hAI ↦ False.elim (hrest.2 hAI))
  let p : ℝ → ℝ := fun s ↦ 1 + s - s ^ 2
  have hp_cd : ContDiff ℝ 2 p :=
    (contDiff_const.add contDiff_id).sub (contDiff_id.pow 2)
  have hp_ge : ∀ s ∈ Icc 0 1, 1 ≤ p s := fun s hs ↦ robin_witness_poly_ge_one hs
  have hp_le : ∀ s ∈ Icc 0 1, p s ≤ 2 := fun s hs ↦ by dsimp [p]; nlinarith [hs.1, hs.2]
  have hcont_u : ContinuousOn (Function.uncurry u) (closure Ω ×ˢ Ico 0 1) := by
    have hfn : Function.uncurry u = fun q : EuclideanSpace ℝ (Fin 1) × ℝ ↦
        p (euclideanFin1EquivReal q.1) / (1 + q.2) :=
      funext fun q ↦ by simp only [u, p, euclideanFin1EquivReal_apply]; rfl
    rw [hfn]
    exact ((hp_cd.continuous.comp (euclideanFin1EquivReal.continuous.comp
      continuous_fst)).continuousOn).div (continuous_const.add continuous_snd).continuousOn
      fun q hq ↦ by linarith [hq.2.1]
  have hp_d1 : ∀ s : ℝ, HasDerivAt p (1 - 2 * s) s := fun s ↦ by
    have hd := ((hasDerivAt_const s (1 : ℝ)).add (hasDerivAt_id' s)).sub
      ((hasDerivAt_id' s).pow 2)
    exact hd.congr_deriv (by ring)
  have hp_d2 : ∀ s : ℝ, iteratedDeriv 2 p s = -2 := fun s ↦ by
    rw [iteratedDeriv_succ, iteratedDeriv_one, show deriv p = fun r ↦ 1 - 2 * r from
      funext fun r ↦ (hp_d1 r).deriv]
    exact (((hasDerivAt_const s (1 : ℝ)).sub ((hasDerivAt_id' s).const_mul 2)).congr_deriv
      (by ring)).deriv
  have hsol : IsNonlinearRDSol Ω 1 bc f 1 1 u₀ u := by
    rw [isNonlinearRDSol_iff]
    have hslice_eq : ∀ t : ℝ, (fun x : EuclideanSpace ℝ (Fin 1) ↦ u x t) =
        lift1D ((1 + t)⁻¹ • p) := fun t ↦ by
      ext x; simp [u, p, lift1D_apply, div_eq_inv_mul]
    refine ⟨hcont_u, fun t _ ↦ ?_, fun x hx t ht ↦ ?_, fun t ht ↦ ?_, fun x _ ↦ ?_⟩
    · have hcd_t : ContDiff ℝ 2 (lift1D ((1 + t)⁻¹ • p)) :=
        contDiff_lift1D_iff.mpr (hp_cd.const_smul (1 + t)⁻¹)
      rw [hslice_eq t]
      exact ⟨hcd_t.continuous.continuousOn, hcd_t.contDiffOn⟩
    · have hden : 1 + t ≠ 0 := by linarith [ht.1]
      have hderiv_t : HasDerivAt (u x) (-(1 + x 0 - x 0 ^ 2) / (1 + t) ^ 2) t := by
        have hd := (hasDerivAt_const t (1 + x 0 - x 0 ^ 2)).div
          ((hasDerivAt_id' t).const_add 1) hden
        exact hd.congr_deriv (by ring)
      have hlap_t : Δ (fun y ↦ u y t) x = -2 / (1 + t) := by
        have hop := ellipticOp_param1D_lift1D 1 0 0 ((1 + t)⁻¹ • p) x
        have hdrift : (param1D 1 0 0).2.1 = 0 := by
          ext i; fin_cases i; exact param1D_drift_zero 1 0 0 0
        rw [← hslice_eq t, ellipticOp_apply, param1D_fst, hdrift, param1D_growth,
          SturmLiouville.advDiffOp1D_fun_smul 1 0 0 _ hp_cd.contDiffAt,
          SturmLiouville.advDiffOp1D_apply] at hop
        simp only [one_mul, inner_zero_left, add_zero, zero_mul] at hop
        rw [hop, hp_d2 (x 0)]; ring
      have hp_pos : 0 < 1 + x 0 - x 0 ^ 2 :=
        zero_lt_one.trans_le (hp_ge (x 0) (Ioo_subset_Icc_self (mem_openInterval1D_iff.mp hx)))
      refine hderiv_t.congr_deriv ?_
      rw [hlap_t]; dsimp [u, f]; field_simp [hden, hp_pos.ne']; ring
    · have hden : 1 + t ≠ 0 := by linarith [ht.1]
      dsimp only [bc]
      rw [hslice_eq t]
      refine (robinBC_outward_lift1D_iff_of_diff zero_lt_one 1 (φ := (1 + t)⁻¹ • p)
        ((hp_cd.const_smul (1 + t)⁻¹).differentiable (by norm_num) 0)
        ((hp_cd.const_smul (1 + t)⁻¹).differentiable (by norm_num) 1)).mpr ?_
      have hd_sm : ∀ s : ℝ, deriv ((1 + t)⁻¹ • p) s = (1 + t)⁻¹ * (1 - 2 * s) := fun s ↦
        (((hp_d1 s).const_mul (1 + t)⁻¹).congr_deriv rfl).deriv
      rw [hd_sm 0, hd_sm 1]
      simp only [Pi.smul_apply, smul_eq_mul, p]
      constructor <;> ring
    · refine ⟨by simp [u, u₀], ?_⟩
      exact (continuousAt_const.div (continuousAt_const.add continuousAt_id)
        (by norm_num)).continuousWithinAt
  have hadm : ∀ t ∈ Ioo 0 1, (fun x ↦ u x t) ∈ adm := by
    intro t ht x hx
    rw [closure_openInterval1D zero_lt_one] at hx
    have hpx1 := hp_ge (x 0) hx
    have hpx2 := hp_le (x 0) hx
    have hden_pos : 0 < 1 + t := by linarith [ht.1]
    refine ⟨div_nonneg (by linarith) hden_pos.le,
      (div_le_iff₀ hden_pos).mpr (by nlinarith [ht.1, hpx2])⟩
  have hut : ∃ x₀ ∈ Ω, ∃ t₀ ∈ Ioo 0 1, deriv (u x₀) t₀ ≠ 0 := by
    let x₀ := euclideanFin1EquivReal.symm (1 / 2)
    have hx₀ : x₀ ∈ Ω := mem_openInterval1D_iff.mpr
      (by dsimp [x₀]; rw [euclideanFin1EquivReal_symm_apply]; constructor <;> norm_num)
    refine ⟨x₀, hx₀, 1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩
    have hd_t : HasDerivAt (u x₀) (-(1 + x₀ 0 - x₀ 0 ^ 2) / (1 + (1 / 2 : ℝ)) ^ 2) (1 / 2) :=
      ((hasDerivAt_const (1 / 2 : ℝ) (1 + x₀ 0 - x₀ 0 ^ 2)).div
        ((hasDerivAt_id' (1 / 2 : ℝ)).const_add 1) (by norm_num)).congr_deriv (by ring)
    rw [hd_t.deriv]
    simp [x₀]
    norm_num
  have heq : nonlinearContinuousSet Ω bc adm f = {(0, (0 : ℝ))} :=
    Set.Subset.antisymm hsub (Set.singleton_subset_iff.mpr
      (zero_mem_nonlinearContinuousSet_of_nonstationary hlin hsol hadm hut))
  exact ⟨hlin, hsub, heq, by norm_num, hsol, hadm, hut⟩

end Papers.arxiv_2411_17553
end
