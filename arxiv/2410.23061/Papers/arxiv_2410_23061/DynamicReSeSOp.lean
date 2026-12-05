module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mathias S Feinler, Bernadette N Hahn,
   "Learned RESESOP for solving inverse problems with inexact forward operator",
   arXiv:2410.23061, https://arxiv.org/abs/2410.23061, DOI:
   https://doi.org/10.1088/1361-6420/adef73. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_23061.HyperplaneStripe

/-!
# Dynamic Forward Models and Classical Kaczmarz-ReSeSOp

Formalization of Section 2.2 (`lines 306–367`) of Mathias S. Feinler and Bernadette N. Hahn,
*Learned RESESOP for solving inverse problems with inexact forward operator*
(`templateArxiv.tex`), modeling time-dependent forward operators in
dynamic imaging (MRI and CT with temporal motion deformation), subproblem decompositions with
individual model inexactness levels $\eta_i$, and the cyclic Kaczmarz-ReSeSOp iteration scheme
(Algorithm 1).

## Main declarations

- **Static and dynamic forward models (`lines 312–334`)**:
  - `ReSeSOp.staticTimeSlice`, `ReSeSOp.mriStaticSubop`, `ReSeSOp.ctStaticSubop`,
    `ReSeSOp.dynamicForwardFunApply`, `ReSeSOp.dynamicSubop`,
    `ReSeSOp.dynamicSubop_eq_static_of_id`, `ReSeSOp.norm_dynamicSubop_sub_static_le`.
- **Subproblem decomposition & local inexactness (`lines 341–343`)**:
  - `ReSeSOp.jointSolutionSet`, `ReSeSOp.jointBddSolutionSet`,
    `ReSeSOp.jointBddSolutionSet_subset_bddSolutionSet`,
    `ReSeSOp.mem_jointBddSolutionSet_iff_forall_mem_bddSolutionSet`,
    `ReSeSOp.jointBddSolutionSet_subset_stripe`.
- **Classical Kaczmarz-ReSeSOp (`lines 346–360`, Algorithm 1)**:
  - `ReSeSOp.kaczmarzReSeSOpSubstep`, `ReSeSOp.kaczmarzReSeSOpSubstep_eq_simplified`,
    `ReSeSOp.kaczmarzReSeSOpTrace`, `ReSeSOp.kaczmarzReSeSOpSweep`,
    `ReSeSOp.kaczmarzReSeSOpIter`, `ReSeSOp.kaczmarzReSeSOpSweep_fejer_sq`,
    `ReSeSOp.kaczmarzReSeSOpSweep_norm_sub_sq_lt`.
  - `ReSeSOp.kaczmarzProjStripeSubstep`, `ReSeSOp.kaczmarzProjStripeTrace`,
    `ReSeSOp.kaczmarzProjStripeSweep`, `ReSeSOp.kaczmarzProjStripeSweep_fejer_sq`.
- **Non-vacuity witness**:
  - `ReSeSOp.exists_nontrivial_kaczmarzReSeSOp_strict_witness`.

## Source correspondence

Formalizes `templateArxiv.tex`, Section 2.2 (`lines 306–367`):
- Time-sliced static forward model $\mathcal{A}_t^{\mathrm{stat}} f(\cdot) :=
  \mathcal{A}^{\mathrm{stat}} f(t, \cdot)$ (`lines 312–316`): `ReSeSOp.staticTimeSlice`.
- Dynamic MRI static suboperator $\mathcal{A}_{t,c}^{\mathrm{stat}}[\cdot] :=
  M_t \mathcal{F}[S_c \cdot]$ (`\eqref{eq:MRI_forward}`, `line 319`): `ReSeSOp.mriStaticSubop`.
- Dynamic CT static suboperator $\mathcal{A}_t^{\mathrm{stat}}[\cdot] := M_t \mathcal{R}[\cdot]$
  (`\eqref{eq:CT_forward}`, `line 324`): `ReSeSOp.ctStaticSubop`.
- Dynamic forward operator $\mathcal{A} s(t, \nu) := \mathcal{A}^{\mathrm{stat}}[s \circ
  \Gamma(t, \cdot)](t, \nu)$ (`lines 332–334`): `ReSeSOp.dynamicForwardFunApply` and
  bounded-linear composition `ReSeSOp.dynamicSubop`.
- Subproblems $\mathcal{A}_i s = y_i$ and local inexactness bounds
  $\|\mathcal{A}_i - \mathcal{A}_i^\eta\| \le \eta_i$ (`lines 341–343`):
  `ReSeSOp.jointSolutionSet`, `ReSeSOp.jointBddSolutionSet`,
  `ReSeSOp.jointBddSolutionSet_subset_stripe`.
- Classical Kaczmarz-ReSeSOp sweep (`\label{alg:classical_ReSeSOp}`, `lines 346–360`):
  `ReSeSOp.kaczmarzReSeSOpSubstep`, `ReSeSOp.kaczmarzReSeSOpTrace`,
  `ReSeSOp.kaczmarzReSeSOpSweep`, `ReSeSOp.kaczmarzReSeSOpSweep_fejer_sq`,
  `ReSeSOp.kaczmarzReSeSOpSweep_norm_sub_sq_lt` (correcting the symbol typo `g_i^\delta` at
  `line 356` to $y_i^\delta$ from `line 354`).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Metric Set
open scoped InnerProductSpace RealInnerProductSpace BigOperators

namespace Papers.arxiv_2410_23061

namespace ReSeSOp

/-! ### Static and dynamic forward models -/

section ForwardModels

/-- Time slice `\mathcal{A}_t^{\mathrm{stat}} f := \mathcal{A}^{\mathrm{stat}} f t` of a
space-time forward operator `A_stat : X → T → Y_t`. -/
def staticTimeSlice {X T Y_t : Type*} (A_stat : X → T → Y_t) (t : T) (f : X) : Y_t :=
  A_stat f t

/-- Definitional characterization of `ReSeSOp.staticTimeSlice`. -/
theorem staticTimeSlice_def {X T Y_t : Type*} (A_stat : X → T → Y_t) (t : T) :
    staticTimeSlice A_stat t = fun f ↦ A_stat f t :=
  rfl

@[simp, grind =]
theorem staticTimeSlice_apply {X T Y_t : Type*} (A_stat : X → T → Y_t) (t : T) (f : X) :
    staticTimeSlice A_stat t f = A_stat f t :=
  rfl

/-- Static MRI forward suboperator `\mathcal{A}_{t, c}^{\mathrm{stat}} = M_t \circ \mathcal{F}
\circ S_c` (`\eqref{eq:MRI_forward}`). -/
def mriStaticSubop {𝕜 X K Y : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [NormedAddCommGroup K] [NormedSpace 𝕜 K] [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
    (M_t : K →L[𝕜] Y) (F : X →L[𝕜] K) (S_c : X →L[𝕜] X) : X →L[𝕜] Y :=
  M_t.comp (F.comp S_c)

/-- Definitional characterization of `ReSeSOp.mriStaticSubop`. -/
theorem mriStaticSubop_def {𝕜 X K Y : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [NormedAddCommGroup K] [NormedSpace 𝕜 K] [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
    (M_t : K →L[𝕜] Y) (F : X →L[𝕜] K) (S_c : X →L[𝕜] X) :
    mriStaticSubop M_t F S_c = M_t.comp (F.comp S_c) :=
  rfl

@[simp, grind =]
theorem mriStaticSubop_apply {𝕜 X K Y : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [NormedAddCommGroup K] [NormedSpace 𝕜 K] [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
    (M_t : K →L[𝕜] Y) (F : X →L[𝕜] K) (S_c : X →L[𝕜] X) (f : X) :
    mriStaticSubop M_t F S_c f = M_t (F (S_c f)) :=
  rfl

/-- Static CT forward suboperator `\mathcal{A}_t^{\mathrm{stat}} = M_t \circ \mathcal{R}`
(`\eqref{eq:CT_forward}`). -/
def ctStaticSubop {𝕜 X S Y : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [NormedAddCommGroup S] [NormedSpace 𝕜 S] [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
    (M_t : S →L[𝕜] Y) (R : X →L[𝕜] S) : X →L[𝕜] Y :=
  M_t.comp R

/-- Definitional characterization of `ReSeSOp.ctStaticSubop`. -/
theorem ctStaticSubop_def {𝕜 X S Y : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [NormedAddCommGroup S] [NormedSpace 𝕜 S] [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
    (M_t : S →L[𝕜] Y) (R : X →L[𝕜] S) :
    ctStaticSubop M_t R = M_t.comp R :=
  rfl

@[simp, grind =]
theorem ctStaticSubop_apply {𝕜 X S Y : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [NormedAddCommGroup S] [NormedSpace 𝕜 S] [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
    (M_t : S →L[𝕜] Y) (R : X →L[𝕜] S) (f : X) :
    ctStaticSubop M_t R f = M_t (R f) :=
  rfl

/-- Function-space dynamic forward evaluation
`\mathcal{A} s(t, \nu) := \mathcal{A}_t^{\mathrm{stat}}[s \circ \Gamma(t, \cdot)](\nu)`
for a reference configuration `s : Ω → V` and time-dependent deformation `Γ : T → Ω → Ω`. -/
def dynamicForwardFunApply {T Ω V Ω_Y Y : Type*}
    (A_stat : T → (Ω → V) → Ω_Y → Y) (Γ : T → Ω → Ω) (s : Ω → V) (t : T) (ν : Ω_Y) : Y :=
  A_stat t (fun x ↦ s (Γ t x)) ν

/-- Definitional characterization of `ReSeSOp.dynamicForwardFunApply`. -/
theorem dynamicForwardFunApply_def {T Ω V Ω_Y Y : Type*}
    (A_stat : T → (Ω → V) → Ω_Y → Y) (Γ : T → Ω → Ω) (s : Ω → V) (t : T) (ν : Ω_Y) :
    dynamicForwardFunApply A_stat Γ s t ν = A_stat t (fun x ↦ s (Γ t x)) ν :=
  rfl

@[simp, grind =]
theorem dynamicForwardFunApply_apply {T Ω V Ω_Y Y : Type*}
    (A_stat : T → (Ω → V) → Ω_Y → Y) (Γ : T → Ω → Ω) (s : Ω → V) (t : T) (ν : Ω_Y) :
    dynamicForwardFunApply A_stat Γ s t ν = A_stat t (fun x ↦ s (Γ t x)) ν :=
  rfl

/-- Under zero motion (`Γ t = id`), `dynamicForwardFunApply` reduces to static evaluation. -/
theorem dynamicForwardFunApply_eq_static_of_id {T Ω V Ω_Y Y : Type*}
    (A_stat : T → (Ω → V) → Ω_Y → Y) {Γ : T → Ω → Ω} {t : T} (hΓ : Γ t = id)
    (s : Ω → V) (ν : Ω_Y) :
    dynamicForwardFunApply A_stat Γ s t ν = A_stat t s ν := by
  simp [dynamicForwardFunApply_apply, hΓ]

/-- Bounded-linear dynamic forward suboperator `\mathcal{A}_t = \mathcal{A}_t^{\mathrm{stat}}
\circ W_t` combining a static time-slice operator `A_stat t` with a linear motion/warp operator
`W t`. -/
def dynamicSubop {𝕜 T X Y : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
    (A_stat : T → X →L[𝕜] Y) (W : T → X →L[𝕜] X) (t : T) : X →L[𝕜] Y :=
  (A_stat t).comp (W t)

/-- Definitional characterization of `ReSeSOp.dynamicSubop`. -/
theorem dynamicSubop_def {𝕜 T X Y : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
    (A_stat : T → X →L[𝕜] Y) (W : T → X →L[𝕜] X) (t : T) :
    dynamicSubop A_stat W t = (A_stat t).comp (W t) :=
  rfl

@[simp, grind =]
theorem dynamicSubop_apply {𝕜 T X Y : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
    (A_stat : T → X →L[𝕜] Y) (W : T → X →L[𝕜] X) (t : T) (s : X) :
    dynamicSubop A_stat W t s = A_stat t (W t s) :=
  rfl

/-- Under zero motion (`W t = ContinuousLinearMap.id 𝕜 X`), the dynamic suboperator coincides
with the static operator `A_stat t`. -/
theorem dynamicSubop_eq_static_of_id {𝕜 T X Y : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
    (A_stat : T → X →L[𝕜] Y) {W : T → X →L[𝕜] X} {t : T}
    (hW : W t = ContinuousLinearMap.id 𝕜 X) :
    dynamicSubop A_stat W t = A_stat t := by
  rw [dynamicSubop_def, hW, ContinuousLinearMap.comp_id]

/-- Operator-norm deviation bound between the dynamic suboperator `dynamicSubop A_stat W t` and
its static approximation `A_stat t`. -/
theorem norm_dynamicSubop_sub_static_le {𝕜 T X Y : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
    (A_stat : T → X →L[𝕜] Y) (W : T → X →L[𝕜] X) (t : T) :
    ‖dynamicSubop A_stat W t - A_stat t‖ ≤
      ‖A_stat t‖ * ‖W t - ContinuousLinearMap.id 𝕜 X‖ := by
  have hcomp : dynamicSubop A_stat W t - A_stat t =
      (A_stat t).comp (W t - ContinuousLinearMap.id 𝕜 X) := by
    ext s
    simp [dynamicSubop_apply]
  rw [hcomp]
  exact ContinuousLinearMap.opNorm_comp_le _ _

end ForwardModels

/-! ### Subproblem decomposition and local inexactness -/

section Subproblems

variable {ι X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
variable [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

/-- Joint exact solution set `⋂ i, solutionSet (A i) (y i)` of a family of subproblems
`A i s = y i`. -/
def jointSolutionSet (A : ι → X →L[ℝ] Y) (y : ι → Y) : Set X :=
  ⋂ i, solutionSet (A i) (y i)

/-- Definitional characterization of `ReSeSOp.jointSolutionSet`. -/
theorem jointSolutionSet_def (A : ι → X →L[ℝ] Y) (y : ι → Y) :
    jointSolutionSet A y = ⋂ i, solutionSet (A i) (y i) :=
  rfl

@[simp, grind =]
theorem mem_jointSolutionSet_iff {A : ι → X →L[ℝ] Y} {y : ι → Y} {s : X} :
    s ∈ jointSolutionSet A y ↔ ∀ i, A i s = y i := by
  simp [jointSolutionSet_def]

/-- Joint bounded solution set `jointSolutionSet A y ∩ Metric.ball 0 ρ` inside the open ball of
radius `ρ` centered at `0`. -/
def jointBddSolutionSet (A : ι → X →L[ℝ] Y) (y : ι → Y) (ρ : ℝ) : Set X :=
  jointSolutionSet A y ∩ Metric.ball 0 ρ

/-- Definitional characterization of `ReSeSOp.jointBddSolutionSet`. -/
theorem jointBddSolutionSet_def (A : ι → X →L[ℝ] Y) (y : ι → Y) (ρ : ℝ) :
    jointBddSolutionSet A y ρ = jointSolutionSet A y ∩ Metric.ball 0 ρ :=
  rfl

@[simp, grind =]
theorem mem_jointBddSolutionSet_iff {A : ι → X →L[ℝ] Y} {y : ι → Y} {ρ : ℝ} {s : X} :
    s ∈ jointBddSolutionSet A y ρ ↔ (∀ i, A i s = y i) ∧ ‖s‖ < ρ := by
  simp [jointBddSolutionSet_def, Metric.mem_ball, dist_zero_right]

/-- Every element of `jointBddSolutionSet A y ρ` belongs to the `i`-th bounded solution set
`bddSolutionSet (A i) (y i) ρ`. -/
theorem jointBddSolutionSet_subset_bddSolutionSet (A : ι → X →L[ℝ] Y) (y : ι → Y)
    (ρ : ℝ) (i : ι) :
    jointBddSolutionSet A y ρ ⊆ bddSolutionSet (A i) (y i) ρ := by
  intro z hz
  rw [mem_jointBddSolutionSet_iff] at hz
  rw [mem_bddSolutionSet_iff]
  exact ⟨hz.1 i, hz.2⟩

/-- On a nonempty index type `ι`, membership in `jointBddSolutionSet A y ρ` is equivalent to
membership in `bddSolutionSet (A i) (y i) ρ` for every `i : ι`. -/
theorem mem_jointBddSolutionSet_iff_forall_mem_bddSolutionSet [Nonempty ι]
    {A : ι → X →L[ℝ] Y} {y : ι → Y} {ρ : ℝ} {z : X} :
    z ∈ jointBddSolutionSet A y ρ ↔ ∀ i, z ∈ bddSolutionSet (A i) (y i) ρ := by
  simp only [mem_jointBddSolutionSet_iff, mem_bddSolutionSet_iff, forall_and]
  exact and_congr_right fun _ ↦ (forall_const ι).symm

/-- Local stripe containment for subproblem `i`: if `0 ≤ η i`, `‖A i - A_eta i‖ ≤ η i`, and
`‖y i - y_delta i‖ ≤ δ`, then `jointBddSolutionSet A y ρ` is contained in the stripe
`H((A_eta i)^* w_i, ⟪w_i, y_delta i⟫_ℝ, (δ + η i * ρ) * ‖w_i‖)` for every `w_i ∈ Y`. -/
theorem jointBddSolutionSet_subset_stripe [CompleteSpace X] [CompleteSpace Y]
    {A A_eta : ι → X →L[ℝ] Y}
    {y y_delta : ι → Y} {ρ δ : ℝ} {η : ι → ℝ} (i : ι)
    (hη : 0 ≤ η i) (hA : ‖A i - A_eta i‖ ≤ η i) (hy : ‖y i - y_delta i‖ ≤ δ)
    (w_i : Y) :
    jointBddSolutionSet A y ρ ⊆
      stripe ((A_eta i).adjoint w_i) ⟪w_i, y_delta i⟫_ℝ ((δ + η i * ρ) * ‖w_i‖) :=
  (jointBddSolutionSet_subset_bddSolutionSet A y ρ i).trans
    (bddSolutionSet_subset_stripe hη hA hy w_i)

end Subproblems

/-! ### Classical Kaczmarz-ReSeSOp (Algorithm 1) -/

section ClassicalKaczmarzReSeSOp

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
variable [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

/-- Single inner Kaczmarz-ReSeSOp substep using the residual search direction
`w = A_eta s - y_delta`. -/
def kaczmarzReSeSOpSubstep (A_eta : X →L[ℝ] Y) (y_delta : Y) (δ η ρ : ℝ) (s : X) : X :=
  resesopStep A_eta y_delta δ η ρ (A_eta s - y_delta) s

/-- Definitional characterization of `ReSeSOp.kaczmarzReSeSOpSubstep`. -/
theorem kaczmarzReSeSOpSubstep_def (A_eta : X →L[ℝ] Y) (y_delta : Y) (δ η ρ : ℝ) :
    kaczmarzReSeSOpSubstep A_eta y_delta δ η ρ =
      fun s ↦ resesopStep A_eta y_delta δ η ρ (A_eta s - y_delta) s :=
  rfl

@[simp, grind =]
theorem kaczmarzReSeSOpSubstep_apply (A_eta : X →L[ℝ] Y) (y_delta : Y) (δ η ρ : ℝ) (s : X) :
    kaczmarzReSeSOpSubstep A_eta y_delta δ η ρ s =
      resesopStep A_eta y_delta δ η ρ (A_eta s - y_delta) s :=
  rfl

/-- Simplified norm-residual form of `kaczmarzReSeSOpSubstep`. -/
theorem kaczmarzReSeSOpSubstep_eq_simplified (A_eta : X →L[ℝ] Y) (y_delta : Y)
    (δ η ρ : ℝ) (s : X) :
    kaczmarzReSeSOpSubstep A_eta y_delta δ η ρ s =
      resesopSimplifiedStep A_eta y_delta δ η ρ s :=
  resesopStep_eq_simplified A_eta y_delta δ η ρ s

/-- Fejér monotonicity in squared norm for a single `kaczmarzReSeSOpSubstep` when
`δ + η * ρ ≤ ‖A_eta s - y_delta‖` and `z ∈ bddSolutionSet A y ρ`. -/
theorem kaczmarzReSeSOpSubstep_fejer_sq {A A_eta : X →L[ℝ] Y} {y y_delta : Y} {ρ η δ : ℝ}
    (hρ : 0 < ρ) (hη : 0 ≤ η) (hδ : 0 ≤ δ) (hA : ‖A - A_eta‖ ≤ η) (hy : ‖y - y_delta‖ ≤ δ)
    {s : X} (hs : δ + η * ρ ≤ ‖A_eta s - y_delta‖) {z : X} (hz : z ∈ bddSolutionSet A y ρ) :
    ‖kaczmarzReSeSOpSubstep A_eta y_delta δ η ρ s - z‖ ^ 2 +
        ‖kaczmarzReSeSOpSubstep A_eta y_delta δ η ρ s - s‖ ^ 2 ≤
      ‖s - z‖ ^ 2 :=
  resesopStep_residual_fejer_sq hρ hη hδ hA hy hs hz

/-- Strict squared-distance decrease for `kaczmarzReSeSOpSubstep` when
`δ + η * ρ < ‖A_eta s - y_delta‖` and `z ∈ bddSolutionSet A y ρ`. -/
theorem kaczmarzReSeSOpSubstep_norm_sub_sq_lt {A A_eta : X →L[ℝ] Y} {y y_delta : Y} {ρ η δ : ℝ}
    (hρ : 0 < ρ) (hη : 0 ≤ η) (hδ : 0 ≤ δ) (hA : ‖A - A_eta‖ ≤ η) (hy : ‖y - y_delta‖ ≤ δ)
    {s z : X} (hs : δ + η * ρ < ‖A_eta s - y_delta‖) (hz : z ∈ bddSolutionSet A y ρ) :
    ‖kaczmarzReSeSOpSubstep A_eta y_delta δ η ρ s - z‖ ^ 2 < ‖s - z‖ ^ 2 := by
  rw [kaczmarzReSeSOpSubstep_eq_simplified]
  exact resesopSimplifiedStep_norm_sub_sq_lt hρ hη hδ hA hy hs hz

/-- Intermediate iterate sequence `(\tilde{s}_1, \dots, \tilde{s}_{N+1})` (0-indexed as
`Fin (N + 1) → X`) generated during one full cyclic Kaczmarz-ReSeSOp sweep starting at `s₀`. -/
def kaczmarzReSeSOpTrace (N : ℕ) (A_eta : Fin N → X →L[ℝ] Y) (y_delta : Fin N → Y)
    (δ : ℝ) (η : Fin N → ℝ) (ρ : ℝ) (s₀ : X) (j : Fin (N + 1)) : X :=
  Nat.rec s₀
    (fun k prev ↦
      if hk : k < N then
        kaczmarzReSeSOpSubstep (A_eta ⟨k, hk⟩) (y_delta ⟨k, hk⟩) δ (η ⟨k, hk⟩) ρ prev
      else prev)
    j.1

/-- Definitional characterization of `ReSeSOp.kaczmarzReSeSOpTrace`. -/
theorem kaczmarzReSeSOpTrace_def (N : ℕ) (A_eta : Fin N → X →L[ℝ] Y) (y_delta : Fin N → Y)
    (δ : ℝ) (η : Fin N → ℝ) (ρ : ℝ) (s₀ : X) :
    kaczmarzReSeSOpTrace N A_eta y_delta δ η ρ s₀ = fun j ↦
      Nat.rec s₀
        (fun k prev ↦
          if hk : k < N then
            kaczmarzReSeSOpSubstep (A_eta ⟨k, hk⟩) (y_delta ⟨k, hk⟩) δ (η ⟨k, hk⟩) ρ prev
          else prev)
        j.1 :=
  rfl

@[simp, grind =]
theorem kaczmarzReSeSOpTrace_zero (N : ℕ) (A_eta : Fin N → X →L[ℝ] Y) (y_delta : Fin N → Y)
    (δ : ℝ) (η : Fin N → ℝ) (ρ : ℝ) (s₀ : X) :
    kaczmarzReSeSOpTrace N A_eta y_delta δ η ρ s₀ 0 = s₀ :=
  rfl

@[simp, grind =]
theorem kaczmarzReSeSOpTrace_succ {N : ℕ} (A_eta : Fin N → X →L[ℝ] Y) (y_delta : Fin N → Y)
    (δ : ℝ) (η : Fin N → ℝ) (ρ : ℝ) (s₀ : X) (i : Fin N) :
    kaczmarzReSeSOpTrace N A_eta y_delta δ η ρ s₀ i.succ =
      kaczmarzReSeSOpSubstep (A_eta i) (y_delta i) δ (η i) ρ
        (kaczmarzReSeSOpTrace N A_eta y_delta δ η ρ s₀ i.castSucc) := by
  simp [kaczmarzReSeSOpTrace, i.isLt]

/-- Output `s^{(k+1)} := \tilde{s}_{N+1}` of one complete cyclic Kaczmarz-ReSeSOp sweep starting
from `s₀`. -/
def kaczmarzReSeSOpSweep (N : ℕ) (A_eta : Fin N → X →L[ℝ] Y) (y_delta : Fin N → Y)
    (δ : ℝ) (η : Fin N → ℝ) (ρ : ℝ) (s₀ : X) : X :=
  kaczmarzReSeSOpTrace N A_eta y_delta δ η ρ s₀ (Fin.last N)

/-- Definitional characterization of `ReSeSOp.kaczmarzReSeSOpSweep`. -/
theorem kaczmarzReSeSOpSweep_def (N : ℕ) (A_eta : Fin N → X →L[ℝ] Y) (y_delta : Fin N → Y)
    (δ : ℝ) (η : Fin N → ℝ) (ρ : ℝ) :
    kaczmarzReSeSOpSweep N A_eta y_delta δ η ρ =
      fun s₀ ↦ kaczmarzReSeSOpTrace N A_eta y_delta δ η ρ s₀ (Fin.last N) :=
  rfl

@[simp, grind =]
theorem kaczmarzReSeSOpSweep_apply (N : ℕ) (A_eta : Fin N → X →L[ℝ] Y) (y_delta : Fin N → Y)
    (δ : ℝ) (η : Fin N → ℝ) (ρ : ℝ) (s₀ : X) :
    kaczmarzReSeSOpSweep N A_eta y_delta δ η ρ s₀ =
      kaczmarzReSeSOpTrace N A_eta y_delta δ η ρ s₀ (Fin.last N) :=
  rfl

/-- With `N = 0` subproblems, a Kaczmarz-ReSeSOp sweep returns its input unchanged. -/
theorem kaczmarzReSeSOpSweep_zero (A_eta : Fin 0 → X →L[ℝ] Y) (y_delta : Fin 0 → Y)
    (δ : ℝ) (η : Fin 0 → ℝ) (ρ : ℝ) (s₀ : X) :
    kaczmarzReSeSOpSweep 0 A_eta y_delta δ η ρ s₀ = s₀ :=
  rfl

/-- `k`-th outer iterate `s^{(k)}` obtained by applying `kaczmarzReSeSOpSweep` `k` times to `s₀`. -/
def kaczmarzReSeSOpIter (N : ℕ) (A_eta : Fin N → X →L[ℝ] Y) (y_delta : Fin N → Y)
    (δ : ℝ) (η : Fin N → ℝ) (ρ : ℝ) (s₀ : X) (k : ℕ) : X :=
  (kaczmarzReSeSOpSweep N A_eta y_delta δ η ρ)^[k] s₀

/-- Definitional characterization of `ReSeSOp.kaczmarzReSeSOpIter`. -/
theorem kaczmarzReSeSOpIter_def (N : ℕ) (A_eta : Fin N → X →L[ℝ] Y) (y_delta : Fin N → Y)
    (δ : ℝ) (η : Fin N → ℝ) (ρ : ℝ) (s₀ : X) :
    kaczmarzReSeSOpIter N A_eta y_delta δ η ρ s₀ =
      fun k ↦ (kaczmarzReSeSOpSweep N A_eta y_delta δ η ρ)^[k] s₀ :=
  rfl

@[simp, grind =]
theorem kaczmarzReSeSOpIter_zero (N : ℕ) (A_eta : Fin N → X →L[ℝ] Y) (y_delta : Fin N → Y)
    (δ : ℝ) (η : Fin N → ℝ) (ρ : ℝ) (s₀ : X) :
    kaczmarzReSeSOpIter N A_eta y_delta δ η ρ s₀ 0 = s₀ :=
  rfl

@[simp, grind =]
theorem kaczmarzReSeSOpIter_succ (N : ℕ) (A_eta : Fin N → X →L[ℝ] Y) (y_delta : Fin N → Y)
    (δ : ℝ) (η : Fin N → ℝ) (ρ : ℝ) (s₀ : X) (k : ℕ) :
    kaczmarzReSeSOpIter N A_eta y_delta δ η ρ s₀ (k + 1) =
      kaczmarzReSeSOpSweep N A_eta y_delta δ η ρ
        (kaczmarzReSeSOpIter N A_eta y_delta δ η ρ s₀ k) :=
  Function.iterate_succ_apply' _ _ _

private lemma telescope_fin_succ_le {N : ℕ} (f : Fin (N + 1) → ℝ) (d : Fin N → ℝ)
    (h : ∀ i : Fin N, f i.succ + d i ≤ f i.castSucc) :
    f (Fin.last N) + ∑ i : Fin N, d i ≤ f 0 := by
  induction N with
  | zero =>
    simp
  | succ N ih =>
    rw [Fin.sum_univ_castSucc]
    have hprev := ih (fun j ↦ f j.castSucc) (fun i ↦ d i.castSucc) (fun i ↦ h i.castSucc)
    simp only [Fin.castSucc_zero] at hprev
    have hlast := h (Fin.last N)
    simp only [Fin.succ_last] at hlast
    linarith

/-- Telescoping Fejér monotonicity for a full cyclic Kaczmarz-ReSeSOp sweep: if `z` belongs to
`jointBddSolutionSet A y ρ` and every intermediate iterate `trace i.castSucc` lies on or outside
the `i`-th stripe (`δ + η i * ρ ≤ ‖A_eta i (trace i.castSucc) - y_delta i‖`), then the squared
distance to `z` decreases by at least the sum of squared substep displacements. -/
theorem kaczmarzReSeSOpSweep_fejer_sq {N : ℕ} {A A_eta : Fin N → X →L[ℝ] Y}
    {y y_delta : Fin N → Y} {ρ δ : ℝ} {η : Fin N → ℝ}
    (hρ : 0 < ρ) (hδ : 0 ≤ δ) (hη : ∀ i, 0 ≤ η i)
    (hA : ∀ i, ‖A i - A_eta i‖ ≤ η i) (hy : ∀ i, ‖y i - y_delta i‖ ≤ δ)
    {s₀ z : X} (hz : z ∈ jointBddSolutionSet A y ρ)
    (hs : ∀ i : Fin N,
      δ + η i * ρ ≤
        ‖A_eta i (kaczmarzReSeSOpTrace N A_eta y_delta δ η ρ s₀ i.castSucc) - y_delta i‖) :
    ‖kaczmarzReSeSOpSweep N A_eta y_delta δ η ρ s₀ - z‖ ^ 2 +
        ∑ i : Fin N,
          ‖kaczmarzReSeSOpTrace N A_eta y_delta δ η ρ s₀ i.succ -
            kaczmarzReSeSOpTrace N A_eta y_delta δ η ρ s₀ i.castSucc‖ ^ 2 ≤
      ‖s₀ - z‖ ^ 2 := by
  set tr := kaczmarzReSeSOpTrace N A_eta y_delta δ η ρ s₀
  rw [kaczmarzReSeSOpSweep_apply]
  refine telescope_fin_succ_le (fun j ↦ ‖tr j - z‖ ^ 2)
    (fun i ↦ ‖tr i.succ - tr i.castSucc‖ ^ 2) fun i ↦ ?_
  have hzi : z ∈ bddSolutionSet (A i) (y i) ρ :=
    jointBddSolutionSet_subset_bddSolutionSet A y ρ i hz
  simpa [tr, kaczmarzReSeSOpTrace_succ] using
    kaczmarzReSeSOpSubstep_fejer_sq hρ (hη i) hδ (hA i) (hy i) (hs i) hzi

/-- Strict squared-distance decrease across a Kaczmarz-ReSeSOp sweep whenever every substep
satisfies `δ + η i * ρ ≤ ‖A_eta i (trace i.castSucc) - y_delta i‖` and at least one substep `i₀`
satisfies the strict inequality `δ + η i₀ * ρ < ‖A_eta i₀ (trace i₀.castSucc) - y_delta i₀‖`. -/
theorem kaczmarzReSeSOpSweep_norm_sub_sq_lt {N : ℕ} {A A_eta : Fin N → X →L[ℝ] Y}
    {y y_delta : Fin N → Y} {ρ δ : ℝ} {η : Fin N → ℝ}
    (hρ : 0 < ρ) (hδ : 0 ≤ δ) (hη : ∀ i, 0 ≤ η i)
    (hA : ∀ i, ‖A i - A_eta i‖ ≤ η i) (hy : ∀ i, ‖y i - y_delta i‖ ≤ δ)
    {s₀ z : X} (hz : z ∈ jointBddSolutionSet A y ρ)
    (hs : ∀ i : Fin N,
      δ + η i * ρ ≤
        ‖A_eta i (kaczmarzReSeSOpTrace N A_eta y_delta δ η ρ s₀ i.castSucc) - y_delta i‖)
    {i₀ : Fin N}
    (hs_strict :
      δ + η i₀ * ρ <
        ‖A_eta i₀ (kaczmarzReSeSOpTrace N A_eta y_delta δ η ρ s₀ i₀.castSucc) - y_delta i₀‖) :
    ‖kaczmarzReSeSOpSweep N A_eta y_delta δ η ρ s₀ - z‖ ^ 2 < ‖s₀ - z‖ ^ 2 := by
  set tr := kaczmarzReSeSOpTrace N A_eta y_delta δ η ρ s₀
  have hfej := kaczmarzReSeSOpSweep_fejer_sq hρ hδ hη hA hy hz hs
  have hzi₀ : z ∈ bddSolutionSet (A i₀) (y i₀) ρ :=
    jointBddSolutionSet_subset_bddSolutionSet A y ρ i₀ hz
  have hlt_i₀ : ‖tr i₀.succ - z‖ ^ 2 < ‖tr i₀.castSucc - z‖ ^ 2 := by
    simpa [tr, kaczmarzReSeSOpTrace_succ] using
      kaczmarzReSeSOpSubstep_norm_sub_sq_lt hρ (hη i₀) hδ (hA i₀) (hy i₀) hs_strict hzi₀
  have hne : tr i₀.succ ≠ tr i₀.castSucc := by
    intro heq
    rw [heq] at hlt_i₀
    exact lt_irrefl _ hlt_i₀
  have hstep_pos : 0 < ‖tr i₀.succ - tr i₀.castSucc‖ ^ 2 :=
    sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne))
  have hsum_ge : ‖tr i₀.succ - tr i₀.castSucc‖ ^ 2 ≤
      ∑ i : Fin N, ‖tr i.succ - tr i.castSucc‖ ^ 2 :=
    Finset.single_le_sum (fun i _ ↦ sq_nonneg ‖tr i.succ - tr i.castSucc‖) (Finset.mem_univ i₀)
  linarith

/-- Unconditional stripe-projected Kaczmarz substep using the exact metric projection `projStripe`
onto `H((A_eta)^* w, ⟪w, y_delta⟫_ℝ, (δ + η * ρ) * ‖w‖)` with `w = A_eta s - y_delta`. -/
def kaczmarzProjStripeSubstep (A_eta : X →L[ℝ] Y) (y_delta : Y) (δ η ρ : ℝ) (s : X) : X :=
  let w := A_eta s - y_delta
  projStripe (A_eta.adjoint w) ⟪w, y_delta⟫_ℝ ((δ + η * ρ) * ‖w‖) s

/-- Definitional characterization of `ReSeSOp.kaczmarzProjStripeSubstep`. -/
theorem kaczmarzProjStripeSubstep_def (A_eta : X →L[ℝ] Y) (y_delta : Y) (δ η ρ : ℝ) :
    kaczmarzProjStripeSubstep A_eta y_delta δ η ρ = fun s ↦
      projStripe (A_eta.adjoint (A_eta s - y_delta)) ⟪A_eta s - y_delta, y_delta⟫_ℝ
        ((δ + η * ρ) * ‖A_eta s - y_delta‖) s :=
  rfl

@[simp, grind =]
theorem kaczmarzProjStripeSubstep_apply (A_eta : X →L[ℝ] Y) (y_delta : Y) (δ η ρ : ℝ) (s : X) :
    kaczmarzProjStripeSubstep A_eta y_delta δ η ρ s =
      projStripe (A_eta.adjoint (A_eta s - y_delta)) ⟪A_eta s - y_delta, y_delta⟫_ℝ
        ((δ + η * ρ) * ‖A_eta s - y_delta‖) s :=
  rfl

/-- Outside the stripe (`δ + η * ρ < ‖A_eta s - y_delta‖`), `kaczmarzReSeSOpSubstep` coincides
with `kaczmarzProjStripeSubstep`. -/
theorem kaczmarzReSeSOpSubstep_eq_projStripeSubstep (A_eta : X →L[ℝ] Y) (y_delta : Y)
    (δ η ρ : ℝ) {s : X} (hs : δ + η * ρ < ‖A_eta s - y_delta‖) :
    kaczmarzReSeSOpSubstep A_eta y_delta δ η ρ s =
      kaczmarzProjStripeSubstep A_eta y_delta δ η ρ s := by
  rw [kaczmarzReSeSOpSubstep_eq_simplified, kaczmarzProjStripeSubstep_apply]
  exact resesopSimplifiedStep_eq_projStripe hs

/-- Unconditional Fejér monotonicity in squared norm for `kaczmarzProjStripeSubstep` without any
outside-stripe assumption on `s`. -/
theorem kaczmarzProjStripeSubstep_fejer_sq {A A_eta : X →L[ℝ] Y} {y y_delta : Y} {ρ η δ : ℝ}
    (hη : 0 ≤ η) (hA : ‖A - A_eta‖ ≤ η) (hy : ‖y - y_delta‖ ≤ δ)
    (s : X) {z : X} (hz : z ∈ bddSolutionSet A y ρ) :
    ‖kaczmarzProjStripeSubstep A_eta y_delta δ η ρ s - z‖ ^ 2 +
        ‖kaczmarzProjStripeSubstep A_eta y_delta δ η ρ s - s‖ ^ 2 ≤
      ‖s - z‖ ^ 2 := by
  set w := A_eta s - y_delta
  rcases eq_or_ne (A_eta.adjoint w) 0 with hadj0 | hadjne
  · simp [kaczmarzProjStripeSubstep_apply, w, hadj0, projStripe_def]
  · have hstripe := bddSolutionSet_subset_stripe hη hA hy w hz
    rw [kaczmarzProjStripeSubstep_apply]
    exact projStripe_fejer_sq hadjne s hstripe

/-- Intermediate iterate sequence generated by applying `kaczmarzProjStripeSubstep` cyclically
across `Fin N`. -/
def kaczmarzProjStripeTrace (N : ℕ) (A_eta : Fin N → X →L[ℝ] Y) (y_delta : Fin N → Y)
    (δ : ℝ) (η : Fin N → ℝ) (ρ : ℝ) (s₀ : X) (j : Fin (N + 1)) : X :=
  Nat.rec s₀
    (fun k prev ↦
      if hk : k < N then
        kaczmarzProjStripeSubstep (A_eta ⟨k, hk⟩) (y_delta ⟨k, hk⟩) δ (η ⟨k, hk⟩) ρ prev
      else prev)
    j.1

/-- Definitional characterization of `ReSeSOp.kaczmarzProjStripeTrace`. -/
theorem kaczmarzProjStripeTrace_def (N : ℕ) (A_eta : Fin N → X →L[ℝ] Y) (y_delta : Fin N → Y)
    (δ : ℝ) (η : Fin N → ℝ) (ρ : ℝ) (s₀ : X) :
    kaczmarzProjStripeTrace N A_eta y_delta δ η ρ s₀ = fun j ↦
      Nat.rec s₀
        (fun k prev ↦
          if hk : k < N then
            kaczmarzProjStripeSubstep (A_eta ⟨k, hk⟩) (y_delta ⟨k, hk⟩) δ (η ⟨k, hk⟩) ρ prev
          else prev)
        j.1 :=
  rfl

@[simp, grind =]
theorem kaczmarzProjStripeTrace_zero (N : ℕ) (A_eta : Fin N → X →L[ℝ] Y) (y_delta : Fin N → Y)
    (δ : ℝ) (η : Fin N → ℝ) (ρ : ℝ) (s₀ : X) :
    kaczmarzProjStripeTrace N A_eta y_delta δ η ρ s₀ 0 = s₀ :=
  rfl

@[simp, grind =]
theorem kaczmarzProjStripeTrace_succ {N : ℕ} (A_eta : Fin N → X →L[ℝ] Y) (y_delta : Fin N → Y)
    (δ : ℝ) (η : Fin N → ℝ) (ρ : ℝ) (s₀ : X) (i : Fin N) :
    kaczmarzProjStripeTrace N A_eta y_delta δ η ρ s₀ i.succ =
      kaczmarzProjStripeSubstep (A_eta i) (y_delta i) δ (η i) ρ
        (kaczmarzProjStripeTrace N A_eta y_delta δ η ρ s₀ i.castSucc) := by
  simp [kaczmarzProjStripeTrace, i.isLt]

/-- Full cyclic sweep of the unconditional stripe-projected Kaczmarz iteration. -/
def kaczmarzProjStripeSweep (N : ℕ) (A_eta : Fin N → X →L[ℝ] Y) (y_delta : Fin N → Y)
    (δ : ℝ) (η : Fin N → ℝ) (ρ : ℝ) (s₀ : X) : X :=
  kaczmarzProjStripeTrace N A_eta y_delta δ η ρ s₀ (Fin.last N)

/-- Definitional characterization of `ReSeSOp.kaczmarzProjStripeSweep`. -/
theorem kaczmarzProjStripeSweep_def (N : ℕ) (A_eta : Fin N → X →L[ℝ] Y) (y_delta : Fin N → Y)
    (δ : ℝ) (η : Fin N → ℝ) (ρ : ℝ) :
    kaczmarzProjStripeSweep N A_eta y_delta δ η ρ =
      fun s₀ ↦ kaczmarzProjStripeTrace N A_eta y_delta δ η ρ s₀ (Fin.last N) :=
  rfl

@[simp, grind =]
theorem kaczmarzProjStripeSweep_apply (N : ℕ) (A_eta : Fin N → X →L[ℝ] Y) (y_delta : Fin N → Y)
    (δ : ℝ) (η : Fin N → ℝ) (ρ : ℝ) (s₀ : X) :
    kaczmarzProjStripeSweep N A_eta y_delta δ η ρ s₀ =
      kaczmarzProjStripeTrace N A_eta y_delta δ η ρ s₀ (Fin.last N) :=
  rfl

/-- Unconditional telescoping Fejér monotonicity for `kaczmarzProjStripeSweep`: for every
`z ∈ jointBddSolutionSet A y ρ`, the squared distance to `z` decreases across a sweep without
requiring any outside-stripe hypothesis at intermediate iterates. -/
theorem kaczmarzProjStripeSweep_fejer_sq {N : ℕ} {A A_eta : Fin N → X →L[ℝ] Y}
    {y y_delta : Fin N → Y} {ρ δ : ℝ} {η : Fin N → ℝ}
    (hη : ∀ i, 0 ≤ η i) (hA : ∀ i, ‖A i - A_eta i‖ ≤ η i) (hy : ∀ i, ‖y i - y_delta i‖ ≤ δ)
    (s₀ : X) {z : X} (hz : z ∈ jointBddSolutionSet A y ρ) :
    ‖kaczmarzProjStripeSweep N A_eta y_delta δ η ρ s₀ - z‖ ^ 2 +
        ∑ i : Fin N,
          ‖kaczmarzProjStripeTrace N A_eta y_delta δ η ρ s₀ i.succ -
            kaczmarzProjStripeTrace N A_eta y_delta δ η ρ s₀ i.castSucc‖ ^ 2 ≤
      ‖s₀ - z‖ ^ 2 := by
  set tr := kaczmarzProjStripeTrace N A_eta y_delta δ η ρ s₀
  rw [kaczmarzProjStripeSweep_apply]
  refine telescope_fin_succ_le (fun j ↦ ‖tr j - z‖ ^ 2)
    (fun i ↦ ‖tr i.succ - tr i.castSucc‖ ^ 2) fun i ↦ ?_
  have hzi : z ∈ bddSolutionSet (A i) (y i) ρ :=
    jointBddSolutionSet_subset_bddSolutionSet A y ρ i hz
  simpa [tr, kaczmarzProjStripeTrace_succ] using
    kaczmarzProjStripeSubstep_fejer_sq (hη i) (hA i) (hy i) (tr i.castSucc) hzi

end ClassicalKaczmarzReSeSOp

/-! ### Non-vacuity witness -/

section Witnesses

private lemma simplified_step_scaled_id {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] [CompleteSpace X] (c : ℝ) (hc : 0 < c) {u : X} (hu : ‖u‖ = 1)
    {α_y δ η ρ α_s : ℝ} (hw : 0 < c * α_s - α_y) :
    resesopSimplifiedStep (c • ContinuousLinearMap.id ℝ X) (α_y • u) δ η ρ (α_s • u) =
      (α_s - (c * α_s - α_y - (δ + η * ρ)) / c) • u := by
  set A_eta : X →L[ℝ] X := c • ContinuousLinearMap.id ℝ X
  have hw_eq : A_eta (α_s • u) - α_y • u = (c * α_s - α_y) • u := by
    simp only [A_eta, FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.id_apply, smul_smul,
      ← sub_smul]
  have hwnorm : ‖A_eta (α_s • u) - α_y • u‖ = c * α_s - α_y := by
    rw [hw_eq, norm_smul, hu, mul_one, Real.norm_of_nonneg hw.le]
  have hadj_apply : ∀ v : X, A_eta.adjoint v = c • v := by
    intro v
    apply ext_inner_left ℝ
    intro x
    rw [ContinuousLinearMap.adjoint_inner_right]
    simp [A_eta, real_inner_smul_left, real_inner_smul_right]
  have hu_eq : A_eta.adjoint (A_eta (α_s • u) - α_y • u) = (c * (c * α_s - α_y)) • u := by
    rw [hadj_apply, hw_eq, smul_smul]
  have hunorm : ‖A_eta.adjoint (A_eta (α_s • u) - α_y • u)‖ = c * (c * α_s - α_y) := by
    rw [hu_eq, norm_smul, hu, mul_one, Real.norm_of_nonneg (mul_nonneg hc.le hw.le)]
  rw [resesopSimplifiedStep_apply, hwnorm, hunorm, hu_eq, smul_smul, ← sub_smul]
  congr 1
  have hden : c * (c * α_s - α_y) ≠ 0 := mul_ne_zero hc.ne' hw.ne'
  rw [sq, div_mul_eq_mul_div, mul_div_mul_right _ _ hden, mul_comm c (c * α_s - α_y),
    mul_div_mul_left _ _ hw.ne']

/-- Joint non-vacuity witness on any nontrivial real Hilbert space `X` with `N = 2` subproblems:
there exist operators `A, A_eta : Fin 2 → X →L[ℝ] X`, data `y, y_delta : Fin 2 → X`, points
`s₀, z : X`, and strictly positive parameters `ρ, δ, η i` such that `z ∈ jointBddSolutionSet A y ρ`,
both substeps strictly satisfy the outside-stripe residual bound, and the Kaczmarz-ReSeSOp sweep
achieves strict squared-distance decrease. -/
theorem exists_nontrivial_kaczmarzReSeSOp_strict_witness (X : Type*) [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] [CompleteSpace X] [Nontrivial X] :
    ∃ (A A_eta : Fin 2 → X →L[ℝ] X) (y y_delta : Fin 2 → X) (s₀ z : X)
      (ρ δ : ℝ) (η : Fin 2 → ℝ),
      0 < ρ ∧ 0 < δ ∧ (∀ i : Fin 2, 0 < η i) ∧
      (∀ i : Fin 2, ‖A i - A_eta i‖ ≤ η i) ∧
      (∀ i : Fin 2, ‖y i - y_delta i‖ ≤ δ) ∧
      z ∈ jointBddSolutionSet A y ρ ∧
      (∀ i : Fin 2,
        δ + η i * ρ <
          ‖A_eta i (kaczmarzReSeSOpTrace 2 A_eta y_delta δ η ρ s₀ i.castSucc) - y_delta i‖) ∧
      ‖kaczmarzReSeSOpSweep 2 A_eta y_delta δ η ρ s₀ - z‖ ^ 2 < ‖s₀ - z‖ ^ 2 := by
  obtain ⟨x₀, hx₀⟩ := exists_ne (0 : X)
  have hx₀_pos : 0 < ‖x₀‖ := norm_pos_iff.mpr hx₀
  let u : X := (‖x₀‖⁻¹ : ℝ) • x₀
  have hu : ‖u‖ = 1 := by simp [u, norm_smul, hx₀_pos.ne']
  let A : Fin 2 → X →L[ℝ] X := fun _ ↦ ContinuousLinearMap.id ℝ X
  let A_eta : Fin 2 → X →L[ℝ] X := fun _ ↦ (3 / 4 : ℝ) • ContinuousLinearMap.id ℝ X
  let y : Fin 2 → X := fun _ ↦ 0
  let y_delta : Fin 2 → X := ![((1 / 8 : ℝ) • u), ((-(1 / 8 : ℝ)) • u)]
  let s₀ : X := (8 : ℝ) • u
  let z : X := 0
  let ρ : ℝ := 1
  let δ : ℝ := 1 / 8
  let η : Fin 2 → ℝ := fun _ ↦ 1 / 4
  have hA : ∀ i : Fin 2, ‖A i - A_eta i‖ ≤ η i := by
    intro i
    have hsub : A i - A_eta i = (1 / 4 : ℝ) • ContinuousLinearMap.id ℝ X := by
      ext v
      simp only [A, A_eta, FunLike.coe_sub, Pi.sub_apply, FunLike.coe_smul, Pi.smul_apply,
        ContinuousLinearMap.id_apply]
      conv_lhs =>
        lhs
        rw [← one_smul ℝ v]
      rw [← sub_smul]
      norm_num
    rw [hsub, norm_smul, Real.norm_of_nonneg (by norm_num)]
    exact mul_le_of_le_one_right (by norm_num) ContinuousLinearMap.norm_id_le
  have hy : ∀ i : Fin 2, ‖y i - y_delta i‖ ≤ δ := by
    intro i
    fin_cases i <;> simp [y, y_delta, δ, norm_smul, hu]
  have hz : z ∈ jointBddSolutionSet A y ρ := by
    simp [mem_jointBddSolutionSet_iff, A, y, z, ρ]
  have htr0 : kaczmarzReSeSOpTrace 2 A_eta y_delta δ η ρ s₀ (0 : Fin 2).castSucc = (8 : ℝ) • u :=
    rfl
  have htr1 : kaczmarzReSeSOpTrace 2 A_eta y_delta δ η ρ s₀ (1 : Fin 2).castSucc =
      (2 / 3 : ℝ) • u := by
    have hstep : (1 : Fin 2).castSucc = (0 : Fin 2).succ := rfl
    rw [hstep, kaczmarzReSeSOpTrace_succ, htr0, kaczmarzReSeSOpSubstep_eq_simplified]
    have hy0 : y_delta 0 = (1 / 8 : ℝ) • u := rfl
    have hη0 : η 0 = 1 / 4 := rfl
    have hA0 : A_eta 0 = (3 / 4 : ℝ) • ContinuousLinearMap.id ℝ X := rfl
    rw [hA0, hy0, hη0, simplified_step_scaled_id (3 / 4) (by norm_num) hu (by norm_num)]
    congr 1
    norm_num
  have hs_strict : ∀ i : Fin 2,
      δ + η i * ρ <
        ‖A_eta i (kaczmarzReSeSOpTrace 2 A_eta y_delta δ η ρ s₀ i.castSucc) - y_delta i‖ := by
    intro i
    fin_cases i
    · dsimp only
      simp only [Fin.zero_eta]
      rw [htr0]
      have hval : A_eta 0 ((8 : ℝ) • u) - y_delta 0 = (47 / 8 : ℝ) • u := by
        simp only [A_eta, y_delta, Matrix.cons_val_zero, FunLike.coe_smul, Pi.smul_apply,
          ContinuousLinearMap.id_apply, smul_smul, ← sub_smul]
        norm_num
      rw [hval, norm_smul, hu, mul_one, Real.norm_of_nonneg (by norm_num)]
      dsimp [δ, η, ρ]
      norm_num
    · dsimp only
      simp only [Fin.mk_one]
      rw [htr1]
      have hval : A_eta 1 ((2 / 3 : ℝ) • u) - y_delta 1 = (5 / 8 : ℝ) • u := by
        simp only [A_eta, y_delta, Matrix.cons_val_one, Matrix.cons_val_zero, FunLike.coe_smul,
          Pi.smul_apply, ContinuousLinearMap.id_apply, smul_smul, ← sub_smul]
        norm_num
      rw [hval, norm_smul, hu, mul_one, Real.norm_of_nonneg (by norm_num)]
      dsimp [δ, η, ρ]
      norm_num
  have hsweep : ‖kaczmarzReSeSOpSweep 2 A_eta y_delta δ η ρ s₀ - z‖ ^ 2 < ‖s₀ - z‖ ^ 2 :=
    kaczmarzReSeSOpSweep_norm_sub_sq_lt one_pos (by norm_num) (fun _ ↦ by norm_num)
      hA hy hz (fun i ↦ (hs_strict i).le) (i₀ := 0) (hs_strict 0)
  refine ⟨A, A_eta, y, y_delta, s₀, z, ρ, δ, η,
    one_pos, by norm_num, fun _ ↦ by norm_num, hA, hy, hz, hs_strict, hsweep⟩

end Witnesses

end ReSeSOp

end Papers.arxiv_2410_23061
