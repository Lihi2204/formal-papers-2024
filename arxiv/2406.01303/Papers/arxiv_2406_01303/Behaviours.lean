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

public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2406_01303.IntervalSheaves
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Order.Interval.Set.ProjIcc
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Topology.ContinuousMap.Interval
import Mathlib.Topology.Order.OrderClosed

/-!
# ODE Behaviours and Linear Continuous Dynamical Systems

This module formalizes the $C^1$ ordinary differential equation sheaf $\mathfrak{B}_f$ and
continuous / linear continuous dynamical systems from Section 2 (Example 2.6, Definition 2.7, and
Remark 2.8) of Jonas Kirchhoff, *"A behavioural approach to port-controlled systems"*
(`arXiv:2406.01303v1`), building on `Papers.arxiv_2406_01303.IntervalSheaves`, in Lean with
standard axioms.

## Main declarations

- `Papers.arxiv_2406_01303.IsC1CurveOn`,
  `Papers.arxiv_2406_01303.IsC1TimeVaryingODESol`,
  `Papers.arxiv_2406_01303.IsODESolCurve`: $C^1$ curves and solutions of time-varying ODEs on
  compact intervals $[0, \tau]$.
- `Papers.arxiv_2406_01303.gluing_c1_ode_with_target`,
  `Papers.arxiv_2406_01303.gluing_c1_ode_on_interval`: reusable $C^1$ gluing theorems for
  solutions of time-varying ODEs along compact interval decompositions $[0, t] = [0, \tau] \cup
  [\tau, t]$.
- `Papers.arxiv_2406_01303.ODEBehaviourSection`,
  `Papers.arxiv_2406_01303.odeBehaviourSheaf`,
  `Papers.arxiv_2406_01303.odeIntervalSolEquiv`: the continuous interval sheaf $\mathfrak{B}_f$
  for $\dot{x} = f(t, x)$ and the bijection between solutions on $[t_0, t_1]$ and sections at
  length $t_1 - t_0$ with shift parameter $\vartheta = -t_0$.
- `Papers.arxiv_2406_01303.ContDynamicalSystem`,
  `Papers.arxiv_2406_01303.IsLinearContIntervalSheaf`,
  `Papers.arxiv_2406_01303.LinearContDynamicalSystem`,
  `Papers.arxiv_2406_01303.linearContCurveSystem`: continuous and linear continuous dynamical
  systems with a concrete vector-space-valued sheaf of continuous curves.

## Source correspondence

- Example 2.6 (`Behavioural_arxiv.tex:192-228`): `IsC1CurveOn`, `IsODESolCurve`,
  `odeBehaviourSheaf`, `odeIntervalSolEquiv`.
- Definition 2.7 and Remark 2.8 (`Behavioural_arxiv.tex:232-239`): `ContDynamicalSystem`,
  `IsLinearContIntervalSheaf`, `LinearContDynamicalSystem`, `linearContCurveSystem`.

## Formalization Notes

- **Example 2.6, line 227 (`arXiv:2406.01303v1`)**: A solution $x : [t_0, t_1] \to \mathbb{R}^n$
  of $\dot{x}(t) = f(t, x(t))$ is stated to correspond to $(x(\cdot + t_0), t_0)$ in
  $\mathfrak{B}_f(t_1 - t_0)$, where elements satisfy $\dot{y}(s) = f(s - \vartheta, y(s))$.
  Since $\frac{\mathrm{d}}{\mathrm{d}s} x(s + t_0) = f(s + t_0, x(s + t_0)) =
  f(s - (-t_0), x(s + t_0))$, the required shift parameter is $\vartheta = -t_0$ rather than
  $+t_0$. This is formalized in `odeIntervalSolEquiv` and witnessed at $t_0 = 1, t_1 = 2$ by
  `ode_positive_shift_not_sol`.
-/

public section

namespace Papers.arxiv_2406_01303

open CategoryTheory Opposite

/-! ### Reusable $C^1$ ODE gluing and the continuous interval sheaf $\mathfrak{B}_f$ -/

/-- A curve $x : [0, \tau] \to \mathbb{R}^n$ belongs to $\mathcal{C}^1([0, \tau], \mathbb{R}^n)$
if it extends to a $C^1$ function on $(-\varepsilon, \tau + \varepsilon)$ for some
$\varepsilon > 0$. -/
@[expose] def IsC1CurveOn (n : ℕ) (τ : ContInterval)
    (x : Set.Icc (0 : ℝ) τ.val → (Fin n → ℝ)) : Prop :=
  ∃ (ε : ℝ) (_ : 0 < ε) (xExt : ℝ → (Fin n → ℝ)),
    ContDiffOn ℝ 1 xExt (Set.Ioo (-ε) (τ.val + ε)) ∧
    ∀ t : Set.Icc (0 : ℝ) τ.val, xExt t.1 = x t

/-- Definitional unfolding of `IsC1CurveOn`. -/
theorem IsC1CurveOn_def (n : ℕ) (τ : ContInterval)
    (x : Set.Icc (0 : ℝ) τ.val → (Fin n → ℝ)) :
    IsC1CurveOn n τ x ↔
      ∃ (ε : ℝ) (_ : 0 < ε) (xExt : ℝ → (Fin n → ℝ)),
        ContDiffOn ℝ 1 xExt (Set.Ioo (-ε) (τ.val + ε)) ∧
        ∀ t : Set.Icc (0 : ℝ) τ.val, xExt t.1 = x t := Iff.rfl

/-- Every $C^1$ curve on $[0, \tau]$ is continuous on $[0, \tau]$. -/
theorem IsC1CurveOn.continuous {n : ℕ} {τ : ContInterval}
    {x : Set.Icc (0 : ℝ) τ.val → (Fin n → ℝ)} (hx : IsC1CurveOn n τ x) : Continuous x := by
  obtain ⟨ε, hε, xExt, hC1, heq⟩ := hx
  have hsub : Set.Icc (0 : ℝ) τ.val ⊆ Set.Ioo (-ε) (τ.val + ε) :=
    fun s hs ↦ ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hcontOn : ContinuousOn xExt (Set.Icc (0 : ℝ) τ.val) := hC1.continuousOn.mono hsub
  have hx_eq : x = (Set.Icc (0 : ℝ) τ.val).domRestrict xExt := funext fun t ↦ (heq t).symm
  rw [hx_eq]
  exact continuousOn_iff_continuous_domRestrict.mp hcontOn

/-- General predicate that $x : [0, \tau] \to \mathbb{R}^n$ extends to a $C^1$ curve on an open
neighborhood $(-\varepsilon, \tau + \varepsilon)$ satisfying $\dot{x}(t) = F(t, x(t))$ at every
$t \in [0, \tau]$. -/
@[expose] def IsC1TimeVaryingODESol (n : ℕ) (τ : ContInterval)
    (F : Set.Icc (0 : ℝ) τ.val × (Fin n → ℝ) → (Fin n → ℝ))
    (x : Set.Icc (0 : ℝ) τ.val → (Fin n → ℝ)) : Prop :=
  ∃ (ε : ℝ) (_ : 0 < ε) (xExt : ℝ → (Fin n → ℝ)),
    ContDiffOn ℝ 1 xExt (Set.Ioo (-ε) (τ.val + ε)) ∧
    (∀ t : Set.Icc (0 : ℝ) τ.val, xExt t.1 = x t) ∧
    ∀ t : Set.Icc (0 : ℝ) τ.val, HasDerivAt xExt (F (t, x t)) t.1

/-- Predicate that $(x, \vartheta)$ belongs to $\mathfrak{B}_f(\tau)$, i.e., $x$ extends to a
$C^1$ curve on $(-\varepsilon, \tau + \varepsilon)$ solving $\dot{x}(t) = f(t - \vartheta, x(t))$
for all $t \in [0, \tau]$. -/
@[expose] def IsODESolCurve (n : ℕ) (f : ℝ × (Fin n → ℝ) → (Fin n → ℝ)) (τ : ContInterval)
    (x : Set.Icc (0 : ℝ) τ.val → (Fin n → ℝ)) (ϑ : ℝ) : Prop :=
  ∃ (ε : ℝ) (_ : 0 < ε) (xExt : ℝ → (Fin n → ℝ)),
    ContDiffOn ℝ 1 xExt (Set.Ioo (-ε) (τ.val + ε)) ∧
    (∀ t : Set.Icc (0 : ℝ) τ.val, xExt t.1 = x t) ∧
    ∀ t : Set.Icc (0 : ℝ) τ.val, HasDerivAt xExt (f (t.1 - ϑ, x t)) t.1

/-- Definitional unfolding of `IsODESolCurve`. -/
theorem IsODESolCurve_def (n : ℕ) (f : ℝ × (Fin n → ℝ) → (Fin n → ℝ)) (τ : ContInterval)
    (x : Set.Icc (0 : ℝ) τ.val → (Fin n → ℝ)) (ϑ : ℝ) :
    IsODESolCurve n f τ x ϑ ↔
      ∃ (ε : ℝ) (_ : 0 < ε) (xExt : ℝ → (Fin n → ℝ)),
        ContDiffOn ℝ 1 xExt (Set.Ioo (-ε) (τ.val + ε)) ∧
        (∀ t : Set.Icc (0 : ℝ) τ.val, xExt t.1 = x t) ∧
        ∀ t : Set.Icc (0 : ℝ) τ.val, HasDerivAt xExt (f (t.1 - ϑ, x t)) t.1 := Iff.rfl

/-- `IsODESolCurve` is the specialization of `IsC1TimeVaryingODESol` to $(t, y) \mapsto
f(t - \vartheta, y)$. -/
theorem isODESolCurve_iff_isC1TimeVaryingODESol (n : ℕ)
    (f : ℝ × (Fin n → ℝ) → (Fin n → ℝ)) (τ : ContInterval)
    (x : Set.Icc (0 : ℝ) τ.val → (Fin n → ℝ)) (ϑ : ℝ) :
    IsODESolCurve n f τ x ϑ ↔
      IsC1TimeVaryingODESol n τ (fun p ↦ f (p.1.1 - ϑ, p.2)) x := Iff.rfl

/-- Every solution of `IsC1TimeVaryingODESol` belongs to `IsC1CurveOn`. -/
theorem IsC1TimeVaryingODESol.isC1CurveOn {n : ℕ} {τ : ContInterval}
    {F : Set.Icc (0 : ℝ) τ.val × (Fin n → ℝ) → (Fin n → ℝ)}
    {x : Set.Icc (0 : ℝ) τ.val → (Fin n → ℝ)} (hx : IsC1TimeVaryingODESol n τ F x) :
    IsC1CurveOn n τ x :=
  let ⟨ε, hε, xExt, hC1, heq, _⟩ := hx
  ⟨ε, hε, xExt, hC1, heq⟩

/-- Every solution of `IsODESolCurve` belongs to `IsC1CurveOn`. -/
theorem IsODESolCurve.isC1CurveOn {n : ℕ} {f : ℝ × (Fin n → ℝ) → (Fin n → ℝ)}
    {τ : ContInterval} {x : Set.Icc (0 : ℝ) τ.val → (Fin n → ℝ)} {ϑ : ℝ}
    (hx : IsODESolCurve n f τ x ϑ) : IsC1CurveOn n τ x :=
  ((isODESolCurve_iff_isC1TimeVaryingODESol n f τ x ϑ).mp hx).isC1CurveOn

/-- Every curve satisfying `IsODESolCurve` is continuous on $[0, \tau]$. -/
theorem IsODESolCurve.continuous {n : ℕ} {f : ℝ × (Fin n → ℝ) → (Fin n → ℝ)}
    {τ : ContInterval} {x : Set.Icc (0 : ℝ) τ.val → (Fin n → ℝ)} {ϑ : ℝ}
    (hx : IsODESolCurve n f τ x ϑ) : Continuous x := hx.isC1CurveOn.continuous

/-- Bundling an ODE solution curve as an element of `ContCurve n τ`. -/
def IsODESolCurve.toContCurve {n : ℕ} {f : ℝ × (Fin n → ℝ) → (Fin n → ℝ)}
    {τ : ContInterval} {x : Set.Icc (0 : ℝ) τ.val → (Fin n → ℝ)} {ϑ : ℝ}
    (hx : IsODESolCurve n f τ x ϑ) : ContCurve n τ where
  toFun := x
  continuous_toFun := by exact hx.continuous

/-- On any nondegenerate interval $[0, \tau]$ with $\tau > 0$, the derivative of any extension
agreeing with $x$ on $[0, \tau]$ is uniquely determined by `derivWithin` on $[0, \tau]$ (and
independent of the chosen open-neighborhood extension). -/
theorem hasDerivWithinAt_Icc_unique_of_pos {n : ℕ} {τ : ContInterval} (hτ : 0 < τ.val)
    {x : Set.Icc (0 : ℝ) τ.val → (Fin n → ℝ)} {xExt₁ xExt₂ : ℝ → (Fin n → ℝ)}
    (heq₁ : ∀ t : Set.Icc (0 : ℝ) τ.val, xExt₁ t.1 = x t)
    (heq₂ : ∀ t : Set.Icc (0 : ℝ) τ.val, xExt₂ t.1 = x t)
    {v₁ v₂ : Fin n → ℝ} {t : Set.Icc (0 : ℝ) τ.val}
    (hd₁ : HasDerivAt xExt₁ v₁ t.1) (hd₂ : HasDerivAt xExt₂ v₂ t.1) :
    v₁ = v₂ ∧ derivWithin xExt₁ (Set.Icc 0 τ.val) t.1 = v₁ := by
  have huniq : UniqueDiffWithinAt ℝ (Set.Icc (0 : ℝ) τ.val) t.1 := uniqueDiffOn_Icc hτ t.1 t.2
  have hw₁ : HasDerivWithinAt xExt₁ v₁ (Set.Icc 0 τ.val) t.1 := hd₁.hasDerivWithinAt
  have hw₂_on_1 : HasDerivWithinAt xExt₁ v₂ (Set.Icc 0 τ.val) t.1 :=
    hd₂.hasDerivWithinAt.congr (fun s hs ↦ (heq₁ ⟨s, hs⟩).trans (heq₂ ⟨s, hs⟩).symm)
      ((heq₁ t).trans (heq₂ t).symm)
  have hdv₁ : derivWithin xExt₁ (Set.Icc 0 τ.val) t.1 = v₁ := hw₁.derivWithin huniq
  have hdv₂ : derivWithin xExt₁ (Set.Icc 0 τ.val) t.1 = v₂ := hw₂_on_1.derivWithin huniq
  exact ⟨hdv₁.symm.trans hdv₂, hdv₁⟩

/-- Restriction of a general $C^1$ time-varying ODE solution along a morphism $s : \tau_0 \to
\tau_1$ in `ContInterval`. -/
theorem IsC1TimeVaryingODESol.shift {n : ℕ} {τ₁ τ₀ : ContInterval} (s : τ₀ ⟶ τ₁)
    {F : Set.Icc (0 : ℝ) τ₁.val × (Fin n → ℝ) → (Fin n → ℝ)}
    {x : Set.Icc (0 : ℝ) τ₁.val → (Fin n → ℝ)} (hx : IsC1TimeVaryingODESol n τ₁ F x) :
    IsC1TimeVaryingODESol n τ₀
      (fun p ↦ F (⟨p.1.1 + s.offset, s.add_offset_mem_Icc p.1.2⟩, p.2))
      (fun t ↦ x ⟨t.1 + s.offset, s.add_offset_mem_Icc t.2⟩) := by
  obtain ⟨ε, hε, xExt, hC1, heq, hderiv⟩ := hx
  refine ⟨ε, hε, fun r ↦ xExt (r + s.offset), ?_, fun t ↦ ?_, fun t ↦ ?_⟩
  · refine hC1.comp (contDiff_id.add contDiff_const).contDiffOn fun r hr ↦ ?_
    exact ⟨by linarith [hr.1, s.offset_nonneg], by linarith [hr.2, s.offset_le]⟩
  · exact heq ⟨t.1 + s.offset, s.add_offset_mem_Icc t.2⟩
  · exact (hderiv ⟨t.1 + s.offset, s.add_offset_mem_Icc t.2⟩).comp_add_const t.1 s.offset

/-- Restriction of an `IsODESolCurve` solution along $s : \tau_0 \to \tau_1$ shifts the curve by
$+s.\mathrm{offset}$ and the reference time by $-s.\mathrm{offset}$. -/
theorem IsODESolCurve.shift {n : ℕ} {f : ℝ × (Fin n → ℝ) → (Fin n → ℝ)}
    {τ₁ τ₀ : ContInterval} (s : τ₀ ⟶ τ₁)
    {x : Set.Icc (0 : ℝ) τ₁.val → (Fin n → ℝ)} {ϑ : ℝ}
    (hx : IsODESolCurve n f τ₁ x ϑ) :
    IsODESolCurve n f τ₀
      (fun t ↦ x ⟨t.1 + s.offset, s.add_offset_mem_Icc t.2⟩) (ϑ - s.offset) := by
  rw [isODESolCurve_iff_isC1TimeVaryingODESol] at hx ⊢
  obtain ⟨ε, hε, yExt, hC1, heq, hderiv⟩ := hx.shift s
  refine ⟨ε, hε, yExt, hC1, heq, fun t ↦ ?_⟩
  have harg : t.1 - (ϑ - s.offset) = t.1 + s.offset - ϑ := by ring
  simpa only [harg] using hderiv t

/-- Helper combining left and right derivatives at a point $c \in \mathbb{R}$ into a two-sided
`HasDerivAt`. -/
private theorem hasDerivAt_of_Iic_of_Ici {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {z : ℝ → E} {v : E} {c : ℝ}
    (hL : HasDerivWithinAt z v (Set.Iic c) c) (hR : HasDerivWithinAt z v (Set.Ici c) c) :
    HasDerivAt z v c := by
  have hunion : HasDerivWithinAt z v (Set.Iic c ∪ Set.Ici c) c := hL.union hR
  rwa [Set.Iic_union_Ici, hasDerivWithinAt_univ] at hunion

/-- General $C^1$ gluing theorem for time-varying ODEs with a given continuous vector field
$F : [0, t] \times \mathbb{R}^n \to \mathbb{R}^n$: if $x_1$ solves $\dot{x}_1 = F$ on $[0, \tau]$,
$x_2$ solves $\dot{x}_2(s) = F(s + \tau, x_2(s))$ on $[0, t - \tau]$, and $x_2(0) = x_1(\tau)$,
then they glue to a $C^1$ solution on $[0, t]$ restricting back to $x_1$ and $x_2$. -/
theorem gluing_c1_ode_with_target {n : ℕ} (t τ : ContInterval) (h : τ.val ≤ t.val)
    (F : Set.Icc (0 : ℝ) t.val × (Fin n → ℝ) → (Fin n → ℝ)) (hF : Continuous F)
    (x₁ : Set.Icc (0 : ℝ) τ.val → (Fin n → ℝ))
    (x₂ : Set.Icc (0 : ℝ) (subInterval t τ h).val → (Fin n → ℝ))
    (hx₁ : IsC1TimeVaryingODESol n τ
      (fun p ↦ F (⟨p.1.1, p.1.2.1, p.1.2.2.trans h⟩, p.2)) x₁)
    (hx₂ : IsC1TimeVaryingODESol n (subInterval t τ h)
      (fun p ↦ F (⟨p.1.1 + τ.val, (rightHom τ t h).add_offset_mem_Icc p.1.2⟩, p.2)) x₂)
    (hmatch : x₂ ⟨0, le_refl 0, (subInterval t τ h).nonneg⟩ =
      x₁ ⟨τ.val, τ.nonneg, le_refl τ.val⟩) :
    ∃ x₀ : Set.Icc (0 : ℝ) t.val → (Fin n → ℝ),
      IsC1TimeVaryingODESol n t F x₀ ∧
      (∀ s : Set.Icc (0 : ℝ) τ.val,
        x₀ ⟨s.1 + (leftHom τ t h).offset, (leftHom τ t h).add_offset_mem_Icc s.2⟩ = x₁ s) ∧
      ∀ s : Set.Icc (0 : ℝ) (subInterval t τ h).val,
        x₀ ⟨s.1 + (rightHom τ t h).offset, (rightHom τ t h).add_offset_mem_Icc s.2⟩ = x₂ s := by
  by_cases hτ0 : τ.val = 0
  · obtain ⟨ε₂, hε₂, xExt₂, hC1₂, heq₂, hderiv₂⟩ := hx₂
    let castSub : Set.Icc (0 : ℝ) t.val → Set.Icc (0 : ℝ) (subInterval t τ h).val :=
      fun s ↦ ⟨s.1, s.2.1, by simp [subInterval_val, hτ0, s.2.2]⟩
    refine ⟨fun s ↦ x₂ (castSub s), ⟨ε₂, hε₂, xExt₂, ?_, fun s ↦ heq₂ (castSub s), ?_⟩, ?_, ?_⟩
    · simpa [subInterval_val, hτ0] using hC1₂
    · intro s; convert hderiv₂ (castSub s) using 2
      exact Prod.ext (Subtype.ext (by simp [castSub, hτ0])) rfl
    · intro s
      have hs0 : s.1 = 0 := le_antisymm (by linarith [s.2.2]) s.2.1
      have hs_eq : s = ⟨τ.val, τ.nonneg, le_refl τ.val⟩ := Subtype.ext (hs0.trans hτ0.symm)
      have hcast_eq :
          castSub ⟨s.1 + (leftHom τ t h).offset, (leftHom τ t h).add_offset_mem_Icc s.2⟩ =
            ⟨0, le_refl 0, (subInterval t τ h).nonneg⟩ := Subtype.ext (by simp [castSub, hs0])
      change x₂ (castSub _) = x₁ s
      rw [hcast_eq, hs_eq, hmatch]
    · intro s; exact congr_arg x₂ (Subtype.ext (by simp [castSub, hτ0]))
  · by_cases hτt : τ.val = t.val
    · obtain ⟨ε₁, hε₁, xExt₁, hC1₁, heq₁, hderiv₁⟩ := hx₁
      let castLeft : Set.Icc (0 : ℝ) t.val → Set.Icc (0 : ℝ) τ.val :=
        fun s ↦ ⟨s.1, s.2.1, by linarith [s.2.2]⟩
      refine ⟨fun s ↦ x₁ (castLeft s), ⟨ε₁, hε₁, xExt₁, ?_, fun s ↦ heq₁ (castLeft s), ?_⟩, ?_, ?_⟩
      · simpa [hτt] using hC1₁
      · intro s; exact hderiv₁ (castLeft s)
      · intro s; exact congr_arg x₁ (Subtype.ext (by simp [castLeft]))
      · intro s
        have hs0 : s.1 = 0 := le_antisymm (by simpa [subInterval_val, hτt] using s.2.2) s.2.1
        have hs_eq : s = ⟨0, le_refl 0, (subInterval t τ h).nonneg⟩ := Subtype.ext hs0
        have hcast_eq :
            castLeft ⟨s.1 + (rightHom τ t h).offset, (rightHom τ t h).add_offset_mem_Icc s.2⟩ =
              ⟨τ.val, τ.nonneg, le_refl τ.val⟩ := Subtype.ext (by simp [castLeft, hs0])
        change x₁ (castLeft _) = x₂ s
        rw [hcast_eq, hs_eq, hmatch]
    · have hτ_pos : 0 < τ.val := lt_of_le_of_ne τ.nonneg (Ne.symm hτ0)
      have hτ_lt : τ.val < t.val := lt_of_le_of_ne h hτt
      obtain ⟨u₀, hu_left, hu_right⟩ :=
        exists_glued_continuous_curve t τ h ⟨x₁, hx₁.isC1CurveOn.continuous⟩
          ⟨x₂, hx₂.isC1CurveOn.continuous⟩ hmatch
      obtain ⟨ε₁, _, xExt₁, _, heq₁, hderiv₁⟩ := hx₁
      obtain ⟨ε₂, _, xExt₂, _, heq₂, hderiv₂⟩ := hx₂
      let tStart : Set.Icc (0 : ℝ) t.val := ⟨0, le_refl 0, t.nonneg⟩
      let tEnd : Set.Icc (0 : ℝ) t.val := ⟨t.val, t.nonneg, le_refl t.val⟩
      let v₀ : Fin n → ℝ := F (tStart, u₀ tStart)
      let v₁ : Fin n → ℝ := F (tEnd, u₀ tEnd)
      let zExt : ℝ → (Fin n → ℝ) := fun s ↦
        if s ≤ 0 then u₀ tStart + s • v₀
        else if s ≤ t.val then u₀ (Set.projIcc 0 t.val t.nonneg s)
        else u₀ tEnd + (s - t.val) • v₁
      let g : ℝ → (Fin n → ℝ) := fun s ↦
        F (Set.projIcc 0 t.val t.nonneg s, u₀ (Set.projIcc 0 t.val t.nonneg s))
      have hg_cont : Continuous g :=
        hF.comp (continuous_projIcc.prodMk (u₀.continuous_toFun.comp continuous_projIcc))
      have hz_eq_Icc : ∀ s : Set.Icc (0 : ℝ) t.val, zExt s.1 = u₀ s := fun s ↦ by
        dsimp [zExt]
        by_cases hs0 : s.1 ≤ 0
        · have hs_zero : s.1 = 0 := le_antisymm hs0 s.2.1
          have hs_eq : s = tStart := Subtype.ext hs_zero
          rw [ite_eq_left hs0, hs_zero, zero_smul, add_zero, hs_eq]
        · rw [ite_eq_right hs0, ite_eq_left s.2.2, Set.projIcc_of_mem t.nonneg s.2]
      have hz_eq_left : ∀ s ∈ Set.Icc (0 : ℝ) τ.val, zExt s = xExt₁ s := fun s hs ↦ by
        have h1 := hz_eq_Icc ⟨s, hs.1, hs.2.trans h⟩
        have h2 : u₀ ⟨s, hs.1, hs.2.trans h⟩ = x₁ ⟨s, hs⟩ := by
          simpa using congr_arg (fun c : ContCurve n τ ↦ c ⟨s, hs⟩) hu_left
        rw [h1, h2, heq₁ ⟨s, hs⟩]
      have hz_eq_right : ∀ s ∈ Set.Icc τ.val t.val, zExt s = xExt₂ (s - τ.val) := fun s hs ↦ by
        have hs_sub : s - τ.val ∈ Set.Icc (0 : ℝ) (subInterval t τ h).val :=
          ⟨sub_nonneg.mpr hs.1, by simp [subInterval_val, hs.2]⟩
        have h1 := hz_eq_Icc ⟨s, τ.nonneg.trans hs.1, hs.2⟩
        have h2 : u₀ ⟨s, τ.nonneg.trans hs.1, hs.2⟩ = x₂ ⟨s - τ.val, hs_sub⟩ := by
          have hsh := congr_arg (fun c : ContCurve n (subInterval t τ h) ↦ c ⟨s - τ.val, hs_sub⟩)
            hu_right
          rw [ContCurve.shift_apply] at hsh
          have hpt : (⟨(⟨s - τ.val, hs_sub⟩ : Set.Icc (0 : ℝ) (subInterval t τ h).val).1 +
              (rightHom τ t h).offset,
              (rightHom τ t h).add_offset_mem_Icc hs_sub⟩ : Set.Icc (0 : ℝ) t.val) =
              ⟨s, τ.nonneg.trans hs.1, hs.2⟩ :=
            Subtype.ext (by simp [rightHom_offset, sub_add_cancel])
          exact (congr_arg u₀ hpt.symm).trans hsh
        rw [h1, h2, heq₂ ⟨s - τ.val, hs_sub⟩]
      have hw_Iic0 : ∀ s ≤ (0 : ℝ), HasDerivWithinAt zExt (g s) (Set.Iic 0) s := fun s hs ↦ by
        have hlin : HasDerivAt (fun r : ℝ ↦ u₀ tStart + r • v₀) v₀ s := by
          simpa using ((hasDerivAt_id s).smul_const v₀).const_add (u₀ tStart)
        have hg_eq : g s = v₀ := by dsimp [g, v₀, tStart]; rw [Set.projIcc_of_le_left t.nonneg hs]
        rw [hg_eq]
        exact hlin.hasDerivWithinAt.congr (fun r hr ↦ by simp [zExt, Set.mem_Iic.mp hr])
          (by simp [zExt, hs])
      have hw_left : ∀ s ∈ Set.Icc (0 : ℝ) τ.val,
          HasDerivWithinAt zExt (g s) (Set.Icc 0 τ.val) s := fun s hs ↦ by
        have hs_t : s ∈ Set.Icc (0 : ℝ) t.val := ⟨hs.1, hs.2.trans h⟩
        have hg_eq : F (⟨s, hs_t⟩, x₁ ⟨s, hs⟩) = g s := by
          dsimp [g]; rw [Set.projIcc_of_mem t.nonneg hs_t]
          have h2 : u₀ ⟨s, hs_t⟩ = x₁ ⟨s, hs⟩ := by
            simpa using congr_arg (fun c : ContCurve n τ ↦ c ⟨s, hs⟩) hu_left
          rw [h2]
        rw [← hg_eq]
        exact ((hderiv₁ ⟨s, hs⟩).hasDerivWithinAt (s := Set.Icc 0 τ.val)).congr
          (fun r hr ↦ hz_eq_left r hr) (hz_eq_left s hs)
      have hw_right : ∀ s ∈ Set.Icc τ.val t.val,
          HasDerivWithinAt zExt (g s) (Set.Icc τ.val t.val) s := fun s hs ↦ by
        have hs_t : s ∈ Set.Icc (0 : ℝ) t.val := ⟨τ.nonneg.trans hs.1, hs.2⟩
        have hs_sub : s - τ.val ∈ Set.Icc (0 : ℝ) (subInterval t τ h).val :=
          ⟨sub_nonneg.mpr hs.1, by simp [subInterval_val, hs.2]⟩
        have hd : HasDerivAt (fun r ↦ xExt₂ (r - τ.val))
            (F (⟨(s - τ.val) + τ.val, (rightHom τ t h).add_offset_mem_Icc hs_sub⟩,
              x₂ ⟨s - τ.val, hs_sub⟩)) s :=
          (hderiv₂ ⟨s - τ.val, hs_sub⟩).comp_sub_const s τ.val
        have hg_eq : F (⟨(s - τ.val) + τ.val, (rightHom τ t h).add_offset_mem_Icc hs_sub⟩,
            x₂ ⟨s - τ.val, hs_sub⟩) = g s := by
          dsimp [g]; rw [Set.projIcc_of_mem t.nonneg hs_t]
          have h2 : u₀ ⟨s, hs_t⟩ = x₂ ⟨s - τ.val, hs_sub⟩ := by
            have hsh := congr_arg
              (fun c : ContCurve n (subInterval t τ h) ↦ c ⟨s - τ.val, hs_sub⟩) hu_right
            rw [ContCurve.shift_apply] at hsh
            have hpt : (⟨(⟨s - τ.val, hs_sub⟩ : Set.Icc (0 : ℝ) (subInterval t τ h).val).1 +
                (rightHom τ t h).offset,
                (rightHom τ t h).add_offset_mem_Icc hs_sub⟩ : Set.Icc (0 : ℝ) t.val) =
                ⟨s, hs_t⟩ :=
              Subtype.ext (by simp [rightHom_offset, sub_add_cancel])
            exact (congr_arg u₀ hpt.symm).trans hsh
          rw [h2]
          exact congr_arg F (Prod.ext (Subtype.ext (sub_add_cancel s τ.val)) rfl)
        rw [← hg_eq]
        exact (hd.hasDerivWithinAt (s := Set.Icc τ.val t.val)).congr
          (fun r hr ↦ hz_eq_right r hr) (hz_eq_right s hs)
      have hw_Icit : ∀ s, t.val ≤ s → HasDerivWithinAt zExt (g s) (Set.Ici t.val) s := fun s hs ↦ by
        have hlin : HasDerivAt (fun r : ℝ ↦ u₀ tEnd + (r - t.val) • v₁) v₁ s := by
          have hsub_d : HasDerivAt (fun r : ℝ ↦ r - t.val) 1 s := by
            simpa using (hasDerivAt_id s).sub_const t.val
          simpa using (hsub_d.smul_const v₁).const_add (u₀ tEnd)
        have hg_eq : g s = v₁ := by dsimp [g, v₁, tEnd]; rw [Set.projIcc_of_right_le t.nonneg hs]
        rw [hg_eq]
        have hz_ge : ∀ r, t.val ≤ r → zExt r = u₀ tEnd + (r - t.val) • v₁ := by
          intro r hr_ge
          have hr_pos : ¬ (r ≤ 0) := by linarith
          dsimp [zExt]; rw [ite_eq_right hr_pos]
          by_cases hrt : r ≤ t.val
          · have hr_eq : r = t.val := le_antisymm hrt hr_ge
            rw [ite_eq_left hrt, hr_eq, sub_self, zero_smul, add_zero,
              Set.projIcc_of_mem t.nonneg ⟨t.nonneg, le_refl t.val⟩]
          · exact ite_eq_right hrt
        exact hlin.hasDerivWithinAt.congr (fun r hr ↦ hz_ge r (Set.mem_Ici.mp hr)) (hz_ge s hs)
      have hzDeriv : ∀ s : ℝ, HasDerivAt zExt (g s) s := fun s ↦ by
        rcases lt_trichotomy s 0 with hs_neg | rfl | hs_pos
        · exact (hw_Iic0 s hs_neg.le).hasDerivAt (Iic_mem_nhds hs_neg)
        · exact hasDerivAt_of_Iic_of_Ici (hw_Iic0 0 (le_refl 0))
            ((hw_left 0 ⟨le_refl 0, hτ_pos.le⟩).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE hτ_pos))
        · rcases lt_trichotomy s τ.val with hs_lt_τ | rfl | hs_gt_τ
          · exact (hw_left s ⟨hs_pos.le, hs_lt_τ.le⟩).hasDerivAt (Icc_mem_nhds hs_pos hs_lt_τ)
          · exact hasDerivAt_of_Iic_of_Ici
              ((hw_left τ.val ⟨hs_pos.le, le_refl τ.val⟩).mono_of_mem_nhdsWithin
                (Icc_mem_nhdsLE hs_pos))
              ((hw_right τ.val ⟨le_refl τ.val, hτ_lt.le⟩).mono_of_mem_nhdsWithin
                (Icc_mem_nhdsGE hτ_lt))
          · rcases lt_trichotomy s t.val with hs_lt_t | rfl | hs_gt_t
            · exact (hw_right s ⟨hs_gt_τ.le, hs_lt_t.le⟩).hasDerivAt
                (Icc_mem_nhds hs_gt_τ hs_lt_t)
            · exact hasDerivAt_of_Iic_of_Ici
                ((hw_right t.val ⟨hs_gt_τ.le, le_refl t.val⟩).mono_of_mem_nhdsWithin
                  (Icc_mem_nhdsLE hs_gt_τ))
                (hw_Icit t.val (le_refl t.val))
            · exact (hw_Icit s hs_gt_t.le).hasDerivAt (Ici_mem_nhds hs_gt_t)
      have hz_C1 : ContDiff ℝ 1 zExt :=
        contDiff_one_iff_deriv.mpr
          ⟨fun s ↦ (hzDeriv s).differentiableAt, (funext fun s ↦ (hzDeriv s).deriv) ▸ hg_cont⟩
      refine ⟨u₀.toFun, ⟨1, zero_lt_one, zExt, hz_C1.contDiffOn, hz_eq_Icc, fun s ↦ ?_⟩, ?_, ?_⟩
      · have hg_s : g s.1 = F (s, u₀ s) := by dsimp [g]; rw [Set.projIcc_of_mem t.nonneg s.2]
        exact hg_s ▸ hzDeriv s.1
      · intro s; simpa using congr_arg (fun c : ContCurve n τ ↦ c s) hu_left
      · intro s
        simpa using congr_arg (fun c : ContCurve n (subInterval t τ h) ↦ c s) hu_right

/-- Reusable $C^1$ gluing theorem for two continuous time-varying vector fields $F_1$ on
$[0, \tau] \times \mathbb{R}^n$ and $F_2$ on $[0, t - \tau] \times \mathbb{R}^n$ that agree along
the junction slice $\{\tau\} \times \mathbb{R}^n \simeq \{0\} \times \mathbb{R}^n$. -/
theorem gluing_c1_ode_on_interval {n : ℕ} (t τ : ContInterval) (h : τ.val ≤ t.val)
    (F₁ : Set.Icc (0 : ℝ) τ.val × (Fin n → ℝ) → (Fin n → ℝ)) (hF₁ : Continuous F₁)
    (F₂ : Set.Icc (0 : ℝ) (subInterval t τ h).val × (Fin n → ℝ) → (Fin n → ℝ))
    (hF₂ : Continuous F₂)
    (hF_match : ∀ y : Fin n → ℝ,
      F₁ (⟨τ.val, τ.nonneg, le_refl τ.val⟩, y) =
        F₂ (⟨0, le_refl 0, (subInterval t τ h).nonneg⟩, y))
    (x₁ : Set.Icc (0 : ℝ) τ.val → (Fin n → ℝ))
    (x₂ : Set.Icc (0 : ℝ) (subInterval t τ h).val → (Fin n → ℝ))
    (hx₁ : IsC1TimeVaryingODESol n τ F₁ x₁)
    (hx₂ : IsC1TimeVaryingODESol n (subInterval t τ h) F₂ x₂)
    (hmatch : x₂ ⟨0, le_refl 0, (subInterval t τ h).nonneg⟩ =
      x₁ ⟨τ.val, τ.nonneg, le_refl τ.val⟩) :
    ∃ (F : Set.Icc (0 : ℝ) t.val × (Fin n → ℝ) → (Fin n → ℝ))
      (x₀ : Set.Icc (0 : ℝ) t.val → (Fin n → ℝ)),
      Continuous F ∧ IsC1TimeVaryingODESol n t F x₀ ∧
      (∀ s : Set.Icc (0 : ℝ) τ.val,
        x₀ ⟨s.1 + (leftHom τ t h).offset, (leftHom τ t h).add_offset_mem_Icc s.2⟩ = x₁ s) ∧
      ∀ s : Set.Icc (0 : ℝ) (subInterval t τ h).val,
        x₀ ⟨s.1 + (rightHom τ t h).offset, (rightHom τ t h).add_offset_mem_Icc s.2⟩ = x₂ s := by
  let F : Set.Icc (0 : ℝ) t.val × (Fin n → ℝ) → (Fin n → ℝ) := fun p ↦
    if p.1.1 ≤ τ.val then F₁ (Set.projIcc 0 τ.val τ.nonneg p.1.1, p.2)
    else F₂ (Set.projIcc 0 (subInterval t τ h).val (subInterval t τ h).nonneg (p.1.1 - τ.val), p.2)
  have hF : Continuous F := by
    refine Continuous.if_le
      (hF₁.comp ((continuous_projIcc.comp (continuous_subtype_val.comp continuous_fst)).prodMk
        continuous_snd))
      (hF₂.comp ((continuous_projIcc.comp ((continuous_subtype_val.comp continuous_fst).sub
        continuous_const)).prodMk continuous_snd))
      (continuous_subtype_val.comp continuous_fst) continuous_const (fun p hp ↦ ?_)
    have hpt : p.1.1 = τ.val := hp
    change F₁ (Set.projIcc 0 τ.val τ.nonneg p.1.1, p.2) =
      F₂ (Set.projIcc 0 (subInterval t τ h).val (subInterval t τ h).nonneg (p.1.1 - τ.val), p.2)
    rw [hpt, Set.projIcc_of_mem τ.nonneg ⟨τ.nonneg, le_refl _⟩, sub_self,
      Set.projIcc_of_mem (subInterval t τ h).nonneg ⟨le_refl 0, (subInterval t τ h).nonneg⟩]
    exact hF_match p.2
  have hx₁' : IsC1TimeVaryingODESol n τ
      (fun p ↦ F (⟨p.1.1, p.1.2.1, p.1.2.2.trans h⟩, p.2)) x₁ := by
    have heqF₁ : (fun p : Set.Icc (0 : ℝ) τ.val × (Fin n → ℝ) ↦
        F (⟨p.1.1, p.1.2.1, p.1.2.2.trans h⟩, p.2)) = F₁ := by
      funext p
      change (if p.1.1 ≤ τ.val then F₁ (Set.projIcc 0 τ.val τ.nonneg p.1.1, p.2)
        else F₂ (Set.projIcc 0 (subInterval t τ h).val (subInterval t τ h).nonneg
          (p.1.1 - τ.val), p.2)) = F₁ p
      rw [ite_eq_left p.1.2.2, Set.projIcc_of_mem τ.nonneg p.1.2]
    rwa [heqF₁]
  have hx₂' : IsC1TimeVaryingODESol n (subInterval t τ h)
      (fun p ↦ F (⟨p.1.1 + τ.val, (rightHom τ t h).add_offset_mem_Icc p.1.2⟩, p.2)) x₂ := by
    have heqF₂ : (fun p : Set.Icc (0 : ℝ) (subInterval t τ h).val × (Fin n → ℝ) ↦
        F (⟨p.1.1 + τ.val, (rightHom τ t h).add_offset_mem_Icc p.1.2⟩, p.2)) = F₂ := by
      funext p
      change (if p.1.1 + τ.val ≤ τ.val then F₁ (Set.projIcc 0 τ.val τ.nonneg (p.1.1 + τ.val), p.2)
        else F₂ (Set.projIcc 0 (subInterval t τ h).val (subInterval t τ h).nonneg
          (p.1.1 + τ.val - τ.val), p.2)) = F₂ p
      by_cases hp0 : p.1.1 = 0
      · have hp_eq : p.1 = ⟨0, le_refl 0, (subInterval t τ h).nonneg⟩ := Subtype.ext hp0
        rw [hp0, zero_add, ite_eq_left (le_refl τ.val),
          Set.projIcc_of_mem τ.nonneg ⟨τ.nonneg, le_refl τ.val⟩, hF_match p.2, ← hp_eq]
      · have hp_pos : 0 < p.1.1 := lt_of_le_of_ne p.1.2.1 (Ne.symm hp0)
        have hnot : ¬ (p.1.1 + τ.val ≤ τ.val) := by linarith
        rw [ite_eq_right hnot, add_sub_cancel_right,
          Set.projIcc_of_mem (subInterval t τ h).nonneg p.1.2]
    rwa [heqF₂]
  obtain ⟨x₀, hx₀, hleft, hright⟩ := gluing_c1_ode_with_target t τ h F hF x₁ x₂ hx₁' hx₂' hmatch
  exact ⟨F, x₀, hF, hx₀, hleft, hright⟩

/-- Carrier type of sections of $\mathfrak{B}_f(\tau)$: pairs $(x, \vartheta)$ where
$x \in \mathcal{C}^1([0, \tau], \mathbb{R}^n)$ solves $\dot{x}(t) = f(t - \vartheta, x(t))$. -/
@[ext]
structure ODEBehaviourSection (n : ℕ) (f : ℝ × (Fin n → ℝ) → (Fin n → ℝ)) (τ : ContInterval) where
  /-- Curve component $x : [0, \tau] \to \mathbb{R}^n$. -/
  curve : Set.Icc (0 : ℝ) τ.val → (Fin n → ℝ)
  /-- Time-reference parameter $\vartheta \in \mathbb{R}$. -/
  shiftTime : ℝ
  /-- Proof that `curve` solves $\dot{x}(t) = f(t - \vartheta, x(t))$ on $[0, \tau]$. -/
  isSol : IsODESolCurve n f τ curve shiftTime

/-- Restriction of an `ODEBehaviourSection` along a morphism in `ContInterval`. -/
@[expose] def ODEBehaviourSection.shift {n : ℕ} {f : ℝ × (Fin n → ℝ) → (Fin n → ℝ)}
    {τ₁ τ₀ : ContInterval} (s : τ₀ ⟶ τ₁) (p : ODEBehaviourSection n f τ₁) :
    ODEBehaviourSection n f τ₀ where
  curve t := p.curve ⟨t.1 + s.offset, s.add_offset_mem_Icc t.2⟩
  shiftTime := p.shiftTime - s.offset
  isSol := by exact p.isSol.shift s

/-- Evaluation of `ODEBehaviourSection.shift` on the curve component. -/
@[simp]
theorem ODEBehaviourSection.shift_curve {n : ℕ} {f : ℝ × (Fin n → ℝ) → (Fin n → ℝ)}
    {τ₁ τ₀ : ContInterval} (s : τ₀ ⟶ τ₁) (p : ODEBehaviourSection n f τ₁)
    (t : Set.Icc (0 : ℝ) τ₀.val) :
    (p.shift s).curve t = p.curve ⟨t.1 + s.offset, s.add_offset_mem_Icc t.2⟩ := rfl

/-- Evaluation of `ODEBehaviourSection.shift` on the shift-time parameter. -/
@[simp]
theorem ODEBehaviourSection.shift_shiftTime {n : ℕ} {f : ℝ × (Fin n → ℝ) → (Fin n → ℝ)}
    {τ₁ τ₀ : ContInterval} (s : τ₀ ⟶ τ₁) (p : ODEBehaviourSection n f τ₁) :
    (p.shift s).shiftTime = p.shiftTime - s.offset := rfl

/-- Pointwise extensionality on `ODEBehaviourSection`. -/
theorem ODEBehaviourSection.ext_apply {n : ℕ} {f : ℝ × (Fin n → ℝ) → (Fin n → ℝ)}
    {τ : ContInterval} {p q : ODEBehaviourSection n f τ}
    (hc : ∀ t : Set.Icc (0 : ℝ) τ.val, p.curve t = q.curve t)
    (hϑ : p.shiftTime = q.shiftTime) : p = q :=
  ODEBehaviourSection.ext (funext hc) hϑ

/-- Shifting an `ODEBehaviourSection` along the identity morphism leaves it unchanged. -/
@[simp]
theorem ODEBehaviourSection.shift_id {n : ℕ} {f : ℝ × (Fin n → ℝ) → (Fin n → ℝ)}
    {τ : ContInterval} (p : ODEBehaviourSection n f τ) : p.shift (𝟙 τ) = p :=
  ODEBehaviourSection.ext_apply
    (fun t ↦ congr_arg p.curve (Subtype.ext (add_zero t.1))) (sub_zero p.shiftTime)

/-- Shifting an `ODEBehaviourSection` along a composite morphism composes contravariantly. -/
@[simp]
theorem ODEBehaviourSection.shift_comp {n : ℕ} {f : ℝ × (Fin n → ℝ) → (Fin n → ℝ)}
    {τ₂ τ₁ τ₀ : ContInterval} (s : τ₀ ⟶ τ₁) (t : τ₁ ⟶ τ₂)
    (p : ODEBehaviourSection n f τ₂) : p.shift (s ≫ t) = (p.shift t).shift s :=
  ODEBehaviourSection.ext_apply
    (fun r ↦ congr_arg p.curve (Subtype.ext (add_assoc r.1 s.offset t.offset).symm))
    (by change p.shiftTime - (s.offset + t.offset) = p.shiftTime - t.offset - s.offset; ring)

/-- Continuous interval sheaf $\mathfrak{B}_f$ realizing the ordinary differential equation
$\dot{x}(t) = f(t, x(t))$ for continuous $f : \mathbb{R} \times \mathbb{R}^n \to \mathbb{R}^n$,
assigning to $\tau \ge 0$ all pairs $(x, \vartheta)$ where $x \in \mathcal{C}^1([0, \tau],
\mathbb{R}^n)$ satisfies $\dot{x}(t) = f(t - \vartheta, x(t))$. -/
@[expose] def odeBehaviourSheaf (n : ℕ) (f : ℝ × (Fin n → ℝ) → (Fin n → ℝ))
    (hf : Continuous f) : ContIntervalSheaf where
  presheaf :=
    { obj := fun A ↦ ODEBehaviourSection n f A.unop
      map := fun s ↦ TypeCat.ofHom (ODEBehaviourSection.shift s.unop)
      map_id := by intro A; apply TypeCat.homEquiv.injective; funext p; exact p.shift_id
      map_comp := by
        intro A B C s₁ s₂; apply TypeCat.homEquiv.injective; funext p
        exact p.shift_comp s₂.unop s₁.unop }
  isSheaf :=
    { locality := fun t τ h x y hleft hright ↦ by
        have hϑ : x.shiftTime = y.shiftTime := by
          simpa using congr_arg (fun p : ODEBehaviourSection n f τ ↦ p.shiftTime) hleft
        refine ODEBehaviourSection.ext_apply (fun s ↦ ?_) hϑ
        rcases le_total s.1 τ.val with hs | hs
        · have hval := congr_arg (fun p : ODEBehaviourSection n f τ ↦ p.curve ⟨s.1, s.2.1, hs⟩)
            hleft
          simpa using hval
        · have hs_sub : s.1 - τ.val ∈ Set.Icc (0 : ℝ) (subInterval t τ h).val :=
            ⟨sub_nonneg.mpr hs, by simp [subInterval_val, s.2.2]⟩
          have hval := congr_arg
            (fun p : ODEBehaviourSection n f (subInterval t τ h) ↦ p.curve ⟨s.1 - τ.val, hs_sub⟩)
            hright
          change x.curve ⟨s.1 - τ.val + τ.val, _⟩ = y.curve ⟨s.1 - τ.val + τ.val, _⟩ at hval
          have hsub_add : (⟨s.1 - τ.val + τ.val,
              (rightHom τ t h).add_offset_mem_Icc hs_sub⟩ : Set.Icc (0 : ℝ) t.val) = s :=
            Subtype.ext (sub_add_cancel s.1 τ.val)
          rwa [hsub_add] at hval
      gluing := fun t τ h x₁ x₂ hcompat ↦ by
        have hϑ : x₂.shiftTime = x₁.shiftTime - τ.val := by
          simpa using congr_arg (fun p : ODEBehaviourSection n f zeroInterval ↦ p.shiftTime) hcompat
        have hmatch : x₂.curve ⟨0, le_refl 0, (subInterval t τ h).nonneg⟩ =
            x₁.curve ⟨τ.val, τ.nonneg, le_refl τ.val⟩ := by
          have hval := congr_arg
            (fun p : ODEBehaviourSection n f zeroInterval ↦ p.curve ⟨0, le_refl 0, le_refl 0⟩)
            hcompat
          change x₂.curve ⟨0 + 0, _⟩ = x₁.curve ⟨0 + τ.val, _⟩ at hval
          have hL : (⟨0 + 0, (startPtHom (subInterval t τ h)).add_offset_mem_Icc
              ⟨le_refl 0, le_refl 0⟩⟩ : Set.Icc (0 : ℝ) (subInterval t τ h).val) =
              ⟨0, le_refl 0, (subInterval t τ h).nonneg⟩ := Subtype.ext (add_zero 0)
          have hR : (⟨0 + τ.val, (endPtHom τ).add_offset_mem_Icc ⟨le_refl 0, le_refl 0⟩⟩ :
              Set.Icc (0 : ℝ) τ.val) = ⟨τ.val, τ.nonneg, le_refl τ.val⟩ :=
            Subtype.ext (zero_add τ.val)
          rwa [hL, hR] at hval
        let F : Set.Icc (0 : ℝ) t.val × (Fin n → ℝ) → (Fin n → ℝ) :=
          fun p ↦ f (p.1.1 - x₁.shiftTime, p.2)
        have hF : Continuous F :=
          hf.comp (((continuous_subtype_val.comp continuous_fst).sub continuous_const).prodMk
            continuous_snd)
        have hx₁' : IsC1TimeVaryingODESol n τ
            (fun p ↦ F (⟨p.1.1, p.1.2.1, p.1.2.2.trans h⟩, p.2)) x₁.curve :=
          (isODESolCurve_iff_isC1TimeVaryingODESol n f τ x₁.curve x₁.shiftTime).mp x₁.isSol
        have hx₂' : IsC1TimeVaryingODESol n (subInterval t τ h)
            (fun p ↦ F (⟨p.1.1 + τ.val, (rightHom τ t h).add_offset_mem_Icc p.1.2⟩, p.2))
            x₂.curve := by
          have hx₂_raw := (isODESolCurve_iff_isC1TimeVaryingODESol n f (subInterval t τ h)
            x₂.curve x₂.shiftTime).mp x₂.isSol
          have heqF : (fun p : Set.Icc (0 : ℝ) (subInterval t τ h).val × (Fin n → ℝ) ↦
              f (p.1.1 - x₂.shiftTime, p.2)) =
                fun p ↦ F (⟨p.1.1 + τ.val, (rightHom τ t h).add_offset_mem_Icc p.1.2⟩, p.2) := by
            funext p; dsimp [F]; rw [hϑ]; exact congr_arg f (Prod.ext (by ring) rfl)
          rwa [← heqF]
        obtain ⟨x₀, hx₀, hleft, hright⟩ :=
          gluing_c1_ode_with_target t τ h F hF x₁.curve x₂.curve hx₁' hx₂' hmatch
        exact ⟨⟨x₀, x₁.shiftTime,
            (isODESolCurve_iff_isC1TimeVaryingODESol n f t x₀ x₁.shiftTime).mpr hx₀⟩,
          ODEBehaviourSection.ext_apply hleft (sub_zero x₁.shiftTime),
          ODEBehaviourSection.ext_apply hright hϑ.symm⟩ }

/-- Object sections of `odeBehaviourSheaf n f hf` over $\tau$. -/
theorem odeBehaviourSheaf_obj (n : ℕ) (f : ℝ × (Fin n → ℝ) → (Fin n → ℝ))
    (hf : Continuous f) (τ : ContInterval) :
    (odeBehaviourSheaf n f hf).presheaf.obj (op τ) = ODEBehaviourSection n f τ := rfl

/-- Restriction maps of `odeBehaviourSheaf n f hf` shift curves forward and subtract the offset. -/
theorem odeBehaviourSheaf_map_apply (n : ℕ) (f : ℝ × (Fin n → ℝ) → (Fin n → ℝ))
    (hf : Continuous f) {τ₁ τ₀ : ContInterval} (s : τ₀ ⟶ τ₁)
    (p : ODEBehaviourSection n f τ₁) :
    (odeBehaviourSheaf n f hf).presheaf.map s.op p = p.shift s := rfl

/-- Explicit characterization of the gluing compatibility condition in `odeBehaviourSheaf`: two
local sections $(x_1, \vartheta_1) \in \mathfrak{B}_f(\tau)$ and $(x_2, \vartheta_2) \in
\mathfrak{B}_f(t - \tau)$ agree at the junction if and only if $\vartheta_2 = \vartheta_1 - \tau$
and $x_2(0) = x_1(\tau)$. -/
theorem odeBehaviourSheaf_gluing_compat_iff (n : ℕ)
    (f : ℝ × (Fin n → ℝ) → (Fin n → ℝ)) (hf : Continuous f)
    (t τ : ContInterval) (h : τ.val ≤ t.val)
    (x₁ : ODEBehaviourSection n f τ)
    (x₂ : ODEBehaviourSection n f (subInterval t τ h)) :
    (odeBehaviourSheaf n f hf).presheaf.map (startPtHom (subInterval t τ h)).op x₂ =
      (odeBehaviourSheaf n f hf).presheaf.map (endPtHom τ).op x₁ ↔
      x₂.shiftTime = x₁.shiftTime - τ.val ∧
      x₂.curve ⟨0, le_refl 0, (subInterval t τ h).nonneg⟩ =
        x₁.curve ⟨τ.val, τ.nonneg, le_refl τ.val⟩ := by
  constructor
  · intro hcompat
    have h1 := congr_arg (fun p : ODEBehaviourSection n f zeroInterval ↦ p.shiftTime) hcompat
    have h2 := congr_arg
      (fun p : ODEBehaviourSection n f zeroInterval ↦ p.curve ⟨0, le_refl 0, le_refl 0⟩) hcompat
    simp only [odeBehaviourSheaf_map_apply, ODEBehaviourSection.shift_shiftTime,
      ODEBehaviourSection.shift_curve, startPtHom_offset, endPtHom_offset, sub_zero,
      zero_add] at h1 h2
    exact ⟨h1, h2⟩
  · rintro ⟨hϑ, hmatch⟩
    refine ODEBehaviourSection.ext_apply (fun s ↦ ?_) ?_
    · have hs0 : s.1 = 0 := le_antisymm s.2.2 s.2.1
      have hL : (⟨s.1 + (startPtHom (subInterval t τ h)).offset,
          (startPtHom (subInterval t τ h)).add_offset_mem_Icc s.2⟩ :
            Set.Icc (0 : ℝ) (subInterval t τ h).val) =
          ⟨0, le_refl 0, (subInterval t τ h).nonneg⟩ := Subtype.ext (by simp [hs0])
      have hR : (⟨s.1 + (endPtHom τ).offset, (endPtHom τ).add_offset_mem_Icc s.2⟩ :
          Set.Icc (0 : ℝ) τ.val) = ⟨τ.val, τ.nonneg, le_refl τ.val⟩ := Subtype.ext (by simp [hs0])
      exact (congr_arg x₂.curve hL).trans (hmatch.trans (congr_arg x₁.curve hR.symm))
    · simp [odeBehaviourSheaf_map_apply, hϑ]

/-- Predicate that $x : [t_0, t_1] \to \mathbb{R}^n$ extends to a $C^1$ curve on
$(t_0 - \varepsilon, t_1 + \varepsilon)$ satisfying $\dot{x}(t) = f(t, x(t))$ for all
$t \in [t_0, t_1]$. -/
@[expose] def IsODESolOnIcc (n : ℕ) (f : ℝ × (Fin n → ℝ) → (Fin n → ℝ)) (t₀ t₁ : ℝ)
    (x : Set.Icc t₀ t₁ → (Fin n → ℝ)) : Prop :=
  ∃ (ε : ℝ) (_ : 0 < ε) (xExt : ℝ → (Fin n → ℝ)),
    ContDiffOn ℝ 1 xExt (Set.Ioo (t₀ - ε) (t₁ + ε)) ∧
    (∀ t : Set.Icc t₀ t₁, xExt t.1 = x t) ∧
    ∀ t : Set.Icc t₀ t₁, HasDerivAt xExt (f (t.1, x t)) t.1

/-- Definitional unfolding of `IsODESolOnIcc`. -/
theorem IsODESolOnIcc_def (n : ℕ) (f : ℝ × (Fin n → ℝ) → (Fin n → ℝ)) (t₀ t₁ : ℝ)
    (x : Set.Icc t₀ t₁ → (Fin n → ℝ)) :
    IsODESolOnIcc n f t₀ t₁ x ↔
      ∃ (ε : ℝ) (_ : 0 < ε) (xExt : ℝ → (Fin n → ℝ)),
        ContDiffOn ℝ 1 xExt (Set.Ioo (t₀ - ε) (t₁ + ε)) ∧
        (∀ t : Set.Icc t₀ t₁, xExt t.1 = x t) ∧
        ∀ t : Set.Icc t₀ t₁, HasDerivAt xExt (f (t.1, x t)) t.1 := Iff.rfl

/-- Bijection between $C^1$ solutions of $\dot{x}(t) = f(t, x(t))$ on $[t_0, t_1]$ ($t_0 \le t_1$)
and the fiber of `(odeBehaviourSheaf n f hf).presheaf.obj (op ⟨t₁ - t₀, _⟩)` at shift parameter
$\vartheta = -t_0$, given by $x \mapsto (s \mapsto x(s + t_0), -t_0)$. -/
@[expose] def odeIntervalSolEquiv (n : ℕ) (f : ℝ × (Fin n → ℝ) → (Fin n → ℝ)) (hf : Continuous f)
    {t₀ t₁ : ℝ} (h : t₀ ≤ t₁) :
    { x : Set.Icc t₀ t₁ → (Fin n → ℝ) // IsODESolOnIcc n f t₀ t₁ x } ≃
      { p : (odeBehaviourSheaf n f hf).presheaf.obj (op ⟨t₁ - t₀, sub_nonneg.mpr h⟩) //
          (p : ODEBehaviourSection n f ⟨t₁ - t₀, sub_nonneg.mpr h⟩).shiftTime = -t₀ } where
  toFun x :=
    let p₀ : ODEBehaviourSection n f ⟨t₁ - t₀, sub_nonneg.mpr h⟩ :=
      ⟨fun s ↦ x.1 ⟨s.1 + t₀, by linarith [s.2.1], by linarith [s.2.2]⟩, -t₀, by
        obtain ⟨ε, hε, xExt, hC1, heq, hderiv⟩ := x.2
        refine ⟨ε, hε, fun r ↦ xExt (r + t₀), ?_, ?_, ?_⟩
        · refine hC1.comp (contDiff_id.add contDiff_const).contDiffOn fun r hr ↦ ?_
          exact ⟨by linarith [hr.1], by linarith [hr.2]⟩
        · intro s; exact heq ⟨s.1 + t₀, by linarith [s.2.1], by linarith [s.2.2]⟩
        · intro s
          have hd1 := hderiv ⟨s.1 + t₀, by linarith [s.2.1], by linarith [s.2.2]⟩
          simpa [sub_neg_eq_add] using hd1.comp_add_const s.1 t₀⟩
    ⟨p₀, rfl⟩
  invFun p :=
    let q : ODEBehaviourSection n f ⟨t₁ - t₀, sub_nonneg.mpr h⟩ := p.1
    ⟨fun t ↦ q.curve ⟨t.1 - t₀, by linarith [t.2.1], by linarith [t.2.2]⟩, by
      obtain ⟨ε, hε, yExt, hC1, heq, hderiv⟩ := q.isSol
      have hϑ : q.shiftTime = -t₀ := p.2
      refine ⟨ε, hε, fun r ↦ yExt (r - t₀), ?_, ?_, ?_⟩
      · refine hC1.comp (contDiff_id.sub contDiff_const).contDiffOn fun r hr ↦ ?_
        exact ⟨by linarith [hr.1], by linarith [hr.2]⟩
      · intro t; exact heq ⟨t.1 - t₀, by linarith [t.2.1], by linarith [t.2.2]⟩
      · intro t
        have hd1 := hderiv ⟨t.1 - t₀, by linarith [t.2.1], by linarith [t.2.2]⟩
        have hd := hd1.comp_sub_const t.1 t₀
        have ht_eq : (t.1 - t₀) - q.shiftTime = t.1 := by rw [hϑ]; ring
        rwa [ht_eq] at hd⟩
  left_inv x := by
    ext t i; exact congr_fun (congr_arg x.1 (Subtype.ext (sub_add_cancel t.1 t₀))) i
  right_inv p := by
    apply Subtype.ext
    exact ODEBehaviourSection.ext_apply
      (fun s ↦ congr_arg (p.1 : ODEBehaviourSection n f _).curve
        (Subtype.ext (add_sub_cancel_right s.1 t₀))) p.2.symm

/-- Action of `odeIntervalSolEquiv` on the curve component. -/
@[simp]
theorem odeIntervalSolEquiv_apply_curve (n : ℕ) (f : ℝ × (Fin n → ℝ) → (Fin n → ℝ))
    (hf : Continuous f) {t₀ t₁ : ℝ} (h : t₀ ≤ t₁)
    (x : { x : Set.Icc t₀ t₁ → (Fin n → ℝ) // IsODESolOnIcc n f t₀ t₁ x })
    (s : Set.Icc (0 : ℝ) (t₁ - t₀)) :
    ((odeIntervalSolEquiv n f hf h x).1 : ODEBehaviourSection n f _).curve s =
      x.1 ⟨s.1 + t₀, by linarith [s.2.1], by linarith [s.2.2]⟩ := rfl

/-- Counterexample witnessing that for $f(t, x) = t$ on $[t_0, t_1] = [1, 2]$, the $C^1$ solution
$x(t) = t^2 / 2$ of $\dot{x}(t) = f(t, x(t))$ mapped with positive shift $+t_0 = +1$ (instead of
$-t_0 = -1$) does not belong to `odeBehaviourSheaf` at length $2 - 1 = 1$. -/
theorem ode_positive_shift_not_sol :
    let f : ℝ × (Fin 1 → ℝ) → (Fin 1 → ℝ) := fun p _ ↦ p.1
    let x : Set.Icc (1 : ℝ) 2 → (Fin 1 → ℝ) := fun t _ ↦ t.1 ^ 2 / 2
    Continuous f ∧ IsODESolOnIcc 1 f 1 2 x ∧
      ¬ IsODESolCurve 1 f ⟨2 - 1, by norm_num⟩
          (fun s ↦ x ⟨s.1 + 1, by linarith [s.2.1], by linarith [s.2.2]⟩) 1 := by
  intro f x
  refine ⟨continuous_pi fun _ ↦ continuous_fst, ?_, ?_⟩
  · refine ⟨1, zero_lt_one, fun r _ ↦ r ^ 2 / 2, ?_, fun _ ↦ rfl, fun t ↦ ?_⟩
    · exact (contDiff_pi.mpr fun _ ↦ (contDiff_id.pow 2).div_const 2).contDiffOn
    · refine hasDerivAt_pi.mpr fun _ ↦ ?_
      have hd : HasDerivAt (fun r : ℝ ↦ r ^ 2 / 2) t.1 t.1 := by
        have h2 := ((hasDerivAt_id t.1).pow 2).div_const 2
        simpa [two_mul] using h2
      simpa [f] using hd
  · rintro ⟨ε, _, yExt, _, hyEq, hyDeriv⟩
    let τ : ContInterval := ⟨2 - 1, by norm_num⟩
    have hτ_pos : 0 < τ.val := by norm_num [τ]
    let zExt : ℝ → (Fin 1 → ℝ) := fun r _ ↦ (r + 1) ^ 2 / 2
    have hzEq : ∀ s : Set.Icc (0 : ℝ) τ.val,
        zExt s.1 = x ⟨s.1 + 1, by linarith [s.2.1], by linarith [s.2.2]⟩ := fun _ ↦ rfl
    let s0 : Set.Icc (0 : ℝ) τ.val := ⟨0, le_refl 0, τ.nonneg⟩
    have hzDeriv0 : HasDerivAt zExt (fun _ ↦ 1) s0.1 := by
      refine hasDerivAt_pi.mpr fun _ ↦ ?_
      have hinner : HasDerivAt (fun r : ℝ ↦ r + 1) 1 (0 : ℝ) := by
        simpa using (hasDerivAt_id (0 : ℝ)).add_const 1
      have hsq : HasDerivAt (fun r : ℝ ↦ (r + 1) ^ 2 / 2) ((2 * (0 + 1) ^ 1 * 1) / 2) 0 :=
        (hinner.pow 2).div_const 2
      simpa using hsq
    have heq_v := (hasDerivWithinAt_Icc_unique_of_pos hτ_pos hyEq hzEq (hyDeriv s0) hzDeriv0).1
    have h0 := congr_fun heq_v 0
    dsimp [f, s0] at h0; norm_num at h0

/-! ### Continuous dynamical systems and linear continuous dynamical systems -/

/-- A continuous dynamical system in the behavioural sheaf framework is a continuous interval
sheaf over $\mathbf{Int}$. -/
abbrev ContDynamicalSystem := ContIntervalSheaf

/-- Continuous interval sheaf condition for a presheaf over $\mathbf{Int}$ taking values in the
category `ModuleCat ℝ` of real vector spaces. -/
structure IsLinearContIntervalSheaf (F : ContIntervalᵒᵖ ⥤ ModuleCat.{0} ℝ) : Prop where
  /-- Locality of sections over $[0, t]$ restricted to $[0, \tau]$ and $[\tau, t]$. -/
  locality :
    ∀ (t τ : ContInterval) (h : τ.val ≤ t.val) (x y : F.obj (op t)),
      F.map (leftHom τ t h).op x = F.map (leftHom τ t h).op y →
      F.map (rightHom τ t h).op x = F.map (rightHom τ t h).op y →
      x = y
  /-- Gluing of compatible sections on $[0, \tau]$ and $[0, t - \tau]$ to $[0, t]$. -/
  gluing :
    ∀ (t τ : ContInterval) (h : τ.val ≤ t.val)
      (x₁ : F.obj (op τ)) (x₂ : F.obj (op (subInterval t τ h))),
      F.map (startPtHom (subInterval t τ h)).op x₂ = F.map (endPtHom τ).op x₁ →
      ∃ x₀ : F.obj (op t),
        F.map (leftHom τ t h).op x₀ = x₁ ∧
        F.map (rightHom τ t h).op x₀ = x₂

/-- A linear continuous dynamical system is a continuous interval sheaf over $\mathbf{Int}$ taking
values in the category `ModuleCat ℝ` of real vector spaces. -/
structure LinearContDynamicalSystem where
  /-- Underlying `ModuleCat ℝ`-valued presheaf on $\mathbf{Int}$. -/
  presheaf : ContIntervalᵒᵖ ⥤ ModuleCat.{0} ℝ
  /-- Proof that `presheaf` satisfies continuous-interval locality and gluing. -/
  isSheaf : IsLinearContIntervalSheaf presheaf

/-- Forgetful projection sending a `LinearContDynamicalSystem` to its underlying `Type`-valued
`ContDynamicalSystem`. -/
def LinearContDynamicalSystem.toContDynamicalSystem
    (L : LinearContDynamicalSystem) : ContDynamicalSystem where
  presheaf :=
    { obj := fun A ↦ L.presheaf.obj A
      map := fun f ↦ TypeCat.ofHom fun x ↦ L.presheaf.map f x
      map_id := by intro A; ext x; simp
      map_comp := by intro A B C f g; ext x; simp }
  isSheaf := ⟨L.isSheaf.locality, L.isSheaf.gluing⟩

/-- Concrete linear continuous dynamical system assigning to each continuous interval $\tau$ the
real vector space $\mathcal{C}([0, \tau], \mathbb{R}^n)$ of continuous curves with
$\mathbb{R}$-linear shift restrictions. -/
def linearContCurveSystem (n : ℕ) : LinearContDynamicalSystem where
  presheaf :=
    { obj := fun A ↦ ModuleCat.of ℝ (ContCurve n A.unop)
      map := fun f ↦ ModuleCat.ofHom (ContCurve.shiftLinearMap f.unop)
      map_id := by
        intro A; ext u t i
        exact congr_fun (congr_arg (fun c : ContCurve n A.unop ↦ c t) u.shift_id) i
      map_comp := by
        intro A B C f g; ext u t i
        exact congr_fun (congr_arg (fun c : ContCurve n C.unop ↦ c t)
          (u.shift_comp g.unop f.unop)) i }
  isSheaf :=
    { locality := fun t τ h x y hleft hright ↦
        (contCurveSheaf n).isSheaf.locality t τ h x y hleft hright
      gluing := fun t τ h x₁ x₂ hcompat ↦
        (contCurveSheaf n).isSheaf.gluing t τ h x₁ x₂ hcompat }

end Papers.arxiv_2406_01303
