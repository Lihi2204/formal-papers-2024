module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rebecca M. Crossley, Jan-Frederik
   Pietschmann, Markus Schmidtchen, "Existence of weak solutions for a volume-filling model of
   cell invasion into extracellular matrix", arXiv:2407.11228v2, https://arxiv.org/abs/2407.11228v2,
   DOI: https://doi.org/10.1016/j.jde.2025.02.023. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_11228.Defs
public import TauCeti.Analysis.Sobolev.EvolutionSpace.Basic
public import TauCeti.Analysis.Sobolev.W1p.Basic

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Sobolev.W1p.ChainRule
import TauCeti.MeasureTheory.Function.Lp.Indicator

/-!
# Continuous Weak-Solution and Discrete Implicit Euler Predicates

Formalizes the weak-solution predicate (`Definition 1.1`, `\label{def:weak-soln}`) for the
volume-filling cell invasion PDE-ODE system (`\label{eq:main}`) together with the discrete
regularized implicit Euler step and sequence predicates (`\label{eq:implicit-euler}`,
`\label{eq:discretised_u}`, `\label{eq:discretised_m}`) of Crossley, Pietschmann, and Schmidtchen
(`arXiv:2407.11228`).

## Main declarations

* Continuous weak solution predicate:
  `Papers.«arxiv-2407.11228».flux_eq`, `Papers.«arxiv-2407.11228».IsWeakSolution`,
  `Papers.«arxiv-2407.11228».isWeakSolution_iff`, `Papers.«arxiv-2407.11228».IsWeakSolution.pde`,
  `Papers.«arxiv-2407.11228».IsWeakSolution.u_init`,
  `Papers.«arxiv-2407.11228».IsWeakSolution.m_hasWeakDeriv`,
  `Papers.«arxiv-2407.11228».IsWeakSolution.m_primitive`,
  `Papers.«arxiv-2407.11228».IsWeakSolution.m_ode`,
  `Papers.«arxiv-2407.11228».IsWeakSolution.pde_const_test`.
* Discrete regularized implicit Euler step, sequence predicates, and Sobolev product / entropy
  gradient identities:
  `Papers.«arxiv-2407.11228».uValSeq`, `Papers.«arxiv-2407.11228».uValSeq_zero`,
  `Papers.«arxiv-2407.11228».uValSeq_succ`, `Papers.«arxiv-2407.11228».IsDiscreteEulerStep`,
  `Papers.«arxiv-2407.11228».isDiscreteEulerStep_iff`,
  `Papers.«arxiv-2407.11228».IsDiscreteEulerStep.inStrictAdmissibleBox`,
  `Papers.«arxiv-2407.11228».IsDiscreteEulerStep.gradient_w_ae`,
  `Papers.«arxiv-2407.11228».IsDiscreteEulerStep.mobility_gradient_w_ae`,
  `Papers.«arxiv-2407.11228».IsImplicitEulerSeq`,
  `Papers.«arxiv-2407.11228».isImplicitEulerSeq_iff`,
  `Papers.«arxiv-2407.11228».IsImplicitEulerSeq.inAdmissibleBox_step`,
  `Papers.«arxiv-2407.11228».exists_w1p_mul_of_ae_abs_le`.

## Source correspondence

* `arxiv-update.tex` (`arXiv:2407.11228`):
  * Eq. `\label{eq:main}` (`\label{eq:main-cells}`, `\label{eq:main-ECM}`) and Definition
    `\label{def:weak-soln}`: `Papers.«arxiv-2407.11228».IsWeakSolution`,
    `Papers.«arxiv-2407.11228».IsWeakSolution.pde_const_test`.
  * Eq. `\label{eq:implicit-euler}` (`\label{eq:discretised_u}`, `\label{eq:discretised_m}`):
    `Papers.«arxiv-2407.11228».IsDiscreteEulerStep`,
    `Papers.«arxiv-2407.11228».IsImplicitEulerSeq`.

## Formalization notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Set TauCeti TopologicalSpace
open scoped ENNReal InnerProductSpace NNReal Topology

namespace Papers.arxiv_2407_11228

/-! ### 1. Weak Solution Predicate (Definition 1.1) -/

section WeakSolution

/-- Algebraic identity rewriting the cross-diffusion flux
`(1 - u - m) • gu + u • (gu + gm) = (1 - m) • gu + u • gm`. -/
theorem flux_eq {F : Type*} [AddCommGroup F] [Module ℝ F] (u m : ℝ) (gu gm : F) :
    (1 - u - m) • gu + u • (gu + gm) = (1 - m) • gu + u • gm := by
  module

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E]

/-- Weak solution predicate (`def:weak-soln`): `(u, m)` together with the weak time derivative
`dm` of `m` is a weak solution to the cell-invasion PDE-ODE system on `Ω × (0, T)` with
degradation rate `lam` and initial data `(u₀, m₀)`. -/
def IsWeakSolution (Ω : Opens E) (T : ℝ) (hT : 0 < T) (lam : ℝ)
    (u₀ : Lp ℝ 2 (volume.restrict (Ω : Set E))) (m₀ : W1p volume Ω 2)
    (u : EvolutionSpace (W1p.valueL (mu := volume) (Omega := Ω) (p := 2)) 0 T)
    (m : Lp (W1p volume Ω 2) 2 (volume.restrict (Set.Ioo 0 T)))
    (dm : Lp (Lp ℝ 2 (volume.restrict (Ω : Set E))) 2 (volume.restrict (Set.Ioo 0 T))) : Prop :=
  (∀ φ : Lp (W1p volume Ω 2) 2 (volume.restrict (Set.Ioo 0 T)),
    (∫ t in Set.Ioo 0 T, EvolutionSpace.timeDeriv u t (φ t)) +
      ∫ t in Set.Ioo 0 T, ∫ x in (Ω : Set E),
        ⟪(1 - W1p.value (EvolutionSpace.value u t) x - W1p.value (m t) x) •
            W1p.gradient (EvolutionSpace.value u t) x +
          W1p.value (EvolutionSpace.value u t) x •
            (W1p.gradient (EvolutionSpace.value u t) x + W1p.gradient (m t) x),
          W1p.gradient (φ t) x⟫_ℝ =
    ∫ t in Set.Ioo 0 T, ∫ x in (Ω : Set E),
      W1p.value (EvolutionSpace.value u t) x *
        (1 - W1p.value (EvolutionSpace.value u t) x - W1p.value (m t) x) *
        W1p.value (φ t) x) ∧
  EvolutionSpace.toContinuousMap hT u ⟨0, Set.left_mem_Icc.mpr hT.le⟩ = u₀ ∧
  HasWeakLineDerivOn volume ⟨Set.Ioo 0 T, isOpen_Ioo⟩ (fun t ↦ W1p.value (m t)) dm 1 ∧
  (fun t ↦ W1p.value (m t)) =ᵐ[volume.restrict (Set.Ioo 0 T)]
    (fun t ↦ W1p.value m₀ + ∫ s in (0 : ℝ)..t, dm s) ∧
  (∀ᵐ t ∂volume.restrict (Set.Ioo 0 T), ∀ᵐ x ∂volume.restrict (Ω : Set E),
    dm t x = -lam * W1p.value (m t) x * W1p.value (EvolutionSpace.value u t) x)

/-- Equivalence unfolding `IsWeakSolution` into its five defining clauses. -/
theorem isWeakSolution_iff (Ω : Opens E) (T : ℝ) (hT : 0 < T) (lam : ℝ)
    (u₀ : Lp ℝ 2 (volume.restrict (Ω : Set E))) (m₀ : W1p volume Ω 2)
    (u : EvolutionSpace (W1p.valueL (mu := volume) (Omega := Ω) (p := 2)) 0 T)
    (m : Lp (W1p volume Ω 2) 2 (volume.restrict (Set.Ioo 0 T)))
    (dm : Lp (Lp ℝ 2 (volume.restrict (Ω : Set E))) 2 (volume.restrict (Set.Ioo 0 T))) :
    IsWeakSolution Ω T hT lam u₀ m₀ u m dm ↔
      (∀ φ : Lp (W1p volume Ω 2) 2 (volume.restrict (Set.Ioo 0 T)),
        (∫ t in Set.Ioo 0 T, EvolutionSpace.timeDeriv u t (φ t)) +
          ∫ t in Set.Ioo 0 T, ∫ x in (Ω : Set E),
            ⟪(1 - W1p.value (EvolutionSpace.value u t) x - W1p.value (m t) x) •
                W1p.gradient (EvolutionSpace.value u t) x +
              W1p.value (EvolutionSpace.value u t) x •
                (W1p.gradient (EvolutionSpace.value u t) x + W1p.gradient (m t) x),
              W1p.gradient (φ t) x⟫_ℝ =
        ∫ t in Set.Ioo 0 T, ∫ x in (Ω : Set E),
          W1p.value (EvolutionSpace.value u t) x *
            (1 - W1p.value (EvolutionSpace.value u t) x - W1p.value (m t) x) *
            W1p.value (φ t) x) ∧
      EvolutionSpace.toContinuousMap hT u ⟨0, Set.left_mem_Icc.mpr hT.le⟩ = u₀ ∧
      HasWeakLineDerivOn volume ⟨Set.Ioo 0 T, isOpen_Ioo⟩ (fun t ↦ W1p.value (m t)) dm 1 ∧
      (fun t ↦ W1p.value (m t)) =ᵐ[volume.restrict (Set.Ioo 0 T)]
        (fun t ↦ W1p.value m₀ + ∫ s in (0 : ℝ)..t, dm s) ∧
      (∀ᵐ t ∂volume.restrict (Set.Ioo 0 T), ∀ᵐ x ∂volume.restrict (Ω : Set E),
        dm t x = -lam * W1p.value (m t) x * W1p.value (EvolutionSpace.value u t) x) :=
  Iff.rfl

/-- Weak PDE formulation tested against arbitrary `L²(0, T; H¹(Ω))` functions. -/
theorem IsWeakSolution.pde {Ω : Opens E} {T : ℝ} {hT : 0 < T} {lam : ℝ}
    {u₀ : Lp ℝ 2 (volume.restrict (Ω : Set E))} {m₀ : W1p volume Ω 2}
    {u : EvolutionSpace (W1p.valueL (mu := volume) (Omega := Ω) (p := 2)) 0 T}
    {m : Lp (W1p volume Ω 2) 2 (volume.restrict (Set.Ioo 0 T))}
    {dm : Lp (Lp ℝ 2 (volume.restrict (Ω : Set E))) 2 (volume.restrict (Set.Ioo 0 T))}
    (h : IsWeakSolution Ω T hT lam u₀ m₀ u m dm)
    (φ : Lp (W1p volume Ω 2) 2 (volume.restrict (Set.Ioo 0 T))) :
    (∫ t in Set.Ioo 0 T, EvolutionSpace.timeDeriv u t (φ t)) +
      ∫ t in Set.Ioo 0 T, ∫ x in (Ω : Set E),
        ⟪(1 - W1p.value (EvolutionSpace.value u t) x - W1p.value (m t) x) •
            W1p.gradient (EvolutionSpace.value u t) x +
          W1p.value (EvolutionSpace.value u t) x •
            (W1p.gradient (EvolutionSpace.value u t) x + W1p.gradient (m t) x),
          W1p.gradient (φ t) x⟫_ℝ =
    ∫ t in Set.Ioo 0 T, ∫ x in (Ω : Set E),
      W1p.value (EvolutionSpace.value u t) x *
        (1 - W1p.value (EvolutionSpace.value u t) x - W1p.value (m t) x) *
        W1p.value (φ t) x :=
  h.1 φ

/-- Initial datum `u(0) = u₀` in `L²(Ω)` via the canonical continuous time trace. -/
theorem IsWeakSolution.u_init {Ω : Opens E} {T : ℝ} {hT : 0 < T} {lam : ℝ}
    {u₀ : Lp ℝ 2 (volume.restrict (Ω : Set E))} {m₀ : W1p volume Ω 2}
    {u : EvolutionSpace (W1p.valueL (mu := volume) (Omega := Ω) (p := 2)) 0 T}
    {m : Lp (W1p volume Ω 2) 2 (volume.restrict (Set.Ioo 0 T))}
    {dm : Lp (Lp ℝ 2 (volume.restrict (Ω : Set E))) 2 (volume.restrict (Set.Ioo 0 T))}
    (h : IsWeakSolution Ω T hT lam u₀ m₀ u m dm) :
    EvolutionSpace.toContinuousMap hT u ⟨0, Set.left_mem_Icc.mpr hT.le⟩ = u₀ :=
  h.2.1

/-- Weak time derivative `∂_t m = dm` on `(0, T)`. -/
theorem IsWeakSolution.m_hasWeakDeriv {Ω : Opens E} {T : ℝ} {hT : 0 < T} {lam : ℝ}
    {u₀ : Lp ℝ 2 (volume.restrict (Ω : Set E))} {m₀ : W1p volume Ω 2}
    {u : EvolutionSpace (W1p.valueL (mu := volume) (Omega := Ω) (p := 2)) 0 T}
    {m : Lp (W1p volume Ω 2) 2 (volume.restrict (Set.Ioo 0 T))}
    {dm : Lp (Lp ℝ 2 (volume.restrict (Ω : Set E))) 2 (volume.restrict (Set.Ioo 0 T))}
    (h : IsWeakSolution Ω T hT lam u₀ m₀ u m dm) :
    HasWeakLineDerivOn volume ⟨Set.Ioo 0 T, isOpen_Ioo⟩ (fun t ↦ W1p.value (m t)) dm 1 :=
  h.2.2.1

/-- Bochner primitive / initial datum `m(t) = m₀ + ∫_0^t dm(s) ds` a.e. on `(0, T)`. -/
theorem IsWeakSolution.m_primitive {Ω : Opens E} {T : ℝ} {hT : 0 < T} {lam : ℝ}
    {u₀ : Lp ℝ 2 (volume.restrict (Ω : Set E))} {m₀ : W1p volume Ω 2}
    {u : EvolutionSpace (W1p.valueL (mu := volume) (Omega := Ω) (p := 2)) 0 T}
    {m : Lp (W1p volume Ω 2) 2 (volume.restrict (Set.Ioo 0 T))}
    {dm : Lp (Lp ℝ 2 (volume.restrict (Ω : Set E))) 2 (volume.restrict (Set.Ioo 0 T))}
    (h : IsWeakSolution Ω T hT lam u₀ m₀ u m dm) :
    (fun t ↦ W1p.value (m t)) =ᵐ[volume.restrict (Set.Ioo 0 T)]
      (fun t ↦ W1p.value m₀ + ∫ s in (0 : ℝ)..t, dm s) :=
  h.2.2.2.1

/-- Pointwise a.e. ECM degradation ODE `dm = -λ m u`. -/
theorem IsWeakSolution.m_ode {Ω : Opens E} {T : ℝ} {hT : 0 < T} {lam : ℝ}
    {u₀ : Lp ℝ 2 (volume.restrict (Ω : Set E))} {m₀ : W1p volume Ω 2}
    {u : EvolutionSpace (W1p.valueL (mu := volume) (Omega := Ω) (p := 2)) 0 T}
    {m : Lp (W1p volume Ω 2) 2 (volume.restrict (Set.Ioo 0 T))}
    {dm : Lp (Lp ℝ 2 (volume.restrict (Ω : Set E))) 2 (volume.restrict (Set.Ioo 0 T))}
    (h : IsWeakSolution Ω T hT lam u₀ m₀ u m dm) :
    ∀ᵐ t ∂volume.restrict (Set.Ioo 0 T), ∀ᵐ x ∂volume.restrict (Ω : Set E),
      dm t x = -lam * W1p.value (m t) x * W1p.value (EvolutionSpace.value u t) x :=
  h.2.2.2.2

private lemma restrict_Ioo_univ_ne_top (T : ℝ) :
    (volume.restrict (Set.Ioo (0 : ℝ) T)) Set.univ ≠ ∞ := by
  rw [Measure.restrict_apply_univ]
  exact measure_Ioo_lt_top.ne

private noncomputable def constTimeTest {V : Type*} [NormedAddCommGroup V]
    (T : ℝ) (φ : V) : Lp V 2 (volume.restrict (Set.Ioo 0 T)) :=
  indicatorConstLp 2 MeasurableSet.univ (restrict_Ioo_univ_ne_top T) φ

private lemma constTimeTest_ae {V : Type*} [NormedAddCommGroup V]
    (T : ℝ) (φ : V) : ∀ᵐ t ∂volume.restrict (Set.Ioo 0 T), constTimeTest T φ t = φ := by
  have hc := indicatorConstLp_coeFn (μ := volume.restrict (Set.Ioo 0 T)) (p := 2)
    (hs := MeasurableSet.univ) (hμs := restrict_Ioo_univ_ne_top T) (c := φ)
  filter_upwards [hc] with t ht
  exact ht.trans (Set.indicator_of_mem (Set.mem_univ t) _)

private lemma integral_apply_constTimeTest {V : Type*} [NormedAddCommGroup V]
    (T : ℝ) (F : ℝ → V → ℝ) (φ : V) :
    (∫ t in Set.Ioo 0 T, F t (constTimeTest T φ t)) = ∫ t in Set.Ioo 0 T, F t φ :=
  integral_congr_ae ((constTimeTest_ae T φ).mono fun t ht ↦ congrArg (F t) ht)

/-- Testing `IsWeakSolution.pde` against any time-independent `φ : W1p volume Ω 2` yields the
time-integrated weak identity for constant-in-time test functions. -/
theorem IsWeakSolution.pde_const_test {Ω : Opens E} {T : ℝ} {hT : 0 < T} {lam : ℝ}
    {u₀ : Lp ℝ 2 (volume.restrict (Ω : Set E))} {m₀ : W1p volume Ω 2}
    {u : EvolutionSpace (W1p.valueL (mu := volume) (Omega := Ω) (p := 2)) 0 T}
    {m : Lp (W1p volume Ω 2) 2 (volume.restrict (Set.Ioo 0 T))}
    {dm : Lp (Lp ℝ 2 (volume.restrict (Ω : Set E))) 2 (volume.restrict (Set.Ioo 0 T))}
    (h : IsWeakSolution Ω T hT lam u₀ m₀ u m dm) (φ : W1p volume Ω 2) :
    (∫ t in Set.Ioo 0 T, EvolutionSpace.timeDeriv u t φ) +
      ∫ t in Set.Ioo 0 T, ∫ x in (Ω : Set E),
        ⟪(1 - W1p.value (EvolutionSpace.value u t) x - W1p.value (m t) x) •
            W1p.gradient (EvolutionSpace.value u t) x +
          W1p.value (EvolutionSpace.value u t) x •
            (W1p.gradient (EvolutionSpace.value u t) x + W1p.gradient (m t) x),
          W1p.gradient φ x⟫_ℝ =
    ∫ t in Set.Ioo 0 T, ∫ x in (Ω : Set E),
      W1p.value (EvolutionSpace.value u t) x *
        (1 - W1p.value (EvolutionSpace.value u t) x - W1p.value (m t) x) *
        W1p.value φ x := by
  have hpde := @IsWeakSolution.pde E _ _ _ _ _ Ω T hT lam u₀ m₀ u m dm h
    (constTimeTest (V := W1p volume Ω 2) T φ)
  have h1 := integral_apply_constTimeTest (V := W1p volume Ω 2) T
    (fun t ψ ↦ EvolutionSpace.timeDeriv u t ψ) φ
  have h2 := integral_apply_constTimeTest (V := W1p volume Ω 2) T (fun t ψ ↦
    ∫ x in (Ω : Set E),
      ⟪(1 - W1p.value (EvolutionSpace.value u t) x - W1p.value (m t) x) •
          W1p.gradient (EvolutionSpace.value u t) x +
        W1p.value (EvolutionSpace.value u t) x •
          (W1p.gradient (EvolutionSpace.value u t) x + W1p.gradient (m t) x),
        W1p.gradient ψ x⟫_ℝ) φ
  have h3 := integral_apply_constTimeTest (V := W1p volume Ω 2) T (fun t ψ ↦
    ∫ x in (Ω : Set E),
      W1p.value (EvolutionSpace.value u t) x *
        (1 - W1p.value (EvolutionSpace.value u t) x - W1p.value (m t) x) *
        W1p.value ψ x) φ
  exact (congrArg₂ (· + ·) h1 h2).symm.trans (hpde.trans h3)

end WeakSolution

/-! ### 2. Discrete Implicit Euler Step and Sequence Predicates -/

section DiscreteEuler

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E]

/-- Combined `L²(Ω)` sequence taking value `u₀` at index `0` and `W1p.value (uSeq (k + 1))` at
positive indices `k + 1`. -/
def uValSeq (Ω : Opens E) (u₀ : Lp ℝ 2 (volume.restrict (Ω : Set E)))
    (uSeq : ℕ → W1p volume Ω 2) : ℕ → Lp ℝ 2 (volume.restrict (Ω : Set E))
  | 0 => u₀
  | k + 1 => W1p.value (uSeq (k + 1))

@[simp]
theorem uValSeq_zero (Ω : Opens E) (u₀ : Lp ℝ 2 (volume.restrict (Ω : Set E)))
    (uSeq : ℕ → W1p volume Ω 2) : uValSeq Ω u₀ uSeq 0 = u₀ := by
  rfl

@[simp]
theorem uValSeq_succ (Ω : Opens E) (u₀ : Lp ℝ 2 (volume.restrict (Ω : Set E)))
    (uSeq : ℕ → W1p volume Ω 2) (k : ℕ) :
    uValSeq Ω u₀ uSeq (k + 1) = W1p.value (uSeq (k + 1)) := by
  rfl

/-- Weak formulation of a single regularized implicit Euler step (together with uniform strict
interior box bounds and the entropy-variable relation `w_k = log u_k - log(1 - u_k - m_k)`)
advancing from `(u_prev, m_prev)` to `(u_k, m_k)` with entropy variable `w_k`. -/
def IsDiscreteEulerStep (Ω : Opens E) (τ lam : ℝ)
    (u_prev m_prev : Lp ℝ 2 (volume.restrict (Ω : Set E)))
    (u_k m_k w_k : W1p volume Ω 2) : Prop :=
  (∃ ε : ℝ, 0 < ε ∧ ∀ᵐ x ∂volume.restrict (Ω : Set E),
      ε ≤ W1p.value u_k x ∧ ε ≤ W1p.value m_k x ∧
        W1p.value u_k x + W1p.value m_k x ≤ 1 - ε) ∧
  (∀ᵐ x ∂volume.restrict (Ω : Set E),
      W1p.value w_k x = entropyVar (W1p.value u_k x) (W1p.value m_k x)) ∧
  (∀ φ : W1p volume Ω 2,
      (∫ x in (Ω : Set E),
          ((τ + W1p.value u_k x * (1 - (W1p.value u_k x + W1p.value m_k x))) *
              ⟪W1p.gradient w_k x, W1p.gradient φ x⟫_ℝ +
            τ * W1p.value w_k x * W1p.value φ x)) =
        ∫ x in (Ω : Set E),
          (W1p.value u_k x * (1 - (W1p.value u_k x + W1p.value m_k x)) -
              (W1p.value u_k x - u_prev x) / τ) *
            W1p.value φ x) ∧
  (∀ᵐ x ∂volume.restrict (Ω : Set E),
      (W1p.value m_k x - m_prev x) / τ =
        -lam * W1p.value m_k x * W1p.value u_k x)

/-- Unfolding equivalence for `IsDiscreteEulerStep`. -/
theorem isDiscreteEulerStep_iff (Ω : Opens E) (τ lam : ℝ)
    (u_prev m_prev : Lp ℝ 2 (volume.restrict (Ω : Set E)))
    (u_k m_k w_k : W1p volume Ω 2) :
    IsDiscreteEulerStep Ω τ lam u_prev m_prev u_k m_k w_k ↔
      (∃ ε : ℝ, 0 < ε ∧ ∀ᵐ x ∂volume.restrict (Ω : Set E),
          ε ≤ W1p.value u_k x ∧ ε ≤ W1p.value m_k x ∧
            W1p.value u_k x + W1p.value m_k x ≤ 1 - ε) ∧
      (∀ᵐ x ∂volume.restrict (Ω : Set E),
          W1p.value w_k x = entropyVar (W1p.value u_k x) (W1p.value m_k x)) ∧
      (∀ φ : W1p volume Ω 2,
          (∫ x in (Ω : Set E),
              ((τ + W1p.value u_k x * (1 - (W1p.value u_k x + W1p.value m_k x))) *
                  ⟪W1p.gradient w_k x, W1p.gradient φ x⟫_ℝ +
                τ * W1p.value w_k x * W1p.value φ x)) =
            ∫ x in (Ω : Set E),
              (W1p.value u_k x * (1 - (W1p.value u_k x + W1p.value m_k x)) -
                  (W1p.value u_k x - u_prev x) / τ) *
                W1p.value φ x) ∧
      (∀ᵐ x ∂volume.restrict (Ω : Set E),
          (W1p.value m_k x - m_prev x) / τ =
            -lam * W1p.value m_k x * W1p.value u_k x) :=
  Iff.rfl

/-- Every iterate satisfying `IsDiscreteEulerStep` lies strictly inside the admissible box. -/
theorem IsDiscreteEulerStep.inStrictAdmissibleBox {Ω : Opens E} {τ lam : ℝ}
    {u_prev m_prev : Lp ℝ 2 (volume.restrict (Ω : Set E))}
    {u_k m_k w_k : W1p volume Ω 2}
    (h : IsDiscreteEulerStep Ω τ lam u_prev m_prev u_k m_k w_k) :
    InStrictAdmissibleBox Ω (W1p.value u_k) (W1p.value m_k) := by
  rcases h.1 with ⟨ε, hε, hae⟩
  rw [inStrictAdmissibleBox_def]
  exact hae.mono fun _ hx ↦ ⟨lt_of_lt_of_le hε hx.1, lt_of_lt_of_le hε hx.2.1,
    lt_of_le_of_lt hx.2.2 (by linarith)⟩

/-- Predicate expressing that `(uSeq, mSeq, wSeq)` is a solution sequence to the regularized
implicit Euler scheme (Eq. `eq:implicit-euler`) starting from admissible initial data `(u₀, m₀)`. -/
def IsImplicitEulerSeq (Ω : Opens E) (τ lam : ℝ)
    (u₀ : Lp ℝ 2 (volume.restrict (Ω : Set E))) (m₀ : W1p volume Ω 2)
    (uSeq mSeq wSeq : ℕ → W1p volume Ω 2) : Prop :=
  InAdmissibleBox Ω u₀ (W1p.value m₀) ∧
  mSeq 0 = m₀ ∧
  ∀ k : ℕ, IsDiscreteEulerStep Ω τ lam (uValSeq Ω u₀ uSeq k) (W1p.value (mSeq k))
    (uSeq (k + 1)) (mSeq (k + 1)) (wSeq (k + 1))

/-- Unfolding equivalence for `IsImplicitEulerSeq`. -/
theorem isImplicitEulerSeq_iff (Ω : Opens E) (τ lam : ℝ)
    (u₀ : Lp ℝ 2 (volume.restrict (Ω : Set E))) (m₀ : W1p volume Ω 2)
    (uSeq mSeq wSeq : ℕ → W1p volume Ω 2) :
    IsImplicitEulerSeq Ω τ lam u₀ m₀ uSeq mSeq wSeq ↔
      InAdmissibleBox Ω u₀ (W1p.value m₀) ∧
      mSeq 0 = m₀ ∧
      ∀ k : ℕ, IsDiscreteEulerStep Ω τ lam (uValSeq Ω u₀ uSeq k) (W1p.value (mSeq k))
        (uSeq (k + 1)) (mSeq (k + 1)) (wSeq (k + 1)) :=
  Iff.rfl

/-- Every iterate `(uValSeq Ω u₀ uSeq k, W1p.value (mSeq k))` (`k : ℕ`) of an implicit Euler
sequence belongs to `InAdmissibleBox Ω`. -/
theorem IsImplicitEulerSeq.inAdmissibleBox_step {Ω : Opens E} {τ lam : ℝ}
    {u₀ : Lp ℝ 2 (volume.restrict (Ω : Set E))} {m₀ : W1p volume Ω 2}
    {uSeq mSeq wSeq : ℕ → W1p volume Ω 2}
    (h : IsImplicitEulerSeq Ω τ lam u₀ m₀ uSeq mSeq wSeq) (k : ℕ) :
    InAdmissibleBox Ω (uValSeq Ω u₀ uSeq k) (W1p.value (mSeq k)) := by
  cases k with
  | zero => simpa [h.2.1] using h.1
  | succ k => exact (h.2.2 k).inStrictAdmissibleBox.inAdmissibleBox

private def quadClamp (B s : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..s, 2 * max (-B) (min t B)

private lemma quadClamp_zero (B : ℝ) : quadClamp B 0 = 0 := by
  simp [quadClamp]

private lemma continuous_quadClampSlope (B : ℝ) :
    Continuous (fun t : ℝ ↦ 2 * max (-B) (min t B)) :=
  continuous_const.mul (continuous_const.max (continuous_id.min continuous_const))

private lemma hasDerivAt_quadClamp (B s : ℝ) :
    HasDerivAt (quadClamp B) (2 * max (-B) (min s B)) s := by
  have hcont := continuous_quadClampSlope B
  exact intervalIntegral.integral_hasStrictDerivAt_right
    (hcont.intervalIntegrable 0 s) (hcont.stronglyMeasurableAtFilter volume (𝓝 s))
    hcont.continuousAt |>.hasDerivAt

private lemma contDiff_quadClamp (B : ℝ) : ContDiff ℝ 1 (quadClamp B) :=
  contDiff_one_iff_deriv.mpr ⟨fun s ↦ (hasDerivAt_quadClamp B s).differentiableAt, by
    have hderiv : deriv (quadClamp B) = fun s ↦ 2 * max (-B) (min s B) :=
      funext fun s ↦ (hasDerivAt_quadClamp B s).deriv
    rw [hderiv]
    exact continuous_quadClampSlope B⟩

private lemma nnnorm_deriv_quadClamp_le {B : ℝ} (hB : 0 ≤ B) (s : ℝ) :
    ‖deriv (quadClamp B) s‖₊ ≤ Real.toNNReal (2 * B) := by
  rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal _ (by positivity),
    (hasDerivAt_quadClamp B s).deriv, Real.norm_eq_abs, abs_le]
  have hlo : -B ≤ max (-B) (min s B) := le_max_left _ _
  have hhi : max (-B) (min s B) ≤ B := max_le (by linarith) (min_le_right _ _)
  exact ⟨by linarith, by linarith⟩

private lemma quadClamp_eq_sq {B s : ℝ} (hs : |s| ≤ B) : quadClamp B s = s ^ 2 := by
  have hs' := abs_le.mp hs
  have hcongr : Set.EqOn (fun t : ℝ ↦ 2 * max (-B) (min t B)) (fun t : ℝ ↦ 2 * t)
      (Set.uIcc 0 s) := by
    intro t ht
    have ht_lo : -B ≤ t := by
      rcases Set.mem_uIcc.mp ht with ⟨h1, _⟩ | ⟨_, h2⟩ <;> linarith [hs'.1]
    have ht_hi : t ≤ B := by
      rcases Set.mem_uIcc.mp ht with ⟨_, h2⟩ | ⟨h1, _⟩ <;> linarith [hs'.2]
    dsimp only
    rw [min_eq_left ht_hi, max_eq_right ht_lo]
  rw [quadClamp, intervalIntegral.integral_congr hcongr]
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun t : ℝ ↦ t ^ 2) (f' := fun t : ℝ ↦ 2 * t)
    (fun t _ ↦ by simpa using (hasDerivAt_pow 2 t))
    ((continuous_const.mul continuous_id).intervalIntegrable 0 s)
  linarith [show (0 : ℝ) ^ 2 = 0 by ring]

private lemma deriv_quadClamp_eq {B s : ℝ} (hs : |s| ≤ B) : deriv (quadClamp B) s = 2 * s := by
  have hs' := abs_le.mp hs
  rw [(hasDerivAt_quadClamp B s).deriv, min_eq_left hs'.2, max_eq_right hs'.1]

/-- The pointwise product of two a.e.-bounded functions `u, v ∈ H¹(Ω)` belongs to `H¹(Ω)` with
Leibniz weak gradient `v • ∇u + u • ∇v` almost everywhere on `Ω`. -/
theorem exists_w1p_mul_of_ae_abs_le (Ω : Opens E) {u v : W1p volume Ω 2} {M : ℝ} (hM : 0 ≤ M)
    (hu : ∀ᵐ x ∂volume.restrict (Ω : Set E), |W1p.value u x| ≤ M)
    (hv : ∀ᵐ x ∂volume.restrict (Ω : Set E), |W1p.value v x| ≤ M) :
    ∃ uv : W1p volume Ω 2,
      (∀ᵐ x ∂volume.restrict (Ω : Set E),
        W1p.value uv x = W1p.value u x * W1p.value v x) ∧
      (∀ᵐ x ∂volume.restrict (Ω : Set E),
        W1p.gradient uv x =
          W1p.value v x • W1p.gradient u x + W1p.value u x • W1p.gradient v x) := by
  have hB : 0 ≤ 2 * M := by positivity
  have hp2 : (2 : ℝ≥0∞) ≠ ∞ := ENNReal.ofNat_ne_top
  let sqOp := W1p.contDiffComp (mu := volume) (Omega := Ω) (p := 2) hp2
    (contDiff_quadClamp (2 * M)) (nnnorm_deriv_quadClamp_le hB) (quadClamp_zero (2 * M))
  refine ⟨(1 / 2 : ℝ) • (sqOp (u + v) - sqOp u - sqOp v), ?_, ?_⟩
  · filter_upwards [hu, hv, W1p.value_add_ae u v,
      W1p.value_smul_ae (1 / 2 : ℝ) (sqOp (u + v) - sqOp u - sqOp v),
      W1p.value_sub_ae (sqOp (u + v) - sqOp u) (sqOp v),
      W1p.value_sub_ae (sqOp (u + v)) (sqOp u),
      W1p.value_contDiffComp_ae hp2 (contDiff_quadClamp (2 * M))
        (nnnorm_deriv_quadClamp_le hB) (quadClamp_zero (2 * M)) (u + v),
      W1p.value_contDiffComp_ae hp2 (contDiff_quadClamp (2 * M))
        (nnnorm_deriv_quadClamp_le hB) (quadClamp_zero (2 * M)) u,
      W1p.value_contDiffComp_ae hp2 (contDiff_quadClamp (2 * M))
        (nnnorm_deriv_quadClamp_le hB) (quadClamp_zero (2 * M)) v]
      with x hux hvx hadd hsmul hsub1 hsub2 hsq_uv hsq_u hsq_v
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      at hadd hsmul hsub1 hsub2 ⊢
    have huv_le : |W1p.value (u + v) x| ≤ 2 * M := by
      rw [hadd]; exact (abs_add_le _ _).trans (by linarith)
    have hu_le : |W1p.value u x| ≤ 2 * M := hux.trans (by linarith)
    have hv_le : |W1p.value v x| ≤ 2 * M := hvx.trans (by linarith)
    rw [hsmul, hsub1, hsub2, hsq_uv, hsq_u, hsq_v, quadClamp_eq_sq huv_le,
      quadClamp_eq_sq hu_le, quadClamp_eq_sq hv_le, hadd]
    ring
  · have hgrad_lin : W1p.gradient ((1 / 2 : ℝ) • (sqOp (u + v) - sqOp u - sqOp v)) =
        (1 / 2 : ℝ) • (W1p.gradient (sqOp (u + v)) - W1p.gradient (sqOp u) -
          W1p.gradient (sqOp v)) := by
      rw [← W1p.gradientL_apply, map_smul, map_sub, map_sub]
      simp only [W1p.gradientL_apply]
    rw [hgrad_lin]
    filter_upwards [hu, hv, W1p.value_add_ae u v,
      Lp.coeFn_smul (1 / 2 : ℝ)
        (W1p.gradient (sqOp (u + v)) - W1p.gradient (sqOp u) - W1p.gradient (sqOp v)),
      Lp.coeFn_sub (W1p.gradient (sqOp (u + v)) - W1p.gradient (sqOp u))
        (W1p.gradient (sqOp v)),
      Lp.coeFn_sub (W1p.gradient (sqOp (u + v))) (W1p.gradient (sqOp u)),
      Lp.coeFn_add (W1p.gradient u) (W1p.gradient v),
      W1p.gradient_contDiffComp_ae hp2 (contDiff_quadClamp (2 * M))
        (nnnorm_deriv_quadClamp_le hB) (quadClamp_zero (2 * M)) (u + v),
      W1p.gradient_contDiffComp_ae hp2 (contDiff_quadClamp (2 * M))
        (nnnorm_deriv_quadClamp_le hB) (quadClamp_zero (2 * M)) u,
      W1p.gradient_contDiffComp_ae hp2 (contDiff_quadClamp (2 * M))
        (nnnorm_deriv_quadClamp_le hB) (quadClamp_zero (2 * M)) v]
      with x hux hvx hadd hsmul hsub1 hsub2 hgadd hguv hgu hgv
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply] at hadd hsmul hsub1 hsub2 hgadd ⊢
    have huv_le : |W1p.value (u + v) x| ≤ 2 * M := by
      rw [hadd]; exact (abs_add_le _ _).trans (by linarith)
    have hu_le : |W1p.value u x| ≤ 2 * M := hux.trans (by linarith)
    have hv_le : |W1p.value v x| ≤ 2 * M := hvx.trans (by linarith)
    rw [hsmul, hsub1, hsub2, hguv, hgu, hgv, W1p.gradient_add, hgadd,
      deriv_quadClamp_eq huv_le, deriv_quadClamp_eq hu_le, deriv_quadClamp_eq hv_le, hadd]
    module

/-- Chain-rule formula for `∇w_k` on any finite-measure open domain `Ω` when `(u_k, m_k, w_k)`
satisfies `IsDiscreteEulerStep`:
`∇w_k = u_k⁻¹ • ∇u_k + (1 - (u_k + m_k))⁻¹ • (∇u_k + ∇m_k)` a.e. on `Ω`. -/
theorem IsDiscreteEulerStep.gradient_w_ae {Ω : Opens E}
    [IsFiniteMeasure (volume.restrict (Ω : Set E))] {τ lam : ℝ}
    {u_prev m_prev : Lp ℝ 2 (volume.restrict (Ω : Set E))}
    {u_k m_k w_k : W1p volume Ω 2}
    (h : IsDiscreteEulerStep Ω τ lam u_prev m_prev u_k m_k w_k) :
    ∀ᵐ x ∂volume.restrict (Ω : Set E),
      W1p.gradient w_k x =
        (W1p.value u_k x)⁻¹ • W1p.gradient u_k x +
          (1 - (W1p.value u_k x + W1p.value m_k x))⁻¹ •
            (W1p.gradient u_k x + W1p.gradient m_k x) := by
  rcases h.1 with ⟨ε, hε, hbox⟩
  have hp2 : (2 : ℝ≥0∞) ≠ ∞ := ENNReal.ofNat_ne_top
  obtain ⟨L₁, hL₁v, hL₁g⟩ := W1p.exists_value_gradient_ae_eq_log (p := 2) hp2 hε
    (hbox.mono fun _ hx ↦ hx.1)
  let v_k : W1p volume Ω 2 := W1p.const 1 - (u_k + m_k)
  have hv_ae : ∀ᵐ x ∂volume.restrict (Ω : Set E),
      W1p.value v_k x = 1 - (W1p.value u_k x + W1p.value m_k x) := by
    filter_upwards [W1p.value_sub_ae (W1p.const 1 : W1p volume Ω 2) (u_k + m_k),
      Lp.coeFn_const 2 (volume.restrict (Ω : Set E)) (1 : ℝ), W1p.value_add_ae u_k m_k]
      with x hsub hc hadd
    simp only [v_k, W1p.value_const, Pi.sub_apply, Pi.add_apply, Function.const_apply]
      at hsub hc hadd ⊢
    rw [hsub, hc, hadd]
  have hv_lo : ∀ᵐ x ∂volume.restrict (Ω : Set E), ε ≤ W1p.value v_k x := by
    filter_upwards [hv_ae, hbox] with x hvx hx
    linarith [hx.2.2]
  obtain ⟨L₂, hL₂v, hL₂g⟩ := W1p.exists_value_gradient_ae_eq_log (p := 2) hp2 hε
    hv_lo
  have hw_eq : w_k = L₁ - L₂ := by
    refine W1p.ext_value (Lp.ext ?_)
    filter_upwards [h.2.1, W1p.value_sub_ae L₁ L₂, hL₁v, hL₂v, hv_ae]
      with x hwx hsub h1 h2 hvx
    rw [hwx, entropyVar_def, hsub, Pi.sub_apply, h1, h2, hvx]
  have hvg_ae : ∀ᵐ x ∂volume.restrict (Ω : Set E),
      W1p.gradient v_k x = -(W1p.gradient u_k x + W1p.gradient m_k x) := by
    have hgrad_vk : W1p.gradient v_k = -(W1p.gradient u_k + W1p.gradient m_k) := by
      simp [v_k, W1p.gradient_sub, W1p.gradient_add]
    rw [hgrad_vk]
    filter_upwards [Lp.coeFn_neg (W1p.gradient u_k + W1p.gradient m_k),
      Lp.coeFn_add (W1p.gradient u_k) (W1p.gradient m_k)] with x hneg hadd
    rw [hneg, Pi.neg_apply, hadd, Pi.add_apply]
  rw [hw_eq, W1p.gradient_sub]
  filter_upwards [Lp.coeFn_sub (W1p.gradient L₁) (W1p.gradient L₂), hL₁g, hL₂g, hv_ae, hvg_ae]
    with x hsub hg1 hg2 hvx hvgx
  rw [hsub, Pi.sub_apply, hg1, hg2, hvx, hvgx, smul_neg, sub_neg_eq_add]

/-- Mobility-weighted gradient identity for any `IsDiscreteEulerStep` on a finite-measure domain:
`(u_k * (1 - (u_k + m_k))) • ∇w_k = (1 - m_k) • ∇u_k + u_k • ∇m_k` a.e. on `Ω`. -/
theorem IsDiscreteEulerStep.mobility_gradient_w_ae {Ω : Opens E}
    [IsFiniteMeasure (volume.restrict (Ω : Set E))] {τ lam : ℝ}
    {u_prev m_prev : Lp ℝ 2 (volume.restrict (Ω : Set E))}
    {u_k m_k w_k : W1p volume Ω 2}
    (h : IsDiscreteEulerStep Ω τ lam u_prev m_prev u_k m_k w_k) :
    ∀ᵐ x ∂volume.restrict (Ω : Set E),
      (W1p.value u_k x * (1 - (W1p.value u_k x + W1p.value m_k x))) • W1p.gradient w_k x =
        (1 - W1p.value m_k x) • W1p.gradient u_k x +
          W1p.value u_k x • W1p.gradient m_k x := by
  filter_upwards [(inStrictAdmissibleBox_def Ω _ _).mp h.inStrictAdmissibleBox,
    h.gradient_w_ae] with x hbox hgw
  have hu_ne : W1p.value u_k x ≠ 0 := hbox.1.ne'
  have hρ_ne : 1 - (W1p.value u_k x + W1p.value m_k x) ≠ 0 := (sub_pos.mpr hbox.2.2).ne'
  rw [hgw, smul_add, smul_smul, smul_smul,
    show W1p.value u_k x * (1 - (W1p.value u_k x + W1p.value m_k x)) * (W1p.value u_k x)⁻¹ =
      1 - (W1p.value u_k x + W1p.value m_k x) by field_simp [hu_ne],
    show W1p.value u_k x * (1 - (W1p.value u_k x + W1p.value m_k x)) *
      (1 - (W1p.value u_k x + W1p.value m_k x))⁻¹ = W1p.value u_k x by field_simp [hρ_ne]]
  module

end DiscreteEuler

end Papers.arxiv_2407_11228

end
