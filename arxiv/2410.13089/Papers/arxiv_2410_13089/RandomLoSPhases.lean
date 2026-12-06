module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matteo Nerini, Gabriele Gradoni, Bruno
   Clerckx, "Physics-Compliant Modeling and Scaling Laws of Multi-RIS Aided Systems",
   arXiv:2410.13089 (v1), https://arxiv.org/abs/2410.13089v1. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.CentralLimitTheorem.PhaseSumMoments
public import Papers.arxiv_2410_13089.Defs

import Papers.arxiv_2410_13089.LoSOptimization
import Mathlib.MeasureTheory.MeasurableSpace.Embedding
import Mathlib.Probability.Independence.Integration
import Mathlib.Tactic.Ring

/-!
# Random Line-of-Sight Phase Model and Finite-Element Gain Expectations

This module formalizes the probabilistic line-of-sight (LoS) random-phase angle family, modulo-`2π`
wrapped hop phases, mutual independence and identical distribution of per-RIS hop inner products,
and exact finite-`N_I` expected channel-gain factorizations for Sections IV and V of Matteo Nerini,
Gabriele Gradoni, and Bruno Clerckx, *"Physics-Compliant Modeling and Scaling Laws of Multi-RIS
Aided Systems"*, `arXiv:2410.13089v1`, under standard Lean axioms.

## Main declarations

* `LoSAngleIdx`, `card_losAngleIdx`, `losAngleFamily`, `outAngleIdx`, `inAngleIdx`,
  `injective_outAngleIdx`, `injective_inAngleIdx`, `outAngleIdx_ne_inAngleIdx`, `wrappedHopPhase`,
  `iIndepFun_wrappedHopPhase`, `iIndepFun_wrappedHopPhase_single`, `isUniform_wrappedHopPhase`:
  physical channel-angle index family, outgoing/incoming hop index maps, modulo-`2π` wrapped hop
  phases, mutual independence, and uniformity on `[0, 2π]`.
* `losHopInnerProduct`, `losHopInnerProduct_eq_sum_wrappedHopPhase`,
  `iIndepFun_losHopInnerProduct`, `identDistrib_losHopInnerProduct`,
  `integral_losHopInnerProduct_eq_zero`, `integral_norm_sq_losHopInnerProduct`: random per-RIS
  LoS inner products, exponential-sum expansion, mutual independence, identical distribution across
  RIS stages, zero mean, and second modulus moment `N_I`.
* `optimalPhysicsLoSGain`, `optimalWidelyUsedLoSGain`, `optimalPhysicsLoSGain_eq_prod`,
  `optimalWidelyUsedLoSGain_eq`, `integral_optimalWidelyUsedLoSGain`,
  `integral_optimalPhysicsLoSGain_eq_prod`, `integral_optimalPhysicsLoSGain_eq_pow`: random optimal
  LoS channel gains and exact finite-`N_I` expected gain factorizations.

## Source correspondence

* `main.tex`, Section IV-A (lines 373–378, Eq. (25)) and Section V (line 428):
  `LoSAngleIdx`, `losAngleFamily`, `wrappedHopPhase`, `iIndepFun_wrappedHopPhase`,
  `isUniform_wrappedHopPhase`, `losHopInnerProduct`, `iIndepFun_losHopInnerProduct`,
  `identDistrib_losHopInnerProduct`, `integral_losHopInnerProduct_eq_zero`,
  `integral_norm_sq_losHopInnerProduct`, `integral_optimalPhysicsLoSGain_eq_prod`,
  `integral_optimalPhysicsLoSGain_eq_pow`.
* `main.tex`, Section IV-B (lines 401–405, Eq. (31)):
  `optimalWidelyUsedLoSGain`, `integral_optimalWidelyUsedLoSGain`.

## Formalization Notes

Global per-RIS phase maximization in `optimalPhysicsLoSGain` uses `optimalPhysicsPhase` as
established in `LoSOptimization.lean` and documented in `README.md#formalization-notes`. None in the
random-phase
independence or finite-`N_I` expectation derivations of Section IV.
-/

public section

open scoped Matrix

namespace Papers.arxiv_2410_13089

open MeasureTheory ProbabilityTheory

/-! ### 1. Physical Random LoS Angle Family and Wrapped Hop Phases -/

section RandomLoSAngles

/-- Index type `Unit ⊕ Unit ⊕ Fin m ⊕ Fin m` for the `2 + 2 * m` physical LoS angle arrays
`(φ_{RI,L}, φ_{IT,1}, α, β)` in an `(m + 1)`-RIS cascaded wireless system. -/
abbrev LoSAngleIdx (m : ℕ) : Type :=
  Unit ⊕ Unit ⊕ Fin m ⊕ Fin m

/-- Cardinality of `LoSAngleIdx m`: there are `2 + 2 * m` physical LoS angle arrays in an
`(m + 1)`-RIS cascade. -/
theorem card_losAngleIdx (m : ℕ) : Fintype.card (LoSAngleIdx m) = 2 + 2 * m := by
  simp [LoSAngleIdx]
  ring

/-- Combined family of all physical LoS channel angles `(φRL, φIT, α r, β r)` indexed by
`LoSAngleIdx m × ι`. -/
def losAngleFamily {m : ℕ} {ι Ω : Type*}
    (φRL φIT : ι → Ω → ℝ) (α β : Fin m → ι → Ω → ℝ) :
    LoSAngleIdx m × ι → Ω → ℝ
  | (Sum.inl (), n) => φRL n
  | (Sum.inr (Sum.inl ()), n) => φIT n
  | (Sum.inr (Sum.inr (Sum.inl r)), n) => α r n
  | (Sum.inr (Sum.inr (Sum.inr r)), n) => β r n

theorem losAngleFamily_def {m : ℕ} {ι Ω : Type*}
    (φRL φIT : ι → Ω → ℝ) (α β : Fin m → ι → Ω → ℝ) (p : LoSAngleIdx m × ι) :
    losAngleFamily φRL φIT α β p = match p with
      | (Sum.inl (), n) => φRL n
      | (Sum.inr (Sum.inl ()), n) => φIT n
      | (Sum.inr (Sum.inr (Sum.inl r)), n) => α r n
      | (Sum.inr (Sum.inr (Sum.inr r)), n) => β r n := by
  rfl

@[simp, grind =]
theorem losAngleFamily_inl {m : ℕ} {ι Ω : Type*}
    (φRL φIT : ι → Ω → ℝ) (α β : Fin m → ι → Ω → ℝ) (u : Unit) (n : ι) :
    losAngleFamily φRL φIT α β (Sum.inl u, n) = φRL n := by
  rfl

@[simp, grind =]
theorem losAngleFamily_inr_inl {m : ℕ} {ι Ω : Type*}
    (φRL φIT : ι → Ω → ℝ) (α β : Fin m → ι → Ω → ℝ) (u : Unit) (n : ι) :
    losAngleFamily φRL φIT α β (Sum.inr (Sum.inl u), n) = φIT n := by
  rfl

@[simp, grind =]
theorem losAngleFamily_inr_inr_inl {m : ℕ} {ι Ω : Type*}
    (φRL φIT : ι → Ω → ℝ) (α β : Fin m → ι → Ω → ℝ) (r : Fin m) (n : ι) :
    losAngleFamily φRL φIT α β (Sum.inr (Sum.inr (Sum.inl r)), n) = α r n := by
  rfl

@[simp, grind =]
theorem losAngleFamily_inr_inr_inr {m : ℕ} {ι Ω : Type*}
    (φRL φIT : ι → Ω → ℝ) (α β : Fin m → ι → Ω → ℝ) (r : Fin m) (n : ι) :
    losAngleFamily φRL φIT α β (Sum.inr (Sum.inr (Sum.inr r)), n) = β r n := by
  rfl

/-- Physical angle-array index corresponding to the outgoing LoS phase `losOutPhase` at RIS
`ℓ : Fin (m + 1)`: `β ⟨ℓ, _⟩` for `ℓ < m` and `φRL` at `ℓ = Fin.last m`. -/
def outAngleIdx {m : ℕ} (ℓ : Fin (m + 1)) : LoSAngleIdx m :=
  if h : ℓ.1 < m then Sum.inr (Sum.inr (Sum.inr ⟨ℓ.1, h⟩)) else Sum.inl ()

/-- Physical angle-array index corresponding to the incoming LoS phase `losInPhase` at RIS
`ℓ : Fin (m + 1)`: `φIT` at `ℓ = 0` and `α ⟨ℓ - 1, _⟩` for `0 < ℓ`. -/
def inAngleIdx {m : ℕ} (ℓ : Fin (m + 1)) : LoSAngleIdx m :=
  if h : 0 < ℓ.1 then Sum.inr (Sum.inr (Sum.inl ⟨ℓ.1 - 1, by omega⟩))
  else Sum.inr (Sum.inl ())

theorem outAngleIdx_def {m : ℕ} (ℓ : Fin (m + 1)) :
    outAngleIdx ℓ =
      if h : ℓ.1 < m then Sum.inr (Sum.inr (Sum.inr ⟨ℓ.1, h⟩)) else Sum.inl () := by
  rfl

theorem inAngleIdx_def {m : ℕ} (ℓ : Fin (m + 1)) :
    inAngleIdx ℓ =
      if h : 0 < ℓ.1 then Sum.inr (Sum.inr (Sum.inl ⟨ℓ.1 - 1, by omega⟩))
      else Sum.inr (Sum.inl ()) := by
  rfl

@[simp]
theorem outAngleIdx_last {m : ℕ} :
    outAngleIdx (Fin.last m) = Sum.inl () := by
  rw [outAngleIdx_def]; simp

@[simp]
theorem outAngleIdx_castSucc {m : ℕ} (r : Fin m) :
    outAngleIdx r.castSucc = Sum.inr (Sum.inr (Sum.inr r)) := by
  rw [outAngleIdx_def]; simp [r.isLt]

@[simp]
theorem inAngleIdx_zero {m : ℕ} :
    inAngleIdx (0 : Fin (m + 1)) = Sum.inr (Sum.inl ()) := by
  rw [inAngleIdx_def]; simp

@[simp]
theorem inAngleIdx_succ {m : ℕ} (r : Fin m) :
    inAngleIdx r.succ = Sum.inr (Sum.inr (Sum.inl r)) := by
  rw [inAngleIdx_def]; simp

/-- Distinct RIS stages read distinct outgoing physical angle arrays. -/
theorem injective_outAngleIdx {m : ℕ} : Function.Injective (outAngleIdx (m := m)) := by
  intro ℓ₁ ℓ₂ h
  rw [outAngleIdx_def, outAngleIdx_def] at h
  split_ifs at h with h₁ h₂
  · simp only [Sum.inr.injEq, Fin.mk.injEq] at h
    exact Fin.ext h
  · exact Fin.ext (by omega)

/-- Distinct RIS stages read distinct incoming physical angle arrays. -/
theorem injective_inAngleIdx {m : ℕ} : Function.Injective (inAngleIdx (m := m)) := by
  intro ℓ₁ ℓ₂ h
  rw [inAngleIdx_def, inAngleIdx_def] at h
  split_ifs at h with h₁ h₂
  · simp only [Sum.inr.injEq, Sum.inl.injEq, Fin.mk.injEq] at h
    exact Fin.ext (by omega)
  · simp at h
  · simp at h
  · exact Fin.ext (by omega)

/-- Outgoing physical angle arrays (`φRL` and `β`) are disjoint from incoming physical angle
arrays (`φIT` and `α`) across all RIS indices. -/
theorem outAngleIdx_ne_inAngleIdx {m : ℕ} (ℓ₁ ℓ₂ : Fin (m + 1)) :
    outAngleIdx ℓ₁ ≠ inAngleIdx ℓ₂ := by
  rw [outAngleIdx_def, inAngleIdx_def]
  split_ifs <;> simp

private lemma losAngleFamily_outAngleIdx {m N_I : ℕ} {Ω : Type*}
    (φRL φIT : ℕ → Ω → ℝ) (α β : Fin m → ℕ → Ω → ℝ)
    (ℓ : Fin (m + 1)) (n : Fin N_I) (ω : Ω) :
    losAngleFamily φRL φIT α β (outAngleIdx ℓ, n.1) ω =
      losOutPhase (fun k : Fin N_I ↦ φRL k ω) (fun r (k : Fin N_I) ↦ β r k ω) ℓ n := by
  rw [outAngleIdx_def, losOutPhase_def]
  split_ifs with h <;> simp

private lemma losAngleFamily_inAngleIdx {m N_I : ℕ} {Ω : Type*}
    (φRL φIT : ℕ → Ω → ℝ) (α β : Fin m → ℕ → Ω → ℝ)
    (ℓ : Fin (m + 1)) (n : Fin N_I) (ω : Ω) :
    losAngleFamily φRL φIT α β (inAngleIdx ℓ, n.1) ω =
      losInPhase (fun k : Fin N_I ↦ φIT k ω) (fun r (k : Fin N_I) ↦ α r k ω) ℓ n := by
  rw [inAngleIdx_def, losInPhase_def]
  split_ifs with h <;> simp

/-- Modulo-`2π` wrapped combined hop phase `wrapTwoPi (φ_out + φ_in)` at RIS `ℓ` and element `n`. -/
noncomputable def wrappedHopPhase {m : ℕ} {ι Ω : Type*}
    (φRL φIT : ι → Ω → ℝ) (α β : Fin m → ι → Ω → ℝ)
    (ℓ : Fin (m + 1)) (n : ι) (ω : Ω) : ℝ :=
  wrapTwoPi
    (losAngleFamily φRL φIT α β (outAngleIdx ℓ, n) ω +
      losAngleFamily φRL φIT α β (inAngleIdx ℓ, n) ω)

theorem wrappedHopPhase_def {m : ℕ} {ι Ω : Type*}
    (φRL φIT : ι → Ω → ℝ) (α β : Fin m → ι → Ω → ℝ)
    (ℓ : Fin (m + 1)) (n : ι) (ω : Ω) :
    wrappedHopPhase φRL φIT α β ℓ n ω =
      wrapTwoPi
        (losAngleFamily φRL φIT α β (outAngleIdx ℓ, n) ω +
          losAngleFamily φRL φIT α β (inAngleIdx ℓ, n) ω) := by
  rfl

/-- Mutual independence of all wrapped hop phases `(ℓ, n) ↦ wrappedHopPhase φRL φIT α β ℓ n` across
`Fin (m + 1) × ι` whenever the physical LoS channel angles are mutually independent and
`AEMeasurable`. -/
theorem iIndepFun_wrappedHopPhase {m : ℕ} {ι Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {φRL φIT : ι → Ω → ℝ} {α β : Fin m → ι → Ω → ℝ}
    (hindep : iIndepFun (losAngleFamily φRL φIT α β) P)
    (hmeas : ∀ idx, AEMeasurable (losAngleFamily φRL φIT α β idx) P) :
    iIndepFun (fun p : Fin (m + 1) × ι ↦ wrappedHopPhase φRL φIT α β p.1 p.2) P := by
  refine iIndepFun_wrapTwoPi_add_of_disjoint hindep hmeas
    (fun p : Fin (m + 1) × ι ↦ (outAngleIdx p.1, p.2))
    (fun p : Fin (m + 1) × ι ↦ (inAngleIdx p.1, p.2)) ?_ ?_ ?_
  · rintro ⟨ℓ₁, n₁⟩ ⟨ℓ₂, n₂⟩ h
    exact Prod.ext (injective_outAngleIdx (Prod.mk.inj h).1) (Prod.mk.inj h).2
  · rintro ⟨ℓ₁, n₁⟩ ⟨ℓ₂, n₂⟩ h
    exact Prod.ext (injective_inAngleIdx (Prod.mk.inj h).1) (Prod.mk.inj h).2
  · rintro ⟨ℓ₁, n₁⟩ ⟨ℓ₂, n₂⟩ h
    exact outAngleIdx_ne_inAngleIdx ℓ₁ ℓ₂ (Prod.mk.inj h).1

/-- Mutual independence of the wrapped hop phases `n ↦ wrappedHopPhase φRL φIT α β ℓ n` across
elements `n : ι` at any fixed RIS `ℓ`. -/
theorem iIndepFun_wrappedHopPhase_single {m : ℕ} {ι Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {φRL φIT : ι → Ω → ℝ} {α β : Fin m → ι → Ω → ℝ}
    (hindep : iIndepFun (losAngleFamily φRL φIT α β) P)
    (hmeas : ∀ idx, AEMeasurable (losAngleFamily φRL φIT α β idx) P)
    (ℓ : Fin (m + 1)) :
    iIndepFun (wrappedHopPhase φRL φIT α β ℓ) P :=
  (iIndepFun_wrappedHopPhase hindep hmeas).precomp (g := fun n : ι ↦ (ℓ, n))
    (fun _ _ h ↦ (Prod.mk.inj h).2)

/-- Uniformity on `Set.Icc 0 (2 * Real.pi)` of each wrapped hop phase `wrappedHopPhase ... ℓ n`
when all physical LoS channel angles are mutually independent and uniformly distributed on
`[0, 2π]`. -/
theorem isUniform_wrappedHopPhase {m : ℕ} {ι Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {φRL φIT : ι → Ω → ℝ} {α β : Fin m → ι → Ω → ℝ}
    (hindep : iIndepFun (losAngleFamily φRL φIT α β) P)
    (hunif : ∀ idx, pdf.IsUniform (losAngleFamily φRL φIT α β idx)
      (Set.Icc 0 (2 * Real.pi)) P)
    (ℓ : Fin (m + 1)) (n : ι) :
    pdf.IsUniform (wrappedHopPhase φRL φIT α β ℓ n) (Set.Icc 0 (2 * Real.pi)) P := by
  have hne : (outAngleIdx ℓ, n) ≠ (inAngleIdx ℓ, n) := fun h ↦
    outAngleIdx_ne_inAngleIdx ℓ ℓ (Prod.mk.inj h).1
  exact isUniform_wrapTwoPi_add (hindep.indepFun hne)
    (hunif (outAngleIdx ℓ, n)) (hunif (inAngleIdx ℓ, n)).aemeasurable

end RandomLoSAngles

/-! ### 2. Hop Inner Products, Independence, Moments, and Finite-`N_I` Gain Expectations -/

section HopInnerProductsAndExpectations

/-- Random scalar LoS hop inner product `(w_ℓ * u_ℓ) () ()` at RIS `ℓ : Fin (m + 1)` with `N_I`
elements, equal to `h̃_{RI,L} ã_{L,L-1}` at `ℓ = Fin.last m`, `b̃_{2,1} h̃_{IT,1}` at `ℓ = 0`, and
`b̃_{ℓ+1,ℓ} ã_{ℓ,ℓ-1}` at interior RISs. -/
noncomputable def losHopInnerProduct {m : ℕ} {Ω : Type*}
    (φRL φIT : ℕ → Ω → ℝ) (α β : Fin m → ℕ → Ω → ℝ)
    (N_I : ℕ) (ℓ : Fin (m + 1)) (ω : Ω) : ℂ :=
  (unitRowVec (losOutPhase (fun n : Fin N_I ↦ φRL n ω) (fun r (n : Fin N_I) ↦ β r n ω) ℓ) *
    unitColVec (losInPhase (fun n : Fin N_I ↦ φIT n ω) (fun r (n : Fin N_I) ↦ α r n ω) ℓ))
    () ()

theorem losHopInnerProduct_def {m : ℕ} {Ω : Type*}
    (φRL φIT : ℕ → Ω → ℝ) (α β : Fin m → ℕ → Ω → ℝ)
    (N_I : ℕ) (ℓ : Fin (m + 1)) (ω : Ω) :
    losHopInnerProduct φRL φIT α β N_I ℓ ω =
      (unitRowVec (losOutPhase (fun n : Fin N_I ↦ φRL n ω) (fun r (n : Fin N_I) ↦ β r n ω) ℓ) *
        unitColVec (losInPhase (fun n : Fin N_I ↦ φIT n ω) (fun r (n : Fin N_I) ↦ α r n ω) ℓ))
        () () := by
  rfl

/-- Expansion of `losHopInnerProduct` as the sum of `N_I` unit-modulus complex exponentials driven
by `wrappedHopPhase`. -/
theorem losHopInnerProduct_eq_sum_wrappedHopPhase {m : ℕ} {Ω : Type*}
    (φRL φIT : ℕ → Ω → ℝ) (α β : Fin m → ℕ → Ω → ℝ)
    (N_I : ℕ) (ℓ : Fin (m + 1)) (ω : Ω) :
    losHopInnerProduct φRL φIT α β N_I ℓ ω =
      ∑ k ∈ Finset.range N_I,
        Complex.exp ((wrappedHopPhase φRL φIT α β ℓ k ω : ℂ) * Complex.I) := by
  rw [losHopInnerProduct_def, unitRowVec_mul_unitColVec_apply]
  calc
    (∑ n : Fin N_I,
        Complex.exp
          (((losOutPhase (fun k : Fin N_I ↦ φRL k ω) (fun r (k : Fin N_I) ↦ β r k ω) ℓ n +
            losInPhase (fun k : Fin N_I ↦ φIT k ω) (fun r (k : Fin N_I) ↦ α r k ω) ℓ n : ℝ) : ℂ) *
              Complex.I))
        = ∑ n : Fin N_I,
            Complex.exp ((wrappedHopPhase φRL φIT α β ℓ n.1 ω : ℂ) * Complex.I) := by
          refine Finset.sum_congr rfl fun n _ ↦ ?_
          rw [wrappedHopPhase_def, cexp_wrapTwoPi_mul_I,
            losAngleFamily_outAngleIdx, losAngleFamily_inAngleIdx]
    _ = ∑ k ∈ Finset.range N_I,
          Complex.exp ((wrappedHopPhase φRL φIT α β ℓ k ω : ℂ) * Complex.I) :=
        Fin.sum_univ_eq_sum_range
          (fun k ↦ Complex.exp ((wrappedHopPhase φRL φIT α β ℓ k ω : ℂ) * Complex.I)) N_I

private lemma iIndepFun_curry_fin {α β Ω : Type*} [Finite α] [Finite β]
    [MeasurableSpace Ω] {P : Measure Ω} {W : α × β → Ω → ℝ}
    (hW : iIndepFun W P) (hWm : ∀ p, AEMeasurable (W p) P) :
    iIndepFun (fun a : α ↦ fun ω (b : β) ↦ W (a, b) ω) P := by
  have : Fintype α := Fintype.ofFinite α
  have : Fintype β := Fintype.ofFinite β
  have := hW.isProbabilityMeasure
  have hrow_aem (a : α) : AEMeasurable (fun ω (b : β) ↦ W (a, b) ω) P :=
    aemeasurable_pi_iff.mpr fun b ↦ hWm (a, b)
  refine (iIndepFun_iff_map_fun_eq_pi_map hrow_aem).mpr ?_
  have hrow_map (a : α) :
      P.map (fun ω (b : β) ↦ W (a, b) ω) = Measure.pi fun b ↦ P.map (W (a, b)) :=
    (hW.precomp (g := fun b : β ↦ (a, b)) (fun _ _ h ↦ (Prod.mk.inj h).2)).map_fun_eq_pi_map
      fun b ↦ hWm (a, b)
  simp_rw [hrow_map]
  let e := MeasurableEquiv.curry α β ℝ
  have hcomp : (fun ω (a : α) (b : β) ↦ W (a, b) ω) = e ∘ fun ω (p : α × β) ↦ W p ω := rfl
  rw [hcomp, ← AEMeasurable.map_map_of_aemeasurable e.measurable.aemeasurable
    (aemeasurable_pi_iff.mpr hWm), hW.map_fun_eq_pi_map hWm]
  have (p : α × β) : IsProbabilityMeasure (P.map (W p)) :=
    (Measure.isProbabilityMeasure_map_iff (hWm p)).mpr inferInstance
  let ν₁ : Measure (α × β → ℝ) := Measure.pi fun p : α × β ↦ P.map (W p)
  let ν₂ : Measure (α → β → ℝ) := Measure.pi fun a : α ↦ Measure.pi fun b : β ↦ P.map (W (a, b))
  have hsymm : ν₂.map e.symm = ν₁ := by
    refine (Measure.pi_eq fun s hs ↦ ?_).symm
    rw [Measure.map_apply e.symm.measurable (MeasurableSet.univ_pi hs)]
    have hpre : e.symm ⁻¹' Set.univ.pi s =
        Set.univ.pi fun a : α ↦ Set.univ.pi fun b : β ↦ s (a, b) := by
      ext f
      simp [e, Set.mem_pi]
    rw [hpre, Measure.pi_pi]
    simp_rw [Measure.pi_pi]
    exact (Fintype.prod_prod_type fun p : α × β ↦ P.map (W p) (s p)).symm
  calc
    ν₁.map e = (ν₂.map e.symm).map e := by rw [← hsymm]
    _ = ν₂ := by
      rw [Measure.map_map e.measurable e.symm.measurable, e.self_comp_symm, Measure.map_id]

/-- Mutual independence of the `(m + 1)` random LoS hop inner products `losHopInnerProduct` across
all RIS stages `ℓ : Fin (m + 1)`. -/
theorem iIndepFun_losHopInnerProduct {m : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {φRL φIT : ℕ → Ω → ℝ} {α β : Fin m → ℕ → Ω → ℝ}
    (hindep : iIndepFun (losAngleFamily φRL φIT α β) P)
    (hunif : ∀ idx, pdf.IsUniform (losAngleFamily φRL φIT α β idx)
      (Set.Icc 0 (2 * Real.pi)) P)
    (N_I : ℕ) :
    iIndepFun (losHopInnerProduct φRL φIT α β N_I) P := by
  let W : Fin (m + 1) × Fin N_I → Ω → ℝ :=
    fun p ω ↦ wrappedHopPhase φRL φIT α β p.1 p.2.1 ω
  have hW_indep : iIndepFun W P :=
    (iIndepFun_wrappedHopPhase hindep (fun idx ↦ (hunif idx).aemeasurable)).precomp
      (g := fun p : Fin (m + 1) × Fin N_I ↦ (p.1, p.2.1))
      (fun p₁ p₂ h ↦ Prod.ext (Prod.mk.inj h).1 (Fin.ext (Prod.mk.inj h).2))
  have hW_aem (p : Fin (m + 1) × Fin N_I) : AEMeasurable (W p) P :=
    (isUniform_wrappedHopPhase hindep hunif p.1 p.2.1).aemeasurable
  let g : (Fin N_I → ℝ) → ℂ :=
    fun v ↦ ∑ n : Fin N_I, Complex.exp ((v n : ℂ) * Complex.I)
  have hg_meas : Measurable g :=
    (by fun_prop : Continuous g).measurable
  have hcomp_indep := (iIndepFun_curry_fin hW_indep hW_aem).comp (fun _ ↦ g) (fun _ ↦ hg_meas)
  have heq : (fun ℓ : Fin (m + 1) ↦ g ∘ fun ω (n : Fin N_I) ↦ W (ℓ, n) ω) =
      losHopInnerProduct φRL φIT α β N_I := by
    ext ℓ ω
    rw [Function.comp_apply, losHopInnerProduct_eq_sum_wrappedHopPhase]
    exact Fin.sum_univ_eq_sum_range
      (fun k ↦ Complex.exp ((wrappedHopPhase φRL φIT α β ℓ k ω : ℂ) * Complex.I)) N_I
  rwa [← heq]

/-- Every RIS stage `ℓ : Fin (m + 1)` has the same hop-inner-product distribution as stage `0`. -/
theorem identDistrib_losHopInnerProduct {m : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {φRL φIT : ℕ → Ω → ℝ} {α β : Fin m → ℕ → Ω → ℝ}
    (hindep : iIndepFun (losAngleFamily φRL φIT α β) P)
    (hunif : ∀ idx, pdf.IsUniform (losAngleFamily φRL φIT α β idx)
      (Set.Icc 0 (2 * Real.pi)) P)
    (N_I : ℕ) (ℓ : Fin (m + 1)) :
    IdentDistrib (losHopInnerProduct φRL φIT α β N_I ℓ)
      (losHopInnerProduct φRL φIT α β N_I 0) P P := by
  let vec : Fin (m + 1) → Ω → Fin N_I → ℝ :=
    fun j ω n ↦ wrappedHopPhase φRL φIT α β j n.1 ω
  have hvec_aem (j : Fin (m + 1)) : AEMeasurable (vec j) P :=
    aemeasurable_pi_iff.mpr fun n ↦ (isUniform_wrappedHopPhase hindep hunif j n.1).aemeasurable
  have hvec_map (j : Fin (m + 1)) :
      P.map (vec j) = Measure.pi fun _ : Fin N_I ↦ volume[|Set.Icc (0 : ℝ) (2 * Real.pi)] := by
    have hj_indep : iIndepFun (fun n : Fin N_I ↦ fun ω ↦ wrappedHopPhase φRL φIT α β j n.1 ω) P :=
      (iIndepFun_wrappedHopPhase_single hindep (fun idx ↦ (hunif idx).aemeasurable) j).precomp
        Fin.val_injective
    have hpi := hj_indep.map_fun_eq_pi_map
      (fun n : Fin N_I ↦ (isUniform_wrappedHopPhase hindep hunif j n.1).aemeasurable)
    change P.map (fun ω (n : Fin N_I) ↦ wrappedHopPhase φRL φIT α β j n.1 ω) = _
    rw [hpi]
    congr 1
    funext n
    exact (isUniform_wrappedHopPhase hindep hunif j n.1).map_eq
  have hvec_ident : IdentDistrib (vec ℓ) (vec 0) P P :=
    ⟨hvec_aem ℓ, hvec_aem 0, (hvec_map ℓ).trans (hvec_map 0).symm⟩
  let g : (Fin N_I → ℝ) → ℂ :=
    fun v ↦ ∑ n : Fin N_I, Complex.exp ((v n : ℂ) * Complex.I)
  have hg_meas : Measurable g := (by fun_prop : Continuous g).measurable
  have hcomp_eq (j : Fin (m + 1)) : g ∘ vec j = losHopInnerProduct φRL φIT α β N_I j := by
    ext ω
    rw [Function.comp_apply, losHopInnerProduct_eq_sum_wrappedHopPhase]
    exact Fin.sum_univ_eq_sum_range
      (fun k ↦ Complex.exp ((wrappedHopPhase φRL φIT α β j k ω : ℂ) * Complex.I)) N_I
  rw [← hcomp_eq ℓ, ← hcomp_eq 0]
  exact hvec_ident.comp hg_meas

/-- Each LoS hop inner product has zero mean (`𝔼[losHopInnerProduct] = 0`). -/
theorem integral_losHopInnerProduct_eq_zero {m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {φRL φIT : ℕ → Ω → ℝ} {α β : Fin m → ℕ → Ω → ℝ}
    (hindep : iIndepFun (losAngleFamily φRL φIT α β) P)
    (hunif : ∀ idx, pdf.IsUniform (losAngleFamily φRL φIT α β idx)
      (Set.Icc 0 (2 * Real.pi)) P)
    (N_I : ℕ) (ℓ : Fin (m + 1)) :
    ∫ ω, losHopInnerProduct φRL φIT α β N_I ℓ ω ∂P = 0 := by
  have := hindep.isProbabilityMeasure
  simp_rw [losHopInnerProduct_eq_sum_wrappedHopPhase]
  have hint (k : ℕ) :
      Integrable (fun ω ↦ Complex.exp ((wrappedHopPhase φRL φIT α β ℓ k ω : ℂ) * Complex.I)) P := by
    have haem : AEMeasurable
        (fun ω ↦ Complex.exp ((wrappedHopPhase φRL φIT α β ℓ k ω : ℂ) * Complex.I)) P :=
      (by fun_prop : Continuous fun θ : ℝ ↦
        Complex.exp ((θ : ℂ) * Complex.I)).measurable.comp_aemeasurable
        (isUniform_wrappedHopPhase hindep hunif ℓ k).aemeasurable
    refine Integrable.of_bound haem.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun ω ↦ ?_)
    simp
  rw [integral_finsetSum _ fun k _ ↦ hint k]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  simpa using
    integral_cexp_nat_mul_of_isUniform_two_pi (isUniform_wrappedHopPhase hindep hunif ℓ k)
      one_ne_zero

/-- Each LoS hop inner product has exact second modulus moment `N_I`
(`𝔼[‖losHopInnerProduct‖ ^ 2] = N_I`). -/
theorem integral_norm_sq_losHopInnerProduct {m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {φRL φIT : ℕ → Ω → ℝ} {α β : Fin m → ℕ → Ω → ℝ}
    (hindep : iIndepFun (losAngleFamily φRL φIT α β) P)
    (hunif : ∀ idx, pdf.IsUniform (losAngleFamily φRL φIT α β idx)
      (Set.Icc 0 (2 * Real.pi)) P)
    (N_I : ℕ) (ℓ : Fin (m + 1)) :
    ∫ ω, ‖losHopInnerProduct φRL φIT α β N_I ℓ ω‖ ^ 2 ∂P = (N_I : ℝ) := by
  have := hindep.isProbabilityMeasure
  simp_rw [losHopInnerProduct_eq_sum_wrappedHopPhase]
  exact integral_norm_sum_cexp_sq
    (iIndepFun_wrappedHopPhase_single hindep (fun idx ↦ (hunif idx).aemeasurable) ℓ)
    (isUniform_wrappedHopPhase hindep hunif ℓ) N_I

/-- Random maximum channel gain `‖h(ω)‖ ^ 2` of the physics-compliant multi-RIS LoS channel when
each RIS applies `optimalPhysicsPhase`. -/
noncomputable def optimalPhysicsLoSGain {m : ℕ} {Ω : Type*}
    (ΛRL ΛIT : ℝ) (ΛInter : Fin m → ℝ)
    (φRL φIT : ℕ → Ω → ℝ) (α β : Fin m → ℕ → Ω → ℝ)
    (N_I : ℕ) (ω : Ω) : ℝ :=
  let φRL' : Fin N_I → ℝ := fun n ↦ φRL n ω
  let φIT' : Fin N_I → ℝ := fun n ↦ φIT n ω
  let α' : Fin m → Fin N_I → ℝ := fun r n ↦ α r n ω
  let β' : Fin m → Fin N_I → ℝ := fun r n ↦ β r n ω
  ‖physicsCompliantChannel (losRisToRx ΛRL φRL') (losTxToRis ΛIT φIT')
    (losInterRis ΛInter α' β')
    (fun ℓ ↦ diagPhaseMatrix (optimalPhysicsPhase
      (unitRowVec (losOutPhase φRL' β' ℓ))
      (unitColVec (losInPhase φIT' α' ℓ))))‖ ^ 2

/-- Random maximum channel gain `‖h'(ω)‖ ^ 2` of the widely used multi-RIS LoS channel when each
RIS applies `optimalWidelyUsedPhase`. -/
noncomputable def optimalWidelyUsedLoSGain {m : ℕ} {Ω : Type*}
    (ΛRL ΛIT : ℝ) (ΛInter : Fin m → ℝ)
    (φRL φIT : ℕ → Ω → ℝ) (α β : Fin m → ℕ → Ω → ℝ)
    (N_I : ℕ) (ω : Ω) : ℝ :=
  let φRL' : Fin N_I → ℝ := fun n ↦ φRL n ω
  let φIT' : Fin N_I → ℝ := fun n ↦ φIT n ω
  let α' : Fin m → Fin N_I → ℝ := fun r n ↦ α r n ω
  let β' : Fin m → Fin N_I → ℝ := fun r n ↦ β r n ω
  ‖widelyUsedChannel (losRisToRx ΛRL φRL') (losTxToRis ΛIT φIT')
    (losInterRis ΛInter α' β')
    (fun ℓ ↦ diagPhaseMatrix (optimalWidelyUsedPhase
      (unitRowVec (losOutPhase φRL' β' ℓ))
      (unitColVec (losInPhase φIT' α' ℓ))))‖ ^ 2

theorem optimalPhysicsLoSGain_def {m : ℕ} {Ω : Type*}
    (ΛRL ΛIT : ℝ) (ΛInter : Fin m → ℝ)
    (φRL φIT : ℕ → Ω → ℝ) (α β : Fin m → ℕ → Ω → ℝ)
    (N_I : ℕ) (ω : Ω) :
    optimalPhysicsLoSGain ΛRL ΛIT ΛInter φRL φIT α β N_I ω =
      ‖physicsCompliantChannel
        (losRisToRx ΛRL (fun n : Fin N_I ↦ φRL n ω))
        (losTxToRis ΛIT (fun n : Fin N_I ↦ φIT n ω))
        (losInterRis ΛInter (fun r (n : Fin N_I) ↦ α r n ω) (fun r (n : Fin N_I) ↦ β r n ω))
        (fun ℓ ↦ diagPhaseMatrix (optimalPhysicsPhase
          (unitRowVec (losOutPhase (fun n : Fin N_I ↦ φRL n ω)
            (fun r (n : Fin N_I) ↦ β r n ω) ℓ))
          (unitColVec (losInPhase (fun n : Fin N_I ↦ φIT n ω)
            (fun r (n : Fin N_I) ↦ α r n ω) ℓ))))‖ ^ 2 := by
  rfl

theorem optimalWidelyUsedLoSGain_def {m : ℕ} {Ω : Type*}
    (ΛRL ΛIT : ℝ) (ΛInter : Fin m → ℝ)
    (φRL φIT : ℕ → Ω → ℝ) (α β : Fin m → ℕ → Ω → ℝ)
    (N_I : ℕ) (ω : Ω) :
    optimalWidelyUsedLoSGain ΛRL ΛIT ΛInter φRL φIT α β N_I ω =
      ‖widelyUsedChannel
        (losRisToRx ΛRL (fun n : Fin N_I ↦ φRL n ω))
        (losTxToRis ΛIT (fun n : Fin N_I ↦ φIT n ω))
        (losInterRis ΛInter (fun r (n : Fin N_I) ↦ α r n ω) (fun r (n : Fin N_I) ↦ β r n ω))
        (fun ℓ ↦ diagPhaseMatrix (optimalWidelyUsedPhase
          (unitRowVec (losOutPhase (fun n : Fin N_I ↦ φRL n ω)
            (fun r (n : Fin N_I) ↦ β r n ω) ℓ))
          (unitColVec (losInPhase (fun n : Fin N_I ↦ φIT n ω)
            (fun r (n : Fin N_I) ↦ α r n ω) ℓ))))‖ ^ 2 := by
  rfl

/-- Pointwise factorization of `optimalPhysicsLoSGain` into `totalPathGain ^ 2` times the product
of `(‖losHopInnerProduct‖ + N_I) ^ 2` across all `(m + 1)` RIS stages. -/
theorem optimalPhysicsLoSGain_eq_prod {m : ℕ} {Ω : Type*}
    (ΛRL ΛIT : ℝ) (ΛInter : Fin m → ℝ)
    (φRL φIT : ℕ → Ω → ℝ) (α β : Fin m → ℕ → Ω → ℝ)
    (N_I : ℕ) (ω : Ω) :
    optimalPhysicsLoSGain ΛRL ΛIT ΛInter φRL φIT α β N_I ω =
      (totalPathGain ΛRL ΛInter ΛIT) ^ 2 *
        ∏ ℓ : Fin (m + 1), (‖losHopInnerProduct φRL φIT α β N_I ℓ ω‖ + (N_I : ℝ)) ^ 2 := by
  rw [optimalPhysicsLoSGain_def, norm_sq_physicsCompliantChannel_los_optimal]
  rfl

/-- Pointwise evaluation of `optimalWidelyUsedLoSGain` to the deterministic constant
`widelyUsedAvgChannelGain (totalPathGain ΛRL ΛInter ΛIT) (m + 1) N_I`. -/
theorem optimalWidelyUsedLoSGain_eq {m : ℕ} {Ω : Type*}
    (ΛRL ΛIT : ℝ) (ΛInter : Fin m → ℝ)
    (φRL φIT : ℕ → Ω → ℝ) (α β : Fin m → ℕ → Ω → ℝ)
    (N_I : ℕ) (ω : Ω) :
    optimalWidelyUsedLoSGain ΛRL ΛIT ΛInter φRL φIT α β N_I ω =
      widelyUsedAvgChannelGain (totalPathGain ΛRL ΛInter ΛIT) (m + 1) N_I := by
  rw [optimalWidelyUsedLoSGain_def, norm_sq_widelyUsedChannel_los_optimal]

/-- Exact expected maximum channel gain `𝔼[‖h'‖ ^ 2] = Λ ^ 2 * N_I ^ (2 * (m + 1))` for the widely
used model under any probability measure `P`. -/
theorem integral_optimalWidelyUsedLoSGain {m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    (ΛRL ΛIT : ℝ) (ΛInter : Fin m → ℝ)
    (φRL φIT : ℕ → Ω → ℝ) (α β : Fin m → ℕ → Ω → ℝ) (N_I : ℕ) :
    ∫ ω, optimalWidelyUsedLoSGain ΛRL ΛIT ΛInter φRL φIT α β N_I ω ∂P =
      widelyUsedAvgChannelGain (totalPathGain ΛRL ΛInter ΛIT) (m + 1) N_I := by
  simp_rw [optimalWidelyUsedLoSGain_eq]
  rw [integral_const, probReal_univ, one_smul]

private lemma aemeasurable_losHopInnerProduct {m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {φRL φIT : ℕ → Ω → ℝ} {α β : Fin m → ℕ → Ω → ℝ}
    (hindep : iIndepFun (losAngleFamily φRL φIT α β) P)
    (hunif : ∀ idx, pdf.IsUniform (losAngleFamily φRL φIT α β idx)
      (Set.Icc 0 (2 * Real.pi)) P)
    (N_I : ℕ) (ℓ : Fin (m + 1)) :
    AEMeasurable (losHopInnerProduct φRL φIT α β N_I ℓ) P := by
  have heq : losHopInnerProduct φRL φIT α β N_I ℓ =
      fun ω ↦ ∑ k ∈ Finset.range N_I,
        Complex.exp ((wrappedHopPhase φRL φIT α β ℓ k ω : ℂ) * Complex.I) := by
    ext ω
    exact losHopInnerProduct_eq_sum_wrappedHopPhase φRL φIT α β N_I ℓ ω
  rw [heq]
  exact Finset.aemeasurable_fun_sum (Finset.range N_I) fun k _ ↦
    (by fun_prop : Continuous fun θ : ℝ ↦
      Complex.exp ((θ : ℂ) * Complex.I)).measurable.comp_aemeasurable
      (isUniform_wrappedHopPhase hindep hunif ℓ k).aemeasurable

/-- Exact finite-`N_I` factorization of the expected optimal physics-compliant LoS channel gain
across the `(m + 1)` mutually independent RIS hops. -/
theorem integral_optimalPhysicsLoSGain_eq_prod {m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (ΛRL ΛIT : ℝ) (ΛInter : Fin m → ℝ)
    {φRL φIT : ℕ → Ω → ℝ} {α β : Fin m → ℕ → Ω → ℝ}
    (hindep : iIndepFun (losAngleFamily φRL φIT α β) P)
    (hunif : ∀ idx, pdf.IsUniform (losAngleFamily φRL φIT α β idx)
      (Set.Icc 0 (2 * Real.pi)) P)
    (N_I : ℕ) :
    ∫ ω, optimalPhysicsLoSGain ΛRL ΛIT ΛInter φRL φIT α β N_I ω ∂P =
      (totalPathGain ΛRL ΛInter ΛIT) ^ 2 *
        ∏ ℓ : Fin (m + 1),
          ∫ ω, (‖losHopInnerProduct φRL φIT α β N_I ℓ ω‖ + (N_I : ℝ)) ^ 2 ∂P := by
  have := hindep.isProbabilityMeasure
  simp_rw [optimalPhysicsLoSGain_eq_prod]
  rw [integral_const_mul]
  congr 1
  let h : ℂ → ℝ := fun z ↦ (‖z‖ + (N_I : ℝ)) ^ 2
  have hh_meas : Measurable h := (by fun_prop : Continuous h).measurable
  have hY_indep :
      iIndepFun (fun ℓ ω ↦ (‖losHopInnerProduct φRL φIT α β N_I ℓ ω‖ + (N_I : ℝ)) ^ 2) P :=
    (iIndepFun_losHopInnerProduct hindep hunif N_I).comp (fun _ ↦ h) (fun _ ↦ hh_meas)
  have hY_aesm (ℓ : Fin (m + 1)) :
      AEStronglyMeasurable
        (fun ω ↦ (‖losHopInnerProduct φRL φIT α β N_I ℓ ω‖ + (N_I : ℝ)) ^ 2) P :=
    (hh_meas.comp_aemeasurable (aemeasurable_losHopInnerProduct hindep hunif N_I ℓ)
      ).aestronglyMeasurable
  exact hY_indep.integral_fun_prod_eq_prod_integral hY_aesm

/-- Exact finite-`N_I` `(m + 1)`-th power formula for the expected optimal physics-compliant LoS
channel gain: `𝔼[‖h‖ ^ 2] = Λ ^ 2 * 𝔼[(‖c_0‖ + N_I) ^ 2] ^ (m + 1)`. -/
theorem integral_optimalPhysicsLoSGain_eq_pow {m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (ΛRL ΛIT : ℝ) (ΛInter : Fin m → ℝ)
    {φRL φIT : ℕ → Ω → ℝ} {α β : Fin m → ℕ → Ω → ℝ}
    (hindep : iIndepFun (losAngleFamily φRL φIT α β) P)
    (hunif : ∀ idx, pdf.IsUniform (losAngleFamily φRL φIT α β idx)
      (Set.Icc 0 (2 * Real.pi)) P)
    (N_I : ℕ) :
    ∫ ω, optimalPhysicsLoSGain ΛRL ΛIT ΛInter φRL φIT α β N_I ω ∂P =
      (totalPathGain ΛRL ΛInter ΛIT) ^ 2 *
        (∫ ω, (‖losHopInnerProduct φRL φIT α β N_I 0 ω‖ + (N_I : ℝ)) ^ 2 ∂P) ^ (m + 1) := by
  rw [integral_optimalPhysicsLoSGain_eq_prod ΛRL ΛIT ΛInter hindep hunif N_I]
  congr 1
  have hterm (ℓ : Fin (m + 1)) :
      ∫ ω, (‖losHopInnerProduct φRL φIT α β N_I ℓ ω‖ + (N_I : ℝ)) ^ 2 ∂P =
        ∫ ω, (‖losHopInnerProduct φRL φIT α β N_I 0 ω‖ + (N_I : ℝ)) ^ 2 ∂P := by
    let h : ℂ → ℝ := fun z ↦ (‖z‖ + (N_I : ℝ)) ^ 2
    have hh_meas : Measurable h := (by fun_prop : Continuous h).measurable
    exact ((identDistrib_losHopInnerProduct hindep hunif N_I ℓ).comp hh_meas).integral_eq
  calc
    (∏ ℓ : Fin (m + 1),
        ∫ ω, (‖losHopInnerProduct φRL φIT α β N_I ℓ ω‖ + (N_I : ℝ)) ^ 2 ∂P)
        = ∏ _ℓ : Fin (m + 1),
            ∫ ω, (‖losHopInnerProduct φRL φIT α β N_I 0 ω‖ + (N_I : ℝ)) ^ 2 ∂P :=
          Finset.prod_congr rfl fun ℓ _ ↦ hterm ℓ
    _ = (∫ ω, (‖losHopInnerProduct φRL φIT α β N_I 0 ω‖ + (N_I : ℝ)) ^ 2 ∂P) ^ (m + 1) := by
          rw [Finset.prod_const, Finset.card_fin]

end HopInnerProductsAndExpectations

end Papers.arxiv_2410_13089
