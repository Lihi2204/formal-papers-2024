module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Arjun Vijaywargiya, Guosheng Fu,
Stanley Osher, and Wuchen Li, "Efficient Computation of Mean field Control based
Barycenters from Reaction-Diffusion Systems", arXiv:2404.01586 (v1),
https://arxiv.org/abs/2404.01586v1. Original paper copyright (c) 2024 the author(s),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2404_01586.DomainCalculus
public import Papers.arxiv_2404_01586.StoichiometryMobility

import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-!
# Constrained Mean-Field Control Barycenter Problem, Mass Law, and Convexity

Formalizes the constrained multi-species reaction-diffusion mean-field control (MFC) barycenter
problem on Euclidean box domains with homogeneous Neumann boundary conditions, the total-mass
averaging identity for general and cyclical stoichiometry matrices, and joint convexity and
minimizer uniqueness for Onsager–Boltzmann actions (`arXiv:2404.01586v1`, Section 2.2). All
declarations depend only on standard Lean axioms.

## Main declarations

* `IsGeneralStoichBarycenterCurveBox`, `IsMFCBarycenterCurveBox`,
  `isGeneralStoichBarycenterCurveBox_cyclicalStoich_iff`: constrained multi-species trajectories
  under general and cyclical reaction stoichiometry.
* `mfcActionBox`, `generalStoichBarycenter_mass_eq`, `mfcBarycenter_mass_eq_avg`: kinetic-reaction-
  potential action and exact total-mass averaging laws.
* `convexOn_onsagerBoltzmannActionBox`, `unique_minimizer_onsagerBoltzmannBarycenterBox`: joint
  action convexity and strict-convexity uniqueness of optimal Onsager–Boltzmann trajectories.
* `intOn_stBox`, `intOn_time_stBox`, `intOn_slice`, `closure_openBoxDomain`,
  `closure_openSpacetimeBox`, `spacetimeBoxIntegral_pos_of_pos_at`: shared box-integrability and
  density-positivity utilities for variational proofs.

## Source correspondence

* `arXiv:2404.01586v1`, Section 2.2, Remark 2.2, Definition 2.3, eqs. `(2.13)`
  and `(2.14)`: `IsGeneralStoichBarycenterCurveBox`, `IsMFCBarycenterCurveBox`, `mfcActionBox`,
  `mfcBarycenter_mass_eq_avg`, `convexOn_onsagerBoltzmannActionBox`,
  `unique_minimizer_onsagerBoltzmannBarycenterBox`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2404_01586

open MeasureTheory Set
open scoped ENNReal InnerProductSpace Matrix Topology

/-! ### 1. Constrained MFC barycenter problem, mass average law, and Onsager–Boltzmann convexity -/

/-- Admissible `N`-species reaction-diffusion trajectory on `[0, T] × boxDomain a b` driven by a
general stoichiometry matrix `Γ ∈ ℝ^{N × R}`, connecting initial densities `ρ₀` to a common
terminal density `ϱ` under homogeneous Neumann boundary conditions. -/
def IsGeneralStoichBarycenterCurveBox {d N R : ℕ} (Γ : Matrix (Fin N) (Fin R) ℝ)
    (T : ℝ) (a b : Fin d → ℝ) (ρ₀ : Fin N → EuclideanSpace ℝ (Fin d) → ℝ)
    (ρ : Fin N → ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (m : Fin N → ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (s : Fin R → ℝ → EuclideanSpace ℝ (Fin d) → ℝ) (ϱ : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  (∀ i, ContDiff ℝ 1 (Function.uncurry (ρ i))) ∧ (∀ i, ContDiff ℝ 1 (Function.uncurry (m i))) ∧
  (∀ p, Continuous (Function.uncurry (s p))) ∧ ϱ ∈ densityCone (boxDomain a b) ∧
  (∀ i, ∀ t ∈ Set.Icc 0 T, ρ i t ∈ densityCone (boxDomain a b)) ∧
  (∀ i, ∀ t ∈ Set.Icc 0 T, IsHomogeneousNeumannBox a b (m i t)) ∧
  (∀ i, ∀ t ∈ Set.Icc 0 T, ∀ x ∈ boxDomain a b,
    deriv (fun τ ↦ ρ i τ x) t + euclidDiv (m i t) x = (Γ.mulVec (fun p ↦ s p t x)) i) ∧
  (∀ i, ∀ x ∈ boxDomain a b, ρ i 0 x = ρ₀ i x ∧ ρ i T x = ϱ x)

theorem isGeneralStoichBarycenterCurveBox_def {d N R : ℕ} (Γ : Matrix (Fin N) (Fin R) ℝ)
    (T : ℝ) (a b : Fin d → ℝ) (ρ₀ ρ m s ϱ) :
    IsGeneralStoichBarycenterCurveBox (d := d) (N := N) (R := R) Γ T a b ρ₀ ρ m s ϱ ↔
      (∀ i, ContDiff ℝ 1 (Function.uncurry (ρ i))) ∧
      (∀ i, ContDiff ℝ 1 (Function.uncurry (m i))) ∧
      (∀ p, Continuous (Function.uncurry (s p))) ∧ ϱ ∈ densityCone (boxDomain a b) ∧
      (∀ i, ∀ t ∈ Set.Icc 0 T, ρ i t ∈ densityCone (boxDomain a b)) ∧
      (∀ i, ∀ t ∈ Set.Icc 0 T, IsHomogeneousNeumannBox a b (m i t)) ∧
      (∀ i, ∀ t ∈ Set.Icc 0 T, ∀ x ∈ boxDomain a b,
        deriv (fun τ ↦ ρ i τ x) t + euclidDiv (m i t) x = (Γ.mulVec (fun p ↦ s p t x)) i) ∧
      (∀ i, ∀ x ∈ boxDomain a b, ρ i 0 x = ρ₀ i x ∧ ρ i T x = ϱ x) := by rfl

@[simp, grind =]
theorem isGeneralStoichBarycenterCurveBox_iff {d N R : ℕ} {Γ : Matrix (Fin N) (Fin R) ℝ}
    {T : ℝ} {a b : Fin d → ℝ} {ρ₀ ρ m s ϱ} :
    IsGeneralStoichBarycenterCurveBox (d := d) (N := N) (R := R) Γ T a b ρ₀ ρ m s ϱ ↔
      (∀ i, ContDiff ℝ 1 (Function.uncurry (ρ i))) ∧
      (∀ i, ContDiff ℝ 1 (Function.uncurry (m i))) ∧
      (∀ p, Continuous (Function.uncurry (s p))) ∧ ϱ ∈ densityCone (boxDomain a b) ∧
      (∀ i, ∀ t ∈ Set.Icc 0 T, ρ i t ∈ densityCone (boxDomain a b)) ∧
      (∀ i, ∀ t ∈ Set.Icc 0 T, IsHomogeneousNeumannBox a b (m i t)) ∧
      (∀ i, ∀ t ∈ Set.Icc 0 T, ∀ x ∈ boxDomain a b,
        deriv (fun τ ↦ ρ i τ x) t + euclidDiv (m i t) x = (Γ.mulVec (fun p ↦ s p t x)) i) ∧
      (∀ i, ∀ x ∈ boxDomain a b, ρ i 0 x = ρ₀ i x ∧ ρ i T x = ϱ x) := by rfl

/-- Admissible cyclical `N`-species reaction-diffusion trajectory on `[0, T] × boxDomain a b`
for the constrained MFC barycenter problem with net reaction rate `s_i - s_{i-1}`. -/
def IsMFCBarycenterCurveBox {d N : ℕ} (T : ℝ) (a b : Fin d → ℝ)
    (ρ₀ : Fin N → EuclideanSpace ℝ (Fin d) → ℝ) (ρ : Fin N → ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (m : Fin N → ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (s : Fin N → ℝ → EuclideanSpace ℝ (Fin d) → ℝ) (ϱ : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  IsGeneralStoichBarycenterCurveBox (cyclicalStoich N) T a b ρ₀ ρ m s ϱ

theorem isMFCBarycenterCurveBox_def {d N : ℕ} (T : ℝ) (a b : Fin d → ℝ) (ρ₀ ρ m s ϱ) :
    IsMFCBarycenterCurveBox (d := d) (N := N) T a b ρ₀ ρ m s ϱ ↔
      (∀ i, ContDiff ℝ 1 (Function.uncurry (ρ i))) ∧
      (∀ i, ContDiff ℝ 1 (Function.uncurry (m i))) ∧
      (∀ i, Continuous (Function.uncurry (s i))) ∧ ϱ ∈ densityCone (boxDomain a b) ∧
      (∀ i, ∀ t ∈ Set.Icc 0 T, ρ i t ∈ densityCone (boxDomain a b)) ∧
      (∀ i, ∀ t ∈ Set.Icc 0 T, IsHomogeneousNeumannBox a b (m i t)) ∧
      (∀ i, ∀ t ∈ Set.Icc 0 T, ∀ x ∈ boxDomain a b,
        deriv (fun τ ↦ ρ i τ x) t + euclidDiv (m i t) x = s i t x - s (cycPrev i) t x) ∧
      (∀ i, ∀ x ∈ boxDomain a b, ρ i 0 x = ρ₀ i x ∧ ρ i T x = ϱ x) := by
  simp [IsMFCBarycenterCurveBox, isGeneralStoichBarycenterCurveBox_iff]

@[simp, grind =]
theorem isMFCBarycenterCurveBox_iff {d N : ℕ} {T : ℝ} {a b : Fin d → ℝ} {ρ₀ ρ m s ϱ} :
    IsMFCBarycenterCurveBox (d := d) (N := N) T a b ρ₀ ρ m s ϱ ↔
      (∀ i, ContDiff ℝ 1 (Function.uncurry (ρ i))) ∧
      (∀ i, ContDiff ℝ 1 (Function.uncurry (m i))) ∧
      (∀ i, Continuous (Function.uncurry (s i))) ∧ ϱ ∈ densityCone (boxDomain a b) ∧
      (∀ i, ∀ t ∈ Set.Icc 0 T, ρ i t ∈ densityCone (boxDomain a b)) ∧
      (∀ i, ∀ t ∈ Set.Icc 0 T, IsHomogeneousNeumannBox a b (m i t)) ∧
      (∀ i, ∀ t ∈ Set.Icc 0 T, ∀ x ∈ boxDomain a b,
        deriv (fun τ ↦ ρ i τ x) t + euclidDiv (m i t) x = s i t x - s (cycPrev i) t x) ∧
      (∀ i, ∀ x ∈ boxDomain a b, ρ i 0 x = ρ₀ i x ∧ ρ i T x = ϱ x) :=
  isMFCBarycenterCurveBox_def T a b ρ₀ ρ m s ϱ

/-- Specializing `IsGeneralStoichBarycenterCurveBox` to `cyclicalStoich N` recovers
`IsMFCBarycenterCurveBox`. -/
theorem isGeneralStoichBarycenterCurveBox_cyclicalStoich_iff {d N : ℕ} {T : ℝ} {a b : Fin d → ℝ}
    {ρ₀ ρ m s ϱ} :
    IsGeneralStoichBarycenterCurveBox (d := d) (N := N) (cyclicalStoich N) T a b ρ₀ ρ m s ϱ ↔
      IsMFCBarycenterCurveBox T a b ρ₀ ρ m s ϱ := Iff.rfl

/-- Mean-field control kinetic-reaction-potential action functional `H(u)` on `[0, T] × Ω`
with drift mobilities `V₁`, cyclic reaction mobilities `V₂`, and separable potentials `F`. -/
def mfcActionBox {d N : ℕ} (T : ℝ) (a b : Fin d → ℝ)
    (V₁ : Fin N → ℝ → ℝ) (V₂ : Fin N → ℝ → ℝ → ℝ) (F : Fin N → ℝ → ℝ)
    (ρ : Fin N → ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (m : Fin N → ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (s : Fin N → ℝ → EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  (∑ i : Fin N, spacetimeBoxIntegral T a b fun t x ↦
      ‖m i t x‖ ^ 2 / (2 * V₁ i (ρ i t x)) +
        (s i t x) ^ 2 / (2 * V₂ i (ρ i t x) (ρ (cycNext i) t x))) -
    ∫ t in Set.Icc 0 T, ∑ i : Fin N, ∫ x in boxDomain a b, F i (ρ i t x)

theorem mfcActionBox_def {d N : ℕ} (T : ℝ) (a b : Fin d → ℝ) (V₁ V₂ F ρ m s) :
    mfcActionBox (d := d) (N := N) T a b V₁ V₂ F ρ m s =
      (∑ i : Fin N, spacetimeBoxIntegral T a b fun t x ↦
          ‖m i t x‖ ^ 2 / (2 * V₁ i (ρ i t x)) +
            (s i t x) ^ 2 / (2 * V₂ i (ρ i t x) (ρ (cycNext i) t x))) -
        ∫ t in Set.Icc 0 T, ∑ i : Fin N, ∫ x in boxDomain a b, F i (ρ i t x) := by rfl

/-- Compact-box spacetime integrability from `ContinuousOn` on `[0, T] × boxDomain a b`. -/
theorem intOn_stBox {d : ℕ} {T : ℝ} {a b : Fin d → ℝ}
    {f : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContinuousOn f (Set.Icc 0 T ×ˢ boxDomain a b)) :
    IntegrableOn f (Set.Icc 0 T ×ˢ boxDomain a b) :=
  hf.integrableOn_compact (isCompact_Icc.prod (isCompact_boxDomain a b))

/-- Time-slice integrability of `t ↦ ∫ x in boxDomain a b, g t x` on `[0, T]` from spacetime
`ContinuousOn` on `[0, T] × boxDomain a b`. -/
theorem intOn_time_stBox {d : ℕ} {T : ℝ} {a b : Fin d → ℝ}
    {g : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hg : ContinuousOn (Function.uncurry g) (Set.Icc 0 T ×ˢ boxDomain a b)) :
    IntegrableOn (fun t ↦ ∫ x in boxDomain a b, g t x) (Set.Icc 0 T) := by
  have hp : Integrable (Function.uncurry g)
      ((volume.restrict (Set.Icc 0 T)).prod (volume.restrict (boxDomain a b))) := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]; exact intOn_stBox hg
  exact hp.integral_prod_left

/-- Spatial-slice integrability of `g t` on `boxDomain a b` at `t ∈ [0, T]` from spacetime
`ContinuousOn` on `[0, T] × boxDomain a b`. -/
theorem intOn_slice {d : ℕ} {T : ℝ} {a b : Fin d → ℝ}
    {g : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hg : ContinuousOn (Function.uncurry g) (Set.Icc 0 T ×ˢ boxDomain a b))
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) : IntegrableOn (g t) (boxDomain a b) :=
  (hg.comp (continuousOn_const.prodMk continuousOn_id) fun _ hx ↦ ⟨ht, hx⟩).integrableOn_compact
    (isCompact_boxDomain a b)

/-- Total-mass conservation identity for a general mass-conserving stoichiometry matrix `Γ`:
`N` times the terminal barycenter mass equals the sum of the `N` initial species masses. -/
theorem generalStoichBarycenter_mass_eq {d N R : ℕ} {Γ : Matrix (Fin N) (Fin R) ℝ}
    (hΓ : IsMassConservingStoich Γ) {T : ℝ} (hT : 0 ≤ T) {a b : Fin d → ℝ}
    (hab : ∀ j, a j ≤ b j) {ρ₀ ρ m s ϱ}
    (hcurve : IsGeneralStoichBarycenterCurveBox (d := d) (N := N) (R := R) Γ T a b ρ₀ ρ m s ϱ) :
    (N : ℝ) * (∫ x in boxDomain a b, ϱ x) = ∑ i : Fin N, ∫ x in boxDomain a b, ρ₀ i x := by
  rcases hcurve with ⟨hρ, hm, hs, _, _, hbc, hpde, hend⟩
  have hibp (i : Fin N) : (∫ x in boxDomain a b, ϱ x) - (∫ x in boxDomain a b, ρ₀ i x) =
      spacetimeBoxIntegral T a b (fun t x ↦ (Γ.mulVec (fun p ↦ s p t x)) i) := by
    have h := spacetimeBoxIntegral_ibp (φ := fun _ _ ↦ (1 : ℝ)) hT hab (hρ i) (hm i)
      contDiff_const (hbc i)
    simp only [deriv_const, mul_zero, euclidGrad_const, inner_zero_right, mul_one,
      spacetimeBoxIntegral_def, sliceBoxPairing_def, integral_zero, sub_zero] at h
    have hT_eq : (∫ x in boxDomain a b, ρ i T x) = ∫ x in boxDomain a b, ϱ x :=
      setIntegral_congr_fun (measurableSet_boxDomain a b) fun x hx ↦ (hend i x hx).2
    have h0_eq : (∫ x in boxDomain a b, ρ i 0 x) = ∫ x in boxDomain a b, ρ₀ i x :=
      setIntegral_congr_fun (measurableSet_boxDomain a b) fun x hx ↦ (hend i x hx).1
    have hpde_eq : (∫ t in Set.Icc 0 T, ∫ x in boxDomain a b,
        (deriv (fun τ ↦ ρ i τ x) t + euclidDiv (m i t) x)) =
        ∫ t in Set.Icc 0 T, ∫ x in boxDomain a b, (Γ.mulVec (fun p ↦ s p t x)) i :=
      setIntegral_congr_fun measurableSet_Icc fun t ht ↦
        setIntegral_congr_fun (measurableSet_boxDomain a b) fun x hx ↦ hpde i t ht x hx
    rw [spacetimeBoxIntegral_def]; linarith
  have hcont (i : Fin N) : Continuous (Function.uncurry fun t x ↦
      (Γ.mulVec (fun p ↦ s p t x)) i) := by
    have heq : (Function.uncurry fun t x ↦ (Γ.mulVec (fun p ↦ s p t x)) i) =
        fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦ ∑ p : Fin R, Γ i p * s p q.1 q.2 := by
      ext ⟨t, x⟩; simp [Matrix.mulVec, dotProduct]
    exact heq ▸ continuous_finsetSum Finset.univ fun p _ ↦ continuous_const.mul (hs p)
  have hsum_rhs : (∑ i : Fin N, spacetimeBoxIntegral T a b
      (fun t x ↦ (Γ.mulVec (fun p ↦ s p t x)) i)) = 0 := by
    simp only [spacetimeBoxIntegral_def]
    rw [← integral_finsetSum Finset.univ fun i _ ↦
      intOn_time_stBox (T := T) (a := a) (b := b) (hcont i).continuousOn]
    refine (setIntegral_congr_fun measurableSet_Icc (g := fun _ ↦ (0 : ℝ)) fun t ht ↦ ?_).trans
      (by simp)
    dsimp only
    rw [← integral_finsetSum Finset.univ fun i _ ↦ intOn_slice (hcont i).continuousOn ht]
    simp_rw [sum_mulVec_eq_zero_of_isMassConservingStoich hΓ, integral_zero]
  have hsum_lhs : (∑ i : Fin N, ((∫ x in boxDomain a b, ϱ x) - ∫ x in boxDomain a b, ρ₀ i x)) =
      (N : ℝ) * (∫ x in boxDomain a b, ϱ x) - ∑ i : Fin N, ∫ x in boxDomain a b, ρ₀ i x := by
    simp [Finset.sum_sub_distrib]
  have htot : (∑ i : Fin N, ((∫ x in boxDomain a b, ϱ x) - ∫ x in boxDomain a b, ρ₀ i x)) = 0 := by
    simp_rw [hibp]; exact hsum_rhs
  linarith

/-- **Barycenter Mass Average Law**: for `1 ≤ N`, `0 ≤ T`, and `a ≤ b`, the total mass of the
terminal barycenter `ϱ` of any admissible `IsMFCBarycenterCurveBox` equals the arithmetic average
of the initial species masses. -/
theorem mfcBarycenter_mass_eq_avg {d N : ℕ} (hN : 1 ≤ N) {T : ℝ} (hT : 0 ≤ T)
    {a b : Fin d → ℝ} (hab : ∀ j, a j ≤ b j) {ρ₀ ρ m s ϱ}
    (hcurve : IsMFCBarycenterCurveBox (d := d) (N := N) T a b ρ₀ ρ m s ϱ) :
    ∫ x in boxDomain a b, ϱ x = (1 / (N : ℝ)) * ∑ i : Fin N, ∫ x in boxDomain a b, ρ₀ i x := by
  have hmass := generalStoichBarycenter_mass_eq (isMassConservingStoich_cyclicalStoich N) hT hab
    hcurve
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp; linarith

/-- Closure of the open Euclidean box `openBoxDomain a b` equals `boxDomain a b` when `a < b`. -/
theorem closure_openBoxDomain {d : ℕ} {a b : Fin d → ℝ} (hab : ∀ j, a j < b j) :
    closure (openBoxDomain a b) = boxDomain a b := by
  let eH := (EuclideanSpace.equiv (Fin d) ℝ).symm.toHomeomorph
  have heH (y : Fin d → ℝ) : eH y = WithLp.toLp 2 y := rfl
  have himg : openBoxDomain a b = eH '' (Set.univ.pi fun j ↦ Set.Ioo (a j) (b j)) := by
    ext x; simp only [mem_openBoxDomain_iff, Set.mem_image, Set.mem_pi, Set.mem_univ,
      forall_true_left, heH]
    exact ⟨fun hx ↦ ⟨x.ofLp, hx, WithLp.toLp_ofLp 2 x⟩, fun ⟨y, hy, h⟩ j ↦ h ▸ hy j⟩
  rw [himg, ← eH.image_closure, closure_pi_set]
  ext x; simp only [mem_boxDomain_iff, Set.mem_image, Set.mem_pi, Set.mem_univ,
    forall_true_left, heH]
  refine ⟨fun ⟨y, hy, h⟩ j ↦ h ▸ (closure_Ioo (hab j).ne ▸ hy j),
    fun hx ↦ ⟨x.ofLp, fun j ↦ (closure_Ioo (hab j).ne).symm ▸ hx j, WithLp.toLp_ofLp 2 x⟩⟩

/-- Closure of `(0, T) × openBoxDomain a b` equals `[0, T] × boxDomain a b` when `0 < T` and
`a < b`. -/
theorem closure_openSpacetimeBox {d : ℕ} {T : ℝ} (hT : 0 < T) {a b : Fin d → ℝ}
    (hab : ∀ j, a j < b j) :
    closure (Set.Ioo 0 T ×ˢ openBoxDomain a b) = Set.Icc 0 T ×ˢ boxDomain a b := by
  rw [closure_prod_eq, closure_Ioo hT.ne, closure_openBoxDomain hab]

/-- Strict positivity of `spacetimeBoxIntegral T a b g` for any continuous nonnegative integrand on
`[0, T] × boxDomain a b` (`0 < T`, `a < b`) that is strictly positive at some point of the box. -/
theorem spacetimeBoxIntegral_pos_of_pos_at {d : ℕ} {T : ℝ} (hT : 0 < T)
    {a b : Fin d → ℝ} (hab : ∀ j, a j < b j) {g : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hgc : ContinuousOn (Function.uncurry g) (Set.Icc 0 T ×ˢ boxDomain a b))
    (hgn : ∀ t ∈ Set.Icc 0 T, ∀ x ∈ boxDomain a b, 0 ≤ g t x)
    {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Icc 0 T) {x₀ : EuclideanSpace ℝ (Fin d)}
    (hx₀ : x₀ ∈ boxDomain a b) (hpos : 0 < g t₀ x₀) :
    0 < spacetimeBoxIntegral T a b g := by
  let K := Set.Icc 0 T ×ˢ boxDomain a b; let U := Set.Ioo 0 T ×ˢ openBoxDomain a b
  have hUK : U ⊆ K := Set.prod_mono Set.Ioo_subset_Icc_self (openBoxDomain_subset_boxDomain a b)
  have heq_int : spacetimeBoxIntegral T a b g = ∫ p in K, Function.uncurry g p := by
    rw [spacetimeBoxIntegral_def]
    have hpr : Integrable (Function.uncurry g)
        ((volume.restrict (Set.Icc 0 T)).prod (volume.restrict (boxDomain a b))) := by
      rw [Measure.prod_restrict, ← Measure.volume_eq_prod]; exact intOn_stBox hgc
    have hp := integral_prod (Function.uncurry g) hpr
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod] at hp; exact hp.symm
  have hpos_K : 0 < ∫ p in K, Function.uncurry g p := by
    refine (setIntegral_pos_iff_support_of_nonneg_ae
      ((ae_restrict_mem (measurableSet_Icc.prod (measurableSet_boxDomain a b))).mono
        fun p hp ↦ hgn p.1 hp.1 p.2 hp.2) (intOn_stBox hgc)).mpr ?_
    have hopen : IsOpen (U ∩ Function.uncurry g ⁻¹' Set.Ioi 0) :=
      (hgc.mono hUK).isOpen_inter_preimage (isOpen_Ioo.prod (isOpen_openBoxDomain a b)) isOpen_Ioi
    rcases Metric.continuousOn_iff.mp hgc (t₀, x₀) ⟨ht₀, hx₀⟩ (g t₀ x₀) hpos with ⟨δ, hδ, hball⟩
    have hcl : (t₀, x₀) ∈ closure U := by rw [closure_openSpacetimeBox hT hab]; exact ⟨ht₀, hx₀⟩
    rcases Metric.mem_closure_iff.mp hcl δ hδ with ⟨q, hqU, hqd⟩
    have hqpos : 0 < Function.uncurry g q := by
      have hb := hball q (hUK hqU) (dist_comm (t₀, x₀) q ▸ hqd)
      rw [Real.dist_eq] at hb; dsimp [Function.uncurry] at hb ⊢; linarith [abs_lt.mp hb]
    exact (hopen.measure_pos volume ⟨q, hqU, hqpos⟩).trans_le
      (measure_mono fun p ⟨hpU, hpg⟩ ↦ ⟨hpg.ne', hUK hpU⟩)
  rwa [heq_int]

private abbrev PrimalTraj (d N : ℕ) :=
  (Fin N → ℝ → EuclideanSpace ℝ (Fin d) → ℝ) ×
  (Fin N → ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) ×
  (Fin N → ℝ → EuclideanSpace ℝ (Fin d) → ℝ)

private theorem mfcActionBox_onsagerBoltzmann_eq {d N : ℕ} {T : ℝ} {a b : Fin d → ℝ}
    {α : ℝ} (hα : 0 < α) (β : Fin N → ℝ) {u : PrimalTraj d N}
    (hcρ : ∀ i, Continuous (Function.uncurry (u.1 i)))
    (hcm : ∀ i, Continuous (Function.uncurry (u.2.1 i)))
    (hcs : ∀ i, Continuous (Function.uncurry (u.2.2 i)))
    (hpos : ∀ i, ∀ t ∈ Set.Icc 0 T, ∀ x ∈ boxDomain a b, 0 < u.1 i t x) :
    ContinuousOn (Function.uncurry fun t x ↦
        onsagerBoltzmannDensity α β (fun i ↦ u.1 i t x, fun i ↦ u.2.1 i t x, fun i ↦ u.2.2 i t x))
      (Set.Icc 0 T ×ˢ boxDomain a b) ∧
    mfcActionBox T a b (fun _ ↦ onsagerDriftMobility) (fun _ ↦ onsagerReactionMobility α)
        (fun i ↦ boltzmannPotentialDensity (β i)) u.1 u.2.1 u.2.2 =
      spacetimeBoxIntegral T a b fun t x ↦
        onsagerBoltzmannDensity α β (fun i ↦ u.1 i t x, fun i ↦ u.2.1 i t x,
          fun i ↦ u.2.2 i t x) := by
  let K : Set (ℝ × EuclideanSpace ℝ (Fin d)) := Set.Icc 0 T ×ˢ boxDomain a b
  let kin (i : Fin N) (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
    ‖u.2.1 i t x‖ ^ 2 / (2 * onsagerDriftMobility (u.1 i t x)) +
      (u.2.2 i t x) ^ 2 / (2 * onsagerReactionMobility α (u.1 i t x) (u.1 (cycNext i) t x))
  let pot (i : Fin N) (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
    boltzmannPotentialDensity (β i) (u.1 i t x)
  have hckin (i : Fin N) : ContinuousOn (Function.uncurry (kin i)) K := by
    have heq : Function.uncurry (kin i) = fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
        ‖u.2.1 i p.1 p.2‖ ^ 2 / (2 * u.1 i p.1 p.2) + (u.2.2 i p.1 p.2) ^ 2 /
          (2 * (α * Real.logMean (u.1 i p.1 p.2) (u.1 (cycNext i) p.1 p.2))) := by
      ext ⟨t, x⟩; simp [kin]
    rw [heq]
    have hlm : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
        Real.logMean (u.1 i p.1 p.2) (u.1 (cycNext i) p.1 p.2)) K :=
      Real.continuousOn_logMean.comp ((hcρ i).prodMk (hcρ (cycNext i))).continuousOn
        fun p (hp : p ∈ K) ↦ ⟨hpos i p.1 hp.1 p.2 hp.2, hpos (cycNext i) p.1 hp.1 p.2 hp.2⟩
    exact (((hcm i).norm.pow 2).continuousOn.div (continuousOn_const.mul (hcρ i).continuousOn)
      fun p (hp : p ∈ K) ↦ (mul_pos zero_lt_two (hpos i p.1 hp.1 p.2 hp.2)).ne').add
      (((hcs i).pow 2).continuousOn.div (continuousOn_const.mul (continuousOn_const.mul hlm))
        fun p (hp : p ∈ K) ↦ (mul_pos zero_lt_two (mul_pos hα (Real.logMean_pos
          (hpos i p.1 hp.1 p.2 hp.2) (hpos (cycNext i) p.1 hp.1 p.2 hp.2)))).ne')
  have hcpot (i : Fin N) : ContinuousOn (Function.uncurry (pot i)) K := by
    have heq : Function.uncurry (pot i) =
        fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ -β i * (u.1 i p.1 p.2 * Real.log (u.1 i p.1 p.2)) :=
      by ext ⟨t, x⟩; simp [pot]
    exact heq ▸ (continuous_const.mul (Real.continuous_mul_log.comp (hcρ i))).continuousOn
  have hcdens : ContinuousOn (Function.uncurry fun t x ↦
      onsagerBoltzmannDensity α β (fun i ↦ u.1 i t x, fun i ↦ u.2.1 i t x,
        fun i ↦ u.2.2 i t x)) K := by
    have heq : (Function.uncurry fun t x ↦
        onsagerBoltzmannDensity α β (fun i ↦ u.1 i t x, fun i ↦ u.2.1 i t x,
          fun i ↦ u.2.2 i t x)) = fun p ↦ ∑ i : Fin N, (kin i p.1 p.2 - pot i p.1 p.2) := by
      ext ⟨t, x⟩; dsimp only [Function.uncurry, kin, pot]; rw [onsagerBoltzmannDensity_apply]
    exact heq ▸ continuousOn_finsetSum Finset.univ fun i _ ↦ (hckin i).sub (hcpot i)
  refine ⟨hcdens, ?_⟩
  rw [mfcActionBox_def]; simp only [spacetimeBoxIntegral_def]
  change (∑ i : Fin N, ∫ t in Set.Icc 0 T, ∫ x in boxDomain a b, kin i t x) -
      (∫ t in Set.Icc 0 T, ∑ i : Fin N, ∫ x in boxDomain a b, pot i t x) = _
  rw [← integral_finsetSum Finset.univ fun i _ ↦ intOn_time_stBox (hckin i),
    ← integral_sub (integrable_finsetSum Finset.univ fun i _ ↦ intOn_time_stBox (hckin i))
      (integrable_finsetSum Finset.univ fun i _ ↦ intOn_time_stBox (hcpot i))]
  refine setIntegral_congr_fun measurableSet_Icc fun t ht ↦ ?_
  rw [← integral_finsetSum Finset.univ fun i _ ↦ intOn_slice (hckin i) ht,
    ← integral_finsetSum Finset.univ fun i _ ↦ intOn_slice (hcpot i) ht,
    ← integral_sub (integrable_finsetSum Finset.univ fun i _ ↦ intOn_slice (hckin i) ht)
      (integrable_finsetSum Finset.univ fun i _ ↦ intOn_slice (hcpot i) ht)]
  refine setIntegral_congr_fun (measurableSet_boxDomain a b) fun x _ ↦ ?_
  dsimp only [kin, pot]; rw [onsagerBoltzmannDensity_apply, ← Finset.sum_sub_distrib]

/-- **Onsager–Boltzmann Action Convexity**: for `0 < α` and `0 ≤ β_i`, the Onsager–Boltzmann
`mfcActionBox` is jointly convex on the cone of continuous spacetime trajectories `(ρ, m, s)`
with strictly positive densities on `[0, T] × boxDomain a b`. -/
theorem convexOn_onsagerBoltzmannActionBox {d N : ℕ} (T : ℝ) (a b : Fin d → ℝ)
    {α : ℝ} (hα : 0 < α) {β : Fin N → ℝ} (hβ : ∀ i, 0 ≤ β i) :
    ConvexOn ℝ
      {u : (Fin N → ℝ → EuclideanSpace ℝ (Fin d) → ℝ) ×
          (Fin N → ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) ×
          (Fin N → ℝ → EuclideanSpace ℝ (Fin d) → ℝ) |
        (∀ i, Continuous (Function.uncurry (u.1 i))) ∧
        (∀ i, Continuous (Function.uncurry (u.2.1 i))) ∧
        (∀ i, Continuous (Function.uncurry (u.2.2 i))) ∧
        (∀ i, ∀ t ∈ Set.Icc 0 T, ∀ x ∈ boxDomain a b, 0 < u.1 i t x)}
      (fun u ↦ mfcActionBox T a b (fun _ ↦ onsagerDriftMobility)
        (fun _ ↦ onsagerReactionMobility α) (fun i ↦ boltzmannPotentialDensity (β i))
        u.1 u.2.1 u.2.2) := by
  have hdom : Convex ℝ {u : PrimalTraj d N | (∀ i, Continuous (Function.uncurry (u.1 i))) ∧
      (∀ i, Continuous (Function.uncurry (u.2.1 i))) ∧
      (∀ i, Continuous (Function.uncurry (u.2.2 i))) ∧
      (∀ i, ∀ t ∈ Set.Icc 0 T, ∀ x ∈ boxDomain a b, 0 < u.1 i t x)} := by
    rintro u₁ ⟨hρ₁, hm₁, hs₁, hp₁⟩ u₂ ⟨hρ₂, hm₂, hs₂, hp₂⟩ w₁ w₂ hw₁ hw₂ hw
    refine ⟨fun i ↦ ((hρ₁ i).const_smul w₁).add ((hρ₂ i).const_smul w₂),
      fun i ↦ ((hm₁ i).const_smul w₁).add ((hm₂ i).const_smul w₂),
      fun i ↦ ((hs₁ i).const_smul w₁).add ((hs₂ i).const_smul w₂), fun i t ht x hx ↦ ?_⟩
    rcases hw₁.eq_or_lt with rfl | hw₁_pos
    · have hw₂1 : w₂ = 1 := by linarith
      simpa [hw₂1] using hp₂ i t ht x hx
    · exact add_pos_of_pos_of_nonneg (mul_pos hw₁_pos (hp₁ i t ht x hx))
        (mul_nonneg hw₂ (hp₂ i t ht x hx).le)
  refine ⟨hdom, fun u₁ hu₁ u₂ hu₂ w₁ w₂ hw₁ hw₂ hw ↦ ?_⟩
  have hu₁₂ := hdom hu₁ hu₂ hw₁ hw₂ hw
  have ⟨hc₁, he₁⟩ := mfcActionBox_onsagerBoltzmann_eq hα β hu₁.1 hu₁.2.1 hu₁.2.2.1 hu₁.2.2.2
  have ⟨hc₂, he₂⟩ := mfcActionBox_onsagerBoltzmann_eq hα β hu₂.1 hu₂.2.1 hu₂.2.2.1 hu₂.2.2.2
  have ⟨hc₁₂, he₁₂⟩ := mfcActionBox_onsagerBoltzmann_eq hα β hu₁₂.1 hu₁₂.2.1 hu₁₂.2.2.1 hu₁₂.2.2.2
  dsimp only; rw [he₁₂, he₁, he₂]; simp only [smul_eq_mul]
  rw [← spacetimeBoxIntegral_const_mul, ← spacetimeBoxIntegral_const_mul]
  have hi₁ := intOn_stBox ((continuousOn_const (c := w₁)).mul hc₁)
  have hi₂ := intOn_stBox ((continuousOn_const (c := w₂)).mul hc₂)
  rw [← spacetimeBoxIntegral_add hi₁ hi₂, ← sub_nonneg,
    ← spacetimeBoxIntegral_sub (hi₁.add hi₂) (intOn_stBox hc₁₂)]
  refine spacetimeBoxIntegral_nonneg fun t ht x hx ↦ sub_nonneg.mpr ?_
  have hpt := (convexOn_onsagerBoltzmannDensity (d := d) hα hβ).2
    (x := (fun i ↦ u₁.1 i t x, fun i ↦ u₁.2.1 i t x, fun i ↦ u₁.2.2 i t x))
    (fun i ↦ hu₁.2.2.2 i t ht x hx)
    (y := (fun i ↦ u₂.1 i t x, fun i ↦ u₂.2.1 i t x, fun i ↦ u₂.2.2 i t x))
    (fun i ↦ hu₂.2.2.2 i t ht x hx) hw₁ hw₂ hw
  have harg : (fun i ↦ (w₁ • u₁ + w₂ • u₂).1 i t x, fun i ↦ (w₁ • u₁ + w₂ • u₂).2.1 i t x,
      fun i ↦ (w₁ • u₁ + w₂ • u₂).2.2 i t x) =
      w₁ • (fun i ↦ u₁.1 i t x, fun i ↦ u₁.2.1 i t x, fun i ↦ u₁.2.2 i t x) +
        w₂ • (fun i ↦ u₂.1 i t x, fun i ↦ u₂.2.1 i t x, fun i ↦ u₂.2.2 i t x) := rfl
  rw [harg]; simpa only [smul_eq_mul] using hpt

/-- **Onsager–Boltzmann Barycenter Uniqueness**: for `0 < T`, `a < b`, `1 ≤ N`, `0 < α`, and
`0 < β_i`, any two positive admissible curves minimizing the Onsager–Boltzmann `mfcActionBox`
coincide everywhere on `[0, T] × boxDomain a b`, and their terminal barycenters agree on
`boxDomain a b`. -/
theorem unique_minimizer_onsagerBoltzmannBarycenterBox {d N : ℕ} (hN : 1 ≤ N) {T : ℝ}
    (hT : 0 < T) {a b : Fin d → ℝ} (hab : ∀ j, a j < b j) {α : ℝ} (hα : 0 < α)
    {β : Fin N → ℝ} (hβ : ∀ i, 0 < β i) {ρ₀ : Fin N → EuclideanSpace ℝ (Fin d) → ℝ}
    {q₁ q₂ : (Fin N → ℝ → EuclideanSpace ℝ (Fin d) → ℝ) ×
      (Fin N → ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) ×
      (Fin N → ℝ → EuclideanSpace ℝ (Fin d) → ℝ) × (EuclideanSpace ℝ (Fin d) → ℝ)}
    (hq₁ : q₁ ∈ {q | IsMFCBarycenterCurveBox T a b ρ₀ q.1 q.2.1 q.2.2.1 q.2.2.2 ∧
      ∀ i, ∀ t ∈ Set.Icc 0 T, ∀ x ∈ boxDomain a b, 0 < q.1 i t x})
    (hq₂ : q₂ ∈ {q | IsMFCBarycenterCurveBox T a b ρ₀ q.1 q.2.1 q.2.2.1 q.2.2.2 ∧
      ∀ i, ∀ t ∈ Set.Icc 0 T, ∀ x ∈ boxDomain a b, 0 < q.1 i t x})
    (hmin₁ : IsMinOn (fun q ↦ mfcActionBox T a b (fun _ ↦ onsagerDriftMobility)
      (fun _ ↦ onsagerReactionMobility α) (fun i ↦ boltzmannPotentialDensity (β i))
      q.1 q.2.1 q.2.2.1) {q | IsMFCBarycenterCurveBox T a b ρ₀ q.1 q.2.1 q.2.2.1 q.2.2.2 ∧
        ∀ i, ∀ t ∈ Set.Icc 0 T, ∀ x ∈ boxDomain a b, 0 < q.1 i t x} q₁)
    (hmin₂ : IsMinOn (fun q ↦ mfcActionBox T a b (fun _ ↦ onsagerDriftMobility)
      (fun _ ↦ onsagerReactionMobility α) (fun i ↦ boltzmannPotentialDensity (β i))
      q.1 q.2.1 q.2.2.1) {q | IsMFCBarycenterCurveBox T a b ρ₀ q.1 q.2.1 q.2.2.1 q.2.2.2 ∧
        ∀ i, ∀ t ∈ Set.Icc 0 T, ∀ x ∈ boxDomain a b, 0 < q.1 i t x} q₂) :
    (∀ i, ∀ t ∈ Set.Icc 0 T, ∀ x ∈ boxDomain a b,
      q₁.1 i t x = q₂.1 i t x ∧ q₁.2.1 i t x = q₂.2.1 i t x ∧
        q₁.2.2.1 i t x = q₂.2.2.1 i t x) ∧
    (∀ x ∈ boxDomain a b, q₁.2.2.2 x = q₂.2.2.2 x) := by
  let qm := (1 / 2 : ℝ) • q₁ + (1 / 2 : ℝ) • q₂
  have hqm : qm ∈ {q | IsMFCBarycenterCurveBox T a b ρ₀ q.1 q.2.1 q.2.2.1 q.2.2.2 ∧
      ∀ i, ∀ t ∈ Set.Icc 0 T, ∀ x ∈ boxDomain a b, 0 < q.1 i t x} := by
    rcases isMFCBarycenterCurveBox_iff.mp hq₁.1 with ⟨hρ₁, hm₁, hs₁, hϱ₁, hc₁, hbc₁, hpde₁, hend₁⟩
    rcases isMFCBarycenterCurveBox_iff.mp hq₂.1 with ⟨hρ₂, hm₂, hs₂, hϱ₂, hc₂, hbc₂, hpde₂, hend₂⟩
    refine ⟨isMFCBarycenterCurveBox_iff.mpr
      ⟨fun i ↦ ((hρ₁ i).const_smul (1 / 2 : ℝ)).add ((hρ₂ i).const_smul (1 / 2 : ℝ)),
      fun i ↦ ((hm₁ i).const_smul (1 / 2 : ℝ)).add ((hm₂ i).const_smul (1 / 2 : ℝ)),
      fun i ↦ ((hs₁ i).const_smul (1 / 2 : ℝ)).add ((hs₂ i).const_smul (1 / 2 : ℝ)),
      convex_densityCone (boxDomain a b) hϱ₁ hϱ₂ (by norm_num) (by norm_num) (by norm_num),
      fun i t ht ↦ convex_densityCone (boxDomain a b) (hc₁ i t ht) (hc₂ i t ht)
        (by norm_num) (by norm_num) (by norm_num),
      fun i t ht ↦ ((hbc₁ i t ht).smul_fun _).add ((hbc₂ i t ht).smul_fun _),
      fun i t ht x hx ↦ ?_, fun i x hx ↦ ?_⟩, fun i t ht x hx ↦ ?_⟩
    · have hd₁ := ((hρ₁ i).comp (contDiff_id.prodMk
          (contDiff_const : ContDiff ℝ 1 (fun _ : ℝ ↦ x)))).differentiable one_ne_zero t
      have hd₂ := ((hρ₂ i).comp (contDiff_id.prodMk
          (contDiff_const : ContDiff ℝ 1 (fun _ : ℝ ↦ x)))).differentiable one_ne_zero t
      have hm₁x : DifferentiableAt ℝ (q₁.2.1 i t) x := ((hm₁ i).comp ((contDiff_const :
          ContDiff ℝ 1 (fun _ : EuclideanSpace ℝ (Fin d) ↦ t)).prodMk
          contDiff_id)).differentiable one_ne_zero x
      have hm₂x : DifferentiableAt ℝ (q₂.2.1 i t) x := ((hm₂ i).comp ((contDiff_const :
          ContDiff ℝ 1 (fun _ : EuclideanSpace ℝ (Fin d) ↦ t)).prodMk
          contDiff_id)).differentiable one_ne_zero x
      have hdt : deriv (fun τ ↦ qm.1 i τ x) t =
          (1 / 2) * deriv (fun τ ↦ q₁.1 i τ x) t + (1 / 2) * deriv (fun τ ↦ q₂.1 i τ x) t :=
        ((hd₁.hasDerivAt.const_mul (1 / 2 : ℝ)).add (hd₂.hasDerivAt.const_mul (1 / 2 : ℝ))).deriv
      have hdiv : euclidDiv (qm.2.1 i t) x =
          (1 / 2) * euclidDiv (q₁.2.1 i t) x + (1 / 2) * euclidDiv (q₂.2.1 i t) x := by
        change euclidDiv (fun y ↦ ((1 / 2 : ℝ) • q₁.2.1 i t) y + ((1 / 2 : ℝ) • q₂.2.1 i t) y) x = _
        rw [euclidDiv_add (hm₁x.const_smul _) (hm₂x.const_smul _)]
        exact congrArg₂ (· + ·) (euclidDiv_smul_const _ _ x) (euclidDiv_smul_const _ _ x)
      rw [hdt, hdiv]; have hp1 := hpde₁ i t ht x hx; have hp2 := hpde₂ i t ht x hx
      simp only [qm, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul]; linarith
    · have he₁ := hend₁ i x hx; have he₂ := hend₂ i x hx
      exact ⟨by change (1 / 2 : ℝ) * q₁.1 i 0 x + (1 / 2 : ℝ) * q₂.1 i 0 x = ρ₀ i x
                rw [he₁.1, he₂.1]; ring,
        by change (1 / 2 : ℝ) * q₁.1 i T x + (1 / 2 : ℝ) * q₂.1 i T x =
              (1 / 2 : ℝ) * q₁.2.2.2 x + (1 / 2 : ℝ) * q₂.2.2.2 x
           rw [he₁.2, he₂.2]⟩
    · simp only [qm, Prod.fst_add, Prod.smul_fst, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      linarith [hq₁.2 i t ht x hx, hq₂.2 i t ht x hx]
  have hle₁ : _ ≤ _ := hmin₁ hqm; have hle₂ : _ ≤ _ := hmin₂ hqm; dsimp only at hle₁ hle₂
  let u₁ : PrimalTraj d N := (q₁.1, q₁.2.1, q₁.2.2.1)
  let u₂ : PrimalTraj d N := (q₂.1, q₂.2.1, q₂.2.2.1)
  let um : PrimalTraj d N := (1 / 2 : ℝ) • u₁ + (1 / 2 : ℝ) • u₂
  let z₁ (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :=
    (fun i ↦ u₁.1 i t x, fun i ↦ u₁.2.1 i t x, fun i ↦ u₁.2.2 i t x)
  let z₂ (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :=
    (fun i ↦ u₂.1 i t x, fun i ↦ u₂.2.1 i t x, fun i ↦ u₂.2.2 i t x)
  let gap (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
    (1 / 2) * onsagerBoltzmannDensity α β (z₁ t x) +
      (1 / 2) * onsagerBoltzmannDensity α β (z₂ t x) -
      onsagerBoltzmannDensity α β ((1 / 2 : ℝ) • z₁ t x + (1 / 2 : ℝ) • z₂ t x)
  have hgap_nonneg : ∀ t ∈ Set.Icc 0 T, ∀ x ∈ boxDomain a b, 0 ≤ gap t x := fun t ht x hx ↦
    sub_nonneg.mpr <| (convexOn_onsagerBoltzmannDensity hα fun i ↦ (hβ i).le).2
      (fun i ↦ hq₁.2 i t ht x hx) (fun i ↦ hq₂.2 i t ht x hx)
      (by norm_num) (by norm_num) (by norm_num)
  have ⟨hc₁, he₁⟩ := mfcActionBox_onsagerBoltzmann_eq hα β (u := u₁)
    (fun i ↦ (hq₁.1.1 i).continuous) (fun i ↦ (hq₁.1.2.1 i).continuous) hq₁.1.2.2.1 hq₁.2
  have ⟨hc₂, he₂⟩ := mfcActionBox_onsagerBoltzmann_eq hα β (u := u₂)
    (fun i ↦ (hq₂.1.1 i).continuous) (fun i ↦ (hq₂.1.2.1 i).continuous) hq₂.1.2.2.1 hq₂.2
  have ⟨hcm, hem⟩ := mfcActionBox_onsagerBoltzmann_eq hα β (u := um)
    (fun i ↦ (hqm.1.1 i).continuous) (fun i ↦ (hqm.1.2.1 i).continuous) hqm.1.2.2.1 hqm.2
  have hgap_cont : ContinuousOn (Function.uncurry gap) (Set.Icc 0 T ×ˢ boxDomain a b) :=
    (((continuousOn_const (c := (1 / 2 : ℝ))).mul hc₁).add
      ((continuousOn_const (c := (1 / 2 : ℝ))).mul hc₂)).sub hcm
  have hgap_int_le : spacetimeBoxIntegral T a b gap ≤ 0 := by
    have hi₁ := intOn_stBox ((continuousOn_const (c := (1 / 2 : ℝ))).mul hc₁)
    have hi₂ := intOn_stBox ((continuousOn_const (c := (1 / 2 : ℝ))).mul hc₂)
    have hEq : spacetimeBoxIntegral T a b gap =
        (1 / 2) * mfcActionBox T a b (fun _ ↦ onsagerDriftMobility)
          (fun _ ↦ onsagerReactionMobility α) (fun i ↦ boltzmannPotentialDensity (β i))
          q₁.1 q₁.2.1 q₁.2.2.1 +
        (1 / 2) * mfcActionBox T a b (fun _ ↦ onsagerDriftMobility)
          (fun _ ↦ onsagerReactionMobility α) (fun i ↦ boltzmannPotentialDensity (β i))
          q₂.1 q₂.2.1 q₂.2.2.1 -
        mfcActionBox T a b (fun _ ↦ onsagerDriftMobility)
          (fun _ ↦ onsagerReactionMobility α) (fun i ↦ boltzmannPotentialDensity (β i))
          qm.1 qm.2.1 qm.2.2.1 := by
      change _ = (1 / 2) * mfcActionBox T a b (fun _ ↦ onsagerDriftMobility)
          (fun _ ↦ onsagerReactionMobility α) (fun i ↦ boltzmannPotentialDensity (β i))
          u₁.1 u₁.2.1 u₁.2.2 +
        (1 / 2) * mfcActionBox T a b (fun _ ↦ onsagerDriftMobility)
          (fun _ ↦ onsagerReactionMobility α) (fun i ↦ boltzmannPotentialDensity (β i))
          u₂.1 u₂.2.1 u₂.2.2 -
        mfcActionBox T a b (fun _ ↦ onsagerDriftMobility)
          (fun _ ↦ onsagerReactionMobility α) (fun i ↦ boltzmannPotentialDensity (β i))
          um.1 um.2.1 um.2.2
      rw [he₁, he₂, hem, ← spacetimeBoxIntegral_const_mul, ← spacetimeBoxIntegral_const_mul,
        ← spacetimeBoxIntegral_add hi₁ hi₂,
        ← spacetimeBoxIntegral_sub (hi₁.add hi₂) (intOn_stBox hcm)]; rfl
    rw [hEq]; linarith
  have hz_eq : ∀ t ∈ Set.Icc 0 T, ∀ x ∈ boxDomain a b, z₁ t x = z₂ t x := by
    intro t ht x hx; by_contra hne
    have hpos : 0 < gap t x := sub_pos.mpr <| (strictConvexOn_onsagerBoltzmannDensity hα hβ).2
      (fun i ↦ hq₁.2 i t ht x hx) (fun i ↦ hq₂.2 i t ht x hx) hne
      (by norm_num) (by norm_num) (by norm_num)
    exact (spacetimeBoxIntegral_pos_of_pos_at hT hab hgap_cont hgap_nonneg ht hx hpos).not_ge
      hgap_int_le
  refine ⟨fun i t ht x hx ↦ ?_, fun x hx ↦ ?_⟩
  · have h := hz_eq t ht x hx
    exact ⟨congrFun (congrArg Prod.fst h) i, congrFun (congrArg (Prod.fst ∘ Prod.snd) h) i,
      congrFun (congrArg (Prod.snd ∘ Prod.snd) h) i⟩
  · let i₀ : Fin N := ⟨0, by omega⟩
    have h := congrFun (congrArg Prod.fst (hz_eq T ⟨hT.le, le_rfl⟩ x hx)) i₀
    rw [← (hq₁.1.2.2.2.2.2.2.2 i₀ x hx).2, ← (hq₂.1.2.2.2.2.2.2.2 i₀ x hx).2]; exact h

end Papers.arxiv_2404_01586
end
end
