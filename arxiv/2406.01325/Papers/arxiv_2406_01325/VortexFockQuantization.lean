module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergei V. Talalov, "The system of the
   vortex-like structures: the viewpoint on a turbulence modelling", arXiv:2406.01325 (v1),
   https://arxiv.org/abs/2406.01325, DOI: https://doi.org/10.1016/j.chaos.2024.115097. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_01325.VortexFockHilbert
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Vortex Fock Quantization, Energy Spectrum, and Partition Function

This module formalizes the quantum-mechanical sector and statistical-mechanics partition
function of Sergei V. Talalov's vortex-filament turbulence model (`arXiv:2406.01325v1`,
Sections 3 and 4), building on `Papers.arxiv_2406_01325.VortexFockHilbert`:

1. The `M`-vortex Bose-symmetric sector on `MVortexHilbert M K` (`H_M = H_pq^M ⊗ H_j^M`),
   canonical embedding into `VortexFockWavefunction M K`, and Bose-symmetrized product states.
2. Fock annihilation operator `â(p, n)`, number and kinetic operators, exact free Hamiltonian
   eigenvalues for distributional momentum-shell eigenstates, `L²`-vanishing of strict
   sphere-supported functions, Weyl `ε`-shell approximate eigenstates in `MVortexHilbert M K`,
   and explicit counterexamples for the `(2 m₀ M)⁻¹` kinetic prefactor and nonuniform `α₁`.
3. Additive single-filament decomposition of the energy spectrum, multiplicative factorization
   of the canonical partition function `Z` across `M` vortex filaments, and the closed-form
   geometric product formula for the infinite oscillator partition sum.

All results are proven using standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2406_01325

open scoped BigOperators

/-! ## 3. M-Vortex Fock Sector, Free Hamiltonian, and Eigenvalues -/

/-- `M`-vortex Fock-sector wavefunction `f^M_{n₁,...,n_M}(p₁,...,p_M)` (ambient pointwise/
distributional space extending `MVortexHilbert M K`). -/
abbrev VortexFockWavefunction (M K : ℕ) : Type :=
  MultiModeOccupations M K → (Fin M → EuclideanSpace ℝ (Fin 3)) → ℂ

/-- Canonical wavefunction representative of a state `Ψ ∈ MVortexHilbert M K`. -/
noncomputable def MVortexHilbert.toWavefunction {M K : ℕ}
    (Ψ : MVortexHilbert M K) : VortexFockWavefunction M K :=
  fun n p ↦ (Ψ n : (Fin M → EuclideanSpace ℝ (Fin 3)) → ℂ) p

theorem MVortexHilbert.toWavefunction_def {M K : ℕ} (Ψ : MVortexHilbert M K) :
    Ψ.toWavefunction = fun n p ↦ (Ψ n : (Fin M → EuclideanSpace ℝ (Fin 3)) → ℂ) p := by
  funext n p
  exact MVortexHilbert.toWavefunction.eq_def Ψ n p

/-- Bose exchange symmetry (a.e.) on `MVortexHilbert M K`. -/
def IsBoseSymmetricL2 {M K : ℕ} (Ψ : MVortexHilbert M K) : Prop :=
  ∀ (π : Equiv.Perm (Fin M)) (n : MultiModeOccupations M K),
    ∀ᵐ p ∂(MeasureTheory.Measure.pi fun _ : Fin M ↦
        (MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin 3)))),
      Ψ.toWavefunction (n ∘ π) (p ∘ π) = Ψ.toWavefunction n p

theorem isBoseSymmetricL2_def {M K : ℕ} (Ψ : MVortexHilbert M K) :
    IsBoseSymmetricL2 Ψ =
      (∀ (π : Equiv.Perm (Fin M)) (n : MultiModeOccupations M K),
        ∀ᵐ p ∂(MeasureTheory.Measure.pi fun _ : Fin M ↦
            (MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin 3)))),
          Ψ.toWavefunction (n ∘ π) (p ∘ π) = Ψ.toWavefunction n p) := by
  exact IsBoseSymmetricL2.eq_def Ψ

/-- Bose-symmetrized `M`-vortex product state in the Hilbert space `MVortexHilbert M K`
constructed from single-particle states `g : ℕ → ExternalHilbert` and `multiOscBasis M K`. -/
noncomputable def boseEigenstateL2 {M K : ℕ}
    (w : Fin M → ℕ) (s : MultiModeOccupations M K)
    (g : ℕ → ExternalHilbert) : MVortexHilbert M K :=
  (((M.factorial : ℂ) ^ 2)⁻¹) •
    ∑ τ : Equiv.Perm (Fin M),
      vortexTensorState
        (∑ π : Equiv.Perm (Fin M), externalTensorProd (fun ℓ ↦ g (w (π.symm ℓ))))
        (multiOscBasis M K (fun ℓ ↦ s (τ.symm ℓ)))

theorem boseEigenstateL2_def {M K : ℕ}
    (w : Fin M → ℕ) (s : MultiModeOccupations M K)
    (g : ℕ → ExternalHilbert) :
    boseEigenstateL2 w s g =
      (((M.factorial : ℂ) ^ 2)⁻¹) •
        ∑ τ : Equiv.Perm (Fin M),
          vortexTensorState
            (∑ π : Equiv.Perm (Fin M), externalTensorProd (fun ℓ ↦ g (w (π.symm ℓ))))
            (multiOscBasis M K (fun ℓ ↦ s (τ.symm ℓ))) := by
  exact boseEigenstateL2.eq_def w s g

/-- Bose exchange symmetry under simultaneous permutation of occupation and momentum labels. -/
def IsBoseSymmetric {M K : ℕ} (Ψ : VortexFockWavefunction M K) : Prop :=
  ∀ (π : Equiv.Perm (Fin M)) (n : MultiModeOccupations M K)
    (p : Fin M → EuclideanSpace ℝ (Fin 3)),
    Ψ (n ∘ π) (p ∘ π) = Ψ n p

theorem isBoseSymmetric_def {M K : ℕ} (Ψ : VortexFockWavefunction M K) :
    IsBoseSymmetric Ψ =
      (∀ (π : Equiv.Perm (Fin M)) (n : MultiModeOccupations M K)
        (p : Fin M → EuclideanSpace ℝ (Fin 3)),
        Ψ (n ∘ π) (p ∘ π) = Ψ n p) := by
  exact IsBoseSymmetric.eq_def Ψ

/-- Bose-symmetrized `M`-vortex product eigenstate wavefunction `f^M_{n₁,...,n_M}(p₁,...,p_M)`. -/
noncomputable def boseEigenstateWavefunction {M K : ℕ}
    (w : Fin M → ℕ) (s : MultiModeOccupations M K)
    (g : ℕ → EuclideanSpace ℝ (Fin 3) → ℂ) : VortexFockWavefunction M K :=
  fun n p ↦
    (((M.factorial : ℂ) ^ 2)⁻¹) *
      (∑ π : Equiv.Perm (Fin M), ∏ ℓ : Fin M, g (w ℓ) (p (π ℓ))) *
      (∑ τ : Equiv.Perm (Fin M), ∏ ℓ : Fin M, if s ℓ = n (τ ℓ) then (1 : ℂ) else 0)

theorem boseEigenstateWavefunction_def {M K : ℕ}
    (w : Fin M → ℕ) (s : MultiModeOccupations M K)
    (g : ℕ → EuclideanSpace ℝ (Fin 3) → ℂ) :
    boseEigenstateWavefunction w s g =
      fun n p ↦
        (((M.factorial : ℂ) ^ 2)⁻¹) *
          (∑ π : Equiv.Perm (Fin M), ∏ ℓ : Fin M, g (w ℓ) (p (π ℓ))) *
          (∑ τ : Equiv.Perm (Fin M), ∏ ℓ : Fin M, if s ℓ = n (τ ℓ) then (1 : ℂ) else 0) := by
  funext n p
  exact boseEigenstateWavefunction.eq_def w s g n p

/-- Every Bose-symmetrized product eigenstate satisfies `IsBoseSymmetric`. -/
theorem boseEigenstateWavefunction_isBoseSymmetric {M K : ℕ}
    (w : Fin M → ℕ) (s : MultiModeOccupations M K)
    (g : ℕ → EuclideanSpace ℝ (Fin 3) → ℂ) :
    IsBoseSymmetric (boseEigenstateWavefunction w s g) := by
  intro σ n p
  simp only [boseEigenstateWavefunction, Function.comp_apply]
  have hp : (∑ π : Equiv.Perm (Fin M), ∏ ℓ : Fin M, g (w ℓ) (p (σ (π ℓ)))) =
      ∑ π : Equiv.Perm (Fin M), ∏ ℓ : Fin M, g (w ℓ) (p (π ℓ)) := by
    refine Equiv.sum_comp (Equiv.mulLeft σ) (fun π ↦ ∏ ℓ : Fin M, g (w ℓ) (p (π ℓ)))
  have hn : (∑ τ : Equiv.Perm (Fin M), ∏ ℓ : Fin M, if s ℓ = n (σ (τ ℓ)) then (1 : ℂ) else 0) =
      ∑ τ : Equiv.Perm (Fin M), ∏ ℓ : Fin M, if s ℓ = n (τ ℓ) then (1 : ℂ) else 0 := by
    refine Equiv.sum_comp (Equiv.mulLeft σ)
      (fun τ ↦ ∏ ℓ : Fin M, if s ℓ = n (τ ℓ) then (1 : ℂ) else 0)
  rw [hp, hn]

/-- Fock annihilation operator `â(p, m) : H_{M+1} → H_M` acting on `(M + 1)`-vortex states. -/
noncomputable def fockAnnihilate {M K : ℕ}
    (p : EuclideanSpace ℝ (Fin 3)) (m : ModeOccupations K)
    (Ψ : VortexFockWavefunction (M + 1) K) : VortexFockWavefunction M K :=
  fun n q ↦ (Real.sqrt (M + 1 : ℕ) : ℂ) * Ψ (Fin.snoc n m) (Fin.snoc q p)

theorem fockAnnihilate_def {M K : ℕ}
    (p : EuclideanSpace ℝ (Fin 3)) (m : ModeOccupations K)
    (Ψ : VortexFockWavefunction (M + 1) K) :
    fockAnnihilate p m Ψ =
      fun n q ↦ (Real.sqrt (M + 1 : ℕ) : ℂ) * Ψ (Fin.snoc n m) (Fin.snoc q p) := by
  funext n q
  exact fockAnnihilate.eq_def p m Ψ n q

/-- Permutation on `Fin (M + 1)` mapping `Fin.last M` to `j` and `Fin.castSucc i` to
`j.succAbove i`. -/
private def insertAtLastPerm {M : ℕ} (j : Fin (M + 1)) : Equiv.Perm (Fin (M + 1)) where
  toFun i :=
    ⟨if i.1 = M then j.1 else if i.1 < j.1 then i.1 else i.1 + 1, by split_ifs <;> omega⟩
  invFun k :=
    ⟨if k.1 = j.1 then M else if k.1 < j.1 then k.1 else k.1 - 1, by split_ifs <;> omega⟩
  left_inv i := by
    ext
    dsimp only
    split_ifs <;> omega
  right_inv k := by
    ext
    dsimp only
    split_ifs <;> omega

private theorem snoc_removeNth_eq_comp {M : ℕ} {α : Type*} (j : Fin (M + 1))
    (x : Fin (M + 1) → α) :
    Fin.snoc (Fin.removeNth j x) (x j) = x ∘ insertAtLastPerm j := by
  ext i
  refine Fin.lastCases ?_ (fun r ↦ ?_) i
  · simp [insertAtLastPerm]
  · have hr : r.1 ≠ M := Nat.ne_of_lt r.2
    by_cases hlt : r.castSucc < j
    · simp [Fin.snoc_castSucc, Fin.removeNth, Fin.succAbove_of_castSucc_lt _ _ hlt,
        insertAtLastPerm, hlt, hr]
      rfl
    · have hle : j ≤ r.castSucc := not_lt.mp hlt
      simp [Fin.snoc_castSucc, Fin.removeNth, Fin.succAbove_of_le_castSucc _ _ hle,
        insertAtLastPerm, hlt, hr]
      rfl

/-- Integrated Fock number operator `∑_n ∫ d³p â^+(p, n) â(p, n)` on `M`-vortex wavefunctions. -/
noncomputable def fockNumberOperator {M K : ℕ}
    (Ψ : VortexFockWavefunction M K) : VortexFockWavefunction M K :=
  match M with
  | 0 => 0
  | M' + 1 => fun n p ↦
      ∑ j : Fin (M' + 1),
        (1 / (Real.sqrt (M' + 1 : ℕ) : ℂ)) *
          (fockAnnihilate (p j) (n j) Ψ) (Fin.removeNth j n) (Fin.removeNth j p)

theorem fockNumberOperator_def {M K : ℕ}
    (Ψ : VortexFockWavefunction M K) :
    fockNumberOperator Ψ =
      match M with
      | 0 => 0
      | M' + 1 => fun n p ↦
          ∑ j : Fin (M' + 1),
            (1 / (Real.sqrt (M' + 1 : ℕ) : ℂ)) *
              (fockAnnihilate (p j) (n j) Ψ) (Fin.removeNth j n) (Fin.removeNth j p) := by
  exact fockNumberOperator.eq_def Ψ

/-- Integrated Fock kinetic operator `∑_n ∫ d³p ‖p‖² â^+(p, n) â(p, n)` on `M`-vortex states. -/
noncomputable def fockKineticOperator {M K : ℕ}
    (Ψ : VortexFockWavefunction M K) : VortexFockWavefunction M K :=
  match M with
  | 0 => 0
  | M' + 1 => fun n p ↦
      ∑ j : Fin (M' + 1),
        ((‖p j‖ ^ 2 : ℝ) : ℂ) * (1 / (Real.sqrt (M' + 1 : ℕ) : ℂ)) *
          (fockAnnihilate (p j) (n j) Ψ) (Fin.removeNth j n) (Fin.removeNth j p)

theorem fockKineticOperator_def {M K : ℕ}
    (Ψ : VortexFockWavefunction M K) :
    fockKineticOperator Ψ =
      match M with
      | 0 => 0
      | M' + 1 => fun n p ↦
          ∑ j : Fin (M' + 1),
            ((‖p j‖ ^ 2 : ℝ) : ℂ) * (1 / (Real.sqrt (M' + 1 : ℕ) : ℂ)) *
              (fockAnnihilate (p j) (n j) Ψ) (Fin.removeNth j n) (Fin.removeNth j p) := by
  exact fockKineticOperator.eq_def Ψ

/-- On any Bose-symmetric `M`-vortex state, the Fock number operator acts as multiplication
by `M`. -/
theorem fockNumberOperator_of_isBoseSymmetric {M K : ℕ}
    {Ψ : VortexFockWavefunction M K} (hΨ : IsBoseSymmetric Ψ)
    (n : MultiModeOccupations M K) (p : Fin M → EuclideanSpace ℝ (Fin 3)) :
    fockNumberOperator Ψ n p = (M : ℂ) * Ψ n p := by
  cases M with
  | zero => simp [fockNumberOperator]
  | succ M' =>
    have hsqrt : (Real.sqrt (M' + 1 : ℕ) : ℂ) ≠ 0 := by
      have hpos : (0 : ℝ) < Real.sqrt (M' + 1 : ℕ) := Real.sqrt_pos.mpr (by positivity)
      exact Complex.ofReal_ne_zero.mpr (ne_of_gt hpos)
    simp only [fockNumberOperator, fockAnnihilate, snoc_removeNth_eq_comp,
      hΨ (insertAtLastPerm _) n p, one_div, inv_mul_cancel_left₀ hsqrt,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- On any Bose-symmetric `M`-vortex state, the Fock kinetic operator acts as multiplication
by `∑ j, ‖p j‖²`. -/
theorem fockKineticOperator_of_isBoseSymmetric {M K : ℕ}
    {Ψ : VortexFockWavefunction M K} (hΨ : IsBoseSymmetric Ψ)
    (n : MultiModeOccupations M K) (p : Fin M → EuclideanSpace ℝ (Fin 3)) :
    fockKineticOperator Ψ n p = ((∑ j : Fin M, ‖p j‖ ^ 2 : ℝ) : ℂ) * Ψ n p := by
  cases M with
  | zero => simp [fockKineticOperator]
  | succ M' =>
    have hsqrt : (Real.sqrt (M' + 1 : ℕ) : ℂ) ≠ 0 := by
      have hpos : (0 : ℝ) < Real.sqrt (M' + 1 : ℕ) := Real.sqrt_pos.mpr (by positivity)
      exact Complex.ofReal_ne_zero.mpr (ne_of_gt hpos)
    simp only [fockKineticOperator, fockAnnihilate, snoc_removeNth_eq_comp,
      hΨ (insertAtLastPerm _) n p, one_div, mul_assoc, inv_mul_cancel_left₀ hsqrt,
      ← Finset.sum_mul, Complex.ofReal_sum]

/-- Normal-mode oscillator frequency `Ω_k = (k + 1) √((k + 1)² - 1)` for `k : Fin K`
(indexing physical mode numbers `1, ..., K`). -/
noncomputable def oscModeFreq {K : ℕ} (k : Fin K) : ℝ :=
  (k.1 + 1 : ℝ) * Real.sqrt (((k.1 + 1 : ℝ) ^ 2) - 1)

theorem oscModeFreq_def {K : ℕ} (k : Fin K) :
    oscModeFreq k = (k.1 + 1 : ℝ) * Real.sqrt (((k.1 + 1 : ℝ) ^ 2) - 1) := by
  exact oscModeFreq.eq_def k

theorem oscModeFreq_nonneg {K : ℕ} (k : Fin K) : 0 ≤ oscModeFreq k := by
  unfold oscModeFreq
  positivity

theorem oscModeFreq_pos {K : ℕ} {k : Fin K} (hk : 0 < k.1) : 0 < oscModeFreq k := by
  unfold oscModeFreq
  have hk1 : (2 : ℝ) ≤ (k.1 + 1 : ℝ) := by
    have : (1 : ℝ) ≤ (k.1 : ℝ) := Nat.one_le_cast.mpr hk
    linarith
  have hsq : (0 : ℝ) < ((k.1 + 1 : ℝ) ^ 2) - 1 := by nlinarith
  exact mul_pos (by positivity) (Real.sqrt_pos.mpr hsq)

/-- Free `M`-vortex Hamiltonian action `Ĥ_0^M` specialized to `N = 1, b₀ = 1`
with kinetic prefactor `ħ² / (2 m₀)`. -/
noncomputable def freeVortexHamiltonianAction {M K : ℕ}
    (ħ m₀ t₀ : ℝ) (α₁ : Fin M → ℝ)
    (Ψ : VortexFockWavefunction M K) : VortexFockWavefunction M K :=
  fun n p ↦
    (((ħ ^ 2 / (2 * m₀) : ℝ) : ℂ)) * fockKineticOperator Ψ n p +
      (((ħ / (2 * t₀) : ℝ) : ℂ)) *
        (∑ ℓ : Fin M, ∑ k : Fin K,
          ((α₁ ℓ * oscModeFreq k : ℝ) : ℂ) *
            (oscSymmNumber ℓ k (multiOscBasis M K n)) n) * Ψ n p

theorem freeVortexHamiltonianAction_def {M K : ℕ}
    (ħ m₀ t₀ : ℝ) (α₁ : Fin M → ℝ)
    (Ψ : VortexFockWavefunction M K) :
    freeVortexHamiltonianAction ħ m₀ t₀ α₁ Ψ =
      fun n p ↦
        (((ħ ^ 2 / (2 * m₀) : ℝ) : ℂ)) * fockKineticOperator Ψ n p +
          (((ħ / (2 * t₀) : ℝ) : ℂ)) *
            (∑ ℓ : Fin M, ∑ k : Fin K,
              ((α₁ ℓ * oscModeFreq k : ℝ) : ℂ) *
                (oscSymmNumber ℓ k (multiOscBasis M K n)) n) * Ψ n p := by
  funext n p
  exact freeVortexHamiltonianAction.eq_def ħ m₀ t₀ α₁ Ψ n p

/-- Literal free Hamiltonian action with kinetic prefactor `(2 m₀ M)⁻¹` as written in the
specialized display formula of the source preprint. -/
noncomputable def literalHamFree1Action {M K : ℕ}
    (ħ m₀ t₀ : ℝ) (α₁ : Fin M → ℝ)
    (Ψ : VortexFockWavefunction M K) : VortexFockWavefunction M K :=
  fun n p ↦
    ((((2 * m₀ * (M : ℝ))⁻¹ : ℝ) : ℂ)) * fockKineticOperator Ψ n p +
      (((ħ / (2 * t₀) : ℝ) : ℂ)) *
        (∑ ℓ : Fin M, ∑ k : Fin K,
          ((α₁ ℓ * oscModeFreq k : ℝ) : ℂ) *
            (oscSymmNumber ℓ k (multiOscBasis M K n)) n) * Ψ n p

theorem literalHamFree1Action_def {M K : ℕ}
    (ħ m₀ t₀ : ℝ) (α₁ : Fin M → ℝ)
    (Ψ : VortexFockWavefunction M K) :
    literalHamFree1Action ħ m₀ t₀ α₁ Ψ =
      fun n p ↦
        ((((2 * m₀ * (M : ℝ))⁻¹ : ℝ) : ℂ)) * fockKineticOperator Ψ n p +
          (((ħ / (2 * t₀) : ℝ) : ℂ)) *
            (∑ ℓ : Fin M, ∑ k : Fin K,
              ((α₁ ℓ * oscModeFreq k : ℝ) : ℂ) *
                (oscSymmNumber ℓ k (multiOscBasis M K n)) n) * Ψ n p := by
  funext n p
  exact literalHamFree1Action.eq_def ħ m₀ t₀ α₁ Ψ n p

/-- Exact `M`-vortex energy eigenvalue `E_[σ](α₁(1), ..., α₁(M))`. -/
noncomputable def vortexEnergySpectrum {M K : ℕ}
    (ħ m₀ t₀ : ℝ) (α₁ : Fin M → ℝ) (lam : ℕ → ℝ)
    (w : Fin M → ℕ) (s : MultiModeOccupations M K) : ℝ :=
  (ħ ^ 2 / (2 * m₀)) * ∑ ℓ : Fin M, (lam (w ℓ)) ^ 2 +
    (ħ / t₀) * ∑ ℓ : Fin M, ∑ k : Fin K,
      α₁ ℓ * oscModeFreq k * ((s ℓ k : ℝ) + 1 / 2)

theorem vortexEnergySpectrum_def {M K : ℕ}
    (ħ m₀ t₀ : ℝ) (α₁ : Fin M → ℝ) (lam : ℕ → ℝ)
    (w : Fin M → ℕ) (s : MultiModeOccupations M K) :
    vortexEnergySpectrum ħ m₀ t₀ α₁ lam w s =
      (ħ ^ 2 / (2 * m₀)) * ∑ ℓ : Fin M, (lam (w ℓ)) ^ 2 +
        (ħ / t₀) * ∑ ℓ : Fin M, ∑ k : Fin K,
          α₁ ℓ * oscModeFreq k * ((s ℓ k : ℝ) + 1 / 2) := by
  exact vortexEnergySpectrum.eq_def ħ m₀ t₀ α₁ lam w s

/-- Exact eigenvalue theorem: every Bose-symmetrized product state
`boseEigenstateWavefunction w s g` whose single-particle modes `g i` are supported on the
Dirichlet Laplacian energy shells `‖q‖² = (lam i)²` is an eigenstate of
`freeVortexHamiltonianAction` with eigenvalue `vortexEnergySpectrum ħ m₀ t₀ α₁ lam w s`. -/
theorem freeVortexHamiltonian_eigenvalue {M K : ℕ}
    (ħ m₀ t₀ α : ℝ) (α₁ : Fin M → ℝ) (hα : ∀ ℓ : Fin M, α₁ ℓ = α)
    (lam : ℕ → ℝ) (w : Fin M → ℕ) (s : MultiModeOccupations M K)
    (g : ℕ → EuclideanSpace ℝ (Fin 3) → ℂ)
    (hg : ∀ (i : ℕ) (q : EuclideanSpace ℝ (Fin 3)), g i q ≠ 0 → ‖q‖ ^ 2 = (lam i) ^ 2)
    (n : MultiModeOccupations M K) (p : Fin M → EuclideanSpace ℝ (Fin 3)) :
    freeVortexHamiltonianAction ħ m₀ t₀ α₁ (boseEigenstateWavefunction w s g) n p =
      (vortexEnergySpectrum ħ m₀ t₀ α₁ lam w s : ℂ) *
        boseEigenstateWavefunction w s g n p := by
  by_cases hzero : boseEigenstateWavefunction w s g n p = 0
  · simp only [freeVortexHamiltonianAction, hzero, mul_zero, add_zero]
    cases M with
    | zero => simp [fockKineticOperator]
    | succ M' =>
      have hsymm := boseEigenstateWavefunction_isBoseSymmetric w s g
      rw [fockKineticOperator_of_isBoseSymmetric hsymm, hzero, mul_zero, mul_zero]
  · have hsp_ne : (∑ π : Equiv.Perm (Fin M), ∏ ℓ : Fin M, g (w ℓ) (p (π ℓ))) ≠ 0 := by
      intro h0
      apply hzero
      simp [boseEigenstateWavefunction, h0]
    have hocc_ne :
        (∑ τ : Equiv.Perm (Fin M), ∏ ℓ : Fin M, if s ℓ = n (τ ℓ) then (1 : ℂ) else 0) ≠ 0 := by
      intro h0
      apply hzero
      simp [boseEigenstateWavefunction, h0]
    obtain ⟨π, -, hπ⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsp_ne
    obtain ⟨τ, -, hτ⟩ := Finset.exists_ne_zero_of_sum_ne_zero hocc_ne
    have hmom : (∑ ℓ : Fin M, ‖p ℓ‖ ^ 2) = ∑ ℓ : Fin M, (lam (w ℓ)) ^ 2 := by
      have h1 : (∑ ℓ : Fin M, ‖p ℓ‖ ^ 2) = ∑ ℓ : Fin M, ‖p (π ℓ)‖ ^ 2 :=
        (Equiv.sum_comp π (fun ℓ ↦ ‖p ℓ‖ ^ 2)).symm
      rw [h1]
      refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
      have hgℓ : g (w ℓ) (p (π ℓ)) ≠ 0 := fun h0 ↦ hπ (Finset.prod_eq_zero (Finset.mem_univ ℓ) h0)
      exact hg (w ℓ) (p (π ℓ)) hgℓ
    have hocc_eq : ∀ ℓ : Fin M, s ℓ = n (τ ℓ) := by
      intro ℓ
      by_contra hne
      apply hτ
      refine Finset.prod_eq_zero (Finset.mem_univ ℓ) ?_
      simp [hne]
    have hosc_sum :
        (∑ ℓ : Fin M, ∑ k : Fin K, α₁ ℓ * oscModeFreq k * ((n ℓ k : ℝ) + 1 / 2)) =
          ∑ ℓ : Fin M, ∑ k : Fin K, α₁ ℓ * oscModeFreq k * ((s ℓ k : ℝ) + 1 / 2) := by
      simp_rw [hα]
      rw [Finset.sum_comm]
      conv_rhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hperm :
          (∑ ℓ : Fin M, α * oscModeFreq k * ((n ℓ k : ℝ) + 1 / 2)) =
            ∑ ℓ : Fin M, α * oscModeFreq k * ((n (τ ℓ) k : ℝ) + 1 / 2) :=
        (Equiv.sum_comp τ (fun ℓ ↦ α * oscModeFreq k * ((n ℓ k : ℝ) + 1 / 2))).symm
      rw [hperm]
      refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
      rw [← hocc_eq ℓ]
    have hsymm := boseEigenstateWavefunction_isBoseSymmetric w s g
    rw [freeVortexHamiltonianAction, fockKineticOperator_of_isBoseSymmetric hsymm, hmom]
    have hosc_basis :
        (∑ ℓ : Fin M, ∑ k : Fin K,
          ((α₁ ℓ * oscModeFreq k : ℝ) : ℂ) *
            (oscSymmNumber ℓ k (multiOscBasis M K n)) n) =
          ((2 : ℂ) *
            ((∑ ℓ : Fin M, ∑ k : Fin K,
              α₁ ℓ * oscModeFreq k * ((s ℓ k : ℝ) + 1 / 2) : ℝ) : ℂ)) := by
      simp only [oscSymmNumber_basis, lp.coeFn_smul, Pi.smul_apply, multiOscBasis_apply_self,
        smul_eq_mul, mul_one]
      rw [← hosc_sum]
      push_cast
      simp only [Finset.mul_sum]
      refine Finset.sum_congr rfl fun ℓ _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
      ring
    rw [hosc_basis]
    simp only [vortexEnergySpectrum]
    push_cast
    ring

/-- Eigenvalue formula for `literalHamFree1Action` with kinetic prefactor `(2 m₀ M)⁻¹`. -/
theorem literalHamFree1_eigenvalue {M K : ℕ}
    (ħ m₀ t₀ α : ℝ) (α₁ : Fin M → ℝ) (hα : ∀ ℓ : Fin M, α₁ ℓ = α)
    (lam : ℕ → ℝ) (w : Fin M → ℕ) (s : MultiModeOccupations M K)
    (g : ℕ → EuclideanSpace ℝ (Fin 3) → ℂ)
    (hg : ∀ (i : ℕ) (q : EuclideanSpace ℝ (Fin 3)), g i q ≠ 0 → ‖q‖ ^ 2 = (lam i) ^ 2)
    (n : MultiModeOccupations M K) (p : Fin M → EuclideanSpace ℝ (Fin 3)) :
    literalHamFree1Action ħ m₀ t₀ α₁ (boseEigenstateWavefunction w s g) n p =
      ((((2 * m₀ * (M : ℝ))⁻¹ * ∑ ℓ : Fin M, (lam (w ℓ)) ^ 2 +
        (ħ / t₀) * ∑ ℓ : Fin M, ∑ k : Fin K,
          α₁ ℓ * oscModeFreq k * ((s ℓ k : ℝ) + 1 / 2) : ℝ) : ℂ)) *
        boseEigenstateWavefunction w s g n p := by
  have hmain := freeVortexHamiltonian_eigenvalue ħ m₀ t₀ α α₁ hα lam w s g hg n p
  simp only [freeVortexHamiltonianAction, literalHamFree1Action, vortexEnergySpectrum] at hmain ⊢
  have hsymm := boseEigenstateWavefunction_isBoseSymmetric w s g
  rw [fockKineticOperator_of_isBoseSymmetric hsymm] at hmain ⊢
  by_cases hzero : boseEigenstateWavefunction w s g n p = 0
  · simp [hzero]
  · have hsp_ne : (∑ π : Equiv.Perm (Fin M), ∏ ℓ : Fin M, g (w ℓ) (p (π ℓ))) ≠ 0 := by
      intro h0
      apply hzero
      simp [boseEigenstateWavefunction, h0]
    obtain ⟨π, -, hπ⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsp_ne
    have hmom : (∑ ℓ : Fin M, ‖p ℓ‖ ^ 2) = ∑ ℓ : Fin M, (lam (w ℓ)) ^ 2 := by
      have h1 : (∑ ℓ : Fin M, ‖p ℓ‖ ^ 2) = ∑ ℓ : Fin M, ‖p (π ℓ)‖ ^ 2 :=
        (Equiv.sum_comp π (fun ℓ ↦ ‖p ℓ‖ ^ 2)).symm
      rw [h1]
      refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
      have hgℓ : g (w ℓ) (p (π ℓ)) ≠ 0 := fun h0 ↦ hπ (Finset.prod_eq_zero (Finset.mem_univ ℓ) h0)
      exact hg (w ℓ) (p (π ℓ)) hgℓ
    rw [hmom] at hmain ⊢
    calc
      (((2 * m₀ * (M : ℝ))⁻¹ : ℝ) : ℂ) *
          (((∑ ℓ : Fin M, (lam (w ℓ)) ^ 2 : ℝ) : ℂ) * boseEigenstateWavefunction w s g n p) +
          (((ħ / (2 * t₀) : ℝ) : ℂ)) *
            (∑ ℓ : Fin M, ∑ k : Fin K,
              ((α₁ ℓ * oscModeFreq k : ℝ) : ℂ) *
                (oscSymmNumber ℓ k (multiOscBasis M K n)) n) *
            boseEigenstateWavefunction w s g n p
        = (((2 * m₀ * (M : ℝ))⁻¹ : ℝ) : ℂ) *
            (((∑ ℓ : Fin M, (lam (w ℓ)) ^ 2 : ℝ) : ℂ) * boseEigenstateWavefunction w s g n p) +
          ((((ħ ^ 2 / (2 * m₀) : ℝ) : ℂ)) *
              (((∑ ℓ : Fin M, (lam (w ℓ)) ^ 2 : ℝ) : ℂ) * boseEigenstateWavefunction w s g n p) +
            (((ħ / (2 * t₀) : ℝ) : ℂ)) *
              (∑ ℓ : Fin M, ∑ k : Fin K,
                ((α₁ ℓ * oscModeFreq k : ℝ) : ℂ) *
                  (oscSymmNumber ℓ k (multiOscBasis M K n)) n) *
              boseEigenstateWavefunction w s g n p) -
          (((ħ ^ 2 / (2 * m₀) : ℝ) : ℂ)) *
            (((∑ ℓ : Fin M, (lam (w ℓ)) ^ 2 : ℝ) : ℂ) * boseEigenstateWavefunction w s g n p) := by
        ring
      _ = _ := by
        rw [hmain]
        push_cast
        ring

/-- Counterexample demonstrating that the literal kinetic prefactor `(2 m₀ M)⁻¹` differs from
`ħ² / (2 m₀)` (giving kinetic energy `1 / 2 ≠ 1`, with prefactors `1 / 4 ≠ 1 / 2`, for
`M = 2`, `ħ = 1`, `m₀ = 1`, `lam = fun _ ↦ 1`). -/
theorem errata_ham_free1_kinetic_prefactor_counterexample :
    let M : ℕ := 2
    let ħ : ℝ := 1
    let m₀ : ℝ := 1
    let lam : ℕ → ℝ := fun _ ↦ 1
    let w : Fin M → ℕ := fun _ ↦ 0
    (2 * m₀ * (M : ℝ))⁻¹ * ∑ ℓ : Fin M, (lam (w ℓ)) ^ 2 ≠
      (ħ ^ 2 / (2 * m₀)) * ∑ ℓ : Fin M, (lam (w ℓ)) ^ 2 := by
  norm_num

/-- Counterexample demonstrating that when `α₁` varies across filaments (`M = 2`, `K = 2`,
`α₁ = ![1, 2]`), the Bose-symmetrized state `boseEigenstateWavefunction` is not an eigenstate
of `freeVortexHamiltonianAction` with eigenvalue `vortexEnergySpectrum`, even when `lam` is
strictly positive (`lam ≡ 1`), `g` is shell-supported (`g i q ≠ 0 → ‖q‖² = (lam i)²`), and
the wavefunction is nonzero at `(n, p)`. -/
theorem errata_freeVortexHamiltonian_nonuniform_alpha_counterexample :
    let α₁ : Fin 2 → ℝ := ![1, 2]
    let lam : ℕ → ℝ := fun _ ↦ 1
    let w : Fin 2 → ℕ := fun _ ↦ 0
    let g : ℕ → EuclideanSpace ℝ (Fin 3) → ℂ :=
      fun i q ↦ if ‖q‖ ^ 2 = (lam i) ^ 2 then 1 else 0
    let s : MultiModeOccupations 2 2 := ![![0, 1], ![0, 0]]
    let n : MultiModeOccupations 2 2 := ![![0, 0], ![0, 1]]
    let p : Fin 2 → EuclideanSpace ℝ (Fin 3) := fun _ ↦ EuclideanSpace.single 0 1
    (∀ i, 0 < lam i) ∧
      (∀ (i : ℕ) (q : EuclideanSpace ℝ (Fin 3)), g i q ≠ 0 → ‖q‖ ^ 2 = (lam i) ^ 2) ∧
      boseEigenstateWavefunction w s g n p ≠ 0 ∧
      freeVortexHamiltonianAction 1 1 1 α₁ (boseEigenstateWavefunction w s g) n p ≠
        (vortexEnergySpectrum 1 1 1 α₁ lam w s : ℂ) *
          boseEigenstateWavefunction w s g n p := by
  intro α₁ lam w g s n p
  have hlam_pos : ∀ i, 0 < lam i := fun _ ↦ zero_lt_one
  have hg_supp :
      ∀ (i : ℕ) (q : EuclideanSpace ℝ (Fin 3)), g i q ≠ 0 → ‖q‖ ^ 2 = (lam i) ^ 2 := by
    intro i q hq
    dsimp only [g] at hq
    split_ifs at hq with h
    · exact h
    · exact False.elim (hq rfl)
  have hp_norm : ∀ ℓ : Fin 2, ‖p ℓ‖ ^ 2 = 1 := by
    intro ℓ
    simp [p]
  have hg_val : ∀ (i : ℕ) (ℓ : Fin 2), g i (p ℓ) = 1 := by
    intro i ℓ
    simp [g, lam, p]
  have hfreq0 : oscModeFreq (0 : Fin 2) = 0 := by simp [oscModeFreq]
  have hfreq : 0 < oscModeFreq (⟨1, by decide⟩ : Fin 2) := oscModeFreq_pos (by decide)
  have h01 : (![0, 1] : ModeOccupations 2) ≠ ![0, 0] := by
    intro h
    have := congrFun h 1
    simp at this
  have hwf : boseEigenstateWavefunction w s g n p = (1 / 2 : ℂ) := by
    rw [boseEigenstateWavefunction_def]
    dsimp only
    have hperm :
        (∑ τ : Equiv.Perm (Fin 2),
          ∏ ℓ : Fin 2, if s ℓ = n (τ ℓ) then (1 : ℂ) else 0) = 1 := by
      rw [Finset.sum_eq_single (Equiv.swap (0 : Fin 2) 1)]
      · simp [s, n]
      · intro τ _ hτ
        rw [Fin.prod_univ_two]
        match h0 : τ 0 with
        | 0 => simp [s, n, h01]
        | 1 =>
          match h1 : τ 1 with
          | 0 =>
            exfalso
            apply hτ
            ext i
            fin_cases i <;> simp [h0, h1]
          | 1 =>
            have hinj : (0 : Fin 2) = 1 := τ.injective (h0.trans h1.symm)
            exact absurd hinj (by decide)
      · intro hnot
        exact False.elim (hnot (Finset.mem_univ _))
    rw [hperm]
    simp only [Nat.factorial_two, Nat.cast_ofNat, Fin.prod_univ_two, hg_val, mul_one,
      Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
    norm_num
  have hwf_ne : boseEigenstateWavefunction w s g n p ≠ 0 := by
    rw [hwf]
    norm_num
  have hsymm := boseEigenstateWavefunction_isBoseSymmetric w s g
  have hact :
      freeVortexHamiltonianAction 1 1 1 α₁ (boseEigenstateWavefunction w s g) n p =
        (((1 / 2 : ℝ) + (7 / 4 : ℝ) * oscModeFreq (⟨1, by decide⟩ : Fin 2) : ℝ) : ℂ) := by
    rw [freeVortexHamiltonianAction_def]
    dsimp only
    rw [fockKineticOperator_of_isBoseSymmetric hsymm, hwf]
    simp only [oscSymmNumber_basis, lp.coeFn_smul, Pi.smul_apply, multiOscBasis_apply_self,
      smul_eq_mul, mul_one, Fin.sum_univ_two, Fin.isValue, hp_norm, α₁, n, hfreq0,
      Matrix.cons_val_zero, Matrix.cons_val_one, Nat.cast_zero, Nat.cast_one]
    push_cast
    ring
  have hspec :
      (vortexEnergySpectrum 1 1 1 α₁ lam w s : ℂ) *
        boseEigenstateWavefunction w s g n p =
        (((1 / 2 : ℝ) + (5 / 4 : ℝ) * oscModeFreq (⟨1, by decide⟩ : Fin 2) : ℝ) : ℂ) := by
    rw [vortexEnergySpectrum_def, hwf]
    simp only [Fin.sum_univ_two, Fin.isValue, lam, α₁, s, hfreq0,
      Matrix.cons_val_zero, Matrix.cons_val_one, Nat.cast_zero, Nat.cast_one]
    push_cast
    ring
  refine ⟨hlam_pos, hg_supp, hwf_ne, ?_⟩
  rw [hact, hspec]
  intro heq
  have hreal : (1 / 2 : ℝ) + (7 / 4 : ℝ) * oscModeFreq (⟨1, by decide⟩ : Fin 2) =
      (1 / 2 : ℝ) + (5 / 4 : ℝ) * oscModeFreq (⟨1, by decide⟩ : Fin 2) :=
    Complex.ofReal_injective heq
  linarith

private lemma lp_sum_apply {α : Type*} {E : α → Type*} [(i : α) → NormedAddCommGroup (E i)]
    {ι : Type*} (s : Finset ι) (f : ι → lp E 2) (a : α) :
    (∑ i ∈ s, f i) a = ∑ i ∈ s, f i a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, lp.coeFn_add, Pi.add_apply, ih, Finset.sum_insert hi]

private lemma Lp_finset_sum_ae {α : Type*} [MeasurableSpace α] {μ : MeasureTheory.Measure α}
    {ι : Type*} (s : Finset ι) (f : ι → MeasureTheory.Lp ℂ 2 μ) :
    (⇑(∑ i ∈ s, f i) : α → ℂ) =ᵐ[μ] fun x ↦ ∑ i ∈ s, (f i : α → ℂ) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    filter_upwards [MeasureTheory.Lp.coeFn_zero ℂ 2 μ] with x hx
    exact hx.trans (Pi.zero_apply x)
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    filter_upwards [MeasureTheory.Lp.coeFn_add (f i) (∑ j ∈ s, f j), ih] with x hx1 hx2
    rw [hx1, Pi.add_apply, hx2]

/-- `boseEigenstateL2 w s g` represents `boseEigenstateWavefunction w s (fun i ↦ (g i : Vec3 → ℂ))`
almost everywhere in every occupation sector `n`. -/
theorem boseEigenstateL2_toWavefunction_ae {M K : ℕ}
    (w : Fin M → ℕ) (s : MultiModeOccupations M K) (g : ℕ → ExternalHilbert)
    (n : MultiModeOccupations M K) :
    (boseEigenstateL2 w s g).toWavefunction n =ᵐ[MeasureTheory.Measure.pi fun _ : Fin M ↦
        (MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin 3)))]
      boseEigenstateWavefunction w s (fun i ↦ (g i : EuclideanSpace ℝ (Fin 3) → ℂ)) n := by
  let μM := MeasureTheory.Measure.pi fun _ : Fin M ↦
    (MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin 3)))
  let Φ : ExternalHilbertM M :=
    ∑ π : Equiv.Perm (Fin M), externalTensorProd (fun ℓ ↦ g (w (π.symm ℓ)))
  have hΦ_ae : (Φ : (Fin M → EuclideanSpace ℝ (Fin 3)) → ℂ) =ᵐ[μM]
      fun p ↦ ∑ π : Equiv.Perm (Fin M), ∏ ℓ : Fin M,
        (g (w ℓ) : EuclideanSpace ℝ (Fin 3) → ℂ) (p (π ℓ)) := by
    have hsum := Lp_finset_sum_ae Finset.univ
      (fun π : Equiv.Perm (Fin M) ↦ externalTensorProd (fun ℓ ↦ g (w (π.symm ℓ))))
    have hae : ∀ π : Equiv.Perm (Fin M),
        (externalTensorProd (fun ℓ ↦ g (w (π.symm ℓ))) :
          (Fin M → EuclideanSpace ℝ (Fin 3)) → ℂ) =ᵐ[μM]
          fun p ↦ ∏ ℓ : Fin M, (g (w ℓ) : EuclideanSpace ℝ (Fin 3) → ℂ) (p (π ℓ)) := by
      intro π
      filter_upwards [externalTensorProd_ae (fun ℓ ↦ g (w (π.symm ℓ)))] with p hp
      rw [hp]
      exact (Equiv.prod_comp π (fun ℓ ↦ (g (w (π.symm ℓ)) : _ → ℂ) (p ℓ))).symm.trans (by
        refine Finset.prod_congr rfl fun ℓ _ ↦ ?_; simp)
    have hall : ∀ᵐ p ∂μM, ∀ π : Equiv.Perm (Fin M),
        (externalTensorProd (fun ℓ ↦ g (w (π.symm ℓ))) : _ → ℂ) p =
          ∏ ℓ : Fin M, (g (w ℓ) : EuclideanSpace ℝ (Fin 3) → ℂ) (p (π ℓ)) :=
      MeasureTheory.ae_all_iff.mpr hae
    filter_upwards [hsum, hall] with p hp1 hp2
    rw [hp1]
    exact Finset.sum_congr rfl fun π _ ↦ hp2 π
  have hocc : ∀ τ : Equiv.Perm (Fin M),
      multiOscBasis M K (fun ℓ ↦ s (τ.symm ℓ)) n =
        ∏ ℓ : Fin M, if s ℓ = n (τ ℓ) then (1 : ℂ) else 0 := by
    intro τ
    rw [multiOscBasis_apply]
    by_cases h : n = fun ℓ ↦ s (τ.symm ℓ)
    · simp only [h, ↓reduceIte]
      symm
      refine Finset.prod_eq_one fun ℓ _ ↦ ?_
      have hℓ : s ℓ = n (τ ℓ) := by rw [h]; simp
      simp [hℓ]
    · simp only [h, ↓reduceIte]
      have hex : ∃ ℓ, s ℓ ≠ n (τ ℓ) := by
        by_contra hall
        push Not at hall
        apply h
        ext ℓ k
        simpa using (congrFun (hall (τ.symm ℓ)) k).symm
      obtain ⟨ℓ, hℓ⟩ := hex
      exact (Finset.prod_eq_zero (Finset.mem_univ ℓ) (by simp [hℓ])).symm
  have hcoord :
      boseEigenstateL2 w s g n =
        (((M.factorial : ℂ) ^ 2)⁻¹ *
          ∑ τ : Equiv.Perm (Fin M),
            (∏ ℓ : Fin M, if s ℓ = n (τ ℓ) then (1 : ℂ) else 0)) • Φ := by
    rw [boseEigenstateL2_def]
    simp only [lp.coeFn_smul, Pi.smul_apply, lp_sum_apply, vortexTensorState_apply, Φ]
    simp_rw [hocc]
    rw [Finset.smul_sum]
    simp_rw [smul_smul]
    rw [← Finset.sum_smul, ← Finset.mul_sum]
  rw [MVortexHilbert.toWavefunction_def]
  dsimp only
  rw [hcoord]
  filter_upwards [MeasureTheory.Lp.coeFn_smul
    ((((M.factorial : ℂ) ^ 2)⁻¹ *
      ∑ τ : Equiv.Perm (Fin M),
        (∏ ℓ : Fin M, if s ℓ = n (τ ℓ) then (1 : ℂ) else 0)) : ℂ) Φ, hΦ_ae] with p hp1 hp2
  rw [hp1, Pi.smul_apply, smul_eq_mul, hp2, boseEigenstateWavefunction_def]
  ring

/-- `boseEigenstateL2 w s g` satisfies `IsBoseSymmetricL2`. -/
theorem boseEigenstateL2_isBoseSymmetricL2 {M K : ℕ}
    (w : Fin M → ℕ) (s : MultiModeOccupations M K) (g : ℕ → ExternalHilbert) :
    IsBoseSymmetricL2 (boseEigenstateL2 w s g) := by
  intro π n
  have hmp := MeasureTheory.measurePreserving_piCongrLeft
    (fun _ : Fin M ↦ (MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin 3))))
    π.symm
  have hcomp : (fun p ↦ (boseEigenstateL2 w s g).toWavefunction (n ∘ π) (p ∘ π)) =ᵐ[
      MeasureTheory.Measure.pi fun _ : Fin M ↦
        (MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin 3)))]
      fun p ↦ boseEigenstateWavefunction w s (fun i ↦ (g i : _ → ℂ)) (n ∘ π) (p ∘ π) := by
    have h := hmp.quasiMeasurePreserving.ae (boseEigenstateL2_toWavefunction_ae w s g (n ∘ π))
    filter_upwards [h] with p hp
    have hp_eq : MeasurableEquiv.piCongrLeft
        (fun _ : Fin M ↦ EuclideanSpace ℝ (Fin 3)) π.symm p = p ∘ π := by
      funext i
      simp [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply]
    simpa [hp_eq] using hp
  filter_upwards [hcomp, boseEigenstateL2_toWavefunction_ae w s g n] with p hp1 hp2
  rw [hp1, boseEigenstateWavefunction_isBoseSymmetric w s (fun i ↦ (g i : _ → ℂ)) π n p, hp2]

/-- `freeVortexHamiltonianAction` respects almost-everywhere equality on every occupation slot. -/
theorem freeVortexHamiltonianAction_ae_congr {M K : ℕ}
    (ħ m₀ t₀ : ℝ) (α₁ : Fin M → ℝ) {Ψ₁ Ψ₂ : VortexFockWavefunction M K}
    (h : ∀ n, Ψ₁ n =ᵐ[MeasureTheory.Measure.pi fun _ : Fin M ↦
        (MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin 3)))] Ψ₂ n)
    (n : MultiModeOccupations M K) :
    freeVortexHamiltonianAction ħ m₀ t₀ α₁ Ψ₁ n =ᵐ[MeasureTheory.Measure.pi fun _ : Fin M ↦
        (MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin 3)))]
      freeVortexHamiltonianAction ħ m₀ t₀ α₁ Ψ₂ n := by
  let μM := MeasureTheory.Measure.pi fun _ : Fin M ↦
    (MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin 3)))
  cases M with
  | zero =>
    filter_upwards [h n] with p hp
    simp [freeVortexHamiltonianAction, fockKineticOperator, hp]
  | succ M' =>
    have hperm : ∀ j : Fin (M' + 1),
        (fun p : Fin (M' + 1) → EuclideanSpace ℝ (Fin 3) ↦
          Ψ₁ (n ∘ insertAtLastPerm j) (p ∘ insertAtLastPerm j)) =ᵐ[μM]
        fun p ↦ Ψ₂ (n ∘ insertAtLastPerm j) (p ∘ insertAtLastPerm j) := by
      intro j
      have hmp := MeasureTheory.measurePreserving_piCongrLeft
        (fun _ : Fin (M' + 1) ↦
          (MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin 3))))
        (insertAtLastPerm j).symm
      filter_upwards [hmp.quasiMeasurePreserving.ae (h (n ∘ insertAtLastPerm j))] with p hp
      have hp_eq : MeasurableEquiv.piCongrLeft
          (fun _ : Fin (M' + 1) ↦ EuclideanSpace ℝ (Fin 3))
          (insertAtLastPerm j).symm p = p ∘ insertAtLastPerm j := by
        funext i
        simp [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply]
      simpa [hp_eq] using hp
    have hall := MeasureTheory.ae_all_iff.mpr hperm
    filter_upwards [h n, hall] with p hp hjp
    simp only [freeVortexHamiltonianAction, fockKineticOperator, fockAnnihilate,
      snoc_removeNth_eq_comp]
    rw [hp]
    congr 2
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hjp j]

/-- Any `L²(ℝ³)` function supported on a sharp momentum sphere `‖q‖² = lam²` vanishes in
`ExternalHilbert` (since spheres have Lebesgue measure `0` in `ℝ³`), showing why exact
momentum-shell eigenstates `f_i(p) δ(p² - λ_i²)` are distributional states in
`VortexFockWavefunction` rather than nonzero vectors in `ExternalHilbert`. -/
theorem sphere_supported_externalHilbert_eq_zero (lam : ℝ)
    {g : EuclideanSpace ℝ (Fin 3) → ℂ}
    (hmem : MeasureTheory.MemLp g 2 MeasureTheory.volume)
    (hsupp : ∀ q : EuclideanSpace ℝ (Fin 3), g q ≠ 0 → ‖q‖ ^ 2 = lam ^ 2) :
    hmem.toLp g = (0 : ExternalHilbert) := by
  apply MeasureTheory.Lp.ext
  have hzero : g =ᵐ[MeasureTheory.volume] 0 := by
    have hsub : {q : EuclideanSpace ℝ (Fin 3) | g q ≠ 0} ⊆ Metric.sphere 0 |lam| := by
      intro q hq
      rw [Metric.mem_sphere, dist_zero_right]
      exact ((sq_eq_sq_iff_abs_eq_abs ‖q‖ lam).mp (hsupp q hq)).symm ▸
        (abs_of_nonneg (norm_nonneg q)).symm ▸ rfl
    have hmeas0 : MeasureTheory.volume (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) |lam|) = 0 :=
      MeasureTheory.Measure.addHaar_sphere MeasureTheory.volume 0 |lam|
    exact MeasureTheory.ae_iff.mpr (MeasureTheory.measure_mono_null hsub hmeas0)
  exact (MeasureTheory.MemLp.coeFn_toLp hmem).trans
    (hzero.trans (MeasureTheory.Lp.coeFn_zero ℂ 2 MeasureTheory.volume).symm)

/-- Non-vacuity witness: for every `lam : ℝ` and `ε > 0`, there exists a unit-norm
`φ : ExternalHilbert` (`‖φ‖ = 1`) whose representative is supported in the `ε`-thickened
momentum shell `|‖q‖² - lam²| ≤ ε`. -/
theorem exists_shell_externalHilbert (lam : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ φ : ExternalHilbert, ‖φ‖ = 1 ∧
      ∀ᵐ q ∂MeasureTheory.volume,
        (φ : EuclideanSpace ℝ (Fin 3) → ℂ) q ≠ 0 → |‖q‖ ^ 2 - lam ^ 2| ≤ ε := by
  let U : Set (EuclideanSpace ℝ (Fin 3)) := {q | |‖q‖ ^ 2 - lam ^ 2| < ε}
  have hU_open : IsOpen U :=
    isOpen_lt ((continuous_norm.pow 2).sub continuous_const).abs continuous_const
  have hU_ne : U.Nonempty := by
    refine ⟨WithLp.toLp 2 ![lam, 0, 0], ?_⟩
    have hn : ‖(WithLp.toLp 2 ![lam, 0, 0] : EuclideanSpace ℝ (Fin 3))‖ ^ 2 = lam ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      simp
    simp [U, hn, hε]
  have hU_sub : U ⊆ Metric.closedBall 0 (Real.sqrt (lam ^ 2 + ε)) := by
    intro q hq
    rw [Metric.mem_closedBall, dist_zero_right]
    dsimp only [U] at hq
    rw [Set.mem_ofPred_eq] at hq
    have hq' : ‖q‖ ^ 2 ≤ lam ^ 2 + ε := by linarith [(abs_lt.mp hq).2]
    exact Real.le_sqrt_of_sq_le hq'
  have hU_pos : 0 < MeasureTheory.volume U := hU_open.measure_pos MeasureTheory.volume hU_ne
  have hU_lt : MeasureTheory.volume U < ⊤ :=
    lt_of_le_of_lt (MeasureTheory.measure_mono hU_sub)
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 3)) _).measure_lt_top
  have hvol_pos : 0 < (MeasureTheory.volume U).toReal :=
    ENNReal.toReal_pos hU_pos.ne' hU_lt.ne
  let c : ℂ := ((Real.sqrt (MeasureTheory.volume U).toReal)⁻¹ : ℝ)
  let raw : EuclideanSpace ℝ (Fin 3) → ℂ := U.indicator (fun _ ↦ c)
  have hmem : MeasureTheory.MemLp raw 2 MeasureTheory.volume := by
    refine (MeasureTheory.memLp_two_iff_integrable_sq_norm
      (MeasureTheory.AEStronglyMeasurable.indicator measurable_const.aestronglyMeasurable
        hU_open.measurableSet)).mpr ?_
    have hintU : MeasureTheory.IntegrableOn (fun _ : EuclideanSpace ℝ (Fin 3) ↦
        (MeasureTheory.volume U).toReal⁻¹) U MeasureTheory.volume :=
      MeasureTheory.integrableOn_const hU_lt.ne
    have hcongr : (fun q ↦ ‖raw q‖ ^ 2) =
        U.indicator (fun _ ↦ (MeasureTheory.volume U).toReal⁻¹) := by
      funext q
      by_cases hqU : q ∈ U
      · simp only [raw, Set.indicator_of_mem hqU, c, Complex.norm_real,
          Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), inv_pow,
          Real.sq_sqrt hvol_pos.le]
      · simp [raw, hqU]
    rw [hcongr]
    exact (MeasureTheory.integrable_indicator_iff hU_open.measurableSet).mpr hintU
  refine ⟨hmem.toLp raw, ?_, ?_⟩
  · have hnorm_sq : ‖hmem.toLp raw‖ ^ 2 = 1 := by
      have hsq : ((‖hmem.toLp raw‖ : ℂ) ^ 2) =
          @inner ℂ _ _ (hmem.toLp raw) (hmem.toLp raw) :=
        (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (hmem.toLp raw)).symm
      have hre_norm : ‖hmem.toLp raw‖ ^ 2 =
          (@inner ℂ _ _ (hmem.toLp raw) (hmem.toLp raw)).re := by
        rw [← Complex.ofReal_pow] at hsq
        exact_mod_cast congrArg Complex.re hsq
      rw [hre_norm, MeasureTheory.L2.inner_def]
      have hcoe : (fun q ↦ RCLike.re (@inner ℂ ℂ _
          ((hmem.toLp raw : _ → ℂ) q) ((hmem.toLp raw : _ → ℂ) q))) =ᵐ[MeasureTheory.volume]
          U.indicator (fun _ ↦ (MeasureTheory.volume U).toReal⁻¹) := by
        filter_upwards [MeasureTheory.MemLp.coeFn_toLp hmem] with q hq
        rw [hq]
        by_cases hqU : q ∈ U
        · simp only [raw, Set.indicator_of_mem hqU, RCLike.inner_apply, Complex.mul_conj,
            Complex.normSq_ofReal, RCLike.re_to_complex, Complex.ofReal_re, c]
          rw [← mul_inv, Real.mul_self_sqrt hvol_pos.le]
        · simp [raw, hqU]
      have hint : (∫ q, RCLike.re (@inner ℂ ℂ _
          ((hmem.toLp raw : _ → ℂ) q) ((hmem.toLp raw : _ → ℂ) q)) ∂MeasureTheory.volume) =
          ∫ q, U.indicator (fun _ ↦ (MeasureTheory.volume U).toReal⁻¹) q ∂MeasureTheory.volume :=
        MeasureTheory.integral_congr_ae hcoe
      have hre : (∫ q, @inner ℂ ℂ _ ((hmem.toLp raw : _ → ℂ) q) ((hmem.toLp raw : _ → ℂ) q)
          ∂MeasureTheory.volume).re =
          ∫ q, RCLike.re (@inner ℂ ℂ _
            ((hmem.toLp raw : _ → ℂ) q) ((hmem.toLp raw : _ → ℂ) q)) ∂MeasureTheory.volume :=
        (Complex.reCLM.integral_comp_comm
          (MeasureTheory.L2.integrable_inner (hmem.toLp raw) (hmem.toLp raw))).symm
      rw [hre, hint, MeasureTheory.integral_indicator hU_open.measurableSet,
        MeasureTheory.setIntegral_const, smul_eq_mul, MeasureTheory.measureReal_def,
        mul_inv_cancel₀ hvol_pos.ne']
    exact (sq_eq_one_iff.mp hnorm_sq).resolve_right (by linarith [norm_nonneg (hmem.toLp raw)])
  · filter_upwards [MeasureTheory.MemLp.coeFn_toLp hmem] with q hq hne
    rw [hq] at hne
    by_contra hnot
    have hqU : q ∉ U := fun h ↦ hnot (le_of_lt h)
    exact hne (by simp [raw, hqU])

/-- Weyl `ε`-shell approximate-eigenvalue theorem in `MVortexHilbert M K`: for any `ε ≥ 0`,
uniform `α₁`, and `L²(ℝ³)` single-particle states `g : ℕ → ExternalHilbert` supported a.e. in
the `ε`-thickened momentum shells `|‖q‖² - (lam i)²| ≤ ε`, the Bose-symmetrized state
`Φ = boseEigenstateL2 w s g ∈ H_M` lies in the domain of `freeVortexHamiltonianAction` and
satisfies `‖HΦ - E • Φ‖_{H_M} ≤ |ħ² / (2 m₀)| * M * ε * ‖Φ‖_{H_M}`. -/
theorem boseEigenstateL2_approx_eigenvalue {M K : ℕ}
    {ε : ℝ} (hε : 0 ≤ ε)
    (ħ m₀ t₀ α : ℝ) (α₁ : Fin M → ℝ) (hα : ∀ ℓ : Fin M, α₁ ℓ = α)
    (lam : ℕ → ℝ) (w : Fin M → ℕ) (s : MultiModeOccupations M K)
    (g : ℕ → ExternalHilbert)
    (hg : ∀ i : ℕ, ∀ᵐ q ∂MeasureTheory.volume,
      (g i : EuclideanSpace ℝ (Fin 3) → ℂ) q ≠ 0 → |‖q‖ ^ 2 - (lam i) ^ 2| ≤ ε) :
    let Φ : MVortexHilbert M K := boseEigenstateL2 w s g
    let E : ℝ := vortexEnergySpectrum ħ m₀ t₀ α₁ lam w s
    ∃ HΦ : MVortexHilbert M K,
      (∀ n, HΦ.toWavefunction n =ᵐ[MeasureTheory.Measure.pi fun _ : Fin M ↦
          (MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin 3)))]
        freeVortexHamiltonianAction ħ m₀ t₀ α₁ Φ.toWavefunction n) ∧
      ‖HΦ - (E : ℂ) • Φ‖ ≤ |ħ ^ 2 / (2 * m₀)| * (M : ℝ) * ε * ‖Φ‖ := by
  intro Φ E
  let μM := MeasureTheory.Measure.pi fun _ : Fin M ↦
    (MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin 3)))
  let gfn : ℕ → EuclideanSpace ℝ (Fin 3) → ℂ := fun i ↦ (g i : _ → ℂ)
  let Ψ : VortexFockWavefunction M K := boseEigenstateWavefunction w s gfn
  let Rwf : VortexFockWavefunction M K := fun n p ↦
    freeVortexHamiltonianAction ħ m₀ t₀ α₁ Ψ n p - (E : ℂ) * Ψ n p
  have hae_g : ∀ (π : Equiv.Perm (Fin M)) (ℓ : Fin M), ∀ᵐ p ∂μM,
      gfn (w ℓ) (p (π ℓ)) ≠ 0 → |‖p (π ℓ)‖ ^ 2 - (lam (w ℓ)) ^ 2| ≤ ε := by
    intro π ℓ
    exact (MeasureTheory.Measure.quasiMeasurePreserving_eval
      (fun _ : Fin M ↦ (MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin 3))))
      (π ℓ)).ae (hg (w ℓ))
  have hae_all : ∀ᵐ p ∂μM, ∀ (π : Equiv.Perm (Fin M)) (ℓ : Fin M),
      gfn (w ℓ) (p (π ℓ)) ≠ 0 → |‖p (π ℓ)‖ ^ 2 - (lam (w ℓ)) ^ 2| ≤ ε :=
    MeasureTheory.ae_all_iff.mpr fun π ↦ MeasureTheory.ae_all_iff.mpr fun ℓ ↦ hae_g π ℓ
  have hbound : ∀ n : MultiModeOccupations M K, ∀ᵐ p ∂μM,
      ‖Rwf n p‖ ≤ |ħ ^ 2 / (2 * m₀)| * (M : ℝ) * ε * ‖Φ.toWavefunction n p‖ := by
    intro n
    filter_upwards [hae_all, boseEigenstateL2_toWavefunction_ae w s g n] with p hp hΦp
    have hΨ_eq : Ψ n p = Φ.toWavefunction n p := hΦp.symm
    by_cases hzero : Ψ n p = 0
    · have hR0 : Rwf n p = 0 := by
        dsimp only [Rwf]
        rw [freeVortexHamiltonianAction_def]
        dsimp only
        rw [fockKineticOperator_of_isBoseSymmetric
          (boseEigenstateWavefunction_isBoseSymmetric w s gfn) n p]
        simp [Ψ, hzero]
      rw [hR0, norm_zero]
      positivity
    · have hsp_ne : (∑ π : Equiv.Perm (Fin M), ∏ ℓ : Fin M, gfn (w ℓ) (p (π ℓ))) ≠ 0 := by
        intro h0
        apply hzero
        dsimp only [Ψ]
        rw [boseEigenstateWavefunction_def]
        simp [h0]
      have hocc_ne :
          (∑ τ : Equiv.Perm (Fin M), ∏ ℓ : Fin M, if s ℓ = n (τ ℓ) then (1 : ℂ) else 0) ≠ 0 := by
        intro h0
        apply hzero
        dsimp only [Ψ]
        rw [boseEigenstateWavefunction_def]
        simp [h0]
      obtain ⟨π, -, hπ⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsp_ne
      obtain ⟨τ, -, hτ⟩ := Finset.exists_ne_zero_of_sum_ne_zero hocc_ne
      have hocc_eq : ∀ ℓ : Fin M, s ℓ = n (τ ℓ) := by
        intro ℓ; by_contra hne
        exact hτ (Finset.prod_eq_zero (Finset.mem_univ ℓ) (by simp [hne]))
      have hosc_sum :
          (∑ ℓ : Fin M, ∑ k : Fin K, α₁ ℓ * oscModeFreq k * ((n ℓ k : ℝ) + 1 / 2)) =
            ∑ ℓ : Fin M, ∑ k : Fin K, α₁ ℓ * oscModeFreq k * ((s ℓ k : ℝ) + 1 / 2) := by
        simp_rw [hα]; rw [Finset.sum_comm]; conv_rhs => rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [(Equiv.sum_comp τ (fun ℓ ↦ α * oscModeFreq k * ((n ℓ k : ℝ) + 1 / 2))).symm]
        exact Finset.sum_congr rfl fun ℓ _ ↦ by rw [← hocc_eq ℓ]
      have hR_eq : Rwf n p =
          ((ħ ^ 2 / (2 * m₀) * (∑ ℓ : Fin M, ‖p ℓ‖ ^ 2 - ∑ ℓ : Fin M, (lam (w ℓ)) ^ 2) : ℝ) : ℂ) *
            Ψ n p := by
        dsimp only [Rwf, E]
        rw [freeVortexHamiltonianAction_def]
        dsimp only
        rw [fockKineticOperator_of_isBoseSymmetric
          (boseEigenstateWavefunction_isBoseSymmetric w s gfn) n p, vortexEnergySpectrum_def]
        simp only [oscSymmNumber_basis, lp.coeFn_smul, Pi.smul_apply, multiOscBasis_apply_self,
          smul_eq_mul, mul_one]
        have hosc_c :
            (∑ ℓ : Fin M, ∑ k : Fin K, ((α₁ ℓ * oscModeFreq k : ℝ) : ℂ) *
                ((2 : ℂ) * ((n ℓ k : ℂ) + 1 / 2))) =
              ((2 : ℂ) * ((∑ ℓ : Fin M, ∑ k : Fin K,
                α₁ ℓ * oscModeFreq k * ((s ℓ k : ℝ) + 1 / 2) : ℝ) : ℂ)) := by
          rw [← hosc_sum]; push_cast; simp only [Finset.mul_sum]
          exact Finset.sum_congr rfl fun ℓ _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
        rw [hosc_c]; push_cast; ring
      have hdiff_bound : |∑ ℓ : Fin M, ‖p ℓ‖ ^ 2 - ∑ ℓ : Fin M, (lam (w ℓ)) ^ 2| ≤ (M : ℝ) * ε := by
        rw [(Equiv.sum_comp π (fun ℓ ↦ ‖p ℓ‖ ^ 2)).symm, ← Finset.sum_sub_distrib]
        calc
          |∑ ℓ : Fin M, (‖p (π ℓ)‖ ^ 2 - (lam (w ℓ)) ^ 2)|
            ≤ ∑ ℓ : Fin M, |‖p (π ℓ)‖ ^ 2 - (lam (w ℓ)) ^ 2| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _ℓ : Fin M, ε := by
            refine Finset.sum_le_sum fun ℓ _ ↦ hp π ℓ ?_
            exact fun h0 ↦ hπ (Finset.prod_eq_zero (Finset.mem_univ ℓ) h0)
          _ = (M : ℝ) * ε := by simp [nsmul_eq_mul]
      rw [hR_eq, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, hΨ_eq]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      calc
        |ħ ^ 2 / (2 * m₀)| * |∑ ℓ : Fin M, ‖p ℓ‖ ^ 2 - ∑ ℓ : Fin M, (lam (w ℓ)) ^ 2|
          ≤ |ħ ^ 2 / (2 * m₀)| * ((M : ℝ) * ε) :=
            mul_le_mul_of_nonneg_left hdiff_bound (abs_nonneg _)
        _ = |ħ ^ 2 / (2 * m₀)| * (M : ℝ) * ε := by ring
  have hR_ae_meas : ∀ n : MultiModeOccupations M K,
      MeasureTheory.AEStronglyMeasurable (Rwf n) μM := by
    intro n
    have hPsi_meas : MeasureTheory.AEStronglyMeasurable (Ψ n) μM :=
      (MeasureTheory.Lp.aestronglyMeasurable (Φ n)).congr
        (boseEigenstateL2_toWavefunction_ae w s g n)
    have hkin_meas : MeasureTheory.AEStronglyMeasurable
        (fun p : Fin M → EuclideanSpace ℝ (Fin 3) ↦
          (((ħ ^ 2 / (2 * m₀) : ℝ) : ℂ)) * ((∑ j : Fin M, ‖p j‖ ^ 2 : ℝ) : ℂ) * Ψ n p) μM := by
      have hm_sum : Measurable (fun p : Fin M → EuclideanSpace ℝ (Fin 3) ↦
          (((ħ ^ 2 / (2 * m₀) : ℝ) : ℂ)) * ((∑ j : Fin M, ‖p j‖ ^ 2 : ℝ) : ℂ)) :=
        measurable_const.mul (Complex.measurable_ofReal.comp
          (Finset.measurable_sum Finset.univ fun j _ ↦ (continuous_norm.pow 2).measurable.comp
            (continuous_apply j).measurable))
      exact hm_sum.aestronglyMeasurable.mul hPsi_meas
    have hR_eq_fun : Rwf n = fun p ↦
        (((ħ ^ 2 / (2 * m₀) : ℝ) : ℂ)) * ((∑ j : Fin M, ‖p j‖ ^ 2 : ℝ) : ℂ) * Ψ n p +
          ((((ħ / (2 * t₀) : ℝ) : ℂ)) *
            (∑ ℓ : Fin M, ∑ k : Fin K, ((α₁ ℓ * oscModeFreq k : ℝ) : ℂ) *
              (oscSymmNumber ℓ k (multiOscBasis M K n)) n) - (E : ℂ)) * Ψ n p := by
      funext p
      dsimp only [Rwf]
      rw [freeVortexHamiltonianAction_def]
      dsimp only
      rw [fockKineticOperator_of_isBoseSymmetric
        (boseEigenstateWavefunction_isBoseSymmetric w s gfn) n p]
      ring
    rw [hR_eq_fun]
    exact hkin_meas.add (hPsi_meas.const_mul _)
  have hR_memLp : ∀ n : MultiModeOccupations M K, MeasureTheory.MemLp (Rwf n) 2 μM := by
    intro n
    have hc_nn : 0 ≤ |ħ ^ 2 / (2 * m₀)| * (M : ℝ) * ε := by positivity
    exact ((MeasureTheory.Lp.memLp (Φ n)).norm.const_mul
      (|ħ ^ 2 / (2 * m₀)| * (M : ℝ) * ε)).mono' (hR_ae_meas n) (by
        filter_upwards [hbound n] with p hp
        simpa [MVortexHilbert.toWavefunction.eq_def, norm_mul, Real.norm_eq_abs,
          abs_of_nonneg hc_nn, mul_assoc] using hp)
  have hR_norm_le : ∀ n : MultiModeOccupations M K,
      ‖(hR_memLp n).toLp (Rwf n)‖ ≤ |ħ ^ 2 / (2 * m₀)| * (M : ℝ) * ε * ‖Φ n‖ := by
    intro n
    have hle := MeasureTheory.eLpNorm_le_mul_eLpNorm_of_ae_le_mul (hR_ae_meas n)
      (c := |ħ ^ 2 / (2 * m₀)| * (M : ℝ) * ε) (hbound n) 2
    rw [MeasureTheory.Lp.norm_def, MeasureTheory.Lp.norm_def,
      MeasureTheory.eLpNorm_congr_ae (MeasureTheory.MemLp.coeFn_toLp (hR_memLp n))]
    have hfin : MeasureTheory.eLpNorm (Φ.toWavefunction n) 2 μM ≠ ⊤ :=
      (MeasureTheory.Lp.memLp (Φ n)).eLpNorm_ne_top
    have hc_nn : 0 ≤ |ħ ^ 2 / (2 * m₀)| * (M : ℝ) * ε := by positivity
    calc
      (MeasureTheory.eLpNorm (Rwf n) 2 μM).toReal
        ≤ (ENNReal.ofReal (|ħ ^ 2 / (2 * m₀)| * (M : ℝ) * ε) *
            MeasureTheory.eLpNorm (Φ.toWavefunction n) 2 μM).toReal :=
          ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin) hle
      _ = |ħ ^ 2 / (2 * m₀)| * (M : ℝ) * ε *
            (MeasureTheory.eLpNorm (Φ.toWavefunction n) 2 μM).toReal := by
          rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hc_nn]
  let c : ℝ := |ħ ^ 2 / (2 * m₀)| * (M : ℝ) * ε
  have hc_nn : 0 ≤ c := by positivity
  let R_L2 : MVortexHilbert M K :=
    ⟨fun n ↦ (hR_memLp n).toLp (Rwf n), by
      change Memℓp (fun n ↦ (hR_memLp n).toLp (Rwf n)) 2
      rw [memℓp_gen_iff (by norm_num)]
      have hs : Summable fun n : MultiModeOccupations M K ↦ c ^ (2 : ℝ) * ‖Φ n‖ ^ (2 : ℝ) :=
        ((lp.memℓp Φ).summable (by norm_num)).mul_left (c ^ (2 : ℝ))
      refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_) hs
      have hn := hR_norm_le n
      simp only [ENNReal.toReal_ofNat]
      calc
        ‖(hR_memLp n).toLp (Rwf n)‖ ^ (2 : ℝ)
          ≤ (c * ‖Φ n‖) ^ (2 : ℝ) := Real.rpow_le_rpow (norm_nonneg _) hn (by norm_num)
        _ = c ^ (2 : ℝ) * ‖Φ n‖ ^ (2 : ℝ) := Real.mul_rpow hc_nn (norm_nonneg _)⟩
  refine ⟨R_L2 + (E : ℂ) • Φ, ?_, ?_⟩
  · intro n
    have hae_act := freeVortexHamiltonianAction_ae_congr ħ m₀ t₀ α₁
      (boseEigenstateL2_toWavefunction_ae w s g) n
    rw [MVortexHilbert.toWavefunction_def]
    dsimp only
    rw [lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply]
    filter_upwards [MeasureTheory.Lp.coeFn_add (R_L2 n) ((E : ℂ) • Φ n),
      MeasureTheory.Lp.coeFn_smul (E : ℂ) (Φ n),
      MeasureTheory.MemLp.coeFn_toLp (hR_memLp n),
      boseEigenstateL2_toWavefunction_ae w s g n, hae_act] with p h1 h2 h3 h4 h5
    rw [h1, Pi.add_apply, h2, Pi.smul_apply, smul_eq_mul, h3]
    change Rwf n p + (E : ℂ) * Φ.toWavefunction n p =
      freeVortexHamiltonianAction ħ m₀ t₀ α₁ Φ.toWavefunction n p
    rw [h4, h5]
    dsimp only [Rwf]
    exact sub_add_cancel _ _
  · rw [add_sub_cancel_right]
    have hsq : ‖R_L2‖ ^ (2 : ENNReal).toReal ≤ (c * ‖Φ‖) ^ (2 : ENNReal).toReal := by
      rw [Real.mul_rpow hc_nn (norm_nonneg _),
        lp.norm_rpow_eq_tsum (f := R_L2) (by norm_num),
        lp.norm_rpow_eq_tsum (f := Φ) (by norm_num),
        ← tsum_mul_left]
      simp only [ENNReal.toReal_ofNat]
      refine Summable.tsum_le_tsum (fun n ↦ ?_) ((lp.memℓp R_L2).summable (by norm_num))
        (((lp.memℓp Φ).summable (by norm_num)).mul_left (c ^ (2 : ℝ)))
      have hn := hR_norm_le n
      calc
        ‖R_L2 n‖ ^ (2 : ℝ) ≤ (c * ‖Φ n‖) ^ (2 : ℝ) :=
          Real.rpow_le_rpow (norm_nonneg _) hn (by norm_num)
        _ = c ^ (2 : ℝ) * ‖Φ n‖ ^ (2 : ℝ) := Real.mul_rpow hc_nn (norm_nonneg _)
    simp only [ENNReal.toReal_ofNat] at hsq
    exact (Real.rpow_le_rpow_iff (norm_nonneg _) (mul_nonneg hc_nn (norm_nonneg _))
      (by norm_num)).mp hsq

/-- For identical single-particle states `φ` and identical mode occupations `n₀`, the
Bose-symmetrized product state `boseEigenstateL2` has norm `‖φ‖ ^ M`. -/
theorem norm_boseEigenstateL2_const {M K : ℕ} (i₀ : ℕ) (n₀ : ModeOccupations K)
    (φ : ExternalHilbert) :
    ‖boseEigenstateL2 (fun _ : Fin M ↦ i₀) (fun _ : Fin M ↦ n₀) (fun _ ↦ φ)‖ =
      ‖φ‖ ^ M := by
  let Φ₀ : ExternalHilbertM M := externalTensorProd (fun _ : Fin M ↦ φ)
  let ψ₀ : MultiOscillatorHilbert M K := multiOscBasis M K (fun _ : Fin M ↦ n₀)
  have hvortex_smul : ∀ (c : ℂ) (Φ : ExternalHilbertM M) (ψ : MultiOscillatorHilbert M K),
      vortexTensorState (c • Φ) ψ = c • vortexTensorState Φ ψ := by
    intro c Φ ψ
    ext n
    simp [vortexTensorState_apply, smul_smul, mul_comm]
  have hsum_pi :
      (∑ π : Equiv.Perm (Fin M),
        externalTensorProd (fun ℓ ↦ (fun _ : ℕ ↦ φ) ((fun _ : Fin M ↦ i₀) (π.symm ℓ)))) =
        (M.factorial : ℂ) • Φ₀ := by
    simp only [Φ₀, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
    exact (Nat.cast_smul_eq_nsmul ℂ M.factorial Φ₀).symm
  have hfac : (M.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero M)
  have hstate :
      boseEigenstateL2 (fun _ : Fin M ↦ i₀) (fun _ : Fin M ↦ n₀) (fun _ ↦ φ) =
        vortexTensorState Φ₀ ψ₀ := by
    rw [boseEigenstateL2_def, hsum_pi]
    have hsum_tau :
        (∑ τ : Equiv.Perm (Fin M),
          vortexTensorState ((M.factorial : ℂ) • Φ₀)
            (multiOscBasis M K (fun ℓ ↦ (fun _ : Fin M ↦ n₀) (τ.symm ℓ)))) =
          ((M.factorial : ℂ) ^ 2) • vortexTensorState Φ₀ ψ₀ := by
      simp only [ψ₀, hvortex_smul, Finset.sum_const, Finset.card_univ, Fintype.card_perm,
        Fintype.card_fin]
      rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul, sq]
    rw [hsum_tau, smul_smul, inv_mul_cancel₀ (pow_ne_zero 2 hfac), one_smul]
  have hψ₀ : ‖ψ₀‖ = 1 := norm_multiOscBasis M K (fun _ : Fin M ↦ n₀)
  rw [hstate, norm_vortexTensorState, hψ₀, mul_one, norm_externalTensorProd]
  simp

/-- Joint non-vacuity witness for `boseEigenstateL2_approx_eigenvalue`: for every `M, K : ℕ`,
`ε > 0`, uniform `α₁`, and shell parameter `lam`, there exists a unit-norm (`‖Φ‖ = 1`),
Bose-symmetric (`IsBoseSymmetricL2 Φ`) state `Φ ∈ MVortexHilbert M K` satisfying the Weyl
`ε`-shell approximate-eigenvalue bound. -/
theorem exists_boseEigenstateL2_approx_eigenstate (M K : ℕ) {ε : ℝ} (hε : 0 < ε)
    (ħ m₀ t₀ α : ℝ) (α₁ : Fin M → ℝ) (hα : ∀ ℓ : Fin M, α₁ ℓ = α)
    (lam : ℕ → ℝ) (i₀ : ℕ) (n₀ : ModeOccupations K) :
    let w : Fin M → ℕ := fun _ ↦ i₀
    let s : MultiModeOccupations M K := fun _ ↦ n₀
    let E : ℝ := vortexEnergySpectrum ħ m₀ t₀ α₁ lam w s
    ∃ Φ HΦ : MVortexHilbert M K,
      ‖Φ‖ = 1 ∧ IsBoseSymmetricL2 Φ ∧
      (∀ n, HΦ.toWavefunction n =ᵐ[MeasureTheory.Measure.pi fun _ : Fin M ↦
          (MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin 3)))]
        freeVortexHamiltonianAction ħ m₀ t₀ α₁ Φ.toWavefunction n) ∧
      ‖HΦ - (E : ℂ) • Φ‖ ≤ |ħ ^ 2 / (2 * m₀)| * (M : ℝ) * ε := by
  intro w s E
  obtain ⟨φ, hφ_norm, hφ_supp⟩ := exists_shell_externalHilbert (lam i₀) hε
  let g : ℕ → ExternalHilbert := fun i ↦ if i = i₀ then φ else 0
  let Φ : MVortexHilbert M K := boseEigenstateL2 w s g
  have hΦ_eq : Φ = boseEigenstateL2 w s (fun _ ↦ φ) := by
    dsimp only [Φ]
    rw [boseEigenstateL2_def, boseEigenstateL2_def]
    congr 2
    ext τ : 1
    congr 1
    refine Finset.sum_congr rfl fun π _ ↦ ?_
    congr 1
    funext ℓ
    simp [g, w]
  have hΦ_norm : ‖Φ‖ = 1 := by
    rw [hΦ_eq]
    dsimp only [w, s]
    rw [norm_boseEigenstateL2_const, hφ_norm, one_pow]
  have hg : ∀ i : ℕ, ∀ᵐ q ∂MeasureTheory.volume,
      (g i : EuclideanSpace ℝ (Fin 3) → ℂ) q ≠ 0 → |‖q‖ ^ 2 - (lam i) ^ 2| ≤ ε := by
    intro i
    by_cases hi : i = i₀
    · subst hi
      filter_upwards [hφ_supp] with q hq hne
      apply hq
      simpa [g] using hne
    · filter_upwards [MeasureTheory.Lp.coeFn_zero ℂ 2 MeasureTheory.volume] with q hq hne
      simp only [g, hi, ↓reduceIte] at hne
      exact False.elim (hne hq)
  obtain ⟨HΦ, hHΦ_act, hHΦ_bound⟩ :=
    boseEigenstateL2_approx_eigenvalue hε.le ħ m₀ t₀ α α₁ hα lam w s g hg
  refine ⟨Φ, HΦ, hΦ_norm, boseEigenstateL2_isBoseSymmetricL2 w s g, hHΦ_act, ?_⟩
  simpa [Φ, E, hΦ_norm] using hHΦ_bound

/-! ## 4. Canonical Partition Function Factorization -/

/-- Single-filament energy contribution `E_{w(ℓ), s_ℓ}(ℓ)` for filament `ℓ`. -/
noncomputable def singleFilamentEnergy {K : ℕ}
    (ħ m₀ t₀ α lam_w : ℝ) (s_ℓ : ModeOccupations K) : ℝ :=
  (ħ ^ 2 / (2 * m₀)) * lam_w ^ 2 +
    (ħ / t₀) * ∑ k : Fin K, α * oscModeFreq k * ((s_ℓ k : ℝ) + 1 / 2)

theorem singleFilamentEnergy_def {K : ℕ}
    (ħ m₀ t₀ α lam_w : ℝ) (s_ℓ : ModeOccupations K) :
    singleFilamentEnergy ħ m₀ t₀ α lam_w s_ℓ =
      (ħ ^ 2 / (2 * m₀)) * lam_w ^ 2 +
        (ħ / t₀) * ∑ k : Fin K, α * oscModeFreq k * ((s_ℓ k : ℝ) + 1 / 2) := by
  exact singleFilamentEnergy.eq_def ħ m₀ t₀ α lam_w s_ℓ

/-- Additive decomposition of the `M`-vortex energy spectrum across individual filaments. -/
theorem vortexEnergySpectrum_eq_sum {M K : ℕ}
    (ħ m₀ t₀ : ℝ) (α₁ : Fin M → ℝ) (lam : ℕ → ℝ)
    (w : Fin M → ℕ) (s : MultiModeOccupations M K) :
    vortexEnergySpectrum ħ m₀ t₀ α₁ lam w s =
      ∑ ℓ : Fin M, singleFilamentEnergy ħ m₀ t₀ (α₁ ℓ) (lam (w ℓ)) (s ℓ) := by
  rw [vortexEnergySpectrum]
  simp only [singleFilamentEnergy, Finset.sum_add_distrib, ← Finset.mul_sum]

/-- Single-filament canonical partition sum over finite sets of spatial modes `W` and
oscillator occupation configurations `S_ℓ`, at inverse temperature `β = (k_B T)⁻¹`. -/
noncomputable def singleFilamentPartitionSum {K : ℕ}
    (β : ℝ) (W : Finset ℕ) (S_ℓ : Finset (ModeOccupations K))
    (ħ m₀ t₀ α : ℝ) (lam : ℕ → ℝ) : ℝ :=
  ∑ w_ℓ ∈ W, ∑ s_ℓ ∈ S_ℓ, Real.exp (-β * singleFilamentEnergy ħ m₀ t₀ α (lam w_ℓ) s_ℓ)

theorem singleFilamentPartitionSum_def {K : ℕ}
    (β : ℝ) (W : Finset ℕ) (S_ℓ : Finset (ModeOccupations K))
    (ħ m₀ t₀ α : ℝ) (lam : ℕ → ℝ) :
    singleFilamentPartitionSum β W S_ℓ ħ m₀ t₀ α lam =
      ∑ w_ℓ ∈ W, ∑ s_ℓ ∈ S_ℓ, Real.exp (-β * singleFilamentEnergy ħ m₀ t₀ α (lam w_ℓ) s_ℓ) := by
  exact singleFilamentPartitionSum.eq_def β W S_ℓ ħ m₀ t₀ α lam

/-- `M`-vortex canonical partition function `Z` over product spatial and oscillator state sets. -/
noncomputable def vortexPartitionFunction {M K : ℕ}
    (β : ℝ) (W : Fin M → Finset ℕ) (S : Fin M → Finset (ModeOccupations K))
    (ħ m₀ t₀ : ℝ) (α₁ : Fin M → ℝ) (lam : ℕ → ℝ) : ℝ :=
  ∑ w ∈ Fintype.piFinset W, ∑ s ∈ Fintype.piFinset S,
    Real.exp (-β * vortexEnergySpectrum ħ m₀ t₀ α₁ lam w s)

theorem vortexPartitionFunction_def {M K : ℕ}
    (β : ℝ) (W : Fin M → Finset ℕ) (S : Fin M → Finset (ModeOccupations K))
    (ħ m₀ t₀ : ℝ) (α₁ : Fin M → ℝ) (lam : ℕ → ℝ) :
    vortexPartitionFunction β W S ħ m₀ t₀ α₁ lam =
      ∑ w ∈ Fintype.piFinset W, ∑ s ∈ Fintype.piFinset S,
        Real.exp (-β * vortexEnergySpectrum ħ m₀ t₀ α₁ lam w s) := by
  exact vortexPartitionFunction.eq_def β W S ħ m₀ t₀ α₁ lam

/-- Multiplicative factorization `Z = ∏_{ℓ=1}^M Z_ℓ` of the `M`-vortex canonical partition
function into single-filament partition sums. -/
theorem vortexPartitionFunction_eq_prod {M K : ℕ}
    (β : ℝ) (W : Fin M → Finset ℕ) (S : Fin M → Finset (ModeOccupations K))
    (ħ m₀ t₀ : ℝ) (α₁ : Fin M → ℝ) (lam : ℕ → ℝ) :
    vortexPartitionFunction β W S ħ m₀ t₀ α₁ lam =
      ∏ ℓ : Fin M, singleFilamentPartitionSum β (W ℓ) (S ℓ) ħ m₀ t₀ (α₁ ℓ) lam := by
  unfold vortexPartitionFunction singleFilamentPartitionSum
  simp_rw [vortexEnergySpectrum_eq_sum]
  have hexp : ∀ (w : Fin M → ℕ) (s : MultiModeOccupations M K),
      Real.exp (-β * ∑ ℓ : Fin M, singleFilamentEnergy ħ m₀ t₀ (α₁ ℓ) (lam (w ℓ)) (s ℓ)) =
        ∏ ℓ : Fin M, Real.exp (-β * singleFilamentEnergy ħ m₀ t₀ (α₁ ℓ) (lam (w ℓ)) (s ℓ)) := by
    intro w s
    rw [Finset.mul_sum, Real.exp_sum]
  have hinner : ∀ w : Fin M → ℕ,
      (∑ s ∈ Fintype.piFinset S,
        ∏ ℓ : Fin M, Real.exp (-β * singleFilamentEnergy ħ m₀ t₀ (α₁ ℓ) (lam (w ℓ)) (s ℓ))) =
      ∏ ℓ : Fin M, ∑ s_ℓ ∈ S ℓ,
        Real.exp (-β * singleFilamentEnergy ħ m₀ t₀ (α₁ ℓ) (lam (w ℓ)) s_ℓ) := by
    intro w
    exact (Finset.prod_univ_sum S (fun ℓ s_ℓ ↦
      Real.exp (-β * singleFilamentEnergy ħ m₀ t₀ (α₁ ℓ) (lam (w ℓ)) s_ℓ))).symm
  simp_rw [hexp, hinner]
  exact (Finset.prod_univ_sum W (fun ℓ w_ℓ ↦ ∑ s_ℓ ∈ S ℓ,
    Real.exp (-β * singleFilamentEnergy ħ m₀ t₀ (α₁ ℓ) (lam w_ℓ) s_ℓ))).symm

/-- Closed-form geometric product formula for the infinite single-filament oscillator partition
sum over all occupation numbers `m ∈ ℕ` in excited modes `k : Fin K` with `0 < k.1`
(physical mode numbers `2 ≤ k.1 + 1`, avoiding the zero-frequency `k = 0` mode). -/
noncomputable def singleFilamentOscillatorPartition (K : ℕ)
    (β ħ m₀ t₀ α lam_w : ℝ) : ℝ :=
  Real.exp (-β * ((ħ ^ 2 / (2 * m₀)) * lam_w ^ 2)) *
    ∏ k ∈ Finset.univ.filter (fun k : Fin K ↦ 0 < k.1),
      Real.exp (-β * ((ħ / t₀) * α * oscModeFreq k) / 2) *
        (1 - Real.exp (-β * ((ħ / t₀) * α * oscModeFreq k)))⁻¹

theorem singleFilamentOscillatorPartition_def (K : ℕ)
    (β ħ m₀ t₀ α lam_w : ℝ) :
    singleFilamentOscillatorPartition K β ħ m₀ t₀ α lam_w =
      Real.exp (-β * ((ħ ^ 2 / (2 * m₀)) * lam_w ^ 2)) *
        ∏ k ∈ Finset.univ.filter (fun k : Fin K ↦ 0 < k.1),
          Real.exp (-β * ((ħ / t₀) * α * oscModeFreq k) / 2) *
            (1 - Real.exp (-β * ((ħ / t₀) * α * oscModeFreq k)))⁻¹ := by
  exact singleFilamentOscillatorPartition.eq_def K β ħ m₀ t₀ α lam_w

/-- Positivity of `singleFilamentOscillatorPartition` whenever every excited mode (`0 < k.1`)
has positive dimensionless Boltzmann spacing `0 < β * ((ħ / t₀) * α * oscModeFreq k)`. -/
theorem singleFilamentOscillatorPartition_pos (K : ℕ)
    {β ħ m₀ t₀ α lam_w : ℝ}
    (hpos : ∀ k : Fin K, 0 < k.1 → 0 < β * ((ħ / t₀) * α * oscModeFreq k)) :
    0 < singleFilamentOscillatorPartition K β ħ m₀ t₀ α lam_w := by
  rw [singleFilamentOscillatorPartition_def]
  refine mul_pos (Real.exp_pos _) (Finset.prod_pos fun k hk ↦ ?_)
  have hk0 : 0 < k.1 := (Finset.mem_filter.mp hk).2
  have hx : 0 < β * ((ħ / t₀) * α * oscModeFreq k) := hpos k hk0
  have hlt1 : Real.exp (-β * ((ħ / t₀) * α * oscModeFreq k)) < 1 :=
    Real.exp_lt_one_iff.mpr (by linarith)
  exact mul_pos (Real.exp_pos _) (inv_pos.mpr (sub_pos.mpr hlt1))

/-- Concrete non-vacuity check for `K = 2` (`0 < singleFilamentOscillatorPartition 2 1 1 1 1 1 1`).
-/
theorem singleFilamentOscillatorPartition_two_pos :
    0 < singleFilamentOscillatorPartition 2 1 1 1 1 1 1 := by
  refine singleFilamentOscillatorPartition_pos 2 fun k hk ↦ ?_
  have hfreq : 0 < oscModeFreq k := oscModeFreq_pos hk
  linarith

/-- Equivalence of the closed-form geometric product `singleFilamentOscillatorPartition` with
the product of infinite geometric Boltzmann series over `m : ℕ` for excited modes `0 < k.1`. -/
theorem singleFilamentOscillatorPartition_eq_prod_tsum (K : ℕ)
    {β ħ m₀ t₀ α lam_w : ℝ}
    (hpos : ∀ k : Fin K, 0 < k.1 → 0 < β * ((ħ / t₀) * α * oscModeFreq k)) :
    singleFilamentOscillatorPartition K β ħ m₀ t₀ α lam_w =
      Real.exp (-β * ((ħ ^ 2 / (2 * m₀)) * lam_w ^ 2)) *
        ∏ k ∈ Finset.univ.filter (fun k : Fin K ↦ 0 < k.1),
          ∑' m : ℕ, Real.exp (-β * ((ħ / t₀) * α * oscModeFreq k) * ((m : ℝ) + 1 / 2)) := by
  simp only [singleFilamentOscillatorPartition]
  congr 1
  refine Finset.prod_congr rfl fun k hk ↦ ?_
  have hk0 : 0 < k.1 := (Finset.mem_filter.mp hk).2
  set x : ℝ := β * ((ħ / t₀) * α * oscModeFreq k)
  have hx : 0 < x := hpos k hk0
  have hterm : ∀ m : ℕ,
      Real.exp (-β * ((ħ / t₀) * α * oscModeFreq k) * ((m : ℝ) + 1 / 2)) =
        Real.exp (-x / 2) * (Real.exp (-x)) ^ m := by
    intro m
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    congr 1
    dsimp only [x]
    ring
  have hlt1 : Real.exp (-x) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  simp_rw [hterm]
  rw [tsum_mul_left, tsum_geometric_of_lt_one (Real.exp_nonneg _) hlt1]
  dsimp only [x]
  ring_nf

end Papers.arxiv_2406_01325
