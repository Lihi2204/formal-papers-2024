module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yexin Li, Ping Jiang, Haochen Li, "A novel
   directly energy-preserving method for charged particle dynamics", arXiv:2403.17322 (v1),
   https://arxiv.org/abs/2403.17322, DOI: https://doi.org/10.1016/j.cam.2024.115869. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.TimeIntegration.DiscreteGradientOrder
public import Papers.arxiv_2403_17322.CIDGScheme

import Mathlib.Analysis.ODE.ExistUnique

/-!
# Local Well-Posedness and Second-Order Convergence of Lorentz CIDG Integrators

Set-indexed numerical flow maps (`cidgIFlow`, `cidgIIFlow`, `cidgCFlow`) for the non-canonical
Hamiltonian Lorentz force system on $\mathbb{R}^6$, unconditional single-step and multi-step
Hamiltonian energy conservation, smoothness transfer from spatial open sets $\Omega_x \subseteq
\mathbb{R}^3$ to phase space, local unique solvability and flow time-symmetry on closed balls,
first-order local truncation bounds for CIDG-I/II, second-order ($O(|h|^3)$ local, $O(h^2)$ global)
convergence for the symmetric composition method CIDG-C, and local Picard–Lindelöf trajectory
existence paired with CIDG-C convergence from arbitrary smooth initial states.

## Main declarations

- **Set-indexed flow maps & energy conservation**: `cidgIFlow`, `cidgIIFlow`, `cidgCFlow`,
  `cidgCFlow_eq_comp`, `cidgIFlow_conserves_energy`, `cidgIIFlow_conserves_energy`,
  `cidgCFlow_conserves_energy`, `cidgCFlow_iterate_conserves_energy`.
- **Spatial-to-phase-space regularity bridge**: `isOpen_preimage_phasePos`,
  `closedBall_subset_preimage_phasePos`, `contDiffOn_lorentzSkewMatrix_entry`,
  `contDiffOn_lorentzHamiltonian_of_contDiffOn`, `exists_mem_Icc_pos_ne_of_vel_ne_zero`.
- **Theorem 3.1 well-posedness, symmetry & order-2 convergence**:
  `exists_cidgFlow_closedBall_wellPosed`, `exists_cidgCFlow_local_order_two`,
  `exists_cidgCFlow_local_order_two_firstOrder`, `exists_cidgCFlow_global_order_two`,
  `exists_cidgCFlow_global_order_two_firstOrder`,
  `exists_lorentzTrajectory_and_cidgCFlow_order_two`, `uniformHarmonic_cidgCFlow_order_two`.

## Source correspondence

From `arXiv:2403.17322v1`, `DG-20240228.tex`, Section 3:
- `\eqref{eq:4s1}` ($\Phi_h$): `cidgIFlow`, `cidgIFlow_conserves_energy`.
- `\eqref{eq:4s3}` ($\Phi^*_h$): `cidgIIFlow`, `cidgIIFlow_conserves_energy`.
- `\eqref{eq:4s4}` ($\Psi_h = \Phi_{h/2} \circ \Phi^*_{h/2}$): `cidgCFlow`, `cidgCFlow_eq_comp`,
  `cidgCFlow_conserves_energy`, `cidgCFlow_iterate_conserves_energy`.
- Theorem 3.1: `exists_cidgFlow_closedBall_wellPosed`,
  `exists_cidgCFlow_local_order_two`, `exists_cidgCFlow_local_order_two_firstOrder`,
  `exists_cidgCFlow_global_order_two`, `exists_lorentzTrajectory_and_cidgCFlow_order_two`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2403_17322

open PaperLib
open Dynamics Filter NumericalAnalysis Set Topology
open scoped ContDiff Matrix NNReal Topology

/-! ### Set-indexed CIDG-I, CIDG-II, and CIDG-C numerical flow maps -/

section FlowMaps

variable (S : Set (Fin 6 → ℝ)) (B : (Fin 3 → ℝ) → Fin 3 → ℝ) (U : (Fin 3 → ℝ) → ℝ)

/-- Set-indexed forward CIDG-I flow map $\Phi_h$ on `S`, selecting the unique
`cidgIStep B U h z` solution in `S` when one exists and returning `z` otherwise. -/
noncomputable def cidgIFlow (h : ℝ) (z : Fin 6 → ℝ) : Fin 6 → ℝ :=
  cidgForwardStepOn S (lorentzSkewMatrix B) (lorentzHamiltonian U) h z

theorem cidgIFlow_def (h : ℝ) (z : Fin 6 → ℝ) :
    cidgIFlow S B U h z = cidgForwardStepOn S (lorentzSkewMatrix B) (lorentzHamiltonian U) h z := by
  rfl

/-- At step size `h = 0`, `cidgIFlow` is unconditionally the identity map. -/
@[simp, grind =] theorem cidgIFlow_zero (z : Fin 6 → ℝ) : cidgIFlow S B U 0 z = z := by
  rw [cidgIFlow_def, cidgForwardStepOn_zero]

/-- Set-indexed adjoint CIDG-II flow map $\Phi^*_h$ on `S`, selecting the unique
`cidgIIStep B U h z` solution in `S` when one exists and returning `z` otherwise. -/
noncomputable def cidgIIFlow (h : ℝ) (z : Fin 6 → ℝ) : Fin 6 → ℝ :=
  cidgAdjointStepOn S (lorentzSkewMatrix B) (lorentzHamiltonian U) h z

theorem cidgIIFlow_def (h : ℝ) (z : Fin 6 → ℝ) :
    cidgIIFlow S B U h z =
      cidgAdjointStepOn S (lorentzSkewMatrix B) (lorentzHamiltonian U) h z := by
  rfl

/-- At step size `h = 0`, `cidgIIFlow` is unconditionally the identity map. -/
@[simp, grind =] theorem cidgIIFlow_zero (z : Fin 6 → ℝ) : cidgIIFlow S B U 0 z = z := by
  rw [cidgIIFlow_def, cidgAdjointStepOn_zero]

/-- Set-indexed symmetric composite CIDG-C flow map $\Psi_h$ on `S`. -/
noncomputable def cidgCFlow (h : ℝ) (z : Fin 6 → ℝ) : Fin 6 → ℝ :=
  cidgSymmStepOn S (lorentzSkewMatrix B) (lorentzHamiltonian U) h z

theorem cidgCFlow_def (h : ℝ) (z : Fin 6 → ℝ) :
    cidgCFlow S B U h z = cidgSymmStepOn S (lorentzSkewMatrix B) (lorentzHamiltonian U) h z := by
  rfl

/-- At step size `h = 0`, `cidgCFlow` is unconditionally the identity map. -/
@[simp, grind =] theorem cidgCFlow_zero (z : Fin 6 → ℝ) : cidgCFlow S B U 0 z = z := by
  rw [cidgCFlow_def, cidgSymmStepOn_zero]

/-- Exact composition identity $\Psi_h = \Phi_{h/2} \circ \Phi^*_{h/2}$. -/
theorem cidgCFlow_eq_comp (h : ℝ) (z : Fin 6 → ℝ) :
    cidgCFlow S B U h z = cidgIFlow S B U (h / 2) (cidgIIFlow S B U (h / 2) z) := by
  rw [cidgCFlow_def, cidgIFlow_def, cidgIIFlow_def, cidgSymmStepOn_apply]

/-- A unique `cidgIStep` solution in `S` evaluates `cidgIFlow S B U h z` to `w`. -/
theorem cidgIFlow_eq_of_unique {S : Set (Fin 6 → ℝ)} {B : (Fin 3 → ℝ) → Fin 3 → ℝ}
    {U : (Fin 3 → ℝ) → ℝ} {h : ℝ} {z w : Fin 6 → ℝ} (hw : w ∈ S) (hst : cidgIStep B U h z w)
    (hu : ∀ u ∈ S, cidgIStep B U h z u → u = w) : cidgIFlow S B U h z = w :=
  cidgForwardStepOn_eq_of_unique hw (cidgIStep_def B U h z w ▸ hst) fun u huS hust ↦
    hu u huS ((cidgIStep_def B U h z u).symm ▸ hust)

/-- A unique `cidgIIStep` solution in `S` evaluates `cidgIIFlow S B U h z` to `w`. -/
theorem cidgIIFlow_eq_of_unique {S : Set (Fin 6 → ℝ)} {B : (Fin 3 → ℝ) → Fin 3 → ℝ}
    {U : (Fin 3 → ℝ) → ℝ} {h : ℝ} {z w : Fin 6 → ℝ} (hw : w ∈ S) (hst : cidgIIStep B U h z w)
    (hu : ∀ u ∈ S, cidgIIStep B U h z u → u = w) : cidgIIFlow S B U h z = w :=
  cidgAdjointStepOn_eq_of_unique hw (cidgIIStep_def B U h z w ▸ hst) fun u huS hust ↦
    hu u huS ((cidgIIStep_def B U h z u).symm ▸ hust)

/-- Unconditional single-step Hamiltonian energy conservation for `cidgIFlow`. -/
theorem cidgIFlow_conserves_energy (h : ℝ) (z : Fin 6 → ℝ) :
    lorentzHamiltonian U (cidgIFlow S B U h z) = lorentzHamiltonian U z :=
  cidgForwardStepOn_energy_eq S (lorentzHamiltonian U)
    (isSkewSymmetricOperatorField_lorentzSkewMatrix B) h z

/-- Unconditional single-step Hamiltonian energy conservation for `cidgIIFlow`. -/
theorem cidgIIFlow_conserves_energy (h : ℝ) (z : Fin 6 → ℝ) :
    lorentzHamiltonian U (cidgIIFlow S B U h z) = lorentzHamiltonian U z :=
  cidgAdjointStepOn_energy_eq S (lorentzHamiltonian U)
    (isSkewSymmetricOperatorField_lorentzSkewMatrix B) h z

/-- Unconditional single-step Hamiltonian energy conservation for `cidgCFlow`. -/
theorem cidgCFlow_conserves_energy (h : ℝ) (z : Fin 6 → ℝ) :
    lorentzHamiltonian U (cidgCFlow S B U h z) = lorentzHamiltonian U z :=
  cidgSymmStepOn_energy_eq S (lorentzHamiltonian U)
    (isSkewSymmetricOperatorField_lorentzSkewMatrix B) h z

/-- Unconditional multi-step Hamiltonian energy conservation for iterates of `cidgIFlow`. -/
theorem cidgIFlow_iterate_conserves_energy (h : ℝ) (k : ℕ) (z : Fin 6 → ℝ) :
    lorentzHamiltonian U ((cidgIFlow S B U h)^[k] z) = lorentzHamiltonian U z := by
  induction k with
  | zero => rfl
  | succ j ih => rw [Function.iterate_succ_apply', cidgIFlow_conserves_energy, ih]

/-- Unconditional multi-step Hamiltonian energy conservation for iterates of `cidgIIFlow`. -/
theorem cidgIIFlow_iterate_conserves_energy (h : ℝ) (k : ℕ) (z : Fin 6 → ℝ) :
    lorentzHamiltonian U ((cidgIIFlow S B U h)^[k] z) = lorentzHamiltonian U z := by
  induction k with
  | zero => rfl
  | succ j ih => rw [Function.iterate_succ_apply', cidgIIFlow_conserves_energy, ih]

/-- Unconditional multi-step Hamiltonian energy conservation for iterates of `cidgCFlow`. -/
theorem cidgCFlow_iterate_conserves_energy (h : ℝ) (k : ℕ) (z : Fin 6 → ℝ) :
    lorentzHamiltonian U ((cidgCFlow S B U h)^[k] z) = lorentzHamiltonian U z := by
  have hfun : cidgCFlow S B U h =
      cidgSymmStepOn S (lorentzSkewMatrix B) (lorentzHamiltonian U) h :=
    funext (cidgCFlow_def S B U h)
  rw [hfun]
  exact cidgSymmStepOn_iterate_energy_eq S (lorentzHamiltonian U)
    (isSkewSymmetricOperatorField_lorentzSkewMatrix B) h k z

end FlowMaps

/-! ### Phase-space openness, ball inclusion, and entrywise smoothness bridge -/

section SmoothnessBridge

/-- Preimage of an open spatial domain `Ωx ⊆ ℝ³` under `phasePos` is open in `ℝ⁶`. -/
theorem isOpen_preimage_phasePos {Ωx : Set (Fin 3 → ℝ)} (hΩx : IsOpen Ωx) :
    IsOpen (phasePos ⁻¹' Ωx) :=
  hΩx.preimage (contDiff_phasePos (n := 0)).continuous

/-- Any phase-space closed ball of radius `r` around `c` maps into `Ωx` under `phasePos` whenever
`Metric.closedBall (phasePos c) r ⊆ Ωx`. -/
theorem closedBall_subset_preimage_phasePos {c : Fin 6 → ℝ} {r : ℝ} {Ωx : Set (Fin 3 → ℝ)}
    (hsub : Metric.closedBall (phasePos c) r ⊆ Ωx) :
    Metric.closedBall c r ⊆ phasePos ⁻¹' Ωx := fun z hz ↦ by
  apply hsub
  rw [Metric.mem_closedBall, dist_eq_norm] at hz ⊢
  have hdiff : phasePos z - phasePos c = phasePos (z - c) := by
    ext i; simp only [Pi.sub_apply, phasePos_apply]
  rw [hdiff]
  exact (norm_phasePos_le (z - c)).trans hz

/-- Entrywise $C^k$ regularity of `lorentzSkewMatrix B` on `phasePos ⁻¹' Ωx`. -/
theorem contDiffOn_lorentzSkewMatrix_entry {k : ℕ∞ω} {B : (Fin 3 → ℝ) → Fin 3 → ℝ}
    {Ωx : Set (Fin 3 → ℝ)} (hB : ContDiffOn ℝ k B Ωx) (i j : Fin 6) :
    ContDiffOn ℝ k (fun z ↦ lorentzSkewMatrix B z i j) (phasePos ⁻¹' Ωx) := by
  have hBcoord : ∀ m : Fin 3, ContDiffOn ℝ k (fun z ↦ B (phasePos z) m) (phasePos ⁻¹' Ωx) :=
    fun m ↦ (contDiff_apply ℝ (fun _ : Fin 3 ↦ ℝ) m).comp_contDiffOn
      (hB.comp contDiff_phasePos.contDiffOn (Set.mapsTo_preimage _ _))
  fin_cases i <;> fin_cases j <;>
    first | exact contDiffOn_const | exact hBcoord _ | exact (hBcoord _).neg

/-- If `U` is $C^k$ on `Ωx`, then `lorentzHamiltonian U` is $C^k$ on `phasePos ⁻¹' Ωx`. -/
theorem contDiffOn_lorentzHamiltonian_of_contDiffOn {k : ℕ∞ω} {U : (Fin 3 → ℝ) → ℝ}
    {Ωx : Set (Fin 3 → ℝ)} (hU : ContDiffOn ℝ k U Ωx) :
    ContDiffOn ℝ k (lorentzHamiltonian U) (phasePos ⁻¹' Ωx) := by
  have hdot : ContDiff ℝ k (fun z : Fin 6 → ℝ ↦ dotProduct (phaseVel z) (phaseVel z)) := by
    simp_rw [dotProduct]
    exact ContDiff.sum fun i _ ↦
      ((contDiff_apply ℝ (fun _ : Fin 3 ↦ ℝ) i).comp contDiff_phaseVel).mul
        ((contDiff_apply ℝ (fun _ : Fin 3 ↦ ℝ) i).comp contDiff_phaseVel)
  exact (contDiff_const.mul hdot).contDiffOn.add
    (hU.comp contDiff_phasePos.contDiffOn (Set.mapsTo_preimage _ _))

/-- Any differentiable curve `x : ℝ → Fin 3 → ℝ` with `x 0 = x₀`, `HasDerivAt x v₀ 0`, and nonzero
initial velocity `v₀ ≠ 0` is non-constant on `Set.Icc 0 T` for every `T > 0`. -/
theorem exists_mem_Icc_pos_ne_of_vel_ne_zero {x : ℝ → Fin 3 → ℝ} {x₀ v₀ : Fin 3 → ℝ} {T : ℝ}
    (hT : 0 < T) (hx₀ : x 0 = x₀) (hv₀ : v₀ ≠ 0) (hderiv : HasDerivAt x v₀ 0) :
    ∃ t ∈ Set.Icc 0 T, x t ≠ x₀ := by
  by_contra hconst
  push Not at hconst
  have hd_zero : HasDerivWithinAt x 0 (Set.Icc 0 T) 0 :=
    (hasDerivWithinAt_const (0 : ℝ) (Set.Icc 0 T) x₀).congr (fun t ht ↦ hconst t ht) hx₀
  have hd_vel : HasDerivWithinAt x v₀ (Set.Icc 0 T) 0 := hderiv.hasDerivWithinAt
  exact hv₀ ((uniqueDiffOn_Icc hT 0 ⟨le_rfl, hT.le⟩).eq_deriv (Set.Icc 0 T) hd_vel hd_zero)

end SmoothnessBridge

/-! ### Local well-posedness, symmetry, and second-order convergence -/

section Convergence

/-- **Local Closed-Ball Well-Posedness, Time-Symmetry, Energy Conservation, and Stability**
for the Lorentz CIDG-I, CIDG-II, and CIDG-C numerical flows. -/
theorem exists_cidgFlow_closedBall_wellPosed {Ωx : Set (Fin 3 → ℝ)} {c : Fin 6 → ℝ} {r : ℝ}
    {B : (Fin 3 → ℝ) → Fin 3 → ℝ} {U : (Fin 3 → ℝ) → ℝ}
    (hΩx : IsOpen Ωx) (hB : ContDiffOn ℝ 2 B Ωx) (hU : ContDiffOn ℝ 3 U Ωx)
    (hr : 0 < r) (hsub : Metric.closedBall (phasePos c) r ⊆ Ωx) :
    let S := Metric.closedBall c r
    ∃ h₀ > 0, ∃ Λ ≥ 0, ∀ h : ℝ, |h| ≤ h₀ →
      (∀ z ∈ Metric.closedBall c (r / 2),
        cidgIFlow S B U h z ∈ S ∧
        cidgIStep B U h z (cidgIFlow S B U h z) ∧
        (∀ u ∈ S, cidgIStep B U h z u → u = cidgIFlow S B U h z) ∧
        cidgIIFlow S B U h z ∈ S ∧
        cidgIIStep B U h z (cidgIIFlow S B U h z) ∧
        (∀ u ∈ S, cidgIIStep B U h z u → u = cidgIIFlow S B U h z) ∧
        cidgCStep B U h z (cidgCFlow S B U h z) ∧
        cidgCFlow S B U (-h) (cidgCFlow S B U h z) = z ∧
        lorentzHamiltonian U (cidgCFlow S B U h z) = lorentzHamiltonian U z) ∧
      (∀ u ∈ Metric.closedBall c (r / 2), ∀ v ∈ Metric.closedBall c (r / 2),
        ‖cidgCFlow S B U h u - cidgCFlow S B U h v‖ ≤ (1 + |h| * Λ) * ‖u - v‖) := by
  intro S
  obtain ⟨h₀, hh₀, Λ, hΛ, _, _, _, _, hjet⟩ :=
    exists_cidgStepOn_closedBall_jet hr (isOpen_preimage_phasePos hΩx)
      (closedBall_subset_preimage_phasePos hsub) (contDiffOn_lorentzSkewMatrix_entry hB)
      (contDiffOn_lorentzHamiltonian_of_contDiffOn hU)
  refine ⟨h₀, hh₀, Λ, hΛ, fun h hh ↦ ⟨fun z hz ↦ ?_, fun u hu v hv ↦ ?_⟩⟩
  · obtain ⟨hf_mem, hf_st, hf_un, ha_mem, ha_st, ha_un, hs_st, hs_sym, _⟩ := (hjet h hh).1 z hz
    exact ⟨hf_mem, (cidgIStep_def B U h z _).symm ▸ hf_st,
      fun u huS hust ↦ hf_un u huS (cidgIStep_def B U h z u ▸ hust),
      ha_mem, (cidgIIStep_def B U h z _).symm ▸ ha_st,
      fun u huS hust ↦ ha_un u huS (cidgIIStep_def B U h z u ▸ hust),
      (cidgCStep_def B U h z _).symm ▸ hs_st, hs_sym, cidgCFlow_conserves_energy S B U h z⟩
  · exact ((hjet h hh).2 u hu v hv).2

/-- **Phase-Space Local Truncation Error Bound**: CIDG-I and CIDG-II achieve $O(h^2)$ local error
(order 1), while symmetric CIDG-C achieves $O(|h|^3)$ local error (order 2). -/
theorem exists_cidgCFlow_local_order_two {Ωx : Set (Fin 3 → ℝ)} {y : Fin 6 → ℝ} {r δ : ℝ}
    {B : (Fin 3 → ℝ) → Fin 3 → ℝ} {U : (Fin 3 → ℝ) → ℝ} {γ : ℝ → Fin 6 → ℝ}
    (hΩx : IsOpen Ωx) (hB : ContDiffOn ℝ 2 B Ωx) (hU : ContDiffOn ℝ 3 U Ωx)
    (hr : 0 < r) (hsub : Metric.closedBall (phasePos y) r ⊆ Ωx)
    (hδ : 0 < δ) (hy0 : γ 0 = y)
    (hγ : ∀ t ∈ Set.Icc (-δ) δ, phasePos (γ t) ∈ Ωx ∧
      HasDerivAt γ (noncanonicalHamiltonianVec (lorentzSkewMatrix B)
        (lorentzHamiltonian U) (γ t)) t) :
    let S := Metric.closedBall y r
    ∃ h₁ > 0, h₁ ≤ δ ∧ ∃ C₁ ≥ 0, ∃ C₂ ≥ 0, ∀ h : ℝ, |h| ≤ h₁ →
      ‖cidgIFlow S B U h y - γ h‖ ≤ C₁ * h ^ 2 ∧
      ‖cidgIIFlow S B U h y - γ h‖ ≤ C₁ * h ^ 2 ∧
      ‖cidgCFlow S B U h y - γ h‖ ≤ C₂ * |h| ^ 3 := by
  intro S
  have hy : y ∈ phasePos ⁻¹' Ωx := hsub (Metric.mem_closedBall_self hr.le)
  exact exists_cidgStepOn_local_truncation_le (isOpen_preimage_phasePos hΩx)
    (contDiffOn_lorentzSkewMatrix_entry hB) (contDiffOn_lorentzHamiltonian_of_contDiffOn hU)
    hy hr (closedBall_subset_preimage_phasePos hsub) hδ hy0 hγ

/-- **First-Order $(\mathbf{x}, \mathbf{v})$ Local Truncation Error Bound**: local order-1 bounds
for `cidgIFlow`/`cidgIIFlow` and local order-2 ($O(|h|^3)$) bound for `cidgCFlow` along solutions of
the first-order Lorentz system. -/
theorem exists_cidgCFlow_local_order_two_firstOrder {Ωx : Set (Fin 3 → ℝ)} {r δ : ℝ}
    {B : (Fin 3 → ℝ) → Fin 3 → ℝ} {U : (Fin 3 → ℝ) → ℝ} {x v : ℝ → Fin 3 → ℝ}
    (hΩx : IsOpen Ωx) (hB : ContDiffOn ℝ 2 B Ωx) (hU : ContDiffOn ℝ 3 U Ωx)
    (hr : 0 < r) (hsub : Metric.closedBall (x 0) r ⊆ Ωx) (hδ : 0 < δ)
    (hsol : ∀ t ∈ Set.Icc (-δ) δ, x t ∈ Ωx ∧ HasDerivAt x (v t) t ∧
      HasDerivAt v ((lorentzMagMatrix B (x t)).mulVec (v t) - grad U (x t)) t) :
    let z₀ := phaseEquiv (x 0, v 0)
    let S := Metric.closedBall z₀ r
    ∃ h₁ > 0, h₁ ≤ δ ∧ ∃ C₁ ≥ 0, ∃ C₂ ≥ 0, ∀ h : ℝ, |h| ≤ h₁ →
      ‖cidgIFlow S B U h z₀ - phaseEquiv (x h, v h)‖ ≤ C₁ * h ^ 2 ∧
      ‖cidgIIFlow S B U h z₀ - phaseEquiv (x h, v h)‖ ≤ C₁ * h ^ 2 ∧
      ‖cidgCFlow S B U h z₀ - phaseEquiv (x h, v h)‖ ≤ C₂ * |h| ^ 3 := by
  intro z₀ S
  have hsub' : Metric.closedBall (phasePos z₀) r ⊆ Ωx := by
    simpa only [z₀, phasePos_phaseEquiv] using hsub
  refine exists_cidgCFlow_local_order_two (γ := fun t ↦ phaseEquiv (x t, v t)) hΩx hB hU hr hsub'
    hδ rfl fun t ht ↦ ?_
  obtain ⟨hxt, hxd, hvd⟩ := hsol t ht
  have hU_diff : DifferentiableAt ℝ U (x t) :=
    (hU.contDiffAt (hΩx.mem_nhds hxt)).differentiableAt (by norm_num)
  exact ⟨by simpa only [phasePos_phaseEquiv] using hxt,
    (hasDerivAt_firstOrder_iff_hamiltonian B U hU_diff).mp ⟨hxd, hvd⟩⟩

/-- **Global Second-Order Convergence and Exact Energy Conservation for CIDG-C**: iterates of
`cidgCFlow` remain in `Metric.closedBall c (r / 2)`, converge with global error $O(h^2)$ on
$[0, T]$, and conserve `lorentzHamiltonian U` exactly. -/
theorem exists_cidgCFlow_global_order_two {Ωx : Set (Fin 3 → ℝ)} {c : Fin 6 → ℝ}
    {r r_in δ T : ℝ} {B : (Fin 3 → ℝ) → Fin 3 → ℝ} {U : (Fin 3 → ℝ) → ℝ} {γ : ℝ → Fin 6 → ℝ}
    (hΩx : IsOpen Ωx) (hsub : Metric.closedBall (phasePos c) r ⊆ Ωx)
    (hB : ContDiffOn ℝ 2 B Ωx) (hU : ContDiffOn ℝ 3 U Ωx)
    (hr_in0 : 0 ≤ r_in) (hr_in : r_in < r / 2) (hδ : 0 < δ) (hT : 0 ≤ T)
    (hγ : ∀ t ∈ Set.Icc (-δ) (T + δ), γ t ∈ Metric.closedBall c r_in ∧
      HasDerivAt γ (noncanonicalHamiltonianVec (lorentzSkewMatrix B)
        (lorentzHamiltonian U) (γ t)) t) :
    let S := Metric.closedBall c r
    ∃ h_max > 0, ∃ C_glob ≥ 0, ∀ h ∈ Set.Ioc 0 h_max, ∀ n : ℕ, (n : ℝ) * h ≤ T → ∀ k ≤ n,
      (cidgCFlow S B U h)^[k] (γ 0) ∈ Metric.closedBall c (r / 2) ∧
      ‖(cidgCFlow S B U h)^[k] (γ 0) - γ (k * h)‖ ≤ C_glob * h ^ 2 ∧
      lorentzHamiltonian U ((cidgCFlow S B U h)^[k] (γ 0)) = lorentzHamiltonian U (γ 0) := by
  intro S
  obtain ⟨h_max, hhmax, C_glob, hCglob, hconv⟩ :=
    exists_cidgSymmStepOn_global_error_le (isOpen_preimage_phasePos hΩx)
      (closedBall_subset_preimage_phasePos hsub) (contDiffOn_lorentzSkewMatrix_entry hB)
      (contDiffOn_lorentzHamiltonian_of_contDiffOn hU) hr_in0 hr_in hδ hT hγ
  have hfun : ∀ h, cidgCFlow S B U h =
      cidgSymmStepOn S (lorentzSkewMatrix B) (lorentzHamiltonian U) h :=
    fun h ↦ funext (cidgCFlow_def S B U h)
  refine ⟨h_max, hhmax, C_glob, hCglob, fun h hh n hn k hk ↦ ?_⟩
  obtain ⟨hball, herr, henergy⟩ := hconv h hh n hn k hk
  rw [hfun h]
  exact ⟨hball, herr, henergy (isSkewSymmetricOperatorField_lorentzSkewMatrix B)⟩

/-- **First-Order $(\mathbf{x}, \mathbf{v})$ Global Second-Order Convergence**: global $O(h^2)$
trajectory error and exact energy conservation for `cidgCFlow` along first-order Lorentz
trajectories confined to `Metric.closedBall c r_in`. -/
theorem exists_cidgCFlow_global_order_two_firstOrder {Ωx : Set (Fin 3 → ℝ)} {c : Fin 6 → ℝ}
    {r r_in δ T : ℝ} {B : (Fin 3 → ℝ) → Fin 3 → ℝ} {U : (Fin 3 → ℝ) → ℝ} {x v : ℝ → Fin 3 → ℝ}
    (hΩx : IsOpen Ωx) (hsub : Metric.closedBall (phasePos c) r ⊆ Ωx)
    (hB : ContDiffOn ℝ 2 B Ωx) (hU : ContDiffOn ℝ 3 U Ωx)
    (hr_in0 : 0 ≤ r_in) (hr_in : r_in < r / 2) (hδ : 0 < δ) (hT : 0 ≤ T)
    (hsol : ∀ t ∈ Set.Icc (-δ) (T + δ), phaseEquiv (x t, v t) ∈ Metric.closedBall c r_in ∧
      HasDerivAt x (v t) t ∧
      HasDerivAt v ((lorentzMagMatrix B (x t)).mulVec (v t) - grad U (x t)) t) :
    let S := Metric.closedBall c r
    let z₀ := phaseEquiv (x 0, v 0)
    ∃ h_max > 0, ∃ C_glob ≥ 0, ∀ h ∈ Set.Ioc 0 h_max, ∀ n : ℕ, (n : ℝ) * h ≤ T → ∀ k ≤ n,
      (cidgCFlow S B U h)^[k] z₀ ∈ Metric.closedBall c (r / 2) ∧
      ‖(cidgCFlow S B U h)^[k] z₀ - phaseEquiv (x (k * h), v (k * h))‖ ≤ C_glob * h ^ 2 ∧
      lorentzHamiltonian U ((cidgCFlow S B U h)^[k] z₀) = lorentzHamiltonian U z₀ := by
  intro S z₀
  refine exists_cidgCFlow_global_order_two (γ := fun t ↦ phaseEquiv (x t, v t)) hΩx hsub hB hU
    hr_in0 hr_in hδ hT fun t ht ↦ ?_
  obtain ⟨hmem, hxd, hvd⟩ := hsol t ht
  have hxt : x t ∈ Ωx := by
    have hz_mem : phaseEquiv (x t, v t) ∈ phasePos ⁻¹' Ωx :=
      closedBall_subset_preimage_phasePos hsub
        (Metric.closedBall_subset_closedBall (by linarith) hmem)
    simpa only [Set.mem_preimage, phasePos_phaseEquiv] using hz_mem
  have hU_diff : DifferentiableAt ℝ U (x t) :=
    (hU.contDiffAt (hΩx.mem_nhds hxt)).differentiableAt (by norm_num)
  exact ⟨hmem, (hasDerivAt_firstOrder_iff_hamiltonian B U hU_diff).mp ⟨hxd, hvd⟩⟩

/-- **Pointwise Local Smooth Lorentz Trajectory Existence and CIDG-C Order-2 Convergence**:
for any initial state `(x₀, v₀)` with `x₀ ∈ Ωx` under `C^2` magnetic field `B` and `C^3` scalar
potential `U` on open `Ωx`, Picard–Lindelöf yields a local Lorentz solution `(x, v)` on `[-T, T]`
around which `cidgCFlow` is locally uniquely solvable in two stages, time-symmetric,
energy-preserving, $O(|h|^3)$ locally accurate, and $O(h^2)$ globally convergent. -/
theorem exists_lorentzTrajectory_and_cidgCFlow_order_two
    {Ωx : Set (Fin 3 → ℝ)} {B : (Fin 3 → ℝ) → Fin 3 → ℝ} {U : (Fin 3 → ℝ) → ℝ}
    (hΩx : IsOpen Ωx) (hB : ContDiffOn ℝ 2 B Ωx) (hU : ContDiffOn ℝ 3 U Ωx)
    {x₀ : Fin 3 → ℝ} (hx₀ : x₀ ∈ Ωx) (v₀ : Fin 3 → ℝ) :
    let z₀ := phaseEquiv (x₀, v₀)
    ∃ r > 0, ∃ T > 0, ∃ h_max > 0, h_max ≤ T ∧ ∃ C_loc ≥ 0, ∃ C_glob ≥ 0,
      ∃ x v : ℝ → Fin 3 → ℝ,
        let S := Metric.closedBall z₀ r
        x 0 = x₀ ∧ v 0 = v₀ ∧
        Metric.closedBall x₀ r ⊆ Ωx ∧
        (∀ t ∈ Set.Icc (-T) T,
          x t ∈ Ωx ∧
          HasDerivAt x (v t) t ∧
          HasDerivAt v ((lorentzMagMatrix B (x t)).mulVec (v t) - grad U (x t)) t) ∧
        (∀ h : ℝ, |h| ≤ h_max →
          cidgCStep B U h z₀ (cidgCFlow S B U h z₀) ∧
          (∀ w' ∈ S, ∀ z' ∈ S, cidgIIStep B U (h / 2) z₀ w' → cidgIStep B U (h / 2) w' z' →
            w' = cidgIIFlow S B U (h / 2) z₀ ∧ z' = cidgCFlow S B U h z₀) ∧
          cidgCFlow S B U (-h) (cidgCFlow S B U h z₀) = z₀ ∧
          lorentzHamiltonian U (cidgCFlow S B U h z₀) = lorentzHamiltonian U z₀ ∧
          ‖cidgCFlow S B U h z₀ - phaseEquiv (x h, v h)‖ ≤ C_loc * |h| ^ 3) ∧
        (∀ h ∈ Set.Ioc 0 h_max, ∀ n : ℕ, (n : ℝ) * h ≤ T → ∀ k ≤ n,
          (cidgCFlow S B U h)^[k] z₀ ∈ Metric.closedBall z₀ (r / 2) ∧
          ‖(cidgCFlow S B U h)^[k] z₀ - phaseEquiv (x (k * h), v (k * h))‖ ≤ C_glob * h ^ 2 ∧
          lorentzHamiltonian U ((cidgCFlow S B U h)^[k] z₀) =
            (1 / 2 : ℝ) * dotProduct v₀ v₀ + U x₀) := by
  intro z₀
  obtain ⟨r₀, hr₀, hball_sub⟩ := Metric.isOpen_iff.mp hΩx x₀ hx₀
  let r := r₀ / 2
  have hr : 0 < r := half_pos hr₀
  have hr_sub : Metric.closedBall x₀ r ⊆ Ωx :=
    (Metric.closedBall_subset_ball (half_lt_self hr₀)).trans hball_sub
  have hz₀_pos : phasePos z₀ = x₀ := phasePos_phaseEquiv (x₀, v₀)
  have hsub_pos : Metric.closedBall (phasePos z₀) r ⊆ Ωx := hz₀_pos.symm ▸ hr_sub
  let Ω := phasePos ⁻¹' Ωx
  have hΩ : IsOpen Ω := isOpen_preimage_phasePos hΩx
  have hz₀_mem : z₀ ∈ Ω := by simpa only [Ω, Set.mem_preimage, hz₀_pos] using hx₀
  let f := noncanonicalHamiltonianVec (lorentzSkewMatrix B) (lorentzHamiltonian U)
  have hf_c2 : ContDiffOn ℝ 2 f Ω :=
    contDiffOn_noncanonicalHamiltonianVec hΩ (contDiffOn_lorentzSkewMatrix_entry hB)
      (contDiffOn_lorentzHamiltonian_of_contDiffOn hU)
  have hf_c1 : ContDiffAt ℝ 1 f z₀ := (hf_c2.of_le (by norm_num)).contDiffAt (hΩ.mem_nhds hz₀_mem)
  obtain ⟨ε, hε, a_pl, r_pl, L_pl, K_pl, _, hPL⟩ := IsPicardLindelof.of_contDiffAt_one hf_c1
  obtain ⟨γ, hγ0, hγ_within⟩ :=
    (hPL 0).exists_eq_forall_mem_Icc_hasDerivWithinAt (Metric.mem_closedBall_self r_pl.2)
  have hγ_open : ∀ t ∈ Set.Ioo (-ε) ε, HasDerivAt γ (f (γ t)) t := fun t ht ↦ by
    have ht' : t ∈ Set.Icc ((0 : ℝ) - ε) (0 + ε) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    exact (hγ_within t ht').hasDerivAt (Icc_mem_nhds (by linarith [ht.1]) (by linarith [ht.2]))
  have hγ_cont0 : ContinuousAt γ 0 := (hγ_open 0 ⟨by linarith, hε⟩).continuousAt
  have hball_nhds : γ ⁻¹' Metric.closedBall z₀ (r / 4) ∈ 𝓝 (0 : ℝ) :=
    hγ_cont0.preimage_mem_nhds (hγ0.symm ▸ Metric.closedBall_mem_nhds z₀ (by positivity))
  obtain ⟨δ₀, hδ₀, hδ₀_sub⟩ := Metric.mem_nhds_iff.mp hball_nhds
  let T := min (ε / 4) (δ₀ / 4)
  have hT : 0 < T := by dsimp only [T]; positivity
  have hTε : T ≤ ε / 4 := min_le_left _ _
  have hTδ : T ≤ δ₀ / 4 := min_le_right _ _
  have hγ_2T : ∀ t ∈ Set.Icc (-2 * T) (2 * T),
      γ t ∈ Metric.closedBall z₀ (r / 4) ∧ HasDerivAt γ (f (γ t)) t := fun t ht ↦ by
    have ht_δ : t ∈ Metric.ball (0 : ℝ) δ₀ := by
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_lt]
      exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
    exact ⟨hδ₀_sub ht_δ, hγ_open t ⟨by linarith [ht.1], by linarith [ht.2]⟩⟩
  let x : ℝ → Fin 3 → ℝ := fun t ↦ phasePos (γ t)
  let v : ℝ → Fin 3 → ℝ := fun t ↦ phaseVel (γ t)
  have hxv_eq : ∀ t, phaseEquiv (x t, v t) = γ t := fun t ↦ phaseEquiv_phasePos_phaseVel (γ t)
  have hx0 : x 0 = x₀ := by simp [x, hγ0, z₀]
  have hv0 : v 0 = v₀ := by simp [v, hγ0, z₀]
  have hγ_Ωx : ∀ t ∈ Set.Icc (-2 * T) (2 * T), phasePos (γ t) ∈ Ωx := fun t ht ↦
    closedBall_subset_preimage_phasePos hsub_pos
      (Metric.closedBall_subset_closedBall (by linarith) (hγ_2T t ht).1)
  let S := Metric.closedBall z₀ r
  obtain ⟨h₀, hh₀, _, _, hwp⟩ := exists_cidgFlow_closedBall_wellPosed hΩx hB hU hr hsub_pos
  obtain ⟨h₁, hh₁, hh₁T, C₁, hC₁, C_loc, hCloc, hloc⟩ :=
    exists_cidgCFlow_local_order_two hΩx hB hU hr hsub_pos hT hγ0 fun t ht ↦
      have ht2 : t ∈ Set.Icc (-2 * T) (2 * T) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
      ⟨hγ_Ωx t ht2, (hγ_2T t ht2).2⟩
  obtain ⟨h_glob, hhglob, C_glob, hCglob, hglob⟩ :=
    exists_cidgCFlow_global_order_two hΩx hsub_pos hB hU (by positivity : (0 : ℝ) ≤ r / 4)
      (by linarith : r / 4 < r / 2) hT hT.le fun t ht ↦
        hγ_2T t ⟨by linarith [ht.1], by linarith [ht.2]⟩
  let h_max := min 1 (min h₀ (min h₁ (min h_glob ((r / 4) / (C₁ + 1)))))
  have hh_max : 0 < h_max := by dsimp only [h_max]; positivity
  have hh_max_1 : h_max ≤ 1 := min_le_left _ _
  have hh_max_0 : h_max ≤ h₀ := (min_le_right _ _).trans (min_le_left _ _)
  have hh_max_1' : h_max ≤ h₁ :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hh_max_g : h_max ≤ h_glob :=
    (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hh_max_r : h_max ≤ (r / 4) / (C₁ + 1) :=
    (min_le_right _ _).trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  refine ⟨r, hr, T, hT, h_max, hh_max, hh_max_1'.trans hh₁T, C_loc, hCloc, C_glob, hCglob,
    x, v, hx0, hv0, hr_sub, ?_, ?_, ?_⟩
  · intro t ht
    have ht2 : t ∈ Set.Icc (-2 * T) (2 * T) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hxt : x t ∈ Ωx := hγ_Ωx t ht2
    have hU_diff : DifferentiableAt ℝ U (x t) :=
      (hU.contDiffAt (hΩx.mem_nhds hxt)).differentiableAt (by norm_num)
    have hham : HasDerivAt (fun s ↦ phaseEquiv (x s, v s)) (f (phaseEquiv (x t, v t))) t := by
      simpa only [hxv_eq] using (hγ_2T t ht2).2
    obtain ⟨hxd, hvd⟩ := (hasDerivAt_firstOrder_iff_hamiltonian B U hU_diff).mpr hham
    exact ⟨hxt, hxd, hvd⟩
  · intro h hh
    have hz₀_half : z₀ ∈ Metric.closedBall z₀ (r / 2) := Metric.mem_closedBall_self (by positivity)
    have hh0 : |h| ≤ h₀ := hh.trans hh_max_0
    have hh1 : |h| ≤ h₁ := hh.trans hh_max_1'
    have hτ0 : |h / 2| ≤ h₀ := by rw [abs_div, abs_two]; linarith
    have hτ1 : |h / 2| ≤ h₁ := by rw [abs_div, abs_two]; linarith
    obtain ⟨_, _, _, _, _, _, hc_st, hc_sym, hc_en⟩ := (hwp h hh0).1 z₀ hz₀_half
    have hτ_2T : h / 2 ∈ Set.Icc (-2 * T) (2 * T) := by
      have habs : |h / 2| ≤ T := hτ1.trans hh₁T
      exact ⟨by linarith [(abs_le.mp habs).1], by linarith [(abs_le.mp habs).2]⟩
    have hw_half : cidgIIFlow S B U (h / 2) z₀ ∈ Metric.closedBall z₀ (r / 2) := by
      have hd1 := (hloc (h / 2) hτ1).2.1
      have hd2 : ‖γ (h / 2) - z₀‖ ≤ r / 4 := by
        simpa only [Metric.mem_closedBall, dist_eq_norm] using (hγ_2T (h / 2) hτ_2T).1
      have hτ_le1 : |h / 2| ≤ 1 := by rw [abs_div, abs_two]; linarith [hh.trans hh_max_1]
      have hτ_ler : |h / 2| ≤ (r / 4) / (C₁ + 1) := by
        rw [abs_div, abs_two]; linarith [hh.trans hh_max_r]
      have hpos : 0 < C₁ + 1 := by positivity
      have hsq_tau : |h / 2| ^ 2 ≤ |h / 2| := by nlinarith [abs_nonneg (h / 2), hτ_le1]
      have hsq : C₁ * (h / 2) ^ 2 ≤ r / 4 := calc
        C₁ * (h / 2) ^ 2 = C₁ * |h / 2| ^ 2 := by rw [sq_abs]
        _ ≤ C₁ * |h / 2| := mul_le_mul_of_nonneg_left hsq_tau hC₁
        _ ≤ (C₁ + 1) * |h / 2| := by linarith [abs_nonneg (h / 2)]
        _ ≤ (C₁ + 1) * ((r / 4) / (C₁ + 1)) := mul_le_mul_of_nonneg_left hτ_ler hpos.le
        _ = r / 4 := by field_simp [hpos.ne']
      rw [Metric.mem_closedBall, dist_eq_norm,
        show cidgIIFlow S B U (h / 2) z₀ - z₀ =
          (cidgIIFlow S B U (h / 2) z₀ - γ (h / 2)) + (γ (h / 2) - z₀) by abel]
      exact (norm_add_le _ _).trans (by linarith)
    refine ⟨hc_st, fun w' hw' z' hz' hw_st hz_st ↦ ?_, hc_sym, hc_en, ?_⟩
    · have hw_eq : w' = cidgIIFlow S B U (h / 2) z₀ :=
        ((hwp (h / 2) hτ0).1 z₀ hz₀_half).2.2.2.2.2.1 w' hw' hw_st
      subst hw_eq
      have hz_eq : z' = cidgIFlow S B U (h / 2) (cidgIIFlow S B U (h / 2) z₀) :=
        ((hwp (h / 2) hτ0).1 _ hw_half).2.2.1 z' hz' hz_st
      exact ⟨rfl, hz_eq.trans (cidgCFlow_eq_comp S B U h z₀).symm⟩
    · simpa only [hxv_eq h] using (hloc h hh1).2.2
  · intro h hh n hn k hk
    obtain ⟨hball, herr, henergy⟩ := hglob h ⟨hh.1, hh.2.trans hh_max_g⟩ n hn k hk
    rw [hγ0] at hball herr henergy
    refine ⟨hball, by simpa only [hxv_eq] using herr, ?_⟩
    simpa only [z₀, lorentzHamiltonian_apply, phasePos_phaseEquiv, phaseVel_phaseEquiv] using
      henergy

/-- Intended-domain witness instantiating `exists_lorentzTrajectory_and_cidgCFlow_order_two` on
`(uniformMagField, harmonicPotential)` with non-equilibrium initial state `x₀ = 0`,
`v₀ = (1, 0, 0)`. -/
theorem uniformHarmonic_cidgCFlow_order_two :
    let x₀ : Fin 3 → ℝ := ![0, 0, 0]
    let v₀ : Fin 3 → ℝ := ![1, 0, 0]
    let z₀ := phaseEquiv (x₀, v₀)
    ∃ r > 0, ∃ T > 0, ∃ h_max > 0, ∃ C_loc ≥ 0, ∃ C_glob ≥ 0, ∃ x v : ℝ → Fin 3 → ℝ,
      let S := Metric.closedBall z₀ r
      x 0 = x₀ ∧ v 0 = v₀ ∧ (∃ t ∈ Set.Icc 0 T, x t ≠ x₀) ∧
      (∀ h : ℝ, |h| ≤ h_max →
        cidgCStep uniformMagField harmonicPotential h z₀
          (cidgCFlow S uniformMagField harmonicPotential h z₀) ∧
        ‖cidgCFlow S uniformMagField harmonicPotential h z₀ - phaseEquiv (x h, v h)‖ ≤
          C_loc * |h| ^ 3) ∧
      (∀ h ∈ Set.Ioc 0 h_max, ∀ n : ℕ, (n : ℝ) * h ≤ T → ∀ k ≤ n,
        ‖(cidgCFlow S uniformMagField harmonicPotential h)^[k] z₀ -
            phaseEquiv (x (k * h), v (k * h))‖ ≤ C_glob * h ^ 2 ∧
        lorentzHamiltonian harmonicPotential
            ((cidgCFlow S uniformMagField harmonicPotential h)^[k] z₀) = 1 / 2) := by
  intro x₀ v₀ z₀
  have hB : ContDiffOn ℝ 2 uniformMagField Set.univ := contDiffOn_const
  have hU : ContDiffOn ℝ 3 harmonicPotential Set.univ := by
    have hdot : ContDiff ℝ 3 (fun x : Fin 3 → ℝ ↦ dotProduct x x) := by
      simp_rw [dotProduct]
      exact ContDiff.sum fun i _ ↦
        (contDiff_apply ℝ (fun _ : Fin 3 ↦ ℝ) i).mul (contDiff_apply ℝ (fun _ : Fin 3 ↦ ℝ) i)
    exact (contDiff_const.mul hdot).contDiffOn
  obtain ⟨r, hr, T, hT, h_max, hhmax, _, C_loc, hCloc, C_glob, hCglob, x, v, hx0, hv0, _, hsol,
    hloc, hglob⟩ :=
    exists_lorentzTrajectory_and_cidgCFlow_order_two isOpen_univ hB hU (Set.mem_univ x₀) v₀
  have hv₀_ne : v₀ ≠ 0 := fun h ↦ by have h0 := congrFun h 0; norm_num [v₀] at h0
  have hd0 : HasDerivAt x v₀ 0 := hv0 ▸ (hsol 0 ⟨by linarith, hT.le⟩).2.1
  have hne := exists_mem_Icc_pos_ne_of_vel_ne_zero hT hx0 hv₀_ne hd0
  have hE0 : (1 / 2 : ℝ) * dotProduct v₀ v₀ + harmonicPotential x₀ = 1 / 2 := by
    change (1 / 2 : ℝ) * dotProduct v₀ v₀ + (1 / 2 : ℝ) * dotProduct x₀ x₀ = 1 / 2
    simp [x₀, v₀, dotProduct, Fin.sum_univ_three]
  exact ⟨r, hr, T, hT, h_max, hhmax, C_loc, hCloc, C_glob, hCglob, x, v, hx0, hv0, hne,
    fun h hh ↦ ⟨(hloc h hh).1, (hloc h hh).2.2.2.2⟩,
    fun h hh n hn k hk ↦ ⟨(hglob h hh n hn k hk).2.1, hE0 ▸ (hglob h hh n hn k hk).2.2⟩⟩

end Convergence

end Papers.arxiv_2403_17322
