module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samuel Zbarsky, "Bounds on Growth and
   Impossibility of Collapse for Point Vortex Systems", arXiv:2402.07316,
   https://arxiv.org/abs/2402.07316. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.FluidVortexInstability.KirchhoffVortex
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Core Definitions, Conditions, Conservation Laws, and Open Conjecture

Core definitions and foundational properties for the 2D point-vortex system studied in
`arXiv:2402.07316` (*Bounds on Growth and Impossibility of Collapse for Point Vortex Systems*):

* The Biot–Savart kernel `vortexKernel` (matching $K(x, y) = (x - y)^\perp / |x - y|^2 =
  i / \overline{z_1 - z_2}$), bridged directly to `TauCeti.PDE.planarBiotSavartKernel`.
* The point-vortex ODE trajectory predicate `IsPointVortexSolOn`, bridged via equivalence to
  `TauCeti.PDE.IsKirchhoffVortexTrajectoryOn` with scaled circulations $\Gamma_j = 2 \pi m_j$.
* Conserved quantities (`linearImpulse`, `centerOfMass`, `secondMoment`, `vortexEnergy`,
  `virialQuantity`) and their conservation along solutions on convex time intervals.
* Mass hypotheses: the No Translation Condition (`NoTranslationCondition`), the No Spiral
  Condition (`NoSpiralCondition`), the separated-sign Condition (`SimpleMassCondition`), and the
  magnitude-ordered alternating-sign Condition (`OrderMassCondition`).
* The open global-existence and $o(\sqrt{t})$ growth conjecture (`WeakNoSpiralGrowthConjecture`).

## Source correspondence

Compiled source `pointvorticesedited.tex` (`arXiv:2402.07316`):
* Section 1 (L118–149), equation `\eqref{complexkernel}`: `vortexKernel`, `vortexVelocity`,
  `IsPointVortexSolOn`, `linearImpulse`, `centerOfMass`, `secondMoment`, `vortexEnergy`,
  `virialQuantity`, and conservation theorems.
* Condition 1 (`\label{cond:sumnonzero}`, L166–168): `NoTranslationCondition`.
* Condition 2 (`\label{cond:nospiral}`, L170–183): `NoSpiralCondition`.
* Conjecture 4 (`\label{conj:weak}`, L201–203): `WeakNoSpiralGrowthConjecture`.
* Condition 10 (`\label{simplecondition}`, L445–447): `SimpleMassCondition`.
* Condition 14 (`\label{morecomplexcondition}`, L592–594): `OrderMassCondition`.

## Formalization Notes

None in this module.
-/

public section

noncomputable section

namespace Papers.arxiv_2402_07316

open Filter Function Real Set
open scoped InnerProductSpace Topology

/-! ### Biot–Savart Kernel, Point-Vortex Velocity, and Trajectory Predicate -/

section KernelAndODE

/-- The unnormalized planar point-vortex Biot–Savart kernel
$K(z) = \frac{i z}{|z|^2} = \frac{i}{\overline{z}}$ on $\mathbb{C}$ (with $K(0) = 0$),
equal to $2 \pi \cdot \mathrm{planarBiotSavartKernel}(z)$. -/
def vortexKernel (z : ℂ) : ℂ :=
  (2 * Real.pi) • TauCeti.PDE.planarBiotSavartKernel z

/-- Definitional unfolding of `vortexKernel`. -/
theorem vortexKernel_def (z : ℂ) :
    vortexKernel z = (2 * Real.pi) • TauCeti.PDE.planarBiotSavartKernel z := by rfl

/-- Complex-conjugate formula $K(z) = \frac{i}{\overline{z}}$ matching `\eqref{complexkernel}`. -/
theorem vortexKernel_eq_I_div_conj (z : ℂ) :
    vortexKernel z = Complex.I / star z := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp [vortexKernel_def]
  · rw [vortexKernel_def, TauCeti.PDE.planarBiotSavartKernel_eq_smul, smul_smul, Complex.real_smul]
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hzn : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)
    have hmul : (z * star z : ℂ) = (‖z‖ : ℂ) ^ 2 := by
      simpa [Complex.normSq_eq_norm_sq, Complex.ofReal_pow] using Complex.mul_conj z
    have hst : (star z : ℂ) ≠ 0 := star_ne_zero.mpr hz
    push_cast
    calc ((2 * (Real.pi : ℂ)) * (2 * (Real.pi : ℂ) * (‖z‖ : ℂ) ^ 2)⁻¹) * (Complex.I * z)
        = (Complex.I * z) / (‖z‖ : ℂ) ^ 2 := by field_simp
      _ = (Complex.I * z) / (z * star z) := by rw [hmul]
      _ = Complex.I / star z := by field_simp

/-- Real-coordinate formula $K(z) = (-z_2, z_1) / |z|^2$. -/
theorem vortexKernel_re_im (z : ℂ) :
    (vortexKernel z).re = -z.im / ‖z‖ ^ 2 ∧ (vortexKernel z).im = z.re / ‖z‖ ^ 2 := by
  have hk : vortexKernel z = ((‖z‖ ^ 2)⁻¹ : ℝ) • (Complex.I * z) := by
    rw [vortexKernel_def, TauCeti.PDE.planarBiotSavartKernel_eq_smul, smul_smul]
    rcases eq_or_ne z 0 with rfl | hz
    · simp
    · have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
      have hzn : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
      congr 1
      field_simp
  rw [hk, Complex.real_smul, div_eq_mul_inv, div_eq_mul_inv]
  simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, zero_mul, zero_sub, one_mul, add_zero, sub_zero]
  constructor <;> ring

/-- Value of `vortexKernel` at `0`. -/
@[simp, grind =]
theorem vortexKernel_zero : vortexKernel 0 = 0 := by
  simp [vortexKernel_def]

/-- Oddness $K(-z) = -K(z)$ of `vortexKernel`. -/
@[simp, grind =]
theorem vortexKernel_neg (z : ℂ) : vortexKernel (-z) = -vortexKernel z := by
  simp [vortexKernel_def]

/-- Skew-symmetry $K(z - w) = -K(w - z)$ of `vortexKernel`. -/
theorem vortexKernel_sub_comm (z w : ℂ) : vortexKernel (z - w) = -vortexKernel (w - z) := by
  rw [← neg_sub w z, vortexKernel_neg]

/-- Euclidean norm $\|K(z)\| = \|z\|^{-1}$. -/
@[simp, grind =]
theorem norm_vortexKernel (z : ℂ) : ‖vortexKernel z‖ = ‖z‖⁻¹ := by
  rw [vortexKernel_def, norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ 2 * Real.pi),
    TauCeti.PDE.norm_planarBiotSavartKernel]
  rcases eq_or_ne z 0 with rfl | hz
  · simp
  · have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    have hzn : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
    field_simp

/-- Real homogeneity of degree $-1$: $K(r z) = r^{-1} K(z)$. -/
theorem vortexKernel_smul (r : ℝ) (z : ℂ) :
    vortexKernel (r • z) = r⁻¹ • vortexKernel z := by
  rw [vortexKernel_def, vortexKernel_def, TauCeti.PDE.planarBiotSavartKernel_smul,
    smul_comm]

/-- Radial orthogonality $\langle z, K(z) \rangle_{\mathbb{R}} = 0$. -/
theorem inner_self_vortexKernel (z : ℂ) : ⟪z, vortexKernel z⟫_ℝ = 0 := by
  rw [vortexKernel_def, real_inner_smul_right, TauCeti.PDE.inner_self_planarBiotSavartKernel,
    mul_zero]

/-- Smoothness of `vortexKernel` away from `0`. -/
theorem contDiffAt_vortexKernel {k : WithTop ℕ∞} {z : ℂ} (hz : z ≠ 0) :
    ContDiffAt ℝ k vortexKernel z :=
  (TauCeti.PDE.contDiffAt_planarBiotSavartKernel hz).const_smul (2 * Real.pi)

/-- Total point-vortex velocity field at index `j`:
$V_m(x)_j = \sum_{k \neq j} m_k K(x_j - x_k)$. -/
def vortexVelocity {ι : Type*} [Fintype ι] (m : ι → ℝ) (x : ι → ℂ) (j : ι) : ℂ :=
  ∑ k, m k • vortexKernel (x j - x k)

/-- Definitional unfolding of `vortexVelocity`. -/
theorem vortexVelocity_def {ι : Type*} [Fintype ι] (m : ι → ℝ) (x : ι → ℂ) (j : ι) :
    vortexVelocity m x j = ∑ k, m k • vortexKernel (x j - x k) := by rfl

/-- Evaluation formula for `vortexVelocity`. -/
@[simp, grind =]
theorem vortexVelocity_apply {ι : Type*} [Fintype ι] (m : ι → ℝ) (x : ι → ℂ) (j : ι) :
    vortexVelocity m x j = ∑ k, m k • vortexKernel (x j - x k) := by rfl

/-- Exact bridge relating `vortexVelocity` to `TauCeti.PDE.kirchhoffVelocity` with circulations
$\Gamma_k = 2 \pi m_k$. -/
theorem vortexVelocity_eq_kirchhoffVelocity {ι : Type*} [Fintype ι]
    (m : ι → ℝ) (x : ι → ℂ) (j : ι) :
    vortexVelocity m x j = TauCeti.PDE.kirchhoffVelocity (fun k ↦ 2 * Real.pi * m k) x j := by
  simp only [vortexVelocity_def, TauCeti.PDE.kirchhoffVelocity_apply, vortexKernel_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [smul_smul, mul_comm (m k) (2 * Real.pi)]

/-- Off-diagonal sum form $V_m(x)_j = \sum_{k \neq j} m_k K(x_j - x_k)$. -/
theorem vortexVelocity_eq_sum_erase {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m : ι → ℝ) (x : ι → ℂ) (j : ι) :
    vortexVelocity m x j = ∑ k ∈ Finset.univ.erase j, m k • vortexKernel (x j - x k) := by
  rw [vortexVelocity_apply, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j)]
  simp

/-- A trajectory $x : \mathbb{R} \to \iota \to \mathbb{C}$ is a classical point-vortex ODE
solution on a time set $J \subseteq \mathbb{R}$ if for all $t \in J$, vortex positions are
pairwise distinct and $\frac{d}{dt} x_j(t) = V_m(x(t))_j$ within $J$. -/
def IsPointVortexSolOn {ι : Type*} [Fintype ι]
    (m : ι → ℝ) (J : Set ℝ) (x : ℝ → ι → ℂ) : Prop :=
  (∀ t ∈ J, Pairwise fun j k ↦ x t j ≠ x t k) ∧
    ∀ t ∈ J, ∀ j : ι, HasDerivWithinAt (fun s ↦ x s j) (vortexVelocity m (x t) j) J t

/-- Definitional equality for `IsPointVortexSolOn`. -/
theorem isPointVortexSolOn_def {ι : Type*} [Fintype ι]
    (m : ι → ℝ) (J : Set ℝ) (x : ℝ → ι → ℂ) :
    IsPointVortexSolOn m J x =
      ((∀ t ∈ J, Pairwise fun j k ↦ x t j ≠ x t k) ∧
        ∀ t ∈ J, ∀ j : ι, HasDerivWithinAt (fun s ↦ x s j) (vortexVelocity m (x t) j) J t) := by
  rfl

/-- Characterization of `IsPointVortexSolOn`. -/
@[simp, grind =]
theorem isPointVortexSolOn_iff {ι : Type*} [Fintype ι]
    {m : ι → ℝ} {J : Set ℝ} {x : ℝ → ι → ℂ} :
    IsPointVortexSolOn m J x ↔
      (∀ t ∈ J, Pairwise fun j k ↦ x t j ≠ x t k) ∧
        ∀ t ∈ J, ∀ j : ι, HasDerivWithinAt (fun s ↦ x s j) (vortexVelocity m (x t) j) J t := by
  rfl

/-- Exact equivalence between `IsPointVortexSolOn` and
`TauCeti.PDE.IsKirchhoffVortexTrajectoryOn` for circulations $\Gamma_k = 2 \pi m_k$. -/
theorem isPointVortexSolOn_iff_kirchhoff {ι : Type*} [Fintype ι]
    {m : ι → ℝ} {J : Set ℝ} {x : ℝ → ι → ℂ} :
    IsPointVortexSolOn m J x ↔
      TauCeti.PDE.IsKirchhoffVortexTrajectoryOn (fun k ↦ 2 * Real.pi * m k) J x := by
  simp only [IsPointVortexSolOn, TauCeti.PDE.isKirchhoffVortexTrajectoryOn_iff,
    vortexVelocity_eq_kirchhoffVelocity]

namespace IsPointVortexSolOn

variable {ι : Type*} [Fintype ι] {m : ι → ℝ} {J J₁ J₂ : Set ℝ} {x : ℝ → ι → ℂ}

/-- Pairwise distinctness of vortex positions at any $t \in J$. -/
theorem pairwise_ne (hx : IsPointVortexSolOn m J x) {t : ℝ} (ht : t ∈ J) :
    Pairwise fun j k ↦ x t j ≠ x t k := hx.1 t ht

/-- Pointwise derivative identity within $J$ along a solution. -/
theorem hasDerivWithinAt (hx : IsPointVortexSolOn m J x) {t : ℝ} (ht : t ∈ J) (j : ι) :
    HasDerivWithinAt (fun s ↦ x s j) (vortexVelocity m (x t) j) J t := hx.2 t ht j

/-- Pointwise interior derivative along a solution on an interval neighborhood. -/
theorem hasDerivAt (hx : IsPointVortexSolOn m J x) {t : ℝ} (ht : J ∈ 𝓝 t) (j : ι) :
    HasDerivAt (fun s ↦ x s j) (vortexVelocity m (x t) j) t :=
  (hx.hasDerivWithinAt (mem_of_mem_nhds ht) j).hasDerivAt ht

/-- Continuity of each vortex trajectory on $J$. -/
theorem continuousOn (hx : IsPointVortexSolOn m J x) (j : ι) :
    ContinuousOn (fun s ↦ x s j) J := fun _ ht ↦
  (hx.hasDerivWithinAt ht j).continuousWithinAt

/-- Continuity of the full configuration map $t \mapsto x(t)$ on $J$. -/
theorem continuousOn_pi (hx : IsPointVortexSolOn m J x) : ContinuousOn x J :=
  _root_.continuousOn_pi.mpr fun j ↦ hx.continuousOn j

/-- Restriction of a point-vortex solution to a subset $J_1 \subseteq J_2$. -/
theorem mono (hx : IsPointVortexSolOn m J₂ x) (hJ : J₁ ⊆ J₂) :
    IsPointVortexSolOn m J₁ x :=
  ⟨fun t ht ↦ hx.1 t (hJ ht), fun t ht j ↦ (hx.2 t (hJ ht) j).mono hJ⟩

/-- Time-translation invariance of point-vortex solutions. -/
theorem shift (hx : IsPointVortexSolOn m J x) (τ : ℝ) :
    IsPointVortexSolOn m ((fun t ↦ t + τ) ⁻¹' J) (fun t ↦ x (t + τ)) := by
  refine ⟨fun t ht ↦ hx.pairwise_ne ht, fun t ht j ↦ ?_⟩
  have hmaps : MapsTo (fun s ↦ s + τ) ((fun s ↦ s + τ) ⁻¹' J) J := fun _ hs ↦ hs
  have hd : HasDerivWithinAt (fun s ↦ s + τ) 1 ((fun s ↦ s + τ) ⁻¹' J) t :=
    ((hasDerivAt_id' t).add_const τ).hasDerivWithinAt
  simpa only [Function.comp_def, one_smul] using
    (hx.hasDerivWithinAt ht j).scomp t hd hmaps

/-- Time-reversal symmetry: reversing time $t \mapsto t_0 - t$ negates the masses. -/
theorem reverse (hx : IsPointVortexSolOn m J x) (t₀ : ℝ) :
    IsPointVortexSolOn (-m) ((fun t ↦ t₀ - t) ⁻¹' J) (fun t ↦ x (t₀ - t)) := by
  refine ⟨fun t ht ↦ hx.pairwise_ne ht, fun t ht j ↦ ?_⟩
  have hmaps : MapsTo (fun s ↦ t₀ - s) ((fun s ↦ t₀ - s) ⁻¹' J) J := fun _ hs ↦ hs
  have hd : HasDerivWithinAt (fun s ↦ t₀ - s) (-1) ((fun s ↦ t₀ - s) ⁻¹' J) t :=
    ((hasDerivAt_id' t).const_sub t₀).hasDerivWithinAt
  have hcomp := (hx.hasDerivWithinAt ht j).scomp t hd hmaps
  refine hcomp.congr_deriv ?_
  simp only [vortexVelocity_apply, Pi.neg_apply, neg_smul, Finset.sum_neg_distrib,
    neg_smul, one_smul]

/-- Spatial translation invariance of point-vortex solutions. -/
theorem add_const (hx : IsPointVortexSolOn m J x) (c : ℂ) :
    IsPointVortexSolOn m J (fun t j ↦ x t j + c) := by
  refine ⟨fun t ht j k hjk h ↦ hx.pairwise_ne ht hjk (add_right_cancel h), fun t ht j ↦ ?_⟩
  simpa only [vortexVelocity_apply, add_sub_add_right_eq_sub] using
    (hx.hasDerivWithinAt ht j).add_const c

/-- Parabolic space-time scaling invariance: $y_j(\tau) = \lambda x_j(\tau / \lambda^2)$. -/
theorem scale (hx : IsPointVortexSolOn m J x) {lam : ℝ} (hlam : 0 < lam) :
    IsPointVortexSolOn m ((fun τ ↦ τ / lam ^ 2) ⁻¹' J) (fun τ j ↦ lam • x (τ / lam ^ 2) j) := by
  refine ⟨fun τ hτ j k hjk h ↦ hx.pairwise_ne hτ hjk ?_, fun τ hτ j ↦ ?_⟩
  · exact smul_right_injective ℂ hlam.ne' h
  · have hmaps : MapsTo (fun s ↦ s / lam ^ 2) ((fun s ↦ s / lam ^ 2) ⁻¹' J) J := fun _ hs ↦ hs
    have hd : HasDerivWithinAt (fun s ↦ s / lam ^ 2) (1 * (lam ^ 2)⁻¹)
        ((fun s ↦ s / lam ^ 2) ⁻¹' J) τ := by
      simpa only [div_eq_mul_inv] using ((hasDerivAt_id' τ).mul_const (lam ^ 2)⁻¹).hasDerivWithinAt
    have hcomp := ((hx.hasDerivWithinAt hτ j).scomp τ hd hmaps).const_smul lam
    refine hcomp.congr_deriv ?_
    simp only [vortexVelocity_apply, Complex.real_smul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hsub : (lam : ℂ) * x (τ / lam ^ 2) j - (lam : ℂ) * x (τ / lam ^ 2) k =
        lam • (x (τ / lam ^ 2) j - x (τ / lam ^ 2) k) := by
      rw [Complex.real_smul]; ring
    rw [hsub, vortexKernel_smul]
    simp only [Complex.real_smul]
    have hne : (lam : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlam.ne'
    push_cast
    field_simp

end IsPointVortexSolOn

end KernelAndODE

/-! ### Conserved Quantities -/

section ConservedQuantities

/-- Total mass $\sum_{i \in S} m_i$ of a subset $S$. -/
def subsetMass {ι : Type*} (m : ι → ℝ) (S : Finset ι) : ℝ :=
  ∑ i ∈ S, m i

/-- Evaluation formula for `subsetMass`. -/
@[simp, grind =]
theorem subsetMass_apply {ι : Type*} (m : ι → ℝ) (S : Finset ι) :
    subsetMass m S = ∑ i ∈ S, m i := by rfl

variable {ι : Type*} [Fintype ι]

/-- Linear impulse $X(x) = \sum_i m_i x_i$. -/
def linearImpulse (m : ι → ℝ) (x : ι → ℂ) : ℂ :=
  ∑ i, m i • x i

/-- Definitional unfolding of `linearImpulse`. -/
theorem linearImpulse_def (m : ι → ℝ) (x : ι → ℂ) :
    linearImpulse m x = ∑ i, m i • x i := by rfl

/-- Evaluation formula for `linearImpulse`. -/
@[simp, grind =]
theorem linearImpulse_apply (m : ι → ℝ) (x : ι → ℂ) :
    linearImpulse m x = ∑ i, m i • x i := by rfl

/-- Center of mass $x_{\mathrm{cm}} = (\sum m_i)^{-1} \sum m_i x_i$ (totalized to $0$ when total
mass vanishes). -/
def centerOfMass (m : ι → ℝ) (x : ι → ℂ) : ℂ :=
  (∑ i, m i)⁻¹ • linearImpulse m x

/-- Definitional unfolding of `centerOfMass`. -/
theorem centerOfMass_def (m : ι → ℝ) (x : ι → ℂ) :
    centerOfMass m x = (∑ i, m i)⁻¹ • linearImpulse m x := by rfl

/-- Evaluation formula for `centerOfMass`. -/
@[simp, grind =]
theorem centerOfMass_apply (m : ι → ℝ) (x : ι → ℂ) :
    centerOfMass m x = (∑ i, m i)⁻¹ • linearImpulse m x := by rfl

/-- Second moment $I(x) = \sum_i m_i |x_i|^2$. -/
def secondMoment (m : ι → ℝ) (x : ι → ℂ) : ℝ :=
  ∑ i, m i * ‖x i‖ ^ 2

/-- Evaluation formula for `secondMoment`. -/
@[simp, grind =]
theorem secondMoment_apply (m : ι → ℝ) (x : ι → ℂ) :
    secondMoment m x = ∑ i, m i * ‖x i‖ ^ 2 := by rfl

/-- Interaction energy $\mathcal{E}(x) = \frac{1}{2} \sum_{i \neq j} m_i m_j \log |x_i - x_j|$
(using $0$ on diagonal since $\log 0 = 0$). -/
def vortexEnergy (m : ι → ℝ) (x : ι → ℂ) : ℝ :=
  (1 / 2 : ℝ) * ∑ i, ∑ j, m i * m j * Real.log ‖x i - x j‖

/-- Definitional unfolding of `vortexEnergy`. -/
theorem vortexEnergy_def (m : ι → ℝ) (x : ι → ℂ) :
    vortexEnergy m x = (1 / 2 : ℝ) * ∑ i, ∑ j, m i * m j * Real.log ‖x i - x j‖ := by rfl

/-- Evaluation formula for `vortexEnergy`. -/
@[simp, grind =]
theorem vortexEnergy_apply (m : ι → ℝ) (x : ι → ℂ) :
    vortexEnergy m x = (1 / 2 : ℝ) * ∑ i, ∑ j, m i * m j * Real.log ‖x i - x j‖ := by rfl

/-- Relative moment / virial $\tilde{I}(x) = \frac{1}{2} \sum_{i,j} m_i m_j |x_i - x_j|^2$. -/
def virialQuantity (m : ι → ℝ) (x : ι → ℂ) : ℝ :=
  (1 / 2 : ℝ) * ∑ i, ∑ j, m i * m j * ‖x i - x j‖ ^ 2

/-- Definitional unfolding of `virialQuantity`. -/
theorem virialQuantity_def (m : ι → ℝ) (x : ι → ℂ) :
    virialQuantity m x = (1 / 2 : ℝ) * ∑ i, ∑ j, m i * m j * ‖x i - x j‖ ^ 2 := by rfl

/-- Evaluation formula for `virialQuantity`. -/
@[simp, grind =]
theorem virialQuantity_apply (m : ι → ℝ) (x : ι → ℂ) :
    virialQuantity m x = (1 / 2 : ℝ) * ∑ i, ∑ j, m i * m j * ‖x i - x j‖ ^ 2 := by rfl

/-- Bridge between `linearImpulse` and `TauCeti.PDE.linearImpulse`. -/
theorem linearImpulse_eq_kirchhoff (m : ι → ℝ) (x : ι → ℂ) :
    linearImpulse m x =
      (2 * Real.pi)⁻¹ • TauCeti.PDE.linearImpulse (fun j ↦ 2 * Real.pi * m j) x := by
  simp only [linearImpulse_apply, TauCeti.PDE.linearImpulse_apply, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [smul_smul, ← mul_assoc, inv_mul_cancel₀ (by positivity : 2 * Real.pi ≠ 0), one_mul]

/-- Bridge between `secondMoment` and `TauCeti.PDE.angularImpulse`. -/
theorem secondMoment_eq_kirchhoff (m : ι → ℝ) (x : ι → ℂ) :
    secondMoment m x =
      (2 * Real.pi)⁻¹ * TauCeti.PDE.angularImpulse (fun j ↦ 2 * Real.pi * m j) x := by
  simp only [secondMoment_apply, TauCeti.PDE.angularImpulse_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hpi : 2 * Real.pi ≠ 0 := by positivity
  field_simp

/-- Bridge between `virialQuantity` and `TauCeti.PDE.vortexVirial`. -/
theorem virialQuantity_eq_kirchhoff (m : ι → ℝ) (x : ι → ℂ) :
    virialQuantity m x =
      (1 / 2 : ℝ) * ((2 * Real.pi) ^ 2)⁻¹ *
        TauCeti.PDE.vortexVirial (fun j ↦ 2 * Real.pi * m j) x := by
  simp only [virialQuantity_def, TauCeti.PDE.vortexVirial_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  have hpi : 2 * Real.pi ≠ 0 := by positivity
  field_simp

/-- Bridge between `vortexEnergy` and `TauCeti.PDE.kirchhoffHamiltonian`. -/
theorem vortexEnergy_eq_kirchhoff (m : ι → ℝ) (x : ι → ℂ) :
    vortexEnergy m x =
      -(2 * Real.pi)⁻¹ * TauCeti.PDE.kirchhoffHamiltonian (fun j ↦ 2 * Real.pi * m j) x := by
  simp only [vortexEnergy_def, TauCeti.PDE.kirchhoffHamiltonian_apply,
    TauCeti.planarNewtonianKernel_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp

/-- Algebraic identity $\tilde{I} = (\sum m_i) I - |X|^2$. -/
theorem virialQuantity_eq_totalMass_mul_secondMoment_sub (m : ι → ℝ) (x : ι → ℂ) :
    virialQuantity m x = (∑ i, m i) * secondMoment m x - ‖linearImpulse m x‖ ^ 2 := by
  have h := TauCeti.PDE.vortexVirial_eq_two_mul_totalCirculation_angularImpulse_sub
    (fun j ↦ 2 * Real.pi * m j) x
  rw [virialQuantity_eq_kirchhoff, h]
  have htot : TauCeti.PDE.totalCirculation (fun j ↦ 2 * Real.pi * m j) =
      2 * Real.pi * ∑ j, m j := by
    simp only [TauCeti.PDE.totalCirculation_apply, Finset.mul_sum]
  have hang : TauCeti.PDE.angularImpulse (fun j ↦ 2 * Real.pi * m j) x =
      2 * Real.pi * secondMoment m x := by
    rw [secondMoment_eq_kirchhoff]
    have hpi : 2 * Real.pi ≠ 0 := by positivity
    field_simp
  have hlin : ‖TauCeti.PDE.linearImpulse (fun j ↦ 2 * Real.pi * m j) x‖ =
      (2 * Real.pi) * ‖linearImpulse m x‖ := by
    rw [linearImpulse_eq_kirchhoff, norm_smul, Real.norm_of_nonneg (by positivity)]
    have hpi : 2 * Real.pi ≠ 0 := by positivity
    field_simp
  rw [htot, hang, hlin]
  have hpi : 2 * Real.pi ≠ 0 := by positivity
  field_simp

/-- Conservation of linear impulse along any point-vortex solution on a convex set. -/
theorem IsPointVortexSolOn.linearImpulse_eq {m : ι → ℝ} {J : Set ℝ} {x : ℝ → ι → ℂ}
    (hx : IsPointVortexSolOn m J x) (hJ : Convex ℝ J) {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ J) (ht₂ : t₂ ∈ J) :
    linearImpulse m (x t₁) = linearImpulse m (x t₂) := by
  rw [linearImpulse_eq_kirchhoff, linearImpulse_eq_kirchhoff]
  congr 1
  exact (isPointVortexSolOn_iff_kirchhoff.mp hx).linearImpulse_eq hJ ht₁ ht₂

/-- Conservation of center of mass along any point-vortex solution on a convex set. -/
theorem IsPointVortexSolOn.centerOfMass_eq {m : ι → ℝ} {J : Set ℝ} {x : ℝ → ι → ℂ}
    (hx : IsPointVortexSolOn m J x) (hJ : Convex ℝ J) {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ J) (ht₂ : t₂ ∈ J) :
    centerOfMass m (x t₁) = centerOfMass m (x t₂) := by
  simp only [centerOfMass_def, hx.linearImpulse_eq hJ ht₁ ht₂]

/-- Conservation of second moment along any point-vortex solution on a convex set. -/
theorem IsPointVortexSolOn.secondMoment_eq {m : ι → ℝ} {J : Set ℝ} {x : ℝ → ι → ℂ}
    (hx : IsPointVortexSolOn m J x) (hJ : Convex ℝ J) {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ J) (ht₂ : t₂ ∈ J) :
    secondMoment m (x t₁) = secondMoment m (x t₂) := by
  rw [secondMoment_eq_kirchhoff, secondMoment_eq_kirchhoff]
  congr 1
  exact (isPointVortexSolOn_iff_kirchhoff.mp hx).angularImpulse_eq hJ ht₁ ht₂

/-- Conservation of virial $\tilde{I}$ along any point-vortex solution on a convex set. -/
theorem IsPointVortexSolOn.virialQuantity_eq {m : ι → ℝ} {J : Set ℝ} {x : ℝ → ι → ℂ}
    (hx : IsPointVortexSolOn m J x) (hJ : Convex ℝ J) {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ J) (ht₂ : t₂ ∈ J) :
    virialQuantity m (x t₁) = virialQuantity m (x t₂) := by
  rw [virialQuantity_eq_kirchhoff, virialQuantity_eq_kirchhoff]
  congr 1
  exact (isPointVortexSolOn_iff_kirchhoff.mp hx).vortexVirial_eq hJ ht₁ ht₂

/-- Conservation of energy $\mathcal{E}$ along any point-vortex solution on a convex set. -/
theorem IsPointVortexSolOn.vortexEnergy_eq {m : ι → ℝ} {J : Set ℝ} {x : ℝ → ι → ℂ}
    (hx : IsPointVortexSolOn m J x) (hJ : Convex ℝ J) {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ J) (ht₂ : t₂ ∈ J) :
    vortexEnergy m (x t₁) = vortexEnergy m (x t₂) := by
  rw [vortexEnergy_eq_kirchhoff, vortexEnergy_eq_kirchhoff]
  congr 1
  exact (isPointVortexSolOn_iff_kirchhoff.mp hx).kirchhoffHamiltonian_eq hJ ht₁ ht₂

/-- Symmetrized double sum vs upper-triangular sum for symmetric pair terms. -/
theorem half_sum_offdiag_eq_ordered {n : ℕ} (f : Fin n → Fin n → ℝ)
    (hf : ∀ i j, f i j = f j i) (hdiag : ∀ i, f i i = 0) :
    (1 / 2 : ℝ) * ∑ i : Fin n, ∑ j : Fin n, f i j =
      ∑ i : Fin n, ∑ j : Fin n, if i < j then f i j else 0 := by
  have hsplit : (∑ i : Fin n, ∑ j : Fin n, f i j) =
      (∑ i : Fin n, ∑ j : Fin n, if i < j then f i j else 0) +
      (∑ i : Fin n, ∑ j : Fin n, if j < i then f i j else 0) +
      (∑ i : Fin n, f i i) := by
    have hdiag_sum : (∑ i : Fin n, f i i) =
        ∑ i : Fin n, ∑ j : Fin n, if i = j then f i j else 0 := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp
    rw [hdiag_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rcases lt_trichotomy i j with h | rfl | h
    · simp [h, h.ne, not_lt_of_gt h]
    · simp
    · simp [h, h.ne', not_lt_of_gt h]
  have hsymm : (∑ i : Fin n, ∑ j : Fin n, if j < i then f i j else 0) =
      ∑ i : Fin n, ∑ j : Fin n, if i < j then f i j else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs with h
    · rw [hf i j]
    · rfl
  have hz : ∑ i : Fin n, f i i = 0 := Finset.sum_eq_zero fun i _ ↦ hdiag i
  linarith

/-- Ordered upper-triangular formula for `vortexEnergy` on `Fin n`. -/
theorem vortexEnergy_fin_eq {n : ℕ} (m : Fin n → ℝ) (x : Fin n → ℂ) :
    vortexEnergy m x =
      ∑ i : Fin n, ∑ j : Fin n, if i < j then m i * m j * Real.log ‖x i - x j‖ else 0 := by
  rw [vortexEnergy_def]
  exact half_sum_offdiag_eq_ordered (fun i j ↦ m i * m j * Real.log ‖x i - x j‖)
    (fun i j ↦ by rw [mul_comm (m i) (m j), norm_sub_rev])
    (fun i ↦ by simp)

/-- Ordered upper-triangular formula for `virialQuantity` on `Fin n`. -/
theorem virialQuantity_fin_eq {n : ℕ} (m : Fin n → ℝ) (x : Fin n → ℂ) :
    virialQuantity m x =
      ∑ i : Fin n, ∑ j : Fin n, if i < j then m i * m j * ‖x i - x j‖ ^ 2 else 0 := by
  rw [virialQuantity_def]
  exact half_sum_offdiag_eq_ordered (fun i j ↦ m i * m j * ‖x i - x j‖ ^ 2)
    (fun i j ↦ by rw [mul_comm (m i) (m j), norm_sub_rev])
    (fun i ↦ by simp)

end ConservedQuantities

/-! ### Mass Conditions and Open Conjecture -/

section MassConditions

/-- **Condition 1 (No Translation Condition)**: no nonempty subset of indices has total mass `0`. -/
def NoTranslationCondition {ι : Type*} (m : ι → ℝ) : Prop :=
  ∀ S : Finset ι, S.Nonempty → ∑ i ∈ S, m i ≠ 0

/-- Characterization of `NoTranslationCondition`. -/
@[simp, grind =]
theorem noTranslationCondition_iff {ι : Type*} {m : ι → ℝ} :
    NoTranslationCondition m ↔ ∀ S : Finset ι, S.Nonempty → ∑ i ∈ S, m i ≠ 0 := by rfl

/-- Under `NoTranslationCondition`, every individual vortex mass is nonzero. -/
theorem NoTranslationCondition.ne_zero {ι : Type*} {m : ι → ℝ} (hm : NoTranslationCondition m)
    (i : ι) : m i ≠ 0 := by
  simpa using hm {i} (Finset.singleton_nonempty i)

/-- **Condition 2 (No Spiral Condition)**: for any collection of $k \ge 2$ nonempty pairwise
disjoint subsets $S_1, \dots, S_k$, $\sum_{1 \le i < j \le k} \Omega_i \Omega_j \ne 0$ where
$\Omega_i = \sum_{\ell \in S_i} m_\ell$. -/
def NoSpiralCondition {ι : Type*} (m : ι → ℝ) : Prop :=
  ∀ (k : ℕ) (S : Fin k → Finset ι), 2 ≤ k →
    (∀ i, (S i).Nonempty) → Pairwise (fun i j ↦ Disjoint (S i) (S j)) →
    (∑ i : Fin k, ∑ j : Fin k, if i < j then subsetMass m (S i) * subsetMass m (S j) else 0) ≠ 0

/-- Characterization of `NoSpiralCondition`. -/
@[simp, grind =]
theorem noSpiralCondition_iff {ι : Type*} {m : ι → ℝ} :
    NoSpiralCondition m ↔
      ∀ (k : ℕ) (S : Fin k → Finset ι), 2 ≤ k →
        (∀ i, (S i).Nonempty) → Pairwise (fun i j ↦ Disjoint (S i) (S j)) →
        (∑ i : Fin k, ∑ j : Fin k,
          if i < j then subsetMass m (S i) * subsetMass m (S j) else 0) ≠ 0 := by
  rfl

/-- **Condition 10 (Separated-Sign Mass Condition)**: for some $0 \le h \le n$, the first $h$
masses are negative, the remaining $n - h$ masses are positive, and every positive mass exceeds
$\kappa |m_i|$ for every negative mass $m_i$. -/
def SimpleMassCondition {n : ℕ} (κ : ℝ) (h : ℕ) (m : Fin n → ℝ) : Prop :=
  h ≤ n ∧ (∀ i : Fin n, i.val < h → m i < 0) ∧ (∀ j : Fin n, h ≤ j.val → 0 < m j) ∧
    ∀ i j : Fin n, i.val < h → h ≤ j.val → κ * |m i| < m j

/-- Characterization of `SimpleMassCondition`. -/
@[simp, grind =]
theorem simpleMassCondition_iff {n : ℕ} {κ : ℝ} {h : ℕ} {m : Fin n → ℝ} :
    SimpleMassCondition κ h m ↔
      h ≤ n ∧ (∀ i : Fin n, i.val < h → m i < 0) ∧ (∀ j : Fin n, h ≤ j.val → 0 < m j) ∧
        ∀ i j : Fin n, i.val < h → h ≤ j.val → κ * |m i| < m j := by rfl

/-- **Condition 14 (Magnitude-Ordered Mass Condition)**: ordering indices by nondecreasing
$|m_i|$, whenever consecutive masses have opposite signs, $\kappa |m_i| < |m_{i+1}|$. -/
def OrderMassCondition {n : ℕ} (κ : ℝ) (m : Fin n → ℝ) : Prop :=
  (∀ i : Fin n, m i ≠ 0) ∧
    ∃ σ : Fin n ≃ Fin n,
      Monotone (fun i ↦ |m (σ i)|) ∧
      ∀ (i : ℕ) (hi : i + 1 < n),
        m (σ ⟨i, by omega⟩) * m (σ ⟨i + 1, hi⟩) < 0 →
        κ * |m (σ ⟨i, by omega⟩)| < |m (σ ⟨i + 1, hi⟩)|

/-- Characterization of `OrderMassCondition`. -/
@[simp, grind =]
theorem orderMassCondition_iff {n : ℕ} {κ : ℝ} {m : Fin n → ℝ} :
    OrderMassCondition κ m ↔
      (∀ i : Fin n, m i ≠ 0) ∧
      ∃ σ : Fin n ≃ Fin n,
        Monotone (fun i ↦ |m (σ i)|) ∧
        ∀ (i : ℕ) (hi : i + 1 < n),
          m (σ ⟨i, by omega⟩) * m (σ ⟨i + 1, hi⟩) < 0 →
          κ * |m (σ ⟨i, by omega⟩)| < |m (σ ⟨i + 1, hi⟩)| := by
  rfl

/-- **Conjecture 4**: if the masses satisfy the No Translation and No Spiral Conditions, then
every collision-free initial configuration admits a global forward solution on $[0, \infty)$ whose
vortex positions grow strictly slower than $\sqrt{t}$, i.e. $|x_i(t)| / \sqrt{t} \to 0$ as
$t \to +\infty$. -/
def WeakNoSpiralGrowthConjecture : Prop :=
  ∀ {n : ℕ} (m : Fin n → ℝ),
    NoTranslationCondition m → NoSpiralCondition m →
    ∀ (x₀ : Fin n → ℂ), (Pairwise fun i j ↦ x₀ i ≠ x₀ j) →
      ∃ x : ℝ → Fin n → ℂ,
        x 0 = x₀ ∧ IsPointVortexSolOn m (Ici 0) x ∧
        ∀ i : Fin n, Tendsto (fun t ↦ ‖x t i‖ / Real.sqrt t) atTop (𝓝 0)

/-- Characterization of `WeakNoSpiralGrowthConjecture`. -/
@[simp, grind =]
theorem weakNoSpiralGrowthConjecture_iff :
    WeakNoSpiralGrowthConjecture ↔
      ∀ {n : ℕ} (m : Fin n → ℝ),
        NoTranslationCondition m → NoSpiralCondition m →
        ∀ (x₀ : Fin n → ℂ), (Pairwise fun i j ↦ x₀ i ≠ x₀ j) →
          ∃ x : ℝ → Fin n → ℂ,
            x 0 = x₀ ∧ IsPointVortexSolOn m (Ici 0) x ∧
            ∀ i : Fin n, Tendsto (fun t ↦ ‖x t i‖ / Real.sqrt t) atTop (𝓝 0) := by
  rfl

end MassConditions

end Papers.arxiv_2402_07316

end
