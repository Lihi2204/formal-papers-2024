module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alon Drory, "Pair Space in Classical
   Mechanics II. N-Body Central Configurations", arXiv:2410.14736 (v1),
   https://arxiv.org/abs/2410.14736v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.NBody.Basic
public import PaperLib.Geometry.Sphere.Triangle
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.Dual

import PaperLib.Dynamics.Hamiltonian.NBodyGeometry.Dziobek
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import TauCeti.Analysis.InnerProductSpace.Dual
import TauCeti.Analysis.InnerProductSpace.NormPow

/-!
# Pair Space Coordinates, Lagrangian, and Force Multipliers

Formalizes the pair-space coordinate representation, kinetic and potential energy, pair
Lagrangian, Lagrange multipliers, and Newtonian force triples from Section 1
and the $N = 3$ multiplier reduction in Section 2 of Alon Drory,
*Pair Space in Classical Mechanics II. N-Body Central Configurations* (`arXiv:2410.14736v1`):

- **3D cross-product calculus**: `crossCLM`, `hasDerivAt_cross`, and
  `cross_eq_zero_iff_exists_smul`.
- **Pair positions, reduced masses, and realizability**: `pairPos` ($\bm{q}_{ij} = \bm{r}_i -
  \bm{r}_j$), `pairMass` ($\mu_{ij}$), `tripleMass` ($\mu_{ijk}$), `IsRealizablePairConfig`
  (skew-symmetry and triangle condition $\bm{q}_{ij} + \bm{q}_{jk} + \bm{q}_{ki} = 0$), and
  `barycentricLift` recovering particle coordinates from a realizable pair configuration.
- **Pair-space kinetic energy, potential energy, and Lagrangian**: `pairKineticEnergy` and
  `pairKineticEnergy_eq_standard` (via Lagrange's identity), `pairPotentialEnergy` and
  `pairPotentialEnergy_newtonian_eq_standard`, and `pairLagrangian` with
  `pairLagrangian_eq_of_isRealizablePairConfig` and `pairLagrangian_newtonian_eq_standard`.
- **Pair-space Newtonian force triples and Lagrange multipliers**: `pairNewtonianForceTriple`
  ($\bm{F}_{ijk}$), `pairMultiplier` ($\bm{\phi}_{ijk}$), `pairMultiplier_perm`,
  `pairConstraintForce` ($\bm{J}_{ij}$), `inv_pairMass_smul_pairConstraintForce`, the $N = 3$
  cyclic identity `pairConstraintForce_fin_three_cyclic`, and `pairNewtonianForceTriple_eq_gradient`
  showing the attractive Newtonian pair potential `pairNewtonianPotential` reproduces
  $\bm{F}_{ijk}$.
- **Source erratum (line 95 sign)**: `erratum_repulsive_potential_sign_counterexample` exhibits a
  non-equilateral three-body configuration where differentiating $+G M \mu_{ij} / q_{ij}$ yields
  $-\bm{F}_{123} \ne \bm{F}_{123}$, while `pairNewtonianForceTriple_eq_gradient` proves the sharp
  repair with the attractive potential $-G M \mu_{ij} / q_{ij}$.

## Source correspondence

From `main.tex` (`arXiv:2410.14736v1`):
- Sec. 1: `\label{pairq}` (`pairPos`), potential $V$ (`pairPotentialEnergy`,
  `pairPotentialEnergy_newtonian_eq_standard`), `\label{kinetic}` (`pairKineticEnergy`,
  `pairKineticEnergy_eq_standard`), `\label{reduced:main}` (`pairMass`, `tripleMass`),
  `\label{triangle}` (`IsRealizablePairConfig`, `isRealizablePairConfig_iff_exists_pos`),
  `\label{sgn}` (`pairMultiplier_perm`), `\label{lagrangianp}` (`pairLagrangian`,
  `pairLagrangian_newtonian_eq_standard`), `\label{jij}` (`pairConstraintForce`,
  `pairConstraintForce_swap`), `\label{eqmotionJ}` (`inv_pairMass_smul_pairConstraintForce`,
  `pairNewtonianForceTriple_eq_gradient`), `\label{newtonF}` (`pairNewtonianForceTriple`).
- Sec. 2: three-body multiplier reduction
  $\bm{\phi} = \bm{\phi}_{123} = \bm{J}_{12} = \bm{J}_{23} = \bm{J}_{31}$
  (`pairConstraintForce_fin_three`, `pairConstraintForce_fin_three_cyclic`).

## Formalization Notes

- Line 95 of `main.tex` (`arXiv:2410.14736v1`) writes $+G M \mu_{ij} / q_{ij}$ for $v_{ij}$ rather
  than $-G M \mu_{ij} / q_{ij}$ (contradicting Eq. (`\ref{newtonF}`), Eq. (`\ref{energy}`), and
  Eq. (`\ref{motionqmn}`)); see `erratum_repulsive_potential_sign_counterexample` and
  `pairNewtonianForceTriple_eq_gradient`.
-/

public section

namespace Papers.arxiv_2410_14736

open scoped InnerProductSpace RealInnerProductSpace

/-! ### Continuous bilinear 3D cross product -/

section CrossCLM

private lemma cross_norm_bound (u v : EuclideanSpace ℝ (Fin 3)) :
    ‖u.cross v‖ ≤ 1 * ‖u‖ * ‖v‖ := by
  rw [one_mul]
  have hsq : ‖u.cross v‖ ^ 2 ≤ (‖u‖ * ‖v‖) ^ 2 := by
    rw [EuclideanSpace.norm_sq_cross, mul_pow]
    nlinarith [sq_nonneg ⟪u, v⟫]
  have h0 : 0 ≤ ‖u‖ * ‖v‖ := mul_nonneg (norm_nonneg u) (norm_nonneg v)
  by_contra hlt
  push Not at hlt
  nlinarith [norm_nonneg (u.cross v), h0]

/-- The continuous bilinear 3D Euclidean cross product on `EuclideanSpace ℝ (Fin 3)`. -/
noncomputable def crossCLM :
    EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  LinearMap.mkContinuous₂
    (LinearMap.mk₂ ℝ EuclideanSpace.cross
      EuclideanSpace.cross_add_left
      EuclideanSpace.cross_smul_left
      EuclideanSpace.cross_add_right
      EuclideanSpace.cross_smul_right)
    1 cross_norm_bound

lemma crossCLM_def (u v : EuclideanSpace ℝ (Fin 3)) : crossCLM u v = u.cross v := by rfl

@[simp, grind =]
lemma crossCLM_apply (u v : EuclideanSpace ℝ (Fin 3)) : crossCLM u v = u.cross v := by rfl

lemma crossCLM_self (u : EuclideanSpace ℝ (Fin 3)) : crossCLM u u = 0 :=
  EuclideanSpace.cross_self u

/-- Derivative of the 3D cross product along differentiable curves in `EuclideanSpace ℝ (Fin 3)`.
-/
theorem hasDerivAt_cross {f g : ℝ → EuclideanSpace ℝ (Fin 3)} {f' g' : EuclideanSpace ℝ (Fin 3)}
    {t : ℝ} (hf : HasDerivAt f f' t) (hg : HasDerivAt g g' t) :
    HasDerivAt (fun s ↦ (f s).cross (g s)) (f'.cross (g t) + (f t).cross g') t := by
  simpa only [crossCLM_apply, add_comm] using
    crossCLM.hasDerivAt_of_bilinear (fun _ ↦ hf) (fun _ ↦ hg)

/-- When `u ≠ 0`, `u.cross v = 0` holds if and only if `v` is a scalar multiple of `u`. -/
theorem cross_eq_zero_iff_exists_smul {u v : EuclideanSpace ℝ (Fin 3)} (hu : u ≠ 0) :
    u.cross v = 0 ↔ ∃ c : ℝ, v = c • u := by
  constructor
  · intro h
    have hnd : ¬ LinearIndependent ℝ ![u, v] := by
      rwa [← EuclideanSpace.cross_ne_zero_iff_linearIndependent, not_not]
    rw [Fintype.linearIndependent_iff] at hnd
    push Not at hnd
    obtain ⟨g, hsum, i, hi⟩ := hnd
    have hsum' : g 0 • u + g 1 • v = 0 := by
      simpa [Fin.sum_univ_two] using hsum
    have hg1 : g 1 ≠ 0 := by
      intro h0
      have hg0 : g 0 ≠ 0 := by
        fin_cases i
        · exact hi
        · exact absurd h0 hi
      rw [h0, zero_smul, add_zero, smul_eq_zero] at hsum'
      exact hu (hsum'.resolve_left hg0)
    refine ⟨-(g 0 / g 1), ?_⟩
    have hv : g 1 • v = -(g 0 • u) := eq_neg_of_add_eq_zero_right hsum'
    have h1 := congr_arg ((g 1)⁻¹ • ·) hv
    simpa [smul_smul, inv_mul_cancel₀ hg1, neg_smul, div_eq_inv_mul] using h1
  · rintro ⟨c, rfl⟩
    rw [EuclideanSpace.cross_smul_right, EuclideanSpace.cross_self, smul_zero]

end CrossCLM

/-! ### Pair positions, reduced masses, and realizability -/

section PairPositions

variable {N : ℕ}

/-- Ordered pair finset $\{ (i, j) \mid i < j \}$ on `Fin N`. -/
def orderedPairs (N : ℕ) : Finset (Fin N × Fin N) :=
  Finset.univ.filter fun p : Fin N × Fin N ↦ p.1 < p.2

lemma orderedPairs_def (N : ℕ) :
    orderedPairs N = Finset.univ.filter fun p : Fin N × Fin N ↦ p.1 < p.2 := by rfl

@[simp, grind =]
lemma mem_orderedPairs {p : Fin N × Fin N} : p ∈ orderedPairs N ↔ p.1 < p.2 := by
  simp [orderedPairs_def]

/-- Ordered triple finset $\{ (i, j, k) \mid i < j < k \}$ on `Fin N`. -/
def orderedTriples (N : ℕ) : Finset (Fin N × Fin N × Fin N) :=
  Finset.univ.filter fun t : Fin N × Fin N × Fin N ↦ t.1 < t.2.1 ∧ t.2.1 < t.2.2

lemma orderedTriples_def (N : ℕ) :
    orderedTriples N =
      Finset.univ.filter fun t : Fin N × Fin N × Fin N ↦ t.1 < t.2.1 ∧ t.2.1 < t.2.2 := by rfl

@[simp, grind =]
lemma mem_orderedTriples {t : Fin N × Fin N × Fin N} :
    t ∈ orderedTriples N ↔ t.1 < t.2.1 ∧ t.2.1 < t.2.2 := by
  simp [orderedTriples_def]

/-- Pair position vector $\bm{q}_{ij} = \bm{r}_i - \bm{r}_j$. -/
def pairPos {E : Type*} [Sub E] (r : Fin N → E) (i j : Fin N) : E :=
  r i - r j

lemma pairPos_def {E : Type*} [Sub E] (r : Fin N → E) (i j : Fin N) :
    pairPos r i j = r i - r j := by rfl

@[simp, grind =]
lemma pairPos_apply {E : Type*} [Sub E] (r : Fin N → E) (i j : Fin N) :
    pairPos r i j = r i - r j := by rfl

lemma pairPos_self {E : Type*} [AddGroup E] (r : Fin N → E) (i : Fin N) :
    pairPos r i i = 0 := sub_self (r i)

lemma pairPos_swap {E : Type*} [AddGroup E] (r : Fin N → E) (i j : Fin N) :
    pairPos r j i = -pairPos r i j := (neg_sub (r i) (r j)).symm

/-- Triangle relation $\bm{q}_{ij} + \bm{q}_{jk} + \bm{q}_{ki} = 0$ for pair positions. -/
theorem pairPos_triangle {E : Type*} [AddCommGroup E] (r : Fin N → E) (i j k : Fin N) :
    pairPos r i j + pairPos r j k + pairPos r k i = 0 := by
  simp only [pairPos_apply]
  abel

lemma pairPos_ne_zero_of_isCollisionFree {E : Type*} [AddGroup E] {r : Fin N → E}
    (hr : Dynamics.IsCollisionFree r) {i j : Fin N} (hij : i ≠ j) :
    pairPos r i j ≠ 0 :=
  hr.sub_ne_zero hij

lemma norm_pairPos_pos_of_isCollisionFree {E : Type*} [NormedAddCommGroup E] {r : Fin N → E}
    (hr : Dynamics.IsCollisionFree r) {i j : Fin N} (hij : i ≠ j) :
    0 < ‖pairPos r i j‖ :=
  hr.norm_sub_pos hij

lemma norm_pairPos_ne_zero_of_isCollisionFree {E : Type*} [NormedAddCommGroup E] {r : Fin N → E}
    (hr : Dynamics.IsCollisionFree r) {i j : Fin N} (hij : i ≠ j) :
    ‖pairPos r i j‖ ≠ 0 :=
  hr.norm_sub_ne_zero hij

/-- Pair reduced mass $\mu_{ij} = \frac{m_i m_j}{M}$. -/
noncomputable def pairMass (m : Fin N → ℝ) (i j : Fin N) : ℝ :=
  m i * m j / Dynamics.totalMass m

lemma pairMass_def (m : Fin N → ℝ) (i j : Fin N) :
    pairMass m i j = m i * m j / Dynamics.totalMass m := by rfl

@[simp, grind =]
lemma pairMass_apply (m : Fin N → ℝ) (i j : Fin N) :
    pairMass m i j = m i * m j / Dynamics.totalMass m := by rfl

lemma pairMass_symm (m : Fin N → ℝ) (i j : Fin N) :
    pairMass m j i = pairMass m i j := by
  simp only [pairMass_apply, mul_comm]

lemma pairMass_pos {m : Fin N → ℝ} (hm : ∀ k, 0 < m k) (i j : Fin N) :
    0 < pairMass m i j :=
  div_pos (mul_pos (hm i) (hm j)) (Dynamics.totalMass_pos (Fin.pos i) hm)

lemma pairMass_ne_zero {m : Fin N → ℝ} (hm : ∀ k, 0 < m k) (i j : Fin N) :
    pairMass m i j ≠ 0 :=
  (pairMass_pos hm i j).ne'

/-- Triplet reduced mass $\mu_{ijk} = \frac{m_i m_j m_k}{M^2}$. -/
noncomputable def tripleMass (m : Fin N → ℝ) (i j k : Fin N) : ℝ :=
  m i * m j * m k / Dynamics.totalMass m ^ 2

lemma tripleMass_def (m : Fin N → ℝ) (i j k : Fin N) :
    tripleMass m i j k = m i * m j * m k / Dynamics.totalMass m ^ 2 := by rfl

@[simp, grind =]
lemma tripleMass_apply (m : Fin N → ℝ) (i j k : Fin N) :
    tripleMass m i j k = m i * m j * m k / Dynamics.totalMass m ^ 2 := by rfl

/-- A pair-coordinate family $\{\bm{q}_{ij}\}$ is **realizable** if it is skew-symmetric and
satisfies the triangle conditions $\bm{q}_{ij} + \bm{q}_{jk} + \bm{q}_{ki} = 0$. -/
def IsRealizablePairConfig {E : Type*} [AddCommGroup E] (q : Fin N → Fin N → E) : Prop :=
  (∀ i j, q i j = -q j i) ∧ ∀ i j k, q i j + q j k + q k i = 0

lemma isRealizablePairConfig_def {E : Type*} [AddCommGroup E] (q : Fin N → Fin N → E) :
    IsRealizablePairConfig q =
      ((∀ i j, q i j = -q j i) ∧ ∀ i j k, q i j + q j k + q k i = 0) := by rfl

@[simp, grind =]
lemma isRealizablePairConfig_iff {E : Type*} [AddCommGroup E] {q : Fin N → Fin N → E} :
    IsRealizablePairConfig q ↔
      (∀ i j, q i j = -q j i) ∧ ∀ i j k, q i j + q j k + q k i = 0 := by rfl

/-- Realizability holds if and only if `q` is skew-symmetric, vanishes on the diagonal, and
satisfies the triangle condition on all triples of pairwise distinct indices. -/
theorem isRealizablePairConfig_iff_distinct {E : Type*} [AddCommGroup E] {q : Fin N → Fin N → E} :
    IsRealizablePairConfig q ↔
      (∀ i j, q i j = -q j i) ∧ (∀ i, q i i = 0) ∧
        ∀ i j k, i ≠ j → j ≠ k → k ≠ i → q i j + q j k + q k i = 0 := by
  refine ⟨fun ⟨hskew, htri⟩ ↦ ⟨hskew, fun i ↦ ?_, fun i j k _ _ _ ↦ htri i j k⟩, ?_⟩
  · have hsub : q i i + q i i = 0 := by
      calc q i i + q i i = q i i + -q i i := by nth_rw 2 [hskew i i]
        _ = 0 := add_neg_cancel _
    have htri' := htri i i i
    rwa [hsub, zero_add] at htri'
  · rintro ⟨hskew, hdiag, htri⟩
    refine ⟨hskew, fun i j k ↦ ?_⟩
    by_cases hij : i = j
    · subst hij; rw [hdiag, zero_add, hskew i k, neg_add_cancel]
    · by_cases hjk : j = k
      · subst hjk; rw [hdiag, add_zero, hskew j i, add_neg_cancel]
      · by_cases hki : k = i
        · subst hki; rw [hdiag, add_zero, hskew k j, neg_add_cancel]
        · exact htri i j k hij hjk hki

lemma isRealizablePairConfig_pairPos {E : Type*} [AddCommGroup E] (r : Fin N → E) :
    IsRealizablePairConfig (pairPos r) :=
  ⟨fun i j ↦ pairPos_swap r j i, pairPos_triangle r⟩

/-- Canonical barycentric lift recovering positions $\bm{r}_i = M^{-1} \sum_j m_j \bm{q}_{ij}$
from pair vectors $\{\bm{q}_{ij}\}$. -/
noncomputable def barycentricLift {E : Type*} [AddCommGroup E] [Module ℝ E]
    (m : Fin N → ℝ) (q : Fin N → Fin N → E) (i : Fin N) : E :=
  (Dynamics.totalMass m)⁻¹ • ∑ j, m j • q i j

lemma barycentricLift_def {E : Type*} [AddCommGroup E] [Module ℝ E]
    (m : Fin N → ℝ) (q : Fin N → Fin N → E) (i : Fin N) :
    barycentricLift m q i = (Dynamics.totalMass m)⁻¹ • ∑ j, m j • q i j := by rfl

/-- When $M \ne 0$, the barycentric lift of a realizable pair configuration reproduces $\bm{q}$
and has zero barycenter. -/
theorem pairPos_barycentricLift {E : Type*} [AddCommGroup E] [Module ℝ E]
    {m : Fin N → ℝ} (hm : Dynamics.totalMass m ≠ 0) {q : Fin N → Fin N → E}
    (hq : IsRealizablePairConfig q) :
    pairPos (barycentricLift m q) = q ∧ Dynamics.barycenter m (barycentricLift m q) = 0 := by
  refine ⟨?_, ?_⟩
  · ext i j
    rw [pairPos_apply, barycentricLift_def, barycentricLift_def, ← smul_sub,
      ← Finset.sum_sub_distrib]
    have hsum : ∑ k : Fin N, (m k • q i k - m k • q j k) = Dynamics.totalMass m • q i j := by
      have hterm : ∀ k : Fin N, m k • q i k - m k • q j k = m k • q i j := fun k ↦ by
        have htri := hq.2 i j k
        have hki := hq.1 k i
        have hsub : q i k - q j k = q i j := by
          have h0 : q i j + q j k - q i k = 0 := by
            rw [sub_eq_add_neg, ← hki]
            exact htri
          calc q i k - q j k = q i k - q j k + (q i j + q j k - q i k) := by rw [h0, add_zero]
            _ = q i j := by abel
        rw [← smul_sub, hsub]
      simp_rw [hterm, ← Finset.sum_smul, Dynamics.totalMass_def]
    rw [hsum, inv_smul_smul₀ hm]
  · rw [Dynamics.barycenter_eq_zero_iff hm]
    simp only [barycentricLift_def, smul_comm (m _) (Dynamics.totalMass m)⁻¹]
    rw [← Finset.smul_sum]
    have hskew_sum : ∑ i : Fin N, m i • ∑ j : Fin N, m j • q i j = 0 := by
      have hdouble : (∑ i : Fin N, m i • ∑ j : Fin N, m j • q i j) =
          ∑ i : Fin N, ∑ j : Fin N, (m i * m j) • q i j := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [smul_smul]
      have hneg : (∑ i : Fin N, ∑ j : Fin N, (m i * m j) • q i j) =
          -(∑ i : Fin N, ∑ j : Fin N, (m i * m j) • q i j) := by
        calc ∑ i : Fin N, ∑ j : Fin N, (m i * m j) • q i j
            = ∑ j : Fin N, ∑ i : Fin N, (m i * m j) • q i j := Finset.sum_comm
          _ = ∑ j : Fin N, ∑ i : Fin N, -((m j * m i) • q j i) := by
              refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
              rw [mul_comm (m i) (m j), hq.1 i j, smul_neg]
          _ = -(∑ j : Fin N, ∑ i : Fin N, (m j * m i) • q j i) := by
              simp only [Finset.sum_neg_distrib]
      rw [hdouble]
      exact (smul_eq_zero.mp (show (2 : ℝ) • (∑ i, ∑ j, (m i * m j) • q i j) = 0 by
        rw [two_smul]; nth_rw 2 [hneg]; exact add_neg_cancel _)).resolve_left two_ne_zero
    rw [hskew_sum, smul_zero]

/-- A pair-coordinate family is realizable if and only if it arises as `pairPos r` for some
particle configuration `r : Fin N → E` (assuming nonzero total mass `totalMass m ≠ 0`). -/
theorem isRealizablePairConfig_iff_exists_pos {E : Type*} [AddCommGroup E] [Module ℝ E]
    {m : Fin N → ℝ} (hm : Dynamics.totalMass m ≠ 0) {q : Fin N → Fin N → E} :
    IsRealizablePairConfig q ↔ ∃ r : Fin N → E, q = pairPos r :=
  ⟨fun hq ↦ ⟨barycentricLift m q, (pairPos_barycentricLift hm hq).1.symm⟩,
    fun ⟨r, hr⟩ ↦ hr ▸ isRealizablePairConfig_pairPos r⟩

end PairPositions

/-! ### Pair-space kinetic energy, potential energy, and Lagrangian -/

section KineticAndLagrangian

variable {N : ℕ}

/-- Total pair potential energy $V = \sum_{[i,j]} v_{ij}(\bm{q}_{ij})$. -/
def pairPotentialEnergy {E : Type*} (v : Fin N → Fin N → E → ℝ)
    (q : Fin N → Fin N → E) : ℝ :=
  ∑ p ∈ orderedPairs N, v p.1 p.2 (q p.1 p.2)

lemma pairPotentialEnergy_def {E : Type*} (v : Fin N → Fin N → E → ℝ)
    (q : Fin N → Fin N → E) :
    pairPotentialEnergy v q = ∑ p ∈ orderedPairs N, v p.1 p.2 (q p.1 p.2) := by rfl

variable {E : Type*} [NormedAddCommGroup E]

/-- Pair-space kinetic energy:
$T = \frac{1}{2} M \|\dot{\bm{R}}\|^2 + \sum_{[i,j]} \frac{1}{2} \mu_{ij} \|\dot{\bm{q}}_{ij}\|^2
- \sum_{[i,j,k]} \frac{1}{2} \mu_{ijk} \|\dot{\bm{q}}_{ij} + \dot{\bm{q}}_{jk} +
\dot{\bm{q}}_{ki}\|^2$. -/
noncomputable def pairKineticEnergy (m : Fin N → ℝ) (Rdot : E) (qdot : Fin N → Fin N → E) : ℝ :=
  (1 / 2 : ℝ) * Dynamics.totalMass m * ‖Rdot‖ ^ 2 +
    (∑ p ∈ orderedPairs N, (1 / 2 : ℝ) * pairMass m p.1 p.2 * ‖qdot p.1 p.2‖ ^ 2) -
    ∑ t ∈ orderedTriples N,
      (1 / 2 : ℝ) * tripleMass m t.1 t.2.1 t.2.2 *
        ‖qdot t.1 t.2.1 + qdot t.2.1 t.2.2 + qdot t.2.2 t.1‖ ^ 2

lemma pairKineticEnergy_def (m : Fin N → ℝ) (Rdot : E) (qdot : Fin N → Fin N → E) :
    pairKineticEnergy m Rdot qdot =
      (1 / 2 : ℝ) * Dynamics.totalMass m * ‖Rdot‖ ^ 2 +
        (∑ p ∈ orderedPairs N, (1 / 2 : ℝ) * pairMass m p.1 p.2 * ‖qdot p.1 p.2‖ ^ 2) -
        ∑ t ∈ orderedTriples N,
          (1 / 2 : ℝ) * tripleMass m t.1 t.2.1 t.2.2 *
            ‖qdot t.1 t.2.1 + qdot t.2.1 t.2.2 + qdot t.2.2 t.1‖ ^ 2 := by rfl

/-- On realizable velocities `pairPos v` with `Rdot = Dynamics.barycenter m v`, the pair-space
kinetic energy coincides with the standard kinetic energy $\frac{1}{2} \sum_i m_i \|v_i\|^2$. -/
theorem pairKineticEnergy_eq_standard [InnerProductSpace ℝ E] {m : Fin N → ℝ}
    (hm : Dynamics.totalMass m ≠ 0) (v : Fin N → E) :
    pairKineticEnergy m (Dynamics.barycenter m v) (pairPos v) =
      (1 / 2 : ℝ) * Dynamics.massNormSq m v := by
  rw [pairKineticEnergy_def]
  have htri : (∑ t ∈ orderedTriples N,
      (1 / 2 : ℝ) * tripleMass m t.1 t.2.1 t.2.2 *
        ‖pairPos v t.1 t.2.1 + pairPos v t.2.1 t.2.2 + pairPos v t.2.2 t.1‖ ^ 2) = 0 := by
    refine Finset.sum_eq_zero fun t _ ↦ ?_
    rw [pairPos_triangle, norm_zero, sq, mul_zero, mul_zero]
  rw [htri, sub_zero]
  have hpair : (∑ p ∈ orderedPairs N, (1 / 2 : ℝ) * pairMass m p.1 p.2 * ‖pairPos v p.1 p.2‖ ^ 2) =
      (1 / 2 : ℝ) * Dynamics.massNormSq m (fun k ↦ v k - Dynamics.barycenter m v) := by
    have hlag := PaperLib.Dynamics.NBodyGeometry.totalMass_mul_massNormSq_recenter hm v
    have hsum_eq : (∑ p : {p : Fin N × Fin N // p.1 < p.2},
        m p.1.1 * m p.1.2 * ‖v p.1.1 - v p.1.2‖ ^ 2) =
        ∑ p ∈ orderedPairs N, m p.1 * m p.2 * ‖pairPos v p.1 p.2‖ ^ 2 := by
      rw [orderedPairs_def]
      simpa only [pairPos_apply] using
        (Finset.sum_subtype (Finset.univ.filter fun p : Fin N × Fin N ↦ p.1 < p.2)
          (fun p ↦ by simp) (fun p ↦ m p.1 * m p.2 * ‖v p.1 - v p.2‖ ^ 2)).symm
    have hdiv : (∑ p ∈ orderedPairs N, pairMass m p.1 p.2 * ‖pairPos v p.1 p.2‖ ^ 2) =
        Dynamics.massNormSq m (fun k ↦ v k - Dynamics.barycenter m v) := by
      calc (∑ p ∈ orderedPairs N, pairMass m p.1 p.2 * ‖pairPos v p.1 p.2‖ ^ 2)
          = (∑ p ∈ orderedPairs N, m p.1 * m p.2 * ‖pairPos v p.1 p.2‖ ^ 2) /
              Dynamics.totalMass m := by
            rw [Finset.sum_div]
            refine Finset.sum_congr rfl fun p _ ↦ ?_
            rw [pairMass_apply, div_mul_eq_mul_div]
        _ = (Dynamics.totalMass m *
              Dynamics.massNormSq m (fun k ↦ v k - Dynamics.barycenter m v)) /
              Dynamics.totalMass m := by rw [← hsum_eq, ← hlag]
        _ = Dynamics.massNormSq m (fun k ↦ v k - Dynamics.barycenter m v) :=
            mul_div_cancel_left₀ _ hm
    calc (∑ p ∈ orderedPairs N, (1 / 2 : ℝ) * pairMass m p.1 p.2 * ‖pairPos v p.1 p.2‖ ^ 2)
        = (1 / 2 : ℝ) * ∑ p ∈ orderedPairs N, pairMass m p.1 p.2 * ‖pairPos v p.1 p.2‖ ^ 2 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun p _ ↦ by ring
      _ = (1 / 2 : ℝ) * Dynamics.massNormSq m (fun k ↦ v k - Dynamics.barycenter m v) := by
          rw [hdiv]
  rw [hpair, Dynamics.massNormSq_eq_recenter_add hm v]
  ring

/-- Pair Lagrangian
$L_\pi = T - V + \sum_{[i,j,k]} \langle \bm{\phi}_{ijk}, \bm{q}_{ij} + \bm{q}_{jk} +
\bm{q}_{ki} \rangle$ of Eq. (`\ref{lagrangianp}`). -/
noncomputable def pairLagrangian [InnerProductSpace ℝ E] (m : Fin N → ℝ)
    (v : Fin N → Fin N → E → ℝ) (phi : Fin N → Fin N → Fin N → E)
    (Rdot : E) (q qdot : Fin N → Fin N → E) : ℝ :=
  pairKineticEnergy m Rdot qdot - pairPotentialEnergy v q +
    ∑ t ∈ orderedTriples N, ⟪phi t.1 t.2.1 t.2.2, q t.1 t.2.1 + q t.2.1 t.2.2 + q t.2.2 t.1⟫

lemma pairLagrangian_def [InnerProductSpace ℝ E] (m : Fin N → ℝ) (v : Fin N → Fin N → E → ℝ)
    (phi : Fin N → Fin N → Fin N → E) (Rdot : E) (q qdot : Fin N → Fin N → E) :
    pairLagrangian m v phi Rdot q qdot =
      pairKineticEnergy m Rdot qdot - pairPotentialEnergy v q +
        ∑ t ∈ orderedTriples N,
          ⟪phi t.1 t.2.1 t.2.2, q t.1 t.2.1 + q t.2.1 t.2.2 + q t.2.2 t.1⟫ := by rfl

/-- On any realizable pair configuration, the triangle-constraint multiplier term vanishes in the
pair Lagrangian $L_\pi$. -/
theorem pairLagrangian_eq_of_isRealizablePairConfig [InnerProductSpace ℝ E] (m : Fin N → ℝ)
    (v : Fin N → Fin N → E → ℝ) (phi : Fin N → Fin N → Fin N → E) (Rdot : E)
    {q : Fin N → Fin N → E} (hq : IsRealizablePairConfig q) (qdot : Fin N → Fin N → E) :
    pairLagrangian m v phi Rdot q qdot =
      pairKineticEnergy m Rdot qdot - pairPotentialEnergy v q := by
  rw [pairLagrangian_def]
  have hsum : (∑ t ∈ orderedTriples N,
      ⟪phi t.1 t.2.1 t.2.2, q t.1 t.2.1 + q t.2.1 t.2.2 + q t.2.2 t.1⟫) = 0 := by
    refine Finset.sum_eq_zero fun t _ ↦ ?_
    rw [hq.2 t.1 t.2.1 t.2.2, inner_zero_right]
  rw [hsum, add_zero]

end KineticAndLagrangian

/-! ### Newtonian pair-space force triples, Lagrange multipliers, and equations of motion -/

section EquationsOfMotion

variable {N : ℕ} {E : Type*} [NormedAddCommGroup E]

/-- Attractive Newtonian pair potential $v_{ij}(x) = -G M \mu_{ij} / \|x\|$. -/
noncomputable def pairNewtonianPotential (G : ℝ) (m : Fin N → ℝ) (i j : Fin N) (x : E) : ℝ :=
  -(G * Dynamics.totalMass m * pairMass m i j) / ‖x‖

lemma pairNewtonianPotential_def (G : ℝ) (m : Fin N → ℝ) (i j : Fin N) (x : E) :
    pairNewtonianPotential G m i j x = -(G * Dynamics.totalMass m * pairMass m i j) / ‖x‖ := by
  rfl

/-- For the attractive Newtonian pair potential $v_{ij}(x) = -G M \mu_{ij}/\|x\|$, the total
pair potential energy equals $-G U(r)$ when `Dynamics.totalMass m ≠ 0`. -/
theorem pairPotentialEnergy_newtonian_eq_standard (G : ℝ) {m : Fin N → ℝ}
    (hm : Dynamics.totalMass m ≠ 0) (r : Fin N → E) :
    pairPotentialEnergy (pairNewtonianPotential G m) (pairPos r) =
      -(G * Dynamics.newtonianPotential m r) := by
  rw [pairPotentialEnergy_def, Dynamics.newtonianPotential_def, Finset.mul_sum,
    ← Finset.sum_neg_distrib, orderedPairs_def]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [pairNewtonianPotential_def, pairMass_apply, pairPos_apply]
  field_simp [hm]

/-- On Newtonian positions and velocities with `Rdot = Dynamics.barycenter m rdot`, the pair
Lagrangian agrees with the standard $N$-body Lagrangian $T + G U$. -/
theorem pairLagrangian_newtonian_eq_standard [InnerProductSpace ℝ E] (G : ℝ) {m : Fin N → ℝ}
    (hm : Dynamics.totalMass m ≠ 0) (phi : Fin N → Fin N → Fin N → E) (r rdot : Fin N → E) :
    pairLagrangian m (pairNewtonianPotential G m) phi (Dynamics.barycenter m rdot)
        (pairPos r) (pairPos rdot) =
      (1 / 2 : ℝ) * Dynamics.massNormSq m rdot + G * Dynamics.newtonianPotential m r := by
  rw [pairLagrangian_eq_of_isRealizablePairConfig _ _ _ _ (isRealizablePairConfig_pairPos r),
    pairKineticEnergy_eq_standard hm rdot, pairPotentialEnergy_newtonian_eq_standard G hm r,
    sub_neg_eq_add]

/-- Repulsive positive-sign potential $v^+_{ij}(x) = +G M \mu_{ij} / \|x\|$ as written on line 95
of the source paper. -/
noncomputable def repulsivePairPotential (G : ℝ) (m : Fin N → ℝ) (i j : Fin N) (x : E) : ℝ :=
  (G * Dynamics.totalMass m * pairMass m i j) / ‖x‖

lemma repulsivePairPotential_def (G : ℝ) (m : Fin N → ℝ) (i j : Fin N) (x : E) :
    repulsivePairPotential G m i j x = (G * Dynamics.totalMass m * pairMass m i j) / ‖x‖ := by
  rfl

section NormedSpaceEOM

variable [NormedSpace ℝ E]

/-- Newtonian triple force vector
$\bm{F}_{ijk} = G M \left( \frac{\bm{q}_{ij}}{q_{ij}^3} + \frac{\bm{q}_{jk}}{q_{jk}^3} +
\frac{\bm{q}_{ki}}{q_{ki}^3} \right)$. -/
noncomputable def pairNewtonianForceTriple (G M : ℝ) (q : Fin N → Fin N → E)
    (i j k : Fin N) : E :=
  (G * M) •
    ((1 / ‖q i j‖ ^ 3) • q i j + (1 / ‖q j k‖ ^ 3) • q j k + (1 / ‖q k i‖ ^ 3) • q k i)

lemma pairNewtonianForceTriple_def (G M : ℝ) (q : Fin N → Fin N → E) (i j k : Fin N) :
    pairNewtonianForceTriple G M q i j k =
      (G * M) •
        ((1 / ‖q i j‖ ^ 3) • q i j + (1 / ‖q j k‖ ^ 3) • q j k +
          (1 / ‖q k i‖ ^ 3) • q k i) := by rfl

@[simp, grind =]
lemma pairNewtonianForceTriple_apply (G M : ℝ) (q : Fin N → Fin N → E) (i j k : Fin N) :
    pairNewtonianForceTriple G M q i j k =
      (G * M) •
        ((1 / ‖q i j‖ ^ 3) • q i j + (1 / ‖q j k‖ ^ 3) • q j k +
          (1 / ‖q k i‖ ^ 3) • q k i) := by rfl

/-- Cyclic invariance of $\bm{F}_{ijk}$ when `q` is skew-symmetric. -/
theorem pairNewtonianForceTriple_cyclic (G M : ℝ) (q : Fin N → Fin N → E) (i j k : Fin N) :
    pairNewtonianForceTriple G M q j k i = pairNewtonianForceTriple G M q i j k := by
  simp only [pairNewtonianForceTriple_apply]
  congr 1
  abel

/-- Skew-symmetry of $\bm{F}_{ijk}$ under swapping the first two indices when `q` is skew. -/
theorem pairNewtonianForceTriple_swap_left (G M : ℝ) {q : Fin N → Fin N → E}
    (hq : ∀ a b, q a b = -q b a) (i j k : Fin N) :
    pairNewtonianForceTriple G M q j i k = -pairNewtonianForceTriple G M q i j k := by
  simp only [pairNewtonianForceTriple_apply]
  rw [hq j i, hq i k, hq k j, norm_neg, norm_neg, norm_neg, smul_neg, smul_neg, smul_neg,
    ← neg_add, ← neg_add, smul_neg]
  congr 1
  abel_nf

/-- Pairwise constraint multiplier $\bm{\phi}_{ijk} = \mu_{ijk} \bm{F}_{ijk}$. -/
noncomputable def pairMultiplier (G : ℝ) (m : Fin N → ℝ) (r : Fin N → E) (i j k : Fin N) : E :=
  tripleMass m i j k • pairNewtonianForceTriple G (Dynamics.totalMass m) (pairPos r) i j k

lemma pairMultiplier_def (G : ℝ) (m : Fin N → ℝ) (r : Fin N → E) (i j k : Fin N) :
    pairMultiplier G m r i j k =
      tripleMass m i j k •
        pairNewtonianForceTriple G (Dynamics.totalMass m) (pairPos r) i j k := by rfl

/-- Permutation equivariance $\bm{\phi}_{\sigma(i)\sigma(j)\sigma(k)} =
\mathrm{sgn}(\sigma) \bm{\phi}_{ijk}$ for `Fin 3` permutations of $(i, j, k)$. -/
theorem pairMultiplier_perm (G : ℝ) (m : Fin N → ℝ) (r : Fin N → E) (idx : Fin 3 → Fin N)
    (σ : Equiv.Perm (Fin 3)) :
    pairMultiplier G m r (idx (σ 0)) (idx (σ 1)) (idx (σ 2)) =
      (Equiv.Perm.sign σ : ℝ) • pairMultiplier G m r (idx 0) (idx 1) (idx 2) := by
  have hcyc : ∀ a b c : Fin N, pairMultiplier G m r b c a = pairMultiplier G m r a b c := by
    intro a b c
    rw [pairMultiplier_def, pairMultiplier_def, tripleMass_apply, tripleMass_apply,
      pairNewtonianForceTriple_cyclic]
    congr 1
    ring
  have hswap : ∀ a b c : Fin N, pairMultiplier G m r b a c = -pairMultiplier G m r a b c := by
    intro a b c
    rw [pairMultiplier_def, pairMultiplier_def, tripleMass_apply, tripleMass_apply,
      pairNewtonianForceTriple_swap_left G (Dynamics.totalMass m) (fun u v ↦ pairPos_swap r v u),
      smul_neg]
    congr 2
    ring
  have hperm_cases : ∀ τ : Equiv.Perm (Fin 3),
      (τ 0 = 0 ∧ τ 1 = 1 ∧ τ 2 = 2) ∨ (τ 0 = 1 ∧ τ 1 = 2 ∧ τ 2 = 0) ∨
      (τ 0 = 2 ∧ τ 1 = 0 ∧ τ 2 = 1) ∨ (τ 0 = 1 ∧ τ 1 = 0 ∧ τ 2 = 2) ∨
      (τ 0 = 2 ∧ τ 1 = 1 ∧ τ 2 = 0) ∨ (τ 0 = 0 ∧ τ 1 = 2 ∧ τ 2 = 1) := by
    intro τ
    revert τ
    decide
  rcases hperm_cases σ with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ |
      ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩
  · have hσ : σ = 1 := Equiv.ext fun x ↦ match x with
      | 0 => h0
      | 1 => h1
      | 2 => h2
    rw [hσ]; simp
  · have hσ : σ = Equiv.swap 0 1 * Equiv.swap 1 2 := Equiv.ext fun x ↦ match x with
      | 0 => h0.trans (by decide)
      | 1 => h1.trans (by decide)
      | 2 => h2.trans (by decide)
    rw [h0, h1, h2, hσ, map_mul, Equiv.Perm.sign_swap (by decide),
      Equiv.Perm.sign_swap (by decide)]
    simp [hcyc]
  · have hσ : σ = Equiv.swap 1 2 * Equiv.swap 0 1 := Equiv.ext fun x ↦ match x with
      | 0 => h0.trans (by decide)
      | 1 => h1.trans (by decide)
      | 2 => h2.trans (by decide)
    rw [h0, h1, h2, hσ, map_mul, Equiv.Perm.sign_swap (by decide),
      Equiv.Perm.sign_swap (by decide)]
    simp [← hcyc]
  · have hσ : σ = Equiv.swap 0 1 := Equiv.ext fun x ↦ match x with
      | 0 => h0.trans (by decide)
      | 1 => h1.trans (by decide)
      | 2 => h2.trans (by decide)
    rw [h0, h1, h2, hσ, Equiv.Perm.sign_swap (by decide), hswap]
    norm_num
  · have hσ : σ = Equiv.swap 0 2 := Equiv.ext fun x ↦ match x with
      | 0 => h0.trans (by decide)
      | 1 => h1.trans (by decide)
      | 2 => h2.trans (by decide)
    rw [h0, h1, h2, hσ, Equiv.Perm.sign_swap (by decide), ← hcyc, hswap, hcyc]
    norm_num
  · have hσ : σ = Equiv.swap 1 2 := Equiv.ext fun x ↦ match x with
      | 0 => h0.trans (by decide)
      | 1 => h1.trans (by decide)
      | 2 => h2.trans (by decide)
    rw [h0, h1, h2, hσ, Equiv.Perm.sign_swap (by decide), hcyc, hswap, hcyc]
    norm_num

/-- Pair-space constraint force $\bm{J}_{ij} = \sum_{n \ne i, j} \bm{\phi}_{ijn}$. -/
noncomputable def pairConstraintForce (G : ℝ) (m : Fin N → ℝ) (r : Fin N → E)
    (i j : Fin N) : E :=
  ∑ n ∈ (Finset.univ.erase i).erase j, pairMultiplier G m r i j n

lemma pairConstraintForce_def (G : ℝ) (m : Fin N → ℝ) (r : Fin N → E) (i j : Fin N) :
    pairConstraintForce G m r i j =
      ∑ n ∈ (Finset.univ.erase i).erase j, pairMultiplier G m r i j n := by rfl

lemma pairConstraintForce_swap (G : ℝ) (m : Fin N → ℝ) (r : Fin N → E) (i j : Fin N) :
    pairConstraintForce G m r j i = -pairConstraintForce G m r i j := by
  rw [pairConstraintForce_def, pairConstraintForce_def, Finset.erase_right_comm,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [pairMultiplier_def, pairMultiplier_def, tripleMass_apply, tripleMass_apply,
    pairNewtonianForceTriple_swap_left G (Dynamics.totalMass m) (fun u v ↦ pairPos_swap r v u),
    smul_neg]
  congr 2
  ring

/-- Formula (88): $\frac{1}{\mu_{ij}} \bm{J}_{ij} = \sum_{k \ne i, j} \frac{m_k}{M} \bm{F}_{ijk}$
when $m_i \ne 0$, $m_j \ne 0$, and $M \ne 0$. -/
theorem inv_pairMass_smul_pairConstraintForce (G : ℝ) {m : Fin N → ℝ} (hm : ∀ k, m k ≠ 0)
    (hM : Dynamics.totalMass m ≠ 0) (r : Fin N → E) (i j : Fin N) :
    (pairMass m i j)⁻¹ • pairConstraintForce G m r i j =
      ∑ k ∈ (Finset.univ.erase i).erase j,
        (m k / Dynamics.totalMass m) •
          pairNewtonianForceTriple G (Dynamics.totalMass m) (pairPos r) i j k := by
  rw [pairConstraintForce_def, Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [pairMultiplier_def, smul_smul, pairMass_apply, tripleMass_apply]
  congr 1
  field_simp [hm i, hm j, hM]

/-- For $N = 3$ and distinct indices $i, j, k$, $\bm{J}_{ij} = \bm{\phi}_{ijk}$. -/
theorem pairConstraintForce_fin_three (G : ℝ) (m : Fin 3 → ℝ) (r : Fin 3 → E)
    {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    pairConstraintForce G m r i j = pairMultiplier G m r i j k := by
  rw [pairConstraintForce_def]
  have hsing : (Finset.univ.erase i).erase j = {k} := by
    ext x
    simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_singleton]
    fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases x <;> simp_all
  rw [hsing, Finset.sum_singleton]

/-- For $N = 3$, there is a single independent Lagrange multiplier
$\bm{\phi} = \bm{\phi}_{123} = \bm{J}_{12} = \bm{J}_{23} = \bm{J}_{31}$ (Section 2). -/
theorem pairConstraintForce_fin_three_cyclic (G : ℝ) (m : Fin 3 → ℝ) (r : Fin 3 → E) :
    pairConstraintForce G m r 0 1 = pairMultiplier G m r 0 1 2 ∧
      pairConstraintForce G m r 1 2 = pairMultiplier G m r 0 1 2 ∧
      pairConstraintForce G m r 2 0 = pairMultiplier G m r 0 1 2 := by
  have hcyc : ∀ a b c : Fin 3, pairMultiplier G m r b c a = pairMultiplier G m r a b c := by
    intro a b c
    rw [pairMultiplier_def, pairMultiplier_def, tripleMass_apply, tripleMass_apply,
      pairNewtonianForceTriple_cyclic]
    congr 1
    ring
  refine ⟨pairConstraintForce_fin_three G m r (by decide) (by decide) (by decide), ?_, ?_⟩
  · rw [pairConstraintForce_fin_three (k := 0) G m r (by decide) (by decide) (by decide), hcyc]
  · rw [pairConstraintForce_fin_three (k := 1) G m r (by decide) (by decide) (by decide),
      hcyc, hcyc]

end NormedSpaceEOM

section GradientIdentity

variable [InnerProductSpace ℝ E]

/-- Fréchet derivative of the attractive Newtonian pair potential $v_{ij}(x) = -G M \mu_{ij}/\|x\|$
at $x \ne 0$ corresponds to gradient vector $(G M \mu_{ij} / \|x\|^3) x$. -/
theorem hasFDerivAt_pairNewtonianPotential (G : ℝ) (m : Fin N → ℝ) (i j : Fin N)
    {x : E} (hx : x ≠ 0) :
    HasFDerivAt (pairNewtonianPotential G m i j)
      ((G * Dynamics.totalMass m * pairMass m i j / ‖x‖ ^ 3) • innerSL ℝ x) x := by
  have hnorm : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  have hinv := (hasDerivAt_inv hnorm).comp_hasFDerivAt x (TauCeti.hasFDerivAt_norm_of_ne hx)
  refine (hinv.const_mul (-(G * Dynamics.totalMass m * pairMass m i j))).congr_of_eventuallyEq
    (.of_forall fun y ↦ by simp [pairNewtonianPotential_def, div_eq_mul_inv]) |>.congr_fderiv ?_
  ext δ
  simp only [smul_apply, innerSL_apply_apply, smul_eq_mul]
  field_simp [hnorm]

/-- Fréchet derivative of the positive-sign expression $v^+_{ij}(x) = +G M \mu_{ij}/\|x\|$ (line 95)
has the opposite sign, yielding gradient vector $-(G M \mu_{ij} / \|x\|^3) x$. -/
theorem hasFDerivAt_repulsivePairPotential (G : ℝ) (m : Fin N → ℝ) (i j : Fin N)
    {x : E} (hx : x ≠ 0) :
    HasFDerivAt (repulsivePairPotential G m i j)
      ((-(G * Dynamics.totalMass m * pairMass m i j / ‖x‖ ^ 3)) • innerSL ℝ x) x := by
  have hnorm : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  have hinv := (hasDerivAt_inv hnorm).comp_hasFDerivAt x (TauCeti.hasFDerivAt_norm_of_ne hx)
  refine (hinv.const_mul (G * Dynamics.totalMass m * pairMass m i j)).congr_of_eventuallyEq
    (.of_forall fun y ↦ by simp [repulsivePairPotential_def, div_eq_mul_inv]) |>.congr_fderiv ?_
  ext δ
  simp only [smul_apply, innerSL_apply_apply, smul_eq_mul]
  field_simp [hnorm]

/-- Gradient vector of the attractive pair potential $v_{ij}$ in Eq. (91) reproduces
$\bm{F}_{ijk}$ of Eq. (98). -/
theorem pairNewtonianForceTriple_eq_gradient [CompleteSpace E] (G : ℝ) {m : Fin N → ℝ}
    (hm : ∀ k, m k ≠ 0) (hM : Dynamics.totalMass m ≠ 0) {r : Fin N → E}
    (hr : Dynamics.IsCollisionFree r) {i j k : Fin N} (hij : i ≠ j) (hjk : j ≠ k)
    (hki : k ≠ i) :
    let gradV := fun a b : Fin N ↦
      (InnerProductSpace.toDual ℝ E).symm
        (fderiv ℝ (pairNewtonianPotential G m a b) (pairPos r a b))
    (pairMass m i j)⁻¹ • gradV i j + (pairMass m j k)⁻¹ • gradV j k +
        (pairMass m k i)⁻¹ • gradV k i =
      pairNewtonianForceTriple G (Dynamics.totalMass m) (pairPos r) i j k := by
  intro gradV
  have hgrad : ∀ a b : Fin N, a ≠ b →
      (pairMass m a b)⁻¹ • gradV a b =
        (G * Dynamics.totalMass m / ‖pairPos r a b‖ ^ 3) • pairPos r a b := by
    intro a b hab
    have hf := hasFDerivAt_pairNewtonianPotential G m a b
      (pairPos_ne_zero_of_isCollisionFree hr hab)
    have hdual : gradV a b =
        (G * Dynamics.totalMass m * pairMass m a b / ‖pairPos r a b‖ ^ 3) • pairPos r a b := by
      dsimp only [gradV]
      rw [hf.fderiv, map_smul, InnerProductSpace.toDual_symm_innerSL]
    rw [hdual, smul_smul, pairMass_apply]
    congr 1
    field_simp [hm a, hm b, hM]
  rw [hgrad i j hij, hgrad j k hjk, hgrad k i hki, pairNewtonianForceTriple_apply, smul_add,
    smul_add, smul_smul, smul_smul, smul_smul]
  simp only [mul_one_div]

/-- **Erratum 1 counterexample (line 95 of `arXiv:2410.14736v1`)**: using $v^+_{ij}(x) =
+G M \mu_{ij}/\|x\|$ from line 95 in Eq. (`\ref{eqmotionJ:b}`) yields $-\bm{F}_{123}$ rather than
$+\bm{F}_{123}$, exhibited explicitly on a non-equilateral unit-mass three-body triangle. -/
theorem erratum_repulsive_potential_sign_counterexample :
    let m : Fin 3 → ℝ := fun _ ↦ 1
    let r : Fin 3 → EuclideanSpace ℝ (Fin 3) :=
      ![WithLp.toLp 2 ![0, 0, 0], WithLp.toLp 2 ![1, 0, 0], WithLp.toLp 2 ![0, 2, 0]]
    let gradRep := fun a b : Fin 3 ↦
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 3))).symm
        (fderiv ℝ (repulsivePairPotential 1 m a b) (pairPos r a b))
    ((pairMass m 0 1)⁻¹ • gradRep 0 1 + (pairMass m 1 2)⁻¹ • gradRep 1 2 +
        (pairMass m 2 0)⁻¹ • gradRep 2 0 =
      -pairNewtonianForceTriple 1 (Dynamics.totalMass m) (pairPos r) 0 1 2) ∧
      ((pairMass m 0 1)⁻¹ • gradRep 0 1 + (pairMass m 1 2)⁻¹ • gradRep 1 2 +
          (pairMass m 2 0)⁻¹ • gradRep 2 0 ≠
        pairNewtonianForceTriple 1 (Dynamics.totalMass m) (pairPos r) 0 1 2) := by
  intro m r gradRep
  have hM : Dynamics.totalMass m = 3 := by
    simp [m, Dynamics.totalMass_def]
  have hne : ∀ a b : Fin 3, a ≠ b → pairPos r a b ≠ 0 := by
    intro a b hab heq
    have hc0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) heq
    have hc1 := congr_arg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 1) heq
    fin_cases a <;> fin_cases b <;> simp [pairPos_apply, r] at hab hc0 hc1
  have hgrad : ∀ a b : Fin 3, a ≠ b →
      (pairMass m a b)⁻¹ • gradRep a b =
        -((1 * Dynamics.totalMass m / ‖pairPos r a b‖ ^ 3) • pairPos r a b) := by
    intro a b hab
    have hf := hasFDerivAt_repulsivePairPotential 1 m a b (hne a b hab)
    have hdual : gradRep a b =
        (-(1 * Dynamics.totalMass m * pairMass m a b / ‖pairPos r a b‖ ^ 3)) • pairPos r a b := by
      dsimp only [gradRep]
      rw [hf.fderiv, map_smul, InnerProductSpace.toDual_symm_innerSL]
    rw [hdual, smul_smul, pairMass_apply]
    have hma : m a ≠ 0 := by simp [m]
    have hmb : m b ≠ 0 := by simp [m]
    have hinv : (m a * m b / Dynamics.totalMass m)⁻¹ *
        (-(1 * Dynamics.totalMass m * (m a * m b / Dynamics.totalMass m) /
          ‖pairPos r a b‖ ^ 3)) = -(1 * Dynamics.totalMass m / ‖pairPos r a b‖ ^ 3) := by
      field_simp [hma, hmb, hM]
    rw [hinv, neg_smul]
  have heq : (pairMass m 0 1)⁻¹ • gradRep 0 1 + (pairMass m 1 2)⁻¹ • gradRep 1 2 +
      (pairMass m 2 0)⁻¹ • gradRep 2 0 =
      -pairNewtonianForceTriple 1 (Dynamics.totalMass m) (pairPos r) 0 1 2 := by
    rw [hgrad 0 1 (by decide), hgrad 1 2 (by decide), hgrad 2 0 (by decide),
      pairNewtonianForceTriple_apply]
    simp only [smul_add, smul_smul, mul_one_div]
    abel
  refine ⟨heq, ?_⟩
  rw [heq]
  intro hneg
  have hF0 : pairNewtonianForceTriple 1 (Dynamics.totalMass m) (pairPos r) 0 1 2 = 0 := by
    have h2 :
        (2 : ℝ) • pairNewtonianForceTriple 1 (Dynamics.totalMass m) (pairPos r) 0 1 2 = 0 := by
      rw [two_smul]
      nth_rw 2 [← hneg]
      exact add_neg_cancel _
    exact (smul_eq_zero.mp h2).resolve_left two_ne_zero
  have hn01 : ‖pairPos r 0 1‖ = 1 := by
    have hsq : ‖pairPos r 0 1‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [pairPos_apply, r, Fin.sum_univ_three]
    nlinarith [norm_nonneg (pairPos r 0 1)]
  have hn20 : ‖pairPos r 2 0‖ = 2 := by
    have hsq : ‖pairPos r 2 0‖ ^ 2 = 4 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [pairPos_apply, r, Fin.sum_univ_three]
      norm_num
    nlinarith [norm_nonneg (pairPos r 2 0)]
  have hn12 : ‖pairPos r 1 2‖ ^ 2 = 5 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [pairPos_apply, r, Fin.sum_univ_three]
    norm_num
  have hc0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) hF0
  have hc1 := congr_arg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 1) hF0
  simp only [pairNewtonianForceTriple_apply, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul,
    PiLp.zero_apply, hM, one_mul] at hc0 hc1
  have hr0 : pairPos r 0 1 0 = -1 ∧ pairPos r 1 2 0 = 1 ∧ pairPos r 2 0 0 = 0 := by
    simp [pairPos_apply, r]
  rw [hr0.1, hr0.2.1, hr0.2.2, hn01] at hc0
  have h5ne : ‖pairPos r 1 2‖ ≠ 0 := fun h ↦ by rw [h] at hn12; norm_num at hn12
  have h5pos : 0 < ‖pairPos r 1 2‖ ^ 3 := pow_pos (lt_of_le_of_ne (norm_nonneg _) h5ne.symm) 3
  have hc0' : -1 + 1 / ‖pairPos r 1 2‖ ^ 3 = 0 := by linarith
  have h5cube : ‖pairPos r 1 2‖ ^ 3 = 1 := ((div_eq_one_iff_eq h5pos.ne').mp (by linarith)).symm
  have hsq3 : (‖pairPos r 1 2‖ ^ 2) ^ 3 = (‖pairPos r 1 2‖ ^ 3) ^ 2 := by ring
  rw [hn12, h5cube] at hsq3
  norm_num at hsq3

end GradientIdentity

end EquationsOfMotion

end Papers.arxiv_2410_14736
