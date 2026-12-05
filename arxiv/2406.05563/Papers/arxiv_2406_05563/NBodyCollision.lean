module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Richard Montgomery, "The negative energy N-body problem has finite diameter", arXiv:2406.05563,
https://arxiv.org/abs/2406.05563. Original paper copyright (c) 2024 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import PaperLib.Dynamics.NBody.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Mass-Weighted Configuration Geometry, Binary Collision Subspaces, and Potential Bounds

This module formalizes the $N$-body Euclidean mass-metric setup, binary collision subspaces,
orthogonal projection onto binary collision subspaces, exact distance formula to binary collisions,
and two-sided bilipschitz bounds relating the Newtonian gravitational potential to the distance to
the collision locus.

## Main declarations

- `Papers.arxiv_2406_05563.MassConfig`, `Papers.arxiv_2406_05563.toConfig`,
  `Papers.arxiv_2406_05563.ofConfig`, `Papers.arxiv_2406_05563.toConfigLinearEquiv`,
  `Papers.arxiv_2406_05563.massInnerCore`, `Papers.arxiv_2406_05563.massNormedAddCommGroup`,
  `Papers.arxiv_2406_05563.massInnerProductSpace`, `Papers.arxiv_2406_05563.massDist`,
  `Papers.arxiv_2406_05563.massInfDist`: mass-weighted Euclidean inner-product space structure,
  finite-dimensionality transport, mass distance, and infimum mass distance to subsets.
- `Papers.arxiv_2406_05563.gravPotential`, `Papers.arxiv_2406_05563.kineticEnergy`,
  `Papers.arxiv_2406_05563.totalEnergy`, `Papers.arxiv_2406_05563.gravPotential_pos`,
  `Papers.arxiv_2406_05563.gravPotential_smul`, `Papers.arxiv_2406_05563.kineticEnergy_nonneg`,
  `Papers.arxiv_2406_05563.kineticEnergy_smul`: Newtonian gravitational potential with coupling
  constant $G > 0$, kinetic energy, total mechanical energy, positivity, and scaling laws.
- `Papers.arxiv_2406_05563.collisionSubspace`, `Papers.arxiv_2406_05563.collisionLocus`,
  `Papers.arxiv_2406_05563.collisionLocus_eq_iUnion`,
  `Papers.arxiv_2406_05563.isClosed_collisionLocus`,
  `Papers.arxiv_2406_05563.pairCenterOfMass`, `Papers.arxiv_2406_05563.pairProj`,
  `Papers.arxiv_2406_05563.pairProj_mem_collisionSubspace`,
  `Papers.arxiv_2406_05563.massInner_sub_pairProj_eq_zero`,
  `Papers.arxiv_2406_05563.massNorm_sub_pairProj`,
  `Papers.arxiv_2406_05563.massInfDist_collisionSubspace`: binary collision subspaces, closed
  collision locus decomposition, center-of-mass binary orthogonal projection, and exact mass
  distance to a binary collision subspace.
- `Papers.arxiv_2406_05563.pairWeight`, `Papers.arxiv_2406_05563.minPairWeight`,
  `Papers.arxiv_2406_05563.sumPairWeight`,
  `Papers.arxiv_2406_05563.massInfDist_collisionLocus_eq_inf'`,
  `Papers.arxiv_2406_05563.minPairWeight_div_le_gravPotential`,
  `Papers.arxiv_2406_05563.gravPotential_le_sumPairWeight_div`,
  `Papers.arxiv_2406_05563.inv_sumPairWeight_mul_le_inv_gravPotential`,
  `Papers.arxiv_2406_05563.inv_gravPotential_le_inv_minPairWeight_mul`,
  `Papers.arxiv_2406_05563.massInfDist_collisionLocus_le_sumPairWeight`: pairwise coupling
  weights, reduction of distance to the collision locus to binary collisions, two-sided
  bilipschitz bounds on $U(q)$ and $1 / U(q)$, and uniform distance bound from the unit-energy
  Hill region $\{U \ge 1\}$ to the collision locus.

## Source correspondence

From `DiameterL.tex`:
- **Section 2.1**: `gravPotential`, `kineticEnergy`, `totalEnergy`, and mass
  inner-product setup (`MassConfig`, `massInnerCore`, `massInnerProductSpace`).
- **Section 2.3**: `collisionSubspace`, `collisionLocus`, `collisionLocus_eq_iUnion`,
  `isClosed_collisionLocus`.
- **Section 2.4**:
  `massInfDist_collisionSubspace`, `pairWeight`, `minPairWeight`, `sumPairWeight`,
  `massInfDist_collisionLocus_eq_inf'`, `minPairWeight_div_le_gravPotential`,
  `gravPotential_le_sumPairWeight_div`, `inv_sumPairWeight_mul_le_inv_gravPotential`,
  `inv_gravPotential_le_inv_minPairWeight_mul`, and `massInfDist_collisionLocus_le_sumPairWeight`.
- **Appendix A**: `pairCenterOfMass`, `pairProj`, `pairProj_mem_collisionSubspace`,
  `massInner_sub_pairProj_eq_zero`, `massNorm_sub_pairProj`, `massInfDist_collisionSubspace`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2406_05563

open scoped InnerProductSpace

/-! ### Mass-weighted Euclidean inner product space on `Fin N → E` -/

section MassConfigSpace

/-- Type synonym for $N$-body configuration space $\mathrm{Fin}\, N \to E$ endowed with the
mass-weighted Euclidean inner product
$\langle q, w \rangle_M = \sum_a m_a \langle q_a, w_a \rangle$. -/
def MassConfig (N : ℕ) (E : Type*) : Type _ :=
  Fin N → E

instance {N : ℕ} {E : Type*} [AddCommGroup E] : AddCommGroup (MassConfig N E) :=
  inferInstanceAs (AddCommGroup (Fin N → E))

instance {N : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E] : Module ℝ (MassConfig N E) :=
  inferInstanceAs (Module ℝ (Fin N → E))

/-- Equivalence from `MassConfig N E` to the underlying configuration function `Fin N → E`. -/
def toConfig {N : ℕ} {E : Type*} : MassConfig N E ≃ (Fin N → E) :=
  Equiv.refl _

/-- Equivalence from a configuration function `Fin N → E` to `MassConfig N E`. -/
def ofConfig {N : ℕ} {E : Type*} : (Fin N → E) ≃ MassConfig N E :=
  Equiv.refl _

@[simp]
lemma toConfig_ofConfig {N : ℕ} {E : Type*} (q : Fin N → E) : toConfig (ofConfig q) = q :=
  rfl

@[simp]
lemma ofConfig_toConfig {N : ℕ} {E : Type*} (q : MassConfig N E) : ofConfig (toConfig q) = q :=
  rfl

/-- Real linear equivalence identifying `MassConfig N E` with `Fin N → E`. -/
def toConfigLinearEquiv {N : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E] :
    MassConfig N E ≃ₗ[ℝ] (Fin N → E) :=
  LinearEquiv.refl ℝ (Fin N → E)

instance {N : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E] :
    FiniteDimensional ℝ (MassConfig N E) :=
  Module.Finite.equiv toConfigLinearEquiv.symm

/-- `InnerProductSpace.Core` on `MassConfig N E` induced by strictly positive masses
$m : \mathrm{Fin}\, N \to \mathbb{R}$. -/
@[instance_reducible]
noncomputable def massInnerCore {N : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (m : Fin N → ℝ) (hm : ∀ a, 0 < m a) :
    InnerProductSpace.Core ℝ (MassConfig N E) where
  inner q w := Dynamics.massInner m (toConfig q) (toConfig w)
  conj_inner_symm q w := by
    simpa using Dynamics.massInner_comm m (toConfig w) (toConfig q)
  re_inner_nonneg q := by
    simpa [Dynamics.massNormSq_def] using
      Dynamics.massNormSq_nonneg (fun a ↦ (hm a).le) (toConfig q)
  add_left q₁ q₂ w := Dynamics.massInner_add_left m (toConfig q₁) (toConfig q₂) (toConfig w)
  smul_left q w r := Dynamics.massInner_smul_left m r (toConfig q) (toConfig w)
  definite q hq := by
    rw [← Dynamics.massNormSq_def] at hq
    exact (Dynamics.massNormSq_eq_zero_iff hm).mp hq

/-- `NormedAddCommGroup` structure on `MassConfig N E` induced by the mass inner product. -/
@[instance_reducible]
noncomputable def massNormedAddCommGroup {N : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (m : Fin N → ℝ) (hm : ∀ a, 0 < m a) :
    NormedAddCommGroup (MassConfig N E) :=
  (massInnerCore m hm).toNormedAddCommGroup

/-- Genuine real `InnerProductSpace` structure on `MassConfig N E` whose inner product is
`Dynamics.massInner m` and whose norm is `Dynamics.massNorm m`. -/
@[instance_reducible]
noncomputable def massInnerProductSpace {N : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (m : Fin N → ℝ) (hm : ∀ a, 0 < m a) :
    @InnerProductSpace ℝ (MassConfig N E) _
      (massNormedAddCommGroup m hm).toSeminormedAddCommGroup :=
  InnerProductSpace.ofCore (massInnerCore m hm).toCore

/-- Under `massInnerProductSpace m hm`, the inner product on `MassConfig N E` agrees with
`Dynamics.massInner m`. -/
@[simp]
lemma massConfig_inner_eq {N : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (m : Fin N → ℝ) (hm : ∀ a, 0 < m a) (q w : MassConfig N E) :
    @inner ℝ (MassConfig N E) (massInnerProductSpace m hm).toInner q w =
      Dynamics.massInner m (toConfig q) (toConfig w) :=
  rfl

/-- Under `massNormedAddCommGroup m hm`, the norm on `MassConfig N E` agrees with
`Dynamics.massNorm m`. -/
@[simp]
lemma massConfig_norm_eq {N : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (m : Fin N → ℝ) (hm : ∀ a, 0 < m a) (q : MassConfig N E) :
    @norm (MassConfig N E) (massNormedAddCommGroup m hm).toNorm q =
      Dynamics.massNorm m (toConfig q) := by
  rw [Dynamics.massNorm_def, Dynamics.massNormSq_def]
  rfl

/-- Mass-weighted Euclidean distance $\|q - w\|_M$ between two $N$-body configurations. -/
noncomputable def massDist {N : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (m : Fin N → ℝ) (q w : Fin N → E) : ℝ :=
  Dynamics.massNorm m (q - w)

/-- Definitional equality for `massDist`. -/
lemma massDist_def {N : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (m : Fin N → ℝ) (q w : Fin N → E) :
    massDist m q w = Dynamics.massNorm m (q - w) :=
  rfl

@[simp]
lemma massDist_self {N : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (m : Fin N → ℝ) (q : Fin N → E) :
    massDist m q q = 0 := by
  simp [massDist_def]

lemma massDist_nonneg {N : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (m : Fin N → ℝ) (q w : Fin N → E) :
    0 ≤ massDist m q w :=
  Dynamics.massNorm_nonneg m (q - w)

lemma massDist_comm {N : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (m : Fin N → ℝ) (q w : Fin N → E) :
    massDist m q w = massDist m w q := by
  rw [massDist_def, massDist_def, ← neg_sub w q, Dynamics.massNorm_neg]

/-- Infimum mass-weighted distance from a configuration $q$ to a subset $S \subseteq E^N$,
computed via `Metric.infDist` in `MassConfig N E`. -/
noncomputable def massInfDist {N : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (m : Fin N → ℝ) (q : Fin N → E) (S : Set (Fin N → E)) : ℝ :=
  if hm : ∀ a, 0 < m a then
    @Metric.infDist (MassConfig N E) (massNormedAddCommGroup m hm).toPseudoMetricSpace
      (ofConfig q) (ofConfig '' S)
  else 0

/-- Unfolding `massInfDist` as `Metric.infDist` on `MassConfig N E` when all masses are strictly
positive. -/
lemma massInfDist_eq_infDist {N : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {m : Fin N → ℝ} (hm : ∀ a, 0 < m a) (q : Fin N → E) (S : Set (Fin N → E)) :
    massInfDist m q S =
      @Metric.infDist (MassConfig N E) (massNormedAddCommGroup m hm).toPseudoMetricSpace
        (ofConfig q) (ofConfig '' S) := by
  simp [massInfDist, hm]

lemma massInfDist_nonneg {N : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (m : Fin N → ℝ) (q : Fin N → E) (S : Set (Fin N → E)) :
    0 ≤ massInfDist m q S := by
  by_cases hm : ∀ a, 0 < m a
  · rw [massInfDist_eq_infDist hm]
    exact @Metric.infDist_nonneg (MassConfig N E)
      (massNormedAddCommGroup m hm).toPseudoMetricSpace _ _
  · simp [massInfDist, hm]

lemma massInfDist_zero_of_mem {N : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (m : Fin N → ℝ) {q : Fin N → E} {S : Set (Fin N → E)} (hq : q ∈ S) :
    massInfDist m q S = 0 := by
  by_cases hm : ∀ a, 0 < m a
  · rw [massInfDist_eq_infDist hm]
    exact @Metric.infDist_zero_of_mem (MassConfig N E)
      (massNormedAddCommGroup m hm).toPseudoMetricSpace _ _ ⟨q, hq, rfl⟩
  · simp [massInfDist, hm]

end MassConfigSpace

/-! ### Newtonian gravitational potential with coupling $G$, kinetic energy, and total energy -/

section EnergySetup

variable {N : ℕ} {E : Type*}

/-- Newtonian gravitational potential $U(q) = G \sum_{a < b} m_a m_b / \|q_a - q_b\|$ with
gravitational constant $G$. -/
noncomputable def gravPotential [NormedAddCommGroup E] (G : ℝ) (m : Fin N → ℝ) (q : Fin N → E) :
    ℝ :=
  G * Dynamics.newtonianPotential m q

/-- Definitional equality for `gravPotential`. -/
lemma gravPotential_def [NormedAddCommGroup E] (G : ℝ) (m : Fin N → ℝ) (q : Fin N → E) :
    gravPotential G m q = G * Dynamics.newtonianPotential m q :=
  rfl

@[simp]
lemma gravPotential_zero_G [NormedAddCommGroup E] (m : Fin N → ℝ) (q : Fin N → E) :
    gravPotential 0 m q = 0 := by
  simp [gravPotential_def]

@[simp]
lemma gravPotential_zero_mass [NormedAddCommGroup E] (G : ℝ) (q : Fin N → E) :
    gravPotential G 0 q = 0 := by
  simp [gravPotential_def]

@[simp]
lemma gravPotential_one [NormedAddCommGroup E] (m : Fin N → ℝ) (q : Fin N → E) :
    gravPotential 1 m q = Dynamics.newtonianPotential m q := by
  simp [gravPotential_def]

@[simp]
lemma gravPotential_neg [NormedAddCommGroup E] (G : ℝ) (m : Fin N → ℝ) (q : Fin N → E) :
    gravPotential G m (-q) = gravPotential G m q := by
  simp [gravPotential_def]

@[simp]
lemma gravPotential_add_const [NormedAddCommGroup E] (G : ℝ) (m : Fin N → ℝ) (q : Fin N → E)
    (c : E) :
    gravPotential G m (fun j ↦ q j + c) = gravPotential G m q := by
  simp [gravPotential_def]

/-- Nonnegativity of `gravPotential` for $G \ge 0$ and nonnegative masses. -/
lemma gravPotential_nonneg [NormedAddCommGroup E] {G : ℝ} (hG : 0 ≤ G) {m : Fin N → ℝ}
    (hm : ∀ a, 0 ≤ m a) (q : Fin N → E) :
    0 ≤ gravPotential G m q :=
  mul_nonneg hG (Dynamics.newtonianPotential_nonneg hm q)

/-- Strict positivity of `gravPotential` for $G > 0$, $N \ge 2$ positive masses, and any
collision-free configuration. -/
theorem gravPotential_pos [NormedAddCommGroup E] {G : ℝ} (hG : 0 < G) {m : Fin N → ℝ}
    (hm : ∀ a, 0 < m a) (hN : 2 ≤ N) {q : Fin N → E} (hq : Dynamics.IsCollisionFree q) :
    0 < gravPotential G m q :=
  mul_pos hG (Dynamics.newtonianPotential_pos hm hN hq)

/-- Degree $-1$ homogeneity of `gravPotential` under positive dilations $q \mapsto r q$ ($r > 0$).
-/
theorem gravPotential_smul [NormedAddCommGroup E] [NormedSpace ℝ E] {r : ℝ} (hr : 0 < r)
    (G : ℝ) (m : Fin N → ℝ) (q : Fin N → E) :
    gravPotential G m (r • q) = r⁻¹ * gravPotential G m q := by
  rw [gravPotential_def, gravPotential_def, Dynamics.newtonianPotential_smul hr]
  ring

/-- Kinetic energy $K(v) = \frac{1}{2} \langle v, v \rangle_M = \frac{1}{2} \sum_a m_a \|v_a\|^2$.
-/
noncomputable def kineticEnergy [NormedAddCommGroup E] [InnerProductSpace ℝ E] (m : Fin N → ℝ)
    (v : Fin N → E) : ℝ :=
  (1 / 2 : ℝ) * Dynamics.massNormSq m v

/-- Definitional equality for `kineticEnergy`. -/
lemma kineticEnergy_def [NormedAddCommGroup E] [InnerProductSpace ℝ E] (m : Fin N → ℝ)
    (v : Fin N → E) :
    kineticEnergy m v = (1 / 2 : ℝ) * Dynamics.massNormSq m v :=
  rfl

@[simp]
lemma kineticEnergy_zero [NormedAddCommGroup E] [InnerProductSpace ℝ E] (m : Fin N → ℝ) :
    kineticEnergy m (0 : Fin N → E) = 0 := by
  simp [kineticEnergy_def]

@[simp]
lemma kineticEnergy_zero_mass [NormedAddCommGroup E] [InnerProductSpace ℝ E] (v : Fin N → E) :
    kineticEnergy 0 v = 0 := by
  simp [kineticEnergy_def]

@[simp]
lemma kineticEnergy_neg [NormedAddCommGroup E] [InnerProductSpace ℝ E] (m : Fin N → ℝ)
    (v : Fin N → E) :
    kineticEnergy m (-v) = kineticEnergy m v := by
  simp [kineticEnergy_def]

/-- Nonnegativity of `kineticEnergy` for nonnegative masses. -/
lemma kineticEnergy_nonneg [NormedAddCommGroup E] [InnerProductSpace ℝ E] {m : Fin N → ℝ}
    (hm : ∀ a, 0 ≤ m a) (v : Fin N → E) :
    0 ≤ kineticEnergy m v :=
  mul_nonneg (by norm_num) (Dynamics.massNormSq_nonneg hm v)

/-- Quadratic scaling $K(c v) = c^2 K(v)$ of kinetic energy. -/
@[simp]
theorem kineticEnergy_smul [NormedAddCommGroup E] [InnerProductSpace ℝ E] (m : Fin N → ℝ) (c : ℝ)
    (v : Fin N → E) :
    kineticEnergy m (c • v) = c ^ 2 * kineticEnergy m v := by
  rw [kineticEnergy_def, kineticEnergy_def, Dynamics.massNormSq_smul]
  ring

/-- Total mechanical energy $E(q, v) = K(v) - U(q)$ of the Newtonian $N$-body system. -/
noncomputable def totalEnergy [NormedAddCommGroup E] [InnerProductSpace ℝ E] (G : ℝ)
    (m : Fin N → ℝ) (q v : Fin N → E) : ℝ :=
  kineticEnergy m v - gravPotential G m q

/-- Definitional equality for `totalEnergy`. -/
lemma totalEnergy_def [NormedAddCommGroup E] [InnerProductSpace ℝ E] (G : ℝ) (m : Fin N → ℝ)
    (q v : Fin N → E) :
    totalEnergy G m q v = kineticEnergy m v - gravPotential G m q :=
  rfl

@[simp]
lemma totalEnergy_zero_vel [NormedAddCommGroup E] [InnerProductSpace ℝ E] (G : ℝ) (m : Fin N → ℝ)
    (q : Fin N → E) :
    totalEnergy G m q 0 = -gravPotential G m q := by
  simp [totalEnergy_def]

@[simp]
lemma totalEnergy_one [NormedAddCommGroup E] [InnerProductSpace ℝ E] (m : Fin N → ℝ)
    (q v : Fin N → E) :
    totalEnergy 1 m q v = Dynamics.newtonianEnergy m q v := by
  rw [totalEnergy_def, kineticEnergy_def, gravPotential_one, Dynamics.newtonianEnergy_def]

end EnergySetup

/-! ### Collision subspaces, binary orthogonal projection, and exact distance formula -/

section CollisionSubspaces

/-- Binary collision subspace $\Delta_{ab} = \{q \in E^N \mid q_a = q_b\}$ where particles $a$
and $b$ coincide. -/
def collisionSubspace (N : ℕ) (E : Type*) [AddCommGroup E] [Module ℝ E] (a b : Fin N) :
    Submodule ℝ (Fin N → E) where
  carrier := {q : Fin N → E | q a = q b}
  zero_mem' := rfl
  add_mem' {q₁ q₂} h₁ h₂ := by
    change q₁ a + q₂ a = q₁ b + q₂ b
    rw [h₁, h₂]
  smul_mem' r {q} h := by
    change r • q a = r • q b
    rw [h]

@[simp]
lemma mem_collisionSubspace_iff {N : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    {a b : Fin N} {q : Fin N → E} :
    q ∈ collisionSubspace N E a b ↔ q a = q b :=
  Iff.rfl

/-- Total collision locus $\Delta = \{q \in E^N \mid \neg \mathrm{IsCollisionFree}\, q\}$ where
at least two distinct particles collide. -/
def collisionLocus (N : ℕ) (E : Type*) : Set (Fin N → E) :=
  {q | ¬ Dynamics.IsCollisionFree q}

/-- Decomposition of the collision locus as the union of binary collision subspaces
$\Delta = \bigcup_{a < b} \Delta_{ab}$. -/
theorem collisionLocus_eq_iUnion {N : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E] :
    collisionLocus N E =
      ⋃ (p : {p : Fin N × Fin N // p.1 < p.2}),
        (collisionSubspace N E p.1.1 p.1.2 : Set (Fin N → E)) := by
  ext q
  simp only [collisionLocus, Dynamics.isCollisionFree_iff, Set.mem_ofPred_eq, not_forall,
    not_not, Set.mem_iUnion, SetLike.mem_coe, mem_collisionSubspace_iff, Subtype.exists,
    Prod.exists]
  constructor
  · rintro ⟨a, b, hab, hq⟩
    rcases lt_or_gt_of_ne hab with hlt | hgt
    · exact ⟨a, b, hlt, hq⟩
    · exact ⟨b, a, hgt, hq.symm⟩
  · rintro ⟨a, b, hlt, hq⟩
    exact ⟨a, b, ne_of_lt hlt, hq⟩

/-- The collision locus is closed in any Hausdorff topological vector space $E^N$. -/
theorem isClosed_collisionLocus {N : ℕ} {E : Type*} [TopologicalSpace E] [T2Space E] :
    IsClosed (collisionLocus N E) := by
  have hcompl : (collisionLocus N E)ᶜ =
      ⋂ (a : Fin N) (b : Fin N), {q : Fin N → E | a ≠ b → q a ≠ q b} := by
    ext q
    simp [collisionLocus, Dynamics.isCollisionFree_iff]
  rw [← isOpen_compl_iff, hcompl]
  refine isOpen_iInter_of_finite fun a ↦ isOpen_iInter_of_finite fun b ↦ ?_
  by_cases hab : a = b
  · simp [hab]
  · simp only [hab, ne_eq, not_false_eq_true, forall_true_left]
    exact isOpen_ne_fun (continuous_apply a) (continuous_apply b)

/-- Center of mass $q_{\mathrm{cm}} = (m_a + m_b)^{-1} (m_a q_a + m_b q_b)$ of particles $a$ and
$b$. -/
noncomputable def pairCenterOfMass {N : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    (m : Fin N → ℝ) (a b : Fin N) (q : Fin N → E) : E :=
  (m a + m b)⁻¹ • (m a • q a + m b • q b)

/-- Orthogonal projection of a configuration $q$ onto the binary collision subspace $\Delta_{ab}$
with respect to the mass inner product, replacing $q_a$ and $q_b$ by their center of mass when
$a \ne b$ and leaving all other particles unchanged. -/
noncomputable def pairProj {N : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    (m : Fin N → ℝ) (a b : Fin N) (q : Fin N → E) : Fin N → E :=
  if a ≠ b then
    fun c ↦ if c = a ∨ c = b then pairCenterOfMass m a b q else q c
  else q

/-- For $a \ne b$, `pairProj m a b q` lies in the binary collision subspace $\Delta_{ab}$. -/
theorem pairProj_mem_collisionSubspace {N : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    (m : Fin N → ℝ) {a b : Fin N} (hab : a ≠ b) (q : Fin N → E) :
    pairProj m a b q ∈ collisionSubspace N E a b := by
  simp [pairProj, hab]

private lemma sub_pairProj_apply_left {N : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    {m : Fin N → ℝ} {a b : Fin N} (hab : a ≠ b) (hM : m a + m b ≠ 0) (q : Fin N → E) :
    (q - pairProj m a b q) a = (m b / (m a + m b)) • (q a - q b) := by
  have hp : pairProj m a b q a = pairCenterOfMass m a b q := by simp [pairProj, hab]
  rw [Pi.sub_apply, hp, pairCenterOfMass]
  apply smul_right_injective E hM
  dsimp only
  rw [smul_sub, smul_inv_smul₀ hM, smul_smul, mul_div_cancel₀ _ hM]
  module

private lemma sub_pairProj_apply_right {N : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    {m : Fin N → ℝ} {a b : Fin N} (hab : a ≠ b) (hM : m a + m b ≠ 0) (q : Fin N → E) :
    (q - pairProj m a b q) b = (-(m a / (m a + m b))) • (q a - q b) := by
  have hp : pairProj m a b q b = pairCenterOfMass m a b q := by simp [pairProj, hab]
  rw [Pi.sub_apply, hp, pairCenterOfMass]
  apply smul_right_injective E hM
  dsimp only
  rw [smul_sub, smul_inv_smul₀ hM, smul_smul, mul_neg, mul_div_cancel₀ _ hM]
  module

private lemma sub_pairProj_apply_other {N : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    (m : Fin N → ℝ) {a b c : Fin N} (hca : c ≠ a) (hcb : c ≠ b) (q : Fin N → E) :
    (q - pairProj m a b q) c = 0 := by
  by_cases hab : a ≠ b
  · have hp : pairProj m a b q c = q c := by simp [pairProj, hab, hca, hcb]
    rw [Pi.sub_apply, hp, sub_self]
  · simp [pairProj, hab]

private lemma sum_fin_univ_two_support {N : ℕ} {a b : Fin N} (hab : a ≠ b) (f : Fin N → ℝ)
    (hf : ∀ c, c ≠ a → c ≠ b → f c = 0) :
    ∑ c : Fin N, f c = f a + f b := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a)]
  have hb_mem : b ∈ Finset.univ.erase a := Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩
  rw [← Finset.add_sum_erase _ _ hb_mem]
  have hrest : ∑ c ∈ (Finset.univ.erase a).erase b, f c = 0 := by
    refine Finset.sum_eq_zero fun c hc ↦ ?_
    simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hc
    exact hf c hc.2 hc.1
  rw [hrest, add_zero]

/-- **Orthogonality to binary collision subspace**: the residual $q - \Pi_{ab}(q)$ is orthogonal
to $\Delta_{ab}$ in the mass inner product. -/
theorem massInner_sub_pairProj_eq_zero {N : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {m : Fin N → ℝ} (hm : ∀ c, 0 < m c) {a b : Fin N} (hab : a ≠ b)
    (q : Fin N → E) {h : Fin N → E} (hh : h ∈ collisionSubspace N E a b) :
    Dynamics.massInner m (q - pairProj m a b q) h = 0 := by
  have hM : m a + m b ≠ 0 := (add_pos (hm a) (hm b)).ne'
  rw [Dynamics.massInner_def, sum_fin_univ_two_support hab]
  · rw [mem_collisionSubspace_iff.mp hh, sub_pairProj_apply_left hab hM,
      sub_pairProj_apply_right hab hM, real_inner_smul_left, real_inner_smul_left]
    ring
  · intro c hca hcb
    rw [sub_pairProj_apply_other m hca hcb, inner_zero_left, mul_zero]

/-- **Norm of the binary collision residual**:
$\|q - \Pi_{ab}(q)\|_M = \sqrt{\frac{m_a m_b}{m_a + m_b}} \|q_a - q_b\|$. -/
theorem massNorm_sub_pairProj {N : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {m : Fin N → ℝ} (hm : ∀ c, 0 < m c) {a b : Fin N} (hab : a ≠ b) (q : Fin N → E) :
    Dynamics.massNorm m (q - pairProj m a b q) =
      Real.sqrt (m a * m b / (m a + m b)) * ‖q a - q b‖ := by
  have ha := hm a
  have hb := hm b
  have hM_pos : 0 < m a + m b := add_pos ha hb
  have hM : m a + m b ≠ 0 := hM_pos.ne'
  have hsq : Dynamics.massNormSq m (q - pairProj m a b q) =
      (m a * m b / (m a + m b)) * ‖q a - q b‖ ^ 2 := by
    rw [Dynamics.massNormSq_eq_sum, sum_fin_univ_two_support hab]
    · have hn1 : ‖(m b / (m a + m b)) • (q a - q b)‖ = (m b / (m a + m b)) * ‖q a - q b‖ := by
        rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      have hn2 : ‖(-(m a / (m a + m b))) • (q a - q b)‖ =
          (m a / (m a + m b)) * ‖q a - q b‖ := by
        rw [norm_smul, norm_neg, Real.norm_of_nonneg (by positivity)]
      rw [sub_pairProj_apply_left hab hM, sub_pairProj_apply_right hab hM, hn1, hn2]
      have hcoef : m a * (m b / (m a + m b)) ^ 2 + m b * (m a / (m a + m b)) ^ 2 =
          m a * m b / (m a + m b) := by
        field_simp [hM]
        ring
      calc m a * ((m b / (m a + m b)) * ‖q a - q b‖) ^ 2 +
            m b * ((m a / (m a + m b)) * ‖q a - q b‖) ^ 2
          = (m a * (m b / (m a + m b)) ^ 2 + m b * (m a / (m a + m b)) ^ 2) *
              ‖q a - q b‖ ^ 2 := by ring
        _ = (m a * m b / (m a + m b)) * ‖q a - q b‖ ^ 2 := by rw [hcoef]
    · intro c hca hcb
      rw [sub_pairProj_apply_other m hca hcb, norm_zero, sq, mul_zero, mul_zero]
  rw [Dynamics.massNorm_def, hsq, Real.sqrt_mul (by positivity), Real.sqrt_sq (norm_nonneg _)]

private lemma massConfig_dist_eq {N : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (m : Fin N → ℝ) (hm : ∀ a, 0 < m a) (q w : Fin N → E) :
    @dist (MassConfig N E) (massNormedAddCommGroup m hm).toDist
      (ofConfig q) (ofConfig w) = Dynamics.massNorm m (q - w) := by
  rw [@dist_eq_norm (MassConfig N E) (massNormedAddCommGroup m hm).toSeminormedAddCommGroup,
    massConfig_norm_eq]
  rfl

private lemma massInfDist_submodule_eq_of_orth {N : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {m : Fin N → ℝ} (hm : ∀ c, 0 < m c) (K : Submodule ℝ (Fin N → E))
    (q s : Fin N → E) (hs : s ∈ K) (horth : ∀ h ∈ K, Dynamics.massInner m (q - s) h = 0) :
    massInfDist m q (K : Set (Fin N → E)) = Dynamics.massNorm m (q - s) := by
  rw [massInfDist_eq_infDist hm]
  refine le_antisymm ?_ ?_
  · exact (@Metric.infDist_le_dist_of_mem (MassConfig N E)
      (massNormedAddCommGroup m hm).toPseudoMetricSpace (ofConfig '' (K : Set (Fin N → E)))
      (ofConfig q) (ofConfig s) ⟨s, hs, rfl⟩).trans_eq (massConfig_dist_eq m hm q s)
  · have hne : (ofConfig '' (K : Set (Fin N → E))).Nonempty :=
      ⟨ofConfig 0, 0, K.zero_mem, rfl⟩
    refine (@Metric.le_infDist (MassConfig N E)
      (massNormedAddCommGroup m hm).toPseudoMetricSpace (ofConfig '' (K : Set (Fin N → E)))
      (ofConfig q) _ hne).mpr ?_
    rintro _ ⟨y, hy, rfl⟩
    rw [massConfig_dist_eq m hm q y, Dynamics.massNorm_def, Dynamics.massNorm_def]
    refine Real.sqrt_le_sqrt ?_
    have hsplit : q - y = (q - s) + (s - y) := by abel
    have hsy : s - y ∈ K := K.sub_mem hs hy
    rw [hsplit, Dynamics.massNormSq_add, horth (s - y) hsy]
    have hnn : 0 ≤ Dynamics.massNormSq m (s - y) :=
      Dynamics.massNormSq_nonneg (fun c ↦ (hm c).le) (s - y)
    linarith

/-- **Exact distance to a binary collision subspace**: for $a \ne b$ and positive masses,
$\mathrm{dist}_M(q, \Delta_{ab}) = \sqrt{\frac{m_a m_b}{m_a + m_b}} \|q_a - q_b\|$. -/
theorem massInfDist_collisionSubspace {N : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {m : Fin N → ℝ} (hm : ∀ c, 0 < m c) {a b : Fin N} (hab : a ≠ b)
    (q : Fin N → E) :
    massInfDist m q (collisionSubspace N E a b : Set (Fin N → E)) =
      Real.sqrt (m a * m b / (m a + m b)) * ‖q a - q b‖ := by
  rw [massInfDist_submodule_eq_of_orth hm (collisionSubspace N E a b) q (pairProj m a b q)
    (pairProj_mem_collisionSubspace m hab q)
    (fun h hh ↦ massInner_sub_pairProj_eq_zero hm hab q hh), massNorm_sub_pairProj hm hab q]

end CollisionSubspaces

/-! ### Bilipschitz potential bounds and distance from the Hill region to collisions -/

section PotentialBounds

/-- Finset of ordered body pairs $(a, b)$ with $a < b$. -/
def pairFinset (N : ℕ) : Finset (Fin N × Fin N) :=
  Finset.univ.filter (fun p : Fin N × Fin N ↦ p.1 < p.2)

lemma pairFinset_nonempty {N : ℕ} (hN : 2 ≤ N) : (pairFinset N).Nonempty :=
  ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), by simp [pairFinset, Fin.mk_lt_mk]⟩

/-- Pairwise coupling weight $\lambda_{ab} = G m_a m_b \sqrt{m_a m_b / (m_a + m_b)}$. -/
noncomputable def pairWeight {N : ℕ} (G : ℝ) (m : Fin N → ℝ) (a b : Fin N) : ℝ :=
  G * m a * m b * Real.sqrt (m a * m b / (m a + m b))

/-- Definitional equality for `pairWeight`. -/
lemma pairWeight_def {N : ℕ} (G : ℝ) (m : Fin N → ℝ) (a b : Fin N) :
    pairWeight G m a b = G * m a * m b * Real.sqrt (m a * m b / (m a + m b)) :=
  rfl

lemma pairWeight_pos {N : ℕ} {G : ℝ} (hG : 0 < G) {m : Fin N → ℝ} (hm : ∀ a, 0 < m a)
    (a b : Fin N) :
    0 < pairWeight G m a b := by
  rw [pairWeight_def]
  have ha := hm a
  have hb := hm b
  positivity

/-- Minimum pairwise coupling weight $\lambda_* = \min_{a < b} \lambda_{ab}$. -/
noncomputable def minPairWeight {N : ℕ} (G : ℝ) (m : Fin N → ℝ) : ℝ :=
  if h : (pairFinset N).Nonempty then
    (pairFinset N).inf' h (fun p ↦ pairWeight G m p.1 p.2)
  else 0

/-- Sum of pairwise coupling weights $\Lambda = \sum_{a < b} \lambda_{ab}$. -/
noncomputable def sumPairWeight {N : ℕ} (G : ℝ) (m : Fin N → ℝ) : ℝ :=
  ∑ p ∈ pairFinset N, pairWeight G m p.1 p.2

/-- Strict positivity of `minPairWeight G m` for $N \ge 2$, $G > 0$, and positive masses. -/
theorem minPairWeight_pos {N : ℕ} (hN : 2 ≤ N) {G : ℝ} (hG : 0 < G) {m : Fin N → ℝ}
    (hm : ∀ a, 0 < m a) :
    0 < minPairWeight G m := by
  have hne := pairFinset_nonempty hN
  simp only [minPairWeight, hne, ↓reduceDIte, Finset.lt_inf'_iff]
  exact fun p _ ↦ pairWeight_pos hG hm p.1 p.2

/-- Strict positivity of `sumPairWeight G m` for $N \ge 2$, $G > 0$, and positive masses. -/
theorem sumPairWeight_pos {N : ℕ} (hN : 2 ≤ N) {G : ℝ} (hG : 0 < G) {m : Fin N → ℝ}
    (hm : ∀ a, 0 < m a) :
    0 < sumPairWeight G m :=
  Finset.sum_pos (fun p _ ↦ pairWeight_pos hG hm p.1 p.2) (pairFinset_nonempty hN)

lemma minPairWeight_le_pairWeight {N : ℕ} {G : ℝ} {m : Fin N → ℝ} {p : Fin N × Fin N}
    (hp : p ∈ pairFinset N) :
    minPairWeight G m ≤ pairWeight G m p.1 p.2 := by
  have hne : (pairFinset N).Nonempty := ⟨p, hp⟩
  simp only [minPairWeight, hne, ↓reduceDIte]
  exact Finset.inf'_le (fun q ↦ pairWeight G m q.1 q.2) hp

private lemma infDist_biUnion_finset {α ι : Type*} [PseudoMetricSpace α] (s : Finset ι)
    (hs : s.Nonempty) (f : ι → Set α) (hf : ∀ i ∈ s, (f i).Nonempty) (x : α) :
    Metric.infDist x (⋃ i ∈ s, f i) = s.inf' hs (fun i ↦ Metric.infDist x (f i)) := by
  refine le_antisymm ?_ ?_
  · rw [Finset.le_inf'_iff]
    intro i hi
    exact Metric.infDist_le_infDist_of_subset (Set.subset_biUnion_of_mem hi) (hf i hi)
  · obtain ⟨i₀, hi₀⟩ := hs
    obtain ⟨y₀, hy₀⟩ := hf i₀ hi₀
    have hunion : (⋃ i ∈ s, f i).Nonempty := ⟨y₀, Set.mem_biUnion hi₀ hy₀⟩
    rw [Metric.le_infDist hunion]
    intro y hy
    rcases Set.mem_iUnion₂.mp hy with ⟨i, hi, hyi⟩
    exact (Finset.inf'_le (fun j ↦ Metric.infDist x (f j)) hi).trans
      (Metric.infDist_le_dist_of_mem hyi)

/-- **Distance to the collision locus as minimum distance to binary collision subspaces**:
for $N \ge 2$ and positive masses,
$\mathrm{dist}_M(q, \Delta) = \min_{a < b} \mathrm{dist}_M(q, \Delta_{ab})$. -/
theorem massInfDist_collisionLocus_eq_inf' {N : ℕ} (hN : 2 ≤ N) {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {m : Fin N → ℝ} (hm : ∀ a, 0 < m a) (q : Fin N → E) :
    massInfDist m q (collisionLocus N E) =
      (pairFinset N).inf' (pairFinset_nonempty hN)
        (fun p ↦ massInfDist m q (collisionSubspace N E p.1 p.2 : Set (Fin N → E))) := by
  have hunion : collisionLocus N E =
      ⋃ p ∈ pairFinset N, (collisionSubspace N E p.1 p.2 : Set (Fin N → E)) := by
    rw [collisionLocus_eq_iUnion, pairFinset]
    ext x
    simp
  rw [massInfDist_eq_infDist hm, hunion, Set.image_iUnion₂]
  rw [@infDist_biUnion_finset (MassConfig N E) _
    (massNormedAddCommGroup m hm).toPseudoMetricSpace (pairFinset N) (pairFinset_nonempty hN)
    (fun p ↦ ofConfig '' (collisionSubspace N E p.1 p.2 : Set (Fin N → E)))
    (fun p _ ↦ ⟨ofConfig 0, 0, (collisionSubspace N E p.1 p.2).zero_mem, rfl⟩)]
  congr 1
  ext p
  exact (massInfDist_eq_infDist hm q (collisionSubspace N E p.1 p.2 : Set (Fin N → E))).symm

private lemma massInfDist_collisionLocus_pos {N : ℕ} (hN : 2 ≤ N) {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {m : Fin N → ℝ} (hm : ∀ a, 0 < m a)
    {q : Fin N → E} (hq : Dynamics.IsCollisionFree q) :
    0 < massInfDist m q (collisionLocus N E) := by
  rw [massInfDist_collisionLocus_eq_inf' hN hm q, Finset.lt_inf'_iff]
  intro p hp
  simp only [pairFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hp
  rw [massInfDist_collisionSubspace hm (ne_of_lt hp) q]
  have ha := hm p.1
  have hb := hm p.2
  have hnorm := hq.norm_sub_pos (ne_of_lt hp)
  positivity

private lemma gravPotential_eq_sum_pairWeight_div {N : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (G : ℝ) {m : Fin N → ℝ} (hm : ∀ a, 0 < m a) {q : Fin N → E}
    (hq : Dynamics.IsCollisionFree q) :
    gravPotential G m q =
      ∑ p ∈ pairFinset N,
        pairWeight G m p.1 p.2 /
          massInfDist m q (collisionSubspace N E p.1 p.2 : Set (Fin N → E)) := by
  rw [gravPotential_def, Dynamics.newtonianPotential_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  simp only [pairFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hp
  rw [massInfDist_collisionSubspace hm (ne_of_lt hp) q, pairWeight_def]
  have ha := hm p.1
  have hb := hm p.2
  have hk_ne : Real.sqrt (m p.1 * m p.2 / (m p.1 + m p.2)) ≠ 0 :=
    (Real.sqrt_pos.mpr (by positivity)).ne'
  have hr_ne : ‖q p.1 - q p.2‖ ≠ 0 := hq.norm_sub_ne_zero (ne_of_lt hp)
  field_simp [hk_ne, hr_ne]

/-- **Lower bilipschitz bound on the gravitational potential**:
$\lambda_* / \mathrm{dist}_M(q, \Delta) \le U(q)$ for any collision-free configuration $q$. -/
theorem minPairWeight_div_le_gravPotential {N : ℕ} (hN : 2 ≤ N) {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {G : ℝ} (hG : 0 < G) {m : Fin N → ℝ}
    (hm : ∀ a, 0 < m a) {q : Fin N → E} (hq : Dynamics.IsCollisionFree q) :
    minPairWeight G m / massInfDist m q (collisionLocus N E) ≤ gravPotential G m q := by
  have hne := pairFinset_nonempty hN
  obtain ⟨p₀, hp₀, hmin⟩ := Finset.exists_mem_eq_inf' hne
    (fun p ↦ massInfDist m q (collisionSubspace N E p.1 p.2 : Set (Fin N → E)))
  have hd_eq : massInfDist m q (collisionLocus N E) =
      massInfDist m q (collisionSubspace N E p₀.1 p₀.2 : Set (Fin N → E)) := by
    rw [massInfDist_collisionLocus_eq_inf' hN hm q, hmin]
  have hd_pos : 0 < massInfDist m q (collisionLocus N E) :=
    massInfDist_collisionLocus_pos hN hm hq
  rw [gravPotential_eq_sum_pairWeight_div G hm hq]
  have hterm_le :
      pairWeight G m p₀.1 p₀.2 /
          massInfDist m q (collisionSubspace N E p₀.1 p₀.2 : Set (Fin N → E)) ≤
        ∑ p ∈ pairFinset N,
          pairWeight G m p.1 p.2 /
            massInfDist m q (collisionSubspace N E p.1 p.2 : Set (Fin N → E)) :=
    Finset.single_le_sum
      (f := fun p : Fin N × Fin N ↦
        pairWeight G m p.1 p.2 /
          massInfDist m q (collisionSubspace N E p.1 p.2 : Set (Fin N → E)))
      (fun p _ ↦ div_nonneg (pairWeight_pos hG hm p.1 p.2).le (massInfDist_nonneg m q _)) hp₀
  refine le_trans ?_ hterm_le
  rw [← hd_eq]
  exact div_le_div_of_nonneg_right (minPairWeight_le_pairWeight hp₀) hd_pos.le

/-- **Upper bilipschitz bound on the gravitational potential**:
$U(q) \le \Lambda / \mathrm{dist}_M(q, \Delta)$ for any collision-free configuration $q$. -/
theorem gravPotential_le_sumPairWeight_div {N : ℕ} (hN : 2 ≤ N) {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {G : ℝ} (hG : 0 < G) {m : Fin N → ℝ}
    (hm : ∀ a, 0 < m a) {q : Fin N → E} (hq : Dynamics.IsCollisionFree q) :
    gravPotential G m q ≤ sumPairWeight G m / massInfDist m q (collisionLocus N E) := by
  have hd_pos : 0 < massInfDist m q (collisionLocus N E) :=
    massInfDist_collisionLocus_pos hN hm hq
  rw [gravPotential_eq_sum_pairWeight_div G hm hq, sumPairWeight, Finset.sum_div]
  refine Finset.sum_le_sum fun p hp ↦ ?_
  have hle : massInfDist m q (collisionLocus N E) ≤
      massInfDist m q (collisionSubspace N E p.1 p.2 : Set (Fin N → E)) := by
    rw [massInfDist_collisionLocus_eq_inf' hN hm q]
    exact Finset.inf'_le _ hp
  exact div_le_div_of_nonneg_left (pairWeight_pos hG hm p.1 p.2).le hd_pos hle

/-- **Lower bilipschitz bound on $1 / U(q)$**:
$\Lambda^{-1} \mathrm{dist}_M(q, \Delta) \le U(q)^{-1}$ for any collision-free configuration $q$.
-/
theorem inv_sumPairWeight_mul_le_inv_gravPotential {N : ℕ} (hN : 2 ≤ N) {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {G : ℝ} (hG : 0 < G) {m : Fin N → ℝ}
    (hm : ∀ a, 0 < m a) {q : Fin N → E} (hq : Dynamics.IsCollisionFree q) :
    (sumPairWeight G m)⁻¹ * massInfDist m q (collisionLocus N E) ≤ (gravPotential G m q)⁻¹ := by
  have hU_pos : 0 < gravPotential G m q := gravPotential_pos hG hm hN hq
  have hL_pos : 0 < sumPairWeight G m := sumPairWeight_pos hN hG hm
  have hd_pos : 0 < massInfDist m q (collisionLocus N E) :=
    massInfDist_collisionLocus_pos hN hm hq
  have hupper := gravPotential_le_sumPairWeight_div hN hG hm hq
  have hmul : gravPotential G m q * massInfDist m q (collisionLocus N E) ≤ sumPairWeight G m :=
    (le_div_iff₀ hd_pos).mp hupper
  rw [inv_mul_eq_div, div_le_iff₀ hL_pos, mul_comm, ← div_eq_mul_inv, le_div_iff₀ hU_pos]
  linarith

/-- **Upper bilipschitz bound on $1 / U(q)$**:
$U(q)^{-1} \le \lambda_*^{-1} \mathrm{dist}_M(q, \Delta)$ for any collision-free configuration $q$.
-/
theorem inv_gravPotential_le_inv_minPairWeight_mul {N : ℕ} (hN : 2 ≤ N) {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {G : ℝ} (hG : 0 < G) {m : Fin N → ℝ}
    (hm : ∀ a, 0 < m a) {q : Fin N → E} (hq : Dynamics.IsCollisionFree q) :
    (gravPotential G m q)⁻¹ ≤ (minPairWeight G m)⁻¹ * massInfDist m q (collisionLocus N E) := by
  have hU_pos : 0 < gravPotential G m q := gravPotential_pos hG hm hN hq
  have hl_pos : 0 < minPairWeight G m := minPairWeight_pos hN hG hm
  have hd_pos : 0 < massInfDist m q (collisionLocus N E) :=
    massInfDist_collisionLocus_pos hN hm hq
  have hlower := minPairWeight_div_le_gravPotential hN hG hm hq
  have hmul : minPairWeight G m ≤ gravPotential G m q * massInfDist m q (collisionLocus N E) :=
    (div_le_iff₀ hd_pos).mp hlower
  rw [inv_mul_eq_div, le_div_iff₀ hl_pos, mul_comm, ← div_eq_mul_inv, div_le_iff₀ hU_pos]
  linarith

/-- **Bounded distance from the unit-energy Hill region to the collision locus**: for $N \ge 2$,
$G > 0$, and positive masses, every configuration $q$ either in collision or satisfying $U(q) \ge 1$
lies within mass distance $\Lambda = \sum_{a < b} \lambda_{ab}$ of the collision locus $\Delta$. -/
theorem massInfDist_collisionLocus_le_sumPairWeight {N : ℕ} (hN : 2 ≤ N) {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {G : ℝ} (hG : 0 < G) {m : Fin N → ℝ}
    (hm : ∀ a, 0 < m a) (q : Fin N → E)
    (hq : ¬ Dynamics.IsCollisionFree q ∨ 1 ≤ gravPotential G m q) :
    massInfDist m q (collisionLocus N E) ≤ sumPairWeight G m := by
  have hL_pos : 0 < sumPairWeight G m := sumPairWeight_pos hN hG hm
  rcases hq with hcoll | hU
  · rw [massInfDist_zero_of_mem m hcoll]
    exact hL_pos.le
  · by_cases hcf : Dynamics.IsCollisionFree q
    · have hbilip := inv_sumPairWeight_mul_le_inv_gravPotential hN hG hm hcf
      have hinv : (gravPotential G m q)⁻¹ ≤ 1 := by
        simpa using inv_anti₀ zero_lt_one hU
      have hle : (sumPairWeight G m)⁻¹ * massInfDist m q (collisionLocus N E) ≤ 1 :=
        hbilip.trans hinv
      calc massInfDist m q (collisionLocus N E)
          = sumPairWeight G m *
              ((sumPairWeight G m)⁻¹ * massInfDist m q (collisionLocus N E)) := by
              rw [← mul_assoc, mul_inv_cancel₀ hL_pos.ne', one_mul]
        _ ≤ sumPairWeight G m * 1 := mul_le_mul_of_nonneg_left hle hL_pos.le
        _ = sumPairWeight G m := mul_one _
    · rw [massInfDist_zero_of_mem m hcf]
      exact hL_pos.le

end PotentialBounds

end Papers.arxiv_2406_05563
