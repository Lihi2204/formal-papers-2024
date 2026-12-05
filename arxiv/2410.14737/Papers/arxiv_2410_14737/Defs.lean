module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alon Drory, "Pair Space in Classical
   Mechanics I. The Three-Body Problem", arXiv:2410.14737 (v1),
   https://arxiv.org/abs/2410.14737. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import PaperLib.Dynamics.NBody.PowerLaw
public import PaperLib.Geometry.DifferentialGeometry.FrenetSerretMatrix

/-!
# Pair Space Foundations and Three-Body Problem Definitions

Foundational definitions and API lemmas for Alon Drory's *Pair Space in Classical Mechanics I.
The Three-Body Problem* (`arXiv:2410.14737v1`):

- Ordered pair and triplet index types (`OrderedPair`, `OrderedTriplet`), extended pair-space
  configurations (`PairConfig`) and Lagrangian states (`PairState`), antisymmetric extension
  `pairVec`, realizability (triangle conditions `IsRealizable`), and forward/inverse maps
  (`pairFromPos`, `posFromPair`).
- Pair and triplet reduced masses (`pairReducedMass`, `tripletReducedMass`), configuration and
  pair-space kinetic energies (`configKineticEnergy`, `pairKineticEnergy`), totally
  antisymmetric Lagrange multipliers (`signedMultiplier`, `multiplierSum`), pair Lagrangian
  (`pairLagrangian`), symmetrized pairwise potential (`symPairPotential`), and triplet force
  residuals (`tripletForceResidual`, `multiplierSumFormula`).
- Three-body cyclic pair definitions (`threeBodyPhi`, `pairEnergy`, `threeBodyPairEnergy`,
  `pairAngMom`, `IsThreeBodyPairSolution`), the $2\pi/3$ rotation matrix `rot120Matrix`, and
  the collinear Euler function `eulerFunc` together with auxiliary functions `boundR` and
  `boundQ`.

## Source correspondence

From `main.tex` (`arXiv:2410.14737v1`):
- Section 2 (Eqs. `pairq`, `centerofmass`, `triangle`, `ri`, `reduced:main`, `kinetic`, `sgn`,
  `lagrangianp`, `jij`, `eqmotionJ`): `OrderedPair`, `OrderedTriplet`, `PairConfig`,
  `PairState`, `pairVec`, `IsRealizable`, `pairFromPos`, `posFromPair`, `pairReducedMass`,
  `tripletReducedMass`, `configKineticEnergy`, `pairKineticEnergy`, `signedMultiplier`,
  `multiplierSum`, `symPairPotential`, `pairLagrangian`, `tripletForceResidual`,
  `multiplierSumFormula`.
- Section 3 (Eqs. `threeb:sub`, `energycon`, `angulmomen`): `threeBodyPhi`, `pairEnergy`,
  `threeBodyPairEnergy`, `pairAngMom`, `IsThreeBodyPairSolution`.
- Section 5 (`rot120Matrix`), Section 6 (Eqs. `Ex`, `Rx`, `Qx`), and Appendix C:
  `rot120Matrix`, `eulerFunc`, `boundR`, `boundQ`.

## Formalization notes

None in definitions; compiled statement discrepancies are tracked in `README.md`
(`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2410_14737

open scoped InnerProductSpace Matrix RealInnerProductSpace

/-- Three-dimensional Euclidean space used for particle positions and cross products. -/
abbrev Space3 : Type := EuclideanSpace ℝ (Fin 3)

/-! ### Ordered pairs, triplets, and pair-space carriers -/

/-- Ordered pair $(i, j)$ with $i < j$ in $\mathrm{Fin}\, N$. -/
abbrev OrderedPair (N : ℕ) : Type := {p : Fin N × Fin N // p.1 < p.2}

/-- Ordered triplet $(i, j, k)$ with $i < j < k$ in $\mathrm{Fin}\, N$. -/
abbrev OrderedTriplet (N : ℕ) : Type :=
  {t : Fin N × Fin N × Fin N // t.1 < t.2.1 ∧ t.2.1 < t.2.2}

/-- Extended pair-space configuration $(\mathbf{R}, \{\mathbf{q}_{ij}\}_{i < j})$ for $N$
particles in $E$, having dimension $\dim(E)\,[1 + N(N-1)/2]$. -/
abbrev PairConfig (N : ℕ) (E : Type*) : Type _ := E × (OrderedPair N → E)

/-- Extended pair-space Lagrangian state $((\mathbf{R}, \mathbf{q}), \boldsymbol{\phi})$
carrying center-of-mass position, pair coordinates, and triplet Lagrange multipliers. -/
abbrev PairState (N : ℕ) (E : Type*) : Type _ := PairConfig N E × (OrderedTriplet N → E)

/-- Canonical ordered pair $(0, 1)$ in $\mathrm{Fin}\, 3$. -/
def pair01 : OrderedPair 3 := ⟨(0, 1), by decide⟩
/-- Canonical ordered pair $(1, 2)$ in $\mathrm{Fin}\, 3$. -/
def pair12 : OrderedPair 3 := ⟨(1, 2), by decide⟩
/-- Canonical ordered pair $(0, 2)$ in $\mathrm{Fin}\, 3$. -/
def pair02 : OrderedPair 3 := ⟨(0, 2), by decide⟩
/-- Canonical ordered triplet $(0, 1, 2)$ in $\mathrm{Fin}\, 3$. -/
def triplet012 : OrderedTriplet 3 := ⟨(0, 1, 2), by decide, by decide⟩

@[simp] lemma pair01_val : pair01.1 = (0, 1) := by rfl
@[simp] lemma pair12_val : pair12.1 = (1, 2) := by rfl
@[simp] lemma pair02_val : pair02.1 = (0, 2) := by rfl
@[simp] lemma triplet012_val : triplet012.1 = (0, 1, 2) := by rfl

section PairCoordinates

variable {N : ℕ} {E : Type*}

/-- Antisymmetric extension of pair-space vectors $\mathbf{q}_{ij}$ to all index pairs
$i, j \in \mathrm{Fin}\, N$, setting $\mathbf{q}_{ji} = -\mathbf{q}_{ij}$ and
$\mathbf{q}_{ii} = 0$. -/
def pairVec [AddCommGroup E] (q : OrderedPair N → E) (i j : Fin N) : E :=
  if h : i < j then q ⟨(i, j), h⟩
  else if h' : j < i then -q ⟨(j, i), h'⟩
  else 0

lemma pairVec_def [AddCommGroup E] (q : OrderedPair N → E) (i j : Fin N) :
    pairVec q i j =
      if h : i < j then q ⟨(i, j), h⟩
      else if h' : j < i then -q ⟨(j, i), h'⟩
      else 0 := by rfl

@[simp, grind =]
lemma pairVec_of_lt [AddCommGroup E] (q : OrderedPair N → E) {i j : Fin N} (h : i < j) :
    pairVec q i j = q ⟨(i, j), h⟩ := by
  simp [pairVec_def, h]

@[simp, grind =]
lemma pairVec_of_gt [AddCommGroup E] (q : OrderedPair N → E) {i j : Fin N} (h : j < i) :
    pairVec q i j = -q ⟨(j, i), h⟩ := by
  simp [pairVec_def, h, not_lt_of_gt h]

@[simp, grind =]
lemma pairVec_self [AddCommGroup E] (q : OrderedPair N → E) (i : Fin N) :
    pairVec q i i = 0 := by
  simp [pairVec_def]

lemma pairVec_swap [AddCommGroup E] (q : OrderedPair N → E) (i j : Fin N) :
    pairVec q j i = -pairVec q i j := by
  rcases lt_trichotomy i j with hij | rfl | hji
  · simp [hij]
  · simp
  · simp [hji]

@[simp, grind =]
lemma pairVec_zero [AddCommGroup E] (i j : Fin N) :
    pairVec (0 : OrderedPair N → E) i j = 0 := by
  simp [pairVec_def]

@[simp, grind =]
lemma pairVec_neg [AddCommGroup E] (q : OrderedPair N → E) (i j : Fin N) :
    pairVec (-q) i j = -pairVec q i j := by
  rcases lt_trichotomy i j with hij | rfl | hji
  · simp [hij]
  · simp
  · simp [hji]

@[simp, grind =]
lemma pairVec_add [AddCommGroup E] (q₁ q₂ : OrderedPair N → E) (i j : Fin N) :
    pairVec (q₁ + q₂) i j = pairVec q₁ i j + pairVec q₂ i j := by
  rcases lt_trichotomy i j with hij | rfl | hji
  · simp [hij]
  · simp
  · simp [hji, add_comm]

@[simp, grind =]
lemma pairVec_sub [AddCommGroup E] (q₁ q₂ : OrderedPair N → E) (i j : Fin N) :
    pairVec (q₁ - q₂) i j = pairVec q₁ i j - pairVec q₂ i j := by
  rw [sub_eq_add_neg, pairVec_add, pairVec_neg, sub_eq_add_neg]

@[simp, grind =]
lemma pairVec_smul [AddCommGroup E] [Module ℝ E] (c : ℝ) (q : OrderedPair N → E) (i j : Fin N) :
    pairVec (c • q) i j = c • pairVec q i j := by
  rcases lt_trichotomy i j with hij | rfl | hji
  · simp [hij]
  · simp
  · simp [hji]

/-- Linear map evaluating the antisymmetric extension `pairVec` at indices $(i, j)$. -/
def pairVecLM [AddCommGroup E] [Module ℝ E] (i j : Fin N) : (OrderedPair N → E) →ₗ[ℝ] E where
  toFun q := pairVec q i j
  map_add' q₁ q₂ := pairVec_add q₁ q₂ i j
  map_smul' c q := pairVec_smul c q i j

@[simp]
lemma pairVecLM_apply [AddCommGroup E] [Module ℝ E] (i j : Fin N) (q : OrderedPair N → E) :
    pairVecLM i j q = pairVec q i j := by rfl

/-- Continuous linear map evaluating `pairVec` at indices $(i, j)$ on a normed space. -/
noncomputable def pairVecCLM [NormedAddCommGroup E] [NormedSpace ℝ E] (i j : Fin N) :
    (OrderedPair N → E) →L[ℝ] E :=
  if h : i < j then ContinuousLinearMap.proj (R := ℝ) (⟨(i, j), h⟩ : OrderedPair N)
  else if h' : j < i then -ContinuousLinearMap.proj (R := ℝ) (⟨(j, i), h'⟩ : OrderedPair N)
  else 0

@[simp]
lemma pairVecCLM_apply [NormedAddCommGroup E] [NormedSpace ℝ E] (i j : Fin N)
    (q : OrderedPair N → E) :
    pairVecCLM i j q = pairVec q i j := by
  rcases lt_trichotomy i j with hij | rfl | hji
  · simp [pairVecCLM, hij]
  · simp [pairVecCLM]
  · simp [pairVecCLM, hji, not_lt_of_gt hji]

/-- A collection of pair coordinates $\{\mathbf{q}_{ij}\}_{i < j}$ is **realizable** if it
satisfies the triangle condition $\mathbf{q}_{ij} + \mathbf{q}_{jk} + \mathbf{q}_{ki} = 0$ for
every triple of distinct indices $(i, j, k)$. -/
def IsRealizable [AddCommGroup E] (q : OrderedPair N → E) : Prop :=
  ∀ i j k : Fin N, i ≠ j → j ≠ k → i ≠ k →
    pairVec q i j + pairVec q j k + pairVec q k i = 0

lemma isRealizable_def [AddCommGroup E] (q : OrderedPair N → E) :
    IsRealizable q = (∀ i j k : Fin N, i ≠ j → j ≠ k → i ≠ k →
      pairVec q i j + pairVec q j k + pairVec q k i = 0) := by rfl

@[simp, grind =]
lemma isRealizable_iff [AddCommGroup E] {q : OrderedPair N → E} :
    IsRealizable q ↔ ∀ i j k : Fin N, i ≠ j → j ≠ k → i ≠ k →
      pairVec q i j + pairVec q j k + pairVec q k i = 0 := by rfl

/-- Unconditional triangle condition `pairVec q i j + pairVec q j k + pairVec q k i = 0` for
arbitrary (not necessarily distinct) indices when `IsRealizable q` holds. -/
lemma IsRealizable.triangle [AddCommGroup E] {q : OrderedPair N → E} (hq : IsRealizable q)
    (i j k : Fin N) : pairVec q i j + pairVec q j k + pairVec q k i = 0 := by
  by_cases hij : i = j
  · subst hij; rw [pairVec_self, zero_add, pairVec_swap, neg_add_cancel]
  by_cases hjk : j = k
  · subst hjk; rw [pairVec_self, add_zero, pairVec_swap, neg_add_cancel]
  by_cases hik : i = k
  · rw [← hik, pairVec_self, add_zero, pairVec_swap, neg_add_cancel]
  exact hq i j k hij hjk hik

/-- Pair coordinates $\mathbf{q}_{ij} = \mathbf{r}_i - \mathbf{r}_j$ induced by particle
positions $\mathbf{r} : \mathrm{Fin}\, N \to E$. -/
def pairFromPos [Sub E] (r : Fin N → E) : OrderedPair N → E :=
  fun p ↦ r p.1.1 - r p.1.2

lemma pairFromPos_def [Sub E] (r : Fin N → E) :
    pairFromPos r = fun p ↦ r p.1.1 - r p.1.2 := by rfl

@[simp, grind =]
lemma pairFromPos_apply [Sub E] (r : Fin N → E) (p : OrderedPair N) :
    pairFromPos r p = r p.1.1 - r p.1.2 := by rfl

@[simp, grind =]
lemma pairVec_pairFromPos [AddCommGroup E] (r : Fin N → E) (i j : Fin N) :
    pairVec (pairFromPos r) i j = r i - r j := by
  rcases lt_trichotomy i j with hij | rfl | hji
  · simp [hij]
  · simp
  · simp [hji]

/-- Particle positions reconstructed from center-of-mass $\mathbf{R}$ and pair coordinates
$\mathbf{q}$ via $\mathbf{r}_i = \mathbf{R} + \sum_{j=1}^N \frac{m_j}{M} \mathbf{q}_{ij}$. -/
noncomputable def posFromPair [AddCommGroup E] [Module ℝ E] (m : Fin N → ℝ) (R : E)
    (q : OrderedPair N → E) (i : Fin N) : E :=
  R + ∑ j : Fin N, (m j / Dynamics.totalMass m) • pairVec q i j

lemma posFromPair_def [AddCommGroup E] [Module ℝ E] (m : Fin N → ℝ) (R : E)
    (q : OrderedPair N → E) :
    posFromPair m R q = fun i ↦ R + ∑ j : Fin N, (m j / Dynamics.totalMass m) • pairVec q i j :=
  by rfl

@[simp, grind =]
lemma posFromPair_apply [AddCommGroup E] [Module ℝ E] (m : Fin N → ℝ) (R : E)
    (q : OrderedPair N → E) (i : Fin N) :
    posFromPair m R q i = R + ∑ j : Fin N, (m j / Dynamics.totalMass m) • pairVec q i j := by rfl

end PairCoordinates

/-! ### Reduced masses, kinetic energy, multipliers, and pair Lagrangian -/

section MassesAndEnergy

variable {N : ℕ}

/-- Pair reduced mass $\mu_{ij} = \frac{m_i m_j}{M}$. -/
noncomputable def pairReducedMass (m : Fin N → ℝ) (i j : Fin N) : ℝ :=
  m i * m j / Dynamics.totalMass m

lemma pairReducedMass_def (m : Fin N → ℝ) (i j : Fin N) :
    pairReducedMass m i j = m i * m j / Dynamics.totalMass m := by rfl

lemma pairReducedMass_comm (m : Fin N → ℝ) (i j : Fin N) :
    pairReducedMass m i j = pairReducedMass m j i := by
  simp only [pairReducedMass_def, mul_comm]

lemma pairReducedMass_pos {m : Fin N → ℝ} (hm : ∀ k, 0 < m k) (hM : 0 < Dynamics.totalMass m)
    (i j : Fin N) : 0 < pairReducedMass m i j :=
  div_pos (mul_pos (hm i) (hm j)) hM

/-- Triplet reduced mass $\mu_{ijk} = \frac{m_i m_j m_k}{M^2}$. -/
noncomputable def tripletReducedMass (m : Fin N → ℝ) (i j k : Fin N) : ℝ :=
  m i * m j * m k / Dynamics.totalMass m ^ 2

lemma tripletReducedMass_def (m : Fin N → ℝ) (i j k : Fin N) :
    tripletReducedMass m i j k = m i * m j * m k / Dynamics.totalMass m ^ 2 := by rfl

lemma tripletReducedMass_pos {m : Fin N → ℝ} (hm : ∀ k, 0 < m k) (hM : 0 < Dynamics.totalMass m)
    (i j k : Fin N) : 0 < tripletReducedMass m i j k :=
  div_pos (mul_pos (mul_pos (hm i) (hm j)) (hm k)) (sq_pos_of_pos hM)

section ConfigKinetic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Total kinetic energy $T = \frac{1}{2} \sum_{i=1}^N m_i \|\dot{\mathbf{r}}_i\|^2$ in
standard configuration space, using `Dynamics.massNormSq`. -/
noncomputable def configKineticEnergy (m : Fin N → ℝ) (v : Fin N → E) : ℝ :=
  (1 / 2 : ℝ) * Dynamics.massNormSq m v

lemma configKineticEnergy_def (m : Fin N → ℝ) (v : Fin N → E) :
    configKineticEnergy m v = (1 / 2 : ℝ) * Dynamics.massNormSq m v := by rfl

lemma configKineticEnergy_eq_sum (m : Fin N → ℝ) (v : Fin N → E) :
    configKineticEnergy m v = (1 / 2 : ℝ) * ∑ i : Fin N, m i * ‖v i‖ ^ 2 := by
  rw [configKineticEnergy_def, Dynamics.massNormSq_eq_sum]

end ConfigKinetic

section PairKinetic

variable {E : Type*} [NormedAddCommGroup E]

/-- Pair-space kinetic energy
$T_\pi = \frac{1}{2} M \|\dot{\mathbf{R}}\|^2 +
\sum_{[i,j]} \frac{1}{2}\mu_{ij}\|\dot{\mathbf{q}}_{ij}\|^2 -
\sum_{[i,j,k]} \frac{1}{2}\mu_{ijk}\|\dot{\mathbf{q}}_{ij} + \dot{\mathbf{q}}_{jk} +
\dot{\mathbf{q}}_{ki}\|^2$. -/
noncomputable def pairKineticEnergy (m : Fin N → ℝ) (Rdot : E) (qdot : OrderedPair N → E) : ℝ :=
  (1 / 2 : ℝ) * Dynamics.totalMass m * ‖Rdot‖ ^ 2 +
    ∑ p : OrderedPair N, (1 / 2 : ℝ) * pairReducedMass m p.1.1 p.1.2 * ‖qdot p‖ ^ 2 -
    ∑ t : OrderedTriplet N,
      (1 / 2 : ℝ) * tripletReducedMass m t.1.1 t.1.2.1 t.1.2.2 *
        ‖pairVec qdot t.1.1 t.1.2.1 + pairVec qdot t.1.2.1 t.1.2.2 +
          pairVec qdot t.1.2.2 t.1.1‖ ^ 2

lemma pairKineticEnergy_def (m : Fin N → ℝ) (Rdot : E) (qdot : OrderedPair N → E) :
    pairKineticEnergy m Rdot qdot =
      (1 / 2 : ℝ) * Dynamics.totalMass m * ‖Rdot‖ ^ 2 +
        ∑ p : OrderedPair N, (1 / 2 : ℝ) * pairReducedMass m p.1.1 p.1.2 * ‖qdot p‖ ^ 2 -
        ∑ t : OrderedTriplet N,
          (1 / 2 : ℝ) * tripletReducedMass m t.1.1 t.1.2.1 t.1.2.2 *
            ‖pairVec qdot t.1.1 t.1.2.1 + pairVec qdot t.1.2.1 t.1.2.2 +
              pairVec qdot t.1.2.2 t.1.1‖ ^ 2 := by rfl

end PairKinetic

end MassesAndEnergy

section MultipliersAndLagrangian

variable {N : ℕ} {E : Type*}

/-- Totally antisymmetric extension $\boldsymbol{\phi}_{ijk}$ of the Lagrange multipliers on
ordered triplets, vanishing whenever two indices coincide. -/
def signedMultiplier [AddCommGroup E] (phi : OrderedTriplet N → E) (i j k : Fin N) : E :=
  if hij : i < j then
    if hjk : j < k then phi ⟨(i, j, k), hij, hjk⟩
    else if hik : i < k then if hkj : k < j then -phi ⟨(i, k, j), hik, hkj⟩ else 0
    else if hki : k < i then phi ⟨(k, i, j), hki, hij⟩
    else 0
  else if hji : j < i then
    if hik : i < k then -phi ⟨(j, i, k), hji, hik⟩
    else if hjk : j < k then if hkj : k < i then phi ⟨(j, k, i), hjk, hkj⟩ else 0
    else if hkj : k < j then -phi ⟨(k, j, i), hkj, hji⟩
    else 0
  else 0

lemma signedMultiplier_def [AddCommGroup E] (phi : OrderedTriplet N → E) (i j k : Fin N) :
    signedMultiplier phi i j k =
      if hij : i < j then
        if hjk : j < k then phi ⟨(i, j, k), hij, hjk⟩
        else if hik : i < k then if hkj : k < j then -phi ⟨(i, k, j), hik, hkj⟩ else 0
        else if hki : k < i then phi ⟨(k, i, j), hki, hij⟩
        else 0
      else if hji : j < i then
        if hik : i < k then -phi ⟨(j, i, k), hji, hik⟩
        else if hjk : j < k then if hkj : k < i then phi ⟨(j, k, i), hjk, hkj⟩ else 0
        else if hkj : k < j then -phi ⟨(k, j, i), hkj, hji⟩
        else 0
      else 0 := by rfl

@[simp, grind =]
lemma signedMultiplier_of_lt_lt [AddCommGroup E] (phi : OrderedTriplet N → E) {i j k : Fin N}
    (hij : i < j) (hjk : j < k) :
    signedMultiplier phi i j k = phi ⟨(i, j, k), hij, hjk⟩ := by
  simp [signedMultiplier_def, hij, hjk]

@[simp]
lemma signedMultiplier_self_left [AddCommGroup E] (phi : OrderedTriplet N → E) (i k : Fin N) :
    signedMultiplier phi i i k = 0 := by
  simp [signedMultiplier_def]

@[simp]
lemma signedMultiplier_self_right [AddCommGroup E] (phi : OrderedTriplet N → E) (i j : Fin N) :
    signedMultiplier phi i j j = 0 := by
  rcases lt_trichotomy i j with hij | rfl | hji
  · simp [signedMultiplier_def, hij]
  · simp
  · simp [signedMultiplier_def, hji, not_lt_of_gt hji]

@[simp]
lemma signedMultiplier_self_outer [AddCommGroup E] (phi : OrderedTriplet N → E) (i j : Fin N) :
    signedMultiplier phi i j i = 0 := by
  rcases lt_trichotomy i j with hij | rfl | hji
  · simp [signedMultiplier_def, hij, not_lt_of_gt hij]
  · simp
  · simp [signedMultiplier_def, hji, lt_asymm hji]

lemma signedMultiplier_swap_left [AddCommGroup E] (phi : OrderedTriplet N → E) (i j k : Fin N) :
    signedMultiplier phi j i k = -signedMultiplier phi i j k := by
  rcases lt_trichotomy i j with hij | rfl | hji
  · rcases lt_trichotomy j k with hjk | rfl | hkj
    · simp [signedMultiplier_def, hij, hjk, not_lt_of_gt hij]
    · simp
    · rcases lt_trichotomy i k with hik | rfl | hki
      · simp [signedMultiplier_def, hij, not_lt_of_gt hkj, hik, hkj, not_lt_of_gt hij]
      · simp
      · simp [signedMultiplier_def, hij, not_lt_of_gt hkj, not_lt_of_gt hki, hki,
          not_lt_of_gt hij]
  · simp
  · rcases lt_trichotomy i k with hik | rfl | hki
    · simp [signedMultiplier_def, not_lt_of_gt hji, hji, hik]
    · simp
    · rcases lt_trichotomy j k with hjk | rfl | hkj
      · simp [signedMultiplier_def, not_lt_of_gt hji, hji, not_lt_of_gt hki, hjk, hki]
      · simp
      · simp [signedMultiplier_def, not_lt_of_gt hji, hji, not_lt_of_gt hki,
          not_lt_of_gt hkj, hkj]

lemma signedMultiplier_swap_right [AddCommGroup E] (phi : OrderedTriplet N → E) (i j k : Fin N) :
    signedMultiplier phi i k j = -signedMultiplier phi i j k := by
  rcases lt_trichotomy j k with hjk | rfl | hkj
  · rcases lt_trichotomy i j with hij | rfl | hji
    · have hik : i < k := lt_trans hij hjk
      simp [signedMultiplier_def, hik, not_lt_of_gt hjk, hij, hjk]
    · simp
    · rcases lt_trichotomy i k with hik | rfl | hki
      · simp [signedMultiplier_def, hik, not_lt_of_gt hjk, not_lt_of_gt hji, hji]
      · simp
      · simp [signedMultiplier_def, not_lt_of_gt hki, hki, not_lt_of_gt hji,
          not_lt_of_gt hjk, hjk, hji]
  · simp
  · rcases lt_trichotomy i k with hik | rfl | hki
    · have hij : i < j := lt_trans hik hkj
      simp [signedMultiplier_def, hik, hkj, hij, not_lt_of_gt hkj]
    · simp
    · rcases lt_trichotomy i j with hij | rfl | hji
      · simp [signedMultiplier_def, not_lt_of_gt hki, hki, hij, not_lt_of_gt hkj]
      · simp
      · simp [signedMultiplier_def, not_lt_of_gt hki, hki, not_lt_of_gt hji, hkj, hji,
          not_lt_of_gt hkj]

lemma signedMultiplier_cycle [AddCommGroup E] (phi : OrderedTriplet N → E) (i j k : Fin N) :
    signedMultiplier phi j k i = signedMultiplier phi i j k := by
  rw [signedMultiplier_swap_right, signedMultiplier_swap_left, neg_neg]

lemma signedMultiplier_swap_outer [AddCommGroup E] (phi : OrderedTriplet N → E) (i j k : Fin N) :
    signedMultiplier phi k j i = -signedMultiplier phi i j k := by
  rw [signedMultiplier_cycle, signedMultiplier_swap_right]

/-- Sum of Lagrange multipliers $\mathbf{J}_{ij} = \sum_{n \neq i, j} \boldsymbol{\phi}_{ijn}$
for any pair $(i, j)$. Since `signedMultiplier phi i j n = 0` for $n \in \{i, j\}$, the full sum
over `Fin N` equals the sum over $n \neq i, j$. -/
def multiplierSum [AddCommGroup E] (phi : OrderedTriplet N → E) (i j : Fin N) : E :=
  ∑ n : Fin N, signedMultiplier phi i j n

lemma multiplierSum_def [AddCommGroup E] (phi : OrderedTriplet N → E) (i j : Fin N) :
    multiplierSum phi i j = ∑ n : Fin N, signedMultiplier phi i j n := by rfl

lemma multiplierSum_swap [AddCommGroup E] (phi : OrderedTriplet N → E) (i j : Fin N) :
    multiplierSum phi j i = -multiplierSum phi i j := by
  rw [multiplierSum_def, multiplierSum_def, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun n _ ↦ signedMultiplier_swap_left phi i j n

@[simp, grind =]
lemma multiplierSum_self [AddCommGroup E] (phi : OrderedTriplet N → E) (i : Fin N) :
    multiplierSum phi i i = 0 := by
  simp [multiplierSum_def]

lemma multiplierSum_eq_sum_filter [AddCommGroup E] (phi : OrderedTriplet N → E) (i j : Fin N) :
    multiplierSum phi i j =
      ∑ n ∈ Finset.univ.filter (fun n ↦ n ≠ i ∧ n ≠ j), signedMultiplier phi i j n := by
  rw [multiplierSum_def, ← Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun n ↦ n ≠ i ∧ n ≠ j)]
  have hzero : ∑ n ∈ Finset.univ.filter (fun n ↦ ¬(n ≠ i ∧ n ≠ j)),
      signedMultiplier phi i j n = 0 := by
    refine Finset.sum_eq_zero fun n hn ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_and_or, not_ne_iff] at hn
    rcases hn with rfl | rfl <;> simp
  rw [hzero, add_zero]

/-- Symmetrized pairwise interaction potential $v_{ij}(\mathbf{q})$ satisfying Newton's third
law symmetry $v_{ji}(-\mathbf{q}) = v_{ij}(\mathbf{q})$. -/
def symPairPotential (v : OrderedPair N → E → ℝ) [Neg E] (i j : Fin N) (x : E) : ℝ :=
  if h : i < j then v ⟨(i, j), h⟩ x
  else if h' : j < i then v ⟨(j, i), h'⟩ (-x)
  else 0

lemma symPairPotential_def (v : OrderedPair N → E → ℝ) [Neg E] (i j : Fin N) (x : E) :
    symPairPotential v i j x =
      if h : i < j then v ⟨(i, j), h⟩ x
      else if h' : j < i then v ⟨(j, i), h'⟩ (-x)
      else 0 := by rfl

@[simp, grind =]
lemma symPairPotential_of_lt (v : OrderedPair N → E → ℝ) [Neg E] {i j : Fin N} (h : i < j)
    (x : E) : symPairPotential v i j x = v ⟨(i, j), h⟩ x := by
  simp [symPairPotential_def, h]

@[simp, grind =]
lemma symPairPotential_of_gt (v : OrderedPair N → E → ℝ) [Neg E] {i j : Fin N} (h : j < i)
    (x : E) : symPairPotential v i j x = v ⟨(j, i), h⟩ (-x) := by
  simp [symPairPotential_def, h, not_lt_of_gt h]

@[simp, grind =]
lemma symPairPotential_self (v : OrderedPair N → E → ℝ) [Neg E] (i : Fin N) (x : E) :
    symPairPotential v i i x = 0 := by
  simp [symPairPotential_def]

lemma symPairPotential_swap (v : OrderedPair N → E → ℝ) [InvolutiveNeg E] (i j : Fin N) (x : E) :
    symPairPotential v j i (-x) = symPairPotential v i j x := by
  rcases lt_trichotomy i j with hij | rfl | hji
  · simp [hij]
  · simp
  · simp [hji]

/-- Pair-space Lagrangian
$L_\pi = T_\pi - \sum_{[i,j]} v_{ij}(\mathbf{q}_{ij}) +
\sum_{[i,j,k]} \langle \boldsymbol{\phi}_{ijk},
\mathbf{q}_{ij} + \mathbf{q}_{jk} + \mathbf{q}_{ki} \rangle$. -/
noncomputable def pairLagrangian [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (m : Fin N → ℝ) (v : OrderedPair N → E → ℝ) (_t : ℝ) (z v_z : PairState N E) : ℝ :=
  pairKineticEnergy m v_z.1.1 v_z.1.2 - ∑ p : OrderedPair N, v p (z.1.2 p) +
    ∑ t : OrderedTriplet N,
      ⟪z.2 t, pairVec z.1.2 t.1.1 t.1.2.1 + pairVec z.1.2 t.1.2.1 t.1.2.2 +
        pairVec z.1.2 t.1.2.2 t.1.1⟫_ℝ

lemma pairLagrangian_def [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (m : Fin N → ℝ) (v : OrderedPair N → E → ℝ) (t : ℝ) (z v_z : PairState N E) :
    pairLagrangian m v t z v_z =
      pairKineticEnergy m v_z.1.1 v_z.1.2 - ∑ p : OrderedPair N, v p (z.1.2 p) +
        ∑ tr : OrderedTriplet N,
          ⟪z.2 tr, pairVec z.1.2 tr.1.1 tr.1.2.1 + pairVec z.1.2 tr.1.2.1 tr.1.2.2 +
            pairVec z.1.2 tr.1.2.2 tr.1.1⟫_ℝ := by rfl

/-- Gradient of the symmetrized pairwise potential $v_{ij}$ at $\mathbf{q}_{ij}$, obtained via
the Riesz isomorphism `(InnerProductSpace.toDual ℝ E).symm` on `fderiv`. -/
noncomputable def symPairForce [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (v : OrderedPair N → E → ℝ) (i j : Fin N) (x : E) : E :=
  (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ (symPairPotential v i j) x)

lemma symPairForce_def [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (v : OrderedPair N → E → ℝ) (i j : Fin N) (x : E) :
    symPairForce v i j x =
      (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ (symPairPotential v i j) x) := by rfl

/-- Triplet force residual
$\mathbf{F}_{ijk} = \mu_{ij}^{-1} \nabla v_{ij}(\mathbf{q}_{ij}) +
\mu_{jk}^{-1} \nabla v_{jk}(\mathbf{q}_{jk}) +
\mu_{ki}^{-1} \nabla v_{ki}(\mathbf{q}_{ki})$. -/
noncomputable def tripletForceResidual [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (m : Fin N → ℝ) (v : OrderedPair N → E → ℝ) (q : OrderedPair N → E)
    (i j k : Fin N) : E :=
  (pairReducedMass m i j)⁻¹ • symPairForce v i j (pairVec q i j) +
    (pairReducedMass m j k)⁻¹ • symPairForce v j k (pairVec q j k) +
    (pairReducedMass m k i)⁻¹ • symPairForce v k i (pairVec q k i)

lemma tripletForceResidual_def [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (m : Fin N → ℝ) (v : OrderedPair N → E → ℝ) (q : OrderedPair N → E)
    (i j k : Fin N) :
    tripletForceResidual m v q i j k =
      (pairReducedMass m i j)⁻¹ • symPairForce v i j (pairVec q i j) +
        (pairReducedMass m j k)⁻¹ • symPairForce v j k (pairVec q j k) +
        (pairReducedMass m k i)⁻¹ • symPairForce v k i (pairVec q k i) := by rfl

/-- Explicit multiplier-sum formula
$\mathbf{J}_{ij} = \mu_{ij} \sum_{k \neq i, j} \frac{m_k}{M} \mathbf{F}_{ijk}$. -/
noncomputable def multiplierSumFormula [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (m : Fin N → ℝ) (v : OrderedPair N → E → ℝ) (q : OrderedPair N → E)
    (i j : Fin N) : E :=
  pairReducedMass m i j •
    ∑ k ∈ Finset.univ.filter (fun k ↦ k ≠ i ∧ k ≠ j),
      (m k / Dynamics.totalMass m) • tripletForceResidual m v q i j k

lemma multiplierSumFormula_def [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (m : Fin N → ℝ) (v : OrderedPair N → E → ℝ) (q : OrderedPair N → E)
    (i j : Fin N) :
    multiplierSumFormula m v q i j =
      pairReducedMass m i j •
        ∑ k ∈ Finset.univ.filter (fun k ↦ k ≠ i ∧ k ≠ j),
          (m k / Dynamics.totalMass m) • tripletForceResidual m v q i j k := by rfl

end MultipliersAndLagrangian

/-! ### Three-body definitions, rotation matrix, and collinear scalar functions -/

section ThreeBodyDefs

/-- Auxiliary multiplier vector $\boldsymbol{\phi}$ in the $n$-power-law three-body problem:
$\boldsymbol{\phi} = n \frac{m_1 m_2 m_3}{M} \left( \frac{\mathbf{q}_{12}}{q_{12}^{n+2}} +
\frac{\mathbf{q}_{23}}{q_{23}^{n+2}} + \frac{\mathbf{q}_{31}}{q_{31}^{n+2}} \right)$. -/
noncomputable def threeBodyPhi (n : ℝ) (m : Fin 3 → ℝ) (q12 q23 q31 : Space3) : Space3 :=
  (n * (m 0 * m 1 * m 2) / Dynamics.totalMass m) •
    ((1 / ‖q12‖ ^ (n + 2)) • q12 + (1 / ‖q23‖ ^ (n + 2)) • q23 +
      (1 / ‖q31‖ ^ (n + 2)) • q31)

lemma threeBodyPhi_def (n : ℝ) (m : Fin 3 → ℝ) (q12 q23 q31 : Space3) :
    threeBodyPhi n m q12 q23 q31 =
      (n * (m 0 * m 1 * m 2) / Dynamics.totalMass m) •
        ((1 / ‖q12‖ ^ (n + 2)) • q12 + (1 / ‖q23‖ ^ (n + 2)) • q23 +
          (1 / ‖q31‖ ^ (n + 2)) • q31) := by rfl

/-- Pairwise energy $e_{ij} = \frac{1}{2}\mu_{ij}\|\dot{\mathbf{q}}_{ij}\|^2 -
\frac{M \mu_{ij}}{\|\mathbf{q}_{ij}\|^n}$. -/
noncomputable def pairEnergy (n M μ : ℝ) (q qdot : Space3) : ℝ :=
  (1 / 2 : ℝ) * μ * ‖qdot‖ ^ 2 - M * μ / ‖q‖ ^ n

lemma pairEnergy_def (n M μ : ℝ) (q qdot : Space3) :
    pairEnergy n M μ q qdot = (1 / 2 : ℝ) * μ * ‖qdot‖ ^ 2 - M * μ / ‖q‖ ^ n := by rfl

/-- Total pair energy $E_\pi = e_{12} + e_{23} + e_{31}$ in the three-body problem. -/
noncomputable def threeBodyPairEnergy (n : ℝ) (m : Fin 3 → ℝ)
    (q12 q23 q31 v12 v23 v31 : Space3) : ℝ :=
  pairEnergy n (Dynamics.totalMass m) (pairReducedMass m 0 1) q12 v12 +
    pairEnergy n (Dynamics.totalMass m) (pairReducedMass m 1 2) q23 v23 +
    pairEnergy n (Dynamics.totalMass m) (pairReducedMass m 2 0) q31 v31

lemma threeBodyPairEnergy_def (n : ℝ) (m : Fin 3 → ℝ) (q12 q23 q31 v12 v23 v31 : Space3) :
    threeBodyPairEnergy n m q12 q23 q31 v12 v23 v31 =
      pairEnergy n (Dynamics.totalMass m) (pairReducedMass m 0 1) q12 v12 +
        pairEnergy n (Dynamics.totalMass m) (pairReducedMass m 1 2) q23 v23 +
        pairEnergy n (Dynamics.totalMass m) (pairReducedMass m 2 0) q31 v31 := by rfl

/-- Pair angular momentum
$\mathbf{L}_{ij} = \mathbf{q}_{ij} \times (\mu_{ij} \dot{\mathbf{q}}_{ij})$. -/
def pairAngMom (μ : ℝ) (q v : Space3) : Space3 :=
  InnerProductGeometry.cross3 q (μ • v)

lemma pairAngMom_def (μ : ℝ) (q v : Space3) :
    pairAngMom μ q v = InnerProductGeometry.cross3 q (μ • v) := by rfl

@[simp]
lemma pairAngMom_apply (μ : ℝ) (q v : Space3) :
    pairAngMom μ q v = μ • InnerProductGeometry.cross3 q v := by
  rw [pairAngMom_def, InnerProductGeometry.cross3_smul_right]

/-- A triple of cyclic relative-position curves $(q_{12}, q_{23}, q_{31})$ on
$I \subseteq \mathbb{R}$ solves the pair-space three-body equations with $r^{-n}$ potential when
all pair separations stay nonzero, the triangle condition $q_{12} + q_{23} + q_{31} = 0$ holds,
and each pair obeys the pair-space equation of motion on $I$. -/
def IsThreeBodyPairSolution (n : ℝ) (m : Fin 3 → ℝ)
    (q12 q23 q31 : ℝ → Space3) (I : Set ℝ) : Prop :=
  ∀ t ∈ I,
    q12 t ≠ 0 ∧ q23 t ≠ 0 ∧ q31 t ≠ 0 ∧
      q12 t + q23 t + q31 t = 0 ∧
      DifferentiableAt ℝ q12 t ∧ DifferentiableAt ℝ q23 t ∧ DifferentiableAt ℝ q31 t ∧
      HasDerivAt (deriv q12)
        (-(n * Dynamics.totalMass m / ‖q12 t‖ ^ (n + 2)) • q12 t +
          (pairReducedMass m 0 1)⁻¹ • threeBodyPhi n m (q12 t) (q23 t) (q31 t)) t ∧
      HasDerivAt (deriv q23)
        (-(n * Dynamics.totalMass m / ‖q23 t‖ ^ (n + 2)) • q23 t +
          (pairReducedMass m 1 2)⁻¹ • threeBodyPhi n m (q12 t) (q23 t) (q31 t)) t ∧
      HasDerivAt (deriv q31)
        (-(n * Dynamics.totalMass m / ‖q31 t‖ ^ (n + 2)) • q31 t +
          (pairReducedMass m 2 0)⁻¹ • threeBodyPhi n m (q12 t) (q23 t) (q31 t)) t

lemma isThreeBodyPairSolution_def (n : ℝ) (m : Fin 3 → ℝ)
    (q12 q23 q31 : ℝ → Space3) (I : Set ℝ) :
    IsThreeBodyPairSolution n m q12 q23 q31 I =
      (∀ t ∈ I,
        q12 t ≠ 0 ∧ q23 t ≠ 0 ∧ q31 t ≠ 0 ∧
          q12 t + q23 t + q31 t = 0 ∧
          DifferentiableAt ℝ q12 t ∧ DifferentiableAt ℝ q23 t ∧ DifferentiableAt ℝ q31 t ∧
          HasDerivAt (deriv q12)
            (-(n * Dynamics.totalMass m / ‖q12 t‖ ^ (n + 2)) • q12 t +
              (pairReducedMass m 0 1)⁻¹ • threeBodyPhi n m (q12 t) (q23 t) (q31 t)) t ∧
          HasDerivAt (deriv q23)
            (-(n * Dynamics.totalMass m / ‖q23 t‖ ^ (n + 2)) • q23 t +
              (pairReducedMass m 1 2)⁻¹ • threeBodyPhi n m (q12 t) (q23 t) (q31 t)) t ∧
          HasDerivAt (deriv q31)
            (-(n * Dynamics.totalMass m / ‖q31 t‖ ^ (n + 2)) • q31 t +
              (pairReducedMass m 2 0)⁻¹ • threeBodyPhi n m (q12 t) (q23 t) (q31 t)) t) :=
  by rfl

lemma isThreeBodyPairSolution_iff {n : ℝ} {m : Fin 3 → ℝ}
    {q12 q23 q31 : ℝ → Space3} {I : Set ℝ} :
    IsThreeBodyPairSolution n m q12 q23 q31 I ↔
      ∀ t ∈ I,
        q12 t ≠ 0 ∧ q23 t ≠ 0 ∧ q31 t ≠ 0 ∧
          q12 t + q23 t + q31 t = 0 ∧
          DifferentiableAt ℝ q12 t ∧ DifferentiableAt ℝ q23 t ∧ DifferentiableAt ℝ q31 t ∧
          HasDerivAt (deriv q12)
            (-(n * Dynamics.totalMass m / ‖q12 t‖ ^ (n + 2)) • q12 t +
              (pairReducedMass m 0 1)⁻¹ • threeBodyPhi n m (q12 t) (q23 t) (q31 t)) t ∧
          HasDerivAt (deriv q23)
            (-(n * Dynamics.totalMass m / ‖q23 t‖ ^ (n + 2)) • q23 t +
              (pairReducedMass m 1 2)⁻¹ • threeBodyPhi n m (q12 t) (q23 t) (q31 t)) t ∧
          HasDerivAt (deriv q31)
            (-(n * Dynamics.totalMass m / ‖q31 t‖ ^ (n + 2)) • q31 t +
              (pairReducedMass m 2 0)⁻¹ • threeBodyPhi n m (q12 t) (q23 t) (q31 t)) t :=
  by rfl

/-- Rotation matrix $\mathfrak{R}$ by $2\pi/3$ in the $xy$-plane. -/
noncomputable def rot120Matrix : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => -(1 / 2 : ℝ)
    | 0, 1 => -(Real.sqrt 3 / 2)
    | 0, 2 => 0
    | 1, 0 => Real.sqrt 3 / 2
    | 1, 1 => -(1 / 2 : ℝ)
    | 1, 2 => 0
    | 2, 0 => 0
    | 2, 1 => 0
    | 2, 2 => 1

lemma rot120Matrix_def :
    rot120Matrix = Matrix.of fun i j ↦
      match i, j with
      | 0, 0 => -(1 / 2 : ℝ)
      | 0, 1 => -(Real.sqrt 3 / 2)
      | 0, 2 => 0
      | 1, 0 => Real.sqrt 3 / 2
      | 1, 1 => -(1 / 2 : ℝ)
      | 1, 2 => 0
      | 2, 0 => 0
      | 2, 1 => 0
      | 2, 2 => 1 := by rfl

@[simp] lemma rot120Matrix_00 : rot120Matrix 0 0 = -(1 / 2 : ℝ) := by rfl
@[simp] lemma rot120Matrix_01 : rot120Matrix 0 1 = -(Real.sqrt 3 / 2) := by rfl
@[simp] lemma rot120Matrix_02 : rot120Matrix 0 2 = 0 := by rfl
@[simp] lemma rot120Matrix_10 : rot120Matrix 1 0 = Real.sqrt 3 / 2 := by rfl
@[simp] lemma rot120Matrix_11 : rot120Matrix 1 1 = -(1 / 2 : ℝ) := by rfl
@[simp] lemma rot120Matrix_12 : rot120Matrix 1 2 = 0 := by rfl
@[simp] lemma rot120Matrix_20 : rot120Matrix 2 0 = 0 := by rfl
@[simp] lemma rot120Matrix_21 : rot120Matrix 2 1 = 0 := by rfl
@[simp] lemma rot120Matrix_22 : rot120Matrix 2 2 = 1 := by rfl

/-- Collinear ratio function
$E(x) = M\left(x - \frac{1}{x^{n+1}}\right) +
(m_1 - m_3 x)\left(1 + \frac{1}{x^{n+1}} - \frac{1}{(1+x)^{n+1}}\right)$
(with $0$-indexed masses $m_0, m_1, m_2$). -/
noncomputable def eulerFunc (n : ℝ) (m : Fin 3 → ℝ) (x : ℝ) : ℝ :=
  Dynamics.totalMass m * (x - 1 / x ^ (n + 1)) +
    (m 0 - m 2 * x) * (1 + 1 / x ^ (n + 1) - 1 / (1 + x) ^ (n + 1))

lemma eulerFunc_def (n : ℝ) (m : Fin 3 → ℝ) (x : ℝ) :
    eulerFunc n m x =
      Dynamics.totalMass m * (x - 1 / x ^ (n + 1)) +
        (m 0 - m 2 * x) * (1 + 1 / x ^ (n + 1) - 1 / (1 + x) ^ (n + 1)) := by rfl

/-- Auxiliary bounding function
$R_k(x) = \frac{M - m_k}{m_k} + \frac{1}{(1+x)^{n+1}} - \frac{1}{x^{n+1}}$. -/
noncomputable def boundR (n : ℝ) (m : Fin 3 → ℝ) (k : Fin 3) (x : ℝ) : ℝ :=
  (Dynamics.totalMass m - m k) / m k + 1 / (1 + x) ^ (n + 1) - 1 / x ^ (n + 1)

lemma boundR_def (n : ℝ) (m : Fin 3 → ℝ) (k : Fin 3) (x : ℝ) :
    boundR n m k x =
      (Dynamics.totalMass m - m k) / m k + 1 / (1 + x) ^ (n + 1) - 1 / x ^ (n + 1) := by rfl

/-- Auxiliary bounding function
$Q_k(x) = 1 - \frac{1}{(1+x)^{n+1}} - \frac{M - m_k}{m_k}\frac{1}{x^{n+1}}$. -/
noncomputable def boundQ (n : ℝ) (m : Fin 3 → ℝ) (k : Fin 3) (x : ℝ) : ℝ :=
  1 - 1 / (1 + x) ^ (n + 1) - ((Dynamics.totalMass m - m k) / m k) * (1 / x ^ (n + 1))

lemma boundQ_def (n : ℝ) (m : Fin 3 → ℝ) (k : Fin 3) (x : ℝ) :
    boundQ n m k x =
      1 - 1 / (1 + x) ^ (n + 1) - ((Dynamics.totalMass m - m k) / m k) * (1 / x ^ (n + 1)) :=
  by rfl

end ThreeBodyDefs

end Papers.arxiv_2410_14737

end
