module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Donghoon Kim, Tomotaka Kuwahara, Keiji
   Saito, "Thermal Area Law in Long-Range Interacting Systems", arXiv:2404.04172 (v3),
   https://arxiv.org/abs/2404.04172, DOI: https://doi.org/10.1103/PhysRevLett.134.020402.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.QuantumEntropy.Bipartite
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import TauCeti.Analysis.CStarAlgebra.QuantumSpin.Interaction

/-!
# Core Definitions for Long-Range Quantum Spin Systems and Thermal Area Law

This module sets up the finite-volume lattice geometry, long-range $k$-local quantum spin
interactions, bipartite Gibbs mutual information, correlation functions, and doubled-Hilbert-space
lifts used in the formalization of Kim–Kuwahara–Saito (*Thermal Area Law in Long-Range Interacting
Systems*, `arXiv:2404.04172v3`, PRL 134, 020402 (2025)).

## Main declarations

- `Papers.«arxiv-2404.04172».Site`, `manhattanDist`, `setDist`, `latticeBox`, `IsLatticeBox`,
  `boundary`: finite $D$-dimensional integer lattice boxes with Manhattan ($\ell_1$) distance.
- `Papers.«arxiv-2404.04172».IsKLocal`, `pairCoupling`, `HasPowerLawDecay`,
  `siteInteractionSum`, `maxSiteDecaySum`: $k$-locality and power-law interaction decay.
- `Papers.«arxiv-2404.04172».bipartiteEquiv`, `bipartiteDensity`, `bipartiteMutualInfo`,
  `corFun`: bipartite density-matrix factorization, quantum mutual information, and correlations.
- `Papers.«arxiv-2404.04172».liftLeft`, `liftRight`, `liftPlus`, `liftMinus`: doubled-space
  lifts `O^{(0)}`, `1 ⊗ O`, `O^{(+)}`, and `O^{(1)}`.

## Source correspondence

`Thermal_area_main.tex` (`v3`):
- Setup (main text & SM Section I `sec2`): `Site`, `manhattanDist`, `setDist`, `boundary`,
  `IsKLocal`, `pairCoupling`, `HasPowerLawDecay`, `bipartiteMutualInfo`, `corFun`.
- Doubled-space operators (SM Section `sec3`, Eq. `def_copy_op`): `liftLeft`, `liftRight`,
  `liftPlus`, `liftMinus`.
-/

public section

noncomputable section

open Matrix
open scoped Kronecker Matrix.Norms.L2Operator

namespace Papers.arxiv_2404_04172

/-! ### Section 1: Lattice Geometry and Distances -/

section LatticeGeometry

/-- Sites of the $D$-dimensional integer lattice $\mathbb{Z}^D$. -/
abbrev Site (D : ℕ) : Type := Fin D → ℤ

/-- Manhattan ($\ell_1$) distance $d_{i,j} = \sum_{r=1}^D |i_r - j_r|$ on $\mathbb{Z}^D$. -/
def manhattanDist {D : ℕ} (i j : Site D) : ℕ :=
  ∑ k : Fin D, (i k - j k).natAbs

/-- Definitional expansion of `manhattanDist`. -/
theorem manhattanDist_def {D : ℕ} (i j : Site D) :
    manhattanDist i j = ∑ k : Fin D, (i k - j k).natAbs := by rfl

@[simp, grind =]
theorem manhattanDist_self {D : ℕ} (i : Site D) : manhattanDist i i = 0 := by
  simp [manhattanDist_def]

theorem manhattanDist_comm {D : ℕ} (i j : Site D) :
    manhattanDist i j = manhattanDist j i := by
  simp only [manhattanDist_def]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [← Int.natAbs_neg, neg_sub]

theorem manhattanDist_eq_zero_iff {D : ℕ} (i j : Site D) :
    manhattanDist i j = 0 ↔ i = j := by
  simp only [manhattanDist_def, Finset.sum_eq_zero_iff, Finset.mem_univ, forall_const,
    Int.natAbs_eq_zero, sub_eq_zero, funext_iff]

theorem manhattanDist_pos_iff {D : ℕ} (i j : Site D) :
    0 < manhattanDist i j ↔ i ≠ j := by
  rw [Nat.pos_iff_ne_zero, ne_eq, manhattanDist_eq_zero_iff]

theorem manhattanDist_triangle {D : ℕ} (i j k : Site D) :
    manhattanDist i k ≤ manhattanDist i j + manhattanDist j k := by
  simp only [manhattanDist_def, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun r _ ↦ ?_
  have h := Int.natAbs_add_le (i r - j r) (j r - k r)
  simpa [sub_add_sub_cancel] using h

@[simp]
theorem manhattanDist_zero_sub {D : ℕ} (i j : Site D) :
    manhattanDist 0 (j - i) = manhattanDist i j := by
  simp only [manhattanDist_def, Pi.zero_apply, Pi.sub_apply, zero_sub, Int.natAbs_neg]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [← Int.natAbs_neg, neg_sub]

@[simp]
theorem manhattanDist_add_right {D : ℕ} (i j v : Site D) :
    manhattanDist (i + v) (j + v) = manhattanDist i j := by
  simp only [manhattanDist_def, Pi.add_apply, add_sub_add_right_eq_sub]

/-- Minimum Manhattan distance $d_{X,Y} = \min_{i \in X,\, j \in Y} d_{i,j}$ between finite site
sets (`0` if either set is empty). -/
def setDist {D : ℕ} (X Y : Finset (Site D)) : ℕ :=
  if h : (X ×ˢ Y).Nonempty then (X ×ˢ Y).inf' h fun p ↦ manhattanDist p.1 p.2 else 0

theorem setDist_def {D : ℕ} (X Y : Finset (Site D)) :
    setDist X Y =
      if h : (X ×ˢ Y).Nonempty then (X ×ˢ Y).inf' h fun p ↦ manhattanDist p.1 p.2 else 0 := by
  rfl

theorem setDist_le {D : ℕ} {X Y : Finset (Site D)} {i j : Site D}
    (hi : i ∈ X) (hj : j ∈ Y) : setDist X Y ≤ manhattanDist i j := by
  have hne : (X ×ˢ Y).Nonempty := ⟨(i, j), Finset.mem_product.mpr ⟨hi, hj⟩⟩
  have hp : (i, j) ∈ X ×ˢ Y := Finset.mem_product.mpr ⟨hi, hj⟩
  rw [setDist_def, dite_eq_left_of_eq_true (eq_true hne)]
  exact Finset.inf'_le (fun p : Site D × Site D ↦ manhattanDist p.1 p.2) hp

theorem exists_mem_eq_setDist {D : ℕ} {X Y : Finset (Site D)}
    (hX : X.Nonempty) (hY : Y.Nonempty) :
    ∃ i ∈ X, ∃ j ∈ Y, manhattanDist i j = setDist X Y := by
  have hne : (X ×ˢ Y).Nonempty := hX.product hY
  obtain ⟨⟨i, j⟩, hij, heq⟩ := Finset.exists_mem_eq_inf' hne fun p : Site D × Site D ↦
    manhattanDist p.1 p.2
  obtain ⟨hi, hj⟩ := Finset.mem_product.mp hij
  refine ⟨i, hi, j, hj, ?_⟩
  rw [setDist_def, dite_eq_left_of_eq_true (eq_true hne), heq]

theorem setDist_eq_zero_of_not_disjoint {D : ℕ} {X Y : Finset (Site D)}
    (h : ¬Disjoint X Y) : setDist X Y = 0 := by
  obtain ⟨x, hxX, hxY⟩ := Finset.not_disjoint_iff.mp h
  exact Nat.eq_zero_of_le_zero ((setDist_le hxX hxY).trans_eq (manhattanDist_self x))

theorem setDist_pos_of_disjoint {D : ℕ} {X Y : Finset (Site D)}
    (hX : X.Nonempty) (hY : Y.Nonempty) (h : Disjoint X Y) : 0 < setDist X Y := by
  obtain ⟨i, hi, j, hj, heq⟩ := exists_mem_eq_setDist hX hY
  rw [← heq, manhattanDist_pos_iff]
  exact fun hij ↦ Finset.disjoint_left.mp h hi (hij ▸ hj)

@[simp]
theorem setDist_singleton {D : ℕ} (i j : Site D) :
    setDist ({i} : Finset (Site D)) ({j} : Finset (Site D)) = manhattanDist i j := by
  have hne : (({i} : Finset (Site D)) ×ˢ ({j} : Finset (Site D))).Nonempty :=
    ⟨(i, j), Finset.mem_product.mpr ⟨Finset.mem_singleton_self i, Finset.mem_singleton_self j⟩⟩
  rw [setDist_def, dite_eq_left_of_eq_true (eq_true hne)]
  simp

theorem setDist_comm {D : ℕ} (X Y : Finset (Site D)) : setDist X Y = setDist Y X := by
  by_cases hX : X.Nonempty
  · by_cases hY : Y.Nonempty
    · refine le_antisymm ?_ ?_
      · obtain ⟨i, hi, j, hj, heq⟩ := exists_mem_eq_setDist hY hX
        rw [← heq, manhattanDist_comm]
        exact setDist_le hj hi
      · obtain ⟨i, hi, j, hj, heq⟩ := exists_mem_eq_setDist hX hY
        rw [← heq, manhattanDist_comm]
        exact setDist_le hj hi
    · rw [Finset.not_nonempty_iff_eq_empty] at hY
      simp [setDist_def, hY]
  · rw [Finset.not_nonempty_iff_eq_empty] at hX
    simp [setDist_def, hX]

/-- Coordinatewise rectangular lattice box $\prod_{r=1}^D [lo_r, hi_r] \cap \mathbb{Z}$. -/
def latticeBox {D : ℕ} (lo hi : Site D) : Finset (Site D) :=
  Fintype.piFinset fun k ↦ Finset.Icc (lo k) (hi k)

theorem latticeBox_def {D : ℕ} (lo hi : Site D) :
    latticeBox lo hi = Fintype.piFinset fun k ↦ Finset.Icc (lo k) (hi k) := by rfl

@[simp, grind =]
theorem mem_latticeBox {D : ℕ} {lo hi x : Site D} :
    x ∈ latticeBox lo hi ↔ ∀ k, lo k ≤ x k ∧ x k ≤ hi k := by
  simp [latticeBox_def]

theorem latticeBox_nonempty_iff {D : ℕ} {lo hi : Site D} :
    (latticeBox lo hi).Nonempty ↔ ∀ k, lo k ≤ hi k := by
  simp [latticeBox_def, Fintype.piFinset_nonempty]

/-- Predicate expressing that `Λ` is a finite $D$-dimensional rectangular lattice box. -/
def IsLatticeBox {D : ℕ} (Λ : Finset (Site D)) : Prop :=
  ∃ lo hi : Site D, Λ = latticeBox lo hi

theorem isLatticeBox_def {D : ℕ} (Λ : Finset (Site D)) :
    IsLatticeBox Λ = ∃ lo hi : Site D, Λ = latticeBox lo hi := by rfl

theorem isLatticeBox_latticeBox {D : ℕ} (lo hi : Site D) :
    IsLatticeBox (latticeBox lo hi) :=
  ⟨lo, hi, rfl⟩

/-- Boundary surface
$\partial A = \{ i \in A \mid \exists j \in \Lambda \setminus A,\ d_{i,j} = 1 \}$
of a subset `A` inside `Λ`. -/
def boundary {D : ℕ} (Λ A : Finset (Site D)) : Finset (Site D) :=
  A.filter fun i ↦ ∃ j ∈ Λ \ A, manhattanDist i j = 1

theorem boundary_def {D : ℕ} (Λ A : Finset (Site D)) :
    boundary Λ A = A.filter fun i ↦ ∃ j ∈ Λ \ A, manhattanDist i j = 1 := by rfl

@[simp, grind =]
theorem mem_boundary {D : ℕ} {Λ A : Finset (Site D)} {i : Site D} :
    i ∈ boundary Λ A ↔ i ∈ A ∧ ∃ j ∈ Λ \ A, manhattanDist i j = 1 := by
  simp [boundary_def]

theorem boundary_subset {D : ℕ} (Λ A : Finset (Site D)) : boundary Λ A ⊆ A :=
  Finset.filter_subset _ A

end LatticeGeometry

/-! ### Section 2: $k$-Local Long-Range Spin Interactions -/

section Interactions

/-- An interaction `Φ` is $k$-local if `Φ Z = 0` whenever `k < Z.card`. -/
def IsKLocal {D : ℕ} {S : Type*} (Φ : TauCeti.QuantumSpin.Interaction ℂ (Site D) S)
    (k : ℕ) : Prop :=
  ∀ Z : Finset (Site D), k < Z.card → Φ Z = 0

theorem isKLocal_def {D : ℕ} {S : Type*}
    (Φ : TauCeti.QuantumSpin.Interaction ℂ (Site D) S) (k : ℕ) :
    IsKLocal Φ k = ∀ Z : Finset (Site D), k < Z.card → Φ Z = 0 := by rfl

theorem IsKLocal.apply_eq_zero {D : ℕ} {S : Type*}
    {Φ : TauCeti.QuantumSpin.Interaction ℂ (Site D) S} {k : ℕ} (hΦ : IsKLocal Φ k)
    {Z : Finset (Site D)} (hZ : k < Z.card) : Φ Z = 0 :=
  hΦ Z hZ

/-- Total operator norm of local interaction terms supported on both `i` and `j`,
$J_{i,j} := \sum_{Z \subseteq \Lambda : Z \ni \{i,j\}} \|h_Z\|$. -/
def pairCoupling {D : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
    (Φ : TauCeti.QuantumSpin.Interaction ℂ (Site D) S) (Λ : Finset (Site D))
    (i j : Site D) : ℝ :=
  ∑ Z ∈ Λ.powerset with i ∈ Z ∧ j ∈ Z, ‖Φ Z‖

theorem pairCoupling_def {D : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
    (Φ : TauCeti.QuantumSpin.Interaction ℂ (Site D) S) (Λ : Finset (Site D))
    (i j : Site D) :
    pairCoupling Φ Λ i j = ∑ Z ∈ Λ.powerset with i ∈ Z ∧ j ∈ Z, ‖Φ Z‖ := by rfl

theorem pairCoupling_nonneg {D : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
    (Φ : TauCeti.QuantumSpin.Interaction ℂ (Site D) S) (Λ : Finset (Site D))
    (i j : Site D) : 0 ≤ pairCoupling Φ Λ i j := by
  rw [pairCoupling_def]
  exact Finset.sum_nonneg fun _ _ ↦ norm_nonneg _

theorem pairCoupling_comm {D : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
    (Φ : TauCeti.QuantumSpin.Interaction ℂ (Site D) S) (Λ : Finset (Site D))
    (i j : Site D) : pairCoupling Φ Λ i j = pairCoupling Φ Λ j i := by
  simp only [pairCoupling_def]
  congr 1
  ext Z
  simp [and_comm]

/-- Power-law decay condition $J_{i,i'} \le g / (1 + d_{i,i'})^\alpha$ for all sites
$i, i' \in \Lambda$. -/
def HasPowerLawDecay {D : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
    (Φ : TauCeti.QuantumSpin.Interaction ℂ (Site D) S) (Λ : Finset (Site D))
    (g α : ℝ) : Prop :=
  ∀ i ∈ Λ, ∀ j ∈ Λ, pairCoupling Φ Λ i j ≤ g / (1 + (manhattanDist i j : ℝ)) ^ α

theorem hasPowerLawDecay_def {D : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
    (Φ : TauCeti.QuantumSpin.Interaction ℂ (Site D) S) (Λ : Finset (Site D))
    (g α : ℝ) :
    HasPowerLawDecay Φ Λ g α =
      ∀ i ∈ Λ, ∀ j ∈ Λ, pairCoupling Φ Λ i j ≤ g / (1 + (manhattanDist i j : ℝ)) ^ α := by
  rfl

theorem HasPowerLawDecay.sum_norm_mem_le {D : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
    {Φ : TauCeti.QuantumSpin.Interaction ℂ (Site D) S} {Λ : Finset (Site D)} {g α : ℝ}
    (hDecay : HasPowerLawDecay Φ Λ g α) {i : Site D} (hi : i ∈ Λ) :
    ∑ Z ∈ Λ.powerset with i ∈ Z, ‖Φ Z‖ ≤ g := by
  have h := hDecay i hi i hi
  simp only [pairCoupling_def, and_self, manhattanDist_self, Nat.cast_zero, add_zero,
    Real.one_rpow, div_one] at h
  exact h

/-- Off-diagonal power-law decay condition $J_{i,i'} \le g / d_{i,i'}^\alpha$ for all distinct
sites $i \neq i'$ in $\Lambda$. -/
def HasOffDiagPowerLawDecay {D : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
    (Φ : TauCeti.QuantumSpin.Interaction ℂ (Site D) S) (Λ : Finset (Site D))
    (g α : ℝ) : Prop :=
  ∀ i ∈ Λ, ∀ j ∈ Λ, i ≠ j → pairCoupling Φ Λ i j ≤ g / (manhattanDist i j : ℝ) ^ α

theorem hasOffDiagPowerLawDecay_def {D : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
    (Φ : TauCeti.QuantumSpin.Interaction ℂ (Site D) S) (Λ : Finset (Site D))
    (g α : ℝ) :
    HasOffDiagPowerLawDecay Φ Λ g α =
      ∀ i ∈ Λ, ∀ j ∈ Λ, i ≠ j → pairCoupling Φ Λ i j ≤ g / (manhattanDist i j : ℝ) ^ α := by
  rfl

theorem HasPowerLawDecay.offDiag {D : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
    {Φ : TauCeti.QuantumSpin.Interaction ℂ (Site D) S} {Λ : Finset (Site D)} {g α : ℝ}
    (hg : 0 ≤ g) (hα : 0 ≤ α) (hDecay : HasPowerLawDecay Φ Λ g α) :
    HasOffDiagPowerLawDecay Φ Λ g α := by
  intro i hi j hj hij
  have hdpos : (0 : ℝ) < manhattanDist i j := by
    exact_mod_cast (manhattanDist_pos_iff i j).mpr hij
  have hpow_le : (manhattanDist i j : ℝ) ^ α ≤ (1 + (manhattanDist i j : ℝ)) ^ α :=
    Real.rpow_le_rpow hdpos.le (by linarith) hα
  exact (hDecay i hi j hj).trans
    (div_le_div_of_nonneg_left hg (Real.rpow_pos_of_pos hdpos α) hpow_le)

/-- Site decay sum $u_i(\Lambda, \alpha) := \sum_{j \in \Lambda} (1 + d_{i,j})^{-\alpha}$. -/
def siteInteractionSum {D : ℕ} (Λ : Finset (Site D)) (α : ℝ) (i : Site D) : ℝ :=
  ∑ j ∈ Λ, (1 + (manhattanDist i j : ℝ)) ^ (-α)

theorem siteInteractionSum_def {D : ℕ} (Λ : Finset (Site D)) (α : ℝ) (i : Site D) :
    siteInteractionSum Λ α i = ∑ j ∈ Λ, (1 + (manhattanDist i j : ℝ)) ^ (-α) := by rfl

theorem one_le_siteInteractionSum {D : ℕ} {Λ : Finset (Site D)} (α : ℝ)
    {i : Site D} (hi : i ∈ Λ) : 1 ≤ siteInteractionSum Λ α i := by
  rw [siteInteractionSum_def]
  calc (1 : ℝ) = (1 + (manhattanDist i i : ℝ)) ^ (-α) := by simp
    _ ≤ ∑ j ∈ Λ, (1 + (manhattanDist i j : ℝ)) ^ (-α) :=
        Finset.single_le_sum (f := fun j ↦ (1 + (manhattanDist i j : ℝ)) ^ (-α))
          (fun j _ ↦ by positivity) hi

/-- Maximum site decay sum $u = \max_{i \in \Lambda} \sum_{j \in \Lambda} (1 + d_{i,j})^{-\alpha}$
on a finite region `Λ` (`0` if `Λ` is empty). -/
def maxSiteDecaySum {D : ℕ} (Λ : Finset (Site D)) (α : ℝ) : ℝ :=
  if h : Λ.Nonempty then Λ.sup' h (siteInteractionSum Λ α) else 0

theorem maxSiteDecaySum_def {D : ℕ} (Λ : Finset (Site D)) (α : ℝ) :
    maxSiteDecaySum Λ α =
      if h : Λ.Nonempty then Λ.sup' h (siteInteractionSum Λ α) else 0 := by rfl

theorem siteInteractionSum_le_maxSiteDecaySum {D : ℕ} {Λ : Finset (Site D)} (α : ℝ)
    {i : Site D} (hi : i ∈ Λ) : siteInteractionSum Λ α i ≤ maxSiteDecaySum Λ α := by
  have hne : Λ.Nonempty := ⟨i, hi⟩
  rw [maxSiteDecaySum_def, dite_eq_left_of_eq_true (eq_true hne)]
  exact Finset.le_sup' (siteInteractionSum Λ α) hi

theorem one_le_maxSiteDecaySum {D : ℕ} {Λ : Finset (Site D)} (α : ℝ)
    (hΛ : Λ.Nonempty) : 1 ≤ maxSiteDecaySum Λ α := by
  obtain ⟨i, hi⟩ := hΛ
  exact (one_le_siteInteractionSum α hi).trans (siteInteractionSum_le_maxSiteDecaySum α hi)

end Interactions

/-! ### Section 3: Bipartite Mutual Information, Correlations, and Doubled-Space Lifts -/

section QuantumBipartite

/-- Identification `{i : Λ // (i : L) ∉ A} ≃ B` for a bipartition `A ⊔ B = Λ`. -/
def complementEquivBipartite {L : Type*} [DecidableEq L] {Λ A B : Finset L}
    (hAB : Disjoint A B) (hUnion : A ∪ B = Λ) :
    {i : Λ // (i : L) ∉ A} ≃ B where
  toFun x := ⟨x.1.1, by
    have hx : (x.1 : L) ∈ A ∪ B := hUnion.symm ▸ x.1.2
    exact (Finset.mem_union.mp hx).resolve_left x.2⟩
  invFun b := ⟨⟨b.1, hUnion ▸ Finset.mem_union_right A b.2⟩,
    Finset.disjoint_right.mp hAB b.2⟩
  left_inv x := by ext; rfl
  right_inv b := by ext; rfl

@[simp]
theorem complementEquivBipartite_apply {L : Type*} [DecidableEq L] {Λ A B : Finset L}
    (hAB : Disjoint A B) (hUnion : A ∪ B = Λ) (x : {i : Λ // (i : L) ∉ A}) :
    ((complementEquivBipartite hAB hUnion x : B) : L) = x.1 := by rfl

@[simp]
theorem complementEquivBipartite_symm_apply {L : Type*} [DecidableEq L] {Λ A B : Finset L}
    (hAB : Disjoint A B) (hUnion : A ∪ B = Λ) (b : B) :
    (((complementEquivBipartite hAB hUnion).symm b).1 : L) = b := by rfl

/-- Configuration splitting `(Λ → S) ≃ (A → S) × (B → S)` for a bipartition `A ⊔ B = Λ`. -/
def bipartiteEquiv {L S : Type*} [DecidableEq L] {Λ A B : Finset L}
    (hAB : Disjoint A B) (hUnion : A ∪ B = Λ) :
    (Λ → S) ≃ (A → S) × (B → S) :=
  have hA : A ⊆ Λ := hUnion ▸ Finset.subset_union_left
  (TauCeti.QuantumSpin.configurationEquiv hA).trans <|
    Equiv.prodCongr (.refl _) (Equiv.arrowCongr (complementEquivBipartite hAB hUnion) (.refl S))

theorem bipartiteEquiv_def {L S : Type*} [DecidableEq L] {Λ A B : Finset L}
    (hAB : Disjoint A B) (hUnion : A ∪ B = Λ) :
    bipartiteEquiv (S := S) hAB hUnion =
      (TauCeti.QuantumSpin.configurationEquiv (hUnion ▸ Finset.subset_union_left)).trans
        (Equiv.prodCongr (.refl _)
          (Equiv.arrowCongr (complementEquivBipartite hAB hUnion) (.refl S))) := by rfl

@[simp]
theorem bipartiteEquiv_apply_fst {L S : Type*} [DecidableEq L] {Λ A B : Finset L}
    (hAB : Disjoint A B) (hUnion : A ∪ B = Λ) (σ : Λ → S) (a : A) :
    (bipartiteEquiv hAB hUnion σ).1 a = σ ⟨a.1, hUnion ▸ Finset.mem_union_left _ a.2⟩ := by
  simp [bipartiteEquiv_def, Finset.restrict₂_def]

@[simp]
theorem bipartiteEquiv_apply_snd {L S : Type*} [DecidableEq L] {Λ A B : Finset L}
    (hAB : Disjoint A B) (hUnion : A ∪ B = Λ) (σ : Λ → S) (b : B) :
    (bipartiteEquiv hAB hUnion σ).2 b = σ ⟨b.1, hUnion ▸ Finset.mem_union_right _ b.2⟩ := by
  rw [bipartiteEquiv_def, Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map_snd,
    Equiv.arrowCongr_apply, Equiv.coe_refl, Function.comp_apply, Function.comp_apply, id_eq,
    TauCeti.QuantumSpin.configurationEquiv_apply_snd]
  exact congrArg σ (Subtype.ext rfl)

theorem bipartiteEquiv_symm_apply_of_mem_left {L S : Type*} [DecidableEq L] {Λ A B : Finset L}
    (hAB : Disjoint A B) (hUnion : A ∪ B = Λ) (p : (A → S) × (B → S)) {i : Λ}
    (hi : (i : L) ∈ A) :
    (bipartiteEquiv hAB hUnion).symm p i = p.1 ⟨i.1, hi⟩ := by
  simp [bipartiteEquiv_def, TauCeti.QuantumSpin.configurationEquiv_symm_apply_of_mem, hi]

theorem bipartiteEquiv_symm_apply_of_mem_right {L S : Type*} [DecidableEq L] {Λ A B : Finset L}
    (hAB : Disjoint A B) (hUnion : A ∪ B = Λ) (p : (A → S) × (B → S)) {i : Λ}
    (hi : (i : L) ∈ B) :
    (bipartiteEquiv hAB hUnion).symm p i = p.2 ⟨i.1, hi⟩ := by
  have hnotA : (i : L) ∉ A := Finset.disjoint_right.mp hAB hi
  rw [bipartiteEquiv_def, Equiv.symm_trans_apply,
    TauCeti.QuantumSpin.configurationEquiv_symm_apply_of_notMem _ _ hnotA,
    Equiv.prodCongr_symm, Equiv.prodCongr_apply, Prod.map_snd, Equiv.arrowCongr_symm,
    Equiv.arrowCongr_apply, Function.comp_apply, Function.comp_apply, Equiv.symm_symm,
    Equiv.refl_symm, Equiv.coe_refl, id_eq]
  exact congrArg p.2 (Subtype.ext rfl)

/-- Reindex a density matrix on `Λ → S` onto the bipartite tensor product `(A → S) × (B → S)`. -/
def bipartiteDensity {L S : Type*} [DecidableEq L] {Λ A B : Finset L}
    (hAB : Disjoint A B) (hUnion : A ∪ B = Λ) (ρ : Matrix (Λ → S) (Λ → S) ℂ) :
    Matrix ((A → S) × (B → S)) ((A → S) × (B → S)) ℂ :=
  ρ.submatrix (bipartiteEquiv hAB hUnion).symm (bipartiteEquiv hAB hUnion).symm

theorem bipartiteDensity_def {L S : Type*} [DecidableEq L] {Λ A B : Finset L}
    (hAB : Disjoint A B) (hUnion : A ∪ B = Λ) (ρ : Matrix (Λ → S) (Λ → S) ℂ) :
    bipartiteDensity hAB hUnion ρ =
      ρ.submatrix (bipartiteEquiv hAB hUnion).symm (bipartiteEquiv hAB hUnion).symm := by rfl

@[simp]
theorem isDensityMatrix_bipartiteDensity {L S : Type*} [DecidableEq L] [Fintype S]
    {Λ A B : Finset L} (hAB : Disjoint A B) (hUnion : A ∪ B = Λ)
    {ρ : Matrix (Λ → S) (Λ → S) ℂ} :
    (bipartiteDensity hAB hUnion ρ).IsDensityMatrix ↔ ρ.IsDensityMatrix := by
  rw [bipartiteDensity_def, Matrix.isDensityMatrix_submatrix_equiv]

/-- Bipartite quantum mutual information
$\mathcal{I}_\rho(A : B) = S(\rho^A) + S(\rho^B) - S(\rho)$
of a quantum state `ρ` on `Λ` with respect to a bipartition `A ⊔ B = Λ`. -/
def bipartiteMutualInfo {L S : Type*} [DecidableEq L] [Fintype S] [DecidableEq S]
    {Λ A B : Finset L} (hAB : Disjoint A B) (hUnion : A ∪ B = Λ)
    (ρ : Matrix (Λ → S) (Λ → S) ℂ) : ℝ :=
  Matrix.quantumMutualInfo (bipartiteDensity hAB hUnion ρ)

theorem bipartiteMutualInfo_def {L S : Type*} [DecidableEq L] [Fintype S] [DecidableEq S]
    {Λ A B : Finset L} (hAB : Disjoint A B) (hUnion : A ∪ B = Λ)
    (ρ : Matrix (Λ → S) (Λ → S) ℂ) :
    bipartiteMutualInfo hAB hUnion ρ =
      Matrix.quantumMutualInfo (bipartiteDensity hAB hUnion ρ) := by
  rfl

/-- Correlation function $\mathrm{Cor}_\rho(O_1, O_2) = \mathrm{tr}(\rho O_1 O_2) -
\mathrm{tr}(\rho O_1)\mathrm{tr}(\rho O_2)$. -/
def corFun {L S : Type*} [DecidableEq L] [Fintype S] (Λ : Finset L)
    (ρ O₁ O₂ : Matrix (Λ → S) (Λ → S) ℂ) : ℂ :=
  (ρ * O₁ * O₂).trace - (ρ * O₁).trace * (ρ * O₂).trace

theorem corFun_def {L S : Type*} [DecidableEq L] [Fintype S] (Λ : Finset L)
    (ρ O₁ O₂ : Matrix (Λ → S) (Λ → S) ℂ) :
    corFun Λ ρ O₁ O₂ = (ρ * O₁ * O₂).trace - (ρ * O₁).trace * (ρ * O₂).trace := by rfl

@[simp]
theorem corFun_smul_left {L S : Type*} [DecidableEq L] [Fintype S] (Λ : Finset L) (c : ℂ)
    (ρ O₁ O₂ : Matrix (Λ → S) (Λ → S) ℂ) :
    corFun Λ ρ (c • O₁) O₂ = c * corFun Λ ρ O₁ O₂ := by
  simp only [corFun_def, mul_smul_comm, smul_mul_assoc, trace_smul, smul_eq_mul]
  ring

@[simp]
theorem corFun_smul_right {L S : Type*} [DecidableEq L] [Fintype S] (Λ : Finset L) (c : ℂ)
    (ρ O₁ O₂ : Matrix (Λ → S) (Λ → S) ℂ) :
    corFun Λ ρ O₁ (c • O₂) = c * corFun Λ ρ O₁ O₂ := by
  simp only [corFun_def, mul_smul_comm, trace_smul, smul_eq_mul]
  ring

/-- Doubled-Hilbert-space lift $O^{(0)} := O \otimes \hat{1}$. -/
def liftLeft {L S : Type*} [DecidableEq S] {Λ : Finset L}
    (O : Matrix (Λ → S) (Λ → S) ℂ) :
    Matrix ((Λ → S) × (Λ → S)) ((Λ → S) × (Λ → S)) ℂ :=
  O ⊗ₖ (1 : Matrix (Λ → S) (Λ → S) ℂ)

/-- Doubled-Hilbert-space right-copy lift $\hat{1} \otimes O$. -/
def liftRight {L S : Type*} [DecidableEq S] {Λ : Finset L}
    (O : Matrix (Λ → S) (Λ → S) ℂ) :
    Matrix ((Λ → S) × (Λ → S)) ((Λ → S) × (Λ → S)) ℂ :=
  (1 : Matrix (Λ → S) (Λ → S) ℂ) ⊗ₖ O

/-- Symmetric doubled-space lift $O^{(+)} := O \otimes \hat{1} + \hat{1} \otimes O$. -/
def liftPlus {L S : Type*} [DecidableEq S] {Λ : Finset L}
    (O : Matrix (Λ → S) (Λ → S) ℂ) :
    Matrix ((Λ → S) × (Λ → S)) ((Λ → S) × (Λ → S)) ℂ :=
  liftLeft O + liftRight O

/-- Antisymmetric doubled-space lift $O^{(1)} := O \otimes \hat{1} - \hat{1} \otimes O$. -/
def liftMinus {L S : Type*} [DecidableEq S] {Λ : Finset L}
    (O : Matrix (Λ → S) (Λ → S) ℂ) :
    Matrix ((Λ → S) × (Λ → S)) ((Λ → S) × (Λ → S)) ℂ :=
  liftLeft O - liftRight O

theorem liftLeft_def {L S : Type*} [DecidableEq S] {Λ : Finset L}
    (O : Matrix (Λ → S) (Λ → S) ℂ) :
    liftLeft O = O ⊗ₖ (1 : Matrix (Λ → S) (Λ → S) ℂ) := by rfl

theorem liftRight_def {L S : Type*} [DecidableEq S] {Λ : Finset L}
    (O : Matrix (Λ → S) (Λ → S) ℂ) :
    liftRight O = (1 : Matrix (Λ → S) (Λ → S) ℂ) ⊗ₖ O := by rfl

theorem liftPlus_def {L S : Type*} [DecidableEq S] {Λ : Finset L}
    (O : Matrix (Λ → S) (Λ → S) ℂ) :
    liftPlus O = liftLeft O + liftRight O := by rfl

theorem liftMinus_def {L S : Type*} [DecidableEq S] {Λ : Finset L}
    (O : Matrix (Λ → S) (Λ → S) ℂ) :
    liftMinus O = liftLeft O - liftRight O := by rfl

@[simp]
theorem liftLeft_zero {L S : Type*} [DecidableEq S] {Λ : Finset L} :
    liftLeft (0 : Matrix (Λ → S) (Λ → S) ℂ) = 0 := by
  simp [liftLeft_def]

@[simp]
theorem liftRight_zero {L S : Type*} [DecidableEq S] {Λ : Finset L} :
    liftRight (0 : Matrix (Λ → S) (Λ → S) ℂ) = 0 := by
  simp [liftRight_def]

@[simp]
theorem liftPlus_zero {L S : Type*} [DecidableEq S] {Λ : Finset L} :
    liftPlus (0 : Matrix (Λ → S) (Λ → S) ℂ) = 0 := by
  simp [liftPlus_def]

@[simp]
theorem liftMinus_zero {L S : Type*} [DecidableEq S] {Λ : Finset L} :
    liftMinus (0 : Matrix (Λ → S) (Λ → S) ℂ) = 0 := by
  simp [liftMinus_def]

@[simp]
theorem liftLeft_add {L S : Type*} [DecidableEq S] {Λ : Finset L}
    (A B : Matrix (Λ → S) (Λ → S) ℂ) :
    liftLeft (A + B) = liftLeft A + liftLeft B := by
  simp [liftLeft_def, Matrix.add_kronecker]

@[simp]
theorem liftRight_add {L S : Type*} [DecidableEq S] {Λ : Finset L}
    (A B : Matrix (Λ → S) (Λ → S) ℂ) :
    liftRight (A + B) = liftRight A + liftRight B := by
  simp [liftRight_def, Matrix.kronecker_add]

@[simp]
theorem liftPlus_add {L S : Type*} [DecidableEq S] {Λ : Finset L}
    (A B : Matrix (Λ → S) (Λ → S) ℂ) :
    liftPlus (A + B) = liftPlus A + liftPlus B := by
  simp only [liftPlus_def, liftLeft_add, liftRight_add]
  abel

@[simp]
theorem liftLeft_smul {L S : Type*} [DecidableEq S] {Λ : Finset L}
    (c : ℂ) (A : Matrix (Λ → S) (Λ → S) ℂ) :
    liftLeft (c • A) = c • liftLeft A := by
  simp [liftLeft_def, Matrix.smul_kronecker]

@[simp]
theorem liftRight_smul {L S : Type*} [DecidableEq S] {Λ : Finset L}
    (c : ℂ) (A : Matrix (Λ → S) (Λ → S) ℂ) :
    liftRight (c • A) = c • liftRight A := by
  simp [liftRight_def, Matrix.kronecker_smul]

@[simp]
theorem liftPlus_smul {L S : Type*} [DecidableEq S] {Λ : Finset L}
    (c : ℂ) (A : Matrix (Λ → S) (Λ → S) ℂ) :
    liftPlus (c • A) = c • liftPlus A := by
  simp [liftPlus_def]

theorem liftLeft_real_smul {L S : Type*} [DecidableEq S] {Λ : Finset L}
    (r : ℝ) (A : Matrix (Λ → S) (Λ → S) ℂ) :
    liftLeft (r • A) = r • liftLeft A := by
  rw [← Complex.coe_smul, liftLeft_smul, Complex.coe_smul]

theorem liftRight_real_smul {L S : Type*} [DecidableEq S]
    {Λ : Finset L} (r : ℝ) (A : Matrix (Λ → S) (Λ → S) ℂ) :
    liftRight (r • A) = r • liftRight A := by
  rw [← Complex.coe_smul, liftRight_smul, Complex.coe_smul]

theorem liftPlus_real_smul {L S : Type*} [DecidableEq S] {Λ : Finset L}
    (r : ℝ) (A : Matrix (Λ → S) (Λ → S) ℂ) :
    liftPlus (r • A) = r • liftPlus A := by
  rw [← Complex.coe_smul, liftPlus_smul, Complex.coe_smul]

theorem commute_liftLeft_liftRight {L S : Type*} [DecidableEq L] [Fintype S] [DecidableEq S]
    {Λ : Finset L} (A B : Matrix (Λ → S) (Λ → S) ℂ) :
    Commute (liftLeft A) (liftRight B) := by
  simp only [Commute, SemiconjBy, liftLeft_def, liftRight_def, ← Matrix.mul_kronecker_mul,
    one_mul, mul_one]

theorem isHermitian_liftPlus {L S : Type*} [DecidableEq S]
    {Λ : Finset L} {A : Matrix (Λ → S) (Λ → S) ℂ} (hA : A.IsHermitian) :
    (liftPlus A).IsHermitian := by
  rw [liftPlus_def, liftLeft_def, liftRight_def]
  have h1 : (A ⊗ₖ (1 : Matrix (Λ → S) (Λ → S) ℂ)).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_kronecker, hA.eq, Matrix.conjTranspose_one]
  have h2 : ((1 : Matrix (Λ → S) (Λ → S) ℂ) ⊗ₖ A).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_kronecker, hA.eq, Matrix.conjTranspose_one]
  exact h1.add h2

end QuantumBipartite

end Papers.arxiv_2404_04172
