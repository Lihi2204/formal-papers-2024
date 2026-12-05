module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrew Suk, Ethan Patrick White, "A note on
   the no-$(d+2)$-on-a-sphere problem", arXiv:2412.02866 (v1), https://arxiv.org/abs/2412.02866v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SetFamily.Shatter
public import Papers.arxiv_2412_02866.Defs

/-!
# Maximal Spherical Set VC-Dimension and Subcube Sphere-Crossing Bounds

This module formalizes the Vapnik--Chervonenkis dimension bound for maximal spherical sets in
$[n]^d$ and the subcube partition sphere-crossing bound for Andrew Suk and Ethan Patrick White,
*"A note on the no-$(d+2)$-on-a-sphere problem"* (`arXiv:2412.02866v1`), under standard Lean
axioms:

1. **Maximal spherical sets (`IsMaximalSphericalSet`, `maximalSphericalFamily`)**: we define
   maximal spherical subsets $A \subseteq [n]^d$ and the set family $\mathcal{S}_{n, d}$ of all
   maximal spherical subsets of $[n]^d$, prove the exact trace characterization
   $A = [n]^d \cap S$ for a positive-radius sphere $S$, and establish nonemptiness via exterior
   spheres.
2. **Geometric non-shattering and VC-dimension bound**: by induction on $d \ge 1$ combining the
   $1$-dimensional two-point sphere bound, affine-independence circumsphere uniqueness, and
   isometric hyperplane slicing via orthonormal bases and orthogonal projection, we prove that no
   $(d + 2)$-element subset $Q \subseteq \mathbb{R}^d$ has every subset $B \subseteq Q$ with
   $\#B \ge 2$ cut out by a sphere (`not_forall_subset_cutOut_by_isSphere`). From this we deduce
   the general sphere-trace VC-dimension bound $\mathrm{vcDim}(\mathcal{A}) \le d + 1$
   (`vcDim_sphereTraceFamily_le`, `vcDim_image_filter_isSphere_le`) and its specialization to
   $\mathcal{S}_{n, d}$ (`vcDim_maximalSphericalFamily_le`), together with exact sharpness
   $\mathrm{vcDim}(\mathcal{S}_{3, 2}) = 3$ (`vcDim_maximalSphericalFamily_two_three`).
3. **Subcube partition and sphere-crossing bound**: we construct the partition of $[n]^d$ into
   $D^d$ subcubes `subcube d n D idx` of side length $n / D$ (`card_subcube`,
   `subcube_subset_latticeCube`, `pairwiseDisjoint_subcube`, `biUnion_subcube_eq_latticeCube`),
   define the crossing relation `CrossesSubcube S Q`, and prove via slab counting and signed
   orthant diagonal-difference chains that for $d \ge 2$ every sphere in $\mathbb{R}^d$ crosses at
   most $(d + 2^d \cdot 4^{d - 1}) D^{d - 1}$ subcubes (`card_crossedSubcubes_le`,
   `card_filter_crossesSubcube_le`, `exists_sphere_crossesSubcube_bound`, and the incidence sum
   corollary `sum_card_filter_crossesSubcube_le`).

## Main declarations

* `Papers.arxiv_2412_02866.IsMaximalSphericalSet`,
  `Papers.arxiv_2412_02866.isMaximalSphericalSet_iff`,
  `Papers.arxiv_2412_02866.maximalSphericalFamily`,
  `Papers.arxiv_2412_02866.mem_maximalSphericalFamily`
* `Papers.arxiv_2412_02866.not_forall_subset_cutOut_by_isSphere`,
  `Papers.arxiv_2412_02866.vcDim_sphereTraceFamily_le`,
  `Papers.arxiv_2412_02866.vcDim_image_filter_isSphere_le`,
  `Papers.arxiv_2412_02866.vcDim_maximalSphericalFamily_le`,
  `Papers.arxiv_2412_02866.vcDim_maximalSphericalFamily_two_three`
* `Papers.arxiv_2412_02866.intSubcube`, `Papers.arxiv_2412_02866.subcube`,
  `Papers.arxiv_2412_02866.card_subcube`,
  `Papers.arxiv_2412_02866.subcube_subset_latticeCube`,
  `Papers.arxiv_2412_02866.pairwiseDisjoint_subcube`,
  `Papers.arxiv_2412_02866.biUnion_subcube_eq_latticeCube`
* `Papers.arxiv_2412_02866.CrossesSubcube`, `Papers.arxiv_2412_02866.crossedSubcubes`,
  `Papers.arxiv_2412_02866.card_crossedSubcubes_le`,
  `Papers.arxiv_2412_02866.card_filter_crossesSubcube_le`,
  `Papers.arxiv_2412_02866.exists_sphere_crossesSubcube_bound`,
  `Papers.arxiv_2412_02866.sum_card_filter_crossesSubcube_le`

## Source correspondence

From `main.tex` (`arXiv:2412.02866v1`):

* Lines 121--122 (maximal spherical subsets of $[n]^d$ and $\mathcal{S}_{n, d}$):
  `IsMaximalSphericalSet`, `isMaximalSphericalSet_iff`, `maximalSphericalFamily`.
* Lemma `\label{sphereVC}` (lines 124--141, VC-dimension of $([n]^d, \mathcal{S}_{n, d})$ is at
  most $d + 1$, and line 263 trace application): `not_forall_subset_cutOut_by_isSphere`,
  `vcDim_sphereTraceFamily_le`, `vcDim_image_filter_isSphere_le`,
  `vcDim_maximalSphericalFamily_le`.
* Lines 219--224 (partition of $[n]^d$ into $D^d$ subcubes $Q_1, \dots, Q_{D^d}$ of cardinality
  $(n / D)^d$): `intSubcube`, `subcube`, `card_subcube`, `subcube_subset_latticeCube`,
  `pairwiseDisjoint_subcube`, `biUnion_subcube_eq_latticeCube`.
* Lines 265--291 (sphere crossing definition, Observation on lines 267--288 that every sphere
  crosses at most $c_5(d) D^{d - 1}$ subcubes, and line 291 sum bound
  $\sum_j |\mathcal{S}_j| = O(D^{d - 1} |\mathcal{S}|)$): `CrossesSubcube`, `crossedSubcubes`,
  `card_crossedSubcubes_le`, `card_filter_crossesSubcube_le`,
  `exists_sphere_crossesSubcube_bound`, `sum_card_filter_crossesSubcube_le`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2412_02866

open scoped Finset

/-! ### 1. Maximal spherical sets of $[n]^d$ and $\mathcal{S}_{n, d}$ -/

/-- A finite subset $A \subseteq [n]^d$ is a maximal spherical set of $[n]^d$ if all points of $A$
lie on a single sphere $S \subset \mathbb{R}^d$ and no point of $[n]^d \setminus A$ can be added to
$A$ while keeping all points on $S$. -/
def IsMaximalSphericalSet (d n : ℕ) (A : Finset (EuclideanSpace ℝ (Fin d))) : Prop :=
  A ⊆ latticeCube d n ∧
    ∃ S : Set (EuclideanSpace ℝ (Fin d)),
      IsSphere d S ∧
        (A : Set (EuclideanSpace ℝ (Fin d))) ⊆ S ∧
        ∀ x ∈ latticeCube d n, x ∉ A →
          ¬ (insert x (A : Set (EuclideanSpace ℝ (Fin d))) ⊆ S)

/-- Definitional unfolding of `IsMaximalSphericalSet`. -/
theorem isMaximalSphericalSet_def (d n : ℕ) (A : Finset (EuclideanSpace ℝ (Fin d))) :
    IsMaximalSphericalSet d n A =
      (A ⊆ latticeCube d n ∧
        ∃ S : Set (EuclideanSpace ℝ (Fin d)),
          IsSphere d S ∧
            (A : Set (EuclideanSpace ℝ (Fin d))) ⊆ S ∧
            ∀ x ∈ latticeCube d n, x ∉ A →
              ¬ (insert x (A : Set (EuclideanSpace ℝ (Fin d))) ⊆ S)) := by
  rfl

/-- Exact trace characterization of maximal spherical sets: $A$ is a maximal spherical set of
$[n]^d$ if and only if $A = [n]^d \cap S$ for some sphere $S \subset \mathbb{R}^d$. -/
@[simp, grind =]
theorem isMaximalSphericalSet_iff {d n : ℕ} {A : Finset (EuclideanSpace ℝ (Fin d))} :
    IsMaximalSphericalSet d n A ↔
      ∃ S : Set (EuclideanSpace ℝ (Fin d)),
        IsSphere d S ∧ ∀ p, p ∈ A ↔ p ∈ latticeCube d n ∧ p ∈ S := by
  rw [isMaximalSphericalSet_def]
  constructor
  · rintro ⟨hAsub, S, hS, hAS, hmax⟩
    refine ⟨S, hS, fun p ↦ ⟨fun hp ↦ ⟨hAsub hp, hAS hp⟩, ?_⟩⟩
    rintro ⟨hpCube, hpS⟩
    by_contra hpA
    exact hmax p hpCube hpA (Set.insert_subset hpS hAS)
  · rintro ⟨S, hS, hiff⟩
    refine ⟨fun p hp ↦ ((hiff p).mp hp).1, S, hS, fun p hp ↦ ((hiff p).mp hp).2, ?_⟩
    intro x hxCube hxA hins
    exact hxA ((hiff x).mpr ⟨hxCube, hins (Set.mem_insert x _)⟩)

/-- Every maximal spherical set of $[n]^d$ is contained in $[n]^d$. -/
theorem IsMaximalSphericalSet.subset_latticeCube {d n : ℕ}
    {A : Finset (EuclideanSpace ℝ (Fin d))} (hA : IsMaximalSphericalSet d n A) :
    A ⊆ latticeCube d n :=
  hA.1

/-- Every non-empty maximal spherical set of $[n]^d$ lies on a sphere. -/
theorem IsMaximalSphericalSet.liesOnSphere {d n : ℕ}
    {A : Finset (EuclideanSpace ℝ (Fin d))} (hA : IsMaximalSphericalSet d n A) :
    LiesOnSphere d A := by
  obtain ⟨S, hS, hiff⟩ := isMaximalSphericalSet_iff.mp hA
  exact liesOnSphere_iff.mpr ⟨S, hS, fun p hp ↦ ((hiff p).mp hp).2⟩

/-- The finite set system $\mathcal{S}_{n, d}$ of all maximal spherical subsets of $[n]^d$. -/
noncomputable def maximalSphericalFamily (d n : ℕ) :
    Finset (Finset (EuclideanSpace ℝ (Fin d))) := by
  classical
  exact (latticeCube d n).powerset.filter (IsMaximalSphericalSet d n)

/-- Definitional unfolding of `maximalSphericalFamily`. -/
theorem maximalSphericalFamily_def (d n : ℕ) :
    maximalSphericalFamily d n =
      @Finset.filter _ (IsMaximalSphericalSet d n) (Classical.decPred _)
        (latticeCube d n).powerset := by
  rfl

/-- Membership characterization for `maximalSphericalFamily`. -/
@[simp, grind =]
theorem mem_maximalSphericalFamily {d n : ℕ} {A : Finset (EuclideanSpace ℝ (Fin d))} :
    A ∈ maximalSphericalFamily d n ↔ IsMaximalSphericalSet d n A := by
  rw [maximalSphericalFamily_def, @Finset.mem_filter, Finset.mem_powerset]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.1, h⟩⟩

/-- The empty set belongs to `maximalSphericalFamily d n` for every $d$ and $n$, witnessed by a
unit sphere disjoint from $[n]^d$. -/
theorem empty_mem_maximalSphericalFamily (d n : ℕ) :
    ∅ ∈ maximalSphericalFamily d n := by
  rw [mem_maximalSphericalFamily, isMaximalSphericalSet_iff]
  let c : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun _ : Fin d ↦ (-2 : ℝ))
  refine ⟨Metric.sphere c 1, isSphere_iff.mpr ⟨c, 1, zero_lt_one, rfl⟩, fun p ↦ ?_⟩
  simp only [Finset.notMem_empty, Metric.mem_sphere, false_iff, not_and]
  intro hpCube hdist
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have hpc : p = c := Subsingleton.elim p c
    rw [hpc, dist_self] at hdist
    norm_num at hdist
  · obtain ⟨x, hx, rfl⟩ := mem_latticeCube.mp hpCube
    let i₀ : Fin d := ⟨0, hd⟩
    have hx1 : (1 : ℝ) ≤ (x i₀ : ℝ) := by exact_mod_cast (mem_intGridCube.mp hx i₀).1
    have hcoord : (3 : ℝ) ^ 2 ≤ ((intToEuclidean d x - c).ofLp i₀) ^ 2 := by
      have hdiff : (3 : ℝ) ≤ (x i₀ : ℝ) - (-2 : ℝ) := by linarith
      have hval : (intToEuclidean d x - c).ofLp i₀ = (x i₀ : ℝ) - (-2 : ℝ) := by simp [c]
      rw [hval]
      nlinarith
    have hsum : (9 : ℝ) ≤ dist (intToEuclidean d x) c ^ 2 := by
      rw [dist_eq_norm, EuclideanSpace.real_norm_sq_eq]
      have hle := Finset.single_le_sum
        (f := fun i : Fin d ↦ ((intToEuclidean d x - c).ofLp i) ^ 2)
        (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i₀)
      linarith
    rw [hdist] at hsum
    norm_num at hsum

/-- `maximalSphericalFamily d n` is always nonempty. -/
theorem maximalSphericalFamily_nonempty (d n : ℕ) :
    (maximalSphericalFamily d n).Nonempty :=
  ⟨∅, empty_mem_maximalSphericalFamily d n⟩

/-! ### 2. Core geometric non-shattering theorem and VC-dimension bounds -/

/-- Orthogonal projection of a sphere onto an affine subspace containing at least two distinct
points of the sphere yields a sphere center inside the subspace with strictly positive slice
radius. -/
private lemma exists_slice_sphere_of_two_mem {d : ℕ}
    {A : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d))}
    {S : Set (EuclideanSpace ℝ (Fin d))} (hS : IsSphere d S)
    {p₁ p₂ : EuclideanSpace ℝ (Fin d)} (hne : p₁ ≠ p₂)
    (hp₁A : p₁ ∈ A) (hp₂A : p₂ ∈ A) (hp₁S : p₁ ∈ S) (hp₂S : p₂ ∈ S) :
    ∃ (c' : EuclideanSpace ℝ (Fin d)) (r' : ℝ),
      c' ∈ A ∧ 0 < r' ∧ ∀ x ∈ A, x ∈ S ↔ dist x c' = r' := by
  obtain ⟨c, r, hr, rfl⟩ := isSphere_iff.mp hS
  let c' : EuclideanSpace ℝ (Fin d) := A.direction.starProjection (c - p₁) + p₁
  have hc'A : c' ∈ A :=
    AffineSubspace.vadd_mem_of_mem_direction (Submodule.starProjection_apply_mem _ _) hp₁A
  have hcc'_orth : c - c' ∈ A.directionᗮ := by
    have hsub : c - c' = (c - p₁) - A.direction.starProjection (c - p₁) := by
      simp only [c']; abel
    rw [hsub]
    exact Submodule.sub_starProjection_mem_orthogonal (c - p₁)
  have hpyth : ∀ x ∈ A, dist x c ^ 2 = dist x c' ^ 2 + dist c c' ^ 2 := by
    intro x hxA
    have hx_dir : x - c' ∈ A.direction := A.vsub_mem_direction hxA hc'A
    have hc'c : c' - c ∈ A.directionᗮ := by simpa using A.directionᗮ.neg_mem hcc'_orth
    have horth : inner ℝ (x - c') (c' - c) = 0 :=
      Submodule.inner_right_of_mem_orthogonal hx_dir hc'c
    have hadd : (x - c') + (c' - c) = x - c := sub_add_sub_cancel x c' c
    rw [dist_eq_norm, dist_eq_norm, dist_comm c c', dist_eq_norm, ← hadd, sq, sq, sq,
      norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth]
  have hp₁_sq : dist p₁ c' ^ 2 + dist c c' ^ 2 = r ^ 2 := by
    rw [← hpyth p₁ hp₁A, Metric.mem_sphere.mp hp₁S]
  have hp₂_sq : dist p₂ c' ^ 2 + dist c c' ^ 2 = r ^ 2 := by
    rw [← hpyth p₂ hp₂A, Metric.mem_sphere.mp hp₂S]
  have hpos : 0 < r ^ 2 - dist c c' ^ 2 := by
    by_contra hle
    have hd₁ : dist p₁ c' = 0 :=
      sq_eq_zero_iff.mp (by linarith [sq_nonneg (dist p₁ c')])
    have hd₂ : dist p₂ c' = 0 :=
      sq_eq_zero_iff.mp (by linarith [sq_nonneg (dist p₂ c')])
    exact hne ((dist_eq_zero.mp hd₁).trans (dist_eq_zero.mp hd₂).symm)
  refine ⟨c', Real.sqrt (r ^ 2 - dist c c' ^ 2), hc'A, Real.sqrt_pos.mpr hpos, ?_⟩
  intro x hxA
  rw [Metric.mem_sphere, ← sq_eq_sq₀ dist_nonneg hr.le,
    ← sq_eq_sq₀ dist_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt hpos.le, hpyth x hxA]
  constructor <;> intro h <;> linarith

/-- **Geometric non-shattering for Euclidean spheres**: for every dimension $d \ge 1$ and every
$(d + 2)$-element subset $Q \subseteq \mathbb{R}^d$, it is impossible for every subset
$B \subseteq Q$ of size at least $2$ to be cut out from $Q$ by a sphere in $\mathbb{R}^d$. -/
theorem not_forall_subset_cutOut_by_isSphere {d : ℕ} (hd : 1 ≤ d)
    {Q : Finset (EuclideanSpace ℝ (Fin d))} (hQ : #Q = d + 2) :
    ¬ (∀ B ⊆ Q, 2 ≤ #B → ∃ S, IsSphere d S ∧ ∀ q ∈ Q, q ∈ B ↔ q ∈ S) := by
  induction d, hd using Nat.le_induction with
  | base =>
    intro hcut
    obtain ⟨S, hS, hQS⟩ := hcut Q Finset.Subset.rfl (by omega)
    have hsub : (Q : Set (EuclideanSpace ℝ (Fin 1))) ⊆ S := fun q hq ↦ (hQS q hq).mp hq
    have hle := card_le_two_of_subset_isSphere_one hS hsub
    omega
  | succ d hd ih =>
    classical
    intro hcut
    obtain ⟨S₀, hS₀, hQS₀_iff⟩ := hcut Q Finset.Subset.rfl (by omega)
    have hQS₀ : (Q : Set (EuclideanSpace ℝ (Fin (d + 1)))) ⊆ S₀ :=
      fun q hq ↦ (hQS₀_iff q hq).mp hq
    by_cases hgen :
        ∀ Q' ⊆ Q, #Q' = d + 2 →
          AffineIndependent ℝ ((↑) : Q' → EuclideanSpace ℝ (Fin (d + 1)))
    · -- Case 1: Q is in general position (every (d + 2)-subset is affinely independent).
      obtain ⟨q₀, hq₀⟩ := Finset.card_pos.mp (by omega : 0 < #Q)
      let Q' : Finset (EuclideanSpace ℝ (Fin (d + 1))) := Q.erase q₀
      have hQ'sub : Q' ⊆ Q := Finset.erase_subset q₀ Q
      have hQ'card : #Q' = d + 2 := by
        rw [Finset.card_erase_of_mem hq₀, hQ]; omega
      obtain ⟨S₁, hS₁, hQ'S₁_iff⟩ := hcut Q' hQ'sub (by omega)
      have hQ'S₀ : (Q' : Set (EuclideanSpace ℝ (Fin (d + 1)))) ⊆ S₀ :=
        Set.Subset.trans (Finset.coe_subset.mpr hQ'sub) hQS₀
      have hQ'S₁ : (Q' : Set (EuclideanSpace ℝ (Fin (d + 1)))) ⊆ S₁ :=
        fun q hq ↦ (hQ'S₁_iff q (hQ'sub hq)).mp hq
      have hSeq : S₀ = S₁ :=
        eq_of_isSphere_of_affineIndependent hQ'card (hgen Q' hQ'sub hQ'card)
          hS₀ hS₁ hQ'S₀ hQ'S₁
      have hq₀S₀ : q₀ ∈ S₀ := hQS₀ hq₀
      have hq₀_not_Q' : q₀ ∉ Q' := Finset.notMem_erase q₀ Q
      exact hq₀_not_Q' ((hQ'S₁_iff q₀ hq₀).mpr (hSeq ▸ hq₀S₀))
    · -- Case 2: Some (d + 2)-subset Q' ⊆ Q lies on a hyperplane A ⊂ ℝ^{d + 1}.
      push Not at hgen
      obtain ⟨Q', hQ'sub, hQ'card, hnot_aff⟩ := hgen
      have hH_lies : LiesOnHyperplane (d + 1) Q' :=
        (not_affineIndependent_iff_liesOnHyperplane (by omega : 1 ≤ d + 1) hQ'card).mp hnot_aff
      obtain ⟨H, hH, hQ'H⟩ := liesOnHyperplane_iff.mp hH_lies
      obtain ⟨A, ⟨p₀, hp₀⟩, hAdim, rfl⟩ := isHyperplane_iff.mp hH
      have hAdim' : Module.finrank ℝ A.direction = d := by omega
      let b : OrthonormalBasis (Fin d) ℝ A.direction :=
        (stdOrthonormalBasis ℝ A.direction).reindex (finCongr hAdim')
      let φ : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] A.direction := b.repr.symm
      let ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin (d + 1)) :=
        fun y ↦ (φ y : EuclideanSpace ℝ (Fin (d + 1))) + p₀
      have hψ_mem : ∀ y, ψ y ∈ A := fun y ↦
        AffineSubspace.vadd_mem_of_mem_direction (φ y).2 hp₀
      have hψ_dist : ∀ y₁ y₂, dist (ψ y₁) (ψ y₂) = dist y₁ y₂ := by
        intro y₁ y₂
        have hsub : ψ y₁ - ψ y₂ = (φ (y₁ - y₂) : EuclideanSpace ℝ (Fin (d + 1))) := by
          simp only [ψ, map_sub, Submodule.coe_sub]; abel
        rw [dist_eq_norm, hsub, Submodule.norm_coe, φ.norm_map, ← dist_eq_norm]
      have hψ_inj : Function.Injective ψ := fun y₁ y₂ h ↦
        dist_eq_zero.mp (by rw [← hψ_dist, h, dist_self])
      let ψEmb : EuclideanSpace ℝ (Fin d) ↪ EuclideanSpace ℝ (Fin (d + 1)) := ⟨ψ, hψ_inj⟩
      let invA : ∀ x : EuclideanSpace ℝ (Fin (d + 1)), x ∈ A → EuclideanSpace ℝ (Fin d) :=
        fun x hx ↦ b.repr ⟨x - p₀, A.vsub_mem_direction hx hp₀⟩
      have hψ_invA : ∀ x (hx : x ∈ A), ψ (invA x hx) = x := by
        intro x hx
        simp only [ψ, φ, invA, LinearIsometryEquiv.symm_apply_apply]
        exact sub_add_cancel x p₀
      let Q'' : Finset (EuclideanSpace ℝ (Fin d)) :=
        Q'.attach.image fun q ↦ invA q.1 (hQ'H q.2)
      have hmap_Q'' : Q''.map ψEmb = Q' := by
        ext x
        simp only [Q'', ψEmb, Finset.mem_map, Finset.mem_image, Finset.mem_attach, true_and,
          Subtype.exists, Function.Embedding.coeFn_mk]
        constructor
        · rintro ⟨_, ⟨q, hq, rfl⟩, rfl⟩
          rw [hψ_invA q (hQ'H hq)]
          exact hq
        · intro hx
          exact ⟨invA x (hQ'H hx), ⟨x, hx, rfl⟩, hψ_invA x (hQ'H hx)⟩
      have hQ''card : #Q'' = d + 2 := by
        rw [← Finset.card_map ψEmb, hmap_Q'', hQ'card]
      refine ih hQ''card fun B'' hB''sub hB''card ↦ ?_
      let B' : Finset (EuclideanSpace ℝ (Fin (d + 1))) := B''.map ψEmb
      have hB'Q' : B' ⊆ Q' := by
        rw [← hmap_Q'']
        exact Finset.map_subset_map.mpr hB''sub
      have hB'Q : B' ⊆ Q := hB'Q'.trans hQ'sub
      have hB'card : 2 ≤ #B' := by simpa [B'] using hB''card
      obtain ⟨S, hS, hBS⟩ := hcut B' hB'Q hB'card
      obtain ⟨p₁, hp₁B', p₂, hp₂B', hpne⟩ := Finset.one_lt_card.mp (by omega : 1 < #B')
      obtain ⟨c', r', hc'A, hr', hslice⟩ :=
        exists_slice_sphere_of_two_mem hS hpne (hQ'H (hB'Q' hp₁B')) (hQ'H (hB'Q' hp₂B'))
          ((hBS p₁ (hB'Q hp₁B')).mp hp₁B') ((hBS p₂ (hB'Q hp₂B')).mp hp₂B')
      let c'' : EuclideanSpace ℝ (Fin d) := invA c' hc'A
      refine ⟨Metric.sphere c'' r', isSphere_iff.mpr ⟨c'', r', hr', rfl⟩, fun y hyQ'' ↦ ?_⟩
      have hψy_Q' : ψ y ∈ Q' := by
        rw [← hmap_Q'']
        exact Finset.mem_map.mpr ⟨y, hyQ'', rfl⟩
      have hψy_B' : y ∈ B'' ↔ ψ y ∈ B' := by
        simp [B', ψEmb]
      rw [hψy_B', hBS (ψ y) (hQ'sub hψy_Q'), hslice (ψ y) (hψ_mem y), Metric.mem_sphere]
      have hc'_eq : c' = ψ c'' := (hψ_invA c' hc'A).symm
      rw [hc'_eq, hψ_dist]

/-- **General sphere-trace VC-dimension bound**: for $d \ge 1$ and any finite ground set
$P \subseteq \mathbb{R}^d$, every finite family $\mathcal{A}$ of subsets of $P$ cut out by spheres
in $\mathbb{R}^d$ has VC-dimension at most $d + 1$. -/
theorem vcDim_sphereTraceFamily_le {d : ℕ} (hd : 1 ≤ d)
    [DecidableEq (EuclideanSpace ℝ (Fin d))]
    (P : Finset (EuclideanSpace ℝ (Fin d)))
    {𝒜 : Finset (Finset (EuclideanSpace ℝ (Fin d)))}
    (h𝒜 : ∀ A ∈ 𝒜, ∃ S, IsSphere d S ∧ ∀ p, p ∈ A ↔ p ∈ P ∧ p ∈ S) :
    𝒜.vcDim ≤ d + 1 := by
  rw [Finset.vcDim]
  refine Finset.sup_le fun Q₀ hQ₀ ↦ ?_
  have hshat₀ : 𝒜.Shatters Q₀ := Finset.mem_shatterer.mp hQ₀
  by_contra hgt
  obtain ⟨Q, hQQ₀, hQcard⟩ :=
    Finset.exists_subset_card_eq (Nat.succ_le_of_lt (Nat.lt_of_not_ge hgt))
  have hshat : 𝒜.Shatters Q := hshat₀.mono_right hQQ₀
  obtain ⟨A₀, hA₀, hQA₀⟩ := hshat.exists_superset
  obtain ⟨_, _, hA₀_iff⟩ := h𝒜 A₀ hA₀
  have hQP : Q ⊆ P := fun q hq ↦ ((hA₀_iff q).mp (hQA₀ hq)).1
  refine not_forall_subset_cutOut_by_isSphere hd hQcard fun B hBQ _ ↦ ?_
  obtain ⟨A, hA, hQA_eq⟩ := hshat hBQ
  obtain ⟨S, hS, hA_iff⟩ := h𝒜 A hA
  refine ⟨S, hS, fun q hq ↦ ?_⟩
  rw [← hQA_eq, Finset.mem_inter, and_iff_right hq, hA_iff q, and_iff_right (hQP hq)]

/-- Incidence-trace specialization of `vcDim_sphereTraceFamily_le`: for $d \ge 1$, any finite point
set $P \subseteq \mathbb{R}^d$, and any finite index set $\mathcal{S}$ of spheres $S_q$ in
$\mathbb{R}^d$, the trace family $\{P \cap S_q \mid q \in \mathcal{S}\}$ has VC-dimension at most
$d + 1$. -/
theorem vcDim_image_filter_isSphere_le {d : ℕ} {β : Type*} (hd : 1 ≤ d)
    [DecidableEq (EuclideanSpace ℝ (Fin d))]
    (P : Finset (EuclideanSpace ℝ (Fin d))) (𝒬 : Finset β)
    (S : β → Set (EuclideanSpace ℝ (Fin d)))
    [∀ q, DecidablePred (· ∈ S q)]
    (hS : ∀ q ∈ 𝒬, IsSphere d (S q)) :
    (𝒬.image fun q ↦ P.filter (· ∈ S q)).vcDim ≤ d + 1 := by
  refine vcDim_sphereTraceFamily_le hd P fun A hA ↦ ?_
  rcases Finset.mem_image.mp hA with ⟨q, hq, rfl⟩
  exact ⟨S q, hS q hq, fun p ↦ Finset.mem_filter⟩

/-- For every $d \ge 1$ and every `[DecidableEq (EuclideanSpace ℝ (Fin d))]` instance, the
VC-dimension of `maximalSphericalFamily d n` is at most $d + 1$. -/
theorem vcDim_maximalSphericalFamily_le_of_one_le {d n : ℕ} (hd : 1 ≤ d)
    [DecidableEq (EuclideanSpace ℝ (Fin d))] :
    (maximalSphericalFamily d n).vcDim ≤ d + 1 :=
  vcDim_sphereTraceFamily_le hd (latticeCube d n) fun _ hA ↦
    isMaximalSphericalSet_iff.mp (mem_maximalSphericalFamily.mp hA)

/-- For $d \ge 2$, the Vapnik--Chervonenkis dimension of the maximal spherical set system
$([n]^d, \mathcal{S}_{n, d})$ is at most $d + 1$. -/
theorem vcDim_maximalSphericalFamily_le {d n : ℕ} (hd : 2 ≤ d) :
    @Finset.vcDim _ (Classical.decEq _) (maximalSphericalFamily d n) ≤ d + 1 :=
  @vcDim_maximalSphericalFamily_le_of_one_le d n (by omega) (Classical.decEq _)

/-! ### 3. Sharpness benchmark on $[3]^2$: $\mathrm{vcDim}(\mathcal{S}_{3, 2}) = 3$ -/

private lemma intToEuclidean_vec2_ne {x y : Fin 2 → ℤ} (h : ∃ i : Fin 2, x i ≠ y i) :
    intToEuclidean 2 x ≠ intToEuclidean 2 y := by
  obtain ⟨i, hi⟩ := h
  exact fun heq ↦ hi (congr_fun (intToEuclidean_injective 2 heq) i)

private lemma mem_sphere_vec2_iff {x : Fin 2 → ℤ} {cx cy rsq : ℝ} (hr : 0 < rsq) :
    intToEuclidean 2 x ∈
        Metric.sphere (WithLp.toLp 2 ![cx, cy]) (Real.sqrt rsq) ↔
      ((x 0 : ℝ) - cx) ^ 2 + ((x 1 : ℝ) - cy) ^ 2 = rsq := by
  have hsqrt : 0 < Real.sqrt rsq := Real.sqrt_pos.mpr hr
  rw [Metric.mem_sphere, dist_eq_norm, ← sq_eq_sq₀ (norm_nonneg _) hsqrt.le,
    Real.sq_sqrt hr.le, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  simp [intToEuclidean_ofLp]

private lemma exists_maximalSphericalSet_inter_eq {d n : ℕ}
    [DecidableEq (EuclideanSpace ℝ (Fin d))]
    {Q B : Finset (EuclideanSpace ℝ (Fin d))} (hQ : Q ⊆ latticeCube d n)
    {S : Set (EuclideanSpace ℝ (Fin d))} (hS : IsSphere d S)
    (hcut : ∀ q ∈ Q, q ∈ B ↔ q ∈ S) (hBQ : B ⊆ Q) :
    ∃ A ∈ maximalSphericalFamily d n, Q ∩ A = B := by
  classical
  let A : Finset (EuclideanSpace ℝ (Fin d)) :=
    @Finset.filter _ (· ∈ S) (Classical.decPred _) (latticeCube d n)
  have hA_mem : A ∈ maximalSphericalFamily d n := by
    rw [mem_maximalSphericalFamily, isMaximalSphericalSet_iff]
    exact ⟨S, hS, fun p ↦ @Finset.mem_filter _ (· ∈ S) (Classical.decPred _) _ p⟩
  refine ⟨A, hA_mem, ?_⟩
  ext q
  simp only [Finset.mem_inter]
  constructor
  · rintro ⟨hqQ, hqA⟩
    have hqS : q ∈ S := ((@Finset.mem_filter _ (· ∈ S) (Classical.decPred _) _ q).mp hqA).2
    exact (hcut q hqQ).mpr hqS
  · intro hqB
    have hqQ : q ∈ Q := hBQ hqB
    have hqS : q ∈ S := (hcut q hqQ).mp hqB
    exact ⟨hqQ, (@Finset.mem_filter _ (· ∈ S) (Classical.decPred _) _ q).mpr ⟨hQ hqQ, hqS⟩⟩

private lemma vcDim_maximalSphericalFamily_two_three_aux
    [DecidableEq (EuclideanSpace ℝ (Fin 2))] :
    (maximalSphericalFamily 2 3).vcDim = 3 := by
  apply le_antisymm (vcDim_maximalSphericalFamily_le_of_one_le (by decide : 1 ≤ 2))
  let p₁ : EuclideanSpace ℝ (Fin 2) := intToEuclidean 2 ![1, 2]
  let p₂ : EuclideanSpace ℝ (Fin 2) := intToEuclidean 2 ![2, 1]
  let p₃ : EuclideanSpace ℝ (Fin 2) := intToEuclidean 2 ![3, 3]
  have hp₁₂ : p₁ ≠ p₂ := intToEuclidean_vec2_ne ⟨0, by decide⟩
  have hp₁₃ : p₁ ≠ p₃ := intToEuclidean_vec2_ne ⟨0, by decide⟩
  have hp₂₃ : p₂ ≠ p₃ := intToEuclidean_vec2_ne ⟨0, by decide⟩
  let Q : Finset (EuclideanSpace ℝ (Fin 2)) := {p₁, p₂, p₃}
  have hQcard : #Q = 3 := by
    simp [Q, hp₁₂, hp₁₃, hp₂₃]
  have hQcube : Q ⊆ latticeCube 2 3 := by
    intro q hq
    simp only [Q, Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl | rfl <;>
      · rw [intToEuclidean_mem_latticeCube, mem_intGridCube]
        intro i; fin_cases i <;> decide
  have hshat : (maximalSphericalFamily 2 3).Shatters Q := by
    intro B hBQ
    have mkCut (cx cy rsq : ℝ) (hr : 0 < rsq)
        (hc₁ : ((1 : ℝ) - cx) ^ 2 + ((2 : ℝ) - cy) ^ 2 = rsq ↔ p₁ ∈ B)
        (hc₂ : ((2 : ℝ) - cx) ^ 2 + ((1 : ℝ) - cy) ^ 2 = rsq ↔ p₂ ∈ B)
        (hc₃ : ((3 : ℝ) - cx) ^ 2 + ((3 : ℝ) - cy) ^ 2 = rsq ↔ p₃ ∈ B) :
        ∃ A ∈ maximalSphericalFamily 2 3, Q ∩ A = B := by
      refine exists_maximalSphericalSet_inter_eq hQcube
        (isSphere_iff.mpr ⟨WithLp.toLp 2 ![cx, cy], Real.sqrt rsq, Real.sqrt_pos.mpr hr, rfl⟩)
        (fun q hq ↦ ?_) hBQ
      simp only [Q, Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with rfl | rfl | rfl
      · dsimp only [p₁]; rw [mem_sphere_vec2_iff hr]; simpa using hc₁.symm
      · dsimp only [p₂]; rw [mem_sphere_vec2_iff hr]; simpa using hc₂.symm
      · dsimp only [p₃]; rw [mem_sphere_vec2_iff hr]; simpa using hc₃.symm
    by_cases h1 : p₁ ∈ B <;> by_cases h2 : p₂ ∈ B <;> by_cases h3 : p₃ ∈ B
    · exact mkCut (13 / 6) (13 / 6) (50 / 36) (by norm_num)
        (by norm_num [h1]) (by norm_num [h2]) (by norm_num [h3])
    · exact mkCut 0 0 5 (by norm_num) (by norm_num [h1]) (by norm_num [h2]) (by norm_num [h3])
    · exact mkCut 2 (5 / 2) (5 / 4) (by norm_num)
        (by norm_num [h1]) (by norm_num [h2]) (by norm_num [h3])
    · exact mkCut 0 2 1 (by norm_num) (by norm_num [h1]) (by norm_num [h2]) (by norm_num [h3])
    · exact mkCut (5 / 2) 2 (5 / 4) (by norm_num)
        (by norm_num [h1]) (by norm_num [h2]) (by norm_num [h3])
    · exact mkCut 2 0 1 (by norm_num) (by norm_num [h1]) (by norm_num [h2]) (by norm_num [h3])
    · exact mkCut 4 3 1 (by norm_num) (by norm_num [h1]) (by norm_num [h2]) (by norm_num [h3])
    · exact mkCut (-2) (-2) 1 (by norm_num) (by norm_num [h1]) (by norm_num [h2]) (by norm_num [h3])
  exact hQcard.symm.trans_le hshat.card_le_vcDim

/-- **Sharpness of the $(d + 1)$ VC-dimension bound at $d = 2, n = 3$**: the maximal spherical set
family $\mathcal{S}_{3, 2}$ on $[3]^2$ shatters $\{(1, 2), (2, 1), (3, 3)\}$ and therefore has
exact VC-dimension $3 = d + 1$. -/
theorem vcDim_maximalSphericalFamily_two_three :
    @Finset.vcDim _ (Classical.decEq _) (maximalSphericalFamily 2 3) = 3 :=
  @vcDim_maximalSphericalFamily_two_three_aux (Classical.decEq _)

/-! ### 4. Subcube partition of $[n]^d$ into $D^d$ subcubes -/

/-- The $d$-dimensional integer subcube indexed by `idx : Fin d → Fin D` inside $\{1, \dots, n\}^d$:
$\prod_{r=1}^d \{\mathrm{idx}(r) (n / D) + 1, \dots, (\mathrm{idx}(r) + 1) (n / D)\}$. -/
def intSubcube (d n D : ℕ) (idx : Fin d → Fin D) : Finset (Fin d → ℤ) :=
  Fintype.piFinset fun r : Fin d ↦
    Finset.Icc ((idx r : ℤ) * ((n / D : ℕ) : ℤ) + 1) (((idx r : ℤ) + 1) * ((n / D : ℕ) : ℤ))

/-- Definitional unfolding of `intSubcube`. -/
theorem intSubcube_def (d n D : ℕ) (idx : Fin d → Fin D) :
    intSubcube d n D idx =
      Fintype.piFinset fun r : Fin d ↦
        Finset.Icc ((idx r : ℤ) * ((n / D : ℕ) : ℤ) + 1)
          (((idx r : ℤ) + 1) * ((n / D : ℕ) : ℤ)) := by
  rfl

/-- Coordinate membership characterization for `intSubcube`. -/
@[simp, grind =]
theorem mem_intSubcube {d n D : ℕ} {idx : Fin d → Fin D} {x : Fin d → ℤ} :
    x ∈ intSubcube d n D idx ↔
      ∀ r : Fin d,
        (idx r : ℤ) * ((n / D : ℕ) : ℤ) + 1 ≤ x r ∧
          x r ≤ ((idx r : ℤ) + 1) * ((n / D : ℕ) : ℤ) := by
  simp [intSubcube]

/-- Cardinality of the integer subcube `intSubcube d n D idx`. -/
@[simp]
theorem card_intSubcube (d n D : ℕ) (idx : Fin d → Fin D) :
    #(intSubcube d n D idx) = (n / D) ^ d := by
  have hcoord : ∀ r : Fin d,
      #(Finset.Icc ((idx r : ℤ) * ((n / D : ℕ) : ℤ) + 1)
          (((idx r : ℤ) + 1) * ((n / D : ℕ) : ℤ))) = n / D := by
    intro r
    rw [Int.card_Icc]
    have hdiff :
        (((idx r : ℤ) + 1) * ((n / D : ℕ) : ℤ) + 1 -
          ((idx r : ℤ) * ((n / D : ℕ) : ℤ) + 1)) = ((n / D : ℕ) : ℤ) := by ring
    rw [hdiff, Int.toNat_natCast]
  rw [intSubcube, Fintype.card_piFinset]
  simp_rw [hcoord]
  simp

/-- The Euclidean subcube $Q_{\mathrm{idx}} \subseteq [n]^d$ obtained by embedding
`intSubcube d n D idx` into `EuclideanSpace ℝ (Fin d)`. -/
noncomputable def subcube (d n D : ℕ) (idx : Fin d → Fin D) :
    Finset (EuclideanSpace ℝ (Fin d)) :=
  (intSubcube d n D idx).map (intToEuclidean d)

/-- Definitional unfolding of `subcube`. -/
theorem subcube_def (d n D : ℕ) (idx : Fin d → Fin D) :
    subcube d n D idx = (intSubcube d n D idx).map (intToEuclidean d) := by
  rfl

/-- Membership characterization for `subcube`. -/
@[simp, grind =]
theorem mem_subcube {d n D : ℕ} {idx : Fin d → Fin D} {p : EuclideanSpace ℝ (Fin d)} :
    p ∈ subcube d n D idx ↔ ∃ x ∈ intSubcube d n D idx, intToEuclidean d x = p := by
  simp [subcube]

/-- Embedded integer vector membership in `subcube`. -/
theorem intToEuclidean_mem_subcube {d n D : ℕ} {idx : Fin d → Fin D} {x : Fin d → ℤ} :
    intToEuclidean d x ∈ subcube d n D idx ↔ x ∈ intSubcube d n D idx := by
  simp [subcube]

/-- Every subcube `subcube d n D idx` has cardinality $(n / D)^d$ (exact division when $D \mid n$).
-/
@[simp]
theorem card_subcube (d n D : ℕ) (idx : Fin d → Fin D) :
    #(subcube d n D idx) = (n / D) ^ d := by
  simp [subcube]

/-- Every subcube `subcube d n D idx` is contained in `latticeCube d n`. -/
theorem subcube_subset_latticeCube (d n D : ℕ) (idx : Fin d → Fin D) :
    subcube d n D idx ⊆ latticeCube d n := by
  intro p hp
  obtain ⟨x, hx, rfl⟩ := mem_subcube.mp hp
  rw [intToEuclidean_mem_latticeCube, mem_intGridCube]
  rw [mem_intSubcube] at hx
  intro r
  obtain ⟨hlo, hhi⟩ := hx r
  have hidx_nonneg : (0 : ℤ) ≤ (idx r : ℤ) := Nat.cast_nonneg _
  have hL_nonneg : (0 : ℤ) ≤ ((n / D : ℕ) : ℤ) := Nat.cast_nonneg _
  have hidx_le : (idx r : ℤ) + 1 ≤ (D : ℤ) := by exact_mod_cast Nat.succ_le_of_lt (idx r).2
  have hmul_le : ((idx r : ℤ) + 1) * ((n / D : ℕ) : ℤ) ≤ (n : ℤ) := by
    calc
      ((idx r : ℤ) + 1) * ((n / D : ℕ) : ℤ) ≤ (D : ℤ) * ((n / D : ℕ) : ℤ) :=
        mul_le_mul_of_nonneg_right hidx_le hL_nonneg
      _ = ((D * (n / D) : ℕ) : ℤ) := by push_cast; rfl
      _ ≤ (n : ℤ) := Nat.cast_le.mpr (Nat.mul_div_le n D)
  exact ⟨by nlinarith, hhi.trans hmul_le⟩

/-- Distinct index tuples `idx₁ ≠ idx₂` determine disjoint subcubes. -/
theorem pairwiseDisjoint_subcube (d n D : ℕ) :
    (Set.univ : Set (Fin d → Fin D)).PairwiseDisjoint (subcube d n D) := by
  intro idx₁ _ idx₂ _ hne
  change Disjoint (subcube d n D idx₁) (subcube d n D idx₂)
  rw [Finset.disjoint_left]
  intro p hp₁ hp₂
  obtain ⟨x, hx₁, rfl⟩ := mem_subcube.mp hp₁
  have hx₂ : x ∈ intSubcube d n D idx₂ := intToEuclidean_mem_subcube.mp hp₂
  have hex : ∃ r : Fin d, idx₁ r ≠ idx₂ r := by
    by_contra! hall
    exact hne (funext hall)
  obtain ⟨r, hr_ne⟩ := hex
  obtain ⟨hlo₁, hhi₁⟩ := mem_intSubcube.mp hx₁ r
  obtain ⟨hlo₂, hhi₂⟩ := mem_intSubcube.mp hx₂ r
  have hL_nonneg : (0 : ℤ) ≤ ((n / D : ℕ) : ℤ) := Nat.cast_nonneg _
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hr_ne) with hlt | hgt
  · have hle : (idx₁ r : ℤ) + 1 ≤ (idx₂ r : ℤ) := by exact_mod_cast Nat.succ_le_of_lt hlt
    have hmul := mul_le_mul_of_nonneg_right hle hL_nonneg
    linarith
  · have hle : (idx₂ r : ℤ) + 1 ≤ (idx₁ r : ℤ) := by exact_mod_cast Nat.succ_le_of_lt hgt
    have hmul := mul_le_mul_of_nonneg_right hle hL_nonneg
    linarith

/-- When $D \mid n$, the $D^d$ subcubes `subcube d n D idx` partition `latticeCube d n`. -/
theorem biUnion_subcube_eq_latticeCube {d n D : ℕ} (hdvd : D ∣ n) :
    Finset.univ.biUnion (subcube d n D) = latticeCube d n := by
  apply Finset.Subset.antisymm
  · exact Finset.biUnion_subset.mpr fun idx _ ↦ subcube_subset_latticeCube d n D idx
  · intro p hp
    rcases Nat.eq_zero_or_pos D with rfl | hD
    · obtain ⟨k, rfl⟩ := hdvd
      rw [zero_mul] at hp ⊢
      rcases Nat.eq_zero_or_pos d with rfl | hd
      · obtain ⟨x, _, rfl⟩ := mem_latticeCube.mp hp
        refine Finset.mem_biUnion.mpr ⟨Fin.elim0, Finset.mem_univ _, ?_⟩
        rw [intToEuclidean_mem_subcube, mem_intSubcube]
        intro r; exact Fin.elim0 r
      · rw [latticeCube_zero hd] at hp
        exact False.elim (Finset.notMem_empty p hp)
    · obtain ⟨x, hx, rfl⟩ := mem_latticeCube.mp hp
      rw [mem_intGridCube] at hx
      set L : ℕ := n / D
      have hDL : D * L = n := Nat.mul_div_cancel' hdvd
      have hL_pos_of_fin : Fin d → 0 < L := fun r ↦ by
        have hn_pos : 1 ≤ n := by have := (hx r).1; have := (hx r).2; omega
        by_contra hL0
        have hLz : L = 0 := Nat.eq_zero_of_not_pos hL0
        rw [hLz, mul_zero] at hDL
        omega
      let idx : Fin d → Fin D := fun r ↦
        let m : ℕ := (x r - 1).toNat
        have hm_lt_n : m < n := by
          have := (hx r).1; have := (hx r).2; omega
        ⟨m / L, (Nat.div_lt_iff_lt_mul (hL_pos_of_fin r)).mpr (by rw [hDL]; exact hm_lt_n)⟩
      refine Finset.mem_biUnion.mpr ⟨idx, Finset.mem_univ idx, ?_⟩
      rw [intToEuclidean_mem_subcube, mem_intSubcube]
      intro r
      have hr1 := (hx r).1
      have hr2 := (hx r).2
      let m : ℕ := (x r - 1).toNat
      have hm_eq : (m : ℤ) = x r - 1 := Int.toNat_of_nonneg (by omega)
      have hL_pos : 0 < L := hL_pos_of_fin r
      have hdiv_le : (m / L) * L ≤ m := Nat.div_mul_le_self m L
      have hlt_succ : m < (m / L + 1) * L := by
        have hmod := Nat.div_add_mod m L
        have hrem := Nat.mod_lt m hL_pos
        nlinarith
      have hlo : ((m / L : ℕ) : ℤ) * (L : ℤ) + 1 ≤ x r := by
        have : ((m / L : ℕ) : ℤ) * (L : ℤ) ≤ (m : ℤ) := by exact_mod_cast hdiv_le
        linarith
      have hhi : x r ≤ (((m / L : ℕ) : ℤ) + 1) * (L : ℤ) := by
        have : (m : ℤ) + 1 ≤ (((m / L : ℕ) : ℤ) + 1) * (L : ℤ) := by exact_mod_cast hlt_succ
        linarith
      exact ⟨hlo, hhi⟩

/-! ### 5. Sphere-crossing relation and orthant diagonal-chain upper bound -/

/-- A set $S \subseteq \mathbb{R}^d$ crosses a finite point set $Q \subseteq \mathbb{R}^d$ if
$S \cap Q$ is nonempty. -/
def CrossesSubcube {d : ℕ} (S : Set (EuclideanSpace ℝ (Fin d)))
    (Q : Finset (EuclideanSpace ℝ (Fin d))) : Prop :=
  (S ∩ (Q : Set (EuclideanSpace ℝ (Fin d)))).Nonempty

/-- Definitional unfolding of `CrossesSubcube`. -/
theorem crossesSubcube_def {d : ℕ} (S : Set (EuclideanSpace ℝ (Fin d)))
    (Q : Finset (EuclideanSpace ℝ (Fin d))) :
    CrossesSubcube S Q = (S ∩ (Q : Set (EuclideanSpace ℝ (Fin d)))).Nonempty := by
  rfl

/-- Pointwise existential characterization of `CrossesSubcube`. -/
@[simp, grind =]
theorem crossesSubcube_iff {d : ℕ} {S : Set (EuclideanSpace ℝ (Fin d))}
    {Q : Finset (EuclideanSpace ℝ (Fin d))} :
    CrossesSubcube S Q ↔ ∃ p ∈ Q, p ∈ S := by
  rw [crossesSubcube_def, Set.Nonempty]
  simp only [Set.mem_inter_iff, Finset.mem_coe, and_comm]

/-- Monotonicity of `CrossesSubcube` in the finite point set $Q$. -/
theorem CrossesSubcube.mono {d : ℕ} {S : Set (EuclideanSpace ℝ (Fin d))}
    {Q₁ Q₂ : Finset (EuclideanSpace ℝ (Fin d))} (h : Q₁ ⊆ Q₂) (hcr : CrossesSubcube S Q₁) :
    CrossesSubcube S Q₂ := by
  obtain ⟨p, hp, hpS⟩ := crossesSubcube_iff.mp hcr
  exact crossesSubcube_iff.mpr ⟨p, h hp, hpS⟩

/-- The `Finset` of subcube indices `idx : Fin d → Fin D` whose subcube `subcube d n D idx` is
crossed by $S$. -/
noncomputable def crossedSubcubes (d n D : ℕ) (S : Set (EuclideanSpace ℝ (Fin d))) :
    Finset (Fin d → Fin D) := by
  classical
  exact Finset.univ.filter fun idx ↦ CrossesSubcube S (subcube d n D idx)

/-- Definitional unfolding of `crossedSubcubes`. -/
theorem crossedSubcubes_def (d n D : ℕ) (S : Set (EuclideanSpace ℝ (Fin d))) :
    crossedSubcubes d n D S =
      @Finset.filter _ (fun idx ↦ CrossesSubcube S (subcube d n D idx))
        (Classical.decPred _) Finset.univ := by
  rfl

/-- Membership characterization for `crossedSubcubes`. -/
@[simp, grind =]
theorem mem_crossedSubcubes {d n D : ℕ} {S : Set (EuclideanSpace ℝ (Fin d))}
    {idx : Fin d → Fin D} :
    idx ∈ crossedSubcubes d n D S ↔ CrossesSubcube S (subcube d n D idx) := by
  rw [crossedSubcubes_def, @Finset.mem_filter]
  simp

/-- For any `DecidablePred` instance on `CrossesSubcube S (subcube d n D ·)`, filtering
`Finset.univ` equals `crossedSubcubes d n D S`. -/
@[simp]
theorem filter_crossesSubcube_eq_crossedSubcubes {d n D : ℕ}
    (S : Set (EuclideanSpace ℝ (Fin d)))
    [DecidablePred fun idx : Fin d → Fin D ↦ CrossesSubcube S (subcube d n D idx)] :
    (Finset.univ.filter fun idx : Fin d → Fin D ↦ CrossesSubcube S (subcube d n D idx)) =
      crossedSubcubes d n D S := by
  ext idx
  simp

/-- Coordinate slab predicate: the $r$-th coordinate of center $c$ lies inside the $k$-th interval
$[k L + 1, (k + 1) L]$. -/
private def inCoordSlab {d D : ℕ} (c : EuclideanSpace ℝ (Fin d)) (L : ℤ)
    (r : Fin d) (k : Fin D) : Prop :=
  (((k : ℕ) : ℤ) * L + 1 : ℝ) ≤ c.ofLp r ∧ c.ofLp r ≤ ((((k : ℕ) : ℤ) + 1) * L : ℝ)

/-- At most one slab index $k \in \mathrm{Fin}\,D$ can contain $c_r$ along coordinate $r$. -/
private lemma subsingleton_inCoordSlab {d D : ℕ} (c : EuclideanSpace ℝ (Fin d)) {L : ℤ}
    (hL : 0 ≤ L) (r : Fin d) {k₁ k₂ : Fin D}
    (h₁ : inCoordSlab c L r k₁) (h₂ : inCoordSlab c L r k₂) :
    k₁ = k₂ := by
  by_contra hne
  have hLR : (0 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
  · have hle : (((k₁ : ℕ) : ℤ) + 1 : ℝ) ≤ (((k₂ : ℕ) : ℤ) : ℝ) := by
      exact_mod_cast Nat.succ_le_of_lt hlt
    have hmul : ((((k₁ : ℕ) : ℤ) + 1) * L : ℝ) ≤ (((k₂ : ℕ) : ℤ) * L : ℝ) :=
      mul_le_mul_of_nonneg_right hle hLR
    linarith [h₁.2, h₂.1]
  · have hle : (((k₂ : ℕ) : ℤ) + 1 : ℝ) ≤ (((k₁ : ℕ) : ℤ) : ℝ) := by
      exact_mod_cast Nat.succ_le_of_lt hgt
    have hmul : ((((k₂ : ℕ) : ℤ) + 1) * L : ℝ) ≤ (((k₁ : ℕ) : ℤ) * L : ℝ) :=
      mul_le_mul_of_nonneg_right hle hLR
    linarith [h₂.2, h₁.1]

/-- At most $d \cdot D^{d - 1}$ subcube indices `idx : Fin d → Fin D` have $c_r$ inside the $r$-th
coordinate interval of `idx` for at least one coordinate $r$. -/
private lemma card_slab_indices_le {d D : ℕ} (c : EuclideanSpace ℝ (Fin d))
    {L : ℤ} (hL : 0 ≤ L)
    [DecidablePred fun idx : Fin d → Fin D ↦ ∃ r : Fin d, inCoordSlab c L r (idx r)] :
    #(Finset.univ.filter fun idx : Fin d → Fin D ↦ ∃ r : Fin d, inCoordSlab c L r (idx r)) ≤
      d * D ^ (d - 1) := by
  classical
  let slabAt : Fin d → Finset (Fin d → Fin D) :=
    fun r₀ ↦ Finset.univ.filter fun idx : Fin d → Fin D ↦ inCoordSlab c L r₀ (idx r₀)
  have hcov :
      (Finset.univ.filter fun idx : Fin d → Fin D ↦ ∃ r : Fin d, inCoordSlab c L r (idx r)) ⊆
        Finset.univ.biUnion slabAt := by
    intro idx hidx
    obtain ⟨_, r₀, hr₀⟩ := Finset.mem_filter.mp hidx
    exact Finset.mem_biUnion.mpr
      ⟨r₀, Finset.mem_univ r₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr₀⟩⟩
  have hslab_le : ∀ r₀ : Fin d, #(slabAt r₀) ≤ D ^ (d - 1) := by
    intro r₀
    let proj : (Fin d → Fin D) → ({r : Fin d // r ≠ r₀} → Fin D) :=
      fun idx j ↦ idx j.1
    have hinj : Set.InjOn proj (slabAt r₀ : Set (Fin d → Fin D)) := by
      intro idx₁ h₁ idx₂ h₂ hpeq
      funext r
      by_cases hrr₀ : r = r₀
      · subst hrr₀
        have hs₁ : inCoordSlab c L r (idx₁ r) := (Finset.mem_filter.mp h₁).2
        have hs₂ : inCoordSlab c L r (idx₂ r) := (Finset.mem_filter.mp h₂).2
        exact subsingleton_inCoordSlab c hL r hs₁ hs₂
      · exact congr_fun hpeq ⟨r, hrr₀⟩
    have hcard_compl : Fintype.card {r : Fin d // r ≠ r₀} = d - 1 := by
      rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
    calc
      #(slabAt r₀) = #((slabAt r₀).image proj) := (Finset.card_image_of_injOn hinj).symm
      _ ≤ #(Finset.univ : Finset ({r : Fin d // r ≠ r₀} → Fin D)) :=
        Finset.card_le_card (Finset.subset_univ _)
      _ = D ^ (d - 1) := by
        rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, hcard_compl]
  calc
    #(Finset.univ.filter fun idx : Fin d → Fin D ↦ ∃ r : Fin d, inCoordSlab c L r (idx r))
      ≤ #(Finset.univ.biUnion slabAt) := Finset.card_le_card hcov
    _ ≤ ∑ r₀ : Fin d, #(slabAt r₀) := Finset.card_biUnion_le
    _ ≤ ∑ _ : Fin d, D ^ (d - 1) := Finset.sum_le_sum fun r₀ _ ↦ hslab_le r₀
    _ = d * D ^ (d - 1) := by simp

/-- Signed subcube coordinate relative to orthant sign `σ : Fin d → Bool`. -/
private def signedSubcubeCoord {d D : ℕ} (σ : Fin d → Bool) (idx : Fin d → Fin D)
    (r : Fin d) : ℤ :=
  if σ r then (idx r : ℤ) else -(idx r : ℤ)

/-- Strict coordinatewise squared-distance growth along a positive step in `signedSubcubeCoord`. -/
private lemma sq_sub_center_lt_of_signedSubcubeCoord_lt {d n D : ℕ}
    {c : EuclideanSpace ℝ (Fin d)} {σ : Fin d → Bool} {idx₁ idx₂ : Fin d → Fin D}
    {x₁ x₂ : Fin d → ℤ} {r : Fin d}
    (hx₁ : x₁ ∈ intSubcube d n D idx₁) (hx₂ : x₂ ∈ intSubcube d n D idx₂)
    (hnot_slab₁ : ¬ inCoordSlab c ((n / D : ℕ) : ℤ) r (idx₁ r))
    (hσ₁ : decide (c.ofLp r < (((idx₁ r : ℕ) : ℤ) * ((n / D : ℕ) : ℤ) + 1 : ℝ)) = σ r)
    (hstep : 1 ≤ signedSubcubeCoord σ idx₂ r - signedSubcubeCoord σ idx₁ r) :
    ((x₁ r : ℝ) - c.ofLp r) ^ 2 < ((x₂ r : ℝ) - c.ofLp r) ^ 2 := by
  let L : ℤ := ((n / D : ℕ) : ℤ)
  have hL_nonneg : (0 : ℝ) ≤ (L : ℝ) := by positivity
  obtain ⟨hlo₁, hhi₁⟩ := mem_intSubcube.mp hx₁ r
  obtain ⟨hlo₂, hhi₂⟩ := mem_intSubcube.mp hx₂ r
  have hlo₁R : (((idx₁ r : ℕ) : ℤ) * L + 1 : ℝ) ≤ (x₁ r : ℝ) := by exact_mod_cast hlo₁
  have hhi₁R : (x₁ r : ℝ) ≤ ((((idx₁ r : ℕ) : ℤ) + 1) * L : ℝ) := by exact_mod_cast hhi₁
  have hlo₂R : (((idx₂ r : ℕ) : ℤ) * L + 1 : ℝ) ≤ (x₂ r : ℝ) := by exact_mod_cast hlo₂
  have hhi₂R : (x₂ r : ℝ) ≤ ((((idx₂ r : ℕ) : ℤ) + 1) * L : ℝ) := by exact_mod_cast hhi₂
  cases hbool : σ r
  · -- Case σ r = false: subcubes lie strictly to the left of c.ofLp r, with idx₂ r < idx₁ r.
    rw [hbool, decide_eq_false_iff_not, not_lt] at hσ₁
    have hc_gt : ((((idx₁ r : ℕ) : ℤ) + 1) * L : ℝ) < c.ofLp r := by
      by_contra hle
      exact hnot_slab₁ ⟨hσ₁, not_lt.mp hle⟩
    have hidx_le : (((idx₂ r : ℕ) : ℤ) + 1 : ℝ) ≤ (((idx₁ r : ℕ) : ℤ) : ℝ) := by
      simp only [signedSubcubeCoord, hbool, Bool.false_eq_true, ↓reduceIte] at hstep
      exact_mod_cast (by omega : ((idx₂ r : ℕ) : ℤ) + 1 ≤ ((idx₁ r : ℕ) : ℤ))
    have hmul : ((((idx₂ r : ℕ) : ℤ) + 1) * L : ℝ) ≤ (((idx₁ r : ℕ) : ℤ) * L : ℝ) :=
      mul_le_mul_of_nonneg_right hidx_le hL_nonneg
    have hx₂_lt_x₁ : (x₂ r : ℝ) < (x₁ r : ℝ) := by linarith
    have hx₁_lt_c : (x₁ r : ℝ) < c.ofLp r := by linarith
    nlinarith
  · -- Case σ r = true: subcubes lie strictly to the right of c.ofLp r, with idx₁ r < idx₂ r.
    rw [hbool, decide_eq_true_eq] at hσ₁
    have hidx_le : (((idx₁ r : ℕ) : ℤ) + 1 : ℝ) ≤ (((idx₂ r : ℕ) : ℤ) : ℝ) := by
      simp only [signedSubcubeCoord, hbool, ↓reduceIte] at hstep
      exact_mod_cast (by omega : ((idx₁ r : ℕ) : ℤ) + 1 ≤ ((idx₂ r : ℕ) : ℤ))
    have hmul : ((((idx₁ r : ℕ) : ℤ) + 1) * L : ℝ) ≤ (((idx₂ r : ℕ) : ℤ) * L : ℝ) :=
      mul_le_mul_of_nonneg_right hidx_le hL_nonneg
    have hc_lt_x₁ : c.ofLp r < (x₁ r : ℝ) := by linarith
    have hx₁_lt_x₂ : (x₁ r : ℝ) < (x₂ r : ℝ) := by linarith
    nlinarith

/-- **Explicit subcube sphere-crossing bound**: for every dimension $d \ge 2$, integers
$n, D \ge 0$, and sphere $S \subset \mathbb{R}^d$, at most $(d + 2^d \cdot 4^{d - 1}) D^{d - 1}$
subcubes `subcube d n D idx` intersect $S$. -/
theorem card_crossedSubcubes_le {d : ℕ} (hd : 2 ≤ d) (n D : ℕ)
    {S : Set (EuclideanSpace ℝ (Fin d))} (hS : IsSphere d S) :
    #(crossedSubcubes d n D S) ≤ (d + 2 ^ d * 4 ^ (d - 1)) * D ^ (d - 1) := by
  classical
  rcases Nat.eq_zero_or_pos D with rfl | hD
  · have hemp : IsEmpty (Fin d → Fin 0) := ⟨fun f ↦ Fin.elim0 (f ⟨0, by omega⟩)⟩
    have huniv : (crossedSubcubes d n 0 S) = ∅ := Finset.eq_empty_of_isEmpty _
    rw [huniv, Finset.card_empty]
    exact Nat.zero_le _
  obtain ⟨c, R, hR, rfl⟩ := isSphere_iff.mp hS
  let L : ℤ := ((n / D : ℕ) : ℤ)
  have hL_nonneg : 0 ≤ L := Nat.cast_nonneg _
  let slabIdx : Finset (Fin d → Fin D) :=
    Finset.univ.filter fun idx : Fin d → Fin D ↦ ∃ r : Fin d, inCoordSlab c L r (idx r)
  let strictCrossed : Finset (Fin d → Fin D) :=
    (crossedSubcubes d n D (Metric.sphere c R)).filter fun idx ↦
      ¬ ∃ r : Fin d, inCoordSlab c L r (idx r)
  have hsplit : crossedSubcubes d n D (Metric.sphere c R) ⊆ slabIdx ∪ strictCrossed := by
    intro idx hidx
    by_cases hslab : ∃ r : Fin d, inCoordSlab c L r (idx r)
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ idx, hslab⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hidx, hslab⟩)
  let orthSign : (Fin d → Fin D) → (Fin d → Bool) :=
    fun idx r ↦ decide (c.ofLp r < (((idx r : ℕ) : ℤ) * L + 1 : ℝ))
  let orthCell : (Fin d → Bool) → Finset (Fin d → Fin D) :=
    fun σ ↦ strictCrossed.filter fun idx ↦ orthSign idx = σ
  have horth_cov : strictCrossed ⊆ Finset.univ.biUnion orthCell := by
    intro idx hidx
    exact Finset.mem_biUnion.mpr
      ⟨orthSign idx, Finset.mem_univ _, Finset.mem_filter.mpr ⟨hidx, rfl⟩⟩
  let rLast : Fin d := ⟨d - 1, by omega⟩
  let diagDiff : (Fin d → Bool) → (Fin d → Fin D) → (Fin (d - 1) → ℤ) :=
    fun σ idx j ↦ signedSubcubeCoord σ idx ⟨j.1, by omega⟩ - signedSubcubeCoord σ idx rLast
  let diffBox : Finset (Fin (d - 1) → ℤ) :=
    Fintype.piFinset fun _ : Fin (d - 1) ↦ Finset.Ico (-2 * (D : ℤ)) (2 * (D : ℤ))
  have hbox_card : #diffBox = 4 ^ (d - 1) * D ^ (d - 1) := by
    have hIco : #(Finset.Ico (-2 * (D : ℤ)) (2 * (D : ℤ))) = 4 * D := by
      rw [Int.card_Ico]
      have : 2 * (D : ℤ) - -2 * (D : ℤ) = ((4 * D : ℕ) : ℤ) := by push_cast; ring
      rw [this, Int.toNat_natCast]
    rw [Fintype.card_piFinset]
    simp_rw [hIco]
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, Nat.mul_pow]
  have horth_card : ∀ σ : Fin d → Bool, #(orthCell σ) ≤ 4 ^ (d - 1) * D ^ (d - 1) := by
    intro σ
    have himg_sub : (orthCell σ).image (diagDiff σ) ⊆ diffBox := by
      intro v hv
      rcases Finset.mem_image.mp hv with ⟨idx, _, rfl⟩
      rw [Fintype.mem_piFinset]
      intro j
      rw [Finset.mem_Ico]
      have h1 : (idx ⟨j.1, by omega⟩ : ℕ) < D := (idx ⟨j.1, by omega⟩).2
      have h2 : (idx rLast : ℕ) < D := (idx rLast).2
      have hb1 : -(D : ℤ) + 1 ≤ signedSubcubeCoord σ idx ⟨j.1, by omega⟩ ∧
          signedSubcubeCoord σ idx ⟨j.1, by omega⟩ ≤ (D : ℤ) - 1 := by
        simp only [signedSubcubeCoord]
        split_ifs <;> omega
      have hb2 : -(D : ℤ) + 1 ≤ signedSubcubeCoord σ idx rLast ∧
          signedSubcubeCoord σ idx rLast ≤ (D : ℤ) - 1 := by
        simp only [signedSubcubeCoord]
        split_ifs <;> omega
      dsimp only [diagDiff]
      omega
    have hno_pos_shift : ∀ idx₁ ∈ orthCell σ, ∀ idx₂ ∈ orthCell σ,
        ¬ (∀ r : Fin d, 1 ≤ signedSubcubeCoord σ idx₂ r - signedSubcubeCoord σ idx₁ r) := by
      intro idx₁ h₁ idx₂ h₂ hshift
      obtain ⟨hstrict₁, hσ₁⟩ := Finset.mem_filter.mp h₁
      obtain ⟨hstrict₂, _⟩ := Finset.mem_filter.mp h₂
      obtain ⟨hcr₁, hns₁⟩ := Finset.mem_filter.mp hstrict₁
      obtain ⟨hcr₂, _⟩ := Finset.mem_filter.mp hstrict₂
      obtain ⟨p₁, hp₁_sub, hp₁_sph⟩ := crossesSubcube_iff.mp (mem_crossedSubcubes.mp hcr₁)
      obtain ⟨p₂, hp₂_sub, hp₂_sph⟩ := crossesSubcube_iff.mp (mem_crossedSubcubes.mp hcr₂)
      obtain ⟨x₁, hx₁, rfl⟩ := mem_subcube.mp hp₁_sub
      obtain ⟨x₂, hx₂, rfl⟩ := mem_subcube.mp hp₂_sub
      have hsum₁ : ∑ r : Fin d, ((x₁ r : ℝ) - c.ofLp r) ^ 2 = R ^ 2 := by
        have hd₁ : dist (intToEuclidean d x₁) c = R := Metric.mem_sphere.mp hp₁_sph
        rw [← hd₁, dist_eq_norm, EuclideanSpace.real_norm_sq_eq]
        simp [intToEuclidean_ofLp]
      have hsum₂ : ∑ r : Fin d, ((x₂ r : ℝ) - c.ofLp r) ^ 2 = R ^ 2 := by
        have hd₂ : dist (intToEuclidean d x₂) c = R := Metric.mem_sphere.mp hp₂_sph
        rw [← hd₂, dist_eq_norm, EuclideanSpace.real_norm_sq_eq]
        simp [intToEuclidean_ofLp]
      have hlt_coord : ∀ r : Fin d,
          ((x₁ r : ℝ) - c.ofLp r) ^ 2 < ((x₂ r : ℝ) - c.ofLp r) ^ 2 := by
        intro r
        refine sq_sub_center_lt_of_signedSubcubeCoord_lt hx₁ hx₂
          (fun hr ↦ hns₁ ⟨r, hr⟩) (congr_fun hσ₁ r) (hshift r)
      have hlt_sum :
          ∑ r : Fin d, ((x₁ r : ℝ) - c.ofLp r) ^ 2 <
            ∑ r : Fin d, ((x₂ r : ℝ) - c.ofLp r) ^ 2 :=
        Finset.sum_lt_sum_of_nonempty ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ fun r _ ↦ hlt_coord r
      linarith
    have hinj : Set.InjOn (diagDiff σ) (orthCell σ : Set (Fin d → Fin D)) := by
      intro idx₁ h₁ idx₂ h₂ hdeq
      let m : ℤ := signedSubcubeCoord σ idx₂ rLast - signedSubcubeCoord σ idx₁ rLast
      have hconst : ∀ r : Fin d,
          signedSubcubeCoord σ idx₂ r - signedSubcubeCoord σ idx₁ r = m := by
        intro r
        by_cases hlast : r.1 = d - 1
        · have hr : r = rLast := Fin.ext hlast
          rw [hr]
        · let j : Fin (d - 1) := ⟨r.1, by omega⟩
          have hj_eq : (⟨j.1, by omega⟩ : Fin d) = r := Fin.ext rfl
          have hjeq := congr_fun hdeq j
          dsimp only [diagDiff] at hjeq
          rw [hj_eq] at hjeq
          dsimp only [m]
          omega
      rcases lt_trichotomy m 0 with hm_neg | hm_zero | hm_pos
      · exfalso
        refine hno_pos_shift idx₂ h₂ idx₁ h₁ fun r ↦ ?_
        have hcr := hconst r
        omega
      · ext r
        have hcr := hconst r
        rw [hm_zero, sub_eq_zero] at hcr
        simp only [signedSubcubeCoord] at hcr
        split_ifs at hcr <;> omega
      · exfalso
        refine hno_pos_shift idx₁ h₁ idx₂ h₂ fun r ↦ ?_
        have hcr := hconst r
        omega
    calc
      #(orthCell σ) = #((orthCell σ).image (diagDiff σ)) :=
        (Finset.card_image_of_injOn hinj).symm
      _ ≤ #diffBox := Finset.card_le_card himg_sub
      _ = 4 ^ (d - 1) * D ^ (d - 1) := hbox_card
  have hstrict_le : #strictCrossed ≤ (2 ^ d * 4 ^ (d - 1)) * D ^ (d - 1) := by
    calc
      #strictCrossed ≤ #(Finset.univ.biUnion orthCell) := Finset.card_le_card horth_cov
      _ ≤ ∑ σ : Fin d → Bool, #(orthCell σ) := Finset.card_biUnion_le
      _ ≤ ∑ _ : Fin d → Bool, (4 ^ (d - 1) * D ^ (d - 1)) :=
        Finset.sum_le_sum fun σ _ ↦ horth_card σ
      _ = (2 ^ d * 4 ^ (d - 1)) * D ^ (d - 1) := by
        simp [mul_assoc]
  have hslab_le : #slabIdx ≤ d * D ^ (d - 1) := card_slab_indices_le c hL_nonneg
  calc
    #(crossedSubcubes d n D (Metric.sphere c R))
      ≤ #(slabIdx ∪ strictCrossed) := Finset.card_le_card hsplit
    _ ≤ #slabIdx + #strictCrossed := Finset.card_union_le _ _
    _ ≤ d * D ^ (d - 1) + (2 ^ d * 4 ^ (d - 1)) * D ^ (d - 1) :=
      Nat.add_le_add hslab_le hstrict_le
    _ = (d + 2 ^ d * 4 ^ (d - 1)) * D ^ (d - 1) := by ring

/-- Filter form of `card_crossedSubcubes_le`: for $d \ge 2$, any sphere $S \subset \mathbb{R}^d$
crosses at most $(d + 2^d \cdot 4^{d - 1}) D^{d - 1}$ subcubes `subcube d n D idx`. -/
theorem card_filter_crossesSubcube_le {d : ℕ} (hd : 2 ≤ d) (n D : ℕ)
    {S : Set (EuclideanSpace ℝ (Fin d))} (hS : IsSphere d S)
    [DecidablePred fun idx : Fin d → Fin D ↦ CrossesSubcube S (subcube d n D idx)] :
    #(Finset.univ.filter fun idx : Fin d → Fin D ↦ CrossesSubcube S (subcube d n D idx)) ≤
      (d + 2 ^ d * 4 ^ (d - 1)) * D ^ (d - 1) := by
  rw [filter_crossesSubcube_eq_crossedSubcubes]
  exact card_crossedSubcubes_le hd n D hS

/-- **Existential subcube-crossing bound**: for every fixed dimension $d \ge 2$, there exists a
positive constant $c_5 = c_5(d)$ such that for all $n, D \in \mathbb{N}$ and every sphere
$S \subset \mathbb{R}^d$, $S$ crosses at most $c_5 D^{d - 1}$ subcubes of $[n]^d$. -/
theorem exists_sphere_crossesSubcube_bound {d : ℕ} (hd : 2 ≤ d) :
    ∃ c₅ : ℝ, 0 < c₅ ∧ ∀ (n D : ℕ) (S : Set (EuclideanSpace ℝ (Fin d))),
      IsSphere d S →
      (#(crossedSubcubes d n D S) : ℝ) ≤ c₅ * (D : ℝ) ^ (d - 1) := by
  refine ⟨((d + 2 ^ d * 4 ^ (d - 1) : ℕ) : ℝ), by positivity, fun n D S hS ↦ ?_⟩
  exact_mod_cast card_crossedSubcubes_le hd n D hS

/-- **Double-counting sum of crossed spheres across subcubes**: for $d \ge 2$, any finite index
family $\mathcal{S}$ of spheres $S_q$ in $\mathbb{R}^d$, and any subsets
$P_{\mathrm{idx}} \subseteq Q_{\mathrm{idx}}$ of the subcubes, the sum over all $D^d$ subcubes of
the number of spheres in $\mathcal{S}$ crossing $P_{\mathrm{idx}}$ is at most
$(d + 2^d \cdot 4^{d - 1}) D^{d - 1} |\mathcal{S}|$. -/
theorem sum_card_filter_crossesSubcube_le {d : ℕ} {β : Type*} (hd : 2 ≤ d) (n D : ℕ)
    (𝒬 : Finset β) (S : β → Set (EuclideanSpace ℝ (Fin d)))
    (P : (Fin d → Fin D) → Finset (EuclideanSpace ℝ (Fin d)))
    [∀ idx, DecidablePred fun q ↦ CrossesSubcube (S q) (P idx)]
    (hS : ∀ q ∈ 𝒬, IsSphere d (S q))
    (hP : ∀ idx, P idx ⊆ subcube d n D idx) :
    ∑ idx : Fin d → Fin D, #(𝒬.filter fun q ↦ CrossesSubcube (S q) (P idx)) ≤
      (d + 2 ^ d * 4 ^ (d - 1)) * D ^ (d - 1) * #𝒬 := by
  classical
  have hswap :
      ∑ idx : Fin d → Fin D, #(𝒬.filter fun q ↦ CrossesSubcube (S q) (P idx)) =
        ∑ q ∈ 𝒬, #(Finset.univ.filter fun idx : Fin d → Fin D ↦ CrossesSubcube (S q) (P idx)) := by
    simp_rw [Finset.card_filter]
    exact Finset.sum_comm
  rw [hswap]
  calc
    ∑ q ∈ 𝒬, #(Finset.univ.filter fun idx : Fin d → Fin D ↦ CrossesSubcube (S q) (P idx))
      ≤ ∑ q ∈ 𝒬, #(crossedSubcubes d n D (S q)) := by
        refine Finset.sum_le_sum fun q _ ↦ Finset.card_le_card fun idx hidx ↦ ?_
        rw [mem_crossedSubcubes]
        exact ((Finset.mem_filter.mp hidx).2).mono (hP idx)
    _ ≤ ∑ _ ∈ 𝒬, (d + 2 ^ d * 4 ^ (d - 1)) * D ^ (d - 1) :=
        Finset.sum_le_sum fun q hq ↦ card_crossedSubcubes_le hd n D (hS q hq)
    _ = (d + 2 ^ d * 4 ^ (d - 1)) * D ^ (d - 1) * #𝒬 := by
        rw [Finset.sum_const, smul_eq_mul, mul_comm]

end Papers.arxiv_2412_02866
