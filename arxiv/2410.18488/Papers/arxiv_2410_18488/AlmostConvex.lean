module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tom Meyerovitch, Benjamin Weiss, "Kac's
   Lemma and countable generators for actions of countable groups", arXiv:2410.18488v2,
   https://arxiv.org/abs/2410.18488. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Group.Action.TypeTags
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Group.MeasurableEquiv
public import Papers.arxiv_2410_18488.Allocation
public import Papers.arxiv_2410_18488.ClassicalKac

import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Int.Interval
import Mathlib.Data.Set.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Almost Convex Kac Shapes on $\mathbb{Z}^d$ and the $\mathbb{Z}$-Action Bridge

This module formalizes almost convex subsets of the integer lattice $\mathbb{Z}^d$, the existence
of universal finite almost convex Kac shape sequences for probability-preserving $\mathbb{Z}^d$
actions via norm-monotone first-hit allocations and Euclidean Voronoi geometry, and the
$\mathbb{Z}$-action specialization recovering classical Kac's lemma from the generalized allocation
formula under standard Lean axioms, following Meyerovitch and Weiss, *Kac's Lemma and countable
generators for actions of countable groups* (`arXiv:2410.18488v2`).

## Main declarations

* `Papers.arxiv_2410_18488.intLatticeToEuclidean`,
  `Papers.arxiv_2410_18488.IsAlmostConvex`: Euclidean lattice embedding
  $\iota : \mathbb{Z}^d \to \mathbb{R}^d$ and almost convex lattice subsets containing all integer
  points in the interior of their Euclidean convex hull.
* `Papers.arxiv_2410_18488.not_isAlmostConvex_triangleVerticesZ2`,
  `Papers.arxiv_2410_18488.isAlmostConvex_fin_one_iff_exists_ordConnected`: non-almost-convex
  planar triangle vertex witness in $\mathbb{Z}^2$ and the one-dimensional characterization via
  order-connected real intervals.
* `Papers.arxiv_2410_18488.normMonotoneIntLatticeEquiv`,
  `Papers.arxiv_2410_18488.returnConfig`, `Papers.arxiv_2410_18488.strictVoronoiCell`,
  `Papers.arxiv_2410_18488.weakVoronoiCell`,
  `Papers.arxiv_2410_18488.isAlmostConvex_toAdd_allocationCell_firstHitAllocation`:
  norm-monotone enumeration of $\mathbb{Z}^d$ ($d \ge 1$) and the perturbed Voronoi sandwich
  $B^<(x) \subseteq B_\kappa(x) \subseteq B^{\le}(x)$ proving almost convexity of every first-hit
  allocation cell.
* `Papers.arxiv_2410_18488.exists_almostConvex_kac_shape_seq_multiplicative_intLattice`,
  `Papers.arxiv_2410_18488.exists_almostConvex_kac_shape_seq_intLattice`: universal sequences of
  finite almost convex Kac shapes containing $0$ for multiplicative and additive
  probability-preserving $\mathbb{Z}^d$-actions in every dimension $d \in \mathbb{N}$.
* `Papers.arxiv_2410_18488.measurableEquivMulAction`,
  `Papers.arxiv_2410_18488.intNonnegHitAllocation`,
  `Papers.arxiv_2410_18488.isAllocation_intNonnegHitAllocation`,
  `Papers.arxiv_2410_18488.encard_allocationCell_intNonnegHitAllocation_firstReturnMap`,
  `Papers.arxiv_2410_18488.setLIntegral_firstReturnTime_eq_one_of_allocation`,
  `Papers.arxiv_2410_18488.setIntegral_firstReturnTimeNat_eq_one_of_allocation`: canonical
  $\mathbb{Z}$-action nonnegative first-hit allocation, the cell-cardinality identity
  $|B_\kappa(T_A(x))| = r_A(x)$, and the allocation-based derivation of classical Kac's lemma.

## Source correspondence

* Almost convex definition (lines 239–241): `intLatticeToEuclidean`, `IsAlmostConvex`.
* One-dimensional interval characterization (line 249):
  `isAlmostConvex_fin_one_iff_exists_ordConnected`.
* `\label{prop:Kac_Zd_convex}` (lines 244–247) and `\label{eq:B_kappa_g}` (lines 448–527):
  `normMonotoneIntLatticeEquiv`, `mem_toAdd_allocationCell_firstHitAllocation_iff`,
  `strictVoronoiCell_subset_toAdd_allocationCell_firstHitAllocation`,
  `toAdd_allocationCell_firstHitAllocation_subset_weakVoronoiCell`,
  `isAlmostConvex_toAdd_allocationCell_firstHitAllocation`,
  `exists_almostConvex_kac_shape_seq_multiplicative_intLattice`,
  `exists_almostConvex_kac_shape_seq_intLattice`.
* Inline $\mathbb{Z}$-action special case recovering classical Kac's lemma (lines 170–181):
  `measurableEquivMulAction`, `intNonnegHitAllocation`, `isAllocation_intNonnegHitAllocation`,
  `allocationCell_intNonnegHitAllocation_firstReturnMap_eq`,
  `encard_allocationCell_intNonnegHitAllocation_firstReturnMap`,
  `ncard_allocationCell_intNonnegHitAllocation_firstReturnMap`,
  `setLIntegral_firstReturnTime_eq_one_of_allocation`,
  `setIntegral_firstReturnTimeNat_eq_one_of_allocation`.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal Function Pointwise RealInnerProductSpace

namespace Papers.arxiv_2410_18488

/-! ### Euclidean lattice embedding and almost convex subsets of $\mathbb{Z}^d$ -/

/-- Canonical embedding of the integer lattice $\mathbb{Z}^d$ (`Fin d → ℤ`) into $d$-dimensional
real Euclidean space `EuclideanSpace ℝ (Fin d)`. -/
def intLatticeToEuclidean (d : ℕ) (v : Fin d → ℤ) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun i : Fin d ↦ (v i : ℝ))

theorem intLatticeToEuclidean_def (d : ℕ) (v : Fin d → ℤ) :
    intLatticeToEuclidean d v = WithLp.toLp 2 (fun i : Fin d ↦ (v i : ℝ)) := by rfl

@[simp, grind =]
theorem intLatticeToEuclidean_apply (d : ℕ) (v : Fin d → ℤ) (i : Fin d) :
    intLatticeToEuclidean d v i = (v i : ℝ) := by rfl

@[simp]
theorem intLatticeToEuclidean_zero (d : ℕ) : intLatticeToEuclidean d 0 = 0 := by ext i; simp

@[simp]
theorem intLatticeToEuclidean_add (d : ℕ) (u v : Fin d → ℤ) :
    intLatticeToEuclidean d (u + v) = intLatticeToEuclidean d u + intLatticeToEuclidean d v := by
  ext i; simp

@[simp]
theorem intLatticeToEuclidean_neg (d : ℕ) (v : Fin d → ℤ) :
    intLatticeToEuclidean d (-v) = -intLatticeToEuclidean d v := by ext i; simp

@[simp]
theorem intLatticeToEuclidean_sub (d : ℕ) (u v : Fin d → ℤ) :
    intLatticeToEuclidean d (u - v) = intLatticeToEuclidean d u - intLatticeToEuclidean d v := by
  ext i; simp

/-- The Euclidean embedding of $\mathbb{Z}^d$ into $\mathbb{R}^d$ is injective. -/
theorem intLatticeToEuclidean_injective (d : ℕ) :
    Function.Injective (intLatticeToEuclidean d) :=
  fun _ _ huv ↦ funext fun i ↦
    Int.cast_injective (α := ℝ) (congrArg (fun x : EuclideanSpace ℝ (Fin d) ↦ x i) huv)

/-- The squared Euclidean norm of an embedded integer vector equals the sum of squared coordinate
absolute values as a cast natural number. -/
theorem norm_sq_intLatticeToEuclidean (d : ℕ) (v : Fin d → ℤ) :
    ‖intLatticeToEuclidean d v‖ ^ 2 = ((∑ i : Fin d, (v i).natAbs ^ 2 : ℕ) : ℝ) := by
  rw [EuclideanSpace.real_norm_sq_eq, Nat.cast_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [intLatticeToEuclidean_apply]; simp

/-- A subset $B \subseteq \mathbb{Z}^d$ is almost convex if it contains every integer lattice point
lying in the topological interior of its Euclidean convex hull. -/
def IsAlmostConvex {d : ℕ} (B : Set (Fin d → ℤ)) : Prop :=
  ∀ v : Fin d → ℤ,
    intLatticeToEuclidean d v ∈ interior (convexHull ℝ (intLatticeToEuclidean d '' B)) → v ∈ B

theorem isAlmostConvex_def {d : ℕ} (B : Set (Fin d → ℤ)) :
    IsAlmostConvex B = (∀ v : Fin d → ℤ,
      intLatticeToEuclidean d v ∈ interior (convexHull ℝ (intLatticeToEuclidean d '' B)) →
        v ∈ B) := by rfl

@[simp, grind =]
theorem isAlmostConvex_iff {d : ℕ} {B : Set (Fin d → ℤ)} :
    IsAlmostConvex B ↔ ∀ v : Fin d → ℤ,
      intLatticeToEuclidean d v ∈ interior (convexHull ℝ (intLatticeToEuclidean d '' B)) →
        v ∈ B := Iff.rfl

/-- The lattice trace $\iota^{-1}(C)$ of any convex subset $C \subseteq \mathbb{R}^d$ is almost
convex. -/
theorem isAlmostConvex_preimage_of_convex {d : ℕ} {C : Set (EuclideanSpace ℝ (Fin d))}
    (hC : Convex ℝ C) : IsAlmostConvex (intLatticeToEuclidean d ⁻¹' C) :=
  fun _ hv ↦ convexHull_min (image_preimage_subset (intLatticeToEuclidean d) C) hC
    (interior_subset hv)

/-- The empty subset of $\mathbb{Z}^d$ is almost convex. -/
theorem isAlmostConvex_empty {d : ℕ} : IsAlmostConvex (∅ : Set (Fin d → ℤ)) := by
  intro _ hv; simp at hv

/-- The full lattice $\mathbb{Z}^d$ is almost convex. -/
theorem isAlmostConvex_univ {d : ℕ} : IsAlmostConvex (Set.univ : Set (Fin d → ℤ)) :=
  fun _ _ ↦ trivial

/-- Every singleton subset $\{v_0\} \subseteq \mathbb{Z}^d$ is almost convex. -/
theorem isAlmostConvex_singleton {d : ℕ} (v₀ : Fin d → ℤ) :
    IsAlmostConvex ({v₀} : Set (Fin d → ℤ)) := by
  have hpre : intLatticeToEuclidean d ⁻¹' {intLatticeToEuclidean d v₀} = {v₀} := by
    ext v; simp [(intLatticeToEuclidean_injective d).eq_iff]
  rw [← hpre]
  exact isAlmostConvex_preimage_of_convex (convex_singleton (intLatticeToEuclidean d v₀))

/-- Every coordinate box $\{v \in \mathbb{Z}^d : \forall i, a_i \le v_i \le b_i\}$ is almost
convex. -/
theorem isAlmostConvex_box {d : ℕ} (a b : Fin d → ℤ) :
    IsAlmostConvex {v : Fin d → ℤ | ∀ i : Fin d, a i ≤ v i ∧ v i ≤ b i} := by
  let C : Set (EuclideanSpace ℝ (Fin d)) :=
    ⋂ i : Fin d, EuclideanSpace.projₗ i ⁻¹' Set.Icc (a i : ℝ) (b i : ℝ)
  have hC : Convex ℝ C :=
    convex_iInter fun i ↦ (convex_Icc (a i : ℝ) (b i : ℝ)).linear_preimage (EuclideanSpace.projₗ i)
  have hpre : intLatticeToEuclidean d ⁻¹' C =
      {v : Fin d → ℤ | ∀ i : Fin d, a i ≤ v i ∧ v i ≤ b i} := by ext v; simp [C]
  exact hpre ▸ isAlmostConvex_preimage_of_convex hC

/-- Three-vertex planar triangle configuration $\{(0, 0), (3, 0), (0, 3)\} \subseteq \mathbb{Z}^2$
serving as a concrete non-almost-convex benchmark. -/
def triangleVerticesZ2 : Set (Fin 2 → ℤ) := {![0, 0], ![3, 0], ![0, 3]}

theorem triangleVerticesZ2_def :
    triangleVerticesZ2 = {![0, 0], ![3, 0], ![0, 3]} := by rfl

/-- The three-point vertex set $\{(0, 0), (3, 0), (0, 3)\} \subseteq \mathbb{Z}^2$ is not almost
convex, because $(1, 1)$ lies in the open interior of its Euclidean convex hull while
$(1, 1) \notin \{(0, 0), (3, 0), (0, 3)\}$. -/
theorem not_isAlmostConvex_triangleVerticesZ2 : ¬ IsAlmostConvex triangleVerticesZ2 := by
  intro hconv
  let S : Set (EuclideanSpace ℝ (Fin 2)) := intLatticeToEuclidean 2 '' triangleVerticesZ2
  let U : Set (EuclideanSpace ℝ (Fin 2)) :=
    {x : EuclideanSpace ℝ (Fin 2) | 0 < x 0 ∧ 0 < x 1 ∧ x 0 + x 1 < 3}
  have hcont0 : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) := PiLp.continuous_apply 2 _ 0
  have hcont1 : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) := PiLp.continuous_apply 2 _ 1
  have hU_open : IsOpen U :=
    (isOpen_lt continuous_const hcont0).inter <|
      (isOpen_lt continuous_const hcont1).inter (isOpen_lt (hcont0.add hcont1) continuous_const)
  have hU_sub : U ⊆ convexHull ℝ S := by
    intro x ⟨hx0, hx1, hsum⟩
    have h00 : intLatticeToEuclidean 2 ![0, 0] ∈ convexHull ℝ S :=
      subset_convexHull ℝ S ⟨![0, 0], Or.inl rfl, rfl⟩
    have h30 : intLatticeToEuclidean 2 ![3, 0] ∈ convexHull ℝ S :=
      subset_convexHull ℝ S ⟨![3, 0], Or.inr (Or.inl rfl), rfl⟩
    have h03 : intLatticeToEuclidean 2 ![0, 3] ∈ convexHull ℝ S :=
      subset_convexHull ℝ S ⟨![0, 3], Or.inr (Or.inr rfl), rfl⟩
    have hsum_pos : 0 < x 0 + x 1 := by linarith
    let t : ℝ := x 1 / (x 0 + x 1)
    have ht0 : 0 ≤ t := div_nonneg hx1.le hsum_pos.le
    have ht1 : 0 ≤ 1 - t := by
      have hsub_eq : 1 - t = x 0 / (x 0 + x 1) := by dsimp [t]; field_simp [hsum_pos.ne']; ring
      exact hsub_eq ▸ div_nonneg hx0.le hsum_pos.le
    let q : EuclideanSpace ℝ (Fin 2) :=
      (1 - t) • intLatticeToEuclidean 2 ![3, 0] + t • intLatticeToEuclidean 2 ![0, 3]
    have hq : q ∈ convexHull ℝ S := (convex_convexHull ℝ S) h30 h03 ht1 ht0 (by ring)
    let s : ℝ := (x 0 + x 1) / 3
    have hs0 : 0 ≤ s := by dsimp [s]; linarith
    have hs1 : 0 ≤ 1 - s := by dsimp [s]; linarith
    have hx_comb : (1 - s) • intLatticeToEuclidean 2 ![0, 0] + s • q = x := by
      ext i; fin_cases i
      · simp [q, s, t]; field_simp [hsum_pos.ne']; ring
      · simp [q, s, t]; field_simp [hsum_pos.ne']
    exact hx_comb ▸ (convex_convexHull ℝ S) h00 hq hs1 hs0 (by ring)
  have h11_memU : intLatticeToEuclidean 2 ![1, 1] ∈ U := by
    refine ⟨?_, ?_, ?_⟩ <;> norm_num [intLatticeToEuclidean_apply]
  have h11_tri := hconv ![1, 1] (mem_interior.mpr ⟨U, hU_sub, hU_open, h11_memU⟩)
  rcases h11_tri with h | h | h
  · have h0 := congrArg (fun v : Fin 2 → ℤ ↦ v 0) h; norm_num at h0
  · have h1 := congrArg (fun v : Fin 2 → ℤ ↦ v 1) h; norm_num at h1
  · have h0 := congrArg (fun v : Fin 2 → ℤ ↦ v 0) h; norm_num at h0

/-- In dimension $d = 1$, a subset $B \subseteq (\mathrm{Fin}\,1 \to \mathbb{Z})$ is almost convex
if and only if $B$ is the intersection of $\mathbb{Z}$ with an order-connected subset (real
interval) $I \subseteq \mathbb{R}$. -/
theorem isAlmostConvex_fin_one_iff_exists_ordConnected {B : Set (Fin 1 → ℤ)} :
    IsAlmostConvex B ↔
      ∃ I : Set ℝ, I.OrdConnected ∧ B = {v : Fin 1 → ℤ | (v 0 : ℝ) ∈ I} := by
  constructor
  · intro hB
    let S₀ : Set ℝ := (fun v : Fin 1 → ℤ ↦ (v 0 : ℝ)) '' B
    refine ⟨convexHull ℝ S₀, (convex_convexHull ℝ S₀).ordConnected, ?_⟩
    ext v; simp only [Set.mem_ofPred_eq]
    refine ⟨fun hv ↦ subset_convexHull ℝ S₀ ⟨v, hv, rfl⟩, fun hvI ↦ ?_⟩
    by_contra hv_not
    have hv_not_S₀ : (v 0 : ℝ) ∉ S₀ := by
      rintro ⟨u, huB, huv⟩
      have heq : u = v := funext fun i ↦ by
        rw [Subsingleton.elim i 0]; exact Int.cast_injective (α := ℝ) huv
      exact hv_not (heq ▸ huB)
    have hex_lt : ∃ u₁ ∈ B, (u₁ 0 : ℝ) < (v 0 : ℝ) := by
      by_contra hno_lt; push Not at hno_lt
      have hsub : S₀ ⊆ Set.Ioi (v 0 : ℝ) := by
        rintro _ ⟨u, huB, rfl⟩
        exact lt_of_le_of_ne (hno_lt u huB) fun heq ↦ hv_not_S₀ ⟨u, huB, heq.symm⟩
      exact lt_irrefl (v 0 : ℝ) (convexHull_min hsub (convex_Ioi (v 0 : ℝ)) hvI)
    have hex_gt : ∃ u₂ ∈ B, (v 0 : ℝ) < (u₂ 0 : ℝ) := by
      by_contra hno_gt; push Not at hno_gt
      have hsub : S₀ ⊆ Set.Iio (v 0 : ℝ) := by
        rintro _ ⟨u, huB, rfl⟩
        exact lt_of_le_of_ne (hno_gt u huB) fun heq ↦ hv_not_S₀ ⟨u, huB, heq⟩
      exact lt_irrefl (v 0 : ℝ) (convexHull_min hsub (convex_Iio (v 0 : ℝ)) hvI)
    obtain ⟨u₁, hu₁B, hlt₁⟩ := hex_lt
    obtain ⟨u₂, hu₂B, hlt₂⟩ := hex_gt
    let U : Set (EuclideanSpace ℝ (Fin 1)) :=
      {x : EuclideanSpace ℝ (Fin 1) | (u₁ 0 : ℝ) < x 0 ∧ x 0 < (u₂ 0 : ℝ)}
    have hcont0 : Continuous (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) := PiLp.continuous_apply 2 _ 0
    have hU_open : IsOpen U :=
      (isOpen_lt continuous_const hcont0).inter (isOpen_lt hcont0 continuous_const)
    have hU_sub : U ⊆ convexHull ℝ (intLatticeToEuclidean 1 '' B) := by
      intro x ⟨hx₁, hx₂⟩
      have hdiff_pos : 0 < (u₂ 0 : ℝ) - (u₁ 0 : ℝ) := by linarith
      let t : ℝ := (x 0 - (u₁ 0 : ℝ)) / ((u₂ 0 : ℝ) - (u₁ 0 : ℝ))
      have ht0 : 0 ≤ t := div_nonneg (by linarith) hdiff_pos.le
      have ht1 : 0 ≤ 1 - t := by
        have h1t : 1 - t = ((u₂ 0 : ℝ) - x 0) / ((u₂ 0 : ℝ) - (u₁ 0 : ℝ)) := by
          dsimp [t]; field_simp [hdiff_pos.ne']; ring
        exact h1t ▸ div_nonneg (by linarith) hdiff_pos.le
      have hx_eq : (1 - t) • intLatticeToEuclidean 1 u₁ + t • intLatticeToEuclidean 1 u₂ = x := by
        ext i; rw [Subsingleton.elim i 0]
        change (1 - t) * (u₁ 0 : ℝ) + t * (u₂ 0 : ℝ) = x 0
        dsimp [t]; field_simp [hdiff_pos.ne']; ring
      exact hx_eq ▸ (convex_convexHull ℝ (intLatticeToEuclidean 1 '' B))
        (subset_convexHull ℝ _ ⟨u₁, hu₁B, rfl⟩)
        (subset_convexHull ℝ _ ⟨u₂, hu₂B, rfl⟩) ht1 ht0 (by ring)
    exact hv_not (hB v (mem_interior.mpr ⟨U, hU_sub, hU_open, hlt₁, hlt₂⟩))
  · rintro ⟨I, hI, rfl⟩
    let C : Set (EuclideanSpace ℝ (Fin 1)) := {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ I}
    have hC : Convex ℝ C := hI.convex.linear_preimage (EuclideanSpace.projₗ 0)
    have hpre : intLatticeToEuclidean 1 ⁻¹' C = {v : Fin 1 → ℤ | (v 0 : ℝ) ∈ I} := by
      ext v; simp [C]
    exact hpre ▸ isAlmostConvex_preimage_of_convex hC

/-! ### Norm-monotone enumeration of $\mathbb{Z}^d$ and perturbed Voronoi sandwich -/

/-- Sum of squared absolute values of the coordinates of $v \in \mathbb{Z}^d$. -/
private def intLatticeSqNorm {d : ℕ} (v : Fin d → ℤ) : ℕ :=
  ∑ i : Fin d, (v i).natAbs ^ 2

@[simp]
private theorem intLatticeSqNorm_zero (d : ℕ) : intLatticeSqNorm (0 : Fin d → ℤ) = 0 := by
  simp [intLatticeSqNorm]

private theorem norm_intLatticeToEuclidean_lt_iff {d : ℕ} {u v : Fin d → ℤ} :
    ‖intLatticeToEuclidean d u‖ < ‖intLatticeToEuclidean d v‖ ↔
      intLatticeSqNorm u < intLatticeSqNorm v := by
  rw [← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_intLatticeToEuclidean,
    norm_sq_intLatticeToEuclidean, Nat.cast_lt]; rfl

/-- Finite spherical shell $\{v \in \mathbb{Z}^d : \sum_i |v_i|^2 = k\}$. -/
private def intLatticeShell (d k : ℕ) : Finset (Fin d → ℤ) :=
  (Fintype.piFinset fun _ : Fin d ↦ Finset.Icc (-(k : ℤ)) (k : ℤ)).filter
    (fun v ↦ intLatticeSqNorm v = k)

private theorem mem_intLatticeShell_iff {d k : ℕ} {v : Fin d → ℤ} :
    v ∈ intLatticeShell d k ↔ intLatticeSqNorm v = k := by
  simp only [intLatticeShell, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc,
    and_iff_right_iff_imp]
  intro hk i
  have hle_sq : (v i).natAbs ^ 2 ≤ k := by
    rw [← hk, intLatticeSqNorm]
    exact Finset.single_le_sum (f := fun j : Fin d ↦ (v j).natAbs ^ 2)
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
  have hle_abs : (v i).natAbs ≤ k := (Nat.le_self_pow two_ne_zero (v i).natAbs).trans hle_sq
  omega

private theorem intLatticeShell_zero_eq (d : ℕ) : intLatticeShell d 0 = {0} := by
  ext v; rw [mem_intLatticeShell_iff, Finset.mem_singleton]
  simp only [intLatticeSqNorm, Finset.sum_eq_zero_iff, Finset.mem_univ, forall_true_left,
    sq_eq_zero_iff, Int.natAbs_eq_zero]
  exact funext_iff.symm

/-- Canonical equivalence between `intLatticeShell d k` and `Fin (intLatticeShell d k).card`. -/
private noncomputable def intLatticeShellEquivFin (d k : ℕ) :
    intLatticeShell d k ≃ Fin (intLatticeShell d k).card :=
  (Fintype.equivFin (intLatticeShell d k)).trans (finCongr (Fintype.card_coe _))

/-- Cumulative cardinality of shells strictly below squared norm `k`. -/
private def intLatticeShellOffset (d k : ℕ) : ℕ :=
  ∑ j ∈ Finset.range k, (intLatticeShell d j).card

private noncomputable def intLatticeShellCode (d k : ℕ) (x : intLatticeShell d k) : ℕ :=
  intLatticeShellOffset d k + (intLatticeShellEquivFin d k x).1

private theorem intLatticeShellCode_lt_succ (d k : ℕ) (x : intLatticeShell d k) :
    intLatticeShellCode d k x < intLatticeShellOffset d (k + 1) := by
  rw [intLatticeShellCode, intLatticeShellOffset, intLatticeShellOffset, Finset.sum_range_succ]
  exact Nat.add_lt_add_left (intLatticeShellEquivFin d k x).2 _

private theorem intLatticeShellOffset_mono (d : ℕ) : Monotone (intLatticeShellOffset d) :=
  fun _ _ hmn ↦ Finset.sum_le_sum_of_subset (Finset.range_mono hmn)

private theorem intLatticeShellCode_lt_of_lt {d k₁ k₂ : ℕ} (hlt : k₁ < k₂)
    (x₁ : intLatticeShell d k₁) (x₂ : intLatticeShell d k₂) :
    intLatticeShellCode d k₁ x₁ < intLatticeShellCode d k₂ x₂ :=
  (intLatticeShellCode_lt_succ d k₁ x₁).trans_le <|
    (intLatticeShellOffset_mono d hlt).trans (Nat.le_add_right _ _)

private theorem intLatticeShellCode_injective {d k₁ k₂ : ℕ}
    {x₁ : intLatticeShell d k₁} {x₂ : intLatticeShell d k₂}
    (heq : intLatticeShellCode d k₁ x₁ = intLatticeShellCode d k₂ x₂) : x₁.1 = x₂.1 := by
  have hk : k₁ = k₂ := by
    rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
    · exact False.elim ((intLatticeShellCode_lt_of_lt hlt x₁ x₂).ne heq)
    · rfl
    · exact False.elim ((intLatticeShellCode_lt_of_lt hgt x₂ x₁).ne heq.symm)
  subst hk
  exact congrArg Subtype.val
    ((intLatticeShellEquivFin d k₁).injective (Fin.ext (Nat.add_left_cancel heq)))

/-- Explicit norm-monotone encoding $\mathbb{Z}^d \to \mathbb{N}$ via spherical shells. -/
private noncomputable def encodeNormMonotone (d : ℕ) (v : Fin d → ℤ) : ℕ :=
  intLatticeShellCode d (intLatticeSqNorm v) ⟨v, mem_intLatticeShell_iff.mpr rfl⟩

private theorem encodeNormMonotone_coe {d k : ℕ} (x : intLatticeShell d k) :
    encodeNormMonotone d x.1 = intLatticeShellCode d k x := by
  rcases x with ⟨v, hv⟩
  have hk : intLatticeSqNorm v = k := mem_intLatticeShell_iff.mp hv
  subst hk; rfl

private theorem encodeNormMonotone_zero (d : ℕ) : encodeNormMonotone d 0 = 0 := by
  have hx0 : (0 : Fin d → ℤ) ∈ intLatticeShell d 0 :=
    mem_intLatticeShell_iff.mpr (intLatticeSqNorm_zero d)
  rw [show (0 : Fin d → ℤ) = (⟨0, hx0⟩ : intLatticeShell d 0).1 from rfl, encodeNormMonotone_coe]
  have hlt := intLatticeShellCode_lt_succ d 0 ⟨0, hx0⟩
  have hcard : (intLatticeShell d 0).card = 1 := by
    rw [intLatticeShell_zero_eq, Finset.card_singleton]
  rw [zero_add, intLatticeShellOffset, Finset.range_one, Finset.sum_singleton, hcard] at hlt
  omega

private theorem encodeNormMonotone_lt_of_sqNorm_lt {d : ℕ} {u v : Fin d → ℤ}
    (hlt : intLatticeSqNorm u < intLatticeSqNorm v) :
    encodeNormMonotone d u < encodeNormMonotone d v :=
  intLatticeShellCode_lt_of_lt hlt _ _

private theorem encodeNormMonotone_bijective {d : ℕ} (hd : 1 ≤ d) :
    Function.Bijective (encodeNormMonotone d) := by
  refine ⟨fun _ _ huv ↦ intLatticeShellCode_injective huv, fun n ↦ ?_⟩
  classical
  have hex_offset : ∃ K : ℕ, n < intLatticeShellOffset d K := by
    refine ⟨n ^ 2 + 1, ?_⟩
    let i₀ : Fin d := ⟨0, hd⟩
    have hnonempty : ∀ m : ℕ, 1 ≤ (intLatticeShell d (m ^ 2)).card := fun m ↦ by
      let w : Fin d → ℤ := fun i ↦ if i = i₀ then (m : ℤ) else 0
      have hw_pt : ∀ i : Fin d, (w i).natAbs ^ 2 = if i = i₀ then m ^ 2 else 0 :=
        fun i ↦ by by_cases hi : i = i₀ <;> simp [w, hi]
      exact Finset.card_pos.mpr ⟨w, mem_intLatticeShell_iff.mpr (by simp [intLatticeSqNorm, hw_pt])⟩
    let sqImg : Finset ℕ := (Finset.range (n + 1)).image (fun m : ℕ ↦ m ^ 2)
    have hsub : sqImg ⊆ Finset.range (n ^ 2 + 1) := fun j hj ↦ by
      rcases Finset.mem_image.mp hj with ⟨m, hm, rfl⟩
      rw [Finset.mem_range] at hm ⊢
      have hm_le : m ≤ n := by omega
      nlinarith
    have hinj_sq : Set.InjOn (fun m : ℕ ↦ m ^ 2) (Finset.range (n + 1)) :=
      fun _ _ _ _ hab ↦ by nlinarith
    have hcard_sq : sqImg.card = n + 1 := by
      rw [Finset.card_image_of_injOn hinj_sq, Finset.card_range]
    have hsum_ge : n + 1 ≤ ∑ j ∈ sqImg, (intLatticeShell d j).card := by
      have hone : n + 1 = ∑ _ ∈ sqImg, 1 := by
        rw [Finset.sum_const, smul_eq_mul, mul_one, hcard_sq]
      rw [hone]
      refine Finset.sum_le_sum fun j hj ↦ ?_
      rcases Finset.mem_image.mp hj with ⟨m, _, rfl⟩
      exact hnonempty m
    have hle_offset := Finset.sum_le_sum_of_subset (f := fun j ↦ (intLatticeShell d j).card) hsub
    change _ ≤ intLatticeShellOffset d (n ^ 2 + 1) at hle_offset
    omega
  let K₀ : ℕ := Nat.find hex_offset
  have hK₀_spec : n < intLatticeShellOffset d K₀ := Nat.find_spec hex_offset
  have hK₀_pos : 0 < K₀ := by
    by_contra h0
    have hK0 : K₀ = 0 := by omega
    rw [hK0] at hK₀_spec; simp [intLatticeShellOffset] at hK₀_spec
  let k : ℕ := K₀ - 1
  have hge : intLatticeShellOffset d k ≤ n :=
    not_lt.mp (Nat.find_min hex_offset (by omega : k < K₀))
  have hlt_succ : n < intLatticeShellOffset d k + (intLatticeShell d k).card := by
    have h1 : intLatticeShellOffset d K₀ =
        intLatticeShellOffset d k + (intLatticeShell d k).card := by
      have hk_succ : k + 1 = K₀ := by omega
      rw [← hk_succ, intLatticeShellOffset, intLatticeShellOffset, Finset.sum_range_succ]
    omega
  let x : intLatticeShell d k :=
    (intLatticeShellEquivFin d k).symm ⟨n - intLatticeShellOffset d k, by omega⟩
  refine ⟨x.1, (encodeNormMonotone_coe x).trans ?_⟩
  simp only [intLatticeShellCode, x, Equiv.apply_symm_apply]; omega

/-- Bijection $g : \mathbb{N} \simeq (\mathrm{Fin}\,d \to \mathbb{Z})$ for $d \ge 1$ sending $0$ to
$0$ such that the Euclidean norm $n \mapsto \|g(n)\|$ is monotone non-decreasing. -/
noncomputable def normMonotoneIntLatticeEquiv {d : ℕ} (hd : 1 ≤ d) : ℕ ≃ (Fin d → ℤ) :=
  (Equiv.ofBijective (encodeNormMonotone d) (encodeNormMonotone_bijective hd)).symm

@[simp]
theorem normMonotoneIntLatticeEquiv_zero {d : ℕ} (hd : 1 ≤ d) :
    normMonotoneIntLatticeEquiv hd 0 = 0 := by
  rw [normMonotoneIntLatticeEquiv, Equiv.symm_apply_eq, Equiv.ofBijective_apply]
  exact (encodeNormMonotone_zero d).symm

/-- Under `normMonotoneIntLatticeEquiv`, the Euclidean norm $n \mapsto \|\iota(g(n))\|$ is monotone
non-decreasing. -/
theorem monotone_norm_normMonotoneIntLatticeEquiv {d : ℕ} (hd : 1 ≤ d) :
    Monotone (fun n : ℕ ↦ ‖intLatticeToEuclidean d (normMonotoneIntLatticeEquiv hd n)‖) := by
  intro m n hmn
  by_contra! hlt
  have hcode := encodeNormMonotone_lt_of_sqNorm_lt (norm_intLatticeToEuclidean_lt_iff.mp hlt)
  have hcode_n : encodeNormMonotone d (normMonotoneIntLatticeEquiv hd n) = n :=
    Equiv.ofBijective_apply_symm_apply _ (encodeNormMonotone_bijective hd) n
  have hcode_m : encodeNormMonotone d (normMonotoneIntLatticeEquiv hd m) = m :=
    Equiv.ofBijective_apply_symm_apply _ (encodeNormMonotone_bijective hd) m
  omega

/-- Return configuration $W_x = \{w \in \mathbb{Z}^d : \mathrm{ofAdd}(w) \cdot x \in A\}$ of
lattice shifts sending $x$ into $A$. -/
def returnConfig {d : ℕ} {X : Type*} [MulAction (Multiplicative (Fin d → ℤ)) X]
    (A : Set X) (x : X) : Set (Fin d → ℤ) :=
  {w : Fin d → ℤ | Multiplicative.ofAdd w • x ∈ A}

theorem returnConfig_def {d : ℕ} {X : Type*} [MulAction (Multiplicative (Fin d → ℤ)) X]
    (A : Set X) (x : X) :
    returnConfig A x = {w : Fin d → ℤ | Multiplicative.ofAdd w • x ∈ A} := by rfl

@[simp, grind =]
theorem mem_returnConfig_iff {d : ℕ} {X : Type*} [MulAction (Multiplicative (Fin d → ℤ)) X]
    {A : Set X} {x : X} {w : Fin d → ℤ} :
    w ∈ returnConfig A x ↔ Multiplicative.ofAdd w • x ∈ A := Iff.rfl

theorem zero_mem_returnConfig {d : ℕ} {X : Type*} [MulAction (Multiplicative (Fin d → ℤ)) X]
    {A : Set X} {x : X} (hx : x ∈ A) : (0 : Fin d → ℤ) ∈ returnConfig A x := by
  simpa [mem_returnConfig_iff] using hx

/-- Strict Euclidean Voronoi lattice cell of $0$ relative to $W_x$:
$B^<(x) = \{v \in \mathbb{Z}^d : \forall w \in W_x \setminus \{0\},
\|\iota(v)\| < \|\iota(w + v)\|\}$. -/
def strictVoronoiCell {d : ℕ} {X : Type*} [MulAction (Multiplicative (Fin d → ℤ)) X]
    (A : Set X) (x : X) : Set (Fin d → ℤ) :=
  {v : Fin d → ℤ | ∀ w ∈ returnConfig A x, w ≠ 0 →
    ‖intLatticeToEuclidean d v‖ < ‖intLatticeToEuclidean d (w + v)‖}

theorem strictVoronoiCell_def {d : ℕ} {X : Type*} [MulAction (Multiplicative (Fin d → ℤ)) X]
    (A : Set X) (x : X) :
    strictVoronoiCell A x = {v : Fin d → ℤ | ∀ w ∈ returnConfig A x, w ≠ 0 →
      ‖intLatticeToEuclidean d v‖ < ‖intLatticeToEuclidean d (w + v)‖} := by rfl

@[simp, grind =]
theorem mem_strictVoronoiCell_iff {d : ℕ} {X : Type*} [MulAction (Multiplicative (Fin d → ℤ)) X]
    {A : Set X} {x : X} {v : Fin d → ℤ} :
    v ∈ strictVoronoiCell A x ↔ ∀ w ∈ returnConfig A x, w ≠ 0 →
      ‖intLatticeToEuclidean d v‖ < ‖intLatticeToEuclidean d (w + v)‖ := Iff.rfl

/-- Weak (closed) Euclidean Voronoi lattice cell of $0$ relative to $W_x$:
$B^{\le}(x) = \{v \in \mathbb{Z}^d : \forall w \in W_x, \|\iota(v)\| \le \|\iota(w + v)\|\}$. -/
def weakVoronoiCell {d : ℕ} {X : Type*} [MulAction (Multiplicative (Fin d → ℤ)) X]
    (A : Set X) (x : X) : Set (Fin d → ℤ) :=
  {v : Fin d → ℤ | ∀ w ∈ returnConfig A x,
    ‖intLatticeToEuclidean d v‖ ≤ ‖intLatticeToEuclidean d (w + v)‖}

theorem weakVoronoiCell_def {d : ℕ} {X : Type*} [MulAction (Multiplicative (Fin d → ℤ)) X]
    (A : Set X) (x : X) :
    weakVoronoiCell A x = {v : Fin d → ℤ | ∀ w ∈ returnConfig A x,
      ‖intLatticeToEuclidean d v‖ ≤ ‖intLatticeToEuclidean d (w + v)‖} := by rfl

@[simp, grind =]
theorem mem_weakVoronoiCell_iff {d : ℕ} {X : Type*} [MulAction (Multiplicative (Fin d → ℤ)) X]
    {A : Set X} {x : X} {v : Fin d → ℤ} :
    v ∈ weakVoronoiCell A x ↔ ∀ w ∈ returnConfig A x,
      ‖intLatticeToEuclidean d v‖ ≤ ‖intLatticeToEuclidean d (w + v)‖ := Iff.rfl

/-- Order characterization of the first-hit allocation cell on $\mathbb{Z}^d$: for $x \in A$ and
any bijection $g : \mathbb{N} \simeq \mathbb{Z}^d$, $v \in \mathrm{toAdd} '' B_\kappa(x)$ if and
only if $g^{-1}(v) \le g^{-1}(w + v)$ for every $w \in W_x$. -/
theorem mem_toAdd_allocationCell_firstHitAllocation_iff {d : ℕ} {X : Type*}
    [MulAction (Multiplicative (Fin d → ℤ)) X] (g : ℕ ≃ (Fin d → ℤ))
    {A : Set X} {x : X} (hx : x ∈ A) {v : Fin d → ℤ} :
    v ∈ Multiplicative.toAdd ''
        allocationCell (firstHitAllocation (g.trans Multiplicative.ofAdd) A) x ↔
      ∀ w ∈ returnConfig A x, g.symm v ≤ g.symm (w + v) := by
  have himg : v ∈ Multiplicative.toAdd ''
        allocationCell (firstHitAllocation (g.trans Multiplicative.ofAdd) A) x ↔
      Multiplicative.ofAdd v ∈
        allocationCell (firstHitAllocation (g.trans Multiplicative.ofAdd) A) x := by simp
  rw [himg, mem_allocationCell_firstHitAllocation_iff (g.trans Multiplicative.ofAdd) hx]
  simp only [Equiv.trans_apply, Equiv.symm_trans_apply, Multiplicative.ofAdd_symm_eq, toAdd_ofAdd]
  constructor
  · intro hmin w hw
    rw [mem_returnConfig_iff] at hw
    by_contra! hlt
    have hact :
        Multiplicative.ofAdd (g (g.symm (w + v))) • ((Multiplicative.ofAdd v)⁻¹ • x) ∈ A := by
      rwa [smul_smul, g.apply_symm_apply, ← ofAdd_neg, ← ofAdd_add, add_neg_cancel_right]
    exact hmin (g.symm (w + v)) hlt hact
  · intro hall n hn hmem
    have hact : Multiplicative.ofAdd (g n - v) • x ∈ A := by
      rwa [smul_smul, ← ofAdd_neg, ← ofAdd_add, ← sub_eq_add_neg] at hmem
    have hle := hall (g n - v) hact
    rw [sub_add_cancel, g.symm_apply_apply] at hle; omega

/-- Lower Voronoi inclusion $B^<(x) \subseteq \mathrm{toAdd} '' B_\kappa(x)$ whenever
$n \mapsto \|\iota(g(n))\|$ is monotone non-decreasing and $x \in A$. -/
theorem strictVoronoiCell_subset_toAdd_allocationCell_firstHitAllocation {d : ℕ} {X : Type*}
    [MulAction (Multiplicative (Fin d → ℤ)) X] {g : ℕ ≃ (Fin d → ℤ)}
    (hg : Monotone (fun n : ℕ ↦ ‖intLatticeToEuclidean d (g n)‖))
    {A : Set X} {x : X} (hx : x ∈ A) :
    strictVoronoiCell A x ⊆
      Multiplicative.toAdd ''
        allocationCell (firstHitAllocation (g.trans Multiplicative.ofAdd) A) x := by
  intro v hv
  rw [mem_toAdd_allocationCell_firstHitAllocation_iff g hx]
  intro w hw
  by_cases hw0 : w = 0
  · subst hw0; simp
  · have hlt := hv w hw hw0
    by_contra! hord
    have hle := hg hord.le
    dsimp only at hle
    rw [g.apply_symm_apply, g.apply_symm_apply] at hle
    exact not_le_of_gt hlt hle

/-- Upper Voronoi inclusion $\mathrm{toAdd} '' B_\kappa(x) \subseteq B^{\le}(x)$ whenever
$n \mapsto \|\iota(g(n))\|$ is monotone non-decreasing and $x \in A$. -/
theorem toAdd_allocationCell_firstHitAllocation_subset_weakVoronoiCell {d : ℕ} {X : Type*}
    [MulAction (Multiplicative (Fin d → ℤ)) X] {g : ℕ ≃ (Fin d → ℤ)}
    (hg : Monotone (fun n : ℕ ↦ ‖intLatticeToEuclidean d (g n)‖))
    {A : Set X} {x : X} (hx : x ∈ A) :
    Multiplicative.toAdd ''
        allocationCell (firstHitAllocation (g.trans Multiplicative.ofAdd) A) x ⊆
      weakVoronoiCell A x := by
  intro v hv w hw
  rw [mem_toAdd_allocationCell_firstHitAllocation_iff g hx] at hv
  have hle := hg (hv w hw)
  dsimp only at hle
  rwa [g.apply_symm_apply, g.apply_symm_apply] at hle

private theorem euclidean_norm_le_norm_add_iff {d : ℕ} {y u : EuclideanSpace ℝ (Fin d)} :
    ‖y‖ ≤ ‖u + y‖ ↔ ⟪y, -u⟫ ≤ (1 / 2 : ℝ) * ‖u‖ ^ 2 := by
  rw [← sq_le_sq₀ (norm_nonneg y) (norm_nonneg (u + y)), norm_add_sq_real, inner_neg_right,
    real_inner_comm u y]
  constructor <;> intro h <;> linarith

private theorem euclidean_norm_lt_norm_add_iff {d : ℕ} {y u : EuclideanSpace ℝ (Fin d)} :
    ‖y‖ < ‖u + y‖ ↔ ⟪y, -u⟫ < (1 / 2 : ℝ) * ‖u‖ ^ 2 := by
  rw [← sq_lt_sq₀ (norm_nonneg y) (norm_nonneg (u + y)), norm_add_sq_real, inner_neg_right,
    real_inner_comm u y]
  constructor <;> intro h <;> linarith

/-- Every point $z$ in the Euclidean interior of the convex hull of $\iota '' B^{\le}(x)$ satisfies
the strict Voronoi inequality $\|z\| < \|\iota(w) + z\|$ for every nonzero $w \in W_x$. -/
theorem norm_lt_norm_add_of_mem_interior_convexHull_weakVoronoiCell {d : ℕ} {X : Type*}
    [MulAction (Multiplicative (Fin d → ℤ)) X] {A : Set X} {x : X}
    {z : EuclideanSpace ℝ (Fin d)}
    (hz : z ∈ interior (convexHull ℝ (intLatticeToEuclidean d '' weakVoronoiCell A x)))
    {w : Fin d → ℤ} (hw : w ∈ returnConfig A x) (hw0 : w ≠ 0) :
    ‖z‖ < ‖intLatticeToEuclidean d w + z‖ := by
  let u : EuclideanSpace ℝ (Fin d) := intLatticeToEuclidean d w
  have hu_ne : u ≠ 0 := fun hu0 ↦
    hw0 ((intLatticeToEuclidean_injective d) (hu0.trans (intLatticeToEuclidean_zero d).symm))
  have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu_ne
  let H : Set (EuclideanSpace ℝ (Fin d)) :=
    {y : EuclideanSpace ℝ (Fin d) | ⟪y, -u⟫ ≤ (1 / 2 : ℝ) * ‖u‖ ^ 2}
  have hH_conv : Convex ℝ H := by
    intro y₁ hy₁ y₂ hy₂ a b ha hb hab
    change ⟪a • y₁ + b • y₂, -u⟫ ≤ (1 / 2 : ℝ) * ‖u‖ ^ 2
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
    change ⟪y₁, -u⟫ ≤ (1 / 2 : ℝ) * ‖u‖ ^ 2 at hy₁
    change ⟪y₂, -u⟫ ≤ (1 / 2 : ℝ) * ‖u‖ ^ 2 at hy₂
    calc a * ⟪y₁, -u⟫ + b * ⟪y₂, -u⟫
        ≤ a * ((1 / 2 : ℝ) * ‖u‖ ^ 2) + b * ((1 / 2 : ℝ) * ‖u‖ ^ 2) := by nlinarith
      _ = (a + b) * ((1 / 2 : ℝ) * ‖u‖ ^ 2) := by ring
      _ = (1 / 2 : ℝ) * ‖u‖ ^ 2 := by rw [hab, one_mul]
  have himg_sub : intLatticeToEuclidean d '' weakVoronoiCell A x ⊆ H := by
    rintro _ ⟨v, hv, rfl⟩
    exact euclidean_norm_le_norm_add_iff.mp (by simpa [u, intLatticeToEuclidean_add] using hv w hw)
  have hhull_sub := convexHull_min himg_sub hH_conv
  obtain ⟨ε, hε_pos, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hz)
  let δ : ℝ := ε / (2 * ‖u‖)
  have hδ_pos : 0 < δ := div_pos hε_pos (by positivity)
  have hpert_ball : z - δ • u ∈ Metric.ball z ε := by
    rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_eq_abs,
      abs_of_pos hδ_pos]
    have hcalc : δ * ‖u‖ = ε / 2 := by dsimp [δ]; field_simp [hu_pos.ne']
    linarith
  have hpert_H : ⟪z - δ • u, -u⟫ ≤ (1 / 2 : ℝ) * ‖u‖ ^ 2 := hhull_sub (hball hpert_ball)
  simp only [inner_sub_left, real_inner_smul_left, inner_neg_right,
    real_inner_self_eq_norm_sq] at hpert_H
  have hstrict : ⟪z, -u⟫ < (1 / 2 : ℝ) * ‖u‖ ^ 2 := by
    rw [inner_neg_right]
    have hpos_prod : 0 < δ * ‖u‖ ^ 2 := by positivity
    linarith
  exact euclidean_norm_lt_norm_add_iff.mpr hstrict

/-- For any norm-monotone bijection $g : \mathbb{N} \simeq \mathbb{Z}^d$ and any $x \in A$, the
first-hit allocation cell $\mathrm{toAdd} '' B_\kappa(x) \subseteq \mathbb{Z}^d$ is almost convex.
-/
theorem isAlmostConvex_toAdd_allocationCell_firstHitAllocation {d : ℕ} {X : Type*}
    [MulAction (Multiplicative (Fin d → ℤ)) X] {g : ℕ ≃ (Fin d → ℤ)}
    (hg : Monotone (fun n : ℕ ↦ ‖intLatticeToEuclidean d (g n)‖))
    {A : Set X} {x : X} (hx : x ∈ A) :
    IsAlmostConvex
      (Multiplicative.toAdd ''
        allocationCell (firstHitAllocation (g.trans Multiplicative.ofAdd) A) x) := by
  intro v hv
  have hsub_weak := toAdd_allocationCell_firstHitAllocation_subset_weakVoronoiCell hg hx
  have hv_weak_int := interior_mono (convexHull_mono (image_mono hsub_weak)) hv
  have hv_strict : v ∈ strictVoronoiCell A x := fun w hw hw0 ↦ by
    rw [intLatticeToEuclidean_add]
    exact norm_lt_norm_add_of_mem_interior_convexHull_weakVoronoiCell hv_weak_int hw hw0
  exact strictVoronoiCell_subset_toAdd_allocationCell_firstHitAllocation hg hx hv_strict

/-! ### Universal almost convex Kac shape sequences for $\mathbb{Z}^d$-actions -/

/-- Multiplicative group-action form of the almost convex Kac shape-sequence theorem for
$\Gamma = \mathrm{Multiplicative}\,(\mathrm{Fin}\,d \to \mathbb{Z})$ in every dimension
$d \in \mathbb{N}$. -/
theorem exists_almostConvex_kac_shape_seq_multiplicative_intLattice.{u} (d : ℕ) :
    ∃ B : ℕ → Set (Multiplicative (Fin d → ℤ)),
      (∀ n : ℕ, (B n).Finite ∧ (1 : Multiplicative (Fin d → ℤ)) ∈ B n ∧
        IsAlmostConvex (Multiplicative.toAdd '' B n)) ∧
      ∀ {X : Type u} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
        [MulAction (Multiplicative (Fin d → ℤ)) X]
        [MeasurableConstSMul (Multiplicative (Fin d → ℤ)) X]
        [SMulInvariantMeasure (Multiplicative (Fin d → ℤ)) X μ]
        {A : Set X}, MeasurableSet A →
        IsSweepOutSet (Multiplicative (Fin d → ℤ)) μ A →
        ∃ φ : A → ℕ, Measurable φ ∧
          (Set.univ : Set (Σ n : ℕ, B n)).PairwiseDisjoint
            (fun p ↦ (p.2.1 • · : X → X) ⁻¹' (Subtype.val '' (φ ⁻¹' {p.1}))) ∧
          (⋃ n : ℕ, ⋃ γ ∈ B n,
            (γ • · : X → X) ⁻¹' (Subtype.val '' (φ ⁻¹' {n}))) =ᵐ[μ] Set.univ ∧
          ∫⁻ x : A, ((B (φ x)).encard : ℝ≥0∞) ∂(μ.comap Subtype.val) = 1 ∧
          ∫ x : A, ((B (φ x)).ncard : ℝ) ∂(μ.comap Subtype.val) = 1 ∧
          ∫ x in A, Function.extend Subtype.val
            (fun y : A ↦ ((B (φ y)).ncard : ℝ)) 0 x ∂μ = 1 := by
  have _ : Countable (Multiplicative (Fin d → ℤ)) := Multiplicative.toAdd.injective.countable
  have hP_one : IsAlmostConvex
      (Multiplicative.toAdd '' ({(1 : Multiplicative (Fin d → ℤ))} :
        Set (Multiplicative (Fin d → ℤ)))) := by
    simpa using isAlmostConvex_singleton (0 : Fin d → ℤ)
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · let g0 : ℕ → Multiplicative (Fin 0 → ℤ) := fun _ ↦ 1
    have hg0_surj : Function.Surjective g0 := fun γ ↦ ⟨0, Subsingleton.elim _ γ⟩
    refine exists_kac_shape_seq_of_property.{0, u}
      (P := fun S ↦ IsAlmostConvex (Multiplicative.toAdd '' S)) hP_one hg0_surj rfl ?_
    intro X _ A x hx _ v _
    exact ⟨1, one_mem_allocationCell_firstHitAllocation rfl hx, Subsingleton.elim _ v⟩
  · let g_mul := (normMonotoneIntLatticeEquiv hd).trans Multiplicative.ofAdd
    have hg_mul0 : g_mul 0 = 1 := by simp [g_mul, normMonotoneIntLatticeEquiv_zero hd]
    refine exists_kac_shape_seq_of_property.{0, u}
      (P := fun S ↦ IsAlmostConvex (Multiplicative.toAdd '' S)) hP_one g_mul.surjective hg_mul0 ?_
    intro X _ A x hx _
    exact isAlmostConvex_toAdd_allocationCell_firstHitAllocation
      (monotone_norm_normMonotoneIntLatticeEquiv hd) hx

/-- Native additive $\mathbb{Z}^d$-action form of the almost convex Kac shape-sequence theorem:
for every $d \in \mathbb{N}$, there exists a sequence $(B_n)_{n \in \mathbb{N}}$ of finite almost
convex subsets of $\mathbb{Z}^d$ containing $0$ such that every probability-preserving additive
$\mathbb{Z}^d$-action and measurable sweep-out set $A$ admits a measurable Kac shape-index function
$\phi : A \to \mathbb{N}$ partitioning $X$ up to null sets with $\int_A |B_{\phi(x)}| \, d\mu = 1$.
-/
theorem exists_almostConvex_kac_shape_seq_intLattice.{u} (d : ℕ) :
    ∃ B : ℕ → Set (Fin d → ℤ),
      (∀ n : ℕ, (B n).Finite ∧ (0 : Fin d → ℤ) ∈ B n ∧ IsAlmostConvex (B n)) ∧
      ∀ {X : Type u} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
        [AddAction (Fin d → ℤ) X] [MeasurableConstVAdd (Fin d → ℤ) X]
        [VAddInvariantMeasure (Fin d → ℤ) X μ]
        {A : Set X}, MeasurableSet A → μ (⋃ v : Fin d → ℤ, v +ᵥ A) = 1 →
        ∃ φ : A → ℕ, Measurable φ ∧
          (Set.univ : Set (Σ n : ℕ, B n)).PairwiseDisjoint
            (fun p ↦ (p.2.1 +ᵥ · : X → X) ⁻¹' (Subtype.val '' (φ ⁻¹' {p.1}))) ∧
          (⋃ n : ℕ, ⋃ v ∈ B n,
            (v +ᵥ · : X → X) ⁻¹' (Subtype.val '' (φ ⁻¹' {n}))) =ᵐ[μ] Set.univ ∧
          ∫⁻ x : A, ((B (φ x)).encard : ℝ≥0∞) ∂(μ.comap Subtype.val) = 1 ∧
          ∫ x : A, ((B (φ x)).ncard : ℝ) ∂(μ.comap Subtype.val) = 1 ∧
          ∫ x in A, Function.extend Subtype.val
            (fun y : A ↦ ((B (φ y)).ncard : ℝ)) 0 x ∂μ = 1 := by
  obtain ⟨B_mul, hB_mul, hmain⟩ :=
    exists_almostConvex_kac_shape_seq_multiplicative_intLattice.{u} d
  let B : ℕ → Set (Fin d → ℤ) := fun n ↦ Multiplicative.toAdd '' B_mul n
  have hB_props : ∀ n : ℕ, (B n).Finite ∧ (0 : Fin d → ℤ) ∈ B n ∧ IsAlmostConvex (B n) := fun n ↦
    ⟨(hB_mul n).1.image _, ⟨1, (hB_mul n).2.1, rfl⟩, (hB_mul n).2.2⟩
  refine ⟨B, hB_props, fun {X} _ μ _ _ _ _ {A} hA hsweep ↦ ?_⟩
  have _ : MeasurableConstSMul (Multiplicative (Fin d → ℤ)) X :=
    ⟨fun γ ↦ measurable_const_vadd (Multiplicative.toAdd γ)⟩
  have _ : SMulInvariantMeasure (Multiplicative (Fin d → ℤ)) X μ :=
    ⟨fun γ s _ ↦ measure_preimage_vadd μ (Multiplicative.toAdd γ) s⟩
  have hsweep_mul : IsSweepOutSet (Multiplicative (Fin d → ℤ)) μ A := by
    rw [isSweepOutSet_iff, ← Multiplicative.ofAdd.surjective.iUnion_comp (· • A)]
    exact hsweep
  obtain ⟨φ, hφ_meas, hdisj_mul, hcov_mul, hlint_mul, hint_sub_mul, hint_ext_mul⟩ :=
    hmain μ hA hsweep_mul
  have hencard : ∀ n : ℕ, (B n).encard = (B_mul n).encard :=
    fun n ↦ Multiplicative.toAdd.injective.encard_image (B_mul n)
  have hncard : ∀ n : ℕ, (B n).ncard = (B_mul n).ncard :=
    fun n ↦ Set.ncard_image_of_injective (B_mul n) Multiplicative.toAdd.injective
  have hdisj : (Set.univ : Set (Σ n : ℕ, B n)).PairwiseDisjoint
      (fun p ↦ (p.2.1 +ᵥ · : X → X) ⁻¹' (Subtype.val '' (φ ⁻¹' {p.1}))) := by
    rintro ⟨n₁, _, γ₁, hγ₁, rfl⟩ - ⟨n₂, _, γ₂, hγ₂, rfl⟩ - hpq
    refine hdisj_mul (x := ⟨n₁, ⟨γ₁, hγ₁⟩⟩) (y := ⟨n₂, ⟨γ₂, hγ₂⟩⟩) trivial trivial fun heq ↦ ?_
    rcases Sigma.mk.inj_iff.mp heq with ⟨rfl, hγ_eq⟩
    cases hγ_eq
    exact hpq rfl
  have hcov : (⋃ n : ℕ, ⋃ v ∈ B n,
      (v +ᵥ · : X → X) ⁻¹' (Subtype.val '' (φ ⁻¹' {n}))) =ᵐ[μ] Set.univ := by
    have heq : (⋃ n : ℕ, ⋃ v ∈ B n, (v +ᵥ · : X → X) ⁻¹' (Subtype.val '' (φ ⁻¹' {n}))) =
        ⋃ n : ℕ, ⋃ γ ∈ B_mul n, (γ • · : X → X) ⁻¹' (Subtype.val '' (φ ⁻¹' {n})) := by
      ext y; simp [B]
    rwa [heq]
  simp_rw [hencard, hncard]
  exact ⟨φ, hφ_meas, hdisj, hcov, hlint_mul, hint_sub_mul, hint_ext_mul⟩

/-! ### Inline $\mathbb{Z}$-action bridge recovering classical Kac's lemma -/

/-- Canonical homomorphism `Multiplicative ℤ →* Equiv.Perm X` sending `g` to the integer iterate
`e.toEquiv ^ Multiplicative.toAdd g`. -/
private def measurableEquivZPowHom {X : Type*} [MeasurableSpace X] (e : X ≃ᵐ X) :
    Multiplicative ℤ →* Equiv.Perm X where
  toFun g := e.toEquiv ^ Multiplicative.toAdd g
  map_one' := by simp
  map_mul' g₁ g₂ := by simp [toAdd_mul, zpow_add]

/-- Canonical `Multiplicative ℤ`-action on `X` generated by integer powers of an invertible
measurable transformation `e : X ≃ᵐ X`. -/
@[instance_reducible]
def measurableEquivMulAction {X : Type*} [MeasurableSpace X] (e : X ≃ᵐ X) :
    MulAction (Multiplicative ℤ) X :=
  MulAction.compHom X (measurableEquivZPowHom e)

theorem measurableEquivMulAction_def {X : Type*} [MeasurableSpace X] (e : X ≃ᵐ X) :
    measurableEquivMulAction e =
      MulAction.compHom X (MonoidHom.mk' (fun g ↦ e.toEquiv ^ Multiplicative.toAdd g)
        fun g₁ g₂ ↦ by simp [toAdd_mul, zpow_add]) := by rfl

theorem measurableEquivMulAction_smul_def {X : Type*} [MeasurableSpace X]
    (e : X ≃ᵐ X) (g : Multiplicative ℤ) (x : X) :
    @SMul.smul _ _ (measurableEquivMulAction e).toSMul g x =
      (e.toEquiv ^ Multiplicative.toAdd g) x := by rfl

/-- Every integer power of a measurable equivalence acts measurably on `X`. -/
theorem measurableConstSMul_measurableEquivMulAction {X : Type*} [MeasurableSpace X]
    (e : X ≃ᵐ X) :
    @MeasurableConstSMul (Multiplicative ℤ) X (measurableEquivMulAction e).toSMul _ := by
  let _ : MulAction (Multiplicative ℤ) X := measurableEquivMulAction e
  refine ⟨fun g ↦ ?_⟩
  change Measurable (fun x : X ↦ (e.toEquiv ^ Multiplicative.toAdd g) x)
  cases Multiplicative.toAdd g with
  | ofNat n =>
    change Measurable (⇑(e.toEquiv ^ n))
    rw [Equiv.Perm.coe_pow]; exact e.measurable.iterate n
  | negSucc n =>
    have hinv : ⇑((e.toEquiv ^ (n + 1))⁻¹) = (⇑e.symm)^[n + 1] := by
      rw [← inv_pow, Equiv.Perm.coe_pow]; rfl
    change Measurable (⇑((e.toEquiv ^ (n + 1))⁻¹))
    rw [hinv]; exact e.symm.measurable.iterate (n + 1)

/-- If `e : X ≃ᵐ X` preserves `μ`, then the induced `Multiplicative ℤ`-action preserves `μ`. -/
theorem smulInvariantMeasure_measurableEquivMulAction {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {e : X ≃ᵐ X} (he : MeasurePreserving e μ μ) :
    @SMulInvariantMeasure (Multiplicative ℤ) X (measurableEquivMulAction e).toSMul _ μ := by
  let _ : MulAction (Multiplicative ℤ) X := measurableEquivMulAction e
  have he_symm : MeasurePreserving e.symm μ μ := he.symm e
  refine ⟨fun g s hs ↦ ?_⟩
  change μ ((fun x : X ↦ (e.toEquiv ^ Multiplicative.toAdd g) x) ⁻¹' s) = μ s
  cases Multiplicative.toAdd g with
  | ofNat n =>
    change μ (⇑(e.toEquiv ^ n) ⁻¹' s) = μ s
    rw [Equiv.Perm.coe_pow]; exact (he.iterate n).measure_preimage hs.nullMeasurableSet
  | negSucc n =>
    have hinv : ⇑((e.toEquiv ^ (n + 1))⁻¹) = (⇑e.symm)^[n + 1] := by
      rw [← inv_pow, Equiv.Perm.coe_pow]; rfl
    change μ (⇑((e.toEquiv ^ (n + 1))⁻¹) ⁻¹' s) = μ s
    rw [hinv]; exact (he_symm.iterate (n + 1)).measure_preimage hs.nullMeasurableSet

/-- If `e : X ≃ᵐ X` is ergodic on a probability space `(X, μ)`, then its induced
`Multiplicative ℤ`-action is ergodic. -/
theorem ergodicSMul_measurableEquivMulAction {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {e : X ≃ᵐ X} (he : Ergodic e μ) :
    @ErgodicSMul (Multiplicative ℤ) X (measurableEquivMulAction e).toSMul _ μ := by
  let _ : MulAction (Multiplicative ℤ) X := measurableEquivMulAction e
  have _ : Countable (Multiplicative ℤ) := Multiplicative.toAdd.injective.countable
  have _ := measurableConstSMul_measurableEquivMulAction e
  have _ := smulInvariantMeasure_measurableEquivMulAction he.toMeasurePreserving
  rw [ergodicSMul_iff_forall_isSweepOutSet]
  intro A hA hA_pos
  rw [isSweepOutSet_iff]
  refine le_antisymm prob_le_one ?_
  rw [← measure_iUnion_preimage_iterate_eq_one he hA hA_pos]
  refine measure_mono (iUnion_subset fun n x hx ↦ ?_)
  refine mem_iUnion.mpr ⟨Multiplicative.ofAdd (-(n : ℤ)), (⇑e)^[n] x, hx, ?_⟩
  change (e.toEquiv ^ (-(n : ℤ))) ((e.toEquiv ^ (n : ℤ)) x) = x
  rw [← Equiv.Perm.mul_apply, ← zpow_add, neg_add_cancel, zpow_zero, Equiv.Perm.coe_one, id_eq]

/-- Nonnegative first-hit allocation $\kappa(x) = \min \{n \ge 0 : T^n(x) \in A\}$ valued in
`Multiplicative ℤ` for an invertible transformation `e : X ≃ᵐ X` and target set $A \subseteq X$. -/
noncomputable def intNonnegHitAllocation {X : Type*} [MeasurableSpace X]
    (e : X ≃ᵐ X) (A : Set X) (x : X) : Multiplicative ℤ :=
  Multiplicative.ofAdd ((sInf {n : ℕ | (⇑e)^[n] x ∈ A} : ℕ) : ℤ)

theorem intNonnegHitAllocation_def {X : Type*} [MeasurableSpace X]
    (e : X ≃ᵐ X) (A : Set X) (x : X) :
    intNonnegHitAllocation e A x =
      Multiplicative.ofAdd ((sInf {n : ℕ | (⇑e)^[n] x ∈ A} : ℕ) : ℤ) := by rfl

/-- Measurability of singleton preimages of `intNonnegHitAllocation e A` for any measurable set
$A \subseteq X$. -/
theorem measurableSet_preimage_intNonnegHitAllocation {X : Type*} [MeasurableSpace X]
    (e : X ≃ᵐ X) {A : Set X} (hA : MeasurableSet A) (γ : Multiplicative ℤ) :
    MeasurableSet (intNonnegHitAllocation e A ⁻¹' {γ}) := by
  by_cases hnonneg : 0 ≤ Multiplicative.toAdd γ
  · obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le hnonneg
    have hγ : γ = Multiplicative.ofAdd (m : ℤ) := by rw [← hm, ofAdd_toAdd]
    rw [hγ]
    rcases m with _ | k
    · have hpre0 : intNonnegHitAllocation e A ⁻¹' {Multiplicative.ofAdd ((0 : ℕ) : ℤ)} =
          A ∪ ⋂ n : ℕ, ((⇑e)^[n] ⁻¹' A)ᶜ := by
        ext x
        simp only [mem_preimage, mem_singleton_iff, intNonnegHitAllocation_def,
          EmbeddingLike.apply_eq_iff_eq, Nat.cast_inj, mem_union, mem_iInter, mem_compl_iff]
        refine ⟨fun h0 ↦ ?_, fun h ↦ ?_⟩
        · by_cases hex : ∃ n : ℕ, (⇑e)^[n] x ∈ A
          · exact Or.inl (by simpa [h0] using Nat.sInf_mem (s := {n : ℕ | (⇑e)^[n] x ∈ A}) hex)
          · exact Or.inr fun n hn ↦ hex ⟨n, hn⟩
        · rcases h with hxA | hmiss
          · exact Nat.eq_zero_of_le_zero
              (Nat.sInf_le (s := {n : ℕ | (⇑e)^[n] x ∈ A}) (by simpa using hxA))
          · have hempty : {n : ℕ | (⇑e)^[n] x ∈ A} = ∅ := eq_empty_iff_forall_notMem.mpr hmiss
            rw [hempty, Nat.sInf_empty]
      rw [hpre0]
      exact hA.union (MeasurableSet.iInter fun n ↦ (e.measurable.iterate n hA).compl)
    · have hprek : intNonnegHitAllocation e A ⁻¹' {Multiplicative.ofAdd ((k + 1 : ℕ) : ℤ)} =
          ((⇑e)^[k + 1] ⁻¹' A) ∩ ⋂ j ∈ Finset.range (k + 1), ((⇑e)^[j] ⁻¹' A)ᶜ := by
        ext x
        simp only [mem_preimage, mem_singleton_iff, intNonnegHitAllocation_def,
          EmbeddingLike.apply_eq_iff_eq, Nat.cast_inj, mem_inter_iff, mem_iInter, Finset.mem_range,
          mem_compl_iff]
        refine ⟨fun heq ↦ ?_, fun ⟨hxk, hmin⟩ ↦ ?_⟩
        · have hex : ∃ n : ℕ, (⇑e)^[n] x ∈ A := by
            by_contra hno
            have hempty : {n : ℕ | (⇑e)^[n] x ∈ A} = ∅ :=
              eq_empty_iff_forall_notMem.mpr fun n hn ↦ hno ⟨n, hn⟩
            rw [hempty, Nat.sInf_empty] at heq
            omega
          have hmem := Nat.sInf_mem (s := {n : ℕ | (⇑e)^[n] x ∈ A}) hex
          rw [heq] at hmem
          refine ⟨hmem, fun j hj hjA ↦ ?_⟩
          have hle := Nat.sInf_le (s := {n : ℕ | (⇑e)^[n] x ∈ A}) hjA; omega
        · have hle := Nat.sInf_le (s := {n : ℕ | (⇑e)^[n] x ∈ A}) hxk
          have hmem := Nat.sInf_mem (s := {n : ℕ | (⇑e)^[n] x ∈ A}) ⟨k + 1, hxk⟩
          by_contra hne
          exact hmin _ (lt_of_le_of_ne hle hne) hmem
      rw [hprek]
      exact (e.measurable.iterate (k + 1) hA).inter <|
        MeasurableSet.biInter (Finset.range (k + 1)).countable_toSet
          fun j _ ↦ (e.measurable.iterate j hA).compl
  · have hempty : intNonnegHitAllocation e A ⁻¹' {γ} = ∅ := eq_empty_iff_forall_notMem.mpr
      fun x hx ↦ hnonneg (by rw [← hx, intNonnegHitAllocation_def, toAdd_ofAdd]; positivity)
    rw [hempty]; exact MeasurableSet.empty

/-- For an ergodic probability-preserving measurable equivalence `e : X ≃ᵐ X` and measurable set
$A$ with $\mu(A) > 0$, `intNonnegHitAllocation e A` is an $A$-allocation with respect to
`measurableEquivMulAction e`. -/
theorem isAllocation_intNonnegHitAllocation {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {e : X ≃ᵐ X} (he : Ergodic e μ)
    {A : Set X} (hA : MeasurableSet A) (hA_pos : 0 < μ A) :
    @IsAllocation (Multiplicative ℤ) X _ (measurableEquivMulAction e).toSMul μ A
      (intNonnegHitAllocation e A) := by
  let _ : MulAction (Multiplicative ℤ) X := measurableEquivMulAction e
  rw [isAllocation_iff]
  refine ⟨measurableSet_preimage_intNonnegHitAllocation e hA, ?_⟩
  have hfull := measure_iUnion_preimage_iterate_eq_one he hA hA_pos
  rw [← prob_compl_eq_zero_iff (.iUnion fun n ↦ he.measurable.iterate n hA)] at hfull
  have hae : ∀ᵐ x ∂μ, x ∈ ⋃ n : ℕ, (⇑e)^[n] ⁻¹' A := mem_ae_iff.mpr hfull
  refine hae.mono fun x hx ↦ ?_
  rw [mem_iUnion] at hx
  change @SMul.smul _ _ (measurableEquivMulAction e).toSMul (intNonnegHitAllocation e A x) x ∈ A
  rw [measurableEquivMulAction_smul_def, intNonnegHitAllocation_def, toAdd_ofAdd, zpow_natCast,
    Equiv.Perm.coe_pow]
  exact Nat.sInf_mem (s := {n : ℕ | (⇑e)^[n] x ∈ A}) hx

/-- Explicit allocation cell of `intNonnegHitAllocation e A` at `firstReturnMap e A x` for any
point $x \in A$ that returns to $A$ at some positive iterate:
$B_\kappa(T_A(x)) = \{\mathrm{ofAdd}(m) : 0 \le m < r_A(x)\}$. -/
theorem allocationCell_intNonnegHitAllocation_firstReturnMap_eq {X : Type*} [MeasurableSpace X]
    (e : X ≃ᵐ X) {A : Set X} {x : X} (hxA : x ∈ A) (hret : ∃ n ≥ 1, (⇑e)^[n] x ∈ A) :
    @allocationCell (Multiplicative ℤ) X _ (measurableEquivMulAction e)
        (intNonnegHitAllocation e A) (firstReturnMap e A x) =
      (fun m : ℕ ↦ Multiplicative.ofAdd (m : ℤ)) ''
        (Finset.range (firstReturnTimeNat e A x) : Set ℕ) := by
  let _ : MulAction (Multiplicative ℤ) X := measurableEquivMulAction e
  let r : ℕ := firstReturnTimeNat e A x
  obtain ⟨hr1, hrA⟩ := firstReturnTimeNat_mem hret
  have hr_iff := (firstReturnTimeNat_eq_iff hr1).mp (rfl : firstReturnTimeNat e A x = r)
  ext γ
  rw [mem_allocationCell_iff, firstReturnMap_def]
  change intNonnegHitAllocation e A ((e.toEquiv ^ (-Multiplicative.toAdd γ)) ((⇑e)^[r] x)) = γ ↔
    γ ∈ (fun m : ℕ ↦ Multiplicative.ofAdd (m : ℤ)) '' (Finset.range r : Set ℕ)
  have hz_eq : (⇑e)^[r] x = (e.toEquiv ^ (r : ℤ)) x := by rw [zpow_natCast, Equiv.Perm.coe_pow]; rfl
  constructor
  · intro hcell
    have hnonneg : 0 ≤ Multiplicative.toAdd γ := by
      rw [← hcell, intNonnegHitAllocation_def, toAdd_ofAdd]; positivity
    obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le hnonneg
    have hγ : γ = Multiplicative.ofAdd (m : ℤ) := by rw [← hm, ofAdd_toAdd]
    subst hγ
    rw [toAdd_ofAdd, hz_eq, ← Equiv.Perm.mul_apply, ← zpow_add, intNonnegHitAllocation_def,
      EmbeddingLike.apply_eq_iff_eq, Nat.cast_inj] at hcell
    refine ⟨m, Finset.mem_coe.mpr (Finset.mem_range.mpr ?_), rfl⟩
    by_contra! hrm
    have hit_x : (⇑e)^[m - r] ((e.toEquiv ^ (-(m : ℤ) + (r : ℤ))) x) ∈ A := by
      have heq_x : (⇑e)^[m - r] ((e.toEquiv ^ (-(m : ℤ) + (r : ℤ))) x) = x := by
        change (e.toEquiv ^ ((m - r : ℕ) : ℤ)) ((e.toEquiv ^ (-(m : ℤ) + (r : ℤ))) x) = x
        rw [← Equiv.Perm.mul_apply, ← zpow_add,
          show ((m - r : ℕ) : ℤ) + (-(m : ℤ) + (r : ℤ)) = 0 by omega, zpow_zero,
          Equiv.Perm.coe_one, id_eq]
      rwa [heq_x]
    have hle := Nat.sInf_le (s := {n : ℕ | (⇑e)^[n] ((e.toEquiv ^ (-(m : ℤ) + (r : ℤ))) x) ∈ A})
      hit_x
    omega
  · rintro ⟨m, hm, rfl⟩
    rw [Finset.mem_coe, Finset.mem_range] at hm
    rw [toAdd_ofAdd, hz_eq, ← Equiv.Perm.mul_apply, ← zpow_add,
      show -(m : ℤ) + (r : ℤ) = ((r - m : ℕ) : ℤ) by omega, zpow_natCast, Equiv.Perm.coe_pow,
      intNonnegHitAllocation_def, EmbeddingLike.apply_eq_iff_eq, Nat.cast_inj]
    have hit_m : (⇑e)^[m] ((⇑e)^[r - m] x) ∈ A := by
      rwa [← Function.iterate_add_apply, Nat.add_sub_of_le hm.le]
    have hle := Nat.sInf_le (s := {n : ℕ | (⇑e)^[n] ((⇑e)^[r - m] x) ∈ A}) hit_m
    have hmem := Nat.sInf_mem (s := {n : ℕ | (⇑e)^[n] ((⇑e)^[r - m] x) ∈ A}) ⟨m, hit_m⟩
    by_contra hne
    have hlt := lt_of_le_of_ne hle hne
    rw [Set.mem_ofPred_eq, ← Function.iterate_add_apply] at hmem
    exact hr_iff.2 _ (by omega) (by omega) hmem

/-- Extended-cardinality form of $|B_\kappa(T_A(x))| = r_A(x)$ for every $x \in A$ returning to $A$
at some positive iterate. -/
theorem encard_allocationCell_intNonnegHitAllocation_firstReturnMap {X : Type*} [MeasurableSpace X]
    (e : X ≃ᵐ X) {A : Set X} {x : X} (hxA : x ∈ A) (hret : ∃ n ≥ 1, (⇑e)^[n] x ∈ A) :
    (@allocationCell (Multiplicative ℤ) X _ (measurableEquivMulAction e)
        (intNonnegHitAllocation e A) (firstReturnMap e A x)).encard =
      firstReturnTime e A x := by
  have hinj : Function.Injective (fun m : ℕ ↦ Multiplicative.ofAdd (m : ℤ)) :=
    fun _ _ h ↦ Nat.cast_inj.mp (Multiplicative.ofAdd.injective h)
  rw [allocationCell_intNonnegHitAllocation_firstReturnMap_eq e hxA hret, hinj.encard_image,
    Set.encard_coe_eq_coe_finsetCard, Finset.card_range, coe_firstReturnTimeNat_of_exists hret]

/-- Natural-cardinality form of $|B_\kappa(T_A(x))| = r_A(x)$ for every $x \in A$ returning to $A$
at some positive iterate. -/
theorem ncard_allocationCell_intNonnegHitAllocation_firstReturnMap {X : Type*} [MeasurableSpace X]
    (e : X ≃ᵐ X) {A : Set X} {x : X} (hxA : x ∈ A) (hret : ∃ n ≥ 1, (⇑e)^[n] x ∈ A) :
    (@allocationCell (Multiplicative ℤ) X _ (measurableEquivMulAction e)
        (intNonnegHitAllocation e A) (firstReturnMap e A x)).ncard =
      firstReturnTimeNat e A x := by
  have hinj : Function.Injective (fun m : ℕ ↦ Multiplicative.ofAdd (m : ℤ)) :=
    fun _ _ h ↦ Nat.cast_inj.mp (Multiplicative.ofAdd.injective h)
  rw [allocationCell_intNonnegHitAllocation_firstReturnMap_eq e hxA hret,
    Set.ncard_image_of_injective _ hinj, Set.ncard_coe_finset, Finset.card_range]

/-- Almost-everywhere cell-cardinality identity on $A$: for any finite-measure-preserving
measurable equivalence `e : X ≃ᵐ X` and measurable set $A$,
$|B_\kappa(T_A(x))| = r_A(x)$ holds for $\mu\rvert_A$-almost every $x$. -/
theorem ae_encard_allocationCell_intNonnegHitAllocation_firstReturnMap {X : Type*}
    [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ] {e : X ≃ᵐ X}
    (he : MeasurePreserving e μ μ) {A : Set X} (hA : MeasurableSet A) :
    ∀ᵐ x ∂μ.restrict A,
      (@allocationCell (Multiplicative ℤ) X _ (measurableEquivMulAction e)
          (intNonnegHitAllocation e A) (firstReturnMap e A x)).encard =
        firstReturnTime e A x := by
  filter_upwards [ae_restrict_mem hA, ae_exists_pos_iterate_mem he hA] with x hxA hret
  exact encard_allocationCell_intNonnegHitAllocation_firstReturnMap e hxA hret

/-- Shared cell-measurability and expected-size package for `intNonnegHitAllocation e A`. -/
private theorem intNonnegHitAllocation_cell_package {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {e : X ≃ᵐ X} (he : Ergodic e μ)
    {A : Set X} (hA : MeasurableSet A) (hA_pos : 0 < μ A) :
    let cell := @allocationCell (Multiplicative ℤ) X _ (measurableEquivMulAction e)
      (intNonnegHitAllocation e A)
    Measurable (fun y : X ↦ ((cell y).encard : ℝ≥0∞)) ∧
      (∫⁻ y in A, ((cell y).encard : ℝ≥0∞) ∂μ = 1) ∧
      Integrable (fun y : X ↦ ((cell y).ncard : ℝ)) (μ.restrict A) ∧
      (∫ y in A, ((cell y).ncard : ℝ) ∂μ = 1) := by
  let _ : MulAction (Multiplicative ℤ) X := measurableEquivMulAction e
  have _ : Countable (Multiplicative ℤ) := Multiplicative.toAdd.injective.countable
  have _ := measurableConstSMul_measurableEquivMulAction e
  have _ := smulInvariantMeasure_measurableEquivMulAction he.toMeasurePreserving
  let κ := intNonnegHitAllocation e A
  have hκ : IsAllocation (Multiplicative ℤ) μ A κ :=
    isAllocation_intNonnegHitAllocation he hA hA_pos
  have hmeas : Measurable (fun y : X ↦ ((allocationCell κ y).encard : ℝ≥0∞)) := by
    have heq : (fun y : X ↦ ((allocationCell κ y).encard : ℝ≥0∞)) = allocationPushSum κ 1 :=
      funext fun y ↦ (allocationPushSum_const_one κ y).symm
    rw [heq]
    exact measurable_allocationPushSum hκ.measurableSet_preimage_singleton measurable_const
  exact ⟨hmeas, setLIntegral_allocationCell_encard_eq_one hA hκ,
    integrableOn_allocationCell_ncard hA hκ, setIntegral_allocationCell_ncard_eq_one hA hκ⟩

/-- Allocation-based derivation of classical Kac's lemma (`ℝ≥0∞` Lebesgue integral form) for an
invertible ergodic probability-preserving transformation `e : X ≃ᵐ X`, combining Kac–Kakutani
invariance `measurePreserving_firstReturnMap_restrict` with the generalized allocation formula
`setLIntegral_allocationCell_encard_eq_one`. -/
theorem setLIntegral_firstReturnTime_eq_one_of_allocation {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {e : X ≃ᵐ X} (he : Ergodic e μ)
    {A : Set X} (hA : MeasurableSet A) (hA_pos : 0 < μ A) :
    ∫⁻ x in A, (firstReturnTime e A x : ℝ≥0∞) ∂μ = 1 := by
  obtain ⟨hcell_meas, hcell_lint, -, -⟩ := intNonnegHitAllocation_cell_package he hA hA_pos
  have hpres := measurePreserving_firstReturnMap_restrict he.toMeasurePreserving hA
  have hcomp := hpres.lintegral_comp hcell_meas
  have hae : (fun x : X ↦ (firstReturnTime e A x : ℝ≥0∞)) =ᵐ[μ.restrict A] fun x : X ↦
      ((@allocationCell (Multiplicative ℤ) X _ (measurableEquivMulAction e)
        (intNonnegHitAllocation e A) (firstReturnMap e A x)).encard : ℝ≥0∞) := by
    filter_upwards [ae_encard_allocationCell_intNonnegHitAllocation_firstReturnMap
      he.toMeasurePreserving hA] with x hx
    exact congrArg ENat.toENNReal hx.symm
  exact (lintegral_congr_ae hae).trans (hcomp.trans hcell_lint)

/-- Allocation-based derivation of classical Kac's lemma (Bochner integral form) for an invertible
ergodic probability-preserving transformation `e : X ≃ᵐ X`, combining
`measurePreserving_firstReturnMap_restrict` with `setIntegral_allocationCell_ncard_eq_one`. -/
theorem setIntegral_firstReturnTimeNat_eq_one_of_allocation {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {e : X ≃ᵐ X} (he : Ergodic e μ)
    {A : Set X} (hA : MeasurableSet A) (hA_pos : 0 < μ A) :
    ∫ x in A, (firstReturnTimeNat e A x : ℝ) ∂μ = 1 := by
  obtain ⟨-, -, hint_cell, hcell_int⟩ := intNonnegHitAllocation_cell_package he hA hA_pos
  let cellNcard : X → ℝ := fun y ↦
    ((@allocationCell (Multiplicative ℤ) X _ (measurableEquivMulAction e)
      (intNonnegHitAllocation e A) y).ncard : ℝ)
  have hpres := measurePreserving_firstReturnMap_restrict he.toMeasurePreserving hA
  have hcomp : ∫ x in A, cellNcard (firstReturnMap e A x) ∂μ = ∫ y in A, cellNcard y ∂μ := by
    have hfm : AEStronglyMeasurable cellNcard (Measure.map (firstReturnMap e A) (μ.restrict A)) :=
      hpres.map_eq.symm ▸ hint_cell.aestronglyMeasurable
    rw [← integral_map hpres.measurable.aemeasurable hfm, hpres.map_eq]
  have hae : (fun x : X ↦ (firstReturnTimeNat e A x : ℝ)) =ᵐ[μ.restrict A]
      fun x : X ↦ cellNcard (firstReturnMap e A x) := by
    filter_upwards [ae_restrict_mem hA,
      ae_exists_pos_iterate_mem he.toMeasurePreserving hA] with x hxA hret
    exact congrArg Nat.cast
      (ncard_allocationCell_intNonnegHitAllocation_firstReturnMap e hxA hret).symm
  exact (integral_congr_ae hae).trans (hcomp.trans hcell_int)

end Papers.arxiv_2410_18488
