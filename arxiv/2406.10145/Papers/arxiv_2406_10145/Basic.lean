module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abdelqoddous Moussa, Moulay Abdellah
   Chkifa, "Reconstruction Plans and Efficient Rank-1 Lattice Construction for Chebyshev
   Expansions Over Lower Sets", arXiv:2406.10145, https://arxiv.org/abs/2406.10145. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Multi-Indices, Mirrored Sets, Lower Set Families, and Reconstruction Plans

Foundational definitions and algebraic/combinatorial API for multivariate Chebyshev function
integration and reconstruction via rank-1 lattices under standard Lean axioms.

We formalize natural and integer multi-indices in dimension `d`, coordinate supports and support
cardinalities `|k|_0`, supremum and weighted `\ell_1` norms, componentwise sign-flip sets
`\mathcal{S}_k` and `\mathcal{S}_k^*`, mirrored index sets `\mathcal{M}(\Lambda)`, standard
lower-set families (block `\mathcal{B}_k`, cross `\mathcal{C}_k`, anisotropic and isotropic
simplices `\mathcal{S}_{w,u}` and `\mathcal{S}_{\mathbf{1},k}`, and hyperbolic crosses
`\mathcal{H}_{d,N}`), maximal and extremal multi-index subsets `\mathcal{E}_{\le}(\Lambda)` and
`\mathcal{E}(\Lambda)`, and modular and integer admissibility predicates for reconstruction plans
`0, A, B, C`.

## Main declarations

- `Papers.arxiv_2406_10145.natToIntMulti`, `Papers.arxiv_2406_10145.intAbsMulti`,
  `Papers.arxiv_2406_10145.coordSupport`, `Papers.arxiv_2406_10145.intCoordSupport`,
  `Papers.arxiv_2406_10145.supportCard`, `Papers.arxiv_2406_10145.supNormFinset`:
  multi-index casts, coordinate supports, `|k|_0`, and `\|\Lambda\|_\infty`.
- `Papers.arxiv_2406_10145.weightedL1Norm`, `Papers.arxiv_2406_10145.weightedL1NormNat`,
  `Papers.arxiv_2406_10145.weightedL1NormInt`: weighted `\ell_1` quantities on `\mathbb{R}^d`,
  `\mathbb{N}_0^d`, and `\mathbb{Z}^d`.
- `Papers.arxiv_2406_10145.signFlips`, `Papers.arxiv_2406_10145.signFlipsNeId`,
  `Papers.arxiv_2406_10145.applySign`, `Papers.arxiv_2406_10145.negSign`,
  `Papers.arxiv_2406_10145.mirroredSet`, `Papers.arxiv_2406_10145.mirroredFinset`,
  `Papers.arxiv_2406_10145.card_signFlips`, `Papers.arxiv_2406_10145.card_mirroredFinset`:
  componentwise sign flips `\mathcal{S}_k`, `\mathcal{S}_k^*`, and mirrored sets
  `\mathcal{M}(\Lambda)`.
- `Papers.arxiv_2406_10145.blockSet`, `Papers.arxiv_2406_10145.blockFinset`,
  `Papers.arxiv_2406_10145.crossSet`, `Papers.arxiv_2406_10145.crossFinset`,
  `Papers.arxiv_2406_10145.simplexSet`, `Papers.arxiv_2406_10145.simplexFinset`,
  `Papers.arxiv_2406_10145.isoSimplexSet`, `Papers.arxiv_2406_10145.isoSimplexFinset`,
  `Papers.arxiv_2406_10145.hyperbolicCrossFinset`: canonical multi-index set families.
- `Papers.arxiv_2406_10145.maximalSet`, `Papers.arxiv_2406_10145.maximalFinset`,
  `Papers.arxiv_2406_10145.extremalSet`, `Papers.arxiv_2406_10145.extremalFinset`:
  maximal elements `\mathcal{E}_{\le}(\Lambda)` and extremal elements `\mathcal{E}(\Lambda)`.
- `Papers.arxiv_2406_10145.Plan`, `Papers.arxiv_2406_10145.IsAdmissible`,
  `Papers.arxiv_2406_10145.admissibleSet`, `Papers.arxiv_2406_10145.IsIntAdmissible`:
  admissibility requirements `\mathcal{P}_0, \mathcal{P}_A, \mathcal{P}_B, \mathcal{P}_C` and
  their modulus-free integer counterparts.

## Source correspondence

- `arXiv:2406.10145v2` (`file_constructive_approx.tex`):
  - Section 2.2:
    sign flips `\mathcal{S}_k`, `\mathcal{S}_k^*`, mirrored sets `\mathcal{M}(\Lambda)`,
    supremum norm `\|\Lambda\|_\infty`, and admissibility sets `\mathcal{P}_0, \mathcal{P}_A,
    \mathcal{P}_B, \mathcal{P}_C`.
  - Section 2.3, Section 3.2, Section 4.3, Section 6.1, and Appendix A: block sets
    `\mathcal{B}_k`, cross sets `\mathcal{C}_k`,
    weighted and isotropic simplices `\mathcal{S}_{w,u}` and `\mathcal{S}_{\mathbf{1},k}`,
    hyperbolic crosses `\mathcal{H}_{d,N}`, maximal elements `\mathcal{E}_{\le}(\Lambda)`, and
    extremal elements `\mathcal{E}(\Lambda)`.
  - Section 5.3: modulus-free
    integer admissibility `IsIntAdmissible`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped BigOperators

namespace Papers.arxiv_2406_10145

/-! ### 1. Multi-Index Casts, Coordinate Supports, and Norms -/

/-- Componentwise cast of a natural multi-index `k : Fin d → ℕ` to `Fin d → ℤ`. -/
def natToIntMulti {d : ℕ} (k : Fin d → ℕ) : Fin d → ℤ :=
  fun j ↦ (k j : ℤ)

theorem natToIntMulti_def {d : ℕ} (k : Fin d → ℕ) :
    natToIntMulti k = fun j ↦ (k j : ℤ) := rfl

@[simp, grind =]
theorem natToIntMulti_apply {d : ℕ} (k : Fin d → ℕ) (j : Fin d) :
    natToIntMulti k j = (k j : ℤ) := rfl

@[simp]
theorem natToIntMulti_zero {d : ℕ} : natToIntMulti (0 : Fin d → ℕ) = 0 := by
  ext j
  simp

@[simp]
theorem natToIntMulti_add {d : ℕ} (k k' : Fin d → ℕ) :
    natToIntMulti (k + k') = natToIntMulti k + natToIntMulti k' := by
  ext j
  simp

/-- The componentwise cast `natToIntMulti` is injective. -/
theorem injective_natToIntMulti {d : ℕ} : Function.Injective (natToIntMulti (d := d)) := by
  intro k k' h
  ext j
  exact Int.ofNat.inj (congr_fun h j)

@[simp]
theorem natToIntMulti_inj {d : ℕ} {k k' : Fin d → ℕ} :
    natToIntMulti k = natToIntMulti k' ↔ k = k' :=
  injective_natToIntMulti.eq_iff

@[simp]
theorem natToIntMulti_eq_zero_iff {d : ℕ} {k : Fin d → ℕ} :
    natToIntMulti k = 0 ↔ k = 0 := by
  rw [← natToIntMulti_zero, natToIntMulti_inj]

/-- Every coordinate of `natToIntMulti k` is nonnegative. -/
theorem nonneg_natToIntMulti {d : ℕ} (k : Fin d → ℕ) (j : Fin d) :
    0 ≤ natToIntMulti k j :=
  Int.natCast_nonneg (k j)

/-- Componentwise natural absolute value `|h|` of an integer multi-index `h : Fin d → ℤ`. -/
def intAbsMulti {d : ℕ} (h : Fin d → ℤ) : Fin d → ℕ :=
  fun j ↦ (h j).natAbs

theorem intAbsMulti_def {d : ℕ} (h : Fin d → ℤ) :
    intAbsMulti h = fun j ↦ (h j).natAbs := rfl

@[simp, grind =]
theorem intAbsMulti_apply {d : ℕ} (h : Fin d → ℤ) (j : Fin d) :
    intAbsMulti h j = (h j).natAbs := rfl

@[simp]
theorem intAbsMulti_natToIntMulti {d : ℕ} (k : Fin d → ℕ) :
    intAbsMulti (natToIntMulti k) = k := by
  ext j
  simp

@[simp]
theorem intAbsMulti_neg {d : ℕ} (h : Fin d → ℤ) :
    intAbsMulti (-h) = intAbsMulti h := by
  ext j
  simp

@[simp]
theorem intAbsMulti_zero {d : ℕ} : intAbsMulti (0 : Fin d → ℤ) = 0 := by
  ext j
  simp

@[simp]
theorem intAbsMulti_eq_zero_iff {d : ℕ} {h : Fin d → ℤ} :
    intAbsMulti h = 0 ↔ h = 0 := by
  simp [funext_iff]

/-- Coordinate support `\mathrm{supp}(k) = \{j \mid k_j \neq 0\}` of `k : Fin d → ℕ`. -/
def coordSupport {d : ℕ} (k : Fin d → ℕ) : Finset (Fin d) :=
  Finset.univ.filter fun j ↦ k j ≠ 0

theorem coordSupport_def {d : ℕ} (k : Fin d → ℕ) :
    coordSupport k = Finset.univ.filter fun j ↦ k j ≠ 0 := rfl

@[simp, grind =]
theorem mem_coordSupport {d : ℕ} {k : Fin d → ℕ} {j : Fin d} :
    j ∈ coordSupport k ↔ k j ≠ 0 := by
  simp [coordSupport]

@[simp]
theorem coordSupport_zero {d : ℕ} : coordSupport (0 : Fin d → ℕ) = ∅ := by
  ext j
  simp

@[simp]
theorem coordSupport_eq_empty_iff {d : ℕ} {k : Fin d → ℕ} :
    coordSupport k = ∅ ↔ k = 0 := by
  simp [Finset.ext_iff, funext_iff]

/-- Coordinate support `\mathrm{supp}(h) = \{j \mid h_j \neq 0\}` of `h : Fin d → ℤ`. -/
def intCoordSupport {d : ℕ} (h : Fin d → ℤ) : Finset (Fin d) :=
  Finset.univ.filter fun j ↦ h j ≠ 0

theorem intCoordSupport_def {d : ℕ} (h : Fin d → ℤ) :
    intCoordSupport h = Finset.univ.filter fun j ↦ h j ≠ 0 := rfl

@[simp, grind =]
theorem mem_intCoordSupport {d : ℕ} {h : Fin d → ℤ} {j : Fin d} :
    j ∈ intCoordSupport h ↔ h j ≠ 0 := by
  simp [intCoordSupport]

@[simp]
theorem intCoordSupport_intAbsMulti {d : ℕ} (h : Fin d → ℤ) :
    coordSupport (intAbsMulti h) = intCoordSupport h := by
  ext j
  simp

@[simp]
theorem intCoordSupport_natToIntMulti {d : ℕ} (k : Fin d → ℕ) :
    intCoordSupport (natToIntMulti k) = coordSupport k := by
  ext j
  simp

@[simp]
theorem intCoordSupport_neg {d : ℕ} (h : Fin d → ℤ) :
    intCoordSupport (-h) = intCoordSupport h := by
  ext j
  simp

@[simp]
theorem intCoordSupport_zero {d : ℕ} : intCoordSupport (0 : Fin d → ℤ) = ∅ := by
  ext j
  simp

@[simp]
theorem intCoordSupport_eq_empty_iff {d : ℕ} {h : Fin d → ℤ} :
    intCoordSupport h = ∅ ↔ h = 0 := by
  simp [Finset.ext_iff, funext_iff]

/-- Number of nonzero coordinates `|k|_0 = \#\mathrm{supp}(k)` of `k : Fin d → ℕ`. -/
def supportCard {d : ℕ} (k : Fin d → ℕ) : ℕ :=
  (coordSupport k).card

theorem supportCard_def {d : ℕ} (k : Fin d → ℕ) :
    supportCard k = (coordSupport k).card := rfl

@[simp]
theorem supportCard_zero {d : ℕ} : supportCard (0 : Fin d → ℕ) = 0 := by
  simp [supportCard]

@[simp]
theorem supportCard_eq_zero_iff {d : ℕ} {k : Fin d → ℕ} :
    supportCard k = 0 ↔ k = 0 := by
  simp [supportCard]

/-- The support cardinality `|k|_0` of `k : Fin d → ℕ` is bounded above by `d`. -/
theorem supportCard_le {d : ℕ} (k : Fin d → ℕ) : supportCard k ≤ d := by
  simpa [supportCard] using Finset.card_le_univ (coordSupport k)

/-- Supremum coordinate norm `\|\Lambda\|_\infty = \max_{k \in \Lambda} \max_j k_j` of a finite
natural multi-index set `Λ` (taking value `0` when `Λ` or `Fin d` is empty). -/
def supNormFinset {d : ℕ} (Λ : Finset (Fin d → ℕ)) : ℕ :=
  Λ.sup fun k ↦ Finset.univ.sup k

theorem supNormFinset_def {d : ℕ} (Λ : Finset (Fin d → ℕ)) :
    supNormFinset Λ = Λ.sup fun k ↦ Finset.univ.sup k := rfl

@[simp]
theorem supNormFinset_empty {d : ℕ} : supNormFinset (∅ : Finset (Fin d → ℕ)) = 0 :=
  Finset.sup_empty

/-- Every coordinate of every element `k ∈ Λ` is bounded by `supNormFinset Λ`. -/
theorem coord_le_supNormFinset {d : ℕ} {Λ : Finset (Fin d → ℕ)} {k : Fin d → ℕ}
    (hk : k ∈ Λ) (j : Fin d) : k j ≤ supNormFinset Λ :=
  le_trans (Finset.le_sup (f := k) (Finset.mem_univ j))
    (Finset.le_sup (f := fun k' : Fin d → ℕ ↦ Finset.univ.sup k') hk)

/-- `supNormFinset Λ` is the least upper bound of all coordinates of elements of `Λ`. -/
theorem supNormFinset_le_iff {d : ℕ} {Λ : Finset (Fin d → ℕ)} {M : ℕ} :
    supNormFinset Λ ≤ M ↔ ∀ k ∈ Λ, ∀ j : Fin d, k j ≤ M := by
  simp [supNormFinset]

/-- Weighted `\ell_1`-quantity `\|x\|_{w,\ell_1} = \sum_{j=1}^d w_j |x_j|` on `Fin d → ℝ`. -/
noncomputable def weightedL1Norm {d : ℕ} (w : Fin d → ℝ) (x : Fin d → ℝ) : ℝ :=
  ∑ j : Fin d, w j * |x j|

/-- Weighted `\ell_1`-quantity `\|k\|_{w,\ell_1} = \sum_{j=1}^d w_j k_j` on `Fin d → ℕ`. -/
noncomputable def weightedL1NormNat {d : ℕ} (w : Fin d → ℝ) (k : Fin d → ℕ) : ℝ :=
  ∑ j : Fin d, w j * (k j : ℝ)

/-- Weighted `\ell_1`-quantity `\|h\|_{w,\ell_1} = \sum_{j=1}^d w_j |h_j|` on `Fin d → ℤ`. -/
noncomputable def weightedL1NormInt {d : ℕ} (w : Fin d → ℝ) (h : Fin d → ℤ) : ℝ :=
  ∑ j : Fin d, w j * |(h j : ℝ)|

theorem weightedL1Norm_def {d : ℕ} (w : Fin d → ℝ) (x : Fin d → ℝ) :
    weightedL1Norm w x = ∑ j : Fin d, w j * |x j| := rfl

theorem weightedL1NormNat_def {d : ℕ} (w : Fin d → ℝ) (k : Fin d → ℕ) :
    weightedL1NormNat w k = ∑ j : Fin d, w j * (k j : ℝ) := rfl

theorem weightedL1NormInt_def {d : ℕ} (w : Fin d → ℝ) (h : Fin d → ℤ) :
    weightedL1NormInt w h = ∑ j : Fin d, w j * |(h j : ℝ)| := rfl

@[simp]
theorem weightedL1Norm_zero {d : ℕ} (w : Fin d → ℝ) : weightedL1Norm w 0 = 0 := by
  simp [weightedL1Norm]

@[simp]
theorem weightedL1Norm_neg {d : ℕ} (w : Fin d → ℝ) (x : Fin d → ℝ) :
    weightedL1Norm w (-x) = weightedL1Norm w x := by
  simp [weightedL1Norm]

@[simp]
theorem weightedL1NormNat_zero {d : ℕ} (w : Fin d → ℝ) : weightedL1NormNat w 0 = 0 := by
  simp [weightedL1NormNat]

@[simp]
theorem weightedL1NormNat_add {d : ℕ} (w : Fin d → ℝ) (k k' : Fin d → ℕ) :
    weightedL1NormNat w (k + k') = weightedL1NormNat w k + weightedL1NormNat w k' := by
  simp [weightedL1NormNat, mul_add, Finset.sum_add_distrib]

@[simp]
theorem weightedL1NormNat_single {d : ℕ} (w : Fin d → ℝ) (j : Fin d) (m : ℕ) :
    weightedL1NormNat w (Pi.single j m) = w j * (m : ℝ) := by
  rw [weightedL1NormNat, Finset.sum_eq_single j]
  · simp
  · intro i _ hij
    simp [Pi.single_eq_of_ne hij]
  · intro hj
    exact absurd (Finset.mem_univ j) hj

@[simp]
theorem weightedL1NormInt_zero {d : ℕ} (w : Fin d → ℝ) : weightedL1NormInt w 0 = 0 := by
  simp [weightedL1NormInt]

@[simp]
theorem weightedL1NormInt_neg {d : ℕ} (w : Fin d → ℝ) (h : Fin d → ℤ) :
    weightedL1NormInt w (-h) = weightedL1NormInt w h := by
  simp [weightedL1NormInt]

@[simp]
theorem weightedL1NormInt_natToIntMulti {d : ℕ} (w : Fin d → ℝ) (k : Fin d → ℕ) :
    weightedL1NormInt w (natToIntMulti k) = weightedL1NormNat w k := by
  simp [weightedL1NormInt, weightedL1NormNat]

@[simp]
theorem weightedL1NormNat_intAbsMulti {d : ℕ} (w : Fin d → ℝ) (h : Fin d → ℤ) :
    weightedL1NormNat w (intAbsMulti h) = weightedL1NormInt w h := by
  simp [weightedL1NormNat, weightedL1NormInt]

/-- `weightedL1NormNat w k` is nonnegative whenever `w` has nonnegative coordinates. -/
theorem weightedL1NormNat_nonneg {d : ℕ} {w : Fin d → ℝ} (hw : ∀ j, 0 ≤ w j) (k : Fin d → ℕ) :
    0 ≤ weightedL1NormNat w k :=
  Finset.sum_nonneg fun j _ ↦ mul_nonneg (hw j) (Nat.cast_nonneg (k j))

/-- `weightedL1NormInt w h` is nonnegative whenever `w` has nonnegative coordinates. -/
theorem weightedL1NormInt_nonneg {d : ℕ} {w : Fin d → ℝ} (hw : ∀ j, 0 ≤ w j) (h : Fin d → ℤ) :
    0 ≤ weightedL1NormInt w h :=
  Finset.sum_nonneg fun j _ ↦ mul_nonneg (hw j) (abs_nonneg _)

/-- `weightedL1NormNat w` is monotone with respect to the componentwise order when `w ≥ 0`. -/
theorem weightedL1NormNat_mono {d : ℕ} {w : Fin d → ℝ} (hw : ∀ j, 0 ≤ w j)
    {h k : Fin d → ℕ} (hhk : h ≤ k) :
    weightedL1NormNat w h ≤ weightedL1NormNat w k := by
  apply Finset.sum_le_sum
  intro j _
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (hhk j)) (hw j)

/-! ### 2. Componentwise Sign Flips and Mirrored Sets -/

/-- Componentwise sign-flip vectors
`\mathcal{S}_k = \{\sigma \in \{1,-1\}^d \mid \forall j, k_j = 0 \Rightarrow \sigma_j = 1\}`
associated with `k : Fin d → ℕ`. -/
def signFlips {d : ℕ} (k : Fin d → ℕ) : Finset (Fin d → ℤ) :=
  (Fintype.piFinset fun _ : Fin d ↦ ({1, -1} : Finset ℤ)).filter fun σ ↦
    ∀ j, k j = 0 → σ j = 1

/-- Non-identity componentwise sign-flip vectors
`\mathcal{S}_k^* = \mathcal{S}_k \setminus \{1\}`. -/
def signFlipsNeId {d : ℕ} (k : Fin d → ℕ) : Finset (Fin d → ℤ) :=
  (signFlips k).erase 1

/-- Componentwise sign action `\sigma(k)_j = \sigma_j k_j` producing an integer multi-index. -/
def applySign {d : ℕ} (σ : Fin d → ℤ) (k : Fin d → ℕ) : Fin d → ℤ :=
  fun j ↦ σ j * (k j : ℤ)

/-- Full-negation sign vector in `\mathcal{S}_k`, equal to `1` where `k_j = 0` and `-1` where
`k_j \neq 0`. -/
def negSign {d : ℕ} (k : Fin d → ℕ) : Fin d → ℤ :=
  fun j ↦ if k j = 0 then 1 else -1

/-- Canonical sign vector in `\mathcal{S}_{|h|}` recovering `h : Fin d → ℤ` from `|h|`. -/
def intSign {d : ℕ} (h : Fin d → ℤ) : Fin d → ℤ :=
  fun j ↦ if h j < 0 then -1 else 1

theorem signFlips_def {d : ℕ} (k : Fin d → ℕ) :
    signFlips k =
      (Fintype.piFinset fun _ : Fin d ↦ ({1, -1} : Finset ℤ)).filter fun σ ↦
        ∀ j, k j = 0 → σ j = 1 := rfl

theorem signFlipsNeId_def {d : ℕ} (k : Fin d → ℕ) :
    signFlipsNeId k = (signFlips k).erase 1 := rfl

theorem applySign_def {d : ℕ} (σ : Fin d → ℤ) (k : Fin d → ℕ) :
    applySign σ k = fun j ↦ σ j * (k j : ℤ) := rfl

theorem negSign_def {d : ℕ} (k : Fin d → ℕ) :
    negSign k = fun j ↦ if k j = 0 then 1 else -1 := rfl

theorem intSign_def {d : ℕ} (h : Fin d → ℤ) :
    intSign h = fun j ↦ if h j < 0 then -1 else 1 := rfl

@[simp, grind =]
theorem applySign_apply {d : ℕ} (σ : Fin d → ℤ) (k : Fin d → ℕ) (j : Fin d) :
    applySign σ k j = σ j * (k j : ℤ) := rfl

@[simp, grind =]
theorem negSign_apply {d : ℕ} (k : Fin d → ℕ) (j : Fin d) :
    negSign k j = if k j = 0 then 1 else -1 := rfl

@[simp, grind =]
theorem intSign_apply {d : ℕ} (h : Fin d → ℤ) (j : Fin d) :
    intSign h j = if h j < 0 then -1 else 1 := rfl

@[grind =]
theorem mem_signFlips {d : ℕ} {k : Fin d → ℕ} {σ : Fin d → ℤ} :
    σ ∈ signFlips k ↔ (∀ j, σ j = 1 ∨ σ j = -1) ∧ ∀ j, k j = 0 → σ j = 1 := by
  simp [signFlips]

@[simp, grind =]
theorem mem_signFlipsNeId {d : ℕ} {k : Fin d → ℕ} {σ : Fin d → ℤ} :
    σ ∈ signFlipsNeId k ↔ σ ≠ 1 ∧ σ ∈ signFlips k :=
  Finset.mem_erase

/-- The all-ones sign vector `1` belongs to `\mathcal{S}_k` for every `k`. -/
@[simp]
theorem one_mem_signFlips {d : ℕ} (k : Fin d → ℕ) : (1 : Fin d → ℤ) ∈ signFlips k := by
  simp [mem_signFlips]

/-- The full-negation sign vector `negSign k` belongs to `\mathcal{S}_k` for every `k`. -/
@[simp]
theorem negSign_mem_signFlips {d : ℕ} (k : Fin d → ℕ) : negSign k ∈ signFlips k := by
  rw [mem_signFlips]
  refine ⟨fun j ↦ ?_, fun j hj ↦ by simp [hj]⟩
  by_cases hj : k j = 0 <;> simp [hj]

@[simp]
theorem negSign_eq_one_iff {d : ℕ} {k : Fin d → ℕ} : negSign k = 1 ↔ k = 0 := by
  simp [funext_iff]

/-- The canonical sign vector `intSign h` belongs to `\mathcal{S}_{|h|}`. -/
@[simp]
theorem intSign_mem_signFlips {d : ℕ} (h : Fin d → ℤ) :
    intSign h ∈ signFlips (intAbsMulti h) := by
  rw [mem_signFlips]
  refine ⟨fun j ↦ ?_, fun j hj ↦ ?_⟩
  · by_cases hj : h j < 0 <;> simp [hj]
  · simp only [intAbsMulti_apply, Int.natAbs_eq_zero] at hj
    simp [hj]

@[simp]
theorem applySign_intSign_intAbsMulti {d : ℕ} (h : Fin d → ℤ) :
    applySign (intSign h) (intAbsMulti h) = h := by
  ext j
  simp only [applySign_apply, intSign_apply, intAbsMulti_apply]
  split_ifs with hj
  · have hneg : ((h j).natAbs : ℤ) = -h j := Int.ofNat_natAbs_of_nonpos (le_of_lt hj)
    rw [hneg]
    ring
  · push Not at hj
    have hnonneg : ((h j).natAbs : ℤ) = h j := Int.natAbs_of_nonneg hj
    rw [hnonneg, one_mul]

@[simp]
theorem applySign_one {d : ℕ} (k : Fin d → ℕ) : applySign 1 k = natToIntMulti k := by
  ext j
  simp

@[simp]
theorem applySign_negSign {d : ℕ} (k : Fin d → ℕ) :
    applySign (negSign k) k = -natToIntMulti k := by
  ext j
  simp only [applySign_apply, negSign_apply, Pi.neg_apply, natToIntMulti_apply]
  split_ifs with hj <;> simp [hj]

@[simp]
theorem applySign_zero {d : ℕ} (σ : Fin d → ℤ) : applySign σ (0 : Fin d → ℕ) = 0 := by
  ext j
  simp

/-- Applying any valid sign flip `\sigma \in \mathcal{S}_k` preserves the componentwise absolute
value `k`. -/
theorem intAbsMulti_applySign {d : ℕ} {k : Fin d → ℕ} {σ : Fin d → ℤ}
    (hσ : σ ∈ signFlips k) : intAbsMulti (applySign σ k) = k := by
  rcases mem_signFlips.mp hσ with ⟨hpm, _⟩
  ext j
  simp only [intAbsMulti_apply, applySign_apply, Int.natAbs_mul]
  rcases hpm j with hj | hj <;> simp [hj]

/-- The map `\sigma \mapsto \sigma(k)` is injective on `\mathcal{S}_k`. -/
theorem applySign_injOn {d : ℕ} (k : Fin d → ℕ) :
    Set.InjOn (fun σ ↦ applySign σ k) (signFlips k) := by
  intro σ hσ σ' hσ' heq
  rw [Finset.mem_coe, mem_signFlips] at hσ hσ'
  ext j
  by_cases hkj : k j = 0
  · rw [hσ.2 j hkj, hσ'.2 j hkj]
  · have hcast : (k j : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hkj
    exact mul_right_cancel₀ hcast (congr_fun heq j)

/-- Equality of signed multi-indices `\sigma(k) = \sigma'(k)` on `\mathcal{S}_k` reduces to
`\sigma = \sigma'`. -/
theorem applySign_eq_iff_of_mem_signFlips {d : ℕ} {k : Fin d → ℕ} {σ σ' : Fin d → ℤ}
    (hσ : σ ∈ signFlips k) (hσ' : σ' ∈ signFlips k) :
    applySign σ k = applySign σ' k ↔ σ = σ' :=
  ⟨fun h ↦ applySign_injOn k hσ hσ' h, fun h ↦ h ▸ rfl⟩

/-- For `\sigma \in \mathcal{S}_k`, `\sigma(k)` equals the nonnegative multi-index `k'` if and
only if `k = k'` and `\sigma = 1`. -/
theorem applySign_eq_natToIntMulti_iff {d : ℕ} {k k' : Fin d → ℕ} {σ : Fin d → ℤ}
    (hσ : σ ∈ signFlips k) :
    applySign σ k = natToIntMulti k' ↔ k = k' ∧ σ = 1 := by
  constructor
  · intro h
    have hk : k = k' := by
      have habs := congr_arg intAbsMulti h
      rwa [intAbsMulti_applySign hσ, intAbsMulti_natToIntMulti] at habs
    subst hk
    rw [← applySign_one k] at h
    exact ⟨rfl, applySign_injOn k hσ (one_mem_signFlips k) h⟩
  · rintro ⟨rfl, rfl⟩
    exact applySign_one k

/-- The sign-flip set `\mathcal{S}_k` has cardinality `2^{|k|_0}`. -/
theorem card_signFlips {d : ℕ} (k : Fin d → ℕ) :
    (signFlips k).card = 2 ^ supportCard k := by
  have heq : signFlips k =
      Fintype.piFinset fun j : Fin d ↦
        if k j = 0 then ({1} : Finset ℤ) else ({1, -1} : Finset ℤ) := by
    ext σ
    rw [mem_signFlips, Fintype.mem_piFinset]
    constructor
    · rintro ⟨hpm, hzero⟩ j
      split_ifs with hj
      · simp [hzero j hj]
      · simpa using hpm j
    · intro h
      refine ⟨fun j ↦ ?_, fun j hj ↦ ?_⟩
      · specialize h j
        split_ifs at h with hkj <;> simp_all
      · specialize h j
        simpa [hj] using h
  have htwo : (({1, -1} : Finset ℤ)).card = 2 := by decide
  rw [heq, Fintype.card_piFinset]
  have hprod : (∏ j : Fin d,
      (if k j = 0 then ({1} : Finset ℤ) else ({1, -1} : Finset ℤ)).card) =
      ∏ j : Fin d, if k j = 0 then 1 else 2 := by
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    split_ifs <;> simp [htwo]
  rw [hprod, Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.prod_const]
  rfl

@[simp]
theorem signFlips_zero {d : ℕ} : signFlips (0 : Fin d → ℕ) = {1} := by
  ext σ
  simp only [mem_signFlips, Pi.zero_apply, forall_true_left, Finset.mem_singleton, funext_iff,
    Pi.one_apply, and_iff_right_iff_imp]
  intro h j
  exact Or.inl (h j)

@[simp]
theorem signFlipsNeId_zero {d : ℕ} : signFlipsNeId (0 : Fin d → ℕ) = ∅ := by
  simp [signFlipsNeId]

/-- `\mathcal{S}_k^*` has cardinality `2^{|k|_0} - 1`. -/
theorem card_signFlipsNeId {d : ℕ} (k : Fin d → ℕ) :
    (signFlipsNeId k).card = 2 ^ supportCard k - 1 := by
  rw [signFlipsNeId, Finset.card_erase_of_mem (one_mem_signFlips k), card_signFlips]

/-- Mirrored index set
`\mathcal{M}(\Lambda) = \{\sigma(k) \mid k \in \Lambda, \sigma \in \mathcal{S}_k\}`. -/
def mirroredSet {d : ℕ} (Λ : Set (Fin d → ℕ)) : Set (Fin d → ℤ) :=
  { h | ∃ k ∈ Λ, ∃ σ ∈ signFlips k, applySign σ k = h }

/-- Finite mirrored index set `\mathcal{M}(\Lambda)` of `Λ : Finset (Fin d → ℕ)`. -/
def mirroredFinset {d : ℕ} (Λ : Finset (Fin d → ℕ)) : Finset (Fin d → ℤ) :=
  Λ.biUnion fun k ↦ (signFlips k).image fun σ ↦ applySign σ k

theorem mirroredSet_def {d : ℕ} (Λ : Set (Fin d → ℕ)) :
    mirroredSet Λ = { h | ∃ k ∈ Λ, ∃ σ ∈ signFlips k, applySign σ k = h } := rfl

theorem mirroredFinset_def {d : ℕ} (Λ : Finset (Fin d → ℕ)) :
    mirroredFinset Λ = Λ.biUnion fun k ↦ (signFlips k).image fun σ ↦ applySign σ k := rfl

@[simp, grind =]
theorem mem_mirroredSet {d : ℕ} {Λ : Set (Fin d → ℕ)} {h : Fin d → ℤ} :
    h ∈ mirroredSet Λ ↔ intAbsMulti h ∈ Λ := by
  constructor
  · rintro ⟨k, hk, σ, hσ, rfl⟩
    rwa [intAbsMulti_applySign hσ]
  · intro hh
    exact ⟨intAbsMulti h, hh, intSign h, intSign_mem_signFlips h,
      applySign_intSign_intAbsMulti h⟩

@[simp]
theorem coe_mirroredFinset {d : ℕ} (Λ : Finset (Fin d → ℕ)) :
    (mirroredFinset Λ : Set (Fin d → ℤ)) = mirroredSet (Λ : Set (Fin d → ℕ)) := by
  ext h
  simp only [Finset.mem_coe, mirroredFinset, Finset.mem_biUnion, Finset.mem_image,
    mirroredSet, Set.mem_ofPred_eq]

@[simp, grind =]
theorem mem_mirroredFinset {d : ℕ} {Λ : Finset (Fin d → ℕ)} {h : Fin d → ℤ} :
    h ∈ mirroredFinset Λ ↔ intAbsMulti h ∈ Λ := by
  rw [← Finset.mem_coe, coe_mirroredFinset, mem_mirroredSet, Finset.mem_coe]

@[simp]
theorem mirroredSet_empty {d : ℕ} : mirroredSet (∅ : Set (Fin d → ℕ)) = ∅ := by
  ext h
  simp

@[simp]
theorem mirroredFinset_empty {d : ℕ} : mirroredFinset (∅ : Finset (Fin d → ℕ)) = ∅ := by
  ext h
  simp

/-- Monotonicity of `\mathcal{M}(\Lambda)` with respect to set inclusion. -/
theorem mirroredSet_mono {d : ℕ} {Λ₁ Λ₂ : Set (Fin d → ℕ)} (h : Λ₁ ⊆ Λ₂) :
    mirroredSet Λ₁ ⊆ mirroredSet Λ₂ := by
  intro x hx
  exact mem_mirroredSet.mpr (h (mem_mirroredSet.mp hx))

/-- Monotonicity of `mirroredFinset` with respect to `Finset` inclusion. -/
theorem mirroredFinset_mono {d : ℕ} {Λ₁ Λ₂ : Finset (Fin d → ℕ)} (h : Λ₁ ⊆ Λ₂) :
    mirroredFinset Λ₁ ⊆ mirroredFinset Λ₂ := by
  intro x hx
  exact mem_mirroredFinset.mpr (h (mem_mirroredFinset.mp hx))

theorem applySign_mem_mirroredSet {d : ℕ} {Λ : Set (Fin d → ℕ)} {k : Fin d → ℕ}
    {σ : Fin d → ℤ} (hk : k ∈ Λ) (hσ : σ ∈ signFlips k) :
    applySign σ k ∈ mirroredSet Λ := by
  rw [mem_mirroredSet, intAbsMulti_applySign hσ]
  exact hk

theorem applySign_mem_mirroredFinset {d : ℕ} {Λ : Finset (Fin d → ℕ)} {k : Fin d → ℕ}
    {σ : Fin d → ℤ} (hk : k ∈ Λ) (hσ : σ ∈ signFlips k) :
    applySign σ k ∈ mirroredFinset Λ := by
  rw [mem_mirroredFinset, intAbsMulti_applySign hσ]
  exact hk

theorem neg_mem_mirroredSet {d : ℕ} {Λ : Set (Fin d → ℕ)} {h : Fin d → ℤ}
    (hh : h ∈ mirroredSet Λ) : -h ∈ mirroredSet Λ := by
  simpa using hh

theorem neg_mem_mirroredSet_iff {d : ℕ} {Λ : Set (Fin d → ℕ)} {h : Fin d → ℤ} :
    -h ∈ mirroredSet Λ ↔ h ∈ mirroredSet Λ := by
  simp

theorem neg_mem_mirroredFinset {d : ℕ} {Λ : Finset (Fin d → ℕ)} {h : Fin d → ℤ}
    (hh : h ∈ mirroredFinset Λ) : -h ∈ mirroredFinset Λ := by
  simpa using hh

theorem neg_mem_mirroredFinset_iff {d : ℕ} {Λ : Finset (Fin d → ℕ)} {h : Fin d → ℤ} :
    -h ∈ mirroredFinset Λ ↔ h ∈ mirroredFinset Λ := by
  simp

theorem natToIntMulti_mem_mirroredSet {d : ℕ} {Λ : Set (Fin d → ℕ)} {k : Fin d → ℕ}
    (hk : k ∈ Λ) : natToIntMulti k ∈ mirroredSet Λ := by
  simpa using hk

theorem natToIntMulti_mem_mirroredSet_iff {d : ℕ} {Λ : Set (Fin d → ℕ)} {k : Fin d → ℕ} :
    natToIntMulti k ∈ mirroredSet Λ ↔ k ∈ Λ := by
  simp

theorem natToIntMulti_mem_mirroredFinset {d : ℕ} {Λ : Finset (Fin d → ℕ)} {k : Fin d → ℕ}
    (hk : k ∈ Λ) : natToIntMulti k ∈ mirroredFinset Λ := by
  simpa using hk

theorem natToIntMulti_mem_mirroredFinset_iff {d : ℕ} {Λ : Finset (Fin d → ℕ)} {k : Fin d → ℕ} :
    natToIntMulti k ∈ mirroredFinset Λ ↔ k ∈ Λ := by
  simp

theorem zero_mem_mirroredSet_iff {d : ℕ} {Λ : Set (Fin d → ℕ)} :
    (0 : Fin d → ℤ) ∈ mirroredSet Λ ↔ 0 ∈ Λ := by
  simp

theorem zero_mem_mirroredFinset_iff {d : ℕ} {Λ : Finset (Fin d → ℕ)} :
    (0 : Fin d → ℤ) ∈ mirroredFinset Λ ↔ 0 ∈ Λ := by
  simp

/-- Exact cardinality formula `\#\mathcal{M}(\Lambda) = \sum_{k \in \Lambda} 2^{|k|_0}` for any
finite index set `Λ`. -/
theorem card_mirroredFinset {d : ℕ} (Λ : Finset (Fin d → ℕ)) :
    (mirroredFinset Λ).card = ∑ k ∈ Λ, 2 ^ supportCard k := by
  rw [mirroredFinset, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.card_image_of_injOn (applySign_injOn k), card_signFlips]
  · intro k₁ _ k₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro h hh₁ hh₂
    rcases Finset.mem_image.mp hh₁ with ⟨σ₁, hσ₁, rfl⟩
    rcases Finset.mem_image.mp hh₂ with ⟨σ₂, hσ₂, heq⟩
    apply hne
    have habs := congr_arg intAbsMulti heq
    rwa [intAbsMulti_applySign hσ₂, intAbsMulti_applySign hσ₁, eq_comm] at habs

/-! ### 3. Block, Cross, Simplex, Hyperbolic Cross, Maximal, and Extremal Sets -/

/-- Block-type index set `\mathcal{B}_k = \{h \in \mathbb{N}_0^d \mid h \le k\}`. -/
def blockSet {d : ℕ} (k : Fin d → ℕ) : Set (Fin d → ℕ) :=
  { h | h ≤ k }

/-- Finite block-type index set `\mathcal{B}_k` as a `Finset`. -/
def blockFinset {d : ℕ} (k : Fin d → ℕ) : Finset (Fin d → ℕ) :=
  Fintype.piFinset fun j ↦ Finset.Iic (k j)

theorem blockSet_def {d : ℕ} (k : Fin d → ℕ) : blockSet k = { h | h ≤ k } := rfl

theorem blockFinset_def {d : ℕ} (k : Fin d → ℕ) :
    blockFinset k = Fintype.piFinset fun j ↦ Finset.Iic (k j) := rfl

@[simp, grind =]
theorem mem_blockSet {d : ℕ} {k h : Fin d → ℕ} : h ∈ blockSet k ↔ h ≤ k := Iff.rfl

@[simp, grind =]
theorem mem_blockFinset {d : ℕ} {k h : Fin d → ℕ} : h ∈ blockFinset k ↔ h ≤ k := by
  simp [blockFinset, Pi.le_def]

@[simp]
theorem coe_blockFinset {d : ℕ} (k : Fin d → ℕ) :
    (blockFinset k : Set (Fin d → ℕ)) = blockSet k := by
  ext h
  simp

@[simp]
theorem card_blockFinset {d : ℕ} (k : Fin d → ℕ) :
    (blockFinset k).card = ∏ j : Fin d, (k j + 1) := by
  simp [blockFinset, Fintype.card_piFinset]

/-- Cross-type index set
`\mathcal{C}_k = \{0\} \cup \{m e_j \mid 1 \le j \le d, 0 \le m \le k_j\}`. -/
def crossSet {d : ℕ} (k : Fin d → ℕ) : Set (Fin d → ℕ) :=
  { h | h = 0 ∨ ∃ j : Fin d, ∃ m ≤ k j, h = Pi.single j m }

/-- Finite cross-type index set `\mathcal{C}_k` as a `Finset`. -/
def crossFinset {d : ℕ} (k : Fin d → ℕ) : Finset (Fin d → ℕ) :=
  insert 0 (Finset.univ.biUnion fun j : Fin d ↦ (Finset.Iic (k j)).image (Pi.single j))

theorem crossSet_def {d : ℕ} (k : Fin d → ℕ) :
    crossSet k = { h | h = 0 ∨ ∃ j : Fin d, ∃ m ≤ k j, h = Pi.single j m } := rfl

theorem crossFinset_def {d : ℕ} (k : Fin d → ℕ) :
    crossFinset k =
      insert 0 (Finset.univ.biUnion fun j : Fin d ↦ (Finset.Iic (k j)).image (Pi.single j)) :=
  rfl

@[simp, grind =]
theorem mem_crossSet {d : ℕ} {k h : Fin d → ℕ} :
    h ∈ crossSet k ↔ h = 0 ∨ ∃ j : Fin d, ∃ m ≤ k j, h = Pi.single j m := Iff.rfl

@[simp, grind =]
theorem mem_crossFinset {d : ℕ} {k h : Fin d → ℕ} :
    h ∈ crossFinset k ↔ h = 0 ∨ ∃ j : Fin d, ∃ m ≤ k j, h = Pi.single j m := by
  simp only [crossFinset, Finset.mem_insert, Finset.mem_biUnion, Finset.mem_univ, true_and,
    Finset.mem_image, Finset.mem_Iic]
  refine or_congr_right ⟨?_, ?_⟩
  · rintro ⟨j, m, hm, rfl⟩
    exact ⟨j, m, hm, rfl⟩
  · rintro ⟨j, m, hm, rfl⟩
    exact ⟨j, m, hm, rfl⟩

@[simp]
theorem coe_crossFinset {d : ℕ} (k : Fin d → ℕ) :
    (crossFinset k : Set (Fin d → ℕ)) = crossSet k := by
  ext h
  simp

/-- Two-dimensional characterization `\mathcal{C}_k = \{h \le k \mid h_1 h_2 = 0\}`. -/
theorem mem_crossFinset_two_iff {k h : Fin 2 → ℕ} :
    h ∈ crossFinset k ↔ h ≤ k ∧ h 0 * h 1 = 0 := by
  rw [mem_crossFinset]
  constructor
  · rintro (rfl | ⟨j, m, hm, rfl⟩)
    · exact ⟨fun _ ↦ Nat.zero_le _, by simp⟩
    · fin_cases j
      · refine ⟨?_, by simp⟩
        rw [Pi.le_def, Fin.forall_fin_two]
        simpa using hm
      · refine ⟨?_, by simp⟩
        rw [Pi.le_def, Fin.forall_fin_two]
        simpa using hm
  · rintro ⟨hle, hmul⟩
    rcases mul_eq_zero.mp hmul with h0 | h1
    · right
      refine ⟨1, h 1, hle 1, ?_⟩
      ext i
      fin_cases i <;> simp [h0]
    · right
      refine ⟨0, h 0, hle 0, ?_⟩
      ext i
      fin_cases i <;> simp [h1]

/-- Set-level two-dimensional characterization `\mathcal{C}_k = \{h \le k \mid h_1 h_2 = 0\}`. -/
theorem mem_crossSet_two_iff {k h : Fin 2 → ℕ} :
    h ∈ crossSet k ↔ h ≤ k ∧ h 0 * h 1 = 0 := by
  rw [← coe_crossFinset, Finset.mem_coe, mem_crossFinset_two_iff]

/-- Anisotropic simplex index set
`\mathcal{S}_{w,u} = \{h \in \mathbb{N}_0^d \mid \|h\|_{w,\ell_1} \le u\}`. -/
def simplexSet {d : ℕ} (w : Fin d → ℝ) (u : ℝ) : Set (Fin d → ℕ) :=
  { h | weightedL1NormNat w h ≤ u }

/-- Finite anisotropic simplex index set `\mathcal{S}_{w,u}` (exact when `w > 0`). -/
noncomputable def simplexFinset {d : ℕ} (w : Fin d → ℝ) (u : ℝ) : Finset (Fin d → ℕ) :=
  if u < 0 then ∅
  else (blockFinset fun j ↦ ⌊u / w j⌋₊).filter fun h ↦ weightedL1NormNat w h ≤ u

theorem simplexSet_def {d : ℕ} (w : Fin d → ℝ) (u : ℝ) :
    simplexSet w u = { h | weightedL1NormNat w h ≤ u } := rfl

theorem simplexFinset_def {d : ℕ} (w : Fin d → ℝ) (u : ℝ) :
    simplexFinset w u =
      if u < 0 then ∅
      else (blockFinset fun j ↦ ⌊u / w j⌋₊).filter fun h ↦ weightedL1NormNat w h ≤ u := rfl

@[simp, grind =]
theorem mem_simplexSet {d : ℕ} {w : Fin d → ℝ} {u : ℝ} {h : Fin d → ℕ} :
    h ∈ simplexSet w u ↔ weightedL1NormNat w h ≤ u := Iff.rfl

/-- For strictly positive weights `w > 0`, membership in `simplexFinset w u` coincides with
`\|h\|_{w,\ell_1} \le u`. -/
theorem mem_simplexFinset_of_pos {d : ℕ} {w : Fin d → ℝ} (hw : ∀ j, 0 < w j)
    {u : ℝ} {h : Fin d → ℕ} :
    h ∈ simplexFinset w u ↔ weightedL1NormNat w h ≤ u := by
  rw [simplexFinset]
  split_ifs with hu
  · simp only [Finset.notMem_empty, false_iff, not_le]
    exact lt_of_lt_of_le hu (weightedL1NormNat_nonneg (fun j ↦ le_of_lt (hw j)) h)
  · simp only [Finset.mem_filter, mem_blockFinset, Pi.le_def, and_iff_right_iff_imp]
    intro hle j
    apply Nat.le_floor
    rw [le_div_iff₀' (hw j)]
    have hsingle : w j * (h j : ℝ) ≤ weightedL1NormNat w h :=
      Finset.single_le_sum (fun i _ ↦ mul_nonneg (le_of_lt (hw i)) (Nat.cast_nonneg (h i)))
        (Finset.mem_univ j)
    exact le_trans hsingle hle

/-- For strictly positive weights `w > 0`, the coercion of `simplexFinset w u` equals
`simplexSet w u`. -/
theorem coe_simplexFinset_of_pos {d : ℕ} {w : Fin d → ℝ} (hw : ∀ j, 0 < w j) (u : ℝ) :
    (simplexFinset w u : Set (Fin d → ℕ)) = simplexSet w u := by
  ext h
  simp [mem_simplexFinset_of_pos hw]

/-- Isotropic simplex index set
`\mathcal{S}_{\mathbf{1},k} = \{h \in \mathbb{N}_0^d \mid \sum_{j=1}^d h_j \le k\}`. -/
def isoSimplexSet {d : ℕ} (k : ℕ) : Set (Fin d → ℕ) :=
  { h | ∑ j : Fin d, h j ≤ k }

/-- Finite isotropic simplex index set `\mathcal{S}_{\mathbf{1},k}` as a `Finset`. -/
def isoSimplexFinset {d : ℕ} (k : ℕ) : Finset (Fin d → ℕ) :=
  (blockFinset fun _ ↦ k).filter fun h ↦ ∑ j : Fin d, h j ≤ k

theorem isoSimplexSet_def {d : ℕ} (k : ℕ) :
    isoSimplexSet (d := d) k = { h | ∑ j : Fin d, h j ≤ k } := rfl

theorem isoSimplexFinset_def {d : ℕ} (k : ℕ) :
    isoSimplexFinset (d := d) k =
      (blockFinset fun _ ↦ k).filter fun h ↦ ∑ j : Fin d, h j ≤ k := rfl

@[simp, grind =]
theorem mem_isoSimplexSet {d : ℕ} {k : ℕ} {h : Fin d → ℕ} :
    h ∈ isoSimplexSet k ↔ ∑ j : Fin d, h j ≤ k := Iff.rfl

@[simp, grind =]
theorem mem_isoSimplexFinset {d : ℕ} {k : ℕ} {h : Fin d → ℕ} :
    h ∈ isoSimplexFinset k ↔ ∑ j : Fin d, h j ≤ k := by
  simp only [isoSimplexFinset, Finset.mem_filter, mem_blockFinset, Pi.le_def,
    and_iff_right_iff_imp]
  intro hsum j
  exact le_trans (Finset.single_le_sum (fun i _ ↦ Nat.zero_le (h i)) (Finset.mem_univ j)) hsum

@[simp]
theorem coe_isoSimplexFinset {d : ℕ} (k : ℕ) :
    (isoSimplexFinset (d := d) k : Set (Fin d → ℕ)) = isoSimplexSet k := by
  ext h
  simp

/-- `isoSimplexSet k` is the unit-weight specialization `\mathcal{S}_{\mathbf{1},k}` of
`simplexSet`. -/
theorem isoSimplexSet_eq_simplexSet {d : ℕ} (k : ℕ) :
    isoSimplexSet (d := d) k = simplexSet (fun _ ↦ 1) (k : ℝ) := by
  ext h
  simp only [mem_isoSimplexSet, mem_simplexSet, weightedL1NormNat, one_mul]
  exact_mod_cast Iff.rfl

/-- `isoSimplexFinset k` is the unit-weight specialization `\mathcal{S}_{\mathbf{1},k}` of
`simplexFinset`. -/
theorem isoSimplexFinset_eq_simplexFinset {d : ℕ} (k : ℕ) :
    isoSimplexFinset (d := d) k = simplexFinset (fun _ ↦ 1) (k : ℝ) := by
  ext h
  rw [mem_isoSimplexFinset, mem_simplexFinset_of_pos (fun _ ↦ zero_lt_one)]
  simp only [weightedL1NormNat, one_mul]
  exact_mod_cast Iff.rfl

/-- Finite hyperbolic cross index set
`\mathcal{H}_{d,N} = \{k \in \mathbb{N}_0^d \mid \prod_{j=1}^d (k_j + 1) \le N\}`. -/
def hyperbolicCrossFinset (d N : ℕ) : Finset (Fin d → ℕ) :=
  if N = 0 then ∅
  else (blockFinset fun _ ↦ N - 1).filter fun k ↦ ∏ j : Fin d, (k j + 1) ≤ N

theorem hyperbolicCrossFinset_def (d N : ℕ) :
    hyperbolicCrossFinset d N =
      if N = 0 then ∅
      else (blockFinset fun _ ↦ N - 1).filter fun k ↦ ∏ j : Fin d, (k j + 1) ≤ N := rfl

@[simp, grind =]
theorem mem_hyperbolicCrossFinset {d N : ℕ} {k : Fin d → ℕ} :
    k ∈ hyperbolicCrossFinset d N ↔ ∏ j : Fin d, (k j + 1) ≤ N := by
  rw [hyperbolicCrossFinset]
  split_ifs with hN
  · subst hN
    simp only [Finset.notMem_empty, false_iff, not_le]
    exact Nat.pos_of_ne_zero (Finset.prod_ne_zero_iff.mpr fun j _ ↦ Nat.succ_ne_zero (k j))
  · simp only [Finset.mem_filter, mem_blockFinset, Pi.le_def, and_iff_right_iff_imp]
    intro hprod j
    have hfactor : k j + 1 ≤ ∏ i : Fin d, (k i + 1) :=
      Finset.single_le_prod (fun i _ ↦ Nat.succ_le_succ (Nat.zero_le (k i))) (Finset.mem_univ j)
    have hle : k j + 1 ≤ N := le_trans hfactor hprod
    omega

/-- Maximal elements `\mathcal{E}_{\le}(\Lambda)` of an index set `Λ` with respect to the
componentwise partial order (`\forall h \in \Lambda, k \le h \Rightarrow h = k`). -/
def maximalSet {d : ℕ} (Λ : Set (Fin d → ℕ)) : Set (Fin d → ℕ) :=
  { k ∈ Λ | ∀ h ∈ Λ, k ≤ h → h = k }

/-- Finite set of maximal elements `\mathcal{E}_{\le}(\Lambda)` of `Λ : Finset (Fin d → ℕ)`. -/
def maximalFinset {d : ℕ} (Λ : Finset (Fin d → ℕ)) : Finset (Fin d → ℕ) :=
  Λ.filter fun k ↦ ∀ h ∈ Λ, k ≤ h → h = k

theorem maximalSet_def {d : ℕ} (Λ : Set (Fin d → ℕ)) :
    maximalSet Λ = { k ∈ Λ | ∀ h ∈ Λ, k ≤ h → h = k } := rfl

theorem maximalFinset_def {d : ℕ} (Λ : Finset (Fin d → ℕ)) :
    maximalFinset Λ = Λ.filter fun k ↦ ∀ h ∈ Λ, k ≤ h → h = k := rfl

@[simp, grind =]
theorem mem_maximalSet {d : ℕ} {Λ : Set (Fin d → ℕ)} {k : Fin d → ℕ} :
    k ∈ maximalSet Λ ↔ k ∈ Λ ∧ ∀ h ∈ Λ, k ≤ h → h = k := Iff.rfl

@[simp, grind =]
theorem mem_maximalFinset {d : ℕ} {Λ : Finset (Fin d → ℕ)} {k : Fin d → ℕ} :
    k ∈ maximalFinset Λ ↔ k ∈ Λ ∧ ∀ h ∈ Λ, k ≤ h → h = k :=
  Finset.mem_filter

@[simp]
theorem coe_maximalFinset {d : ℕ} (Λ : Finset (Fin d → ℕ)) :
    (maximalFinset Λ : Set (Fin d → ℕ)) = maximalSet (Λ : Set (Fin d → ℕ)) := by
  ext k
  simp

theorem maximalSet_subset {d : ℕ} (Λ : Set (Fin d → ℕ)) : maximalSet Λ ⊆ Λ :=
  fun _ hk ↦ hk.1

theorem maximalFinset_subset {d : ℕ} (Λ : Finset (Fin d → ℕ)) : maximalFinset Λ ⊆ Λ :=
  Finset.filter_subset _ _

/-- Extremal elements `\mathcal{E}(\Lambda)` of an index set `Λ` (elements `k \in \Lambda` that
are not midpoints `2 \cdot k = h + h'` of distinct elements `h, h' \in \Lambda`). -/
def extremalSet {d : ℕ} (Λ : Set (Fin d → ℕ)) : Set (Fin d → ℕ) :=
  { k ∈ Λ | ∀ h ∈ Λ, ∀ h' ∈ Λ, 2 • k = h + h' → h = k ∧ h' = k }

/-- Finite set of extremal elements `\mathcal{E}(\Lambda)` of `Λ : Finset (Fin d → ℕ)`. -/
def extremalFinset {d : ℕ} (Λ : Finset (Fin d → ℕ)) : Finset (Fin d → ℕ) :=
  Λ.filter fun k ↦ ∀ h ∈ Λ, ∀ h' ∈ Λ, 2 • k = h + h' → h = k ∧ h' = k

theorem extremalSet_def {d : ℕ} (Λ : Set (Fin d → ℕ)) :
    extremalSet Λ =
      { k ∈ Λ | ∀ h ∈ Λ, ∀ h' ∈ Λ, 2 • k = h + h' → h = k ∧ h' = k } := rfl

theorem extremalFinset_def {d : ℕ} (Λ : Finset (Fin d → ℕ)) :
    extremalFinset Λ =
      Λ.filter fun k ↦ ∀ h ∈ Λ, ∀ h' ∈ Λ, 2 • k = h + h' → h = k ∧ h' = k := rfl

@[simp, grind =]
theorem mem_extremalSet {d : ℕ} {Λ : Set (Fin d → ℕ)} {k : Fin d → ℕ} :
    k ∈ extremalSet Λ ↔
      k ∈ Λ ∧ ∀ h ∈ Λ, ∀ h' ∈ Λ, 2 • k = h + h' → h = k ∧ h' = k := Iff.rfl

@[simp, grind =]
theorem mem_extremalFinset {d : ℕ} {Λ : Finset (Fin d → ℕ)} {k : Fin d → ℕ} :
    k ∈ extremalFinset Λ ↔
      k ∈ Λ ∧ ∀ h ∈ Λ, ∀ h' ∈ Λ, 2 • k = h + h' → h = k ∧ h' = k :=
  Finset.mem_filter

@[simp]
theorem coe_extremalFinset {d : ℕ} (Λ : Finset (Fin d → ℕ)) :
    (extremalFinset Λ : Set (Fin d → ℕ)) = extremalSet (Λ : Set (Fin d → ℕ)) := by
  ext k
  simp

theorem extremalSet_subset {d : ℕ} (Λ : Set (Fin d → ℕ)) : extremalSet Λ ⊆ Λ :=
  fun _ hk ↦ hk.1

theorem extremalFinset_subset {d : ℕ} (Λ : Finset (Fin d → ℕ)) : extremalFinset Λ ⊆ Λ :=
  Finset.filter_subset _ _

/-! ### 4. Reconstruction Plans and Admissibility Sets -/

/-- Exact integration (`plan0`) and Chebyshev coefficient reconstruction plans (`planA`, `planB`,
`planC`) for rank-1 lattice rules. -/
inductive Plan : Type
  | plan0
  | planA
  | planB
  | planC
  deriving DecidableEq, Repr

/-- Modular rank-1 lattice admissibility `(n, z) ∈ \mathcal{P}_{\mathrm{plan}}(\Lambda)` (`n > 0`,
`z ∈ \mathbb{Z}^d`) for `plan : Plan` on an index set `Λ : Set (Fin d → ℕ)`. -/
def IsAdmissible {d : ℕ} (plan : Plan) (Λ : Set (Fin d → ℕ)) (n : ℕ) (z : Fin d → ℤ) : Prop :=
  0 < n ∧
    match plan with
    | .plan0 =>
        ∀ h ∈ mirroredSet Λ, h ≠ 0 → ¬ (dotProduct h z ≡ 0 [ZMOD (n : ℤ)])
    | .planA =>
        ∀ h ∈ mirroredSet Λ, ∀ h' ∈ mirroredSet Λ, h ≠ h' →
          ¬ (dotProduct h z ≡ dotProduct h' z [ZMOD (n : ℤ)])
    | .planB =>
        ∀ h ∈ Λ, ∀ h' ∈ Λ, ∀ σ ∈ signFlips h, applySign σ h ≠ natToIntMulti h' →
          ¬ (dotProduct (applySign σ h) z ≡ dotProduct (natToIntMulti h') z [ZMOD (n : ℤ)])
    | .planC =>
        ∀ h ∈ Λ, ∀ h' ∈ Λ, ∀ σ ∈ signFlips h, h ≠ h' →
          ¬ (dotProduct (applySign σ h) z ≡ dotProduct (natToIntMulti h') z [ZMOD (n : ℤ)])

@[simp, grind =]
theorem isAdmissible_plan0_iff {d : ℕ} {Λ : Set (Fin d → ℕ)} {n : ℕ} {z : Fin d → ℤ} :
    IsAdmissible .plan0 Λ n z ↔
      0 < n ∧ ∀ h ∈ mirroredSet Λ, h ≠ 0 → ¬ (dotProduct h z ≡ 0 [ZMOD (n : ℤ)]) :=
  Iff.rfl

@[simp, grind =]
theorem isAdmissible_planA_iff {d : ℕ} {Λ : Set (Fin d → ℕ)} {n : ℕ} {z : Fin d → ℤ} :
    IsAdmissible .planA Λ n z ↔
      0 < n ∧ ∀ h ∈ mirroredSet Λ, ∀ h' ∈ mirroredSet Λ, h ≠ h' →
        ¬ (dotProduct h z ≡ dotProduct h' z [ZMOD (n : ℤ)]) :=
  Iff.rfl

@[simp, grind =]
theorem isAdmissible_planB_iff {d : ℕ} {Λ : Set (Fin d → ℕ)} {n : ℕ} {z : Fin d → ℤ} :
    IsAdmissible .planB Λ n z ↔
      0 < n ∧ ∀ h ∈ Λ, ∀ h' ∈ Λ, ∀ σ ∈ signFlips h, applySign σ h ≠ natToIntMulti h' →
        ¬ (dotProduct (applySign σ h) z ≡ dotProduct (natToIntMulti h') z [ZMOD (n : ℤ)]) :=
  Iff.rfl

@[simp, grind =]
theorem isAdmissible_planC_iff {d : ℕ} {Λ : Set (Fin d → ℕ)} {n : ℕ} {z : Fin d → ℤ} :
    IsAdmissible .planC Λ n z ↔
      0 < n ∧ ∀ h ∈ Λ, ∀ h' ∈ Λ, ∀ σ ∈ signFlips h, h ≠ h' →
        ¬ (dotProduct (applySign σ h) z ≡ dotProduct (natToIntMulti h') z [ZMOD (n : ℤ)]) :=
  Iff.rfl

/-- Every admissible pair `(n, z)` has a strictly positive number of lattice nodes `0 < n`. -/
theorem IsAdmissible.pos {d : ℕ} {plan : Plan} {Λ : Set (Fin d → ℕ)} {n : ℕ} {z : Fin d → ℤ}
    (h : IsAdmissible plan Λ n z) : 0 < n :=
  h.1

/-- Admissibility is anti-monotone in the index set `Λ`: if `Λ₁ ⊆ Λ₂`, any pair `(n, z)`
admissible for `Λ₂` is admissible for `Λ₁`. -/
theorem IsAdmissible.mono {d : ℕ} {plan : Plan} {Λ₁ Λ₂ : Set (Fin d → ℕ)} {n : ℕ}
    {z : Fin d → ℤ} (hsub : Λ₁ ⊆ Λ₂) (h : IsAdmissible plan Λ₂ n z) :
    IsAdmissible plan Λ₁ n z := by
  rcases h with ⟨hn, hadm⟩
  refine ⟨hn, ?_⟩
  cases plan with
  | plan0 =>
      intro x hx hne
      exact hadm x (mirroredSet_mono hsub hx) hne
  | planA =>
      intro x hx y hy hne
      exact hadm x (mirroredSet_mono hsub hx) y (mirroredSet_mono hsub hy) hne
  | planB =>
      intro x hx y hy σ hσ hne
      exact hadm x (hsub hx) y (hsub hy) σ hσ hne
  | planC =>
      intro x hx y hy σ hσ hne
      exact hadm x (hsub hx) y (hsub hy) σ hσ hne

/-- Plan A admissibility implies Plan B admissibility on any index set `Λ`. -/
theorem IsAdmissible.planB_of_planA {d : ℕ} {Λ : Set (Fin d → ℕ)} {n : ℕ} {z : Fin d → ℤ}
    (h : IsAdmissible .planA Λ n z) : IsAdmissible .planB Λ n z := by
  refine ⟨h.1, fun x hx y hy σ hσ hne ↦ ?_⟩
  exact h.2 (applySign σ x) (applySign_mem_mirroredSet hx hσ)
    (natToIntMulti y) (natToIntMulti_mem_mirroredSet hy) hne

/-- Plan B admissibility implies Plan C admissibility on any index set `Λ`. -/
theorem IsAdmissible.planC_of_planB {d : ℕ} {Λ : Set (Fin d → ℕ)} {n : ℕ} {z : Fin d → ℤ}
    (h : IsAdmissible .planB Λ n z) : IsAdmissible .planC Λ n z := by
  refine ⟨h.1, fun x hx y hy σ hσ hne ↦ h.2 x hx y hy σ hσ ?_⟩
  intro heq
  exact hne ((applySign_eq_natToIntMulti_iff hσ).mp heq).1

/-- Plan A admissibility implies Plan C admissibility on any index set `Λ`. -/
theorem IsAdmissible.planC_of_planA {d : ℕ} {Λ : Set (Fin d → ℕ)} {n : ℕ} {z : Fin d → ℤ}
    (h : IsAdmissible .planA Λ n z) : IsAdmissible .planC Λ n z :=
  h.planB_of_planA.planC_of_planB

/-- Admissibility set `\mathcal{P}_{\mathrm{plan}}(\Lambda)` of pairs `(n, z)` admissible for
`plan : Plan` on `Λ`. -/
def admissibleSet {d : ℕ} (plan : Plan) (Λ : Set (Fin d → ℕ)) : Set (ℕ × (Fin d → ℤ)) :=
  { p | IsAdmissible plan Λ p.1 p.2 }

theorem admissibleSet_def {d : ℕ} (plan : Plan) (Λ : Set (Fin d → ℕ)) :
    admissibleSet plan Λ = { p | IsAdmissible plan Λ p.1 p.2 } := rfl

@[simp, grind =]
theorem mem_admissibleSet {d : ℕ} {plan : Plan} {Λ : Set (Fin d → ℕ)}
    {p : ℕ × (Fin d → ℤ)} :
    p ∈ admissibleSet plan Λ ↔ IsAdmissible plan Λ p.1 p.2 := Iff.rfl

/-- Inclusion `Λ₁ ⊆ Λ₂` reverses inclusion on admissibility sets
`\mathcal{P}_{\mathrm{plan}}(\Lambda)`. -/
theorem admissibleSet_anti {d : ℕ} (plan : Plan) {Λ₁ Λ₂ : Set (Fin d → ℕ)}
    (hsub : Λ₁ ⊆ Λ₂) : admissibleSet plan Λ₂ ⊆ admissibleSet plan Λ₁ :=
  fun _ hp ↦ IsAdmissible.mono hsub hp

/-- Inclusion `\mathcal{P}_A(\Lambda) \subseteq \mathcal{P}_B(\Lambda)`. -/
theorem admissibleSet_planA_subset_planB {d : ℕ} (Λ : Set (Fin d → ℕ)) :
    admissibleSet .planA Λ ⊆ admissibleSet .planB Λ :=
  fun _ hp ↦ hp.planB_of_planA

/-- Inclusion `\mathcal{P}_B(\Lambda) \subseteq \mathcal{P}_C(\Lambda)`. -/
theorem admissibleSet_planB_subset_planC {d : ℕ} (Λ : Set (Fin d → ℕ)) :
    admissibleSet .planB Λ ⊆ admissibleSet .planC Λ :=
  fun _ hp ↦ hp.planC_of_planB

/-- Modulus-free integer admissibility of a generating vector `z ∈ \mathbb{Z}^d` for `plan : Plan`
on `Λ`, requiring exact integer dot-product distinctness without reduction modulo `n`. -/
def IsIntAdmissible {d : ℕ} (plan : Plan) (Λ : Set (Fin d → ℕ)) (z : Fin d → ℤ) : Prop :=
  match plan with
  | .plan0 =>
      ∀ h ∈ mirroredSet Λ, h ≠ 0 → dotProduct h z ≠ 0
  | .planA =>
      ∀ h ∈ mirroredSet Λ, ∀ h' ∈ mirroredSet Λ, h ≠ h' → dotProduct h z ≠ dotProduct h' z
  | .planB =>
      ∀ h ∈ Λ, ∀ h' ∈ Λ, ∀ σ ∈ signFlips h, applySign σ h ≠ natToIntMulti h' →
        dotProduct (applySign σ h) z ≠ dotProduct (natToIntMulti h') z
  | .planC =>
      ∀ h ∈ Λ, ∀ h' ∈ Λ, ∀ σ ∈ signFlips h, h ≠ h' →
        dotProduct (applySign σ h) z ≠ dotProduct (natToIntMulti h') z

@[simp, grind =]
theorem isIntAdmissible_plan0_iff {d : ℕ} {Λ : Set (Fin d → ℕ)} {z : Fin d → ℤ} :
    IsIntAdmissible .plan0 Λ z ↔ ∀ h ∈ mirroredSet Λ, h ≠ 0 → dotProduct h z ≠ 0 :=
  Iff.rfl

@[simp, grind =]
theorem isIntAdmissible_planA_iff {d : ℕ} {Λ : Set (Fin d → ℕ)} {z : Fin d → ℤ} :
    IsIntAdmissible .planA Λ z ↔
      ∀ h ∈ mirroredSet Λ, ∀ h' ∈ mirroredSet Λ, h ≠ h' → dotProduct h z ≠ dotProduct h' z :=
  Iff.rfl

@[simp, grind =]
theorem isIntAdmissible_planB_iff {d : ℕ} {Λ : Set (Fin d → ℕ)} {z : Fin d → ℤ} :
    IsIntAdmissible .planB Λ z ↔
      ∀ h ∈ Λ, ∀ h' ∈ Λ, ∀ σ ∈ signFlips h, applySign σ h ≠ natToIntMulti h' →
        dotProduct (applySign σ h) z ≠ dotProduct (natToIntMulti h') z :=
  Iff.rfl

@[simp, grind =]
theorem isIntAdmissible_planC_iff {d : ℕ} {Λ : Set (Fin d → ℕ)} {z : Fin d → ℤ} :
    IsIntAdmissible .planC Λ z ↔
      ∀ h ∈ Λ, ∀ h' ∈ Λ, ∀ σ ∈ signFlips h, h ≠ h' →
        dotProduct (applySign σ h) z ≠ dotProduct (natToIntMulti h') z :=
  Iff.rfl

/-- Modulus-free integer admissibility is anti-monotone in `Λ`. -/
theorem IsIntAdmissible.mono {d : ℕ} {plan : Plan} {Λ₁ Λ₂ : Set (Fin d → ℕ)} {z : Fin d → ℤ}
    (hsub : Λ₁ ⊆ Λ₂) (h : IsIntAdmissible plan Λ₂ z) :
    IsIntAdmissible plan Λ₁ z := by
  cases plan with
  | plan0 =>
      intro x hx hne
      exact h x (mirroredSet_mono hsub hx) hne
  | planA =>
      intro x hx y hy hne
      exact h x (mirroredSet_mono hsub hx) y (mirroredSet_mono hsub hy) hne
  | planB =>
      intro x hx y hy σ hσ hne
      exact h x (hsub hx) y (hsub hy) σ hσ hne
  | planC =>
      intro x hx y hy σ hσ hne
      exact h x (hsub hx) y (hsub hy) σ hσ hne

/-- Any generating vector admissible modulo `n` is also integer-admissible without modulus. -/
theorem IsAdmissible.isIntAdmissible {d : ℕ} {plan : Plan} {Λ : Set (Fin d → ℕ)} {n : ℕ}
    {z : Fin d → ℤ} (h : IsAdmissible plan Λ n z) :
    IsIntAdmissible plan Λ z := by
  rcases h with ⟨_, hadm⟩
  cases plan with
  | plan0 =>
      intro x hx hne heq
      exact hadm x hx hne (by rw [heq])
  | planA =>
      intro x hx y hy hne heq
      exact hadm x hx y hy hne (heq ▸ Int.ModEq.refl _)
  | planB =>
      intro x hx y hy σ hσ hne heq
      exact hadm x hx y hy σ hσ hne (heq ▸ Int.ModEq.refl _)
  | planC =>
      intro x hx y hy σ hσ hne heq
      exact hadm x hx y hy σ hσ hne (heq ▸ Int.ModEq.refl _)

end Papers.arxiv_2406_10145
