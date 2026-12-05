module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hao Liang, Jingyu Lu, Manolis C. Tsakiris,
   Lihong Zhi, "Unlabeled Sensing Using Rank-One Moment Matrix Completion", arXiv:2405.16407,
   https://arxiv.org/abs/2405.16407. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.RingTheory.Nullstellensatz
public import PaperLib.Optimization.SumOfSquares.MomentCone
public import PaperLib.Optimization.SumOfSquares.FlatTruncation

/-!
# Rank-One Moment Matrix Completion for Real Polynomial Systems

This module formalizes the rank-one moment matrix completion theory for real polynomial systems
from Section 3 (`\label{sec:moment}`) of Liang, Lu, Tsakiris, and Zhi (arXiv:2405.16407v1) under
standard Lean axioms, built on `Optimization.SumOfSquares`:

1. **Truncated and full moment sequences, localizing matrices, and convex feasible sets**:
   `TruncMomentSeq`, `FullMomentSeq`, `truncMomentMatrix`, `truncLocalizingMatrix`,
   `systemHalfDegree`, `KTReal`, `KReal`, convexity `convex_KTReal` and `convex_KReal`, Dirac
   truncated moments `diracTruncMoment`, rank-minimization optimal set `OptI`, and the nuclear-norm
   / trace relaxation objective `sdpTraceObjective`.
2. **Optimality of Dirac moments**: every real root `v ∈ zeroLocus ℝ (Ideal.span (Set.range g))`
   yields a feasible rank-one truncated moment sequence `diracTruncMoment v t ∈ OptI g t` for
   `systemHalfDegree g ≤ t`, and every feasible `y ∈ KTReal g t` satisfies
   `1 ≤ (truncMomentMatrix y).rank`.
3. **Converse rank-one characterization**: whenever `zeroLocus ℝ (Ideal.span (Set.range g))` is
   nonempty and `systemHalfDegree g ≤ t`, every optimal solution `ŷ ∈ OptI g t` equals
   `diracTruncMoment v t` for some real root `v ∈ zeroLocus ℝ (Ideal.span (Set.range g))`.
4. **Bijection between real roots and rank-one optimal solutions, unique-root extraction, and
   `Fin 2` witnesses**: `zeroLocus_equiv_optI`, `zeroLocus_equiv_optI_of_ne_bot`,
   `zeroLocus_equiv_optI_of_finite`, `unique_optI_of_unique_zeroLocus` recovering the unique root
   directly from the first row/column of `truncMomentMatrix ŷ`, and nontrivial `Fin 2` positive
   and negative witnesses.

## Main declarations

- `Papers.«arxiv-2405.16407».TruncMomentSeq`, `Papers.«arxiv-2405.16407».FullMomentSeq`,
  `Papers.«arxiv-2405.16407».truncMomentMatrix`,
  `Papers.«arxiv-2405.16407».truncLocalizingMatrix`,
  `Papers.«arxiv-2405.16407».systemHalfDegree`,
  `Papers.«arxiv-2405.16407».KTReal`, `Papers.«arxiv-2405.16407».KReal`,
  `Papers.«arxiv-2405.16407».convex_KTReal`, `Papers.«arxiv-2405.16407».diracTruncMoment`,
  `Papers.«arxiv-2405.16407».truncMomentMatrix_diracTruncMoment`,
  `Papers.«arxiv-2405.16407».OptI`, `Papers.«arxiv-2405.16407».sdpTraceObjective`,
  `Papers.«arxiv-2405.16407».trace_truncMomentMatrix_diracTruncMoment`.
- `Papers.«arxiv-2405.16407».diracTruncMoment_mem_KTReal`,
  `Papers.«arxiv-2405.16407».rank_truncMomentMatrix_diracTruncMoment`,
  `Papers.«arxiv-2405.16407».one_le_rank_truncMomentMatrix_of_mem_KTReal`,
  `Papers.«arxiv-2405.16407».diracTruncMoment_mem_OptI`.
- `Papers.«arxiv-2405.16407».exists_eq_diracTruncMoment_of_mem_OptI`.
- `Papers.«arxiv-2405.16407».zeroLocus_equiv_optI`,
  `Papers.«arxiv-2405.16407».zeroLocus_equiv_optI_of_ne_bot`,
  `Papers.«arxiv-2405.16407».zeroLocus_equiv_optI_of_finite`,
  `Papers.«arxiv-2405.16407».unique_optI_of_unique_zeroLocus`.
- `Papers.«arxiv-2405.16407».fin2_example_unique_optI`,
  `Papers.«arxiv-2405.16407».fin2_example_nonroot_not_mem_KTReal`.

## Source correspondence

Corresponds to `arxiv.tex`, Section 3 (`\label{sec:moment}`,
compiled lines 874–1044):
- Equations `\eqref{ps}`, `\eqref{sdp0}`, `\eqref{kt}`, `\eqref{k}`, `\eqref{sdp*}`, `\eqref{SDP}`:
  `TruncMomentSeq`, `FullMomentSeq`, `truncMomentMatrix`, `truncLocalizingMatrix`,
  `MvPolynomial.zeroLocus ℝ`, `systemHalfDegree`, `KTReal`, `KReal`, `convex_KTReal`,
  `diracTruncMoment`, `OptI`, `sdpTraceObjective`, `trace_truncMomentMatrix_diracTruncMoment`.
- `\label{prop:sol is opt}` (Proposition 1): `diracTruncMoment_mem_KTReal`,
  `rank_truncMomentMatrix_diracTruncMoment`, `one_le_rank_truncMomentMatrix_of_mem_KTReal`,
  `diracTruncMoment_mem_OptI`.
- Proposition 2 (unlabeled, lines 947–957): `exists_eq_diracTruncMoment_of_mem_OptI`.
- Theorem 3 (unlabeled, lines 959–966): `zeroLocus_equiv_optI` and
  `unique_optI_of_unique_zeroLocus`.
-/

@[expose] public section

namespace Papers.arxiv_2405_16407

open MvPolynomial Optimization.SumOfSquares
open scoped Matrix

/-! ### Moment sequences, localizing matrices, real varieties, and convex feasible sets -/

section Definitions

/-- Truncated moment sequence `y ∈ ℝ^{ℕ_{2t}^n}` indexed by multi-indices of total degree at most
`2 * t`. -/
abbrev TruncMomentSeq (n t : ℕ) : Type :=
  BoundedDegreeIndex (Fin n) (2 * t) → ℝ

/-- Full (infinite) moment sequence `y ∈ ℝ^{ℕ^n}` indexed by all exponent vectors `Fin n →₀ ℕ`. -/
abbrev FullMomentSeq (n : ℕ) : Type :=
  (Fin n →₀ ℕ) → ℝ

/-- The truncated moment matrix `M_t(y)` of order `t` associated to `y : TruncMomentSeq n t`. -/
noncomputable def truncMomentMatrix {n t : ℕ} (y : TruncMomentSeq n t) :
    Matrix (BoundedDegreeIndex (Fin n) t) (BoundedDegreeIndex (Fin n) t) ℝ :=
  momentMatrix t (truncatedRieszMap t y)

/-- Definitional formula for `truncMomentMatrix`. -/
theorem truncMomentMatrix_def {n t : ℕ} (y : TruncMomentSeq n t) :
    truncMomentMatrix y = momentMatrix t (truncatedRieszMap t y) := rfl

/-- Entry `(α, β)` of `truncMomentMatrix y` equals `y ⟨α + β, _⟩`. -/
@[simp, grind =] lemma truncMomentMatrix_apply {n t : ℕ} (y : TruncMomentSeq n t)
    (α β : BoundedDegreeIndex (Fin n) t) :
    truncMomentMatrix y α β =
      y ⟨α.1 + β.1, by rw [map_add]; exact (Nat.add_le_add α.2 β.2).trans_eq (two_mul t).symm⟩ :=
  momentMatrix_truncatedRieszMap_apply t y α β

/-- Every truncated moment matrix `truncMomentMatrix y` is symmetric. -/
theorem truncMomentMatrix_isSymm {n t : ℕ} (y : TruncMomentSeq n t) :
    (truncMomentMatrix y).IsSymm :=
  momentMatrix_isSymm t (truncatedRieszMap t y)

/-- `truncMomentMatrix` is additive in `y`. -/
@[simp] theorem truncMomentMatrix_add {n t : ℕ} (y₁ y₂ : TruncMomentSeq n t) :
    truncMomentMatrix (y₁ + y₂) = truncMomentMatrix y₁ + truncMomentMatrix y₂ := by
  ext α β; simp

/-- `truncMomentMatrix` is homogeneous with respect to real scalar multiplication. -/
@[simp] theorem truncMomentMatrix_smul {n t : ℕ} (c : ℝ) (y : TruncMomentSeq n t) :
    truncMomentMatrix (c • y) = c • truncMomentMatrix y := by
  ext α β; simp

/-- The truncated localizing matrix `M_{t - d_j}(g y)` associated to a polynomial `g`, truncation
order `t`, half-degree shift `d_j`, and truncated moment sequence `y : TruncMomentSeq n t`. -/
noncomputable def truncLocalizingMatrix {n : ℕ} (t d_j : ℕ) (g : MvPolynomial (Fin n) ℝ)
    (y : TruncMomentSeq n t) :
    Matrix (BoundedDegreeIndex (Fin n) (t - d_j)) (BoundedDegreeIndex (Fin n) (t - d_j)) ℝ :=
  localizingMatrix (t - d_j) g (truncatedRieszMap t y)

/-- Definitional formula for `truncLocalizingMatrix`. -/
theorem truncLocalizingMatrix_def {n : ℕ} (t d_j : ℕ) (g : MvPolynomial (Fin n) ℝ)
    (y : TruncMomentSeq n t) :
    truncLocalizingMatrix t d_j g y = localizingMatrix (t - d_j) g (truncatedRieszMap t y) := rfl

/-- Raw Riesz-functional entry formula for `truncLocalizingMatrix`. -/
lemma truncLocalizingMatrix_entry {n : ℕ} (t d_j : ℕ) (g : MvPolynomial (Fin n) ℝ)
    (y : TruncMomentSeq n t) (β₁ β₂ : BoundedDegreeIndex (Fin n) (t - d_j)) :
    truncLocalizingMatrix t d_j g y β₁ β₂ =
      truncatedRieszMap t y (g * monomial (β₁.1 + β₂.1) 1) := rfl

private lemma eq_sum_boundedDegreeIndex {n d : ℕ} {p : MvPolynomial (Fin n) ℝ}
    (hp : p.totalDegree ≤ d) :
    p = ∑ α : BoundedDegreeIndex (Fin n) d, p.coeff α.1 • monomial α.1 (1 : ℝ) := by
  classical
  let emb : BoundedDegreeIndex (Fin n) d ↪ (Fin n →₀ ℕ) :=
    ⟨Subtype.val, Subtype.val_injective⟩
  have hsub : p.support ⊆ (Finset.univ : Finset (BoundedDegreeIndex (Fin n) d)).map emb :=
    fun α hα ↦ Finset.mem_map.mpr
      ⟨⟨α, (MvPolynomial.le_totalDegree hα).trans hp⟩, Finset.mem_univ _, rfl⟩
  calc p = ∑ α ∈ p.support, monomial α (p.coeff α) := p.as_sum
    _ = ∑ α ∈ (Finset.univ : Finset (BoundedDegreeIndex (Fin n) d)).map emb,
          monomial α (p.coeff α) :=
        Finset.sum_subset hsub fun α _ hα ↦ by rw [notMem_support_iff.mp hα, monomial_zero]
    _ = ∑ α : BoundedDegreeIndex (Fin n) d, p.coeff α.1 • monomial α.1 (1 : ℝ) := by
        rw [Finset.sum_map]
        refine Finset.sum_congr rfl fun α _ ↦ ?_
        rw [smul_monomial, smul_eq_mul, mul_one]; rfl

/-- Explicit entry formula for `truncLocalizingMatrix t d_j g y` as
`∑ α, g.coeff α * y_{α + β₁ + β₂}` whenever `polyHalfDegree g ≤ d_j ≤ t`. -/
theorem truncLocalizingMatrix_apply {n t d_j : ℕ} {g : MvPolynomial (Fin n) ℝ}
    (hd1 : polyHalfDegree g ≤ d_j) (hd2 : d_j ≤ t) (y : TruncMomentSeq n t)
    (β₁ β₂ : BoundedDegreeIndex (Fin n) (t - d_j)) :
    truncLocalizingMatrix t d_j g y β₁ β₂ =
      ∑ α : BoundedDegreeIndex (Fin n) (2 * d_j), g.coeff α.1 *
        y ⟨α.1 + β₁.1 + β₂.1, by
          rw [map_add, map_add]
          exact (Nat.add_le_add (Nat.add_le_add α.2 β₁.2) β₂.2).trans (by omega)⟩ := by
  have hg_deg : g.totalDegree ≤ 2 * d_j :=
    (totalDegree_le_two_mul_polyHalfDegree g).trans (Nat.mul_le_mul_left 2 hd1)
  rw [truncLocalizingMatrix_entry]
  conv_lhs => rw [eq_sum_boundedDegreeIndex hg_deg, Finset.sum_mul, map_sum]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [smul_mul_assoc, map_smul, smul_eq_mul, monomial_mul_monomial, one_mul, ← add_assoc]
  exact congrArg (g.coeff α.1 * ·) (truncatedRieszMap_monomial t y ⟨α.1 + β₁.1 + β₂.1, _⟩)

/-- `truncLocalizingMatrix` is additive in `y`. -/
@[simp] theorem truncLocalizingMatrix_add {n : ℕ} (t d_j : ℕ) (g : MvPolynomial (Fin n) ℝ)
    (y₁ y₂ : TruncMomentSeq n t) :
    truncLocalizingMatrix t d_j g (y₁ + y₂) =
      truncLocalizingMatrix t d_j g y₁ + truncLocalizingMatrix t d_j g y₂ := by
  ext β₁ β₂
  simp only [truncLocalizingMatrix_entry, Matrix.add_apply, truncatedRieszMap_apply, Pi.add_apply,
    mul_add, Finset.sum_add_distrib]

/-- `truncLocalizingMatrix` is homogeneous with respect to real scalar multiplication in `y`. -/
@[simp] theorem truncLocalizingMatrix_smul {n : ℕ} (t d_j : ℕ) (g : MvPolynomial (Fin n) ℝ)
    (c : ℝ) (y : TruncMomentSeq n t) :
    truncLocalizingMatrix t d_j g (c • y) = c • truncLocalizingMatrix t d_j g y := by
  ext β₁ β₂
  simp only [truncLocalizingMatrix_entry, Matrix.smul_apply, smul_eq_mul, truncatedRieszMap_apply,
    Pi.smul_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α _ ↦ by ring

private lemma mem_zeroLocus_span_range_iff {n m : ℕ} {g : Fin m → MvPolynomial (Fin n) ℝ}
    {v : Fin n → ℝ} :
    v ∈ zeroLocus ℝ (Ideal.span (Set.range g)) ↔ ∀ j : Fin m, eval v (g j) = 0 := by
  rw [MvPolynomial.zeroLocus_span, Set.mem_ofPred_eq, Set.forall_mem_range]
  rfl

/-- The system half-degree `d = max_{j} ⌈deg(g_j) / 2⌉` of a polynomial family `g`. -/
noncomputable def systemHalfDegree {n m : ℕ} (g : Fin m → MvPolynomial (Fin n) ℝ) : ℕ :=
  Finset.univ.sup (fun j ↦ polyHalfDegree (g j))

/-- Definitional formula for `systemHalfDegree`. -/
theorem systemHalfDegree_def {n m : ℕ} (g : Fin m → MvPolynomial (Fin n) ℝ) :
    systemHalfDegree g = Finset.univ.sup (fun j ↦ polyHalfDegree (g j)) := rfl

/-- Each generator half-degree `polyHalfDegree (g j)` is bounded above by `systemHalfDegree g`. -/
theorem polyHalfDegree_le_systemHalfDegree {n m : ℕ} (g : Fin m → MvPolynomial (Fin n) ℝ)
    (j : Fin m) :
    polyHalfDegree (g j) ≤ systemHalfDegree g :=
  Finset.le_sup (f := fun k ↦ polyHalfDegree (g k)) (Finset.mem_univ j)

/-- The order-`t` truncated moment feasible set `K_t^ℝ` of the polynomial system `g = 0`. -/
def KTReal {n m : ℕ} (g : Fin m → MvPolynomial (Fin n) ℝ) (t : ℕ) :
    Set (TruncMomentSeq n t) :=
  {y | y ⟨0, by simp⟩ = 1 ∧ (truncMomentMatrix y).PosSemidef ∧
    ∀ j : Fin m, truncLocalizingMatrix t (polyHalfDegree (g j)) (g j) y = 0}

/-- Definitional formula for `KTReal`. -/
theorem KTReal_def {n m : ℕ} (g : Fin m → MvPolynomial (Fin n) ℝ) (t : ℕ) :
    KTReal g t = {y | y ⟨0, by simp⟩ = 1 ∧ (truncMomentMatrix y).PosSemidef ∧
      ∀ j : Fin m, truncLocalizingMatrix t (polyHalfDegree (g j)) (g j) y = 0} := rfl

/-- Membership characterization for `KTReal`. -/
@[simp, grind =] theorem mem_KTReal_iff {n m : ℕ} {g : Fin m → MvPolynomial (Fin n) ℝ}
    {t : ℕ} {y : TruncMomentSeq n t} :
    y ∈ KTReal g t ↔ y ⟨0, by simp⟩ = 1 ∧ (truncMomentMatrix y).PosSemidef ∧
      ∀ j : Fin m, truncLocalizingMatrix t (polyHalfDegree (g j)) (g j) y = 0 := Iff.rfl

/-- `KTReal g t` is a convex subset of `TruncMomentSeq n t`. -/
theorem convex_KTReal {n m : ℕ} (g : Fin m → MvPolynomial (Fin n) ℝ) (t : ℕ) :
    Convex ℝ (KTReal g t) := by
  rintro y₁ ⟨hy₁0, hy₁psd, hy₁loc⟩ y₂ ⟨hy₂0, hy₂psd, hy₂loc⟩ a b ha hb hab
  refine ⟨?_, ?_, fun j ↦ ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hy₁0, hy₂0, mul_one, hab]
  · rw [truncMomentMatrix_add, truncMomentMatrix_smul, truncMomentMatrix_smul]
    exact (hy₁psd.smul ha).add (hy₂psd.smul hb)
  · rw [truncLocalizingMatrix_add, truncLocalizingMatrix_smul, truncLocalizingMatrix_smul,
      hy₁loc j, hy₂loc j, smul_zero, smul_zero, add_zero]

/-- The Riesz linear functional `MvPolynomial (Fin n) ℝ →ₗ[ℝ] ℝ` associated to a full moment
sequence `y : FullMomentSeq n`. -/
noncomputable def fullRieszMap {n : ℕ} (y : FullMomentSeq n) :
    MvPolynomial (Fin n) ℝ →ₗ[ℝ] ℝ where
  toFun p := ∑ α ∈ p.support, p.coeff α * y α
  map_add' p q := by
    classical
    have hp : ∑ α ∈ p.support, p.coeff α * y α =
        ∑ α ∈ p.support ∪ q.support, p.coeff α * y α :=
      Finset.sum_subset Finset.subset_union_left fun α _ hα ↦ by
        rw [notMem_support_iff.mp hα, zero_mul]
    have hq : ∑ α ∈ q.support, q.coeff α * y α =
        ∑ α ∈ p.support ∪ q.support, q.coeff α * y α :=
      Finset.sum_subset Finset.subset_union_right fun α _ hα ↦ by
        rw [notMem_support_iff.mp hα, zero_mul]
    have hpq : ∑ α ∈ (p + q).support, (p + q).coeff α * y α =
        ∑ α ∈ p.support ∪ q.support, (p + q).coeff α * y α :=
      Finset.sum_subset MvPolynomial.support_add fun α _ hα ↦ by
        rw [notMem_support_iff.mp hα, zero_mul]
    rw [hp, hq, hpq, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [show (p + q).coeff α = p.coeff α + q.coeff α from rfl, add_mul]
  map_smul' c p := by
    classical
    simp only [RingHom.id_apply, smul_eq_mul]
    have hcp : ∑ α ∈ (c • p).support, (c • p).coeff α * y α =
        ∑ α ∈ p.support, (c • p).coeff α * y α :=
      Finset.sum_subset MvPolynomial.support_smul fun α _ hα ↦ by
        rw [notMem_support_iff.mp hα, zero_mul]
    rw [hcp, Finset.mul_sum]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [coeff_smul, smul_eq_mul, mul_assoc]

/-- Definitional formula for `fullRieszMap`. -/
theorem fullRieszMap_def {n : ℕ} (y : FullMomentSeq n) (p : MvPolynomial (Fin n) ℝ) :
    fullRieszMap y p = ∑ α ∈ p.support, p.coeff α * y α := rfl

/-- Evaluating `fullRieszMap y` on a monomial `X^α` returns `y α`. -/
@[simp] theorem fullRieszMap_monomial {n : ℕ} (y : FullMomentSeq n) (α : Fin n →₀ ℕ) :
    fullRieszMap y (monomial α 1) = y α := by
  rw [fullRieszMap_def, MvPolynomial.support_monomial]
  simp

/-- Evaluating `fullRieszMap y` at `1` returns `y 0`. -/
@[simp] theorem fullRieszMap_one {n : ℕ} (y : FullMomentSeq n) :
    fullRieszMap y 1 = y 0 := by
  have h1 : (1 : MvPolynomial (Fin n) ℝ) = monomial (0 : Fin n →₀ ℕ) 1 := by simp
  rw [h1, fullRieszMap_monomial]

/-- The full (infinite) moment feasible set `K^ℝ` of the polynomial system `g = 0`, requiring
`y 0 = 1`, positive semidefiniteness of all finite principal submatrices `M_t(y)`, and vanishing
of all localizing entries `M(g_j y)`. -/
def KReal {n m : ℕ} (g : Fin m → MvPolynomial (Fin n) ℝ) : Set (FullMomentSeq n) :=
  {y | y 0 = 1 ∧ (∀ t : ℕ, (momentMatrix t (fullRieszMap y)).PosSemidef) ∧
    ∀ (j : Fin m) (α β : Fin n →₀ ℕ), fullRieszMap y (g j * monomial (α + β) 1) = 0}

/-- Definitional formula for `KReal`. -/
theorem KReal_def {n m : ℕ} (g : Fin m → MvPolynomial (Fin n) ℝ) :
    KReal g = {y | y 0 = 1 ∧ (∀ t : ℕ, (momentMatrix t (fullRieszMap y)).PosSemidef) ∧
      ∀ (j : Fin m) (α β : Fin n →₀ ℕ), fullRieszMap y (g j * monomial (α + β) 1) = 0} := rfl

/-- Membership characterization for `KReal`. -/
@[simp, grind =] theorem mem_KReal_iff {n m : ℕ} {g : Fin m → MvPolynomial (Fin n) ℝ}
    {y : FullMomentSeq n} :
    y ∈ KReal g ↔ y 0 = 1 ∧ (∀ t : ℕ, (momentMatrix t (fullRieszMap y)).PosSemidef) ∧
      ∀ (j : Fin m) (α β : Fin n →₀ ℕ), fullRieszMap y (g j * monomial (α + β) 1) = 0 := Iff.rfl

/-- When `systemHalfDegree g ≤ t`, restricting any `y ∈ KReal g` to multi-indices of degree at
most `2 * t` produces a member of `KTReal g t`. -/
theorem restrict_mem_KTReal_of_mem_KReal {n m t : ℕ} {g : Fin m → MvPolynomial (Fin n) ℝ}
    (ht : systemHalfDegree g ≤ t) {y : FullMomentSeq n} (hy : y ∈ KReal g) :
    (fun α : BoundedDegreeIndex (Fin n) (2 * t) ↦ y α.1) ∈ KTReal g t := by
  let y_t : TruncMomentSeq n t := fun α ↦ y α.1
  have hM : truncMomentMatrix y_t = momentMatrix t (fullRieszMap y) := by
    ext α β
    rw [truncMomentMatrix_apply, momentMatrix_apply, fullRieszMap_monomial]
  refine ⟨hy.1, ?_, fun j ↦ ?_⟩
  · rw [hM]; exact hy.2.1 t
  · ext β₁ β₂
    have hdj : polyHalfDegree (g j) ≤ t := (polyHalfDegree_le_systemHalfDegree g j).trans ht
    rw [truncLocalizingMatrix_apply le_rfl hdj]
    have hsum : fullRieszMap y (g j * monomial (β₁.1 + β₂.1) 1) =
        ∑ α : BoundedDegreeIndex (Fin n) (2 * polyHalfDegree (g j)),
          (g j).coeff α.1 * y (α.1 + β₁.1 + β₂.1) := by
      have hg_deg : g j = ∑ α : BoundedDegreeIndex (Fin n) (2 * polyHalfDegree (g j)),
          (g j).coeff α.1 • monomial α.1 1 :=
        eq_sum_boundedDegreeIndex (totalDegree_le_two_mul_polyHalfDegree (g j))
      have h1 : fullRieszMap y (g j * monomial (β₁.1 + β₂.1) 1) =
          fullRieszMap y ((∑ α : BoundedDegreeIndex (Fin n) (2 * polyHalfDegree (g j)),
            (g j).coeff α.1 • monomial α.1 1) * monomial (β₁.1 + β₂.1) 1) :=
        congrArg (fun p ↦ fullRieszMap y (p * monomial (β₁.1 + β₂.1) 1)) hg_deg
      rw [h1, Finset.sum_mul, map_sum]
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      rw [smul_mul_assoc, map_smul, smul_eq_mul, monomial_mul_monomial, one_mul, ← add_assoc,
        fullRieszMap_monomial]
    rw [← hsum]
    exact hy.2.2 j β₁.1 β₂.1

/-- `KReal g` is a convex subset of `FullMomentSeq n`. -/
theorem convex_KReal {n m : ℕ} (g : Fin m → MvPolynomial (Fin n) ℝ) : Convex ℝ (KReal g) := by
  rintro y₁ ⟨hy₁0, hy₁psd, hy₁loc⟩ y₂ ⟨hy₂0, hy₂psd, hy₂loc⟩ a b ha hb hab
  have hmap : fullRieszMap (a • y₁ + b • y₂) = a • fullRieszMap y₁ + b • fullRieszMap y₂ := by
    ext α
    change fullRieszMap (a • y₁ + b • y₂) (monomial α 1) =
      (a • fullRieszMap y₁ + b • fullRieszMap y₂) (monomial α 1)
    simp [fullRieszMap_monomial, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  refine ⟨?_, fun t ↦ ?_, fun j α β ↦ ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hy₁0, hy₂0, mul_one, hab]
  · rw [hmap, momentMatrix_add, momentMatrix_smul, momentMatrix_smul]
    exact ((hy₁psd t).smul ha).add ((hy₂psd t).smul hb)
  · rw [hmap]
    simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, hy₁loc j α β,
      hy₂loc j α β, mul_zero, add_zero]

/-- The truncated moment sequence `y_t^{δ_v}` generated by the Dirac measure at `v : Fin n → ℝ`. -/
noncomputable def diracTruncMoment {n : ℕ} (v : Fin n → ℝ) (t : ℕ) : TruncMomentSeq n t :=
  fun α ↦ eval v (monomial α.1 1)

/-- Definitional formula for `diracTruncMoment`. -/
theorem diracTruncMoment_def {n : ℕ} (v : Fin n → ℝ) (t : ℕ) :
    diracTruncMoment v t = fun α ↦ eval v (monomial α.1 1) := rfl

/-- Entry formula for `diracTruncMoment`. -/
@[simp, grind =] lemma diracTruncMoment_apply {n : ℕ} (v : Fin n → ℝ) (t : ℕ)
    (α : BoundedDegreeIndex (Fin n) (2 * t)) :
    diracTruncMoment v t α = eval v (monomial α.1 1) := rfl

/-- Evaluating `truncatedRieszMap t (diracTruncMoment v t)` on any polynomial `p` of total degree
at most `2 * t` coincides with `eval v p`. -/
theorem truncatedRieszMap_diracTruncMoment {n t : ℕ} (v : Fin n → ℝ)
    {p : MvPolynomial (Fin n) ℝ} (hp : p.totalDegree ≤ 2 * t) :
    truncatedRieszMap t (diracTruncMoment v t) p = eval v p := by
  conv_lhs => rw [eq_sum_boundedDegreeIndex hp, map_sum]
  conv_rhs => rw [eq_sum_boundedDegreeIndex hp, map_sum]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [map_smul, smul_eq_mul, truncatedRieszMap_monomial, diracTruncMoment_apply,
    smul_eq_C_mul, map_mul, eval_C]

/-- The truncated moment matrix of `diracTruncMoment v t` equals `pointEvalMatrix t v`. -/
theorem truncMomentMatrix_diracTruncMoment {n : ℕ} (v : Fin n → ℝ) (t : ℕ) :
    truncMomentMatrix (diracTruncMoment v t) = pointEvalMatrix t v := by
  ext α β
  simp [truncMomentMatrix_apply, diracTruncMoment_apply, pointEvalMatrix_apply]

/-- The optimal solution set `Opt(I)` of the rank-minimization moment problem over `K_t^ℝ`. -/
def OptI {n m : ℕ} (g : Fin m → MvPolynomial (Fin n) ℝ) (t : ℕ) :
    Set (TruncMomentSeq n t) :=
  {y ∈ KTReal g t | ∀ z ∈ KTReal g t, (truncMomentMatrix y).rank ≤ (truncMomentMatrix z).rank}

/-- Definitional formula for `OptI`. -/
theorem OptI_def {n m : ℕ} (g : Fin m → MvPolynomial (Fin n) ℝ) (t : ℕ) :
    OptI g t =
      {y ∈ KTReal g t |
        ∀ z ∈ KTReal g t, (truncMomentMatrix y).rank ≤ (truncMomentMatrix z).rank} := rfl

/-- Membership characterization for `OptI`. -/
@[simp, grind =] theorem mem_OptI_iff {n m : ℕ} {g : Fin m → MvPolynomial (Fin n) ℝ}
    {t : ℕ} {y : TruncMomentSeq n t} :
    y ∈ OptI g t ↔ y ∈ KTReal g t ∧
      ∀ z ∈ KTReal g t, (truncMomentMatrix y).rank ≤ (truncMomentMatrix z).rank := Iff.rfl

/-- The trace objective `trace(M_t(y))` of the nuclear-norm SDP relaxation. -/
noncomputable def sdpTraceObjective {n t : ℕ} (y : TruncMomentSeq n t) : ℝ :=
  (truncMomentMatrix y).trace

/-- Definitional formula for `sdpTraceObjective`. -/
theorem sdpTraceObjective_def {n t : ℕ} (y : TruncMomentSeq n t) :
    sdpTraceObjective y = (truncMomentMatrix y).trace := rfl

/-- On a Dirac moment sequence `diracTruncMoment v t`, `sdpTraceObjective` equals
`∑ α, (eval v (monomial α.1 1)) ^ 2`. -/
theorem trace_truncMomentMatrix_diracTruncMoment {n : ℕ} (v : Fin n → ℝ) (t : ℕ) :
    sdpTraceObjective (diracTruncMoment v t) =
      ∑ α : BoundedDegreeIndex (Fin n) t, (eval v (monomial α.1 1)) ^ 2 := by
  rw [sdpTraceObjective_def, truncMomentMatrix_diracTruncMoment, Matrix.trace]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [Matrix.diag_apply, pointEvalMatrix_apply, sq, ← map_mul, monomial_mul_monomial, one_mul]

/-- Every feasible truncated moment sequence `y ∈ KTReal g t` satisfies
`1 ≤ sdpTraceObjective y`. -/
theorem one_le_sdpTraceObjective_of_mem_KTReal {n m t : ℕ}
    {g : Fin m → MvPolynomial (Fin n) ℝ} {y : TruncMomentSeq n t} (hy : y ∈ KTReal g t) :
    1 ≤ sdpTraceObjective y := by
  rw [sdpTraceObjective_def, Matrix.trace]
  let α₀ : BoundedDegreeIndex (Fin n) t := ⟨0, by simp⟩
  have hnonneg : ∀ α : BoundedDegreeIndex (Fin n) t, 0 ≤ (truncMomentMatrix y).diag α :=
    fun α ↦ hy.2.1.diag_nonneg
  have hsingle := Finset.single_le_sum (fun α _ ↦ hnonneg α) (Finset.mem_univ α₀)
  have h00 : (truncMomentMatrix y).diag α₀ = 1 := by
    rw [Matrix.diag_apply, truncMomentMatrix_apply]
    simpa [α₀] using hy.1
  linarith

end Definitions

/-! ### Optimality of Dirac moments -/

section Optimality

/-- Every real root `v` of `Ideal.span (Set.range g)` generates a feasible truncated moment
sequence `diracTruncMoment v t ∈ KTReal g t` whenever `systemHalfDegree g ≤ t`. -/
theorem diracTruncMoment_mem_KTReal {n m t : ℕ} {g : Fin m → MvPolynomial (Fin n) ℝ}
    {v : Fin n → ℝ} (hv : v ∈ zeroLocus ℝ (Ideal.span (Set.range g)))
    (ht : systemHalfDegree g ≤ t) :
    diracTruncMoment v t ∈ KTReal g t := by
  refine ⟨?_, ?_, fun j ↦ ?_⟩
  · simp [diracTruncMoment_apply]
  · rw [truncMomentMatrix_diracTruncMoment]
    exact posSemidef_pointEvalMatrix t v
  · ext β₁ β₂
    have hdj : polyHalfDegree (g j) ≤ t := (polyHalfDegree_le_systemHalfDegree g j).trans ht
    have hdeg_g : (g j).totalDegree ≤ 2 * polyHalfDegree (g j) :=
      totalDegree_le_two_mul_polyHalfDegree (g j)
    have hdeg_m : (monomial (β₁.1 + β₂.1) (1 : ℝ)).totalDegree ≤ 2 * (t - polyHalfDegree (g j)) :=
      (totalDegree_monomial_le _ _).trans <| by
        change (β₁.1 + β₂.1).degree ≤ 2 * (t - polyHalfDegree (g j))
        rw [map_add]
        exact (Nat.add_le_add β₁.2 β₂.2).trans_eq (two_mul _).symm
    have hdeg_prod : (g j * monomial (β₁.1 + β₂.1) 1).totalDegree ≤ 2 * t :=
      (totalDegree_mul _ _).trans (by omega)
    rw [truncLocalizingMatrix_entry, Matrix.zero_apply,
      truncatedRieszMap_diracTruncMoment v hdeg_prod, map_mul,
      mem_zeroLocus_span_range_iff.mp hv j, zero_mul]

/-- The truncated moment matrix of every Dirac moment sequence `diracTruncMoment v t` has rank
`1`. -/
theorem rank_truncMomentMatrix_diracTruncMoment {n : ℕ} (v : Fin n → ℝ) (t : ℕ) :
    (truncMomentMatrix (diracTruncMoment v t)).rank = 1 := by
  rw [truncMomentMatrix_diracTruncMoment, rank_pointEvalMatrix]

/-- Every feasible truncated moment sequence `y ∈ KTReal g t` has a moment matrix of rank at least
`1`. -/
theorem one_le_rank_truncMomentMatrix_of_mem_KTReal {n m t : ℕ}
    {g : Fin m → MvPolynomial (Fin n) ℝ} {y : TruncMomentSeq n t} (hy : y ∈ KTReal g t) :
    1 ≤ (truncMomentMatrix y).rank :=
  one_le_rank_momentMatrix_of_map_one (by rw [truncatedRieszMap_one, hy.1])

/-- Every Dirac moment sequence `diracTruncMoment v t` from a real root `v` of `g` is an optimal
solution of the rank-minimization moment problem (`diracTruncMoment v t ∈ OptI g t`) whenever
`systemHalfDegree g ≤ t`. -/
theorem diracTruncMoment_mem_OptI {n m t : ℕ} {g : Fin m → MvPolynomial (Fin n) ℝ}
    {v : Fin n → ℝ} (hv : v ∈ zeroLocus ℝ (Ideal.span (Set.range g)))
    (ht : systemHalfDegree g ≤ t) :
    diracTruncMoment v t ∈ OptI g t :=
  ⟨diracTruncMoment_mem_KTReal hv ht, fun _ hz ↦ by
    rw [rank_truncMomentMatrix_diracTruncMoment]
    exact one_le_rank_truncMomentMatrix_of_mem_KTReal hz⟩

/-- When `zeroLocus ℝ (Ideal.span (Set.range g))` is nonempty and `systemHalfDegree g ≤ t`, every
optimal solution `y ∈ OptI g t` satisfies `(truncMomentMatrix y).rank = 1`. -/
theorem rank_truncMomentMatrix_eq_one_of_mem_OptI {n m t : ℕ}
    {g : Fin m → MvPolynomial (Fin n) ℝ}
    (hne : (zeroLocus ℝ (Ideal.span (Set.range g))).Nonempty)
    (ht : systemHalfDegree g ≤ t) {y : TruncMomentSeq n t} (hy : y ∈ OptI g t) :
    (truncMomentMatrix y).rank = 1 := by
  obtain ⟨ξ₀, hξ₀⟩ := hne
  have hle : (truncMomentMatrix y).rank ≤ 1 := by
    calc (truncMomentMatrix y).rank
        ≤ (truncMomentMatrix (diracTruncMoment ξ₀ t)).rank :=
          hy.2 _ (diracTruncMoment_mem_KTReal hξ₀ ht)
      _ = 1 := rank_truncMomentMatrix_diracTruncMoment ξ₀ t
  exact le_antisymm hle (one_le_rank_truncMomentMatrix_of_mem_KTReal hy.1)

end Optimality

/-! ### Converse rank-one characterization and bijection with the real variety -/

section ConverseAndBijection

private lemma eq_zero_of_finsupp_degree_eq_zero {n : ℕ} {α : Fin n →₀ ℕ}
    (hdeg : α.degree = 0) : α = 0 := by
  ext i
  rw [Finsupp.zero_apply]
  by_contra hne
  have hle : α i ≤ ∑ j ∈ α.support, α j :=
    Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finsupp.mem_support_iff.mpr hne)
  have hsum : ∑ j ∈ α.support, α j = 0 := hdeg
  omega

private lemma exists_add_boundedDegreeIndex {n t : ℕ} :
    ∀ m : ℕ, ∀ γ : Fin n →₀ ℕ, γ.degree = m → m ≤ 2 * t →
      ∃ α β : BoundedDegreeIndex (Fin n) t, γ = α.1 + β.1 := by
  intro m
  induction m with
  | zero =>
    intro γ hdeg _
    exact ⟨⟨0, by simp⟩, ⟨0, by simp⟩, by simp [eq_zero_of_finsupp_degree_eq_zero hdeg]⟩
  | succ m ih =>
    intro γ hdeg hm
    have hne : γ ≠ 0 := fun h0 ↦ by rw [h0, map_zero] at hdeg; omega
    obtain ⟨i, hi⟩ : ∃ i : Fin n, γ i ≠ 0 := by
      by_contra hall; push Not at hall; exact hne (Finsupp.ext hall)
    let γ' : Fin n →₀ ℕ := γ - Finsupp.single i 1
    have hsplit : γ' + Finsupp.single i 1 = γ := by
      ext j
      simp only [γ', Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
      by_cases hj : i = j
      · subst hj; simp; omega
      · simp [hj]
    have hdeg' : γ'.degree = m := by
      have hsum := congrArg Finsupp.degree hsplit
      rw [map_add, Finsupp.degree_single, hdeg] at hsum
      omega
    obtain ⟨α, β, hγ'⟩ := ih γ' hdeg' (by omega)
    have hsum : α.1.degree + β.1.degree = m := by rw [← map_add, ← hγ', hdeg']
    by_cases hα : α.1.degree < t
    · refine ⟨⟨α.1 + Finsupp.single i 1, by rw [map_add, Finsupp.degree_single]; omega⟩, β, ?_⟩
      change γ = α.1 + Finsupp.single i 1 + β.1
      rw [← hsplit, hγ', add_assoc, add_comm β.1 (Finsupp.single i 1), ← add_assoc]
    · refine ⟨α, ⟨β.1 + Finsupp.single i 1, by rw [map_add, Finsupp.degree_single]; omega⟩, ?_⟩
      change γ = α.1 + (β.1 + Finsupp.single i 1)
      rw [← hsplit, hγ', add_assoc]

/-- When `zeroLocus ℝ (Ideal.span (Set.range g))` is nonempty and `systemHalfDegree g ≤ t`, every
optimal solution `yHat ∈ OptI g t` is the Dirac truncated moment sequence `diracTruncMoment v t`
of some real root `v ∈ zeroLocus ℝ (Ideal.span (Set.range g))`. -/
theorem exists_eq_diracTruncMoment_of_mem_OptI {n m t : ℕ}
    {g : Fin m → MvPolynomial (Fin n) ℝ}
    (hne : (zeroLocus ℝ (Ideal.span (Set.range g))).Nonempty)
    (ht : systemHalfDegree g ≤ t) {yHat : TruncMomentSeq n t} (hyHat : yHat ∈ OptI g t) :
    ∃ v ∈ zeroLocus ℝ (Ideal.span (Set.range g)), yHat = diracTruncMoment v t := by
  cases t with
  | zero =>
    obtain ⟨ξ₀, hξ₀⟩ := hne
    refine ⟨ξ₀, hξ₀, funext fun α ↦ ?_⟩
    have hα0 : α.1 = 0 :=
      eq_zero_of_finsupp_degree_eq_zero (Nat.eq_zero_of_le_zero (by simpa using α.2))
    have hα_sub : α = ⟨0, by simp⟩ := Subtype.ext hα0
    rw [hα_sub, hyHat.1.1, diracTruncMoment_apply]
    simp
  | succ t' =>
    let t := t' + 1
    have ht1 : 1 ≤ t := Nat.succ_le_succ (Nat.zero_le t')
    have hrank : (truncMomentMatrix yHat).rank = 1 :=
      rank_truncMomentMatrix_eq_one_of_mem_OptI hne ht hyHat
    let L := truncatedRieszMap t yHat
    have h00 : momentMatrix t L ⟨0, by simp⟩ ⟨0, by simp⟩ = 1 := by
      simpa [truncMomentMatrix_def] using
        (by rw [momentMatrix_truncatedRieszMap_apply]; simpa using hyHat.1.1 :
          momentMatrix t L ⟨0, by simp⟩ ⟨0, by simp⟩ = 1)
    have hMat := eq_pointEvalMatrix_firstMoment_of_rank_le_one ht1 hyHat.1.2.1 h00 hrank.le
    let v : Fin n → ℝ := fun i ↦ L (X i)
    have hyHat_eq : yHat = diracTruncMoment v t := by
      ext γ
      obtain ⟨α, β, hγ⟩ := exists_add_boundedDegreeIndex γ.1.degree γ.1 rfl γ.2
      have hentry := congrFun (congrFun hMat α) β
      rw [momentMatrix_truncatedRieszMap_apply, pointEvalMatrix_apply] at hentry
      rw [diracTruncMoment_apply, hγ]
      simpa [show (⟨α.1 + β.1, _⟩ : BoundedDegreeIndex (Fin n) (2 * t)) =
        ⟨γ.1, γ.2⟩ from Subtype.ext hγ.symm] using hentry
    refine ⟨v, mem_zeroLocus_span_range_iff.mpr fun j ↦ ?_, hyHat_eq⟩
    have hdj : polyHalfDegree (g j) ≤ t := (polyHalfDegree_le_systemHalfDegree g j).trans ht
    let β₀ : BoundedDegreeIndex (Fin n) (t - polyHalfDegree (g j)) := ⟨0, by simp⟩
    have hloc0 := congrFun (congrFun (hyHat.1.2.2 j) β₀) β₀
    rw [truncLocalizingMatrix_entry, Matrix.zero_apply, add_zero, monomial_zero', map_one,
      mul_one] at hloc0
    have hdeg_g : (g j).totalDegree ≤ 2 * t :=
      (totalDegree_le_two_mul_polyHalfDegree (g j)).trans (Nat.mul_le_mul_left 2 hdj)
    have heval : L (g j) = eval v (g j) := by
      dsimp only [L]
      rw [hyHat_eq]
      exact truncatedRieszMap_diracTruncMoment v hdeg_g
    exact heval.symm.trans hloc0

/-- Bijection `zeroLocus ℝ (Ideal.span (Set.range g)) ≃ OptI g t` sending
`v ↦ diracTruncMoment v t` when `zeroLocus ℝ (Ideal.span (Set.range g))` is nonempty,
`systemHalfDegree g ≤ t`, and `1 ≤ t ∨ n = 0`. -/
noncomputable def zeroLocus_equiv_optI {n m t : ℕ} {g : Fin m → MvPolynomial (Fin n) ℝ}
    (hne : (zeroLocus ℝ (Ideal.span (Set.range g))).Nonempty)
    (ht : systemHalfDegree g ≤ t) (ht1 : 1 ≤ t ∨ n = 0) :
    zeroLocus ℝ (Ideal.span (Set.range g)) ≃ OptI g t :=
  Equiv.ofBijective
    (fun v ↦ ⟨diracTruncMoment v.1 t, diracTruncMoment_mem_OptI v.2 ht⟩)
    ⟨fun v₁ v₂ h ↦ by
      apply Subtype.ext
      have hv : diracTruncMoment v₁.1 t = diracTruncMoment v₂.1 t := congrArg Subtype.val h
      have hmat : pointEvalMatrix t v₁.1 = pointEvalMatrix t v₂.1 := by
        rw [← truncMomentMatrix_diracTruncMoment, ← truncMomentMatrix_diracTruncMoment, hv]
      refine pointEvalMatrix_injective ?_ hmat
      rcases ht1 with h1 | rfl
      · exact Or.inl h1
      · exact Or.inr inferInstance,
    fun ⟨y, hy⟩ ↦ by
      obtain ⟨v, hv, rfl⟩ := exists_eq_diracTruncMoment_of_mem_OptI hne ht hy
      exact ⟨⟨v, hv⟩, rfl⟩⟩

/-- Application formula for `zeroLocus_equiv_optI`. -/
@[simp] theorem zeroLocus_equiv_optI_apply {n m t : ℕ}
    {g : Fin m → MvPolynomial (Fin n) ℝ}
    (hne : (zeroLocus ℝ (Ideal.span (Set.range g))).Nonempty)
    (ht : systemHalfDegree g ≤ t) (ht1 : 1 ≤ t ∨ n = 0)
    (v : zeroLocus ℝ (Ideal.span (Set.range g))) :
    (zeroLocus_equiv_optI hne ht ht1 v).1 = diracTruncMoment v.1 t := rfl

/-- Any nonzero ideal `Ideal.span (Set.range g) ≠ ⊥` with a nonempty real zero locus has
`1 ≤ systemHalfDegree g`. -/
theorem one_le_systemHalfDegree_of_ne_bot {n m : ℕ}
    {g : Fin m → MvPolynomial (Fin n) ℝ}
    (hne : (zeroLocus ℝ (Ideal.span (Set.range g))).Nonempty)
    (hI : Ideal.span (Set.range g) ≠ ⊥) :
    1 ≤ systemHalfDegree g := by
  obtain ⟨v, hv⟩ := hne
  have hex : ∃ j : Fin m, g j ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hI
    rw [Ideal.span_eq_bot]
    rintro p ⟨j, rfl⟩
    exact hall j
  obtain ⟨j, hgj⟩ := hex
  have hdeg_pos : 1 ≤ (g j).totalDegree := by
    by_contra h0
    have htd : (g j).totalDegree = 0 := by omega
    have hconst : g j = C ((g j).coeff 0) :=
      MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp htd
    have hev : eval v (g j) = 0 := mem_zeroLocus_span_range_iff.mp hv j
    rw [hconst, eval_C] at hev
    rw [hev, map_zero] at hconst
    exact hgj hconst
  have hph : 1 ≤ polyHalfDegree (g j) := by
    rw [polyHalfDegree_def]
    omega
  exact hph.trans (polyHalfDegree_le_systemHalfDegree g j)

/-- In positive ambient dimension `0 < n`, any polynomial system whose real zero locus is finite
generates a nonzero ideal `Ideal.span (Set.range g) ≠ ⊥`. -/
theorem ne_bot_of_finite_zeroLocus {n m : ℕ} (hn : 0 < n)
    {g : Fin m → MvPolynomial (Fin n) ℝ}
    (hfin : (zeroLocus ℝ (Ideal.span (Set.range g))).Finite) :
    Ideal.span (Set.range g) ≠ ⊥ := by
  intro hbot
  have huniv : zeroLocus ℝ (Ideal.span (Set.range g)) = Set.univ := by
    rw [hbot]
    ext x
    simp
  rw [huniv] at hfin
  have hinj : Function.Injective (fun k : ℕ ↦ (fun _ : Fin n ↦ (k : ℝ))) := by
    intro a b hab
    have h0 := congrFun hab ⟨0, hn⟩
    exact Nat.cast_injective h0
  exact Set.infinite_univ.not_finite (Set.Finite.of_finite_image (hfin.subset (Set.subset_univ _))
    (hinj.injOn))

/-- Bijection `zeroLocus ℝ (Ideal.span (Set.range g)) ≃ OptI g t` for any nonzero ideal
`Ideal.span (Set.range g) ≠ ⊥` with nonempty real zero locus and `systemHalfDegree g ≤ t`. -/
noncomputable def zeroLocus_equiv_optI_of_ne_bot {n m t : ℕ}
    {g : Fin m → MvPolynomial (Fin n) ℝ}
    (hne : (zeroLocus ℝ (Ideal.span (Set.range g))).Nonempty)
    (hI : Ideal.span (Set.range g) ≠ ⊥)
    (ht : systemHalfDegree g ≤ t) :
    zeroLocus ℝ (Ideal.span (Set.range g)) ≃ OptI g t :=
  zeroLocus_equiv_optI hne ht (Or.inl ((one_le_systemHalfDegree_of_ne_bot hne hI).trans ht))

@[simp] theorem zeroLocus_equiv_optI_of_ne_bot_apply {n m t : ℕ}
    {g : Fin m → MvPolynomial (Fin n) ℝ}
    (hne : (zeroLocus ℝ (Ideal.span (Set.range g))).Nonempty)
    (hI : Ideal.span (Set.range g) ≠ ⊥)
    (ht : systemHalfDegree g ≤ t)
    (v : zeroLocus ℝ (Ideal.span (Set.range g))) :
    (zeroLocus_equiv_optI_of_ne_bot hne hI ht v).1 = diracTruncMoment v.1 t := rfl

/-- Bijection `zeroLocus ℝ (Ideal.span (Set.range g)) ≃ OptI g t` for any polynomial system with
nonempty finite real zero locus and `systemHalfDegree g ≤ t`. -/
noncomputable def zeroLocus_equiv_optI_of_finite {n m t : ℕ}
    {g : Fin m → MvPolynomial (Fin n) ℝ}
    (hne : (zeroLocus ℝ (Ideal.span (Set.range g))).Nonempty)
    (hfin : (zeroLocus ℝ (Ideal.span (Set.range g))).Finite)
    (ht : systemHalfDegree g ≤ t) :
    zeroLocus ℝ (Ideal.span (Set.range g)) ≃ OptI g t :=
  zeroLocus_equiv_optI hne ht <| by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact Or.inr rfl
    · exact Or.inl ((one_le_systemHalfDegree_of_ne_bot hne
        (ne_bot_of_finite_zeroLocus hn hfin)).trans ht)

@[simp] theorem zeroLocus_equiv_optI_of_finite_apply {n m t : ℕ}
    {g : Fin m → MvPolynomial (Fin n) ℝ}
    (hne : (zeroLocus ℝ (Ideal.span (Set.range g))).Nonempty)
    (hfin : (zeroLocus ℝ (Ideal.span (Set.range g))).Finite)
    (ht : systemHalfDegree g ≤ t)
    (v : zeroLocus ℝ (Ideal.span (Set.range g))) :
    (zeroLocus_equiv_optI_of_finite hne hfin ht v).1 = diracTruncMoment v.1 t := rfl

/-- When `g` has a unique real root `ξ` and `systemHalfDegree g ≤ t`, `OptI g t` is the singleton
`{diracTruncMoment ξ t}`, and `ξ` is recovered from the first row/column of
`truncMomentMatrix yHat` for the unique `yHat ∈ OptI g t`. -/
theorem unique_optI_of_unique_zeroLocus {n m t : ℕ}
    {g : Fin m → MvPolynomial (Fin n) ℝ} {ξ : Fin n → ℝ}
    (huniq : zeroLocus ℝ (Ideal.span (Set.range g)) = {ξ})
    (ht : systemHalfDegree g ≤ t) :
    OptI g t = {diracTruncMoment ξ t} ∧
      ∀ yHat ∈ OptI g t, ∀ i : Fin n,
        ξ i = truncMomentMatrix yHat ⟨0, by simp⟩ ⟨Finsupp.single i 1, by
          have hfin : (zeroLocus ℝ (Ideal.span (Set.range g))).Finite := by
            rw [huniq]; exact Set.finite_singleton ξ
          have ht1 : 1 ≤ t :=
            (one_le_systemHalfDegree_of_ne_bot ⟨ξ, by rw [huniq]; rfl⟩
              (ne_bot_of_finite_zeroLocus i.pos hfin)).trans ht
          simp [ht1]⟩ := by
  have hξ : ξ ∈ zeroLocus ℝ (Ideal.span (Set.range g)) := by rw [huniq]; rfl
  have hne : (zeroLocus ℝ (Ideal.span (Set.range g))).Nonempty := ⟨ξ, hξ⟩
  have hopt_eq : OptI g t = {diracTruncMoment ξ t} := by
    ext y
    refine ⟨fun hy ↦ ?_, fun hy ↦ ?_⟩
    · obtain ⟨v, hv, rfl⟩ := exists_eq_diracTruncMoment_of_mem_OptI hne ht hy
      have hvξ : v = ξ := by simpa [huniq] using hv
      subst hvξ
      rfl
    · rw [Set.mem_singleton_iff] at hy
      subst hy
      exact diracTruncMoment_mem_OptI hξ ht
  refine ⟨hopt_eq, fun yHat hyHat i ↦ ?_⟩
  rw [hopt_eq, Set.mem_singleton_iff] at hyHat
  subst hyHat
  simp only [truncMomentMatrix_apply, diracTruncMoment_apply, zero_add]
  change ξ i = eval ξ (X i)
  exact (eval_X i).symm

end ConverseAndBijection

/-! ### Nontrivial `Fin 2` witnesses -/

section Witnesses

private lemma totalDegree_X_sub_C_le_one (i : Fin 2) (c : ℝ) :
    (X i - C c : MvPolynomial (Fin 2) ℝ).totalDegree ≤ 1 := by
  rw [sub_eq_add_neg, ← map_neg C]
  exact (MvPolynomial.totalDegree_add (X i) (C (-c))).trans
    (by rw [totalDegree_X, totalDegree_C]; norm_num)

private lemma fin2TestSystem_halfDegree_le_one :
    systemHalfDegree (![X 0 - C 1, X 1 - C 2] : Fin 2 → MvPolynomial (Fin 2) ℝ) ≤ 1 := by
  refine Finset.sup_le fun j _ ↦ ?_
  rw [polyHalfDegree_le_iff]
  fin_cases j
  · exact (totalDegree_X_sub_C_le_one 0 1).trans (by norm_num)
  · exact (totalDegree_X_sub_C_le_one 1 2).trans (by norm_num)

private lemma fin2TestSystem_zeroLocus :
    zeroLocus ℝ (Ideal.span (Set.range
      (![X 0 - C 1, X 1 - C 2] : Fin 2 → MvPolynomial (Fin 2) ℝ))) = {![1, 2]} := by
  ext v
  rw [mem_zeroLocus_span_range_iff, Set.mem_singleton_iff]
  constructor
  · intro hv
    have h0 := hv 0
    have h1 := hv 1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      map_sub, eval_X, eval_C, sub_eq_zero] at h0 h1
    ext i
    fin_cases i <;> simp [h0, h1]
  · rintro rfl j
    fin_cases j <;> simp

/-- Positive non-vacuity witness on `Fin 2`: for the system `{X₀ - 1 = 0, X₁ - 2 = 0}`,
`diracTruncMoment ![1, 2] 1 ∈ KTReal g 1`, `OptI g 1` is the singleton
`{diracTruncMoment ![1, 2] 1}`, `zeroLocus_equiv_optI` maps the unique root `![1, 2]` to
`diracTruncMoment ![1, 2] 1`, and the coordinates `1` and `2` are recovered from the first row of
`truncMomentMatrix`. -/
theorem fin2_example_unique_optI :
    let g : Fin 2 → MvPolynomial (Fin 2) ℝ := ![X 0 - C 1, X 1 - C 2]
    let ξ : Fin 2 → ℝ := ![1, 2]
    systemHalfDegree g ≤ 1 ∧
      zeroLocus ℝ (Ideal.span (Set.range g)) = {ξ} ∧
      diracTruncMoment ξ 1 ∈ KTReal g 1 ∧
      OptI g 1 = {diracTruncMoment ξ 1} ∧
      (∀ (hne : (zeroLocus ℝ (Ideal.span (Set.range g))).Nonempty)
         (ht : systemHalfDegree g ≤ 1)
         (hξ : ξ ∈ zeroLocus ℝ (Ideal.span (Set.range g))),
         (zeroLocus_equiv_optI hne ht (Or.inl le_rfl) ⟨ξ, hξ⟩).1 = diracTruncMoment ξ 1) ∧
      truncMomentMatrix (diracTruncMoment ξ 1) ⟨0, by simp⟩ ⟨Finsupp.single 0 1, by simp⟩ = 1 ∧
      truncMomentMatrix (diracTruncMoment ξ 1) ⟨0, by simp⟩ ⟨Finsupp.single 1 1, by simp⟩ = 2 := by
  intro g ξ
  have hmem : ξ ∈ zeroLocus ℝ (Ideal.span (Set.range g)) := by
    rw [fin2TestSystem_zeroLocus]; rfl
  obtain ⟨hopt, hrec⟩ :=
    unique_optI_of_unique_zeroLocus fin2TestSystem_zeroLocus fin2TestSystem_halfDegree_le_one
  refine ⟨fin2TestSystem_halfDegree_le_one, fin2TestSystem_zeroLocus,
    diracTruncMoment_mem_KTReal hmem fin2TestSystem_halfDegree_le_one, hopt,
    fun hne ht hξ ↦ rfl, ?_, ?_⟩
  · simpa using (hrec (diracTruncMoment ξ 1) (by rw [hopt]; rfl) 0).symm
  · simpa using (hrec (diracTruncMoment ξ 1) (by rw [hopt]; rfl) 1).symm

/-- Negative non-tautology witness on `Fin 2`: `diracTruncMoment ![0, 0] 1` is not feasible in
`KTReal (![X 0 - C 1, X 1 - C 2]) 1`. -/
theorem fin2_example_nonroot_not_mem_KTReal :
    let g : Fin 2 → MvPolynomial (Fin 2) ℝ := ![X 0 - C 1, X 1 - C 2]
    diracTruncMoment (![0, 0] : Fin 2 → ℝ) 1 ∉ KTReal g 1 := by
  intro g hmem
  have hloc := hmem.2.2 0
  have hd0 : polyHalfDegree (g 0) ≤ 1 :=
    (polyHalfDegree_le_systemHalfDegree g 0).trans fin2TestSystem_halfDegree_le_one
  let β₀ : BoundedDegreeIndex (Fin 2) (1 - polyHalfDegree (g 0)) := ⟨0, by simp⟩
  have h00 := congrFun (congrFun hloc β₀) β₀
  rw [truncLocalizingMatrix_entry, Matrix.zero_apply, add_zero, monomial_zero', map_one,
    mul_one] at h00
  have hdeg : (g 0).totalDegree ≤ 2 * 1 :=
    (totalDegree_le_two_mul_polyHalfDegree _).trans (Nat.mul_le_mul_left 2 hd0)
  rw [truncatedRieszMap_diracTruncMoment (![0, 0] : Fin 2 → ℝ) hdeg] at h00
  simp [g] at h00

end Witnesses

end Papers.arxiv_2405_16407
