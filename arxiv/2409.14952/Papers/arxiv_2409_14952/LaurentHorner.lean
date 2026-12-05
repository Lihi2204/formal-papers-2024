module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jared L. Aurentz, Behnam Hashemi, "The
   Laurent-Horner method for validated evaluation of Chebyshev expansions", arXiv:2409.14952,
   https://arxiv.org/abs/2409.14952, DOI: https://doi.org/10.1016/j.aml.2019.106113. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.IntervalArithmetic.ComplexInterval
public import PaperLib.NumericalAnalysis.IntervalArithmetic.Horner
public import PaperLib.NumericalAnalysis.IntervalArithmetic.RealInterval
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2409_14952.JoukowskyChebyshev

/-!
# The Laurent–Horner Method for Validated Evaluation of Chebyshev Expansions

Formalization of the two-step Laurent–Horner enclosure algorithm, linear complexity and
zero-amplification radius bounds, evaluation quality metrics, comparison against companion-matrix
and eigenvalue-based Clenshaw methods, and kernel-verified fixed-point enclosures from Sections 2
and 3 of Jared L. Aurentz and Behnam Hashemi, *The Laurent-Horner method for validated evaluation
of Chebyshev expansions* (`AML_AML-D-19-01680.tex`,
`arXiv:2409.14952`):

1. **Inverse Joukowski interval enclosures**: `invJoukowskiRect`, `invJoukowskiRect?`,
   `invJoukowskiDisc`, and `invJoukowskiDisc?` mapping real evaluation intervals `X` overlapping
   `[-1, 1]` to complex rectangular and midpoint-radius disc enclosures of
   `joukowskiUpperRoot x`, together with the unit-disc midpoint bound
   `‖(invJoukowskiDisc X hlo hhi).mid‖ ≤ 1`.
2. **Two-step Laurent–Horner evaluation and inclusion soundness**: `laurentHornerRect`,
   `laurentHornerRect?`, `laurentHornerDisc`, and `laurentHornerDisc?` converting real Chebyshev
   coefficient intervals `C` and real argument intervals `X` into complex Horner enclosures of
   `∑ c_k z_+^k` and projecting the real part, enclosing `chebyshevSeries`,
   `chebyshevExpansionPoly`, `clenshawEval`, and `∑ c_k cos (k * arccos x)` everywhere on
   `[-1, 1]` including the boundary endpoints `x = ±1`.
3. **Linear complexity, zero-amplification radius bounds, and metrics**: operation count
   `laurentHornerOpCount n = 2 * n + 3 = O(n)`, exact zero-amplification radius
   `(laurentHornerDisc n C X ...).rad = ∑ k, (C k).rad` whenever `X.rad = 0` (in particular at
   every point `x ∈ [-1, 1]`), general midpoint-radius growth bound, `correctDigits` and
   `meanCorrectDigits`, and the degree-`9150` perturbation bound with `rc = 2e-15`.
4. **Comparison with Clenshaw matrix iteration and eigenvalue Clenshaw**: formal real-interval
   companion-matrix Clenshaw evaluator `clenshawMatrixIntervalEval`, exact radius propagation
   governed by `|M| = Matrix.entryAbs (clenshawCompanion x)`, exponential radius blowup
   proportional to `(|x| + √(x ^ 2 + 1)) ^ (n - 1)` for `x ≠ 0` contrasted with linear
   Laurent–Horner radius growth, and avoidance of the eigenvector singularity and `κ₂(V)` blowup
   at `x → ±1`.
5. **Computable kernel-verified enclosures**: `invJoukowskiScaled?` and `laurentHornerScaled?`
   over `ScaledInterval` and `ScaledComplexRect`, with `by decide` certificates on degree-3
   Chebyshev expansions at interior and boundary intervals.

## Main declarations

* Inverse Joukowski enclosures: `Polynomial.Chebyshev.invJoukowskiRect`,
  `Polynomial.Chebyshev.invJoukowskiRect_def`, `Polynomial.Chebyshev.invJoukowskiRect_re`,
  `Polynomial.Chebyshev.invJoukowskiRect_im`, `Polynomial.Chebyshev.mem_invJoukowskiRect`,
  `Polynomial.Chebyshev.mem_conj_invJoukowskiRect`,
  `Polynomial.Chebyshev.rad_invJoukowskiRect_of_rad_zero`,
  `Polynomial.Chebyshev.invJoukowskiRect?`,
  `Polynomial.Chebyshev.invJoukowskiRect?_isSome_iff`,
  `Polynomial.Chebyshev.invJoukowskiRect?_eq_some_of_subset`,
  `Polynomial.Chebyshev.mem_invJoukowskiRect?`,
  `Polynomial.Chebyshev.exists_invJoukowskiRect?_of_mem`,
  `Polynomial.Chebyshev.invJoukowskiDisc`, `Polynomial.Chebyshev.invJoukowskiDisc_def`,
  `Polynomial.Chebyshev.invJoukowskiDisc_mid`, `Polynomial.Chebyshev.invJoukowskiDisc_rad`,
  `Polynomial.Chebyshev.mem_invJoukowskiDisc`,
  `Polynomial.Chebyshev.rad_invJoukowskiDisc_of_rad_zero`,
  `Polynomial.Chebyshev.mid_invJoukowskiDisc_of_rad_zero`,
  `Polynomial.Chebyshev.norm_invJoukowskiDisc_mid_le_one`,
  `Polynomial.Chebyshev.invJoukowskiDisc?`,
  `Polynomial.Chebyshev.invJoukowskiDisc?_isSome_iff`,
  `Polynomial.Chebyshev.invJoukowskiDisc?_eq_some_of_subset`,
  `Polynomial.Chebyshev.mem_invJoukowskiDisc?`.
* Two-step Laurent–Horner evaluators and soundness:
  `Polynomial.Chebyshev.laurentHornerRect`, `Polynomial.Chebyshev.laurentHornerRect_def`,
  `Polynomial.Chebyshev.laurentHornerRect_zero`, `Polynomial.Chebyshev.mem_laurentHornerRect`,
  `Polynomial.Chebyshev.mem_laurentHornerRect_clenshaw`,
  `Polynomial.Chebyshev.laurentHornerRect?`, `Polynomial.Chebyshev.laurentHornerRect?_isSome_iff`,
  `Polynomial.Chebyshev.laurentHornerRect?_eq_some_of_subset`,
  `Polynomial.Chebyshev.mem_laurentHornerRect?`,
  `Polynomial.Chebyshev.exists_laurentHornerRect?_of_mem`,
  `Polynomial.Chebyshev.laurentHornerDisc`, `Polynomial.Chebyshev.laurentHornerDisc_def`,
  `Polynomial.Chebyshev.laurentHornerDisc_zero`, `Polynomial.Chebyshev.mem_laurentHornerDisc`,
  `Polynomial.Chebyshev.mem_laurentHornerDisc_clenshaw`,
  `Polynomial.Chebyshev.laurentHornerDisc?`,
  `Polynomial.Chebyshev.laurentHornerDisc?_isSome_iff`,
  `Polynomial.Chebyshev.laurentHornerDisc?_eq_some_of_subset`,
  `Polynomial.Chebyshev.mem_laurentHornerDisc?`.
* Complexity, radius bounds, and correct-digit metrics:
  `Polynomial.Chebyshev.laurentHornerOpCount`, `Polynomial.Chebyshev.laurentHornerOpCount_def`,
  `Polynomial.Chebyshev.laurentHornerOpCount_zero`, `Polynomial.Chebyshev.laurentHornerOpCount_eq`,
  `Polynomial.Chebyshev.laurentHornerOpCount_isBigO`,
  `Polynomial.Chebyshev.rad_laurentHornerDisc_of_rad_zero`,
  `Polynomial.Chebyshev.rad_laurentHornerDisc_singleton`,
  `Polynomial.Chebyshev.rad_laurentHornerDisc_singleton_le`,
  `Polynomial.Chebyshev.rad_laurentHornerDisc_le`,
  `Polynomial.Chebyshev.correctDigits`, `Polynomial.Chebyshev.correctDigits_def`,
  `Polynomial.Chebyshev.correctDigits_ge_of_rad_le`,
  `Polynomial.Chebyshev.meanCorrectDigits`, `Polynomial.Chebyshev.meanCorrectDigits_def`,
  `Polynomial.Chebyshev.meanCorrectDigits_ge_of_rad_le`,
  `Polynomial.Chebyshev.meanCorrectDigits_laurentHornerDisc_singleton_ge`,
  `Polynomial.Chebyshev.laurentHornerDisc_deg_9150_bound`.
* Comparison with companion-matrix and eigenvalue Clenshaw methods:
  `Polynomial.Chebyshev.clenshawMatrixIntervalState`,
  `Polynomial.Chebyshev.clenshawMatrixIntervalState_def`,
  `Polynomial.Chebyshev.clenshawMatrixIntervalState_of_gt`,
  `Polynomial.Chebyshev.clenshawMatrixIntervalState_le`,
  `Polynomial.Chebyshev.clenshawMatrixIntervalEval`,
  `Polynomial.Chebyshev.clenshawMatrixIntervalEval_def`,
  `Polynomial.Chebyshev.mem_clenshawMatrixIntervalState`,
  `Polynomial.Chebyshev.mem_clenshawMatrixIntervalEval`,
  `Polynomial.Chebyshev.rad_clenshawMatrixIntervalState_singleton`,
  `Polynomial.Chebyshev.rad_clenshawMatrixIntervalEval_singleton_ge`,
  `Polynomial.Chebyshev.entryAbs_clenshawCompanion_pow_exponential_lower`,
  `Polynomial.Chebyshev.laurentHornerDisc_rad_lt_clenshawMatrixIntervalEval_eventually`,
  `Polynomial.Chebyshev.laurentHorner_avoids_eigenvector_singularity`.
* Computable fixed-point enclosures and kernel certificates:
  `Polynomial.Chebyshev.invJoukowskiScaled?`, `Polynomial.Chebyshev.invJoukowskiScaled?_def`,
  `Polynomial.Chebyshev.laurentHornerScaled?`, `Polynomial.Chebyshev.laurentHornerScaled?_def`,
  `Polynomial.Chebyshev.mem_invJoukowskiScaled?`,
  `Polynomial.Chebyshev.mem_laurentHornerScaled?`,
  `Polynomial.Chebyshev.deg3ScaledCoeffs`,
  `Polynomial.Chebyshev.laurentHornerScaled_half_cert`,
  `Polynomial.Chebyshev.laurentHornerScaled_one_cert`,
  `Polynomial.Chebyshev.laurentHornerScaled_neg_one_cert`,
  `Polynomial.Chebyshev.laurentHornerScaled_boundary_box_cert`.

## Source correspondence

* `AML_AML-D-19-01680.tex` (`arXiv:2409.14952`):
  - Abstract and Section 1 (`lines 38, 61`): `Polynomial.Chebyshev.laurentHornerOpCount`,
    `Polynomial.Chebyshev.laurentHornerOpCount_eq`,
    `Polynomial.Chebyshev.laurentHornerOpCount_isBigO`.
  - Section 1 (`lines 110, 136–149`) & Section 2 (`line 184`):
    `Polynomial.Chebyshev.clenshawMatrixIntervalState`,
    `Polynomial.Chebyshev.clenshawMatrixIntervalEval`,
    `Polynomial.Chebyshev.mem_clenshawMatrixIntervalEval`,
    `Polynomial.Chebyshev.rad_clenshawMatrixIntervalState_singleton`,
    `Polynomial.Chebyshev.entryAbs_clenshawCompanion_pow_exponential_lower`,
    `Polynomial.Chebyshev.laurentHornerDisc_rad_lt_clenshawMatrixIntervalEval_eventually`,
    `Polynomial.Chebyshev.laurentHorner_avoids_eigenvector_singularity`.
  - Section 2 (`lines 173–184`, Eq. (6)):
    `Polynomial.Chebyshev.invJoukowskiRect`, `Polynomial.Chebyshev.invJoukowskiRect?`,
    `Polynomial.Chebyshev.invJoukowskiDisc`, `Polynomial.Chebyshev.invJoukowskiDisc?`,
    `Polynomial.Chebyshev.laurentHornerRect`, `Polynomial.Chebyshev.laurentHornerRect?`,
    `Polynomial.Chebyshev.laurentHornerDisc`, `Polynomial.Chebyshev.laurentHornerDisc?`,
    `Polynomial.Chebyshev.mem_laurentHornerRect`, `Polynomial.Chebyshev.mem_laurentHornerDisc`,
    `Polynomial.Chebyshev.rad_laurentHornerDisc_singleton`,
    `Polynomial.Chebyshev.rad_laurentHornerDisc_le`.
  - Section 3 (`lines 188, 218, 234–238`):
    `Polynomial.Chebyshev.correctDigits`, `Polynomial.Chebyshev.meanCorrectDigits`,
    `Polynomial.Chebyshev.meanCorrectDigits_laurentHornerDisc_singleton_ge`,
    `Polynomial.Chebyshev.laurentHornerDisc_deg_9150_bound`,
    `Polynomial.Chebyshev.laurentHornerScaled?`,
    `Polynomial.Chebyshev.mem_laurentHornerScaled?`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2409_14952

open NumericalAnalysis Polynomial.Chebyshev
open scoped Matrix

/-! ### Section 1: Inverse Joukowski Interval Enclosures -/

noncomputable section RealAndComplex

private lemma sq_le_one_of_Icc {x : ℝ} (hlo : -1 ≤ x) (hhi : x ≤ 1) : x ^ 2 ≤ 1 := by
  nlinarith

private lemma one_sub_sq_lo_nonneg {X : RealInterval} (hlo : -1 ≤ X.lo) (hhi : X.hi ≤ 1) :
    0 ≤ ((RealInterval.singleton 1).sub X.sq).lo := by
  rw [RealInterval.sub_lo, RealInterval.singleton_lo, RealInterval.sq_hi]
  exact sub_nonneg.mpr (max_le (sq_le_one_of_Icc hlo (le_trans X.le hhi))
    (sq_le_one_of_Icc (le_trans hlo X.le) hhi))

/-- Complex rectangular enclosure of the upper inverse Joukowski root
`x + i * √(1 - x ^ 2)` for a real interval `X ⊆ [-1, 1]`. -/
def invJoukowskiRect (X : RealInterval) (hlo : -1 ≤ X.lo) (hhi : X.hi ≤ 1) :
    ComplexRectInterval :=
  ⟨X, ((RealInterval.singleton 1).sub X.sq).sqrtOfNonneg (by
    rw [RealInterval.sub_lo, RealInterval.singleton_lo, RealInterval.sq_hi]
    have h1 : X.lo ^ 2 ≤ 1 := by nlinarith [X.le]
    have h2 : X.hi ^ 2 ≤ 1 := by nlinarith [X.le]
    exact sub_nonneg.mpr (max_le h1 h2))⟩

/-- Definitional formula for `invJoukowskiRect`. -/
theorem invJoukowskiRect_def (X : RealInterval) (hlo : -1 ≤ X.lo) (hhi : X.hi ≤ 1) :
    invJoukowskiRect X hlo hhi =
      ⟨X, ((RealInterval.singleton 1).sub X.sq).sqrtOfNonneg
        (by
          rw [RealInterval.sub_lo, RealInterval.singleton_lo, RealInterval.sq_hi]
          have h1 : X.lo ^ 2 ≤ 1 := by nlinarith [X.le]
          have h2 : X.hi ^ 2 ≤ 1 := by nlinarith [X.le]
          exact sub_nonneg.mpr (max_le h1 h2))⟩ :=
  rfl

/-- Real-part interval of `invJoukowskiRect X hlo hhi`. -/
@[simp]
lemma invJoukowskiRect_re (X : RealInterval) (hlo : -1 ≤ X.lo) (hhi : X.hi ≤ 1) :
    (invJoukowskiRect X hlo hhi).re = X :=
  rfl

/-- Imaginary-part interval of `invJoukowskiRect X hlo hhi`. -/
@[simp]
lemma invJoukowskiRect_im (X : RealInterval) (hlo : -1 ≤ X.lo) (hhi : X.hi ≤ 1) :
    (invJoukowskiRect X hlo hhi).im =
      ((RealInterval.singleton 1).sub X.sq).sqrtOfNonneg (by
        rw [RealInterval.sub_lo, RealInterval.singleton_lo, RealInterval.sq_hi]
        have h1 : X.lo ^ 2 ≤ 1 := by nlinarith [X.le]
        have h2 : X.hi ^ 2 ≤ 1 := by nlinarith [X.le]
        exact sub_nonneg.mpr (max_le h1 h2)) :=
  rfl

/-- Inclusion soundness of `invJoukowskiRect`: for any `x ∈ X` with `X ⊆ [-1, 1]`, the rectangular
enclosure contains `joukowskiUpperRoot x`. -/
theorem mem_invJoukowskiRect {X : RealInterval} (hlo : -1 ≤ X.lo) (hhi : X.hi ≤ 1) {x : ℝ}
    (hx : X.mem x) : (invJoukowskiRect X hlo hhi).mem (joukowskiUpperRoot x) := by
  rw [ComplexRectInterval.mem_def, invJoukowskiRect_re, invJoukowskiRect_im,
    joukowskiUpperRoot_re, joukowskiUpperRoot_im]
  refine ⟨hx, RealInterval.mem_sqrtOfNonneg _ ?_⟩
  exact RealInterval.mem_sub ((RealInterval.mem_singleton 1 1).mpr rfl) (RealInterval.mem_sq hx)

/-- Conjugating `invJoukowskiRect X hlo hhi` encloses the lower inverse Joukowski branch
`joukowskiLowerRoot x`. -/
theorem mem_conj_invJoukowskiRect {X : RealInterval} (hlo : -1 ≤ X.lo) (hhi : X.hi ≤ 1) {x : ℝ}
    (hx : X.mem x) : (invJoukowskiRect X hlo hhi).conj.mem (joukowskiLowerRoot x) := by
  rw [← star_joukowskiUpperRoot]
  exact ComplexRectInterval.mem_conj (mem_invJoukowskiRect hlo hhi hx)

/-- For any degenerate interval `X ⊆ [-1, 1]` with `X.rad = 0`, `invJoukowskiRect X hlo hhi` has
zero real and imaginary radii. -/
theorem rad_invJoukowskiRect_of_rad_zero {X : RealInterval} (hlo : -1 ≤ X.lo) (hhi : X.hi ≤ 1)
    (hrad : X.rad = 0) :
    (invJoukowskiRect X hlo hhi).re.rad = 0 ∧ (invJoukowskiRect X hlo hhi).im.rad = 0 := by
  have hEq : X.hi = X.lo := by
    rw [RealInterval.rad_def] at hrad
    linarith
  refine ⟨by rw [invJoukowskiRect_re, hrad], ?_⟩
  rw [invJoukowskiRect_im, RealInterval.rad_def, RealInterval.sqrtOfNonneg_lo,
    RealInterval.sqrtOfNonneg_hi, RealInterval.sub_lo, RealInterval.sub_hi,
    RealInterval.singleton_lo, RealInterval.singleton_hi, RealInterval.sq_lo, RealInterval.sq_hi,
    hEq]
  split_ifs with h0
  · have h0' : X.lo = 0 := le_antisymm h0.1 h0.2
    simp [h0']
  · simp

/-- Partial complex rectangular inverse Joukowski enclosure on arbitrary `X : RealInterval`,
obtained by intersecting `X` with `[-1, 1]`. -/
def invJoukowskiRect? (X : RealInterval) : Option ComplexRectInterval :=
  (X.intersect? RealInterval.unitInterval).bind fun X' ↦
    (((RealInterval.singleton 1).sub X'.sq).sqrt?).map fun imBox ↦ ⟨X', imBox⟩

/-- Definitional formula for `invJoukowskiRect?`. -/
theorem invJoukowskiRect?_def (X : RealInterval) :
    invJoukowskiRect? X =
      (X.intersect? RealInterval.unitInterval).bind fun X' ↦
        (((RealInterval.singleton 1).sub X'.sq).sqrt?).map fun imBox ↦ ⟨X', imBox⟩ :=
  rfl

/-- `invJoukowskiRect? X` is defined if and only if `X` intersects `[-1, 1]`. -/
theorem invJoukowskiRect?_isSome_iff (X : RealInterval) :
    (invJoukowskiRect? X).isSome ↔ ∃ x ∈ Set.Icc (-1 : ℝ) 1, X.mem x := by
  rw [invJoukowskiRect?_def]
  constructor
  · intro h
    cases hInt : X.intersect? RealInterval.unitInterval with
    | none => simp [hInt] at h
    | some X' =>
      obtain ⟨x, hx'⟩ := X'.nonempty
      have hm := (RealInterval.mem_intersect?_iff hInt x).mp hx'
      exact ⟨x, (RealInterval.mem_unitInterval_iff x).mp hm.2, hm.1⟩
  · rintro ⟨x, hx_icc, hxX⟩
    obtain ⟨X', hInt, _⟩ :=
      RealInterval.exists_intersect?_of_mem hxX ((RealInterval.mem_unitInterval_iff x).mpr hx_icc)
    have hX'_lo : -1 ≤ X'.lo :=
      ((RealInterval.mem_unitInterval_iff X'.lo).mp
        ((RealInterval.mem_intersect?_iff hInt X'.lo).mp X'.mem_lo).2).1
    have hX'_hi : X'.hi ≤ 1 :=
      ((RealInterval.mem_unitInterval_iff X'.hi).mp
        ((RealInterval.mem_intersect?_iff hInt X'.hi).mp X'.mem_hi).2).2
    have hsqrt : (((RealInterval.singleton 1).sub X'.sq).sqrt?).isSome :=
      (RealInterval.sqrt?_isSome_iff _).mpr (one_sub_sq_lo_nonneg hX'_lo hX'_hi)
    rw [hInt, Option.bind_some, Option.isSome_map]
    exact hsqrt

/-- When `X ⊆ [-1, 1]`, `invJoukowskiRect? X` agrees with `some (invJoukowskiRect X hlo hhi)`. -/
theorem invJoukowskiRect?_eq_some_of_subset {X : RealInterval} (hlo : -1 ≤ X.lo) (hhi : X.hi ≤ 1) :
    invJoukowskiRect? X = some (invJoukowskiRect X hlo hhi) := by
  have hInt : X.intersect? RealInterval.unitInterval = some X := by
    rw [RealInterval.intersect?_eq_some_iff, RealInterval.unitInterval_lo,
      RealInterval.unitInterval_hi]
    exact ⟨by simp [max_eq_left hlo, min_eq_left hhi, X.le],
      (max_eq_left hlo).symm, (min_eq_left hhi).symm⟩
  have hnonneg : 0 ≤ ((RealInterval.singleton 1).sub X.sq).lo := one_sub_sq_lo_nonneg hlo hhi
  obtain ⟨imBox, him⟩ := Option.isSome_iff_exists.mp
    ((RealInterval.sqrt?_isSome_iff _).mpr hnonneg)
  obtain ⟨_, him_lo, him_hi⟩ := (RealInterval.sqrt?_eq_some_iff _ _).mp him
  rw [invJoukowskiRect?_def, hInt, Option.bind_some, him, Option.map_some]
  congr 1
  rw [invJoukowskiRect_def]
  ext <;> simp [him_lo, him_hi]

/-- Inclusion soundness of `invJoukowskiRect?` for every `x ∈ X ∩ [-1, 1]`. -/
theorem mem_invJoukowskiRect? {X : RealInterval} {Z : ComplexRectInterval}
    (hZ : invJoukowskiRect? X = some Z) {x : ℝ} (hxX : X.mem x)
    (hx_icc : x ∈ Set.Icc (-1 : ℝ) 1) : Z.mem (joukowskiUpperRoot x) := by
  rw [invJoukowskiRect?_def] at hZ
  cases hInt : X.intersect? RealInterval.unitInterval with
  | none => simp [hInt] at hZ
  | some X' =>
    rw [hInt, Option.bind_some] at hZ
    cases hSqrt : ((RealInterval.singleton 1).sub X'.sq).sqrt? with
    | none => simp [hSqrt] at hZ
    | some imBox =>
      simp only [hSqrt, Option.map_some, Option.some.injEq] at hZ
      subst hZ
      have hx' : X'.mem x := RealInterval.mem_intersect? hInt hxX
        ((RealInterval.mem_unitInterval_iff x).mpr hx_icc)
      rw [ComplexRectInterval.mem_mk, joukowskiUpperRoot_re, joukowskiUpperRoot_im]
      exact ⟨hx', RealInterval.mem_sqrt? hSqrt
        (RealInterval.mem_sub ((RealInterval.mem_singleton 1 1).mpr rfl) (RealInterval.mem_sq hx'))⟩

/-- Whenever `x ∈ X ∩ [-1, 1]`, `invJoukowskiRect? X` returns an enclosing rectangle containing
`joukowskiUpperRoot x`. -/
theorem exists_invJoukowskiRect?_of_mem {X : RealInterval} {x : ℝ}
    (hxX : X.mem x) (hx_icc : x ∈ Set.Icc (-1 : ℝ) 1) :
    ∃ Z : ComplexRectInterval, invJoukowskiRect? X = some Z ∧ Z.mem (joukowskiUpperRoot x) := by
  have his : (invJoukowskiRect? X).isSome :=
    (invJoukowskiRect?_isSome_iff X).mpr ⟨x, hx_icc, hxX⟩
  obtain ⟨Z, hZ⟩ := Option.isSome_iff_exists.mp his
  exact ⟨Z, hZ, mem_invJoukowskiRect? hZ hxX hx_icc⟩

/-- Midpoint–radius complex disc enclosure of the upper inverse Joukowski root
`joukowskiUpperRoot x` for `X ⊆ [-1, 1]`. -/
def invJoukowskiDisc (X : RealInterval) (hlo : -1 ≤ X.lo) (hhi : X.hi ≤ 1) :
    ComplexDiscInterval :=
  (invJoukowskiRect X hlo hhi).toComplexDisc

/-- Definitional formula for `invJoukowskiDisc`. -/
theorem invJoukowskiDisc_def (X : RealInterval) (hlo : -1 ≤ X.lo) (hhi : X.hi ≤ 1) :
    invJoukowskiDisc X hlo hhi = (invJoukowskiRect X hlo hhi).toComplexDisc :=
  rfl

/-- Midpoint of `invJoukowskiDisc X hlo hhi`. -/
@[simp]
lemma invJoukowskiDisc_mid (X : RealInterval) (hlo : -1 ≤ X.lo) (hhi : X.hi ≤ 1) :
    (invJoukowskiDisc X hlo hhi).mid =
      ⟨X.mid, (invJoukowskiRect X hlo hhi).im.mid⟩ := by
  rw [invJoukowskiDisc_def, ComplexRectInterval.toComplexDisc_mid, invJoukowskiRect_re]

/-- Radius of `invJoukowskiDisc X hlo hhi`. -/
@[simp]
lemma invJoukowskiDisc_rad (X : RealInterval) (hlo : -1 ≤ X.lo) (hhi : X.hi ≤ 1) :
    (invJoukowskiDisc X hlo hhi).rad =
      Real.sqrt (X.rad ^ 2 + (invJoukowskiRect X hlo hhi).im.rad ^ 2) := by
  rw [invJoukowskiDisc_def, ComplexRectInterval.toComplexDisc_rad, invJoukowskiRect_re]

/-- Inclusion soundness of `invJoukowskiDisc`. -/
theorem mem_invJoukowskiDisc {X : RealInterval} (hlo : -1 ≤ X.lo) (hhi : X.hi ≤ 1) {x : ℝ}
    (hx : X.mem x) : (invJoukowskiDisc X hlo hhi).mem (joukowskiUpperRoot x) :=
  ComplexRectInterval.mem_toComplexDisc (mem_invJoukowskiRect hlo hhi hx)

/-- For any degenerate interval `X ⊆ [-1, 1]` with `X.rad = 0`, `invJoukowskiDisc X hlo hhi`
has zero radius. -/
theorem rad_invJoukowskiDisc_of_rad_zero {X : RealInterval} (hlo : -1 ≤ X.lo) (hhi : X.hi ≤ 1)
    (hrad : X.rad = 0) :
    (invJoukowskiDisc X hlo hhi).rad = 0 := by
  obtain ⟨_, him⟩ := rad_invJoukowskiRect_of_rad_zero hlo hhi hrad
  rw [invJoukowskiDisc_rad, hrad, him]
  norm_num

/-- For any degenerate interval `X ⊆ [-1, 1]` with `X.rad = 0`, the midpoint of
`invJoukowskiDisc X hlo hhi` is `joukowskiUpperRoot X.lo`. -/
theorem mid_invJoukowskiDisc_of_rad_zero {X : RealInterval} (hlo : -1 ≤ X.lo) (hhi : X.hi ≤ 1)
    (hrad : X.rad = 0) :
    (invJoukowskiDisc X hlo hhi).mid = joukowskiUpperRoot X.lo := by
  have hmem := mem_invJoukowskiDisc hlo hhi X.mem_lo
  rw [ComplexDiscInterval.mem_def, rad_invJoukowskiDisc_of_rad_zero hlo hhi hrad, norm_le_zero_iff,
    sub_eq_zero] at hmem
  exact hmem.symm

private lemma same_sign_invJoukowski_mid_sq_le_one {a b : ℝ}
    (ha1 : -1 ≤ a) (ha2 : a ≤ 1) (hb1 : -1 ≤ b) (hb2 : b ≤ 1) :
    ((a + b) / 2) ^ 2 +
        ((Real.sqrt (1 - max (a ^ 2) (b ^ 2)) + Real.sqrt (1 - min (a ^ 2) (b ^ 2))) / 2) ^ 2 ≤
      1 := by
  have ha_sq : a ^ 2 ≤ 1 := sq_le_one_of_Icc ha1 ha2
  have hb_sq : b ^ 2 ≤ 1 := sq_le_one_of_Icc hb1 hb2
  let u : ℝ := Real.sqrt (1 - a ^ 2)
  let v : ℝ := Real.sqrt (1 - b ^ 2)
  have hu2 : u ^ 2 = 1 - a ^ 2 := Real.sq_sqrt (sub_nonneg.mpr ha_sq)
  have hv2 : v ^ 2 = 1 - b ^ 2 := Real.sq_sqrt (sub_nonneg.mpr hb_sq)
  have hsum_uv :
      Real.sqrt (1 - max (a ^ 2) (b ^ 2)) + Real.sqrt (1 - min (a ^ 2) (b ^ 2)) = u + v := by
    rcases le_total (a ^ 2) (b ^ 2) with h | h
    · rw [max_eq_right h, min_eq_left h, add_comm]
    · rw [max_eq_left h, min_eq_right h]
  have hcs : (a * b + u * v) ^ 2 + (a * v - b * u) ^ 2 = 1 := by
    linear_combination (a ^ 2 + u ^ 2) * hv2 + hu2
  have hcs' : (a * b + u * v) ^ 2 ≤ 1 := by
    nlinarith [sq_nonneg (a * v - b * u)]
  have hcs_le : a * b + u * v ≤ 1 := by
    nlinarith
  rw [hsum_uv]
  linear_combination (hu2 + hv2 + 2 * hcs_le) / 4

/-- For every real interval `X ⊆ [-1, 1]`, the center of `invJoukowskiDisc X hlo hhi` lies inside
the closed complex unit disc (`‖mid‖ ≤ 1`). -/
theorem norm_invJoukowskiDisc_mid_le_one (X : RealInterval) (hlo : -1 ≤ X.lo) (hhi : X.hi ≤ 1) :
    ‖(invJoukowskiDisc X hlo hhi).mid‖ ≤ 1 := by
  have hnsq : ‖(invJoukowskiDisc X hlo hhi).mid‖ ^ 2 ≤ 1 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, invJoukowskiDisc_mid]
    dsimp only
    rw [← sq, ← sq, RealInterval.mid_def, RealInterval.mid_def, invJoukowskiRect_im,
      RealInterval.sqrtOfNonneg_lo, RealInterval.sqrtOfNonneg_hi, RealInterval.sub_lo,
      RealInterval.sub_hi, RealInterval.singleton_lo, RealInterval.singleton_hi, RealInterval.sq_lo,
      RealInterval.sq_hi]
    have hXlo1 : X.lo ≤ 1 := le_trans X.le hhi
    have hXhi1 : -1 ≤ X.hi := le_trans hlo X.le
    split_ifs with h0
    · have ha_sq : X.lo ^ 2 ≤ 1 := sq_le_one_of_Icc hlo hXlo1
      have hb_sq : X.hi ^ 2 ≤ 1 := sq_le_one_of_Icc hXhi1 hhi
      have hm_le : max (X.lo ^ 2) (X.hi ^ 2) ≤ 1 := max_le ha_sq hb_sq
      have hm_nn : 0 ≤ max (X.lo ^ 2) (X.hi ^ 2) := le_max_of_le_left (sq_nonneg _)
      have hmid_sq : (X.lo + X.hi) ^ 2 ≤ max (X.lo ^ 2) (X.hi ^ 2) := by
        have hsum_le : |X.lo + X.hi| ≤ max (-X.lo) X.hi := by
          rw [abs_le]
          constructor <;> linarith [le_max_left (-X.lo) X.hi, le_max_right (-X.lo) X.hi, h0.1, h0.2]
        have hsq1 : (X.lo + X.hi) ^ 2 ≤ (max (-X.lo) X.hi) ^ 2 := by
          rw [← sq_abs (X.lo + X.hi)]
          exact pow_le_pow_left₀ (abs_nonneg _) hsum_le 2
        have hmax_sq : (max (-X.lo) X.hi) ^ 2 = max (X.lo ^ 2) (X.hi ^ 2) := by
          rcases le_total (-X.lo) X.hi with h | h
          · rw [max_eq_right h, max_eq_right]
            nlinarith [h0.1, h0.2]
          · rw [max_eq_left h, max_eq_left, neg_sq]
            nlinarith [h0.1, h0.2]
        linarith [hsq1, hmax_sq]
      let r : ℝ := Real.sqrt (1 - max (X.lo ^ 2) (X.hi ^ 2))
      have hr_sq : r ^ 2 = 1 - max (X.lo ^ 2) (X.hi ^ 2) := Real.sq_sqrt (sub_nonneg.mpr hm_le)
      have hr_le : r ≤ 1 := Real.sqrt_le_one.mpr (by linarith [hm_nn])
      simp only [sub_zero, Real.sqrt_one]
      change ((X.lo + X.hi) / 2) ^ 2 + ((r + 1) / 2) ^ 2 ≤ 1
      linear_combination (hmid_sq + hr_sq + 2 * hr_le) / 4
    · exact same_sign_invJoukowski_mid_sq_le_one hlo hXlo1 hXhi1 hhi
  nlinarith [norm_nonneg (invJoukowskiDisc X hlo hhi).mid]

/-- Partial complex disc inverse Joukowski enclosure on arbitrary `X : RealInterval`. -/
def invJoukowskiDisc? (X : RealInterval) : Option ComplexDiscInterval :=
  (invJoukowskiRect? X).map ComplexRectInterval.toComplexDisc

/-- Definitional formula for `invJoukowskiDisc?`. -/
theorem invJoukowskiDisc?_def (X : RealInterval) :
    invJoukowskiDisc? X = (invJoukowskiRect? X).map ComplexRectInterval.toComplexDisc :=
  rfl

/-- `invJoukowskiDisc? X` is defined if and only if `X` intersects `[-1, 1]`. -/
theorem invJoukowskiDisc?_isSome_iff (X : RealInterval) :
    (invJoukowskiDisc? X).isSome ↔ ∃ x ∈ Set.Icc (-1 : ℝ) 1, X.mem x := by
  rw [invJoukowskiDisc?_def, Option.isSome_map, invJoukowskiRect?_isSome_iff]

/-- When `X ⊆ [-1, 1]`, `invJoukowskiDisc? X` agrees with `some (invJoukowskiDisc X hlo hhi)`. -/
theorem invJoukowskiDisc?_eq_some_of_subset {X : RealInterval} (hlo : -1 ≤ X.lo) (hhi : X.hi ≤ 1) :
    invJoukowskiDisc? X = some (invJoukowskiDisc X hlo hhi) := by
  rw [invJoukowskiDisc?_def, invJoukowskiRect?_eq_some_of_subset hlo hhi, Option.map_some,
    invJoukowskiDisc_def]

/-- Inclusion soundness of `invJoukowskiDisc?` for every `x ∈ X ∩ [-1, 1]`. -/
theorem mem_invJoukowskiDisc? {X : RealInterval} {Z : ComplexDiscInterval}
    (hZ : invJoukowskiDisc? X = some Z) {x : ℝ} (hxX : X.mem x)
    (hx_icc : x ∈ Set.Icc (-1 : ℝ) 1) : Z.mem (joukowskiUpperRoot x) := by
  rw [invJoukowskiDisc?_def, Option.map_eq_some_iff] at hZ
  obtain ⟨R, hR, rfl⟩ := hZ
  exact ComplexRectInterval.mem_toComplexDisc (mem_invJoukowskiRect? hR hxX hx_icc)

/-! ### Section 2: Two-Step Laurent–Horner Evaluators and Soundness -/

/-- Two-step Laurent–Horner rectangular evaluator on `X ⊆ [-1, 1]`: converts `X` via
`invJoukowskiRect`, runs `ComplexRectInterval.horner` on the embedded real coefficient intervals,
and takes `.rePart`. -/
def laurentHornerRect (n : ℕ) (C : ℕ → RealInterval) (X : RealInterval)
    (hlo : -1 ≤ X.lo) (hhi : X.hi ≤ 1) : RealInterval :=
  (ComplexRectInterval.horner n (fun k ↦ ComplexRectInterval.ofRealInterval (C k))
    (invJoukowskiRect X hlo hhi)).rePart

/-- Definitional formula for `laurentHornerRect`. -/
theorem laurentHornerRect_def (n : ℕ) (C : ℕ → RealInterval) (X : RealInterval)
    (hlo : -1 ≤ X.lo) (hhi : X.hi ≤ 1) :
    laurentHornerRect n C X hlo hhi =
      (ComplexRectInterval.horner n (fun k ↦ ComplexRectInterval.ofRealInterval (C k))
        (invJoukowskiRect X hlo hhi)).rePart :=
  rfl

/-- Degree-0 Laurent–Horner rectangular evaluation returns `C 0`. -/
@[simp]
theorem laurentHornerRect_zero (C : ℕ → RealInterval) (X : RealInterval)
    (hlo : -1 ≤ X.lo) (hhi : X.hi ≤ 1) :
    laurentHornerRect 0 C X hlo hhi = C 0 := by
  rw [laurentHornerRect_def, ComplexRectInterval.horner_zero]
  rfl

/-- Fundamental enclosure soundness of `laurentHornerRect`: for every `x ∈ X ⊆ [-1, 1]` and
every real coefficient sequence `c` enclosed by `C`, `laurentHornerRect n C X hlo hhi` encloses
`chebyshevSeries (Finset.range (n + 1)) c x`. -/
theorem mem_laurentHornerRect {n : ℕ} {C : ℕ → RealInterval} {c : ℕ → ℝ} {X : RealInterval}
    (hlo : -1 ≤ X.lo) (hhi : X.hi ≤ 1) {x : ℝ} (hx : X.mem x) (hc : ∀ k ≤ n, (C k).mem (c k)) :
    (laurentHornerRect n C X hlo hhi).mem (chebyshevSeries (Finset.range (n + 1)) c x) := by
  have hx_icc : x ∈ Set.Icc (-1 : ℝ) 1 := ⟨le_trans hlo hx.1, le_trans hx.2 hhi⟩
  rw [chebyshevSeries_eq_re_laurent_upperRoot n c hx_icc, laurentHornerRect_def]
  exact ComplexRectInterval.mem_rePart
    (ComplexRectInterval.mem_horner (mem_invJoukowskiRect hlo hhi hx)
      fun k hk ↦ ComplexRectInterval.mem_ofRealInterval (hc k hk))

/-- Soundness of `laurentHornerRect` phrased in terms of `clenshawEval`, `chebyshevExpansionPoly`,
and the trigonometric Chebyshev sum on `[-1, 1]`. -/
theorem mem_laurentHornerRect_clenshaw {n : ℕ} {C : ℕ → RealInterval} {c : ℕ → ℝ}
    {X : RealInterval} (hlo : -1 ≤ X.lo) (hhi : X.hi ≤ 1) {x : ℝ} (hx : X.mem x)
    (hc : ∀ k ≤ n, (C k).mem (c k)) :
    (laurentHornerRect n C X hlo hhi).mem (clenshawEval n c x) ∧
      (laurentHornerRect n C X hlo hhi).mem ((chebyshevExpansionPoly ℝ n c).eval x) ∧
      (laurentHornerRect n C X hlo hhi).mem
        (∑ k ∈ Finset.range (n + 1), c k * Real.cos ((k : ℝ) * Real.arccos x)) := by
  have hbase := mem_laurentHornerRect hlo hhi hx hc
  have hx_icc : x ∈ Set.Icc (-1 : ℝ) 1 := ⟨le_trans hlo hx.1, le_trans hx.2 hhi⟩
  refine ⟨?_, ?_, ?_⟩
  · simpa only [clenshawEval_eq_chebyshevSeries] using hbase
  · simpa only [eval_chebyshevExpansionPoly_real_eq_chebyshevSeries] using hbase
  · rw [← eval_chebyshevExpansionPoly_real_eq_chebyshevSeries,
      eval_chebyshevExpansionPoly_Icc_eq_sum_cos_arccos n c hx_icc] at hbase
    exact hbase

/-- Partial two-step Laurent–Horner rectangular evaluator on arbitrary `X : RealInterval`. -/
def laurentHornerRect? (n : ℕ) (C : ℕ → RealInterval) (X : RealInterval) :
    Option RealInterval :=
  (invJoukowskiRect? X).map fun Z ↦
    (ComplexRectInterval.horner n (fun k ↦ ComplexRectInterval.ofRealInterval (C k)) Z).rePart

/-- Definitional formula for `laurentHornerRect?`. -/
theorem laurentHornerRect?_def (n : ℕ) (C : ℕ → RealInterval) (X : RealInterval) :
    laurentHornerRect? n C X =
      (invJoukowskiRect? X).map fun Z ↦
        (ComplexRectInterval.horner n
          (fun k ↦ ComplexRectInterval.ofRealInterval (C k)) Z).rePart :=
  rfl

/-- `laurentHornerRect? n C X` is defined if and only if `X` intersects `[-1, 1]`. -/
theorem laurentHornerRect?_isSome_iff (n : ℕ) (C : ℕ → RealInterval) (X : RealInterval) :
    (laurentHornerRect? n C X).isSome ↔ ∃ x ∈ Set.Icc (-1 : ℝ) 1, X.mem x := by
  rw [laurentHornerRect?_def, Option.isSome_map, invJoukowskiRect?_isSome_iff]

/-- When `X ⊆ [-1, 1]`, `laurentHornerRect? n C X = some (laurentHornerRect n C X hlo hhi)`. -/
theorem laurentHornerRect?_eq_some_of_subset (n : ℕ) (C : ℕ → RealInterval) {X : RealInterval}
    (hlo : -1 ≤ X.lo) (hhi : X.hi ≤ 1) :
    laurentHornerRect? n C X = some (laurentHornerRect n C X hlo hhi) := by
  rw [laurentHornerRect?_def, invJoukowskiRect?_eq_some_of_subset hlo hhi, Option.map_some,
    laurentHornerRect_def]

/-- Inclusion soundness of `laurentHornerRect?` for every `x ∈ X ∩ [-1, 1]`. -/
theorem mem_laurentHornerRect? {n : ℕ} {C : ℕ → RealInterval} {c : ℕ → ℝ}
    {X P : RealInterval} (hP : laurentHornerRect? n C X = some P) {x : ℝ}
    (hxX : X.mem x) (hx_icc : x ∈ Set.Icc (-1 : ℝ) 1) (hc : ∀ k ≤ n, (C k).mem (c k)) :
    P.mem (chebyshevSeries (Finset.range (n + 1)) c x) := by
  rw [laurentHornerRect?_def, Option.map_eq_some_iff] at hP
  obtain ⟨Z, hZ, rfl⟩ := hP
  rw [chebyshevSeries_eq_re_laurent_upperRoot n c hx_icc]
  exact ComplexRectInterval.mem_rePart
    (ComplexRectInterval.mem_horner (mem_invJoukowskiRect? hZ hxX hx_icc)
      fun k hk ↦ ComplexRectInterval.mem_ofRealInterval (hc k hk))

/-- Existence and soundness of `laurentHornerRect?` whenever `X` encloses some `x ∈ [-1, 1]`. -/
theorem exists_laurentHornerRect?_of_mem {n : ℕ} {C : ℕ → RealInterval} {c : ℕ → ℝ}
    {X : RealInterval} {x : ℝ} (hxX : X.mem x) (hx_icc : x ∈ Set.Icc (-1 : ℝ) 1)
    (hc : ∀ k ≤ n, (C k).mem (c k)) :
    ∃ P : RealInterval, laurentHornerRect? n C X = some P ∧
      P.mem (chebyshevSeries (Finset.range (n + 1)) c x) := by
  obtain ⟨Z, hZ, _⟩ := exists_invJoukowskiRect?_of_mem hxX hx_icc
  have hP : laurentHornerRect? n C X =
      some ((ComplexRectInterval.horner n
        (fun k ↦ ComplexRectInterval.ofRealInterval (C k)) Z).rePart) := by
    rw [laurentHornerRect?_def, hZ, Option.map_some]
  exact ⟨_, hP, mem_laurentHornerRect? hP hxX hx_icc hc⟩

/-- Two-step Laurent–Horner midpoint-radius disc evaluator on `X ⊆ [-1, 1]`. -/
def laurentHornerDisc (n : ℕ) (C : ℕ → RealInterval) (X : RealInterval)
    (hlo : -1 ≤ X.lo) (hhi : X.hi ≤ 1) : RealInterval :=
  (ComplexDiscInterval.horner n (fun k ↦ ComplexDiscInterval.ofRealInterval (C k))
    (invJoukowskiDisc X hlo hhi)).rePart

/-- Definitional formula for `laurentHornerDisc`. -/
theorem laurentHornerDisc_def (n : ℕ) (C : ℕ → RealInterval) (X : RealInterval)
    (hlo : -1 ≤ X.lo) (hhi : X.hi ≤ 1) :
    laurentHornerDisc n C X hlo hhi =
      (ComplexDiscInterval.horner n (fun k ↦ ComplexDiscInterval.ofRealInterval (C k))
        (invJoukowskiDisc X hlo hhi)).rePart :=
  rfl

/-- Degree-0 Laurent–Horner disc evaluation returns `C 0`. -/
@[simp]
theorem laurentHornerDisc_zero (C : ℕ → RealInterval) (X : RealInterval)
    (hlo : -1 ≤ X.lo) (hhi : X.hi ≤ 1) :
    laurentHornerDisc 0 C X hlo hhi = C 0 := by
  rw [laurentHornerDisc_def, ComplexDiscInterval.horner_zero]
  ext
  · simp [RealInterval.lo_eq_mid_sub_rad]
  · simp [RealInterval.hi_eq_mid_add_rad]

/-- Fundamental enclosure soundness of `laurentHornerDisc` on `X ⊆ [-1, 1]`. -/
theorem mem_laurentHornerDisc {n : ℕ} {C : ℕ → RealInterval} {c : ℕ → ℝ} {X : RealInterval}
    (hlo : -1 ≤ X.lo) (hhi : X.hi ≤ 1) {x : ℝ} (hx : X.mem x) (hc : ∀ k ≤ n, (C k).mem (c k)) :
    (laurentHornerDisc n C X hlo hhi).mem (chebyshevSeries (Finset.range (n + 1)) c x) := by
  have hx_icc : x ∈ Set.Icc (-1 : ℝ) 1 := ⟨le_trans hlo hx.1, le_trans hx.2 hhi⟩
  rw [chebyshevSeries_eq_re_laurent_upperRoot n c hx_icc, laurentHornerDisc_def]
  exact ComplexDiscInterval.mem_rePart
    (ComplexDiscInterval.mem_horner (mem_invJoukowskiDisc hlo hhi hx)
      fun k hk ↦ ComplexDiscInterval.mem_ofRealInterval (hc k hk))

/-- Soundness of `laurentHornerDisc` for `clenshawEval` and `chebyshevExpansionPoly`. -/
theorem mem_laurentHornerDisc_clenshaw {n : ℕ} {C : ℕ → RealInterval} {c : ℕ → ℝ}
    {X : RealInterval} (hlo : -1 ≤ X.lo) (hhi : X.hi ≤ 1) {x : ℝ} (hx : X.mem x)
    (hc : ∀ k ≤ n, (C k).mem (c k)) :
    (laurentHornerDisc n C X hlo hhi).mem (clenshawEval n c x) ∧
      (laurentHornerDisc n C X hlo hhi).mem ((chebyshevExpansionPoly ℝ n c).eval x) := by
  have hbase := mem_laurentHornerDisc hlo hhi hx hc
  exact ⟨by simpa only [clenshawEval_eq_chebyshevSeries] using hbase,
    by simpa only [eval_chebyshevExpansionPoly_real_eq_chebyshevSeries] using hbase⟩

/-- Partial two-step Laurent–Horner disc evaluator on arbitrary `X : RealInterval`. -/
def laurentHornerDisc? (n : ℕ) (C : ℕ → RealInterval) (X : RealInterval) :
    Option RealInterval :=
  (invJoukowskiDisc? X).map fun Z ↦
    (ComplexDiscInterval.horner n (fun k ↦ ComplexDiscInterval.ofRealInterval (C k)) Z).rePart

/-- Definitional formula for `laurentHornerDisc?`. -/
theorem laurentHornerDisc?_def (n : ℕ) (C : ℕ → RealInterval) (X : RealInterval) :
    laurentHornerDisc? n C X =
      (invJoukowskiDisc? X).map fun Z ↦
        (ComplexDiscInterval.horner n
          (fun k ↦ ComplexDiscInterval.ofRealInterval (C k)) Z).rePart :=
  rfl

/-- `laurentHornerDisc? n C X` is defined if and only if `X` intersects `[-1, 1]`. -/
theorem laurentHornerDisc?_isSome_iff (n : ℕ) (C : ℕ → RealInterval) (X : RealInterval) :
    (laurentHornerDisc? n C X).isSome ↔ ∃ x ∈ Set.Icc (-1 : ℝ) 1, X.mem x := by
  rw [laurentHornerDisc?_def, Option.isSome_map, invJoukowskiDisc?_isSome_iff]

/-- When `X ⊆ [-1, 1]`, `laurentHornerDisc? n C X = some (laurentHornerDisc n C X hlo hhi)`. -/
theorem laurentHornerDisc?_eq_some_of_subset (n : ℕ) (C : ℕ → RealInterval) {X : RealInterval}
    (hlo : -1 ≤ X.lo) (hhi : X.hi ≤ 1) :
    laurentHornerDisc? n C X = some (laurentHornerDisc n C X hlo hhi) := by
  rw [laurentHornerDisc?_def, invJoukowskiDisc?_eq_some_of_subset hlo hhi, Option.map_some,
    laurentHornerDisc_def]

/-- Inclusion soundness of `laurentHornerDisc?` for every `x ∈ X ∩ [-1, 1]`. -/
theorem mem_laurentHornerDisc? {n : ℕ} {C : ℕ → RealInterval} {c : ℕ → ℝ}
    {X P : RealInterval} (hP : laurentHornerDisc? n C X = some P) {x : ℝ}
    (hxX : X.mem x) (hx_icc : x ∈ Set.Icc (-1 : ℝ) 1) (hc : ∀ k ≤ n, (C k).mem (c k)) :
    P.mem (chebyshevSeries (Finset.range (n + 1)) c x) := by
  rw [laurentHornerDisc?_def, Option.map_eq_some_iff] at hP
  obtain ⟨Z, hZ, rfl⟩ := hP
  rw [chebyshevSeries_eq_re_laurent_upperRoot n c hx_icc]
  exact ComplexDiscInterval.mem_rePart
    (ComplexDiscInterval.mem_horner (mem_invJoukowskiDisc? hZ hxX hx_icc)
      fun k hk ↦ ComplexDiscInterval.mem_ofRealInterval (hc k hk))

/-! ### Section 3: Linear Complexity, Radius Propagation, and Correct Digits -/

/-- Basic arithmetic operation count of degree-`n` Laurent–Horner evaluation: `3` operations for
the inverse Joukowski step (`x^2`, `1 - x^2`, `√(1 - x^2)`) plus `hornerOpCount n` (`2 * n`
Horner steps). -/
def laurentHornerOpCount (n : ℕ) : ℕ :=
  3 + hornerOpCount n

/-- Definitional formula for `laurentHornerOpCount`. -/
theorem laurentHornerOpCount_def (n : ℕ) : laurentHornerOpCount n = 3 + hornerOpCount n :=
  rfl

/-- At degree `0`, `laurentHornerOpCount 0 = 3`. -/
@[simp]
theorem laurentHornerOpCount_zero : laurentHornerOpCount 0 = 3 :=
  rfl

/-- Exact operation count of degree-`n` Laurent–Horner evaluation: `2 * n + 3`. -/
theorem laurentHornerOpCount_eq (n : ℕ) : laurentHornerOpCount n = 2 * n + 3 := by
  rw [laurentHornerOpCount_def, hornerOpCount_eq]
  omega

/-- Linear asymptotic complexity of the Laurent–Horner method: `laurentHornerOpCount n = O(n)` as
`n → ∞`. -/
theorem laurentHornerOpCount_isBigO :
    (fun n : ℕ ↦ (laurentHornerOpCount n : ℝ)) =O[Filter.atTop] fun n : ℕ ↦ (n : ℝ) := by
  refine Asymptotics.IsBigO.of_bound 5 ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  rw [laurentHornerOpCount_eq]
  have h1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  push_cast
  linarith

/-- Exact zero-amplification radius identity for `laurentHornerDisc` on any degenerate interval
`X ⊆ [-1, 1]` (`X.rad = 0`): the output radius equals `∑ k ∈ Finset.range (n + 1), (C k).rad`,
independently of `X` and without polynomial-degree amplification. -/
theorem rad_laurentHornerDisc_of_rad_zero (n : ℕ) (C : ℕ → RealInterval) {X : RealInterval}
    (hlo : -1 ≤ X.lo) (hhi : X.hi ≤ 1) (hrad : X.rad = 0) :
    (laurentHornerDisc n C X hlo hhi).rad = ∑ k ∈ Finset.range (n + 1), (C k).rad := by
  have hnorm : ‖(invJoukowskiDisc X hlo hhi).mid‖ = 1 := by
    rw [mid_invJoukowskiDisc_of_rad_zero hlo hhi hrad]
    exact norm_joukowskiUpperRoot ⟨hlo, le_trans X.le hhi⟩
  rw [laurentHornerDisc_def, ComplexDiscInterval.rad_rePart,
    ComplexDiscInterval.horner_rad_of_rad_zero n _
      (rad_invJoukowskiDisc_of_rad_zero hlo hhi hrad) hnorm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp

/-- Exact zero-amplification radius identity for `laurentHornerDisc` at any point `x ∈ [-1, 1]`
(including the endpoints `x = ±1`). -/
theorem rad_laurentHornerDisc_singleton (n : ℕ) (C : ℕ → RealInterval)
    {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    (laurentHornerDisc n C (RealInterval.singleton x)
        (RealInterval.singleton_lo x ▸ hx.1)
        (RealInterval.singleton_hi x ▸ hx.2)).rad =
      ∑ k ∈ Finset.range (n + 1), (C k).rad :=
  rad_laurentHornerDisc_of_rad_zero n C _ _ (RealInterval.rad_singleton x)

/-- Linear-in-degree radius bound for `laurentHornerDisc` at any exact point `x ∈ [-1, 1]` when
`(C k).rad ≤ rc` for all `k ≤ n`. -/
theorem rad_laurentHornerDisc_singleton_le {n : ℕ} {C : ℕ → RealInterval} {x rc : ℝ}
    (hx : x ∈ Set.Icc (-1 : ℝ) 1) (hCrad : ∀ k ≤ n, (C k).rad ≤ rc) :
    (laurentHornerDisc n C (RealInterval.singleton x)
        (RealInterval.singleton_lo x ▸ hx.1)
        (RealInterval.singleton_hi x ▸ hx.2)).rad ≤
      ((n + 1 : ℕ) : ℝ) * rc := by
  rw [rad_laurentHornerDisc_singleton n C hx]
  calc
    ∑ k ∈ Finset.range (n + 1), (C k).rad
      ≤ ∑ _k ∈ Finset.range (n + 1), rc :=
        Finset.sum_le_sum fun k hk ↦ hCrad k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
    _ = ((n + 1 : ℕ) : ℝ) * rc := by simp

/-- General midpoint–radius propagation bound for `laurentHornerDisc` over an interval
`X ⊆ [-1, 1]`, showing radius amplification is governed strictly by
`(1 + rad (invJoukowskiDisc X)) ^ n`. -/
theorem rad_laurentHornerDisc_le {n : ℕ} {C : ℕ → RealInterval} {X : RealInterval}
    (hlo : -1 ≤ X.lo) (hhi : X.hi ≤ 1) {B rc : ℝ}
    (hCmid : ∀ k ≤ n, |(C k).mid| ≤ B) (hCrad : ∀ k ≤ n, (C k).rad ≤ rc) :
    let rz := (invJoukowskiDisc X hlo hhi).rad
    (laurentHornerDisc n C X hlo hhi).rad ≤
      (1 + rz) ^ n * ((((n + 1) * n / 2 : ℕ) : ℝ) * B * rz + ((n + 1 : ℕ) : ℝ) * rc) := by
  intro rz
  have h1 : 1 ≤ 1 + rz := by linarith [(invJoukowskiDisc X hlo hhi).rad_nonneg]
  have hZR : ‖(invJoukowskiDisc X hlo hhi).mid‖ + rz ≤ 1 + rz := by
    linarith [norm_invJoukowskiDisc_mid_le_one X hlo hhi]
  have hmid' : ∀ k ≤ n, ‖(ComplexDiscInterval.ofRealInterval (C k)).mid‖ ≤ B := by
    intro k hk
    rw [ComplexDiscInterval.ofRealInterval_mid, Complex.norm_real, Real.norm_eq_abs]
    exact hCmid k hk
  have hrad' : ∀ k ≤ n, (ComplexDiscInterval.ofRealInterval (C k)).rad ≤ rc := by
    intro k hk
    rw [ComplexDiscInterval.ofRealInterval_rad]
    exact hCrad k hk
  rw [laurentHornerDisc_def, ComplexDiscInterval.rad_rePart]
  exact ComplexDiscInterval.horner_rad_le h1 hZR hmid' hrad'

/-- Number of guaranteed decimal correct digits `-log₁₀ (I.rad)` of a positive-radius real
interval enclosure `I`. -/
def correctDigits (I : RealInterval) : ℝ :=
  -Real.logb 10 I.rad

/-- Definitional formula for `correctDigits`. -/
theorem correctDigits_def (I : RealInterval) : correctDigits I = -Real.logb 10 I.rad :=
  rfl

/-- Lower bound on `correctDigits I` from an upper bound `I.rad ≤ r` (requiring `0 < I.rad`). -/
theorem correctDigits_ge_of_rad_le {I : RealInterval} {r : ℝ}
    (hpos : 0 < I.rad) (hle : I.rad ≤ r) : -Real.logb 10 r ≤ correctDigits I := by
  rw [correctDigits_def, neg_le_neg_iff]
  exact Real.logb_le_logb_of_le (by norm_num) hpos hle

/-- Average number of correct digits `mean (-log₁₀ (rad (P j)))` across `m` enclosures `P`. -/
def meanCorrectDigits (m : ℕ) (P : Fin m → RealInterval) : ℝ :=
  (∑ j : Fin m, correctDigits (P j)) / m

/-- Definitional formula for `meanCorrectDigits`. -/
theorem meanCorrectDigits_def (m : ℕ) (P : Fin m → RealInterval) :
    meanCorrectDigits m P = (∑ j : Fin m, correctDigits (P j)) / m :=
  rfl

/-- Lower bound on `meanCorrectDigits m P` when `0 < m` and each enclosure satisfies
`0 < (P j).rad ≤ r`. -/
theorem meanCorrectDigits_ge_of_rad_le {m : ℕ} (hm : 0 < m) {P : Fin m → RealInterval} {r : ℝ}
    (hpos : ∀ j : Fin m, 0 < (P j).rad) (hle : ∀ j : Fin m, (P j).rad ≤ r) :
    -Real.logb 10 r ≤ meanCorrectDigits m P := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  rw [meanCorrectDigits_def, le_div_iff₀ hm_pos]
  calc
    -Real.logb 10 r * (m : ℝ)
      = ∑ _j : Fin m, (-Real.logb 10 r) := by simp [mul_comm]
    _ ≤ ∑ j : Fin m, correctDigits (P j) :=
        Finset.sum_le_sum fun j _ ↦ correctDigits_ge_of_rad_le (hpos j) (hle j)

/-- Average correct-digit guarantee for `laurentHornerDisc` evaluated across `m > 0` points in
`[-1, 1]` when coefficients have uniform positive radius bound `rc`. -/
theorem meanCorrectDigits_laurentHornerDisc_singleton_ge {m n : ℕ} (hm : 0 < m)
    {C : ℕ → RealInterval} {x : Fin m → ℝ} (hx : ∀ j : Fin m, x j ∈ Set.Icc (-1 : ℝ) 1)
    {rc : ℝ} (hpos : ∀ j : Fin m, 0 < (laurentHornerDisc n C
      (RealInterval.singleton (x j))
      (RealInterval.singleton_lo (x j) ▸ (hx j).1)
      (RealInterval.singleton_hi (x j) ▸ (hx j).2)).rad)
    (hCrad : ∀ k ≤ n, (C k).rad ≤ rc) :
    -Real.logb 10 (((n + 1 : ℕ) : ℝ) * rc) ≤
      meanCorrectDigits m (fun j ↦ laurentHornerDisc n C
        (RealInterval.singleton (x j))
        (RealInterval.singleton_lo (x j) ▸ (hx j).1)
        (RealInterval.singleton_hi (x j) ▸ (hx j).2)) :=
  meanCorrectDigits_ge_of_rad_le hm hpos fun j ↦
    rad_laurentHornerDisc_singleton_le (hx j) hCrad

/-- Quantitative degree-`9150` perturbation bound matching the Section 3 regime (`n = 9150`,
coefficient radii `≤ 2 * 10 ^ (-15 : ℤ)`): at every `x ∈ [-1, 1]`, the Laurent–Horner enclosure
radius is strictly below `2 * 10 ^ (-11 : ℤ)` (more than `10` guaranteed correct decimal digits
when the enclosure radius is positive). -/
theorem laurentHornerDisc_deg_9150_bound {C : ℕ → RealInterval} {x : ℝ}
    (hx : x ∈ Set.Icc (-1 : ℝ) 1)
    (hCrad : ∀ k ≤ 9150, (C k).rad ≤ 2 * (10 : ℝ) ^ (-15 : ℤ)) :
    (laurentHornerDisc 9150 C (RealInterval.singleton x)
        (RealInterval.singleton_lo x ▸ hx.1)
        (RealInterval.singleton_hi x ▸ hx.2)).rad <
        2 * (10 : ℝ) ^ (-11 : ℤ) ∧
      (0 < (laurentHornerDisc 9150 C (RealInterval.singleton x)
          (RealInterval.singleton_lo x ▸ hx.1)
          (RealInterval.singleton_hi x ▸ hx.2)).rad →
        (10 : ℝ) < correctDigits
          (laurentHornerDisc 9150 C (RealInterval.singleton x)
            (RealInterval.singleton_lo x ▸ hx.1)
            (RealInterval.singleton_hi x ▸ hx.2))) := by
  have hrad : (laurentHornerDisc 9150 C (RealInterval.singleton x)
      (RealInterval.singleton_lo x ▸ hx.1)
      (RealInterval.singleton_hi x ▸ hx.2)).rad <
      2 * (10 : ℝ) ^ (-11 : ℤ) := by
    have hle := rad_laurentHornerDisc_singleton_le hx hCrad
    have hnum : ((9150 + 1 : ℕ) : ℝ) * (2 * (10 : ℝ) ^ (-15 : ℤ)) <
        2 * (10 : ℝ) ^ (-11 : ℤ) := by
      norm_num
    exact lt_of_le_of_lt hle hnum
  refine ⟨hrad, fun hpos ↦ ?_⟩
  have hlog_bound : (10 : ℝ) < -Real.logb 10 (2 * (10 : ℝ) ^ (-11 : ℤ)) := by
    have hlt : 2 * (10 : ℝ) ^ (-11 : ℤ) < (10 : ℝ) ^ (-10 : ℝ) := by norm_num
    have hlog := Real.logb_lt_logb (b := 10) (by norm_num) (by positivity) hlt
    rw [Real.logb_rpow (by norm_num) (by norm_num)] at hlog
    linarith
  exact lt_of_lt_of_le hlog_bound (correctDigits_ge_of_rad_le hpos hrad.le)

/-! ### Section 4: Comparison with Companion Matrix and Eigenvalue Clenshaw -/

/-- Two-dimensional interval state vector `![b_k, b_{k + 1}]` produced by iterating the Clenshaw
companion dynamical system (Eq. 3) in real interval arithmetic. -/
def clenshawMatrixIntervalState (n : ℕ) (C : ℕ → RealInterval) (X : RealInterval) (k : ℕ) :
    Fin 2 → RealInterval :=
  if n < k then fun _ ↦ RealInterval.singleton 0
  else
    let next := clenshawMatrixIntervalState n C X (k + 1)
    ![((RealInterval.smul 2 X).mul (next 0)).sub (next 1) |>.add (C k), next 0]
termination_by n + 1 - k
decreasing_by omega

/-- Real interval Clenshaw output `b_0 - X * b_1` obtained from `clenshawMatrixIntervalState`. -/
def clenshawMatrixIntervalEval (n : ℕ) (C : ℕ → RealInterval) (X : RealInterval) :
    RealInterval :=
  (clenshawMatrixIntervalState n C X 0 0).sub
    (X.mul (clenshawMatrixIntervalState n C X 0 1))

/-- Definitional formula for `clenshawMatrixIntervalState`. -/
theorem clenshawMatrixIntervalState_def (n : ℕ) (C : ℕ → RealInterval) (X : RealInterval)
    (k : ℕ) :
    clenshawMatrixIntervalState n C X k =
      if n < k then fun _ ↦ RealInterval.singleton 0
      else
        let next := clenshawMatrixIntervalState n C X (k + 1)
        ![((RealInterval.smul 2 X).mul (next 0)).sub (next 1) |>.add (C k), next 0] := by
  rw [clenshawMatrixIntervalState]

/-- Definitional formula for `clenshawMatrixIntervalEval`. -/
theorem clenshawMatrixIntervalEval_def (n : ℕ) (C : ℕ → RealInterval) (X : RealInterval) :
    clenshawMatrixIntervalEval n C X =
      (clenshawMatrixIntervalState n C X 0 0).sub
        (X.mul (clenshawMatrixIntervalState n C X 0 1)) :=
  rfl

/-- Above the truncation degree (`n < k`), `clenshawMatrixIntervalState` vanishes identically. -/
theorem clenshawMatrixIntervalState_of_gt {n : ℕ} {C : ℕ → RealInterval} {X : RealInterval}
    {k : ℕ} (hk : n < k) :
    clenshawMatrixIntervalState n C X k = fun _ ↦ RealInterval.singleton 0 := by
  rw [clenshawMatrixIntervalState]
  simp [hk]

/-- Companion interval recurrence relation for `clenshawMatrixIntervalState` when `k ≤ n`. -/
theorem clenshawMatrixIntervalState_le {n : ℕ} {C : ℕ → RealInterval} {X : RealInterval}
    {k : ℕ} (hk : k ≤ n) :
    clenshawMatrixIntervalState n C X k =
      ![(((RealInterval.smul 2 X).mul
            (clenshawMatrixIntervalState n C X (k + 1) 0)).sub
          (clenshawMatrixIntervalState n C X (k + 1) 1)).add (C k),
        clenshawMatrixIntervalState n C X (k + 1) 0] := by
  rw [clenshawMatrixIntervalState]
  simp [not_lt.mpr hk]

/-- Inclusion soundness of `clenshawMatrixIntervalState` for `clenshawState`. -/
theorem mem_clenshawMatrixIntervalState {n : ℕ} {C : ℕ → RealInterval} {c : ℕ → ℝ}
    {X : RealInterval} {x : ℝ} (hx : X.mem x) (hc : ∀ k ≤ n, (C k).mem (c k)) :
    ∀ k (i : Fin 2),
      (clenshawMatrixIntervalState n C X k i).mem (clenshawState (R := ℝ) n c x k i) := by
  intro k
  induction hrem : n + 1 - k generalizing k with
  | zero =>
    have hk : n < k := by omega
    intro i
    rw [clenshawMatrixIntervalState_of_gt hk]
    fin_cases i
    · simp [clenshawState_zero_idx, clenshawCoeff_of_gt hk]
    · simp [clenshawState_one_idx, clenshawCoeff_of_gt (by omega : n < k + 1)]
  | succ m ih =>
    have hk_le : k ≤ n := by omega
    have hnext : ∀ i : Fin 2,
        (clenshawMatrixIntervalState n C X (k + 1) i).mem
          (clenshawState (R := ℝ) n c x (k + 1) i) :=
      ih (k + 1) (by omega)
    intro i
    rw [clenshawMatrixIntervalState_le hk_le]
    fin_cases i
    · change ((((RealInterval.smul 2 X).mul
            (clenshawMatrixIntervalState n C X (k + 1) 0)).sub
          (clenshawMatrixIntervalState n C X (k + 1) 1)).add (C k)).mem
          (clenshawCoeff n c x k)
      have h0 := hnext 0
      have h1 := hnext 1
      simp only [clenshawState_zero_idx, clenshawState_one_idx] at h0 h1
      rw [clenshawCoeff_le hk_le]
      exact RealInterval.mem_add
        (RealInterval.mem_sub (RealInterval.mem_mul (RealInterval.mem_smul (c := 2) hx) h0) h1)
        (hc k hk_le)
    · change (clenshawMatrixIntervalState n C X (k + 1) 0).mem (clenshawCoeff n c x (k + 1))
      simpa [clenshawState_zero_idx] using hnext 0

/-- Inclusion soundness of `clenshawMatrixIntervalEval` for `clenshawEval` and
`chebyshevSeries`. -/
theorem mem_clenshawMatrixIntervalEval {n : ℕ} {C : ℕ → RealInterval} {c : ℕ → ℝ}
    {X : RealInterval} {x : ℝ} (hx : X.mem x) (hc : ∀ k ≤ n, (C k).mem (c k)) :
    (clenshawMatrixIntervalEval n C X).mem (clenshawEval n c x) ∧
      (clenshawMatrixIntervalEval n C X).mem (chebyshevSeries (Finset.range (n + 1)) c x) := by
  have h0 := mem_clenshawMatrixIntervalState hx hc 0 0
  have h1 := mem_clenshawMatrixIntervalState hx hc 0 1
  simp only [clenshawState_zero_idx, clenshawState_one_idx] at h0 h1
  have heval : (clenshawMatrixIntervalEval n C X).mem (clenshawEval n c x) := by
    rw [clenshawMatrixIntervalEval, clenshawEval_def, mul_comm (clenshawCoeff n c x 1) x]
    exact RealInterval.mem_sub h0 (RealInterval.mem_mul hx h1)
  exact ⟨heval, by simpa only [clenshawEval_eq_chebyshevSeries] using heval⟩

private lemma rad_smul_singleton_mul (c : ℝ) (I : RealInterval) :
    ((RealInterval.singleton c).mul I).rad = |c| * I.rad := by
  have hlo : (RealInterval.singleton c).mul I = RealInterval.smul c I := by
    ext
    · rw [RealInterval.mul_lo, RealInterval.smul_lo, RealInterval.singleton_lo,
        RealInterval.singleton_hi, min_self]
    · rw [RealInterval.mul_hi, RealInterval.smul_hi, RealInterval.singleton_lo,
        RealInterval.singleton_hi, max_self]
  rw [hlo, RealInterval.rad_smul]

/-- Exact vector radius propagation of `clenshawMatrixIntervalState` at an exact point
`X = RealInterval.singleton x` with uniform coefficient interval radius `rc`:
the radius vector at step `0` equals
`∑ k ∈ Finset.range (n + 1), (Matrix.entryAbs (clenshawCompanion x) ^ k) *ᵥ ![rc, 0]`. -/
theorem rad_clenshawMatrixIntervalState_singleton (n : ℕ) {C : ℕ → RealInterval} {rc : ℝ}
    (hC : ∀ k ≤ n, (C k).rad = rc) (x : ℝ) :
    (fun i : Fin 2 ↦ (clenshawMatrixIntervalState n C (RealInterval.singleton x) 0 i).rad) =
      ∑ k ∈ Finset.range (n + 1),
        (Matrix.entryAbs (clenshawCompanion x) ^ k) *ᵥ ![rc, 0] := by
  let M_abs : Matrix (Fin 2) (Fin 2) ℝ := Matrix.entryAbs (clenshawCompanion x)
  have hstep : ∀ k ≤ n,
      (fun i : Fin 2 ↦ (clenshawMatrixIntervalState n C (RealInterval.singleton x) k i).rad) =
        M_abs *ᵥ
            (fun i : Fin 2 ↦
              (clenshawMatrixIntervalState n C (RealInterval.singleton x) (k + 1) i).rad) +
          ![rc, 0] := by
    intro k hk
    ext i
    rw [clenshawMatrixIntervalState_le hk]
    fin_cases i
    · have hsmul : RealInterval.smul 2 (RealInterval.singleton x) =
          RealInterval.singleton (2 * x) := by
        ext <;> simp [RealInterval.smul_lo, RealInterval.smul_hi]
      change ((((RealInterval.smul 2 (RealInterval.singleton x)).mul
            (clenshawMatrixIntervalState n C (RealInterval.singleton x) (k + 1) 0)).sub
          (clenshawMatrixIntervalState n C (RealInterval.singleton x) (k + 1) 1)).add (C k)).rad =
        (M_abs *ᵥ (fun i ↦
            (clenshawMatrixIntervalState n C (RealInterval.singleton x) (k + 1) i).rad)) 0 +
          rc
      rw [Matrix.mulVec_apply_eq_sum, Fin.sum_univ_two]
      simp only [M_abs, Matrix.entryAbs_apply, clenshawCompanion_00, clenshawCompanion_01,
        abs_neg, abs_one, one_mul]
      rw [RealInterval.rad_add, RealInterval.rad_sub, hsmul, rad_smul_singleton_mul, hC k hk]
    · change (clenshawMatrixIntervalState n C (RealInterval.singleton x) (k + 1) 0).rad =
        (M_abs *ᵥ (fun i ↦
            (clenshawMatrixIntervalState n C (RealInterval.singleton x) (k + 1) i).rad)) 1 + 0
      rw [Matrix.mulVec_apply_eq_sum, Fin.sum_univ_two]
      simp [M_abs]
  have hgen : ∀ d ≤ n + 1,
      (fun i : Fin 2 ↦
          (clenshawMatrixIntervalState n C (RealInterval.singleton x) (n + 1 - d) i).rad) =
        ∑ k ∈ Finset.range d, (M_abs ^ k) *ᵥ ![rc, 0] := by
    intro d
    induction d with
    | zero =>
      intro _
      ext i
      rw [clenshawMatrixIntervalState_of_gt (by omega)]
      simp
    | succ d ih =>
      intro hd
      have hd_le : d ≤ n + 1 := Nat.le_of_succ_le hd
      have hj_le : n + 1 - (d + 1) ≤ n := by omega
      have hj_succ : n + 1 - (d + 1) + 1 = n + 1 - d := by omega
      rw [hstep (n + 1 - (d + 1)) hj_le, hj_succ, ih hd_le, Matrix.mulVec_sum,
        Finset.sum_range_succ']
      congr 1
      · refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Matrix.mulVec_mulVec, ← pow_succ']
      · simp
  simpa using hgen (n + 1) (le_refl _)

/-- Lower bound on the output radius of `clenshawMatrixIntervalEval` at an exact point `x` in
terms of the `n`-th power of `|M| = Matrix.entryAbs (clenshawCompanion x)`. -/
theorem rad_clenshawMatrixIntervalEval_singleton_ge (n : ℕ) {C : ℕ → RealInterval} {rc : ℝ}
    (hC : ∀ k ≤ n, (C k).rad = rc) (hrc : 0 ≤ rc) (x : ℝ) :
    rc * ((Matrix.entryAbs (clenshawCompanion x) ^ n) *ᵥ ![1, 0]) 0 ≤
      (clenshawMatrixIntervalEval n C (RealInterval.singleton x)).rad := by
  let M_abs : Matrix (Fin 2) (Fin 2) ℝ := Matrix.entryAbs (clenshawCompanion x)
  have hnonneg : ∀ (k : ℕ) (i j : Fin 2), 0 ≤ (M_abs ^ k) i j := by
    intro k
    induction k with
    | zero =>
      intro i j
      rw [pow_zero, Matrix.one_apply]
      split_ifs <;> norm_num
    | succ k ih =>
      intro i j
      rw [pow_succ', Matrix.mul_apply]
      exact Finset.sum_nonneg fun m _ ↦
        mul_nonneg (Matrix.entryAbs_nonneg _ i m) (ih m j)
  have hstate := rad_clenshawMatrixIntervalState_singleton n hC x
  have hrad_eval :
      (clenshawMatrixIntervalEval n C (RealInterval.singleton x)).rad =
        (clenshawMatrixIntervalState n C (RealInterval.singleton x) 0 0).rad +
          |x| * (clenshawMatrixIntervalState n C (RealInterval.singleton x) 0 1).rad := by
    rw [clenshawMatrixIntervalEval, RealInterval.rad_sub, rad_smul_singleton_mul]
  have hstate0_ge :
      (∑ k ∈ Finset.range (n + 1), (M_abs ^ k) *ᵥ ![rc, 0]) 0 ≥
        ((M_abs ^ n) *ᵥ ![rc, 0]) 0 := by
    rw [Finset.sum_apply]
    refine Finset.single_le_sum (f := fun k ↦ ((M_abs ^ k) *ᵥ ![rc, 0]) 0)
      (fun k _ ↦ ?_) (Finset.mem_range.mpr (Nat.lt_succ_self n))
    rw [Matrix.mulVec_apply_eq_sum, Fin.sum_univ_two]
    exact add_nonneg (mul_nonneg (hnonneg k 0 0) hrc) (mul_nonneg (hnonneg k 0 1) le_rfl)
  have hrad0_eq :
      (clenshawMatrixIntervalState n C (RealInterval.singleton x) 0 0).rad =
        (∑ k ∈ Finset.range (n + 1), (M_abs ^ k) *ᵥ ![rc, 0]) 0 :=
    congrFun hstate 0
  have hmul : ((M_abs ^ n) *ᵥ ![rc, 0]) 0 = rc * ((M_abs ^ n) *ᵥ ![1, 0]) 0 := by
    rw [show ![rc, 0] = rc • ![1, 0] by ext i; fin_cases i <;> simp, Matrix.mulVec_smul,
      Pi.smul_apply, smul_eq_mul]
  have h1_nn : 0 ≤ |x| * (clenshawMatrixIntervalState n C (RealInterval.singleton x) 0 1).rad :=
    mul_nonneg (abs_nonneg x) (RealInterval.rad_nonneg _)
  linarith [hrad_eval, hstate0_ge, hrad0_eq, hmul, h1_nn]

/-- Exponential lower bound on the `(0, 0)`-entry of `|M| ^ (m + 2)` governed by the spectral
radius `ρ = |x| + √(x ^ 2 + 1)`: whenever `x ≠ 0`, setting
`α := Min.min ((4 * x ^ 2 + 1) / (|x| + √(x ^ 2 + 1))) (2 * |x|) > 0`, one has
`α * (|x| + √(x ^ 2 + 1)) ^ (m + 1) ≤
  ((Matrix.entryAbs (clenshawCompanion x) ^ (m + 2)) *ᵥ ![1, 0]) 0`. -/
theorem entryAbs_clenshawCompanion_pow_exponential_lower {x : ℝ} (hx : x ≠ 0) (m : ℕ) :
    let ρ := |x| + Real.sqrt (x ^ 2 + 1)
    let α := Min.min ((4 * x ^ 2 + 1) / ρ) (2 * |x|)
    0 < α ∧ 1 < ρ ∧
      α * ρ ^ (m + 1) ≤ ((Matrix.entryAbs (clenshawCompanion x) ^ (m + 2)) *ᵥ ![1, 0]) 0 := by
  intro ρ α
  let M_abs : Matrix (Fin 2) (Fin 2) ℝ := Matrix.entryAbs (clenshawCompanion x)
  have hsq : Real.sqrt (x ^ 2 + 1) ^ 2 = x ^ 2 + 1 := Real.sq_sqrt (by positivity)
  have hρ_gt : 1 < ρ := by
    have hs1 : 1 ≤ Real.sqrt (x ^ 2 + 1) :=
      Real.sqrt_one.symm.trans_le (Real.sqrt_le_sqrt (by nlinarith [sq_nonneg x]))
    have hx_pos : 0 < |x| := abs_pos.mpr hx
    dsimp only [ρ]
    linarith
  have hρ_pos : 0 < ρ := zero_lt_one.trans hρ_gt
  have hα_pos : 0 < α := by
    refine lt_min (div_pos (by positivity) hρ_pos) (mul_pos two_pos (abs_pos.mpr hx))
  have hρ_sq : ρ ^ 2 = 2 * |x| * ρ + 1 := by
    have habs : |x| ^ 2 = x ^ 2 := sq_abs x
    dsimp only [ρ]
    linear_combination hsq - habs
  have heig : M_abs *ᵥ ![ρ, 1] = ρ • ![ρ, 1] := by
    ext i
    fin_cases i
    · rw [Matrix.mulVec_apply_eq_sum, Fin.sum_univ_two]
      change M_abs 0 0 * ρ + M_abs 0 1 * 1 = ρ * ρ
      simp only [M_abs, Matrix.entryAbs_apply, clenshawCompanion_00, clenshawCompanion_01,
        abs_mul, abs_two, abs_neg, abs_one, mul_one]
      linarith [hρ_sq]
    · rw [Matrix.mulVec_apply_eq_sum, Fin.sum_univ_two]
      simp [M_abs]
  have hpow_eig : ∀ k : ℕ, (M_abs ^ k) *ᵥ ![ρ, 1] = ρ ^ k • ![ρ, 1] := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, heig, smul_smul,
        mul_comm (ρ ^ k) ρ, ← pow_succ']
  have hbase : ∀ i : Fin 2, α * (![ρ, 1] i) ≤ ((M_abs ^ 2) *ᵥ ![1, 0]) i := by
    have hM2 : (M_abs ^ 2) *ᵥ ![1, 0] = ![4 * x ^ 2 + 1, 2 * |x|] := by
      rw [sq, ← Matrix.mulVec_mulVec]
      have h1 : M_abs *ᵥ ![1, 0] = ![2 * |x|, 1] := by
        ext i
        fin_cases i
        · rw [Matrix.mulVec_apply_eq_sum, Fin.sum_univ_two]
          simp [M_abs, abs_mul]
        · rw [Matrix.mulVec_apply_eq_sum, Fin.sum_univ_two]
          simp [M_abs]
      rw [h1]
      ext i
      fin_cases i
      · rw [Matrix.mulVec_apply_eq_sum, Fin.sum_univ_two]
        change M_abs 0 0 * (2 * |x|) + M_abs 0 1 * 1 = 4 * x ^ 2 + 1
        simp only [M_abs, Matrix.entryAbs_apply, clenshawCompanion_00, clenshawCompanion_01,
          abs_mul, abs_two, abs_neg, abs_one, mul_one]
        have habs : |x| ^ 2 = x ^ 2 := sq_abs x
        linear_combination 4 * habs
      · rw [Matrix.mulVec_apply_eq_sum, Fin.sum_univ_two]
        simp [M_abs]
    intro i
    rw [hM2]
    fin_cases i
    · change α * ρ ≤ 4 * x ^ 2 + 1
      calc
        α * ρ ≤ ((4 * x ^ 2 + 1) / ρ) * ρ :=
          mul_le_mul_of_nonneg_right (min_le_left _ _) hρ_pos.le
        _ = 4 * x ^ 2 + 1 := div_mul_cancel₀ _ hρ_pos.ne'
    · change α * 1 ≤ 2 * |x|
      rw [mul_one]
      exact min_le_right _ _
  have hnonneg : ∀ (k : ℕ) (i j : Fin 2), 0 ≤ (M_abs ^ k) i j := by
    intro k
    induction k with
    | zero =>
      intro i j
      rw [pow_zero, Matrix.one_apply]
      split_ifs <;> norm_num
    | succ k ih =>
      intro i j
      rw [pow_succ', Matrix.mul_apply]
      exact Finset.sum_nonneg fun m' _ ↦
        mul_nonneg (Matrix.entryAbs_nonneg _ i m') (ih m' j)
  have hmono : ((M_abs ^ m) *ᵥ (α • ![ρ, 1])) 0 ≤ ((M_abs ^ (m + 2)) *ᵥ ![1, 0]) 0 := by
    rw [pow_add, ← Matrix.mulVec_mulVec, Matrix.mulVec_apply_eq_sum, Matrix.mulVec_apply_eq_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    exact mul_le_mul_of_nonneg_left (hbase j) (hnonneg m 0 j)
  have hlhs : ((M_abs ^ m) *ᵥ (α • ![ρ, 1])) 0 = α * ρ ^ (m + 1) := by
    rw [Matrix.mulVec_smul, hpow_eig m, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
      Matrix.cons_val_zero, pow_succ']
    ring
  exact ⟨hα_pos, hρ_gt, hlhs ▸ hmono⟩

/-- Asymptotic dominance of Laurent–Horner over companion-matrix Clenshaw iteration: for any
nonzero `x ∈ [-1, 1]` and positive radius `rc > 0`, for all sufficiently large degrees `n`, the
linear Laurent–Horner disc radius `(n + 1) * rc` is strictly smaller than the companion-matrix
interval Clenshaw output radius. -/
theorem laurentHornerDisc_rad_lt_clenshawMatrixIntervalEval_eventually
    {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) (hx0 : x ≠ 0) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ (c : ℕ → ℝ) {rc : ℝ} (hrc : 0 < rc),
      (laurentHornerDisc n (fun k ↦ RealInterval.ofMidRad (c k) rc hrc.le)
        (RealInterval.singleton x)
        (RealInterval.singleton_lo x ▸ hx.1)
        (RealInterval.singleton_hi x ▸ hx.2)).rad <
        (clenshawMatrixIntervalEval n (fun k ↦ RealInterval.ofMidRad (c k) rc hrc.le)
          (RealInterval.singleton x)).rad := by
  let ρ := |x| + Real.sqrt (x ^ 2 + 1)
  let α := Min.min ((4 * x ^ 2 + 1) / ρ) (2 * |x|)
  have h0 := entryAbs_clenshawCompanion_pow_exponential_lower hx0 0
  have hα_pos : 0 < α := h0.1
  have hρ_gt : 1 < ρ := h0.2.1
  have htend : Filter.Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) / (α * ρ ^ (n - 1)))
      Filter.atTop (nhds 0) := by
    have hpow : Filter.Tendsto (fun n : ℕ ↦ ((n : ℕ) : ℝ) / ρ ^ n) Filter.atTop (nhds 0) := by
      simpa only [pow_one] using tendsto_pow_const_div_const_pow_of_one_lt 1 hρ_gt
    have hpow_shift : Filter.Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) / ρ ^ (n + 1))
        Filter.atTop (nhds 0) :=
      hpow.comp (Filter.tendsto_add_atTop_nat 1)
    have hconst : Filter.Tendsto (fun n : ℕ ↦ (ρ ^ 2 / α) * (((n + 1 : ℕ) : ℝ) / ρ ^ (n + 1)))
        Filter.atTop (nhds 0) := by
      simpa using tendsto_const_nhds.mul hpow_shift
    have hev : ∀ᶠ n : ℕ in Filter.atTop,
        ((n + 1 : ℕ) : ℝ) / (α * ρ ^ (n - 1)) =
          (ρ ^ 2 / α) * (((n + 1 : ℕ) : ℝ) / ρ ^ (n + 1)) := by
      filter_upwards [Filter.eventually_ge_atTop 2] with n hn
      have hρ_ne : ρ ≠ 0 := (zero_lt_one.trans hρ_gt).ne'
      have hpow_eq : ρ ^ (n + 1) = ρ ^ 2 * ρ ^ (n - 1) := by
        rw [← pow_add, show 2 + (n - 1) = n + 1 by omega]
      rw [hpow_eq]
      field_simp [hρ_ne, hα_pos.ne']
    exact hconst.congr' (hev.mono fun n h ↦ h.symm)
  obtain ⟨N0, hN0⟩ := Filter.eventually_atTop.mp (htend.eventually (Iio_mem_nhds one_pos))
  refine ⟨max N0 2, fun n hn c rc hrc ↦ ?_⟩
  have hn2 : 2 ≤ n := le_trans (le_max_right _ _) hn
  have hnN0 : N0 ≤ n := le_trans (le_max_left _ _) hn
  have hlt1 : ((n + 1 : ℕ) : ℝ) / (α * ρ ^ (n - 1)) < 1 := hN0 n hnN0
  have hden_pos : 0 < α * ρ ^ (n - 1) := mul_pos hα_pos (pow_pos (zero_lt_one.trans hρ_gt) _)
  have hlt_mul : ((n + 1 : ℕ) : ℝ) < α * ρ ^ (n - 1) := (div_lt_one hden_pos).mp hlt1
  have hLH : (laurentHornerDisc n (fun k ↦ RealInterval.ofMidRad (c k) rc hrc.le)
      (RealInterval.singleton x)
      (RealInterval.singleton_lo x ▸ hx.1)
      (RealInterval.singleton_hi x ▸ hx.2)).rad = ((n + 1 : ℕ) : ℝ) * rc := by
    rw [rad_laurentHornerDisc_of_rad_zero n _ _ _ (RealInterval.rad_singleton x)]
    simp
  have hCM_exp := entryAbs_clenshawCompanion_pow_exponential_lower hx0 (n - 2)
  have hn_eq : n - 2 + 2 = n := by omega
  have hn_pred : n - 2 + 1 = n - 1 := by omega
  have hCM : rc * (α * ρ ^ (n - 1)) ≤
      (clenshawMatrixIntervalEval n (fun k ↦ RealInterval.ofMidRad (c k) rc hrc.le)
        (RealInterval.singleton x)).rad := by
    have hge := rad_clenshawMatrixIntervalEval_singleton_ge n
      (fun k _ ↦ RealInterval.rad_ofMidRad (c k) rc hrc.le) hrc.le x
    have hpow_ge : α * ρ ^ (n - 1) ≤
        ((Matrix.entryAbs (clenshawCompanion x) ^ n) *ᵥ ![1, 0]) 0 := by
      simpa only [hn_eq, hn_pred] using hCM_exp.2.2
    exact le_trans (mul_le_mul_of_nonneg_left hpow_ge hrc.le) hge
  have hstrict : ((n + 1 : ℕ) : ℝ) * rc < rc * (α * ρ ^ (n - 1)) := by
    rw [mul_comm rc]
    exact mul_lt_mul_of_pos_right hlt_mul hrc
  linarith [hLH, hCM, hstrict]

/-- Boundary advantage over eigenvalue-based Clenshaw: Laurent–Horner encloses `chebyshevSeries` on
all of `[-1, 1]` (including `x = ±1`) with exact radius `∑ k, (C k).rad`, whereas `clenshawEigVec`
is singular at `±1` and its Euclidean condition number `κ₂(V)` grows beyond every bound `B`
arbitrarily close to `±1`. -/
theorem laurentHorner_avoids_eigenvector_singularity (n : ℕ) (C : ℕ → RealInterval)
    (c : ℕ → ℝ) (hc : ∀ k ≤ n, (C k).mem (c k)) :
    (∀ {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1),
        (laurentHornerDisc n C (RealInterval.singleton x)
            (RealInterval.singleton_lo x ▸ hx.1)
            (RealInterval.singleton_hi x ▸ hx.2)).mem
          (chebyshevSeries (Finset.range (n + 1)) c x) ∧
        (laurentHornerDisc n C (RealInterval.singleton x)
            (RealInterval.singleton_lo x ▸ hx.1)
            (RealInterval.singleton_hi x ▸ hx.2)).rad =
          ∑ k ∈ Finset.range (n + 1), (C k).rad) ∧
      (¬ IsUnit (clenshawEigVec 1) ∧ ¬ IsUnit (clenshawEigVec (-1))) ∧
      (∀ B : ℝ, ∀ δ > 0, ∃ x ∈ Set.Ioo (1 - δ) 1, B < (clenshawEigVec x).l2CondNumber) := by
  refine ⟨fun hx ↦ ⟨mem_laurentHornerDisc _ _ ((RealInterval.mem_singleton _ _).mpr rfl) hc,
      rad_laurentHornerDisc_singleton n C hx⟩,
    ⟨not_isUnit_clenshawEigVec_one, not_isUnit_clenshawEigVec_neg_one⟩, ?_⟩
  intro B δ hδ
  have hev := (Filter.tendsto_atTop.mp tendsto_l2CondNumber_clenshawEigVec_one) (B + 1)
  have hmem : Set.Ioo (1 - δ) 1 ∈ nhdsWithin (1 : ℝ) (Set.Iio 1) :=
    Ioo_mem_nhdsLT (by linarith)
  obtain ⟨x, hB, hx_ioo⟩ := (hev.and hmem).exists
  exact ⟨x, hx_ioo, by linarith⟩

end RealAndComplex

/-! ### Section 5: Computable Fixed-Point Laurent–Horner and Kernel Certificates -/

/-- Computable fixed-point inverse Joukowski enclosure on `ScaledInterval` at scale `S > 0`.
Intersects `X` with `[-S, S]` (`[-1, 1]` at scale `S`) and encloses `√(1 - x ^ 2)` via
`ScaledInterval.sqrt?`. -/
def invJoukowskiScaled? (S : ℕ) (X : ScaledInterval) : Option ScaledComplexRect :=
  if S = 0 then none
  else
    let lo' := Max.max X.lo (-(S : ℤ))
    let hi' := Min.min X.hi (S : ℤ)
    if lo' ≤ hi' then
      let X' : ScaledInterval := ⟨lo', hi'⟩
      let radSq := (ScaledInterval.ofInt S 1).sub (X'.sq S)
      (radSq.sqrt? S).map fun imBox ↦ ⟨X', imBox⟩
    else none

/-- Definitional formula for `invJoukowskiScaled?`. -/
theorem invJoukowskiScaled?_def (S : ℕ) (X : ScaledInterval) :
    invJoukowskiScaled? S X =
      if S = 0 then none
      else
        let lo' := Max.max X.lo (-(S : ℤ))
        let hi' := Min.min X.hi (S : ℤ)
        if lo' ≤ hi' then
          let X' : ScaledInterval := ⟨lo', hi'⟩
          let radSq := (ScaledInterval.ofInt S 1).sub (X'.sq S)
          (radSq.sqrt? S).map fun imBox ↦ ⟨X', imBox⟩
        else none :=
  rfl

/-- Inclusion soundness of `invJoukowskiScaled?` at any positive scale `S`. -/
theorem mem_invJoukowskiScaled? {S : ℕ} (hS : 0 < S) {X : ScaledInterval}
    {Z : ScaledComplexRect} (hZ : invJoukowskiScaled? S X = some Z) {x : ℝ}
    (hxX : X.mem S x) (hx_icc : x ∈ Set.Icc (-1 : ℝ) 1) :
    Z.mem S (joukowskiUpperRoot x) := by
  unfold invJoukowskiScaled? at hZ
  have hS0 : S ≠ 0 := hS.ne'
  simp only [hS0, ↓reduceIte] at hZ
  split_ifs at hZ with hle
  rw [Option.map_eq_some_iff] at hZ
  obtain ⟨imBox, him, rfl⟩ := hZ
  have hS' : (0 : ℝ) < (S : ℝ) := Nat.cast_pos.mpr hS
  have hx' : (ScaledInterval.mk (Max.max X.lo (-(S : ℤ))) (Min.min X.hi (S : ℤ))).mem S x := by
    rw [ScaledInterval.mem_mk]
    constructor
    · rw [Int.cast_max, Int.cast_neg, Int.cast_natCast, ← max_div_div_right hS'.le, neg_div,
        div_self hS'.ne']
      exact max_le hxX.1 hx_icc.1
    · rw [Int.cast_min, Int.cast_natCast, ← min_div_div_right hS'.le, div_self hS'.ne']
      exact le_min hxX.2 hx_icc.2
  have him_mem := ScaledInterval.mem_sqrt? hS him
    (ScaledInterval.mem_sub (by simpa using ScaledInterval.mem_ofInt hS 1)
      (ScaledInterval.mem_sq hS hx'))
  rw [ScaledComplexRect.mem_mk, joukowskiUpperRoot_re, joukowskiUpperRoot_im]
  exact ⟨hx', him_mem⟩

/-- Computable fixed-point two-step Laurent–Horner evaluator on `ScaledInterval` at scale
`S > 0`. -/
def laurentHornerScaled? (S n : ℕ) (C : ℕ → ScaledInterval) (X : ScaledInterval) :
    Option ScaledInterval :=
  (invJoukowskiScaled? S X).map fun Z ↦
    (ScaledComplexRect.horner S n (fun k ↦ ScaledComplexRect.ofScaledInterval (C k)) Z).rePart

/-- Definitional formula for `laurentHornerScaled?`. -/
theorem laurentHornerScaled?_def (S n : ℕ) (C : ℕ → ScaledInterval) (X : ScaledInterval) :
    laurentHornerScaled? S n C X =
      (invJoukowskiScaled? S X).map fun Z ↦
        (ScaledComplexRect.horner S n
          (fun k ↦ ScaledComplexRect.ofScaledInterval (C k)) Z).rePart :=
  rfl

/-- Inclusion soundness of `laurentHornerScaled?` at any positive scale `S`, enclosing both
`chebyshevSeries (Finset.range (n + 1)) c x` and `clenshawEval n c x`. -/
theorem mem_laurentHornerScaled? {S : ℕ} (hS : 0 < S) {n : ℕ} {C : ℕ → ScaledInterval}
    {c : ℕ → ℝ} {X P : ScaledInterval} (hP : laurentHornerScaled? S n C X = some P)
    {x : ℝ} (hxX : X.mem S x) (hx_icc : x ∈ Set.Icc (-1 : ℝ) 1)
    (hc : ∀ k ≤ n, (C k).mem S (c k)) :
    P.mem S (chebyshevSeries (Finset.range (n + 1)) c x) ∧
      P.mem S (clenshawEval n c x) := by
  unfold laurentHornerScaled? at hP
  rw [Option.map_eq_some_iff] at hP
  obtain ⟨Z, hZ, rfl⟩ := hP
  have hmem : (ScaledComplexRect.horner S n
      (fun k ↦ ScaledComplexRect.ofScaledInterval (C k)) Z).rePart.mem S
      (chebyshevSeries (Finset.range (n + 1)) c x) := by
    rw [chebyshevSeries_eq_re_laurent_upperRoot n c hx_icc]
    exact ScaledComplexRect.mem_rePart
      (ScaledComplexRect.mem_horner hS (mem_invJoukowskiScaled? hS hZ hxX hx_icc)
        fun k hk ↦ ScaledComplexRect.mem_ofScaledInterval (hc k hk))
  exact ⟨hmem, by simpa only [clenshawEval_eq_chebyshevSeries] using hmem⟩

/-- Fixed-point scaled coefficients at scale `S = 1000` for the degree-3 Chebyshev expansion
`1 + 2 T_1(x) - T_2(x) + 3 T_3(x)`. -/
def deg3ScaledCoeffs : ℕ → ScaledInterval
  | 0 => ⟨1000, 1000⟩
  | 1 => ⟨2000, 2000⟩
  | 2 => ⟨-1000, -1000⟩
  | 3 => ⟨3000, 3000⟩
  | _ => ⟨0, 0⟩

private lemma deg3_exact_coeffs_mem :
    ∀ k ≤ 3, (deg3ScaledCoeffs k).mem 1000
      (if k = 0 then (1 : ℝ) else if k = 1 then 2
        else if k = 2 then -1 else if k = 3 then 3 else 0) := by
  intro k hk
  rcases k with _ | _ | _ | _ | k
  · norm_num [deg3ScaledCoeffs, ScaledInterval.mem_mk]
  · norm_num [deg3ScaledCoeffs, ScaledInterval.mem_mk]
  · norm_num [deg3ScaledCoeffs, ScaledInterval.mem_mk]
  · norm_num [deg3ScaledCoeffs, ScaledInterval.mem_mk]
  · omega

/-- Kernel-verified Laurent–Horner enclosure (`by decide`) for the degree-3 Chebyshev expansion
`1 + 2 T_1(x) - T_2(x) + 3 T_3(x)` at the interior point `x = 1 / 2`, certifying the enclosure
`[-0.508, -0.498]` around the exact value `-0.5`. -/
theorem laurentHornerScaled_half_cert :
    laurentHornerScaled? 1000 3 deg3ScaledCoeffs ⟨500, 500⟩ = some ⟨-508, -498⟩ ∧
      ((ScaledInterval.mk (-508) (-498)).mem 1000 (-(1 / 2 : ℝ))) := by
  have hdec : laurentHornerScaled? 1000 3 deg3ScaledCoeffs ⟨500, 500⟩ =
      some ⟨-508, -498⟩ := by
    decide
  have hmem := (mem_laurentHornerScaled? (by decide : 0 < 1000) hdec
    (x := (1 / 2 : ℝ)) (by norm_num) (by constructor <;> norm_num) deg3_exact_coeffs_mem).1
  have hval : chebyshevSeries (Finset.range 4)
      (fun k ↦
        if k = 0 then 1 else if k = 1 then 2 else if k = 2 then -1 else if k = 3 then 3 else 0)
      (1 / 2 : ℝ) = -(1 / 2 : ℝ) := by
    have h := (clenshawEval_deg_three_witness (1 / 2 : ℝ)).2.1
    norm_num at h
    exact h
  exact ⟨hdec, hval ▸ hmem⟩

/-- Kernel-verified exact Laurent–Horner enclosure (`by decide`) at the right boundary endpoint
`x = 1` (where `clenshawEigVec 1` is singular), certifying `5 ∈ [5, 5]`. -/
theorem laurentHornerScaled_one_cert :
    laurentHornerScaled? 1000 3 deg3ScaledCoeffs ⟨1000, 1000⟩ = some ⟨5000, 5000⟩ ∧
      ((ScaledInterval.mk 5000 5000).mem 1000 (5 : ℝ)) := by
  have hdec : laurentHornerScaled? 1000 3 deg3ScaledCoeffs ⟨1000, 1000⟩ =
      some ⟨5000, 5000⟩ := by
    decide
  have hmem := (mem_laurentHornerScaled? (by decide : 0 < 1000) hdec
    (x := (1 : ℝ)) (by norm_num) (by constructor <;> norm_num) deg3_exact_coeffs_mem).1
  have hval : chebyshevSeries (Finset.range 4)
      (fun k ↦
        if k = 0 then 1 else if k = 1 then 2 else if k = 2 then -1 else if k = 3 then 3 else 0)
      (1 : ℝ) = 5 := by
    have h := (clenshawEval_deg_three_witness (1 : ℝ)).2.1
    norm_num at h
    exact h
  exact ⟨hdec, hval ▸ hmem⟩

/-- Kernel-verified exact Laurent–Horner enclosure (`by decide`) at the left boundary endpoint
`x = -1` (where `clenshawEigVec (-1)` is singular), certifying `-5 ∈ [-5, -5]`. -/
theorem laurentHornerScaled_neg_one_cert :
    laurentHornerScaled? 1000 3 deg3ScaledCoeffs ⟨-1000, -1000⟩ = some ⟨-5000, -5000⟩ ∧
      ((ScaledInterval.mk (-5000) (-5000)).mem 1000 (-5 : ℝ)) := by
  have hdec : laurentHornerScaled? 1000 3 deg3ScaledCoeffs ⟨-1000, -1000⟩ =
      some ⟨-5000, -5000⟩ := by
    decide
  have hmem := (mem_laurentHornerScaled? (by decide : 0 < 1000) hdec
    (x := (-1 : ℝ)) (by norm_num) (by constructor <;> norm_num) deg3_exact_coeffs_mem).1
  have hval : chebyshevSeries (Finset.range 4)
      (fun k ↦
        if k = 0 then 1 else if k = 1 then 2 else if k = 2 then -1 else if k = 3 then 3 else 0)
      (-1 : ℝ) = -5 := by
    have h := (clenshawEval_deg_three_witness (-1 : ℝ)).2.1
    norm_num at h
    exact h
  exact ⟨hdec, hval ▸ hmem⟩

/-- Kernel-verified boundary-box Laurent–Horner enclosure (`by decide`) over `X = [0.999, 1.001]`
(intersected automatically with `[-1, 1]`), certifying `[4.973, 5.000]` for all
`x ∈ [0.999, 1]`. -/
theorem laurentHornerScaled_boundary_box_cert :
    laurentHornerScaled? 1000 3 deg3ScaledCoeffs ⟨999, 1001⟩ = some ⟨4973, 5000⟩ ∧
      ∀ {x : ℝ}, (ScaledInterval.mk 999 1001).mem 1000 x → x ∈ Set.Icc (-1 : ℝ) 1 →
        (ScaledInterval.mk 4973 5000).mem 1000 (chebyshevSeries (Finset.range 4)
          (fun k ↦
            if k = 0 then 1 else if k = 1 then 2 else if k = 2 then -1 else if k = 3 then 3 else 0)
          x) := by
  have hdec : laurentHornerScaled? 1000 3 deg3ScaledCoeffs ⟨999, 1001⟩ =
      some ⟨4973, 5000⟩ := by
    decide
  exact ⟨hdec, fun hx hx_icc ↦
    (mem_laurentHornerScaled? (by decide : 0 < 1000) hdec hx hx_icc deg3_exact_coeffs_mem).1⟩

end Papers.arxiv_2409_14952
