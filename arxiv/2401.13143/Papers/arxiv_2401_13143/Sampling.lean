module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Roman Vershynin, "Are most Boolean functions determined by low frequencies?", arXiv:2401.13143,
https://arxiv.org/abs/2401.13143 (2024-01-23). Original paper copyright (c) 2024 Roman
Vershynin, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import PaperLib.Probability.Concentration.MatrixBernstein.Classic

/-!
# Matrix Bernstein Concentration and Frame Sampling Theorems

Formalization of Section 2.2 ("Sampling") of Roman Vershynin,
"Are most Boolean functions determined by low frequencies?" (`arXiv:2401.13143`):

1. **Euclidean rank-one outer product and two-sided Loewner equivalence**:
   Rank-one outer product `BooleanCube.outerProd` of a vector `v : EuclideanSpace ℝ (Fin k)`
   with symmetry (`BooleanCube.outerProd_isSymm`), positive semidefiniteness
   (`BooleanCube.outerProd_posSemidef`), square formula (`BooleanCube.outerProd_sq`), Euclidean
   operator norm (`BooleanCube.l2_opNorm_outerProd`), quadratic form identity
   (`BooleanCube.dotProduct_outerProd_mulVec`), the two-sided Loewner sandwich equivalence
   `BooleanCube.isSymm_norm_sub_one_le_iff_loewner`, and the quadratic lower-bound transfer
   `BooleanCube.loewner_le_sum_outerProd_quadratic`.
2. **Matrix Bernstein inequality on `Fin k × Fin k`**:
   `BooleanCube.matrix_bernstein_fin` specializes `Matrix.matrix_bernstein_norm_eq` to
   independent, mean-zero, bounded symmetric `k × k` random matrices (`0 < k`).
3. **Rudelson sampling with independent Bernoulli selectors**:
   `BooleanCube.sampling_with_selectors` proves concentration of the empirical second-moment matrix
   `N⁻¹ • ∑ i, δ i ω • outerProd (x i)` within `[0.99 • 1, 1.01 • 1]` with probability at least
   `1 - (1 / 4) * k ^ (-10)` for `2 ≤ k`, `N ≤ K`, and `C * k * log k ≤ N`.
4. **Sampling without replacement (`IsUniformFintype` and `powersetCard`)**:
   `BooleanCube.sampling_without_replacement`,
   `BooleanCube.sampling_without_replacement_powersetCard`, and
   `BooleanCube.sampling_without_replacement_quadratic` prove concentration within
   `[0.9 • 1, 1.1 • 1]` and the corresponding uniform quadratic lower bound `0.9 * ‖b‖ ^ 2` with
   probability at least `1 - k ^ (-10)` for all `k : ℕ`, `N ≤ K`, and `C * k * log k ≤ N`, via
   `Matrix.matrix_bernstein_uniformSubset_norm` and `Matrix.matrix_bernstein_powersetCard_norm`.
5. **Non-vacuity witness on `Fin 2`**:
   `BooleanCube.sampling_witness_fin_two` constructs a non-diagonal `±1` isotropic frame in
   `EuclideanSpace ℝ (Fin 2)` and verifies its frame identity, norm bound, operator norms, and
   quadratic-form identities.

## Main declarations

- `BooleanCube.outerProd`, `BooleanCube.outerProd_def`, `BooleanCube.outerProd_apply`,
  `BooleanCube.outerProd_isSymm`, `BooleanCube.outerProd_posSemidef`,
  `BooleanCube.outerProd_sq`, `BooleanCube.l2_opNorm_outerProd`,
  `BooleanCube.dotProduct_outerProd_mulVec`, `BooleanCube.isSymm_norm_sub_one_le_iff_loewner`,
  `BooleanCube.loewner_le_sum_outerProd_quadratic`.
- `BooleanCube.matrix_bernstein_fin`.
- `BooleanCube.sampling_with_selectors`.
- `BooleanCube.sampling_without_replacement`,
  `BooleanCube.sampling_without_replacement_powersetCard`,
  `BooleanCube.sampling_without_replacement_quadratic`.
- `BooleanCube.sampling_witness_fin_two`.

## Source correspondence

All references are to `nonuniqueness-final.tex` (Section 2.2,
lines 288–426):
- Theorem `\label{thm: matrix Bernstein}` (lines 293–303): `BooleanCube.matrix_bernstein_fin`.
- Theorem `\label{thm: sampling with selectors}` (lines 307–320):
  `BooleanCube.sampling_with_selectors` (together with `BooleanCube.outerProd` and
  `BooleanCube.isSymm_norm_sub_one_le_iff_loewner`).
- Theorem `\label{thm: sampling without replacement}` (lines 366–379):
  `BooleanCube.sampling_without_replacement`,
  `BooleanCube.sampling_without_replacement_powersetCard`,
  `BooleanCube.sampling_without_replacement_quadratic`, and
  `BooleanCube.loewner_le_sum_outerProd_quadratic`.

## Formalization Notes

- In `\label{thm: sampling with selectors}` (`nonuniqueness-final.tex`, lines 307–320), the
  assumption `K ≥ N ≥ C * k * log k` becomes `N ≥ 0` at `k = 1` because `log 1 = 0`, whereas the
  failure probability bound `(1 / 4) * k ^ (-10) = 1 / 4` would still require concentration with
  probability at least `3 / 4`; `BooleanCube.sampling_with_selectors` adds the hypothesis `2 ≤ k`.
- In `\label{thm: sampling without replacement}` (`nonuniqueness-final.tex`, lines 366–379), the
  ambient bound `N ≤ K` is implicit in taking a subset `I ⊂ [K]` of cardinality `N` and is stated
  explicitly in `BooleanCube.sampling_without_replacement`,
  `BooleanCube.sampling_without_replacement_powersetCard`, and
  `BooleanCube.sampling_without_replacement_quadratic`.
- In the proof of `\label{thm: sampling with selectors}` (`nonuniqueness-final.tex`, lines 346 and
  354–355), the summation upper limit prints `N` instead of `K` when summing over the `K`
  independent selector terms; the formalization sums over `Fin K`.
-/

@[expose] public section

noncomputable section

namespace BooleanCube

open Finset MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal InnerProductSpace Matrix MatrixOrder
  Matrix.Norms.L2Operator RealInnerProductSpace

/-! ### 1. Euclidean Rank-One Outer Product and Two-Sided Loewner Equivalence -/

section OuterProduct

/-- Rank-one outer product matrix `v vᵀ` for a Euclidean vector `v : EuclideanSpace ℝ (Fin k)`. -/
def outerProd {k : ℕ} (v : EuclideanSpace ℝ (Fin k)) : Matrix (Fin k) (Fin k) ℝ :=
  Matrix.of fun i j ↦ v i * v j

/-- Definitional unfolding of `BooleanCube.outerProd`. -/
lemma outerProd_def {k : ℕ} (v : EuclideanSpace ℝ (Fin k)) :
    outerProd v = Matrix.of fun i j ↦ v i * v j :=
  rfl

/-- Entrywise evaluation of `BooleanCube.outerProd`. -/
@[simp, grind =]
lemma outerProd_apply {k : ℕ} (v : EuclideanSpace ℝ (Fin k)) (i j : Fin k) :
    outerProd v i j = v i * v j :=
  rfl

/-- The rank-one outer product `outerProd v` is symmetric. -/
theorem outerProd_isSymm {k : ℕ} (v : EuclideanSpace ℝ (Fin k)) : (outerProd v).IsSymm := by
  ext i j
  simp [mul_comm]

/-- Quadratic form evaluation of `outerProd v`:
`star u.ofLp ⬝ᵥ (outerProd v) *ᵥ u.ofLp = ⟪v, u⟫_ℝ ^ 2`. -/
theorem dotProduct_outerProd_mulVec {k : ℕ} (v u : EuclideanSpace ℝ (Fin k)) :
    star u.ofLp ⬝ᵥ (outerProd v) *ᵥ u.ofLp = ⟪v, u⟫_ℝ ^ 2 := by
  simp only [star_trivial, Matrix.mulVec, dotProduct, outerProd_apply,
    EuclideanSpace.inner_eq_star_dotProduct]
  calc
    ∑ i : Fin k, u.ofLp i * ∑ j : Fin k, v i * v j * u.ofLp j
        = ∑ i : Fin k, (u.ofLp i * v i) * ∑ j : Fin k, u.ofLp j * v j := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ by ring
    _ = (∑ i : Fin k, u.ofLp i * v i) * (∑ j : Fin k, u.ofLp j * v j) :=
          (Finset.sum_mul _ _ _).symm
    _ = (∑ i : Fin k, u.ofLp i * v i) ^ 2 := (sq _).symm

/-- The rank-one outer product `outerProd v` is positive semidefinite. -/
theorem outerProd_posSemidef {k : ℕ} (v : EuclideanSpace ℝ (Fin k)) :
    (outerProd v).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.isHermitian_iff_isSymm.mpr (outerProd_isSymm v)) fun u ↦ ?_
  have hq : star u ⬝ᵥ (outerProd v) *ᵥ u = ⟪v, WithLp.toLp 2 u⟫_ℝ ^ 2 :=
    dotProduct_outerProd_mulVec v (WithLp.toLp 2 u)
  rw [hq]
  exact sq_nonneg _

/-- Squaring `outerProd v` scales it by `‖v‖ ^ 2`. -/
theorem outerProd_sq {k : ℕ} (v : EuclideanSpace ℝ (Fin k)) :
    (outerProd v) ^ 2 = (‖v‖ ^ 2) • outerProd v := by
  ext i j
  rw [Matrix.smul_apply, smul_eq_mul, PiLp.norm_sq_eq_of_L2]
  simp_rw [Real.norm_eq_abs, sq_abs]
  simp only [sq, Matrix.mul_apply, outerProd_apply]
  calc
    ∑ m : Fin k, (v i * v m) * (v m * v j)
        = ∑ m : Fin k, (v m * v m) * (v i * v j) :=
          Finset.sum_congr rfl fun m _ ↦ by ring
    _ = (∑ m : Fin k, v m * v m) * (v i * v j) := (Finset.sum_mul _ _ _).symm

/-- The Euclidean operator norm of `outerProd v` equals `‖v‖ ^ 2`. -/
theorem l2_opNorm_outerProd {k : ℕ} (v : EuclideanSpace ℝ (Fin k)) :
    ‖outerProd v‖ = ‖v‖ ^ 2 := by
  by_cases h0 : ‖outerProd v‖ = 0
  · have hm0 : outerProd v = 0 := norm_eq_zero.mp h0
    have hv0 : v = 0 := by
      ext i
      have hii : v i * v i = 0 := by
        simpa only [outerProd_apply, Matrix.zero_apply] using
          congrFun (congrFun hm0 i) i
      exact mul_self_eq_zero.mp hii
    rw [h0, hv0, norm_zero, sq, mul_zero]
  · have hH : (outerProd v)ᴴ = outerProd v := by
      rw [Matrix.conjTranspose_eq_transpose_of_trivial, (outerProd_isSymm v).eq]
    have hmul : ‖outerProd v‖ * ‖outerProd v‖ = ‖v‖ ^ 2 * ‖outerProd v‖ := by
      calc
        ‖outerProd v‖ * ‖outerProd v‖
            = ‖(outerProd v)ᴴ * outerProd v‖ :=
              (Matrix.l2_opNorm_conjTranspose_mul_self (outerProd v)).symm
        _ = ‖(outerProd v) ^ 2‖ := by rw [hH, sq]
        _ = ‖(‖v‖ ^ 2) • outerProd v‖ := by rw [outerProd_sq]
        _ = ‖v‖ ^ 2 * ‖outerProd v‖ := by
              rw [norm_smul, Real.norm_of_nonneg (sq_nonneg _)]
    exact mul_right_cancel₀ h0 hmul

/-- On nonempty `d`, for real symmetric `A` and `δ : ℝ`, `‖A - 1‖ ≤ δ` if and only if
`(1 - δ) • 1 ≤ A ∧ A ≤ (1 + δ) • 1` in the Loewner order. -/
theorem isSymm_norm_sub_one_le_iff_loewner {d : Type*} [Fintype d] [DecidableEq d] [Nonempty d]
    {A : Matrix d d ℝ} (hA : A.IsSymm) (δ : ℝ) :
    ‖A - 1‖ ≤ δ ↔ (1 - δ) • (1 : Matrix d d ℝ) ≤ A ∧ A ≤ (1 + δ) • (1 : Matrix d d ℝ) := by
  have hsub : (A - 1).IsSymm := hA.sub Matrix.isSymm_one
  rw [hsub.norm_le_iff_lambdaMax_le, hsub.lambdaMax_le_iff_le_smul_one,
    hsub.neg.lambdaMax_le_iff_le_smul_one]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · rw [Matrix.le_iff] at h2 ⊢
      have heq : A - (1 - δ) • (1 : Matrix d d ℝ) = δ • 1 - -(A - 1) := by
        rw [sub_smul, one_smul]
        abel
      rwa [heq]
    · rw [Matrix.le_iff] at h1 ⊢
      have heq : (1 + δ) • (1 : Matrix d d ℝ) - A = δ • 1 - (A - 1) := by
        rw [add_smul, one_smul]
        abel
      rwa [heq]
  · rintro ⟨hlo, hhi⟩
    refine ⟨?_, ?_⟩
    · rw [Matrix.le_iff] at hhi ⊢
      have heq : δ • (1 : Matrix d d ℝ) - (A - 1) = (1 + δ) • 1 - A := by
        rw [add_smul, one_smul]
        abel
      rwa [heq]
    · rw [Matrix.le_iff] at hlo ⊢
      have heq : δ • (1 : Matrix d d ℝ) - -(A - 1) = A - (1 - δ) • 1 := by
        rw [sub_smul, one_smul]
        abel
      rwa [heq]

/-- Transfer from a Loewner lower bound `c • 1 ≤ N⁻¹ • ∑ i ∈ s, outerProd (x i)` to the explicit
quadratic-form lower bound `c * ‖b‖ ^ 2 ≤ N⁻¹ * ∑ i ∈ s, ⟪x i, b⟫_ℝ ^ 2`. -/
theorem loewner_le_sum_outerProd_quadratic {k K N : ℕ}
    (x : Fin K → EuclideanSpace ℝ (Fin k)) {s : Finset (Fin K)} {c : ℝ}
    (hs : c • (1 : Matrix (Fin k) (Fin k) ℝ) ≤ (N : ℝ)⁻¹ • ∑ i ∈ s, outerProd (x i))
    (b : EuclideanSpace ℝ (Fin k)) :
    c * ‖b‖ ^ 2 ≤ (N : ℝ)⁻¹ * ∑ i ∈ s, ⟪x i, b⟫_ℝ ^ 2 := by
  have hq := (Matrix.le_iff.mp hs).re_dotProduct_nonneg b.ofLp
  have hnorm : star b.ofLp ⬝ᵥ (1 : Matrix (Fin k) (Fin k) ℝ) *ᵥ b.ofLp = ‖b‖ ^ 2 := by
    have hbb := EuclideanSpace.inner_eq_star_dotProduct b b
    rw [real_inner_self_eq_norm_sq, dotProduct_comm] at hbb
    simpa only [Matrix.one_mulVec] using hbb.symm
  have hsum : star b.ofLp ⬝ᵥ (∑ i ∈ s, outerProd (x i)) *ᵥ b.ofLp =
      ∑ i ∈ s, ⟪x i, b⟫_ℝ ^ 2 := by
    rw [Matrix.sum_mulVec, dotProduct_sum]
    exact Finset.sum_congr rfl fun i _ ↦ dotProduct_outerProd_mulVec (x i) b
  simp only [RCLike.re_to_real, Matrix.sub_mulVec, Matrix.smul_mulVec,
    dotProduct_sub, dotProduct_smul, smul_eq_mul, hnorm, hsum, sub_nonneg] at hq
  exact hq

end OuterProduct

/-! ### 2. Matrix Bernstein Inequality on `Fin k × Fin k` -/

section MatrixBernsteinFin

/-- **Matrix Bernstein inequality** for finite sums of independent, mean-zero, bounded symmetric
`k × k` real random matrices (`0 < k`). -/
theorem matrix_bernstein_fin {k : ℕ} (hk : 0 < k) {ι Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {Z : ι → Ω → Matrix (Fin k) (Fin k) ℝ}
    (hZ_ind : iIndepFun Z μ) (hZ_meas : ∀ i, AEMeasurable (Z i) μ) {s : Finset ι}
    {M : ℝ} (hM : 0 ≤ M) (hZ_symm : ∀ i ∈ s, ∀ᵐ ω ∂μ, (Z i ω).IsSymm)
    (hZ_mean : ∀ i ∈ s, ∫ ω, Z i ω ∂μ = 0) (hZ_bdd : ∀ i ∈ s, ∀ᵐ ω ∂μ, ‖Z i ω‖ ≤ M)
    {t : ℝ} (ht : 0 ≤ t) :
    μ.real {ω | t ≤ ‖∑ i ∈ s, Z i ω‖} ≤
      2 * (k : ℝ) *
        Real.exp (-(t ^ 2 / 2) / (‖∑ i ∈ s, ∫ ω, (Z i ω) ^ 2 ∂μ‖ + M * t / 3)) := by
  let _ : Nonempty (Fin k) := Fin.pos_iff_nonempty.mp hk
  simpa only [Fintype.card_fin] using
    Matrix.matrix_bernstein_norm_eq hZ_ind hZ_meas hM hZ_symm hZ_mean hZ_bdd ht

end MatrixBernsteinFin

/-! ### 3. Rudelson Sampling Helpers and Main Theorems -/

section SamplingHelpers

private lemma isSymm_finsetSum_local {d ι : Type*} {s : Finset ι} {f : ι → Matrix d d ℝ}
    (hf : ∀ i ∈ s, (f i).IsSymm) : (∑ i ∈ s, f i).IsSymm := by
  classical
  induction s using Finset.induction with
  | empty => simp [Matrix.IsSymm]
  | @insert a s' ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s')).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma smul_le_smul_of_posSemidef {d : Type*} [Finite d] {A : Matrix d d ℝ}
    (hA : A.PosSemidef) {a b : ℝ} (hab : a ≤ b) : a • A ≤ b • A := by
  let _ : Fintype d := Fintype.ofFinite d
  rw [Matrix.le_iff, ← sub_smul]
  exact hA.smul (sub_nonneg.mpr hab)

private lemma matrix_sub_le_self_of_posSemidef {d : Type*} [Finite d] {A B : Matrix d d ℝ}
    (hB : B.PosSemidef) : A - B ≤ A := by
  let _ : Fintype d := Fintype.ofFinite d
  rw [Matrix.le_iff, sub_sub_cancel]
  exact hB

private lemma sum_outerProd_eq_smul_one_and_K_pos {k K : ℕ} (hk : 0 < k)
    (x : Fin K → EuclideanSpace ℝ (Fin k))
    (hx_iso : (K : ℝ)⁻¹ • ∑ i : Fin K, outerProd (x i) = 1) :
    0 < K ∧ ∑ i : Fin K, outerProd (x i) = (K : ℝ) • (1 : Matrix (Fin k) (Fin k) ℝ) := by
  have hK : 0 < K := by
    by_contra hK0
    have hKeq : K = 0 := Nat.eq_zero_of_not_pos hK0
    subst hKeq
    simp only [Nat.cast_zero, inv_zero, zero_smul] at hx_iso
    have h01 := congrFun (congrFun hx_iso ⟨0, hk⟩) ⟨0, hk⟩
    simp at h01
  have hK_ne : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'
  refine ⟨hK, ?_⟩
  calc
    ∑ i : Fin K, outerProd (x i)
        = (1 : ℝ) • ∑ i : Fin K, outerProd (x i) := (one_smul ℝ _).symm
    _ = ((K : ℝ) * (K : ℝ)⁻¹) • ∑ i : Fin K, outerProd (x i) := by
          rw [mul_inv_cancel₀ hK_ne]
    _ = (K : ℝ) • ((K : ℝ)⁻¹ • ∑ i : Fin K, outerProd (x i)) := mul_smul _ _ _
    _ = (K : ℝ) • (1 : Matrix (Fin k) (Fin k) ℝ) := by rw [hx_iso]

private lemma l2_opNorm_smul_one {k : ℕ} (hk : 0 < k) {c : ℝ} (hc : 0 ≤ c) :
    ‖c • (1 : Matrix (Fin k) (Fin k) ℝ)‖ = c := by
  let _ : Nonempty (Fin k) := Fin.pos_iff_nonempty.mp hk
  have h1 : ‖(1 : Matrix (Fin k) (Fin k) ℝ)‖ = 1 := by
    rw [← Matrix.PosDef.one.posSemidef.lambdaMax_eq_norm, Matrix.lambdaMax_one]
  rw [norm_smul, Real.norm_of_nonneg hc, h1, mul_one]

private lemma norm_sq_le_hundred_mul {k : ℕ} {v : EuclideanSpace ℝ (Fin k)}
    (hv : ‖v‖ ≤ 10 * Real.sqrt k) : ‖v‖ ^ 2 ≤ 100 * (k : ℝ) := by
  calc
    ‖v‖ ^ 2 ≤ (10 * Real.sqrt k) ^ 2 := pow_le_pow_left₀ (norm_nonneg v) hv 2
    _ = 100 * (Real.sqrt k) ^ 2 := by ring
    _ = 100 * (k : ℝ) := by rw [Real.sq_sqrt (Nat.cast_nonneg k)]

private lemma probReal_compl_le_of_subset {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {G B : Set Ω} (hGB : Gᶜ ⊆ B) {p : ℝ} (hp : μ.real B ≤ p) :
    1 - p ≤ μ.real G := by
  have h1 : (1 : ℝ) ≤ μ.real G + μ.real Gᶜ := by
    calc
      (1 : ℝ) = μ.real Set.univ := probReal_univ.symm
      _ = μ.real (G ∪ Gᶜ) := by rw [Set.union_compl_self]
      _ ≤ μ.real G + μ.real Gᶜ := measureReal_union_le G Gᶜ
  have h2 : μ.real Gᶜ ≤ p := (measureReal_mono hGB).trans hp
  linarith

private lemma two_mul_card_mul_exp_le_zpow {k : ℕ} (hk2 : 2 ≤ k) {m : ℕ} {a : ℝ}
    (ha : ((11 + m : ℕ) : ℝ) * Real.log k ≤ a) :
    2 * (k : ℝ) * Real.exp (-a) ≤ (2 : ℝ) ^ (1 - (m : ℤ)) * (k : ℝ) ^ (-10 : ℤ) := by
  have hk_pos : 0 < k := by omega
  have hk_rpos : (0 : ℝ) < k := Nat.cast_pos.mpr hk_pos
  have hk_ne : (k : ℝ) ≠ 0 := hk_rpos.ne'
  have hexp : Real.exp (-a) ≤ (k : ℝ) ^ (-(11 + m : ℤ)) := by
    calc
      Real.exp (-a) ≤ Real.exp (-(((11 + m : ℕ) : ℝ) * Real.log k)) :=
        Real.exp_le_exp.mpr (neg_le_neg ha)
      _ = (Real.exp (((11 + m : ℕ) : ℝ) * Real.log k))⁻¹ := Real.exp_neg _
      _ = (Real.exp (Real.log k) ^ (11 + m))⁻¹ := by rw [Real.exp_nat_mul]
      _ = ((k : ℝ) ^ (11 + m))⁻¹ := by rw [Real.exp_log hk_rpos]
      _ = (k : ℝ) ^ (-(11 + m : ℤ)) := by
        rw [← zpow_natCast (k : ℝ) (11 + m), ← zpow_neg]
        congr 1
  have h2_le_k : (2 : ℝ) ^ m ≤ (k : ℝ) ^ m :=
    pow_le_pow_left₀ zero_le_two (by exact_mod_cast hk2) m
  have hkm_le : (k : ℝ) ^ (-(m : ℤ)) ≤ (2 : ℝ) ^ (-(m : ℤ)) := by
    rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
    exact inv_anti₀ (pow_pos zero_lt_two m) h2_le_k
  have hpow_split : (k : ℝ) * (k : ℝ) ^ (-(11 + m : ℤ)) =
      (k : ℝ) ^ (-(m : ℤ)) * (k : ℝ) ^ (-10 : ℤ) := by
    nth_rw 1 [← zpow_one (k : ℝ)]
    rw [← zpow_add₀ hk_ne, ← zpow_add₀ hk_ne]
    congr 1
    omega
  have h2_split : (2 : ℝ) * (2 : ℝ) ^ (-(m : ℤ)) = (2 : ℝ) ^ (1 - (m : ℤ)) := by
    nth_rw 1 [← zpow_one (2 : ℝ)]
    rw [← zpow_add₀ (two_ne_zero : (2 : ℝ) ≠ 0), sub_eq_add_neg]
  calc
    2 * (k : ℝ) * Real.exp (-a)
        ≤ 2 * (k : ℝ) * (k : ℝ) ^ (-(11 + m : ℤ)) := by gcongr
    _ = 2 * ((k : ℝ) * (k : ℝ) ^ (-(11 + m : ℤ))) := by ring
    _ = 2 * ((k : ℝ) ^ (-(m : ℤ)) * (k : ℝ) ^ (-10 : ℤ)) := by rw [hpow_split]
    _ ≤ 2 * ((2 : ℝ) ^ (-(m : ℤ)) * (k : ℝ) ^ (-10 : ℤ)) := by gcongr
    _ = (2 : ℝ) ^ (1 - (m : ℤ)) * (k : ℝ) ^ (-10 : ℤ) := by
          rw [← mul_assoc, h2_split]

private lemma withoutReplacement_matrix_bounds {k K N : ℕ} (hk2 : 2 ≤ k)
    (x : Fin K → EuclideanSpace ℝ (Fin k))
    (hx_iso : (K : ℝ)⁻¹ • ∑ i : Fin K, outerProd (x i) = 1)
    (hx_norm : ∀ i : Fin K, ‖x i‖ ≤ 10 * Real.sqrt k) :
    let X : Fin K → Matrix (Fin k) (Fin k) ℝ := fun i ↦ outerProd (x i) - 1
    (∀ i : Fin K, (X i).IsSymm) ∧ ∑ i : Fin K, X i = 0 ∧
      (∀ i : Fin K, ‖X i‖ ≤ 100 * (k : ℝ)) ∧
      ((N : ℝ) / K) • ∑ i : Fin K, (X i) ^ 2 ≤
        (100 * (k : ℝ) * N) • (1 : Matrix (Fin k) (Fin k) ℝ) := by
  intro X
  have hk_pos : 0 < k := by omega
  let _ : Nonempty (Fin k) := Fin.pos_iff_nonempty.mp hk_pos
  obtain ⟨hK_pos, hsum_outer⟩ := sum_outerProd_eq_smul_one_and_K_pos hk_pos x hx_iso
  have hK_rpos : (0 : ℝ) < K := Nat.cast_pos.mpr hK_pos
  have hX_symm : ∀ i : Fin K, (X i).IsSymm := fun i ↦
    (outerProd_isSymm (x i)).sub Matrix.isSymm_one
  have hX_sum : ∑ i : Fin K, X i = 0 := by
    simp only [X, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      ← Nat.cast_smul_eq_nsmul ℝ, hsum_outer, sub_self]
  have h100_ge_one : (1 : ℝ) ≤ 100 * (k : ℝ) := by
    have : (2 : ℝ) ≤ k := by exact_mod_cast hk2
    linarith
  have hX_bdd : ∀ i : Fin K, ‖X i‖ ≤ 100 * (k : ℝ) := fun i ↦ by
    rw [(hX_symm i).norm_le_iff_lambdaMax_le,
      (hX_symm i).lambdaMax_le_iff_le_smul_one,
      (hX_symm i).neg.lambdaMax_le_iff_le_smul_one]
    refine ⟨?_, ?_⟩
    · have hsub : outerProd (x i) - 1 ≤ outerProd (x i) :=
        matrix_sub_le_self_of_posSemidef Matrix.PosDef.one.posSemidef
      have hlam : outerProd (x i) ≤ ‖outerProd (x i)‖ • (1 : Matrix (Fin k) (Fin k) ℝ) :=
        ((outerProd_isSymm (x i)).lambdaMax_le_iff_le_smul_one _).mp
          (outerProd_isSymm (x i)).lambdaMax_le_norm
      have hnorm_le : ‖outerProd (x i)‖ • (1 : Matrix (Fin k) (Fin k) ℝ) ≤
          (100 * (k : ℝ)) • 1 := by
        refine smul_le_smul_of_posSemidef Matrix.PosDef.one.posSemidef ?_
        rw [l2_opNorm_outerProd]
        exact norm_sq_le_hundred_mul (hx_norm i)
      exact hsub.trans (hlam.trans hnorm_le)
    · have hneg : -(outerProd (x i) - 1) = 1 - outerProd (x i) := by abel
      rw [hneg]
      have hsub : (1 : Matrix (Fin k) (Fin k) ℝ) - outerProd (x i) ≤ 1 :=
        matrix_sub_le_self_of_posSemidef (outerProd_posSemidef (x i))
      have hsmul : (1 : Matrix (Fin k) (Fin k) ℝ) ≤ (100 * (k : ℝ)) • 1 := by
        simpa only [one_smul] using
          smul_le_smul_of_posSemidef (Matrix.PosDef.one (n := Fin k) (R := ℝ)).posSemidef
            h100_ge_one
      exact hsub.trans hsmul
  have hsum_sq_le :
      ∑ i : Fin K, (X i) ^ 2 ≤ (100 * (k : ℝ) * K) • (1 : Matrix (Fin k) (Fin k) ℝ) := by
    have hsq_eq (i : Fin K) :
        (X i) ^ 2 = (outerProd (x i)) ^ 2 - (2 : ℝ) • outerProd (x i) + 1 := by
      simp only [X, sq, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
        two_smul]
      abel
    have hsum_sq : ∑ i : Fin K, (X i) ^ 2 =
        (∑ i : Fin K, (outerProd (x i)) ^ 2) - (K : ℝ) • (1 : Matrix (Fin k) (Fin k) ℝ) := by
      simp_rw [hsq_eq, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.smul_sum,
        hsum_outer, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
      rw [sub_add, ← sub_smul, show (2 : ℝ) * (K : ℝ) - (K : ℝ) = (K : ℝ) by ring]
    have h1 : ∑ i : Fin K, (X i) ^ 2 ≤ ∑ i : Fin K, (outerProd (x i)) ^ 2 := by
      rw [hsum_sq]
      exact matrix_sub_le_self_of_posSemidef (Matrix.PosDef.one.posSemidef.smul hK_rpos.le)
    have h2 : ∑ i : Fin K, (outerProd (x i)) ^ 2 ≤
        (100 * (k : ℝ) * K) • (1 : Matrix (Fin k) (Fin k) ℝ) := by
      calc
        ∑ i : Fin K, (outerProd (x i)) ^ 2
            = ∑ i : Fin K, (‖x i‖ ^ 2) • outerProd (x i) := by
              refine Finset.sum_congr rfl fun i _ ↦ outerProd_sq (x i)
        _ ≤ ∑ i : Fin K, (100 * (k : ℝ)) • outerProd (x i) :=
              Finset.sum_le_sum fun i _ ↦
                smul_le_smul_of_posSemidef (outerProd_posSemidef (x i))
                  (norm_sq_le_hundred_mul (hx_norm i))
        _ = (100 * (k : ℝ)) • ∑ i : Fin K, outerProd (x i) := Finset.smul_sum.symm
        _ = (100 * (k : ℝ)) • ((K : ℝ) • 1) := by rw [hsum_outer]
        _ = (100 * (k : ℝ) * K) • 1 := smul_smul _ _ _
    exact h1.trans h2
  have hV_le : ((N : ℝ) / K) • ∑ i : Fin K, (X i) ^ 2 ≤
      (100 * (k : ℝ) * N) • (1 : Matrix (Fin k) (Fin k) ℝ) := by
    have hdiff : ((N : ℝ) / K) • ((100 * (k : ℝ) * K) • (1 : Matrix (Fin k) (Fin k) ℝ)) =
        (100 * (k : ℝ) * N) • 1 := by
      rw [smul_smul]
      congr 1
      field_simp [hK_rpos.ne']
    rw [← hdiff, Matrix.le_iff, ← smul_sub]
    exact (Matrix.le_iff.mp hsum_sq_le).smul (by positivity)
  exact ⟨hX_symm, hX_sum, hX_bdd, hV_le⟩

private lemma withoutReplacement_tail_exp_le {k N : ℕ} (hk2 : 2 ≤ k)
    (hN_lb : (300000 : ℝ) * k * Real.log k ≤ N) :
    0 < N ∧
      2 * (k : ℝ) * Real.exp (-((0.1 * N) ^ 2 / 2) /
          (‖(100 * (k : ℝ) * N) • (1 : Matrix (Fin k) (Fin k) ℝ)‖ +
            100 * (k : ℝ) * (0.1 * N) / 3)) ≤
        (k : ℝ) ^ (-10 : ℤ) := by
  have hk_pos : 0 < k := by omega
  have hlog_pos : 0 < Real.log (k : ℝ) := Real.log_pos (by exact_mod_cast hk2)
  have hN_rpos : (0 : ℝ) < N := lt_of_lt_of_le (by positivity) hN_lb
  have hN_pos : 0 < N := Nat.cast_pos.mp hN_rpos
  have hk_rpos : (0 : ℝ) < k := Nat.cast_pos.mpr hk_pos
  have hV_norm : ‖(100 * (k : ℝ) * N) • (1 : Matrix (Fin k) (Fin k) ℝ)‖ = 100 * (k : ℝ) * N :=
    l2_opNorm_smul_one hk_pos (by positivity)
  have h_exp_eq :
      ((0.1 * (N : ℝ)) ^ 2 / 2) /
          (‖(100 * (k : ℝ) * N) • (1 : Matrix (Fin k) (Fin k) ℝ)‖ +
            100 * (k : ℝ) * (0.1 * N) / 3) =
        (3 * (N : ℝ)) / (62000 * k) := by
    rw [hV_norm]
    field_simp [hk_rpos.ne', hN_rpos.ne']
    norm_num
  have h_lb : ((11 + 1 : ℕ) : ℝ) * Real.log k ≤ (3 * (N : ℝ)) / (62000 * k) := by
    have hmul : (744000 : ℝ) * k * Real.log k ≤ 3 * (N : ℝ) := by
      have h1 : (744000 : ℝ) ≤ 3 * 300000 := by norm_num
      calc
        (744000 : ℝ) * k * Real.log k ≤ (3 * 300000) * k * Real.log k := by gcongr
        _ = 3 * (300000 * k * Real.log k) := by ring
        _ ≤ 3 * (N : ℝ) := by gcongr
    rw [le_div_iff₀ (by positivity)]
    calc
      ((11 + 1 : ℕ) : ℝ) * Real.log k * (62000 * k)
          = 744000 * k * Real.log k := by norm_num; ring
      _ ≤ 3 * (N : ℝ) := hmul
  refine ⟨hN_pos, ?_⟩
  rw [neg_div, h_exp_eq]
  simpa using two_mul_card_mul_exp_le_zpow hk2 h_lb

private lemma withoutReplacement_good_event_compl_mem {k K N : ℕ} (hk_pos : 0 < k) (hN_pos : 0 < N)
    (x : Fin K → EuclideanSpace ℝ (Fin k)) {s : Finset (Fin K)} (hs_card : s.card = N)
    (hs_not : ¬ ((0.9 : ℝ) • (1 : Matrix (Fin k) (Fin k) ℝ) ≤
        (N : ℝ)⁻¹ • ∑ i ∈ s, outerProd (x i) ∧
      (N : ℝ)⁻¹ • ∑ i ∈ s, outerProd (x i) ≤
        (1.1 : ℝ) • (1 : Matrix (Fin k) (Fin k) ℝ))) :
    0.1 * (N : ℝ) ≤ ‖∑ i ∈ s, (outerProd (x i) - 1)‖ := by
  let _ : Nonempty (Fin k) := Fin.pos_iff_nonempty.mp hk_pos
  have hN_rpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN_pos
  let A : Matrix (Fin k) (Fin k) ℝ := (N : ℝ)⁻¹ • ∑ i ∈ s, outerProd (x i)
  have hA_symm : A.IsSymm :=
    (isSymm_finsetSum_local fun i _ ↦ outerProd_isSymm (x i)).smul _
  have hiff := isSymm_norm_sub_one_le_iff_loewner hA_symm (0.1 : ℝ)
  have h09 : (1 : ℝ) - 0.1 = 0.9 := by norm_num
  have h11 : (1 : ℝ) + 0.1 = 1.1 := by norm_num
  rw [h09, h11] at hiff
  have hnorm_gt : 0.1 < ‖A - 1‖ := lt_of_not_ge fun hle ↦ hs_not (hiff.mp hle)
  have hsum_eq : (N : ℝ)⁻¹ • ∑ i ∈ s, (outerProd (x i) - 1) = A - 1 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, hs_card, ← Nat.cast_smul_eq_nsmul ℝ,
      smul_sub, smul_smul, inv_mul_cancel₀ hN_rpos.ne', one_smul]
  have hnorm_eq : ‖A - 1‖ = (N : ℝ)⁻¹ * ‖∑ i ∈ s, (outerProd (x i) - 1)‖ := by
    rw [← hsum_eq, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hN_rpos.le)]
  rw [hnorm_eq] at hnorm_gt
  have hmul : 0.1 * (N : ℝ) < ‖∑ i ∈ s, (outerProd (x i) - 1)‖ := by
    calc
      0.1 * (N : ℝ) < ((N : ℝ)⁻¹ * ‖∑ i ∈ s, (outerProd (x i) - 1)‖) * N :=
        mul_lt_mul_of_pos_right hnorm_gt hN_rpos
      _ = ‖∑ i ∈ s, (outerProd (x i) - 1)‖ := by
        rw [mul_assoc, mul_comm _ (N : ℝ), ← mul_assoc, inv_mul_cancel₀ hN_rpos.ne', one_mul]
  exact hmul.le

end SamplingHelpers

/-! ### 4. Sampling With Independent Selectors and Without Replacement -/

section SamplingTheorems

/-- **Sampling with independent Bernoulli selectors** (Rudelson–Vershynin): if `x : Fin K → ℝ^k`
(`2 ≤ k`) forms an isotropic frame `K⁻¹ ∑ i, x_i x_iᵀ = I` with `‖x_i‖ ≤ 10√k`, and `δ_i` are
independent `{0, 1}`-valued selectors with mean `N / K`, where `N ≤ K` and `N ≥ C k log k`, then
the empirical second-moment matrix `N⁻¹ ∑ i, δ_i x_i x_iᵀ` lies within `[0.99 I, 1.01 I]` with
probability at least `1 - (1 / 4) k ^ (-10)`. -/
theorem sampling_with_selectors :
    ∃ C : ℝ, 0 < C ∧
      ∀ (k K N : ℕ), 2 ≤ k → N ≤ K → C * k * Real.log k ≤ N →
        ∀ (x : Fin K → EuclideanSpace ℝ (Fin k)),
          ((K : ℝ)⁻¹ • ∑ i : Fin K, outerProd (x i) = 1) →
          (∀ i : Fin K, ‖x i‖ ≤ 10 * Real.sqrt k) →
          ∀ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
            (δ : Fin K → Ω → ℝ),
            ProbabilityTheory.iIndepFun δ μ →
            (∀ i, AEMeasurable (δ i) μ) →
            (∀ i, ∀ᵐ ω ∂μ, δ i ω = 0 ∨ δ i ω = 1) →
            (∀ i, ∫ ω, δ i ω ∂μ = (N : ℝ) / K) →
            1 - (1 / 4 : ℝ) * (k : ℝ) ^ (-10 : ℤ) ≤
              μ.real {ω |
                (0.99 : ℝ) • (1 : Matrix (Fin k) (Fin k) ℝ) ≤
                  (N : ℝ)⁻¹ • ∑ i : Fin K, δ i ω • outerProd (x i) ∧
                (N : ℝ)⁻¹ • ∑ i : Fin K, δ i ω • outerProd (x i) ≤
                  (1.01 : ℝ) • (1 : Matrix (Fin k) (Fin k) ℝ)} := by
  refine ⟨30000000, by norm_num, fun k K N hk2 hNK hN_lb x hx_iso hx_norm Ω _ μ _ δ hδ_ind
      hδ_meas hδ_01 hδ_mean ↦ ?_⟩
  have hk_pos : 0 < k := by omega
  let _ : Nonempty (Fin k) := Fin.pos_iff_nonempty.mp hk_pos
  have hlog_pos : 0 < Real.log (k : ℝ) := Real.log_pos (by exact_mod_cast hk2)
  have hN_rpos : (0 : ℝ) < N := lt_of_lt_of_le (by positivity) hN_lb
  have hk_rpos : (0 : ℝ) < k := Nat.cast_pos.mpr hk_pos
  obtain ⟨hK_pos, hsum_outer⟩ := sum_outerProd_eq_smul_one_and_K_pos hk_pos x hx_iso
  have hK_rpos : (0 : ℝ) < K := Nat.cast_pos.mpr hK_pos
  set d : ℝ := (N : ℝ) / K
  have hd0 : 0 ≤ d := by positivity
  have hd1 : d ≤ 1 := (div_le_one hK_rpos).mpr (Nat.cast_le.mpr hNK)
  let Z : Fin K → Ω → Matrix (Fin k) (Fin k) ℝ := fun i ω ↦ (δ i ω - d) • outerProd (x i)
  have hZ_ind : iIndepFun Z μ := by
    refine hδ_ind.comp (fun i t ↦ (t - d) • outerProd (x i)) fun i ↦ ?_
    exact ((continuous_id.sub continuous_const).smul continuous_const).measurable
  have hZ_meas : ∀ i, AEMeasurable (Z i) μ := fun i ↦
    ((continuous_id.sub continuous_const).smul continuous_const).measurable.comp_aemeasurable
      (hδ_meas i)
  have hZ_symm : ∀ i ∈ (Finset.univ : Finset (Fin K)), ∀ᵐ ω ∂μ, (Z i ω).IsSymm := fun i _ ↦
    Filter.Eventually.of_forall fun ω ↦ (outerProd_isSymm (x i)).smul _
  have hδ_int (i : Fin K) : Integrable (δ i) μ := by
    refine Integrable.of_mem_Icc 0 1 (hδ_meas i) ?_
    filter_upwards [hδ_01 i] with ω hω
    rcases hω with h0 | h1 <;> simp [*]
  have hZ_mean : ∀ i ∈ (Finset.univ : Finset (Fin K)), ∫ ω, Z i ω ∂μ = 0 := fun i _ ↦ by
    have hmean_sub : ∫ ω, (δ i ω - d) ∂μ = 0 := by
      rw [integral_sub (hδ_int i) (integrable_const d), hδ_mean i, integral_const,
        probReal_univ, one_smul, sub_self]
    change ∫ ω, (δ i ω - d) • outerProd (x i) ∂μ = 0
    rw [integral_smul_const, hmean_sub, zero_smul]
  have hZ_bdd : ∀ i ∈ (Finset.univ : Finset (Fin K)), ∀ᵐ ω ∂μ, ‖Z i ω‖ ≤ 100 * (k : ℝ) :=
    fun i _ ↦ by
      filter_upwards [hδ_01 i] with ω hω
      have hcoef : |δ i ω - d| ≤ 1 := by
        rcases hω with h0 | h1
        · rw [h0, zero_sub, abs_neg, abs_of_nonneg hd0]
          exact hd1
        · rw [h1, abs_of_nonneg (sub_nonneg.mpr hd1)]
          linarith
      calc
        ‖Z i ω‖ = |δ i ω - d| * ‖outerProd (x i)‖ := by
          rw [norm_smul, Real.norm_eq_abs]
        _ ≤ 1 * (100 * (k : ℝ)) := by
          gcongr
          rw [l2_opNorm_outerProd]
          exact norm_sq_le_hundred_mul (hx_norm i)
        _ = 100 * (k : ℝ) := one_mul _
  let V : Matrix (Fin k) (Fin k) ℝ := (100 * (k : ℝ) * N) • 1
  have hV_le : ∑ i ∈ (Finset.univ : Finset (Fin K)), ∫ ω, (Z i ω) ^ 2 ∂μ ≤ V := by
    have hterm (i : Fin K) :
        ∫ ω, (Z i ω) ^ 2 ∂μ ≤ (d * (100 * (k : ℝ))) • outerProd (x i) := by
      have hsq_eq (ω : Ω) :
          (Z i ω) ^ 2 = ((δ i ω - d) ^ 2 * ‖x i‖ ^ 2) • outerProd (x i) := by
        calc
          (Z i ω) ^ 2 = ((δ i ω - d) • outerProd (x i)) * ((δ i ω - d) • outerProd (x i)) :=
            sq _
          _ = ((δ i ω - d) * (δ i ω - d)) • (outerProd (x i) * outerProd (x i)) :=
            smul_mul_smul_comm _ _ _ _
          _ = ((δ i ω - d) ^ 2) • (outerProd (x i) ^ 2) := by rw [← sq, ← sq]
          _ = ((δ i ω - d) ^ 2) • ((‖x i‖ ^ 2) • outerProd (x i)) := by rw [outerProd_sq]
          _ = ((δ i ω - d) ^ 2 * ‖x i‖ ^ 2) • outerProd (x i) := smul_smul _ _ _
      simp_rw [hsq_eq, integral_smul_const]
      have hvar_eq : (fun ω ↦ (δ i ω - d) ^ 2 * ‖x i‖ ^ 2) =ᶠ[ae μ]
          fun ω ↦ ((1 - 2 * d) * δ i ω + d ^ 2) * ‖x i‖ ^ 2 := by
        filter_upwards [hδ_01 i] with ω hω
        rcases hω with h0 | h1
        · rw [h0]
          ring
        · rw [h1]
          ring
      have hvar_int : ∫ ω, (δ i ω - d) ^ 2 * ‖x i‖ ^ 2 ∂μ =
          d * (1 - d) * ‖x i‖ ^ 2 := by
        rw [integral_congr_ae hvar_eq, integral_mul_const,
          integral_add ((hδ_int i).const_mul _) (integrable_const _),
          integral_const_mul, hδ_mean i, integral_const, probReal_univ, one_smul]
        ring
      have hcoef_le : ∫ ω, (δ i ω - d) ^ 2 * ‖x i‖ ^ 2 ∂μ ≤ d * (100 * (k : ℝ)) := by
        rw [hvar_int]
        calc
          d * (1 - d) * ‖x i‖ ^ 2 ≤ d * 1 * (100 * (k : ℝ)) := by
            gcongr
            · linarith
            · exact norm_sq_le_hundred_mul (hx_norm i)
          _ = d * (100 * (k : ℝ)) := by ring
      exact smul_le_smul_of_posSemidef (outerProd_posSemidef (x i)) hcoef_le
    calc
      ∑ i ∈ (Finset.univ : Finset (Fin K)), ∫ ω, (Z i ω) ^ 2 ∂μ
          ≤ ∑ i : Fin K, (d * (100 * (k : ℝ))) • outerProd (x i) :=
            Finset.sum_le_sum fun i _ ↦ hterm i
      _ = (d * (100 * (k : ℝ))) • ∑ i : Fin K, outerProd (x i) := Finset.smul_sum.symm
      _ = (d * (100 * (k : ℝ))) • ((K : ℝ) • 1) := by rw [hsum_outer]
      _ = V := by
            rw [smul_smul]
            congr 1
            dsimp only [d]
            field_simp [hK_rpos.ne']
  have hbern := Matrix.matrix_bernstein_norm hZ_ind hZ_meas (by positivity : 0 ≤ 100 * (k : ℝ))
    hZ_symm hZ_mean hZ_bdd hV_le (by positivity : 0 ≤ 0.01 * (N : ℝ))
  have hV_norm : ‖V‖ = 100 * (k : ℝ) * N := l2_opNorm_smul_one hk_pos (by positivity)
  have hexp_eq :
      ((0.01 * (N : ℝ)) ^ 2 / 2) / (‖V‖ + 100 * (k : ℝ) * (0.01 * N) / 3) =
        (3 * (N : ℝ)) / (6020000 * k) := by
    rw [hV_norm]
    field_simp [hk_rpos.ne', hN_rpos.ne']
    norm_num
  have h_lb : ((11 + 3 : ℕ) : ℝ) * Real.log k ≤ (3 * (N : ℝ)) / (6020000 * k) := by
    have hmul : (84280000 : ℝ) * k * Real.log k ≤ 3 * (N : ℝ) := by
      have h1 : (84280000 : ℝ) ≤ 3 * 30000000 := by norm_num
      calc
        (84280000 : ℝ) * k * Real.log k ≤ (3 * 30000000) * k * Real.log k := by gcongr
        _ = 3 * (30000000 * k * Real.log k) := by ring
        _ ≤ 3 * (N : ℝ) := by gcongr
    rw [le_div_iff₀ (by positivity)]
    calc
      ((11 + 3 : ℕ) : ℝ) * Real.log k * (6020000 * k)
          = 84280000 * k * Real.log k := by norm_num; ring
      _ ≤ 3 * (N : ℝ) := hmul
  have htail_le :
      μ.real {ω | 0.01 * (N : ℝ) ≤ ‖∑ i ∈ (Finset.univ : Finset (Fin K)), Z i ω‖} ≤
        (1 / 4 : ℝ) * (k : ℝ) ^ (-10 : ℤ) := by
    refine hbern.trans ?_
    rw [Fintype.card_fin, neg_div, hexp_eq]
    have hpow := two_mul_card_mul_exp_le_zpow hk2 h_lb
    have h23 : (2 : ℝ) ^ (1 - ((3 : ℕ) : ℤ)) = (1 / 4 : ℝ) := by norm_num
    rwa [h23] at hpow
  let G : Set Ω := {ω |
    (0.99 : ℝ) • (1 : Matrix (Fin k) (Fin k) ℝ) ≤
      (N : ℝ)⁻¹ • ∑ i : Fin K, δ i ω • outerProd (x i) ∧
    (N : ℝ)⁻¹ • ∑ i : Fin K, δ i ω • outerProd (x i) ≤
      (1.01 : ℝ) • (1 : Matrix (Fin k) (Fin k) ℝ)}
  have hGB : Gᶜ ⊆ {ω | 0.01 * (N : ℝ) ≤ ‖∑ i ∈ (Finset.univ : Finset (Fin K)), Z i ω‖} := by
    intro ω hω
    let A : Matrix (Fin k) (Fin k) ℝ := (N : ℝ)⁻¹ • ∑ i : Fin K, δ i ω • outerProd (x i)
    have hA_symm : A.IsSymm :=
      (isSymm_finsetSum_local fun i _ ↦ (outerProd_isSymm (x i)).smul _).smul _
    have hiff := isSymm_norm_sub_one_le_iff_loewner hA_symm (0.01 : ℝ)
    have h99 : (1 : ℝ) - 0.01 = 0.99 := by norm_num
    have h101 : (1 : ℝ) + 0.01 = 1.01 := by norm_num
    rw [h99, h101] at hiff
    have hnorm_gt : 0.01 < ‖A - 1‖ := lt_of_not_ge fun hle ↦ hω (hiff.mp hle)
    have hsum_eq : (N : ℝ)⁻¹ • ∑ i : Fin K, Z i ω = A - 1 := by
      simp only [Z, sub_smul, Finset.sum_sub_distrib, ← Finset.smul_sum, hsum_outer,
        smul_sub, smul_smul]
      have hcoef : (N : ℝ)⁻¹ * (d * (K : ℝ)) = 1 := by
        dsimp only [d]
        field_simp [hK_rpos.ne', hN_rpos.ne']
      rw [hcoef, one_smul]
    have hnorm_eq : ‖A - 1‖ = (N : ℝ)⁻¹ * ‖∑ i : Fin K, Z i ω‖ := by
      rw [← hsum_eq, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hN_rpos.le)]
    rw [hnorm_eq] at hnorm_gt
    have hmul : 0.01 * (N : ℝ) < ‖∑ i : Fin K, Z i ω‖ := by
      calc
        0.01 * (N : ℝ) < ((N : ℝ)⁻¹ * ‖∑ i : Fin K, Z i ω‖) * N :=
          mul_lt_mul_of_pos_right hnorm_gt hN_rpos
        _ = ‖∑ i : Fin K, Z i ω‖ := by
          rw [mul_assoc, mul_comm _ (N : ℝ), ← mul_assoc, inv_mul_cancel₀ hN_rpos.ne', one_mul]
    exact hmul.le
  exact probReal_compl_le_of_subset hGB htail_le

/-- **Sampling without replacement (`IsUniformFintype` form)**: if `x : Fin K → ℝ^k` forms an
isotropic frame `K⁻¹ ∑ i, x_i x_iᵀ = I` with `‖x_i‖ ≤ 10√k`, `N ≤ K`, `N ≥ C k log k`, and
`I` is a uniform random `N`-element subset of `Fin K`, then `N⁻¹ ∑ i ∈ I, x_i x_iᵀ` lies within
`[0.9 I, 1.1 I]` with probability at least `1 - k ^ (-10)` for all `k : ℕ`. -/
theorem sampling_without_replacement :
    ∃ C : ℝ, 0 < C ∧
      ∀ (k K N : ℕ), N ≤ K → C * k * Real.log k ≤ N →
        ∀ (x : Fin K → EuclideanSpace ℝ (Fin k)),
          ((K : ℝ)⁻¹ • ∑ i : Fin K, outerProd (x i) = 1) →
          (∀ i : Fin K, ‖x i‖ ≤ 10 * Real.sqrt k) →
          ∀ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
            (I : Ω → {s : Finset (Fin K) // s.card = N}),
            ProbabilityTheory.IsUniformFintype I μ →
            1 - (k : ℝ) ^ (-10 : ℤ) ≤
              μ.real {ω |
                (0.9 : ℝ) • (1 : Matrix (Fin k) (Fin k) ℝ) ≤
                  (N : ℝ)⁻¹ • ∑ i ∈ (I ω).1, outerProd (x i) ∧
                (N : ℝ)⁻¹ • ∑ i ∈ (I ω).1, outerProd (x i) ≤
                  (1.1 : ℝ) • (1 : Matrix (Fin k) (Fin k) ℝ)} := by
  refine ⟨300000, by norm_num, fun k K N hNK hN_lb x hx_iso hx_norm Ω _ μ I hI ↦ ?_⟩
  by_cases hk0 : k = 0
  · subst hk0
    obtain ⟨s₀, hs₀⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin K)))
      (by simpa only [Finset.card_univ, Fintype.card_fin] using hNK)
    let _ : Nonempty {s : Finset (Fin K) // s.card = N} := ⟨⟨s₀, hs₀.2⟩⟩
    have _ : IsProbabilityMeasure μ := hI.isProbabilityMeasure
    have h0 : (1 : ℝ) - ((0 : ℕ) : ℝ) ^ (-10 : ℤ) = 1 := by norm_num
    have huniv : {ω : Ω |
        (0.9 : ℝ) • (1 : Matrix (Fin 0) (Fin 0) ℝ) ≤
          (N : ℝ)⁻¹ • ∑ i ∈ (I ω).1, outerProd (x i) ∧
        (N : ℝ)⁻¹ • ∑ i ∈ (I ω).1, outerProd (x i) ≤
          (1.1 : ℝ) • (1 : Matrix (Fin 0) (Fin 0) ℝ)} = Set.univ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      exact ⟨le_of_eq (Subsingleton.elim _ _), le_of_eq (Subsingleton.elim _ _)⟩
    rw [h0, huniv, probReal_univ]
  · by_cases hk1 : k = 1
    · subst hk1
      have h1 : (1 : ℝ) - ((1 : ℕ) : ℝ) ^ (-10 : ℤ) = 0 := by norm_num
      rw [h1]
      exact measureReal_nonneg
    · have hk2 : 2 ≤ k := by omega
      have hk_pos : 0 < k := by omega
      let _ : Nonempty (Fin k) := Fin.pos_iff_nonempty.mp hk_pos
      obtain ⟨s₀, hs₀⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin K)))
        (by simpa only [Finset.card_univ, Fintype.card_fin] using hNK)
      let _ : Nonempty {s : Finset (Fin K) // s.card = N} := ⟨⟨s₀, hs₀.2⟩⟩
      have _ : IsProbabilityMeasure μ := hI.isProbabilityMeasure
      let X : Fin K → Matrix (Fin k) (Fin k) ℝ := fun i ↦ outerProd (x i) - 1
      obtain ⟨hX_symm, hX_sum, hX_bdd, hV_le⟩ :=
        withoutReplacement_matrix_bounds hk2 x hx_iso hx_norm
      obtain ⟨hN_pos, hexp_le⟩ := withoutReplacement_tail_exp_le hk2 hN_lb
      have hbern := Matrix.matrix_bernstein_uniformSubset_norm hNK hI
        (by positivity : 0 ≤ 100 * (k : ℝ)) X hX_symm hX_sum hX_bdd hV_le
        (by positivity : 0 ≤ 0.1 * (N : ℝ))
      have htail_le : μ.real {ω | 0.1 * (N : ℝ) ≤ ‖∑ i ∈ (I ω).1, X i‖} ≤ (k : ℝ) ^ (-10 : ℤ) :=
        hbern.trans (by simpa only [Fintype.card_fin] using hexp_le)
      let G : Set Ω := {ω |
        (0.9 : ℝ) • (1 : Matrix (Fin k) (Fin k) ℝ) ≤
          (N : ℝ)⁻¹ • ∑ i ∈ (I ω).1, outerProd (x i) ∧
        (N : ℝ)⁻¹ • ∑ i ∈ (I ω).1, outerProd (x i) ≤
          (1.1 : ℝ) • (1 : Matrix (Fin k) (Fin k) ℝ)}
      have hGB : Gᶜ ⊆ {ω | 0.1 * (N : ℝ) ≤ ‖∑ i ∈ (I ω).1, X i‖} := fun ω hω ↦
        withoutReplacement_good_event_compl_mem hk_pos hN_pos x (I ω).2 hω
      exact probReal_compl_le_of_subset hGB htail_le

/-- **Sampling without replacement (`powersetCard` / `HasLaw` form)**: version of
`BooleanCube.sampling_without_replacement` for a random subset `I : Ω → Finset (Fin K)` with law
`uniformOn (Finset.univ.powersetCard N)`. -/
theorem sampling_without_replacement_powersetCard :
    ∃ C : ℝ, 0 < C ∧
      ∀ (k K N : ℕ), N ≤ K → C * k * Real.log k ≤ N →
        ∀ (x : Fin K → EuclideanSpace ℝ (Fin k)),
          ((K : ℝ)⁻¹ • ∑ i : Fin K, outerProd (x i) = 1) →
          (∀ i : Fin K, ‖x i‖ ≤ 10 * Real.sqrt k) →
          ∀ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
            [MeasurableSpace (Finset (Fin K))] [MeasurableSingletonClass (Finset (Fin K))]
            (I : Ω → Finset (Fin K)),
            HasLaw I (uniformOn ((Finset.univ : Finset (Fin K)).powersetCard N :
              Set (Finset (Fin K)))) μ →
            1 - (k : ℝ) ^ (-10 : ℤ) ≤
              μ.real {ω |
                (0.9 : ℝ) • (1 : Matrix (Fin k) (Fin k) ℝ) ≤
                  (N : ℝ)⁻¹ • ∑ i ∈ I ω, outerProd (x i) ∧
                (N : ℝ)⁻¹ • ∑ i ∈ I ω, outerProd (x i) ≤
                  (1.1 : ℝ) • (1 : Matrix (Fin k) (Fin k) ℝ)} := by
  refine ⟨300000, by norm_num, fun k K N hNK hN_lb x hx_iso hx_norm Ω _ μ _ _ I hI ↦ ?_⟩
  by_cases hk0 : k = 0
  · subst hk0
    let P_N : Finset (Finset (Fin K)) := (Finset.univ : Finset (Fin K)).powersetCard N
    have hPN_ne : (P_N : Set (Finset (Fin K))).Nonempty := by
      obtain ⟨s₀, hs₀⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin K)))
        (by simpa only [Finset.card_univ, Fintype.card_fin] using hNK)
      exact ⟨s₀, Finset.mem_coe.mpr (Finset.mem_powersetCard_univ.mpr hs₀.2)⟩
    have hprob_unif : IsProbabilityMeasure (uniformOn (P_N : Set (Finset (Fin K)))) :=
      isProbabilityMeasure_uniformOn P_N.finite_toSet hPN_ne
    have _ : IsProbabilityMeasure μ := by
      refine ⟨?_⟩
      rw [← Set.preimage_univ (f := I),
        ← Measure.map_apply_of_aemeasurable hI.aemeasurable MeasurableSet.univ, hI.map_eq,
        measure_univ]
    have h0 : (1 : ℝ) - ((0 : ℕ) : ℝ) ^ (-10 : ℤ) = 1 := by norm_num
    have huniv : {ω : Ω |
        (0.9 : ℝ) • (1 : Matrix (Fin 0) (Fin 0) ℝ) ≤
          (N : ℝ)⁻¹ • ∑ i ∈ I ω, outerProd (x i) ∧
        (N : ℝ)⁻¹ • ∑ i ∈ I ω, outerProd (x i) ≤
          (1.1 : ℝ) • (1 : Matrix (Fin 0) (Fin 0) ℝ)} = Set.univ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      exact ⟨le_of_eq (Subsingleton.elim _ _), le_of_eq (Subsingleton.elim _ _)⟩
    rw [h0, huniv, probReal_univ]
  · by_cases hk1 : k = 1
    · subst hk1
      have h1 : (1 : ℝ) - ((1 : ℕ) : ℝ) ^ (-10 : ℤ) = 0 := by norm_num
      rw [h1]
      exact measureReal_nonneg
    · have hk2 : 2 ≤ k := by omega
      have hk_pos : 0 < k := by omega
      let _ : Nonempty (Fin k) := Fin.pos_iff_nonempty.mp hk_pos
      let P_N : Finset (Finset (Fin K)) := (Finset.univ : Finset (Fin K)).powersetCard N
      have hPN_ne : (P_N : Set (Finset (Fin K))).Nonempty := by
        obtain ⟨s₀, hs₀⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin K)))
          (by simpa only [Finset.card_univ, Fintype.card_fin] using hNK)
        exact ⟨s₀, Finset.mem_coe.mpr (Finset.mem_powersetCard_univ.mpr hs₀.2)⟩
      have hprob_unif : IsProbabilityMeasure (uniformOn (P_N : Set (Finset (Fin K)))) :=
        isProbabilityMeasure_uniformOn P_N.finite_toSet hPN_ne
      have _ : IsProbabilityMeasure μ := by
        refine ⟨?_⟩
        rw [← Set.preimage_univ (f := I),
          ← Measure.map_apply_of_aemeasurable hI.aemeasurable MeasurableSet.univ, hI.map_eq,
          measure_univ]
      let X : Fin K → Matrix (Fin k) (Fin k) ℝ := fun i ↦ outerProd (x i) - 1
      obtain ⟨hX_symm, hX_sum, hX_bdd, hV_le⟩ :=
        withoutReplacement_matrix_bounds hk2 x hx_iso hx_norm
      obtain ⟨hN_pos, hexp_le⟩ := withoutReplacement_tail_exp_le hk2 hN_lb
      have hbern := Matrix.matrix_bernstein_powersetCard_norm hNK hI
        (by positivity : 0 ≤ 100 * (k : ℝ)) X hX_symm hX_sum hX_bdd hV_le
        (by positivity : 0 ≤ 0.1 * (N : ℝ))
      have htail_le : μ.real {ω | 0.1 * (N : ℝ) ≤ ‖∑ i ∈ I ω, X i‖} ≤ (k : ℝ) ^ (-10 : ℤ) :=
        hbern.trans (by simpa only [Fintype.card_fin] using hexp_le)
      let G : Set Ω := {ω |
        (0.9 : ℝ) • (1 : Matrix (Fin k) (Fin k) ℝ) ≤
          (N : ℝ)⁻¹ • ∑ i ∈ I ω, outerProd (x i) ∧
        (N : ℝ)⁻¹ • ∑ i ∈ I ω, outerProd (x i) ≤
          (1.1 : ℝ) • (1 : Matrix (Fin k) (Fin k) ℝ)}
      let E_bad : Set Ω := {ω | (I ω).card ≠ N}
      have hE_zero : μ.real E_bad = 0 := by
        have hpre : E_bad = I ⁻¹' ((P_N : Set (Finset (Fin K)))ᶜ) := by
          ext ω
          simp [E_bad, P_N]
        rw [hpre, Measure.real_def,
          ← Measure.map_apply_of_aemeasurable hI.aemeasurable P_N.measurableSet.compl, hI.map_eq,
          (uniformOn_eq_zero_iff P_N.finite_toSet).mpr (Set.inter_compl_self _),
        ENNReal.toReal_zero]
      have hGB : Gᶜ ⊆ E_bad ∪ {ω | 0.1 * (N : ℝ) ≤ ‖∑ i ∈ I ω, X i‖} := fun ω hω ↦ by
        by_cases hcard : (I ω).card = N
        · exact Or.inr (withoutReplacement_good_event_compl_mem hk_pos hN_pos x hcard hω)
        · exact Or.inl hcard
      have hcompl_le : μ.real Gᶜ ≤ (k : ℝ) ^ (-10 : ℤ) := by
        calc
          μ.real Gᶜ ≤ μ.real (E_bad ∪ {ω | 0.1 * (N : ℝ) ≤ ‖∑ i ∈ I ω, X i‖}) :=
            measureReal_mono hGB
          _ ≤ μ.real E_bad + μ.real {ω | 0.1 * (N : ℝ) ≤ ‖∑ i ∈ I ω, X i‖} :=
            measureReal_union_le _ _
          _ ≤ (k : ℝ) ^ (-10 : ℤ) := by
            rw [hE_zero, zero_add]
            exact htail_le
      exact probReal_compl_le_of_subset (Set.Subset.refl Gᶜ) hcompl_le

/-- **Sampling without replacement (explicit quadratic lower bound)**: combines
`BooleanCube.sampling_without_replacement` with `BooleanCube.loewner_le_sum_outerProd_quadratic` so
that every sample `ω` in the good event satisfies both the two-sided Loewner sandwich and the
explicit lower bound
`∀ b : EuclideanSpace ℝ (Fin k), 0.9 * ‖b‖ ^ 2 ≤ N⁻¹ * ∑ i ∈ (I ω).1, ⟪x i, b⟫_ℝ ^ 2`. -/
theorem sampling_without_replacement_quadratic :
    ∃ C : ℝ, 0 < C ∧
      ∀ (k K N : ℕ), N ≤ K → C * k * Real.log k ≤ N →
        ∀ (x : Fin K → EuclideanSpace ℝ (Fin k)),
          ((K : ℝ)⁻¹ • ∑ i : Fin K, outerProd (x i) = 1) →
          (∀ i : Fin K, ‖x i‖ ≤ 10 * Real.sqrt k) →
          ∀ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
            (I : Ω → {s : Finset (Fin K) // s.card = N}),
            ProbabilityTheory.IsUniformFintype I μ →
            1 - (k : ℝ) ^ (-10 : ℤ) ≤
              μ.real {ω |
                ((0.9 : ℝ) • (1 : Matrix (Fin k) (Fin k) ℝ) ≤
                  (N : ℝ)⁻¹ • ∑ i ∈ (I ω).1, outerProd (x i) ∧
                (N : ℝ)⁻¹ • ∑ i ∈ (I ω).1, outerProd (x i) ≤
                  (1.1 : ℝ) • (1 : Matrix (Fin k) (Fin k) ℝ)) ∧
                ∀ b : EuclideanSpace ℝ (Fin k),
                  (0.9 : ℝ) * ‖b‖ ^ 2 ≤ (N : ℝ)⁻¹ * ∑ i ∈ (I ω).1, ⟪x i, b⟫_ℝ ^ 2} := by
  obtain ⟨C, hC, hmain⟩ := sampling_without_replacement
  refine ⟨C, hC, fun k K N hNK hN_lb x hx_iso hx_norm Ω _ μ I hI ↦ ?_⟩
  have hset :
      {ω : Ω |
        (0.9 : ℝ) • (1 : Matrix (Fin k) (Fin k) ℝ) ≤
          (N : ℝ)⁻¹ • ∑ i ∈ (I ω).1, outerProd (x i) ∧
        (N : ℝ)⁻¹ • ∑ i ∈ (I ω).1, outerProd (x i) ≤
          (1.1 : ℝ) • (1 : Matrix (Fin k) (Fin k) ℝ)} =
      {ω : Ω |
        ((0.9 : ℝ) • (1 : Matrix (Fin k) (Fin k) ℝ) ≤
          (N : ℝ)⁻¹ • ∑ i ∈ (I ω).1, outerProd (x i) ∧
        (N : ℝ)⁻¹ • ∑ i ∈ (I ω).1, outerProd (x i) ≤
          (1.1 : ℝ) • (1 : Matrix (Fin k) (Fin k) ℝ)) ∧
        ∀ b : EuclideanSpace ℝ (Fin k),
          (0.9 : ℝ) * ‖b‖ ^ 2 ≤ (N : ℝ)⁻¹ * ∑ i ∈ (I ω).1, ⟪x i, b⟫_ℝ ^ 2} := by
    ext ω
    simp only [Set.mem_ofPred_eq]
    exact ⟨fun hω ↦ ⟨hω, fun b ↦ loewner_le_sum_outerProd_quadratic x hω.1 b⟩, fun hω ↦ hω.1⟩
  rw [← hset]
  exact hmain k K N hNK hN_lb x hx_iso hx_norm I hI

end SamplingTheorems

/-! ### 5. Concrete Isotropic Frame Witness on `Fin 2` -/

section Witnesses

/-- Non-vacuity witness on `EuclideanSpace ℝ (Fin 2)`: the `±1` Hadamard-type frame
`x 0 = (1, 1)`, `x 1 = (1, -1)` satisfies the isotropic identity
`(2 : ℝ)⁻¹ • ∑ i, outerProd (x i) = 1`, the norm bound `‖x i‖ ≤ 10 * √2` with exact norm
`‖outerProd (x i)‖ = 2`, and the quadratic identity
`(2 : ℝ)⁻¹ * ∑ i, ⟪x i, b⟫_ℝ ^ 2 = ‖b‖ ^ 2` for all `b : EuclideanSpace ℝ (Fin 2)`. -/
theorem sampling_witness_fin_two :
    ∃ x : Fin 2 → EuclideanSpace ℝ (Fin 2),
      ((2 : ℝ)⁻¹ • ∑ i : Fin 2, outerProd (x i) = 1) ∧
      (∀ i : Fin 2, ‖x i‖ ≤ 10 * Real.sqrt 2) ∧
      (∀ i : Fin 2, ‖outerProd (x i)‖ = 2) ∧
      (∀ i : Fin 2, ∀ b : EuclideanSpace ℝ (Fin 2),
        star b.ofLp ⬝ᵥ (outerProd (x i)) *ᵥ b.ofLp = ⟪x i, b⟫_ℝ ^ 2) ∧
      (∀ b : EuclideanSpace ℝ (Fin 2),
        (2 : ℝ)⁻¹ * ∑ i : Fin 2, ⟪x i, b⟫_ℝ ^ 2 = ‖b‖ ^ 2) := by
  let x : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun i ↦
    WithLp.toLp 2 fun j ↦ if i = 0 then (1 : ℝ) else if j = 0 then 1 else -1
  have hx_iso : (2 : ℝ)⁻¹ • ∑ i : Fin 2, outerProd (x i) = 1 := by
    ext a b
    fin_cases a <;> fin_cases b <;> simp [x, Fin.sum_univ_two] <;> norm_num
  have hx_sq (i : Fin 2) : ‖x i‖ ^ 2 = 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    fin_cases i <;> simp [x]
  have hx_norm (i : Fin 2) : ‖x i‖ ≤ 10 * Real.sqrt 2 := by
    have hsq : ‖x i‖ = Real.sqrt 2 := by
      rw [← Real.sqrt_sq (norm_nonneg (x i)), hx_sq i]
    linarith [Real.sqrt_nonneg 2]
  have houter_norm (i : Fin 2) : ‖outerProd (x i)‖ = 2 := by
    rw [l2_opNorm_outerProd, hx_sq i]
  have hquad_sum (b : EuclideanSpace ℝ (Fin 2)) :
      (2 : ℝ)⁻¹ * ∑ i : Fin 2, ⟪x i, b⟫_ℝ ^ 2 = ‖b‖ ^ 2 := by
    have hsum_mat : ∑ i : Fin 2, outerProd (x i) = (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      calc
        ∑ i : Fin 2, outerProd (x i)
            = (2 : ℝ) • ((2 : ℝ)⁻¹ • ∑ i : Fin 2, outerProd (x i)) := by
              rw [smul_smul, mul_inv_cancel₀ two_ne_zero, one_smul]
        _ = (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by rw [hx_iso]
    have hdot := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ star b.ofLp ⬝ᵥ M *ᵥ b.ofLp)
      hsum_mat
    simp only [Matrix.sum_mulVec, dotProduct_sum, Matrix.smul_mulVec, dotProduct_smul,
      smul_eq_mul, dotProduct_outerProd_mulVec] at hdot
    have hbb : star b.ofLp ⬝ᵥ (1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ b.ofLp = ‖b‖ ^ 2 := by
      have hinner := EuclideanSpace.inner_eq_star_dotProduct b b
      rw [real_inner_self_eq_norm_sq, dotProduct_comm] at hinner
      simpa only [Matrix.one_mulVec] using hinner.symm
    rw [hbb] at hdot
    linarith
  refine ⟨x, hx_iso, hx_norm, houter_norm, fun i b ↦ dotProduct_outerProd_mulVec (x i) b,
    hquad_sum⟩

end Witnesses

end BooleanCube
