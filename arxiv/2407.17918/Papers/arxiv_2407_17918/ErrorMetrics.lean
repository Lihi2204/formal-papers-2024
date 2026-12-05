module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Alexandra Koulouri, Mike Brookes, and Ville Rimpilainen, "Vector tomography for reconstructing
electric fields with non-zero divergence in bounded domains", arXiv:2407.17918 (v1),
https://arxiv.org/abs/2407.17918v1 (DOI: 10.1016/j.jcp.2016.10.037). Original paper copyright (c)
2016/2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Mesh Reduction, Signal-to-Noise Ratio, and Reconstruction Error Metrics

Formalization of the decibel signal-to-noise ratio (SNR), linear forward-to-inverse mesh field
reduction operator, average magnitude ratio (MR), and average cosine similarity (CS) used to
evaluate 2D electric field reconstructions in Sections 4.2.1 and 4.2.3 of Koulouri, Brookes, and
Rimpilainen (`arXiv:2407.17918v1`).

## Main declarations

* `Papers.arxiv_2407_17918.signalToNoiseRatioDB`: decibel signal-to-noise ratio
  `20 * log₁₀(‖I‖₂ / ‖ε‖₂)` on `Fin m → ℝ` (`Real.logb 10`), its `EuclideanSpace ℝ (Fin m)` norm
  formula, nonzero scaling invariance, strict monotonicity in noise norm, and exact `40 dB`,
  `20 dB`, and `0 dB` calibrations.
* `Papers.arxiv_2407_17918.projectForwardField`,
  `Papers.arxiv_2407_17918.nodalBlockReduction`,
  `Papers.arxiv_2407_17918.projectForwardField_linear`,
  `Papers.arxiv_2407_17918.kronecker_id_nodal_mulVec_apply`,
  `Papers.arxiv_2407_17918.projectForwardField_nodalBlockReduction`:
  Linear forward-to-inverse mesh reduction `e = P ē` (`P ∈ ℝ^{2N × 2N̄}`), linearity, and
  componentwise compatibility with block-diagonal nodal reduction `I₂ ⊗ P_node`.
* `Papers.arxiv_2407_17918.magnitudeRatio`,
  `Papers.arxiv_2407_17918.magnitudeRatio_term_eq_coord`,
  `Papers.arxiv_2407_17918.magnitudeRatio_eq_coord`: average magnitude ratio `MR` over `N` 2D
  nodal field vectors in `EuclideanSpace ℝ (Fin 2)`, coordinate formulas, nonnegativity, self-value
  `1`, nonnegative scaling, unit value under pointwise norm equality, and uniform bound transfer.
* `Papers.arxiv_2407_17918.vecCosSim`, `Papers.arxiv_2407_17918.cosineSimilarity`: pointwise
  and average cosine similarity `CS` on `EuclideanSpace ℝ (Fin 2)` nodal fields, exact coordinate
  formula, bounds in `[-1, 1]`, positive scaling invariance, exact characterizations of `CS = 1`
  (aligned positive multiples), `CS = 0` (orthogonality), `CS = -1` (anti-aligned negative
  multiples), and joint perfect reconstruction `eHat = e` from `CS = 1` and pointwise norm
  equality.
* Concrete non-vacuity witnesses for `40 dB` and `20 dB` SNR levels and non-trivial `N = 2`
  aligned, orthogonal, and opposite 2D electric fields.

## Source correspondence

Formalizes Section 4.2.1 (line 956 `\mathrm{SNR}` and lines 960–961 forward-to-inverse mesh
projection `e = P \bar{e}`) and Section 4.2.3 (line 982 `\mathrm{MR}`, line 989 `\mathrm{CS}`, and
lines 991–993 directional alignment properties) of
`UNMARKED_revision_koulouri.tex` (`arXiv:2407.17918v1`).

## Formalization Notes

None (explicit positivity `0 < N` and nonzero field hypotheses `e i ≠ 0`, `eHat i ≠ 0` make the
division and normalization conventions explicit).
-/

public section

namespace Papers.arxiv_2407_17918

open BigOperators
open scoped InnerProductSpace RealInnerProductSpace

/-! ### Section 4.2.1: Signal-to-Noise Ratio (`SNR`) and Forward-to-Inverse Mesh Reduction -/

section SignalToNoiseRatio

/-- Decibel signal-to-noise ratio `20 * log₁₀ (‖signal‖₂ / ‖noise‖₂)` for longitudinal
line-integral data `signal` and additive noise `noise` in `ℝ^m`. -/
noncomputable def signalToNoiseRatioDB {m : ℕ} (signal noise : Fin m → ℝ) : ℝ :=
  20 * Real.logb 10 (Real.sqrt (∑ i : Fin m, (signal i) ^ 2) /
    Real.sqrt (∑ i : Fin m, (noise i) ^ 2))

/-- Definitional unfolding of `signalToNoiseRatioDB`. -/
lemma signalToNoiseRatioDB_def {m : ℕ} (signal noise : Fin m → ℝ) :
    signalToNoiseRatioDB signal noise =
      20 * Real.logb 10 (Real.sqrt (∑ i : Fin m, (signal i) ^ 2) /
        Real.sqrt (∑ i : Fin m, (noise i) ^ 2)) := by rfl

private lemma norm_toLp_eq_sqrt_sum_sq {m : ℕ} (x : Fin m → ℝ) :
    ‖WithLp.toLp 2 x‖ = Real.sqrt (∑ i : Fin m, (x i) ^ 2) := by
  rw [EuclideanSpace.norm_eq]
  refine congrArg Real.sqrt (Finset.sum_congr rfl fun i _ ↦ ?_)
  rw [PiLp.toLp_apply, Real.norm_eq_abs, sq_abs]

private lemma norm_toLp_pos_of_ne_zero {m : ℕ} {x : Fin m → ℝ} (hx : x ≠ 0) :
    0 < ‖WithLp.toLp 2 x‖ :=
  norm_pos_iff.mpr ((WithLp.toLp_eq_zero 2).not.mpr hx)

/-- `signalToNoiseRatioDB` equals `20 * log₁₀ (‖signal‖₂ / ‖noise‖₂)` in
`EuclideanSpace ℝ (Fin m)`. -/
theorem signalToNoiseRatioDB_eq_norm_div {m : ℕ} (signal noise : Fin m → ℝ) :
    signalToNoiseRatioDB signal noise =
      20 * Real.logb 10 (‖WithLp.toLp 2 signal‖ / ‖WithLp.toLp 2 noise‖) := by
  rw [signalToNoiseRatioDB_def, norm_toLp_eq_sqrt_sum_sq, norm_toLp_eq_sqrt_sum_sq]

/-- Simultaneous nonzero scalar rescaling of signal and noise leaves `signalToNoiseRatioDB`
invariant. -/
theorem signalToNoiseRatioDB_smul_smul {m : ℕ} {c : ℝ} (hc : c ≠ 0)
    (signal noise : Fin m → ℝ) :
    signalToNoiseRatioDB (c • signal) (c • noise) = signalToNoiseRatioDB signal noise := by
  rw [signalToNoiseRatioDB_eq_norm_div, signalToNoiseRatioDB_eq_norm_div,
    WithLp.toLp_smul, WithLp.toLp_smul, norm_smul, norm_smul, Real.norm_eq_abs,
    mul_div_mul_left _ _ (abs_ne_zero.mpr hc)]

/-- For a fixed nonzero signal, increasing the Euclidean norm of the noise strictly decreases
`signalToNoiseRatioDB`. -/
theorem signalToNoiseRatioDB_lt_of_norm_lt {m : ℕ} {signal noise₁ noise₂ : Fin m → ℝ}
    (hs : signal ≠ 0) (hε₁ : noise₁ ≠ 0) (hε₂ : noise₂ ≠ 0)
    (hnorm : ‖WithLp.toLp 2 noise₁‖ < ‖WithLp.toLp 2 noise₂‖) :
    signalToNoiseRatioDB signal noise₂ < signalToNoiseRatioDB signal noise₁ := by
  rw [signalToNoiseRatioDB_eq_norm_div, signalToNoiseRatioDB_eq_norm_div]
  have hspos : 0 < ‖WithLp.toLp 2 signal‖ := norm_toLp_pos_of_ne_zero hs
  have hε₁pos : 0 < ‖WithLp.toLp 2 noise₁‖ := norm_toLp_pos_of_ne_zero hε₁
  have hε₂pos : 0 < ‖WithLp.toLp 2 noise₂‖ := norm_toLp_pos_of_ne_zero hε₂
  have hdivlt : ‖WithLp.toLp 2 signal‖ / ‖WithLp.toLp 2 noise₂‖ <
      ‖WithLp.toLp 2 signal‖ / ‖WithLp.toLp 2 noise₁‖ :=
    div_lt_div_of_pos_left hspos hε₁pos hnorm
  have hlog := Real.logb_lt_logb (by norm_num : (1 : ℝ) < 10) (div_pos hspos hε₂pos) hdivlt
  linarith

private lemma signalToNoiseRatioDB_eq_twenty_mul_iff {m : ℕ} {signal noise : Fin m → ℝ}
    (hs : signal ≠ 0) (hε : noise ≠ 0) (k : ℝ) :
    signalToNoiseRatioDB signal noise = 20 * k ↔
      ‖WithLp.toLp 2 signal‖ = (10 : ℝ) ^ k * ‖WithLp.toLp 2 noise‖ := by
  rw [signalToNoiseRatioDB_eq_norm_div]
  have hspos : 0 < ‖WithLp.toLp 2 signal‖ := norm_toLp_pos_of_ne_zero hs
  have hεpos : 0 < ‖WithLp.toLp 2 noise‖ := norm_toLp_pos_of_ne_zero hε
  have hdivpos : 0 < ‖WithLp.toLp 2 signal‖ / ‖WithLp.toLp 2 noise‖ := div_pos hspos hεpos
  constructor
  · intro h
    have hlog : Real.logb 10 (‖WithLp.toLp 2 signal‖ / ‖WithLp.toLp 2 noise‖) = k := by linarith
    have hrpow : (10 : ℝ) ^ k = ‖WithLp.toLp 2 signal‖ / ‖WithLp.toLp 2 noise‖ :=
      (Real.logb_eq_iff_rpow_eq (by norm_num) (by norm_num) hdivpos).mp hlog
    exact (div_eq_iff hεpos.ne').mp hrpow.symm
  · intro h
    have hdiv : ‖WithLp.toLp 2 signal‖ / ‖WithLp.toLp 2 noise‖ = (10 : ℝ) ^ k :=
      (div_eq_iff hεpos.ne').mpr h
    rw [hdiv, Real.logb_rpow (by norm_num) (by norm_num)]

/-- `signalToNoiseRatioDB` equals `40` if and only if the signal Euclidean norm is `100` times the
noise Euclidean norm. -/
theorem signalToNoiseRatioDB_eq_forty_iff {m : ℕ} {signal noise : Fin m → ℝ}
    (hs : signal ≠ 0) (hε : noise ≠ 0) :
    signalToNoiseRatioDB signal noise = 40 ↔
      ‖WithLp.toLp 2 signal‖ = 100 * ‖WithLp.toLp 2 noise‖ := by
  have h := signalToNoiseRatioDB_eq_twenty_mul_iff hs hε 2
  norm_num at h; exact h

/-- `signalToNoiseRatioDB` equals `20` if and only if the signal Euclidean norm is `10` times the
noise Euclidean norm. -/
theorem signalToNoiseRatioDB_eq_twenty_iff {m : ℕ} {signal noise : Fin m → ℝ}
    (hs : signal ≠ 0) (hε : noise ≠ 0) :
    signalToNoiseRatioDB signal noise = 20 ↔
      ‖WithLp.toLp 2 signal‖ = 10 * ‖WithLp.toLp 2 noise‖ := by
  have h := signalToNoiseRatioDB_eq_twenty_mul_iff hs hε 1
  norm_num at h; exact h

/-- `signalToNoiseRatioDB` equals `0` if and only if the signal and noise have equal Euclidean
norms. -/
theorem signalToNoiseRatioDB_eq_zero_iff {m : ℕ} {signal noise : Fin m → ℝ}
    (hs : signal ≠ 0) (hε : noise ≠ 0) :
    signalToNoiseRatioDB signal noise = 0 ↔
      ‖WithLp.toLp 2 signal‖ = ‖WithLp.toLp 2 noise‖ := by
  have h := signalToNoiseRatioDB_eq_twenty_mul_iff hs hε 0
  norm_num at h; exact h

/-- Linear forward-to-inverse mesh reduction operator mapping a stacked forward electric field
`e_bar : Fin (2 * N_bar) → ℝ` on a fine forward mesh (`N_bar` nodes) to
`P.mulVec e_bar : Fin (2 * N) → ℝ` on a coarse reconstruction mesh (`N` nodes). -/
def projectForwardField {N N_bar : ℕ}
    (P : Matrix (Fin (2 * N)) (Fin (2 * N_bar)) ℝ)
    (e_bar : Fin (2 * N_bar) → ℝ) : Fin (2 * N) → ℝ :=
  P.mulVec e_bar

/-- Definitional unfolding of `projectForwardField`. -/
lemma projectForwardField_def {N N_bar : ℕ}
    (P : Matrix (Fin (2 * N)) (Fin (2 * N_bar)) ℝ)
    (e_bar : Fin (2 * N_bar) → ℝ) :
    projectForwardField P e_bar = P.mulVec e_bar := by rfl

@[simp, grind =]
lemma projectForwardField_apply {N N_bar : ℕ}
    (P : Matrix (Fin (2 * N)) (Fin (2 * N_bar)) ℝ)
    (e_bar : Fin (2 * N_bar) → ℝ) (k : Fin (2 * N)) :
    projectForwardField P e_bar k = P.mulVec e_bar k := by rfl

/-- Linearity of `projectForwardField` over scalar linear combinations of forward fields. -/
theorem projectForwardField_linear {N N_bar : ℕ}
    (P : Matrix (Fin (2 * N)) (Fin (2 * N_bar)) ℝ)
    (a b : ℝ) (e₁ e₂ : Fin (2 * N_bar) → ℝ) :
    projectForwardField P (a • e₁ + b • e₂) =
      a • projectForwardField P e₁ + b • projectForwardField P e₂ := by
  rw [projectForwardField_def, projectForwardField_def, projectForwardField_def,
    Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]

/-- Componentwise action of `Matrix.kroneckerMap (· * ·) I₂ P_node` on a two-component nodal field
`v : Fin 2 × Fin N_bar → ℝ`. -/
theorem kronecker_id_nodal_mulVec_apply {N N_bar : ℕ}
    (P_node : Matrix (Fin N) (Fin N_bar) ℝ)
    (v : Fin 2 × Fin N_bar → ℝ) (c : Fin 2) (i : Fin N) :
    (Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin 2) (Fin 2) ℝ) P_node).mulVec v (c, i) =
      P_node.mulVec (fun j ↦ v (c, j)) i := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
    Matrix.one_apply]
  rw [Finset.sum_eq_single c]
  · simp
  · intro c' _ hc'; simp [Ne.symm hc']
  · intro hc; exact absurd (Finset.mem_univ c) hc

/-- Block-diagonal `2N × 2N_bar` field reduction matrix reindexing
`Matrix.kroneckerMap (· * ·) I₂ P_node` along `finProdFinEquiv : Fin 2 × Fin M ≃ Fin (2 * M)`. -/
def nodalBlockReduction {N N_bar : ℕ} (P_node : Matrix (Fin N) (Fin N_bar) ℝ) :
    Matrix (Fin (2 * N)) (Fin (2 * N_bar)) ℝ :=
  Matrix.reindex finProdFinEquiv finProdFinEquiv
    (Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin 2) (Fin 2) ℝ) P_node)

/-- Definitional unfolding of `nodalBlockReduction`. -/
lemma nodalBlockReduction_def {N N_bar : ℕ} (P_node : Matrix (Fin N) (Fin N_bar) ℝ) :
    nodalBlockReduction P_node =
      Matrix.reindex finProdFinEquiv finProdFinEquiv
        (Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin 2) (Fin 2) ℝ) P_node) := by rfl

/-- Compatibility of `projectForwardField` with `nodalBlockReduction P_node`: acts independently
by `P_node.mulVec` on each planar component `c : Fin 2` of the stacked forward field. -/
theorem projectForwardField_nodalBlockReduction {N N_bar : ℕ}
    (P_node : Matrix (Fin N) (Fin N_bar) ℝ)
    (v : Fin 2 × Fin N_bar → ℝ) (c : Fin 2) (i : Fin N) :
    projectForwardField (nodalBlockReduction P_node) (v ∘ finProdFinEquiv.symm)
        (finProdFinEquiv (c, i)) =
      P_node.mulVec (fun j ↦ v (c, j)) i := by
  rw [projectForwardField_def, nodalBlockReduction_def, Matrix.reindex_apply,
    Matrix.submatrix_mulVec_equiv]
  simp [kronecker_id_nodal_mulVec_apply]

end SignalToNoiseRatio

/-! ### Section 4.2.3: Average Magnitude Ratio (`MR`) -/

section MagnitudeRatio

private lemma euclideanFin2_norm_eq (u : EuclideanSpace ℝ (Fin 2)) :
    ‖u‖ = Real.sqrt (u.ofLp 0 ^ 2 + u.ofLp 1 ^ 2) := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp only [Real.norm_eq_abs, sq_abs]

private lemma euclideanFin2_inner_eq (u v : EuclideanSpace ℝ (Fin 2)) :
    ⟪u, v⟫_ℝ = u.ofLp 0 * v.ofLp 0 + u.ofLp 1 * v.ofLp 1 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]; simp [mul_comm]

/-- Average magnitude ratio `(1 / N) ∑ i, ‖eHat i‖ / ‖e i‖` between a reconstructed 2D nodal
electric field `eHat` and a reference field `e`. -/
noncomputable def magnitudeRatio {N : ℕ} (eHat e : Fin N → EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (N : ℝ)⁻¹ * ∑ i : Fin N, ‖eHat i‖ / ‖e i‖

/-- Definitional unfolding of `magnitudeRatio`. -/
lemma magnitudeRatio_def {N : ℕ} (eHat e : Fin N → EuclideanSpace ℝ (Fin 2)) :
    magnitudeRatio eHat e = (N : ℝ)⁻¹ * ∑ i : Fin N, ‖eHat i‖ / ‖e i‖ := by rfl

/-- Coordinate expression `√(u₀² + u₁²) / √(v₀² + v₁²)` for a nodal ratio `‖u‖ / ‖v‖`. -/
theorem magnitudeRatio_term_eq_coord (u v : EuclideanSpace ℝ (Fin 2)) :
    ‖u‖ / ‖v‖ =
      Real.sqrt (u.ofLp 0 ^ 2 + u.ofLp 1 ^ 2) / Real.sqrt (v.ofLp 0 ^ 2 + v.ofLp 1 ^ 2) := by
  rw [euclideanFin2_norm_eq u, euclideanFin2_norm_eq v]

/-- Coordinate formula for `magnitudeRatio` in terms of `x`- and `y`-components at each node. -/
theorem magnitudeRatio_eq_coord {N : ℕ} (eHat e : Fin N → EuclideanSpace ℝ (Fin 2)) :
    magnitudeRatio eHat e =
      (N : ℝ)⁻¹ * ∑ i : Fin N,
        Real.sqrt ((eHat i).ofLp 0 ^ 2 + (eHat i).ofLp 1 ^ 2) /
          Real.sqrt ((e i).ofLp 0 ^ 2 + (e i).ofLp 1 ^ 2) := by
  rw [magnitudeRatio_def]
  exact congrArg ((N : ℝ)⁻¹ * ·) (Finset.sum_congr rfl fun i _ ↦
    magnitudeRatio_term_eq_coord (eHat i) (e i))

/-- The average magnitude ratio is always nonnegative. -/
theorem magnitudeRatio_nonneg {N : ℕ} (eHat e : Fin N → EuclideanSpace ℝ (Fin 2)) :
    0 ≤ magnitudeRatio eHat e := by
  rw [magnitudeRatio_def]
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N))
    (Finset.sum_nonneg fun _ _ ↦ div_nonneg (norm_nonneg _) (norm_nonneg _))

/-- On `N > 0` nodes with a nowhere-vanishing field `e`, `magnitudeRatio e e = 1`. -/
theorem magnitudeRatio_self {N : ℕ} (hN : 0 < N)
    {e : Fin N → EuclideanSpace ℝ (Fin 2)} (he : ∀ i, e i ≠ 0) :
    magnitudeRatio e e = 1 := by
  rw [magnitudeRatio_def]
  have hsum : ∑ i : Fin N, ‖e i‖ / ‖e i‖ = N := by
    calc
      ∑ i : Fin N, ‖e i‖ / ‖e i‖ = ∑ _i : Fin N, (1 : ℝ) :=
        Finset.sum_congr rfl fun i _ ↦ div_self (norm_ne_zero_iff.mpr (he i))
      _ = N := by simp
  rw [hsum, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hN.ne')]

/-- Nonnegative scalar multiplication of the reconstructed field scales `magnitudeRatio`
linearly. -/
theorem magnitudeRatio_smul_left {N : ℕ} {c : ℝ} (hc : 0 ≤ c)
    (eHat e : Fin N → EuclideanSpace ℝ (Fin 2)) :
    magnitudeRatio (fun i ↦ c • eHat i) e = c * magnitudeRatio eHat e := by
  rw [magnitudeRatio_def, magnitudeRatio_def]
  have hsum : ∑ i : Fin N, ‖c • eHat i‖ / ‖e i‖ = c * ∑ i : Fin N, ‖eHat i‖ / ‖e i‖ := by
    calc
      ∑ i : Fin N, ‖c • eHat i‖ / ‖e i‖ = ∑ i : Fin N, c * (‖eHat i‖ / ‖e i‖) :=
        Finset.sum_congr rfl fun i _ ↦ by
          rw [norm_smul, Real.norm_of_nonneg hc, mul_div_assoc]
      _ = c * ∑ i : Fin N, ‖eHat i‖ / ‖e i‖ := (Finset.mul_sum _ _ _).symm
  rw [hsum]; ring

/-- If `eHat` and `e` agree in Euclidean magnitude at every node (`N > 0`, `e i ≠ 0`), then
`magnitudeRatio eHat e = 1`. -/
theorem magnitudeRatio_eq_one_of_norm_eq {N : ℕ} (hN : 0 < N)
    {eHat e : Fin N → EuclideanSpace ℝ (Fin 2)}
    (he : ∀ i, e i ≠ 0) (hnorm : ∀ i, ‖eHat i‖ = ‖e i‖) :
    magnitudeRatio eHat e = 1 := by
  rw [magnitudeRatio_def]
  have hsum : ∑ i : Fin N, ‖eHat i‖ / ‖e i‖ = N := by
    calc
      ∑ i : Fin N, ‖eHat i‖ / ‖e i‖ = ∑ _i : Fin N, (1 : ℝ) :=
        Finset.sum_congr rfl fun i _ ↦ by rw [hnorm i, div_self (norm_ne_zero_iff.mpr (he i))]
      _ = N := by simp
  rw [hsum, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hN.ne')]

/-- Uniform pointwise norm ratio bounds transfer to the average magnitude ratio. -/
theorem magnitudeRatio_le_of_norm_le {N : ℕ}
    {eHat e : Fin N → EuclideanSpace ℝ (Fin 2)} {M : ℝ} (hM : 0 ≤ M)
    (hbound : ∀ i, ‖eHat i‖ ≤ M * ‖e i‖) :
    magnitudeRatio eHat e ≤ M := by
  by_cases hN : N = 0
  · subst hN; simp [magnitudeRatio_def, hM]
  · have hNpos : 0 < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
    rw [magnitudeRatio_def]
    have hterm : ∀ i : Fin N, ‖eHat i‖ / ‖e i‖ ≤ M := fun i ↦ by
      rcases eq_or_lt_of_le (norm_nonneg (e i)) with hzero | hpos
      · rw [← hzero, div_zero]; exact hM
      · exact (div_le_iff₀ hpos).mpr (hbound i)
    calc
      (N : ℝ)⁻¹ * ∑ i : Fin N, ‖eHat i‖ / ‖e i‖ ≤ (N : ℝ)⁻¹ * ∑ _i : Fin N, M :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hterm i)
          (inv_nonneg.mpr hNpos.le)
      _ = (N : ℝ)⁻¹ * ((N : ℝ) * M) := by simp
      _ = M := inv_mul_cancel_left₀ hNpos.ne' M

end MagnitudeRatio

/-! ### Section 4.2.3: Average Cosine Similarity (`CS`) -/

section CosineSimilarity

/-- Pointwise cosine similarity `⟪u, v⟫_ℝ / (‖u‖ * ‖v‖)` between two 2D vectors. -/
noncomputable def vecCosSim (u v : EuclideanSpace ℝ (Fin 2)) : ℝ := ⟪u, v⟫_ℝ / (‖u‖ * ‖v‖)

/-- Definitional unfolding of `vecCosSim`. -/
lemma vecCosSim_def (u v : EuclideanSpace ℝ (Fin 2)) :
    vecCosSim u v = ⟪u, v⟫_ℝ / (‖u‖ * ‖v‖) := by rfl

/-- Average cosine similarity `(1 / N) ∑ i, vecCosSim (eHat i) (e i)` over `N` mesh nodes. -/
noncomputable def cosineSimilarity {N : ℕ}
    (eHat e : Fin N → EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (N : ℝ)⁻¹ * ∑ i : Fin N, vecCosSim (eHat i) (e i)

/-- Definitional unfolding of `cosineSimilarity`. -/
lemma cosineSimilarity_def {N : ℕ} (eHat e : Fin N → EuclideanSpace ℝ (Fin 2)) :
    cosineSimilarity eHat e = (N : ℝ)⁻¹ * ∑ i : Fin N, vecCosSim (eHat i) (e i) := by rfl

/-- Coordinate expression `(u₀ v₀ + u₁ v₁) / (√(u₀² + u₁²) √(v₀² + v₁²))` for `vecCosSim`. -/
theorem vecCosSim_eq_coord (u v : EuclideanSpace ℝ (Fin 2)) :
    vecCosSim u v =
      (u.ofLp 0 * v.ofLp 0 + u.ofLp 1 * v.ofLp 1) /
        (Real.sqrt (u.ofLp 0 ^ 2 + u.ofLp 1 ^ 2) * Real.sqrt (v.ofLp 0 ^ 2 + v.ofLp 1 ^ 2)) := by
  rw [vecCosSim_def, euclideanFin2_inner_eq u v, euclideanFin2_norm_eq u, euclideanFin2_norm_eq v]

/-- Coordinate formula for `cosineSimilarity` in terms of `x`- and `y`-components at each node. -/
theorem cosineSimilarity_eq_coord {N : ℕ} (eHat e : Fin N → EuclideanSpace ℝ (Fin 2)) :
    cosineSimilarity eHat e =
      (N : ℝ)⁻¹ * ∑ i : Fin N,
        ((eHat i).ofLp 0 * (e i).ofLp 0 + (eHat i).ofLp 1 * (e i).ofLp 1) /
          (Real.sqrt ((eHat i).ofLp 0 ^ 2 + (eHat i).ofLp 1 ^ 2) *
            Real.sqrt ((e i).ofLp 0 ^ 2 + (e i).ofLp 1 ^ 2)) := by
  rw [cosineSimilarity_def]
  exact congrArg ((N : ℝ)⁻¹ * ·) (Finset.sum_congr rfl fun i _ ↦ vecCosSim_eq_coord (eHat i) (e i))

/-- Lower bound `-1 ≤ vecCosSim u v`. -/
theorem neg_one_le_vecCosSim (u v : EuclideanSpace ℝ (Fin 2)) : -1 ≤ vecCosSim u v := by
  rw [vecCosSim_def]; exact (abs_le.mp (abs_real_inner_div_norm_mul_norm_le_one u v)).1

/-- Upper bound `vecCosSim u v ≤ 1`. -/
theorem vecCosSim_le_one (u v : EuclideanSpace ℝ (Fin 2)) : vecCosSim u v ≤ 1 := by
  rw [vecCosSim_def]; exact (abs_le.mp (abs_real_inner_div_norm_mul_norm_le_one u v)).2

/-- Lower bound `-1 ≤ cosineSimilarity eHat e` for every `N`. -/
theorem neg_one_le_cosineSimilarity {N : ℕ} (eHat e : Fin N → EuclideanSpace ℝ (Fin 2)) :
    -1 ≤ cosineSimilarity eHat e := by
  by_cases hN : N = 0
  · subst hN; simp [cosineSimilarity_def]
  · have hNpos : 0 < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
    rw [cosineSimilarity_def]
    calc
      -1 = (N : ℝ)⁻¹ * ((N : ℝ) * (-1)) := (inv_mul_cancel_left₀ hNpos.ne' (-1)).symm
      _ = (N : ℝ)⁻¹ * ∑ _i : Fin N, (-1 : ℝ) := by simp
      _ ≤ (N : ℝ)⁻¹ * ∑ i : Fin N, vecCosSim (eHat i) (e i) :=
        mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun i _ ↦ neg_one_le_vecCosSim (eHat i) (e i))
          (inv_nonneg.mpr hNpos.le)

/-- Upper bound `cosineSimilarity eHat e ≤ 1` for every `N`. -/
theorem cosineSimilarity_le_one {N : ℕ} (eHat e : Fin N → EuclideanSpace ℝ (Fin 2)) :
    cosineSimilarity eHat e ≤ 1 := by
  by_cases hN : N = 0
  · subst hN; simp [cosineSimilarity_def]
  · have hNpos : 0 < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
    rw [cosineSimilarity_def]
    calc
      (N : ℝ)⁻¹ * ∑ i : Fin N, vecCosSim (eHat i) (e i) ≤ (N : ℝ)⁻¹ * ∑ _i : Fin N, (1 : ℝ) :=
        mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun i _ ↦ vecCosSim_le_one (eHat i) (e i))
          (inv_nonneg.mpr hNpos.le)
      _ = (N : ℝ)⁻¹ * ((N : ℝ) * 1) := by simp
      _ = 1 := inv_mul_cancel_left₀ hNpos.ne' 1

/-- Pointwise cosine similarity is invariant under independent positive scalar rescalings. -/
theorem vecCosSim_smul_smul {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (u v : EuclideanSpace ℝ (Fin 2)) :
    vecCosSim (a • u) (b • v) = vecCosSim u v := by
  rw [vecCosSim_def, vecCosSim_def, real_inner_smul_left, real_inner_smul_right,
    norm_smul, norm_smul, Real.norm_of_nonneg ha.le, Real.norm_of_nonneg hb.le]
  calc
    a * (b * ⟪u, v⟫_ℝ) / (a * ‖u‖ * (b * ‖v‖))
        = ((a * b) * ⟪u, v⟫_ℝ) / ((a * b) * (‖u‖ * ‖v‖)) := by ring
    _ = ⟪u, v⟫_ℝ / (‖u‖ * ‖v‖) := mul_div_mul_left _ _ (mul_ne_zero ha.ne' hb.ne')

private lemma vecCosSim_eq_one_iff_pos_smul {u v : EuclideanSpace ℝ (Fin 2)} (hv : v ≠ 0) :
    vecCosSim u v = 1 ↔ ∃ c : ℝ, 0 < c ∧ u = c • v := by
  rw [vecCosSim_def, real_inner_comm, mul_comm ‖u‖ ‖v‖,
    real_inner_div_norm_mul_norm_eq_one_iff v u]
  exact ⟨fun ⟨_, c, hc, h⟩ ↦ ⟨c, hc, h⟩, fun ⟨c, hc, h⟩ ↦ ⟨hv, c, hc, h⟩⟩

private lemma vecCosSim_eq_neg_one_iff_neg_smul {u v : EuclideanSpace ℝ (Fin 2)} (hv : v ≠ 0) :
    vecCosSim u v = -1 ↔ ∃ c : ℝ, 0 < c ∧ u = (-c) • v := by
  rw [vecCosSim_def, real_inner_comm, mul_comm ‖u‖ ‖v‖,
    real_inner_div_norm_mul_norm_eq_neg_one_iff v u]
  exact ⟨fun ⟨_, r, hr, h⟩ ↦ ⟨-r, neg_pos.mpr hr, by simpa [neg_neg] using h⟩,
    fun ⟨c, hc, h⟩ ↦ ⟨hv, -c, neg_lt_zero.mpr hc, h⟩⟩

private lemma sum_eq_card_iff_of_le_one {N : ℕ} {f : Fin N → ℝ} (hle : ∀ i, f i ≤ 1) :
    (∑ i : Fin N, f i = N) ↔ ∀ i, f i = 1 := by
  have hdiff : ∑ i : Fin N, f i = N ↔ ∑ i : Fin N, (1 - f i) = 0 := by
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  rw [hdiff, Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ sub_nonneg.mpr (hle i))]
  exact ⟨fun h i ↦ (sub_eq_zero.mp (h i (Finset.mem_univ i))).symm,
    fun h i _ ↦ by rw [h i, sub_self]⟩

private lemma sum_eq_neg_card_iff_of_neg_one_le {N : ℕ} {f : Fin N → ℝ} (hle : ∀ i, -1 ≤ f i) :
    (∑ i : Fin N, f i = -(N : ℝ)) ↔ ∀ i, f i = -1 := by
  have hdiff : ∑ i : Fin N, f i = -(N : ℝ) ↔ ∑ i : Fin N, (f i + 1) = 0 := by
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  rw [hdiff, Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ by linarith [hle i])]
  exact ⟨fun h i ↦ by linarith [h i (Finset.mem_univ i)],
    fun h i _ ↦ by rw [h i, neg_add_cancel]⟩

/-- Alignment characterization: for `N > 0` and nowhere-vanishing fields `eHat, e`,
`cosineSimilarity eHat e = 1` if and only if at every node `eHat i` is a strictly positive scalar
multiple of `e i`. -/
theorem cosineSimilarity_eq_one_iff {N : ℕ} (hN : 0 < N)
    {eHat e : Fin N → EuclideanSpace ℝ (Fin 2)} (hne : ∀ i, eHat i ≠ 0 ∧ e i ≠ 0) :
    cosineSimilarity eHat e = 1 ↔ ∀ i, ∃ c : ℝ, 0 < c ∧ eHat i = c • e i := by
  have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  rw [cosineSimilarity_def]
  have hmul : ((N : ℝ)⁻¹ * ∑ i : Fin N, vecCosSim (eHat i) (e i) = 1) ↔
      (∑ i : Fin N, vecCosSim (eHat i) (e i) = (N : ℝ)) := by
    refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, inv_mul_cancel₀ hNne]⟩
    calc
      ∑ i : Fin N, vecCosSim (eHat i) (e i)
          = (N : ℝ) * ((N : ℝ)⁻¹ * ∑ i : Fin N, vecCosSim (eHat i) (e i)) :=
            (mul_inv_cancel_left₀ hNne _).symm
      _ = N := by rw [h, mul_one]
  rw [hmul, sum_eq_card_iff_of_le_one (fun i ↦ vecCosSim_le_one (eHat i) (e i))]
  exact forall_congr' fun i ↦ vecCosSim_eq_one_iff_pos_smul (hne i).2

/-- On `N > 0` nodes with a nowhere-vanishing field, `cosineSimilarity e e = 1`. -/
theorem cosineSimilarity_self {N : ℕ} (hN : 0 < N)
    {e : Fin N → EuclideanSpace ℝ (Fin 2)} (he : ∀ i, e i ≠ 0) :
    cosineSimilarity e e = 1 :=
  (cosineSimilarity_eq_one_iff hN fun i ↦ ⟨he i, he i⟩).mpr fun i ↦
    ⟨1, zero_lt_one, (one_smul ℝ (e i)).symm⟩

/-- If `eHat i` is orthogonal to `e i` at every node, then `cosineSimilarity eHat e = 0`. -/
theorem cosineSimilarity_eq_zero_of_inner_eq_zero {N : ℕ}
    {eHat e : Fin N → EuclideanSpace ℝ (Fin 2)} (horth : ∀ i, ⟪eHat i, e i⟫_ℝ = 0) :
    cosineSimilarity eHat e = 0 := by
  rw [cosineSimilarity_def]
  have hsum : ∑ i : Fin N, vecCosSim (eHat i) (e i) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by rw [vecCosSim_def, horth i, zero_div]
  rw [hsum, mul_zero]

/-- Anti-alignment characterization: for `N > 0` and nowhere-vanishing fields `eHat, e`,
`cosineSimilarity eHat e = -1` if and only if at every node `eHat i` is a strictly negative scalar
multiple of `e i`. -/
theorem cosineSimilarity_eq_neg_one_iff {N : ℕ} (hN : 0 < N)
    {eHat e : Fin N → EuclideanSpace ℝ (Fin 2)} (hne : ∀ i, eHat i ≠ 0 ∧ e i ≠ 0) :
    cosineSimilarity eHat e = -1 ↔ ∀ i, ∃ c : ℝ, 0 < c ∧ eHat i = (-c) • e i := by
  have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  rw [cosineSimilarity_def]
  have hmul : ((N : ℝ)⁻¹ * ∑ i : Fin N, vecCosSim (eHat i) (e i) = -1) ↔
      (∑ i : Fin N, vecCosSim (eHat i) (e i) = -(N : ℝ)) := by
    refine ⟨fun h ↦ ?_, fun h ↦ by rw [h]; simp [inv_mul_cancel₀ hNne]⟩
    calc
      ∑ i : Fin N, vecCosSim (eHat i) (e i)
          = (N : ℝ) * ((N : ℝ)⁻¹ * ∑ i : Fin N, vecCosSim (eHat i) (e i)) :=
            (mul_inv_cancel_left₀ hNne _).symm
      _ = -(N : ℝ) := by rw [h]; ring
  rw [hmul, sum_eq_neg_card_iff_of_neg_one_le (fun i ↦ neg_one_le_vecCosSim (eHat i) (e i))]
  exact forall_congr' fun i ↦ vecCosSim_eq_neg_one_iff_neg_smul (hne i).2

/-- On `N > 0` nodes with a nowhere-vanishing field, `cosineSimilarity (-e) e = -1`. -/
theorem cosineSimilarity_neg_self {N : ℕ} (hN : 0 < N)
    {e : Fin N → EuclideanSpace ℝ (Fin 2)} (he : ∀ i, e i ≠ 0) :
    cosineSimilarity (-e) e = -1 :=
  (cosineSimilarity_eq_neg_one_iff hN fun i ↦ ⟨neg_ne_zero.mpr (he i), he i⟩).mpr
    fun _ ↦ ⟨1, zero_lt_one, by simp⟩

/-- Joint perfect-reconstruction characterization: if `N > 0`, `eHat` and `e` are nowhere
vanishing, `cosineSimilarity eHat e = 1`, and `‖eHat i‖ = ‖e i‖` at every node, then `eHat = e`. -/
theorem eq_of_cosineSimilarity_eq_one_of_norm_eq {N : ℕ} (hN : 0 < N)
    {eHat e : Fin N → EuclideanSpace ℝ (Fin 2)}
    (hne : ∀ i, eHat i ≠ 0 ∧ e i ≠ 0)
    (hcs : cosineSimilarity eHat e = 1) (hnorm : ∀ i, ‖eHat i‖ = ‖e i‖) :
    eHat = e := by
  have halign := (cosineSimilarity_eq_one_iff hN hne).mp hcs
  ext i
  obtain ⟨c, hc, hci⟩ := halign i
  have hc_one : c = 1 := by
    have hnorm_eq : ‖c • e i‖ = ‖e i‖ := by rw [← hci, hnorm i]
    rw [norm_smul, Real.norm_of_nonneg hc.le] at hnorm_eq
    exact mul_right_cancel₀ (norm_ne_zero_iff.mpr (hne i).2) (hnorm_eq.trans (one_mul _).symm)
  rw [hci, hc_one, one_smul]

end CosineSimilarity

/-! ### Non-Vacuity Witnesses -/

section NonVacuity

/-- Concrete 2-channel longitudinal data vector with Euclidean norm `50`. -/
noncomputable def witnessSignal : Fin 2 → ℝ := ![30, 40]

/-- Concrete 2-channel noise vector yielding `40 dB` SNR against `witnessSignal`. -/
noncomputable def witnessNoise40 : Fin 2 → ℝ := ![3 / 10, 4 / 10]

/-- Concrete 2-channel noise vector yielding `20 dB` SNR against `witnessSignal`. -/
noncomputable def witnessNoise20 : Fin 2 → ℝ := ![3, 4]

/-- Concrete SNR calibration witnesses achieving `40 dB` and `20 dB` against `witnessSignal`. -/
theorem signalToNoiseRatioDB_forty_twenty_witness :
    signalToNoiseRatioDB witnessSignal witnessNoise40 = 40 ∧
      signalToNoiseRatioDB witnessSignal witnessNoise20 = 20 := by
  have hs : witnessSignal ≠ 0 := fun h ↦ by have h0 := congrFun h 0; norm_num [witnessSignal] at h0
  have h40 : witnessNoise40 ≠ 0 := fun h ↦ by
    have h0 := congrFun h 0; norm_num [witnessNoise40] at h0
  have h20 : witnessNoise20 ≠ 0 := fun h ↦ by
    have h0 := congrFun h 0; norm_num [witnessNoise20] at h0
  have hn_s : ‖WithLp.toLp 2 witnessSignal‖ = 50 := by
    rw [norm_toLp_eq_sqrt_sum_sq, Fin.sum_univ_two]
    have hsum : (witnessSignal 0) ^ 2 + (witnessSignal 1) ^ 2 = (50 : ℝ) ^ 2 := by
      norm_num [witnessSignal]
    rw [hsum, Real.sqrt_sq (by norm_num)]
  have hn_40 : ‖WithLp.toLp 2 witnessNoise40‖ = 1 / 2 := by
    rw [norm_toLp_eq_sqrt_sum_sq, Fin.sum_univ_two]
    have hsum : (witnessNoise40 0) ^ 2 + (witnessNoise40 1) ^ 2 = (1 / 2 : ℝ) ^ 2 := by
      norm_num [witnessNoise40]
    rw [hsum, Real.sqrt_sq (by norm_num)]
  have hn_20 : ‖WithLp.toLp 2 witnessNoise20‖ = 5 := by
    rw [norm_toLp_eq_sqrt_sum_sq, Fin.sum_univ_two]
    have hsum : (witnessNoise20 0) ^ 2 + (witnessNoise20 1) ^ 2 = (5 : ℝ) ^ 2 := by
      norm_num [witnessNoise20]
    rw [hsum, Real.sqrt_sq (by norm_num)]
  exact ⟨(signalToNoiseRatioDB_eq_forty_iff hs h40).mpr (by rw [hn_s, hn_40]; norm_num),
    (signalToNoiseRatioDB_eq_twenty_iff hs h20).mpr (by rw [hn_s, hn_20]; norm_num)⟩

/-- Non-trivial `N = 2` reference nodal 2D electric field `[(3, 4), (5, 12)]`. -/
noncomputable def witnessFieldActual : Fin 2 → EuclideanSpace ℝ (Fin 2)
  | 0 => WithLp.toLp 2 ![3, 4]
  | 1 => WithLp.toLp 2 ![5, 12]

/-- Doubled aligned `N = 2` reconstructed nodal 2D electric field `[(6, 8), (10, 24)]`. -/
noncomputable def witnessFieldScaled : Fin 2 → EuclideanSpace ℝ (Fin 2)
  | 0 => WithLp.toLp 2 ![6, 8]
  | 1 => WithLp.toLp 2 ![10, 24]

/-- Quarter-turn orthogonal `N = 2` reconstructed nodal 2D electric field `[(-4, 3), (-12, 5)]`. -/
noncomputable def witnessFieldOrth : Fin 2 → EuclideanSpace ℝ (Fin 2)
  | 0 => WithLp.toLp 2 ![-4, 3]
  | 1 => WithLp.toLp 2 ![-12, 5]

private lemma witnessFieldActual_ne_zero : ∀ i, witnessFieldActual i ≠ 0 := by
  intro i h; fin_cases i <;>
    (have h0 := congrFun (congrArg WithLp.ofLp h) 0; norm_num [witnessFieldActual] at h0)

private lemma witnessFieldScaled_eq_two_smul :
    witnessFieldScaled = fun i ↦ (2 : ℝ) • witnessFieldActual i := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [witnessFieldScaled, witnessFieldActual] <;> norm_num

/-- Non-vacuity witness on non-trivial `N = 2` nodal 2D electric fields showing `MR = 2`, `CS = 1`
for a doubled aligned field, `MR = 1`, `CS = 0` for an orthogonal rotated field, and `MR = 1`,
`CS = -1` for the opposite field. -/
theorem metrics_two_node_witness :
    (magnitudeRatio witnessFieldScaled witnessFieldActual = 2 ∧
        cosineSimilarity witnessFieldScaled witnessFieldActual = 1) ∧
      (magnitudeRatio witnessFieldOrth witnessFieldActual = 1 ∧
        cosineSimilarity witnessFieldOrth witnessFieldActual = 0) ∧
      (magnitudeRatio (-witnessFieldActual) witnessFieldActual = 1 ∧
        cosineSimilarity (-witnessFieldActual) witnessFieldActual = -1) := by
  have hne := witnessFieldActual_ne_zero
  have hpos : 0 < (2 : ℕ) := by norm_num
  have hscaled_mr : magnitudeRatio witnessFieldScaled witnessFieldActual = 2 := by
    rw [witnessFieldScaled_eq_two_smul, magnitudeRatio_smul_left (by norm_num),
      magnitudeRatio_self hpos hne, mul_one]
  have hscaled_cs : cosineSimilarity witnessFieldScaled witnessFieldActual = 1 := by
    refine (cosineSimilarity_eq_one_iff hpos fun i ↦ ⟨?_, hne i⟩).mpr fun i ↦
      ⟨2, by norm_num, ?_⟩
    · rw [witnessFieldScaled_eq_two_smul]; exact smul_ne_zero (by norm_num) (hne i)
    · rw [witnessFieldScaled_eq_two_smul]
  have horth_norm : ∀ i, ‖witnessFieldOrth i‖ = ‖witnessFieldActual i‖ := by
    intro i; fin_cases i <;>
      (rw [euclideanFin2_norm_eq, euclideanFin2_norm_eq];
        simp [witnessFieldOrth, witnessFieldActual]; norm_num)
  have horth_inner : ∀ i, ⟪witnessFieldOrth i, witnessFieldActual i⟫_ℝ = 0 := by
    intro i; fin_cases i <;>
      (rw [euclideanFin2_inner_eq]; simp [witnessFieldOrth, witnessFieldActual]; norm_num)
  have hneg_norm : ∀ i, ‖(-witnessFieldActual) i‖ = ‖witnessFieldActual i‖ := fun i ↦ by
    simp [Pi.neg_apply, norm_neg]
  exact ⟨⟨hscaled_mr, hscaled_cs⟩,
    ⟨magnitudeRatio_eq_one_of_norm_eq hpos hne horth_norm,
      cosineSimilarity_eq_zero_of_inner_eq_zero horth_inner⟩,
    ⟨magnitudeRatio_eq_one_of_norm_eq hpos hne hneg_norm, cosineSimilarity_neg_self hpos hne⟩⟩

end NonVacuity

end Papers.arxiv_2407_17918
