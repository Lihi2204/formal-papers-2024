module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Stotsky, "Kaczmarz Projection
   Algorithms in Moving Window: Performance Improvement via Extended Orthogonality &
   Forgetting", arXiv:2405.16903, https://arxiv.org/abs/2405.16903, DOI:
   https://doi.org/10.1007/s11265-024-01915-w. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.Kaczmarz

/-!
# Harmonic Regressor, Oscillating Signal Model, and Classical Kaczmarz Projections

Formalization of the classical Kaczmarz projection algorithm, multi-frequency harmonic regressor,
and oscillating signal model from Section 1 and the signal-model definition in Section 2 of
Alexander Stotsky, *Kaczmarz Projection Algorithms in Moving Window: Performance Improvement via
Extended Orthogonality & Forgetting* (`arXiv:2405.16903v1`, `Kacz_Arxiv.tex`), built directly on
`PaperLib.NumericalAnalysis.LinearAlgebra.Kaczmarz`.

## Main declarations

- **Harmonic regressor & oscillating signal**: `Papers.arxiv_2405_16903.harmonicRegressor`,
  `Papers.arxiv_2405_16903.harmonicRegressor_def`,
  `Papers.arxiv_2405_16903.harmonicRegressor_apply`,
  `Papers.arxiv_2405_16903.harmonicRegressor_even`,
  `Papers.arxiv_2405_16903.harmonicRegressor_odd`,
  `Papers.arxiv_2405_16903.harmonicRegressor_fin_two`,
  `Papers.arxiv_2405_16903.oscillatingSignal`,
  `Papers.arxiv_2405_16903.oscillatingSignal_def`,
  `Papers.arxiv_2405_16903.oscillatingSignal_zero`,
  `Papers.arxiv_2405_16903.oscillatingSignal_add`,
  `Papers.arxiv_2405_16903.oscillatingSignal_smul`,
  `Papers.arxiv_2405_16903.oscillatingSignal_sub`,
  `Papers.arxiv_2405_16903.oscillatingSignal_eq_sum`.
- **Constant squared length & nondegeneracy**:
  `Papers.arxiv_2405_16903.harmonicRegressor_dotProduct_self`,
  `Papers.arxiv_2405_16903.harmonicRegressor_dotProduct_self_eq_const`,
  `Papers.arxiv_2405_16903.norm_sq_toLp_harmonicRegressor`,
  `Papers.arxiv_2405_16903.norm_toLp_harmonicRegressor`,
  `Papers.arxiv_2405_16903.harmonicRegressor_dotProduct_self_pos`,
  `Papers.arxiv_2405_16903.harmonicRegressor_dotProduct_self_ne_zero`,
  `Papers.arxiv_2405_16903.harmonicRegressor_ne_zero`.
- **Single-step classical Kaczmarz on the harmonic regressor**:
  `Papers.arxiv_2405_16903.kaczmarzStep_harmonicRegressor_eq`,
  `Papers.arxiv_2405_16903.harmonicRegressor_dotProduct_kaczmarzStep`,
  `Papers.arxiv_2405_16903.harmonicRegressor_dotProduct_kaczmarzStep_sub_eq_zero`,
  `Papers.arxiv_2405_16903.harmonicRegressor_kaczmarzStep_idem`,
  `Papers.arxiv_2405_16903.harmonicRegressor_mismatch_norm_sq_eq`,
  `Papers.arxiv_2405_16903.harmonicRegressor_mismatch_norm_sq_le`,
  `Papers.arxiv_2405_16903.harmonicRegressor_mismatch_norm_sq_lt`.
- **Multi-step classical Kaczmarz sequence & Lyapunov bounds**:
  `Papers.arxiv_2405_16903.classicalKaczmarzSeq`,
  `Papers.arxiv_2405_16903.classicalKaczmarzSeq_def`,
  `Papers.arxiv_2405_16903.classicalKaczmarzSeq_zero`,
  `Papers.arxiv_2405_16903.classicalKaczmarzSeq_succ`,
  `Papers.arxiv_2405_16903.dotProduct_classicalKaczmarzSeq_succ`,
  `Papers.arxiv_2405_16903.dotProduct_classicalKaczmarzSeq`,
  `Papers.arxiv_2405_16903.dotProduct_classicalKaczmarzSeq_sub_eq_zero_succ`,
  `Papers.arxiv_2405_16903.dotProduct_classicalKaczmarzSeq_sub_eq_zero`,
  `Papers.arxiv_2405_16903.classicalKaczmarzSeq_mismatch_norm_sq_succ_le`,
  `Papers.arxiv_2405_16903.classicalKaczmarzSeq_mismatch_norm_sq_le_of_le`,
  `Papers.arxiv_2405_16903.classicalKaczmarzSeq_mismatch_norm_sq_le`,
  `Papers.arxiv_2405_16903.harmonicRegressor_dotProduct_classicalKaczmarzSeq`,
  `Papers.arxiv_2405_16903.harmonicRegressor_dotProduct_classicalKaczmarzSeq_sub_eq_zero`,
  `Papers.arxiv_2405_16903.harmonicRegressor_classicalKaczmarzSeq_mismatch_norm_sq_le`,
  `Papers.arxiv_2405_16903.harmonicRegressor_classicalKaczmarzSeq_mismatch_norm_sq_le_init`,
  `Papers.arxiv_2405_16903.antitone_harmonicRegressor_classicalKaczmarzSeq_mismatch_norm_sq`,
  `Papers.arxiv_2405_16903.harmonicRegressor_classicalKaczmarzSeq_mismatch_energy_eq`.
- **Concrete two-frequency witness**:
  `Papers.arxiv_2405_16903.harmonicRegressor_classicalKaczmarzSeq_fin_four_witness`.

## Source correspondence

- `Kacz_Arxiv.tex` (`arXiv:2405.16903v1`):
  - Section 1 (lines 150–152), classical Kaczmarz update, exact model output matching
    `φ_k^T θ_k = y_k`, and parameter-mismatch orthogonality `φ_k^T (θ_k - θ_*) = 0`:
    `Papers.arxiv_2405_16903.kaczmarzStep_harmonicRegressor_eq`,
    `Papers.arxiv_2405_16903.harmonicRegressor_dotProduct_kaczmarzStep`,
    `Papers.arxiv_2405_16903.harmonicRegressor_dotProduct_kaczmarzStep_sub_eq_zero`,
    `Papers.arxiv_2405_16903.harmonicRegressor_mismatch_norm_sq_eq`,
    `Papers.arxiv_2405_16903.classicalKaczmarzSeq`,
    `Papers.arxiv_2405_16903.dotProduct_classicalKaczmarzSeq`,
    `Papers.arxiv_2405_16903.dotProduct_classicalKaczmarzSeq_sub_eq_zero`,
    `Papers.arxiv_2405_16903.harmonicRegressor_dotProduct_classicalKaczmarzSeq`,
    `Papers.arxiv_2405_16903.harmonicRegressor_dotProduct_classicalKaczmarzSeq_sub_eq_zero`,
    `Papers.arxiv_2405_16903.harmonicRegressor_classicalKaczmarzSeq_mismatch_norm_sq_le`,
    `Papers.arxiv_2405_16903.harmonicRegressor_classicalKaczmarzSeq_mismatch_energy_eq`.
  - Section 1 (lines 153–154), constant squared Euclidean length `φ_k^T φ_k = h + 1` depending
    only on the number of frequencies:
    `Papers.arxiv_2405_16903.harmonicRegressor_dotProduct_self`,
    `Papers.arxiv_2405_16903.harmonicRegressor_dotProduct_self_eq_const`,
    `Papers.arxiv_2405_16903.norm_sq_toLp_harmonicRegressor`,
    `Papers.arxiv_2405_16903.norm_toLp_harmonicRegressor`,
    `Papers.arxiv_2405_16903.harmonicRegressor_dotProduct_self_pos`,
    `Papers.arxiv_2405_16903.harmonicRegressor_dotProduct_self_ne_zero`,
    `Papers.arxiv_2405_16903.harmonicRegressor_ne_zero`.
  - Section 2 (lines 176–179), multi-frequency harmonic regressor and oscillating signal model
    `y_k = φ_k^T θ_*`: `Papers.arxiv_2405_16903.harmonicRegressor`,
    `Papers.arxiv_2405_16903.harmonicRegressor_even`,
    `Papers.arxiv_2405_16903.harmonicRegressor_odd`,
    `Papers.arxiv_2405_16903.harmonicRegressor_fin_two`,
    `Papers.arxiv_2405_16903.oscillatingSignal`,
    `Papers.arxiv_2405_16903.oscillatingSignal_eq_sum`.
-/

@[expose] public section

namespace Papers.arxiv_2405_16903

open Matrix

/-! ### 1. Multi-Frequency Harmonic Regressor and Oscillating Signal -/

section HarmonicRegressorDefs

private lemma sum_fin_two_mul (n : ℕ) (f : Fin (2 * n) → ℝ) :
    ∑ i : Fin (2 * n), f i =
      ∑ m : Fin n, (f ⟨2 * m.val, by omega⟩ + f ⟨2 * m.val + 1, by omega⟩) := by
  let e : Fin n × Fin 2 ≃ Fin (2 * n) :=
    { toFun := fun p ↦ ⟨2 * p.1.val + p.2.val, by omega⟩
      invFun := fun i ↦ (⟨i.val / 2, by omega⟩, ⟨i.val % 2, by omega⟩)
      left_inv := fun p ↦ by
        ext
        · change (2 * p.1.val + p.2.val) / 2 = p.1.val
          omega
        · change (2 * p.1.val + p.2.val) % 2 = p.2.val
          omega
      right_inv := fun i ↦ by
        ext
        change 2 * (i.val / 2) + i.val % 2 = i.val
        omega }
  rw [← Fintype.sum_equiv e (fun p ↦ f (e p)) f (fun _ ↦ rfl), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [Fin.sum_univ_two]
  rfl

/-- Multi-frequency harmonic regressor vector in `ℝ^{2(h+1)}` at discrete step `k` with
frequencies `q : Fin (h + 1) → ℝ`, interleaving `cos (q m * k)` and `sin (q m * k)`. -/
noncomputable def harmonicRegressor {h : ℕ} (q : Fin (h + 1) → ℝ) (k : ℕ) :
    Fin (2 * (h + 1)) → ℝ :=
  fun i ↦
    if i.val % 2 = 0 then Real.cos (q ⟨i.val / 2, by omega⟩ * (k : ℝ))
    else Real.sin (q ⟨i.val / 2, by omega⟩ * (k : ℝ))

/-- Definitional formula for `Papers.arxiv_2405_16903.harmonicRegressor`. -/
theorem harmonicRegressor_def {h : ℕ} (q : Fin (h + 1) → ℝ) (k : ℕ) :
    harmonicRegressor q k =
      fun i ↦
        if i.val % 2 = 0 then Real.cos (q ⟨i.val / 2, by omega⟩ * (k : ℝ))
        else Real.sin (q ⟨i.val / 2, by omega⟩ * (k : ℝ)) := rfl

/-- Entrywise evaluation of `Papers.arxiv_2405_16903.harmonicRegressor`. -/
theorem harmonicRegressor_apply {h : ℕ} (q : Fin (h + 1) → ℝ) (k : ℕ)
    (i : Fin (2 * (h + 1))) :
    harmonicRegressor q k i =
      if i.val % 2 = 0 then Real.cos (q ⟨i.val / 2, by omega⟩ * (k : ℝ))
      else Real.sin (q ⟨i.val / 2, by omega⟩ * (k : ℝ)) := rfl

/-- Even entries of `Papers.arxiv_2405_16903.harmonicRegressor` evaluate to cosines at the
corresponding frequency. -/
@[simp, grind =]
theorem harmonicRegressor_even {h : ℕ} (q : Fin (h + 1) → ℝ) (k : ℕ) (m : Fin (h + 1))
    (hm : 2 * m.val < 2 * (h + 1)) :
    harmonicRegressor q k ⟨2 * m.val, hm⟩ = Real.cos (q m * (k : ℝ)) := by
  rw [harmonicRegressor_apply]
  have hmod : (2 * m.val) % 2 = 0 := by omega
  simp [hmod]

/-- Odd entries of `Papers.arxiv_2405_16903.harmonicRegressor` evaluate to sines at the
corresponding frequency. -/
@[simp, grind =]
theorem harmonicRegressor_odd {h : ℕ} (q : Fin (h + 1) → ℝ) (k : ℕ) (m : Fin (h + 1))
    (hm : 2 * m.val + 1 < 2 * (h + 1)) :
    harmonicRegressor q k ⟨2 * m.val + 1, hm⟩ = Real.sin (q m * (k : ℝ)) := by
  rw [harmonicRegressor_apply]
  have hdiv : (⟨(2 * m.val + 1) / 2, by omega⟩ : Fin (h + 1)) = m := by
    ext; change (2 * m.val + 1) / 2 = m.val; omega
  simp [hdiv]

/-- Single-frequency specialization (`h = 0`) of `Papers.arxiv_2405_16903.harmonicRegressor` as a
two-element vector `[cos (q 0 * k), sin (q 0 * k)]`. -/
theorem harmonicRegressor_fin_two (q : Fin 1 → ℝ) (k : ℕ) :
    harmonicRegressor q k = ![Real.cos (q 0 * (k : ℝ)), Real.sin (q 0 * (k : ℝ))] := by
  ext i
  fin_cases i
  · simpa using harmonicRegressor_even q k 0 (by decide)
  · simpa using harmonicRegressor_odd q k 0 (by decide)

/-- Oscillating signal `φ_k ⬝ᵥ θ_*` generated by the multi-frequency harmonic regressor and
parameter vector `θ_star`. -/
noncomputable def oscillatingSignal {h : ℕ} (q : Fin (h + 1) → ℝ)
    (θ_star : Fin (2 * (h + 1)) → ℝ) (k : ℕ) : ℝ :=
  harmonicRegressor q k ⬝ᵥ θ_star

/-- Definitional formula for `Papers.arxiv_2405_16903.oscillatingSignal`. -/
theorem oscillatingSignal_def {h : ℕ} (q : Fin (h + 1) → ℝ)
    (θ_star : Fin (2 * (h + 1)) → ℝ) (k : ℕ) :
    oscillatingSignal q θ_star k = harmonicRegressor q k ⬝ᵥ θ_star := rfl

@[simp, grind =]
theorem oscillatingSignal_zero {h : ℕ} (q : Fin (h + 1) → ℝ) (k : ℕ) :
    oscillatingSignal q 0 k = 0 := by
  simp [oscillatingSignal_def]

@[simp, grind =]
theorem oscillatingSignal_add {h : ℕ} (q : Fin (h + 1) → ℝ)
    (θ₁ θ₂ : Fin (2 * (h + 1)) → ℝ) (k : ℕ) :
    oscillatingSignal q (θ₁ + θ₂) k =
      oscillatingSignal q θ₁ k + oscillatingSignal q θ₂ k := by
  simp [oscillatingSignal_def, dotProduct_add]

@[simp, grind =]
theorem oscillatingSignal_smul {h : ℕ} (q : Fin (h + 1) → ℝ) (c : ℝ)
    (θ_star : Fin (2 * (h + 1)) → ℝ) (k : ℕ) :
    oscillatingSignal q (c • θ_star) k = c * oscillatingSignal q θ_star k := by
  simp [oscillatingSignal_def, dotProduct_smul, smul_eq_mul]

@[simp, grind =]
theorem oscillatingSignal_sub {h : ℕ} (q : Fin (h + 1) → ℝ)
    (θ₁ θ₂ : Fin (2 * (h + 1)) → ℝ) (k : ℕ) :
    oscillatingSignal q (θ₁ - θ₂) k =
      oscillatingSignal q θ₁ k - oscillatingSignal q θ₂ k := by
  simp [oscillatingSignal_def, dotProduct_sub]

/-- Explicit trigonometric Fourier-sum expansion of `Papers.arxiv_2405_16903.oscillatingSignal`. -/
theorem oscillatingSignal_eq_sum {h : ℕ} (q : Fin (h + 1) → ℝ)
    (θ_star : Fin (2 * (h + 1)) → ℝ) (k : ℕ) :
    oscillatingSignal q θ_star k =
      ∑ m : Fin (h + 1),
        (Real.cos (q m * (k : ℝ)) * θ_star ⟨2 * m.val, by omega⟩ +
          Real.sin (q m * (k : ℝ)) * θ_star ⟨2 * m.val + 1, by omega⟩) := by
  rw [oscillatingSignal_def, dotProduct, sum_fin_two_mul]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [harmonicRegressor_even, harmonicRegressor_odd]

end HarmonicRegressorDefs

/-! ### 2. Constant Squared Euclidean Length of the Harmonic Regressor -/

section HarmonicRegressorNorm

/-- The squared Euclidean length of `harmonicRegressor q k` equals the number of frequencies
`h + 1`, independently of both `q` and `k`. -/
@[simp, grind =]
theorem harmonicRegressor_dotProduct_self {h : ℕ} (q : Fin (h + 1) → ℝ) (k : ℕ) :
    harmonicRegressor q k ⬝ᵥ harmonicRegressor q k = (h : ℝ) + 1 := by
  rw [dotProduct, sum_fin_two_mul]
  have hsum :
      (∑ m : Fin (h + 1),
        (harmonicRegressor q k ⟨2 * m.val, by omega⟩ *
            harmonicRegressor q k ⟨2 * m.val, by omega⟩ +
          harmonicRegressor q k ⟨2 * m.val + 1, by omega⟩ *
            harmonicRegressor q k ⟨2 * m.val + 1, by omega⟩)) =
        ∑ _m : Fin (h + 1), (1 : ℝ) := by
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [harmonicRegressor_even, harmonicRegressor_odd, ← sq, ← sq, Real.cos_sq_add_sin_sq]
  rw [hsum]
  simp [Nat.cast_add, Nat.cast_one]

/-- The squared Euclidean length of `harmonicRegressor` is invariant across arbitrary frequency
vectors and time steps. -/
theorem harmonicRegressor_dotProduct_self_eq_const {h : ℕ} (q₁ q₂ : Fin (h + 1) → ℝ)
    (k₁ k₂ : ℕ) :
    harmonicRegressor q₁ k₁ ⬝ᵥ harmonicRegressor q₁ k₁ =
      harmonicRegressor q₂ k₂ ⬝ᵥ harmonicRegressor q₂ k₂ := by
  rw [harmonicRegressor_dotProduct_self, harmonicRegressor_dotProduct_self]

/-- Squared Euclidean `L²` norm of `WithLp.toLp 2 (harmonicRegressor q k)`. -/
theorem norm_sq_toLp_harmonicRegressor {h : ℕ} (q : Fin (h + 1) → ℝ) (k : ℕ) :
    ‖WithLp.toLp 2 (harmonicRegressor q k)‖ ^ 2 = (h : ℝ) + 1 := by
  rw [EuclideanSpace.norm_sq_eq]
  simpa [dotProduct, sq] using harmonicRegressor_dotProduct_self q k

/-- Euclidean `L²` norm of `WithLp.toLp 2 (harmonicRegressor q k)`. -/
theorem norm_toLp_harmonicRegressor {h : ℕ} (q : Fin (h + 1) → ℝ) (k : ℕ) :
    ‖WithLp.toLp 2 (harmonicRegressor q k)‖ = Real.sqrt ((h : ℝ) + 1) := by
  rw [← Real.sqrt_sq (norm_nonneg _), norm_sq_toLp_harmonicRegressor]

/-- Strict positivity of the squared Euclidean length of `harmonicRegressor q k`. -/
theorem harmonicRegressor_dotProduct_self_pos {h : ℕ} (q : Fin (h + 1) → ℝ) (k : ℕ) :
    0 < harmonicRegressor q k ⬝ᵥ harmonicRegressor q k := by
  rw [harmonicRegressor_dotProduct_self]
  positivity

/-- Nonvanishing of the squared Euclidean length of `harmonicRegressor q k`. -/
theorem harmonicRegressor_dotProduct_self_ne_zero {h : ℕ} (q : Fin (h + 1) → ℝ) (k : ℕ) :
    harmonicRegressor q k ⬝ᵥ harmonicRegressor q k ≠ 0 :=
  (harmonicRegressor_dotProduct_self_pos q k).ne'

/-- The harmonic regressor `harmonicRegressor q k` is never the zero vector. -/
theorem harmonicRegressor_ne_zero {h : ℕ} (q : Fin (h + 1) → ℝ) (k : ℕ) :
    harmonicRegressor q k ≠ 0 :=
  dotProduct_self_ne_zero_iff.mp (harmonicRegressor_dotProduct_self_ne_zero q k)

end HarmonicRegressorNorm

/-! ### 3. Classical Kaczmarz Step on the Harmonic Regressor -/

section HarmonicKaczmarzStep

/-- Constant-denominator specialization of `Matrix.kaczmarzStep` on `harmonicRegressor q k`. -/
theorem kaczmarzStep_harmonicRegressor_eq {h : ℕ} (q : Fin (h + 1) → ℝ) (k : ℕ) (y_k : ℝ)
    (θ_prev : Fin (2 * (h + 1)) → ℝ) :
    kaczmarzStep (harmonicRegressor q k) y_k θ_prev =
      θ_prev -
        ((harmonicRegressor q k ⬝ᵥ θ_prev - y_k) / ((h : ℝ) + 1)) •
          harmonicRegressor q k := by
  rw [kaczmarzStep_def, harmonicRegressor_dotProduct_self]

/-- Unconditional exact model output matching after one `kaczmarzStep` on `harmonicRegressor`. -/
theorem harmonicRegressor_dotProduct_kaczmarzStep {h : ℕ} (q : Fin (h + 1) → ℝ) (k : ℕ)
    (y_k : ℝ) (θ_prev : Fin (2 * (h + 1)) → ℝ) :
    harmonicRegressor q k ⬝ᵥ kaczmarzStep (harmonicRegressor q k) y_k θ_prev = y_k :=
  dotProduct_kaczmarzStep (harmonicRegressor_dotProduct_self_ne_zero q k) y_k θ_prev

/-- Unconditional parameter-mismatch orthogonality for `kaczmarzStep` on `harmonicRegressor`
with measured signal `oscillatingSignal q θ_star k`. -/
theorem harmonicRegressor_dotProduct_kaczmarzStep_sub_eq_zero {h : ℕ}
    (q : Fin (h + 1) → ℝ) (k : ℕ) (θ_prev θ_star : Fin (2 * (h + 1)) → ℝ) :
    harmonicRegressor q k ⬝ᵥ
        (kaczmarzStep (harmonicRegressor q k) (oscillatingSignal q θ_star k) θ_prev - θ_star) =
      0 :=
  dotProduct_kaczmarzStep_sub_eq_zero (harmonicRegressor_dotProduct_self_ne_zero q k)
    (oscillatingSignal_def q θ_star k).symm

/-- Idempotence of `kaczmarzStep` on `harmonicRegressor`. -/
theorem harmonicRegressor_kaczmarzStep_idem {h : ℕ} (q : Fin (h + 1) → ℝ) (k : ℕ)
    (y_k : ℝ) (θ_prev : Fin (2 * (h + 1)) → ℝ) :
    kaczmarzStep (harmonicRegressor q k) y_k
        (kaczmarzStep (harmonicRegressor q k) y_k θ_prev) =
      kaczmarzStep (harmonicRegressor q k) y_k θ_prev :=
  kaczmarzStep_idem (harmonicRegressor_dotProduct_self_ne_zero q k) y_k θ_prev

/-- Exact Pythagorean parameter-mismatch norm reduction for one classical Kaczmarz step on
`harmonicRegressor`. -/
theorem harmonicRegressor_mismatch_norm_sq_eq {h : ℕ} (q : Fin (h + 1) → ℝ) (k : ℕ)
    (θ_prev θ_star : Fin (2 * (h + 1)) → ℝ) :
    (θ_prev - θ_star) ⬝ᵥ (θ_prev - θ_star) =
      (kaczmarzStep (harmonicRegressor q k) (oscillatingSignal q θ_star k) θ_prev - θ_star) ⬝ᵥ
          (kaczmarzStep (harmonicRegressor q k) (oscillatingSignal q θ_star k) θ_prev - θ_star) +
        (harmonicRegressor q k ⬝ᵥ θ_prev - oscillatingSignal q θ_star k) ^ 2 /
          ((h : ℝ) + 1) := by
  have hsplit := dotProduct_sub_self_eq_kaczmarzStep_add (harmonicRegressor_ne_zero q k)
    (x := θ_prev) (oscillatingSignal_def q θ_star k).symm
  dsimp only at hsplit
  rwa [harmonicRegressor_dotProduct_self] at hsplit

/-- Single-step monotone Lyapunov decrease of the squared parameter mismatch on
`harmonicRegressor`. -/
theorem harmonicRegressor_mismatch_norm_sq_le {h : ℕ} (q : Fin (h + 1) → ℝ) (k : ℕ)
    (θ_prev θ_star : Fin (2 * (h + 1)) → ℝ) :
    (kaczmarzStep (harmonicRegressor q k) (oscillatingSignal q θ_star k) θ_prev - θ_star) ⬝ᵥ
        (kaczmarzStep (harmonicRegressor q k) (oscillatingSignal q θ_star k) θ_prev - θ_star) ≤
      (θ_prev - θ_star) ⬝ᵥ (θ_prev - θ_star) :=
  dotProduct_kaczmarzStep_sub_self_le (harmonicRegressor_ne_zero q k)
    (oscillatingSignal_def q θ_star k).symm

/-- Strict single-step Lyapunov decrease of the squared parameter mismatch on `harmonicRegressor`
whenever the prior prediction mismatches `oscillatingSignal q θ_star k`. -/
theorem harmonicRegressor_mismatch_norm_sq_lt {h : ℕ} (q : Fin (h + 1) → ℝ) (k : ℕ)
    {θ_prev θ_star : Fin (2 * (h + 1)) → ℝ}
    (hne : harmonicRegressor q k ⬝ᵥ θ_prev ≠ oscillatingSignal q θ_star k) :
    (kaczmarzStep (harmonicRegressor q k) (oscillatingSignal q θ_star k) θ_prev - θ_star) ⬝ᵥ
        (kaczmarzStep (harmonicRegressor q k) (oscillatingSignal q θ_star k) θ_prev - θ_star) <
      (θ_prev - θ_star) ⬝ᵥ (θ_prev - θ_star) :=
  dotProduct_kaczmarzStep_sub_self_lt (harmonicRegressor_ne_zero q k)
    (oscillatingSignal_def q θ_star k).symm hne

end HarmonicKaczmarzStep

/-! ### 4. Multi-Step Classical Kaczmarz Sequence and Monotone Error Bound -/

section ClassicalKaczmarzSeq

/-- Multi-step classical Kaczmarz sequence starting at `θ₀` and applying
`kaczmarzStep (φ (k + 1)) (y (k + 1))` at step `k + 1`. -/
noncomputable def classicalKaczmarzSeq {n : Type*} [Fintype n] (φ : ℕ → n → ℝ) (y : ℕ → ℝ)
    (θ₀ : n → ℝ) : ℕ → n → ℝ
  | 0 => θ₀
  | k + 1 => kaczmarzStep (φ (k + 1)) (y (k + 1)) (classicalKaczmarzSeq φ y θ₀ k)

/-- Initial iterate (`k = 0`) of `Papers.arxiv_2405_16903.classicalKaczmarzSeq`. -/
@[simp, grind =]
theorem classicalKaczmarzSeq_zero {n : Type*} [Fintype n] (φ : ℕ → n → ℝ) (y : ℕ → ℝ)
    (θ₀ : n → ℝ) :
    classicalKaczmarzSeq φ y θ₀ 0 = θ₀ := rfl

/-- Recursive update equation (`k + 1`) of `Papers.arxiv_2405_16903.classicalKaczmarzSeq`. -/
@[simp, grind =]
theorem classicalKaczmarzSeq_succ {n : Type*} [Fintype n] (φ : ℕ → n → ℝ) (y : ℕ → ℝ)
    (θ₀ : n → ℝ) (k : ℕ) :
    classicalKaczmarzSeq φ y θ₀ (k + 1) =
      kaczmarzStep (φ (k + 1)) (y (k + 1)) (classicalKaczmarzSeq φ y θ₀ k) := rfl

/-- Definitional recursion formula for `Papers.arxiv_2405_16903.classicalKaczmarzSeq`. -/
theorem classicalKaczmarzSeq_def {n : Type*} [Fintype n] (φ : ℕ → n → ℝ) (y : ℕ → ℝ)
    (θ₀ : n → ℝ) (k : ℕ) :
    classicalKaczmarzSeq φ y θ₀ k =
      Nat.rec θ₀ (fun j prev ↦ kaczmarzStep (φ (j + 1)) (y (j + 1)) prev) k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [classicalKaczmarzSeq_succ, ih]

/-- Exact model output matching at step `k + 1` of `classicalKaczmarzSeq` when `φ (k + 1) ≠ 0`. -/
theorem dotProduct_classicalKaczmarzSeq_succ {n : Type*} [Fintype n] (φ : ℕ → n → ℝ)
    (y : ℕ → ℝ) (θ₀ : n → ℝ) {k : ℕ} (hφ : φ (k + 1) ≠ 0) :
    φ (k + 1) ⬝ᵥ classicalKaczmarzSeq φ y θ₀ (k + 1) = y (k + 1) := by
  rw [classicalKaczmarzSeq_succ]
  exact dotProduct_kaczmarzStep_of_ne_zero hφ (y (k + 1)) (classicalKaczmarzSeq φ y θ₀ k)

/-- Exact model output matching at every step `1 ≤ k` of `classicalKaczmarzSeq` when
`φ k ≠ 0`. -/
theorem dotProduct_classicalKaczmarzSeq {n : Type*} [Fintype n] (φ : ℕ → n → ℝ) (y : ℕ → ℝ)
    (θ₀ : n → ℝ) {k : ℕ} (hk : 1 ≤ k) (hφ : φ k ≠ 0) :
    φ k ⬝ᵥ classicalKaczmarzSeq φ y θ₀ k = y k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hk)
  exact dotProduct_classicalKaczmarzSeq_succ φ y θ₀ hφ

/-- Parameter-mismatch orthogonality at step `k + 1` of `classicalKaczmarzSeq` when
`φ (k + 1) ≠ 0` and `φ (k + 1) ⬝ᵥ θ_star = y (k + 1)`. -/
theorem dotProduct_classicalKaczmarzSeq_sub_eq_zero_succ {n : Type*} [Fintype n]
    (φ : ℕ → n → ℝ) (y : ℕ → ℝ) (θ₀ θ_star : n → ℝ) {k : ℕ} (hφ : φ (k + 1) ≠ 0)
    (hy : φ (k + 1) ⬝ᵥ θ_star = y (k + 1)) :
    φ (k + 1) ⬝ᵥ (classicalKaczmarzSeq φ y θ₀ (k + 1) - θ_star) = 0 := by
  rw [classicalKaczmarzSeq_succ]
  exact dotProduct_kaczmarzStep_sub_eq_zero_of_ne_zero hφ hy

/-- Parameter-mismatch orthogonality at every step `1 ≤ k` of `classicalKaczmarzSeq` when
`φ k ≠ 0` and `φ k ⬝ᵥ θ_star = y k`. -/
theorem dotProduct_classicalKaczmarzSeq_sub_eq_zero {n : Type*} [Fintype n] (φ : ℕ → n → ℝ)
    (y : ℕ → ℝ) (θ₀ θ_star : n → ℝ) {k : ℕ} (hk : 1 ≤ k) (hφ : φ k ≠ 0)
    (hy : φ k ⬝ᵥ θ_star = y k) :
    φ k ⬝ᵥ (classicalKaczmarzSeq φ y θ₀ k - θ_star) = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hk)
  exact dotProduct_classicalKaczmarzSeq_sub_eq_zero_succ φ y θ₀ θ_star hφ hy

/-- Single-step monotone Lyapunov mismatch bound for `classicalKaczmarzSeq`. -/
theorem classicalKaczmarzSeq_mismatch_norm_sq_succ_le {n : Type*} [Fintype n]
    (φ : ℕ → n → ℝ) (y : ℕ → ℝ) (θ₀ θ_star : n → ℝ) (k : ℕ) (hφ : φ (k + 1) ≠ 0)
    (hy : φ (k + 1) ⬝ᵥ θ_star = y (k + 1)) :
    (classicalKaczmarzSeq φ y θ₀ (k + 1) - θ_star) ⬝ᵥ
        (classicalKaczmarzSeq φ y θ₀ (k + 1) - θ_star) ≤
      (classicalKaczmarzSeq φ y θ₀ k - θ_star) ⬝ᵥ
        (classicalKaczmarzSeq φ y θ₀ k - θ_star) := by
  rw [classicalKaczmarzSeq_succ]
  exact dotProduct_kaczmarzStep_sub_self_le hφ hy

/-- Multi-step monotone Lyapunov mismatch bound across `j ≤ k` for `classicalKaczmarzSeq`. -/
theorem classicalKaczmarzSeq_mismatch_norm_sq_le_of_le {n : Type*} [Fintype n]
    (φ : ℕ → n → ℝ) (y : ℕ → ℝ) (θ₀ θ_star : n → ℝ) {j k : ℕ} (hjk : j ≤ k)
    (hφ : ∀ i, j < i → i ≤ k → φ i ≠ 0)
    (hy : ∀ i, j < i → i ≤ k → φ i ⬝ᵥ θ_star = y i) :
    (classicalKaczmarzSeq φ y θ₀ k - θ_star) ⬝ᵥ
        (classicalKaczmarzSeq φ y θ₀ k - θ_star) ≤
      (classicalKaczmarzSeq φ y θ₀ j - θ_star) ⬝ᵥ
        (classicalKaczmarzSeq φ y θ₀ j - θ_star) := by
  induction k with
  | zero =>
      obtain rfl : j = 0 := Nat.le_zero.mp hjk
      exact le_rfl
  | succ k ih =>
      rcases Nat.eq_or_lt_of_le hjk with rfl | hlt
      · exact le_rfl
      · have hjk' : j ≤ k := Nat.lt_succ_iff.mp hlt
        have ih' := ih hjk'
          (fun i hi1 hi2 ↦ hφ i hi1 (Nat.le_succ_of_le hi2))
          (fun i hi1 hi2 ↦ hy i hi1 (Nat.le_succ_of_le hi2))
        have hstep := classicalKaczmarzSeq_mismatch_norm_sq_succ_le φ y θ₀ θ_star k
          (hφ (k + 1) hlt le_rfl) (hy (k + 1) hlt le_rfl)
        exact le_trans hstep ih'

/-- Monotone Lyapunov mismatch bound across `k` steps relative to the initial mismatch
`θ₀ - θ_star`. -/
theorem classicalKaczmarzSeq_mismatch_norm_sq_le {n : Type*} [Fintype n] (φ : ℕ → n → ℝ)
    (y : ℕ → ℝ) (θ₀ θ_star : n → ℝ) (k : ℕ) (hφ : ∀ i, 1 ≤ i → i ≤ k → φ i ≠ 0)
    (hy : ∀ i, 1 ≤ i → i ≤ k → φ i ⬝ᵥ θ_star = y i) :
    (classicalKaczmarzSeq φ y θ₀ k - θ_star) ⬝ᵥ
        (classicalKaczmarzSeq φ y θ₀ k - θ_star) ≤
      (θ₀ - θ_star) ⬝ᵥ (θ₀ - θ_star) := by
  simpa only [classicalKaczmarzSeq_zero] using
    classicalKaczmarzSeq_mismatch_norm_sq_le_of_le φ y θ₀ θ_star (Nat.zero_le k)
      (fun i hi1 hi2 ↦ hφ i hi1 hi2) (fun i hi1 hi2 ↦ hy i hi1 hi2)

/-- Unconditional exact model output matching at every step `1 ≤ k` of `classicalKaczmarzSeq`
driven by `harmonicRegressor q`. -/
theorem harmonicRegressor_dotProduct_classicalKaczmarzSeq {h : ℕ} (q : Fin (h + 1) → ℝ)
    (y : ℕ → ℝ) (θ₀ : Fin (2 * (h + 1)) → ℝ) {k : ℕ} (hk : 1 ≤ k) :
    harmonicRegressor q k ⬝ᵥ classicalKaczmarzSeq (harmonicRegressor q) y θ₀ k = y k :=
  dotProduct_classicalKaczmarzSeq (harmonicRegressor q) y θ₀ hk
    (harmonicRegressor_ne_zero q k)

/-- Unconditional parameter-mismatch orthogonality at every step `1 ≤ k` of
`classicalKaczmarzSeq` driven by `harmonicRegressor q` and `oscillatingSignal q θ_star`. -/
theorem harmonicRegressor_dotProduct_classicalKaczmarzSeq_sub_eq_zero {h : ℕ}
    (q : Fin (h + 1) → ℝ) (θ₀ θ_star : Fin (2 * (h + 1)) → ℝ) {k : ℕ} (hk : 1 ≤ k) :
    harmonicRegressor q k ⬝ᵥ
        (classicalKaczmarzSeq (harmonicRegressor q) (oscillatingSignal q θ_star) θ₀ k -
          θ_star) =
      0 :=
  dotProduct_classicalKaczmarzSeq_sub_eq_zero (harmonicRegressor q)
    (oscillatingSignal q θ_star) θ₀ θ_star hk (harmonicRegressor_ne_zero q k)
    (oscillatingSignal_def q θ_star k).symm

/-- Unconditional monotone Lyapunov mismatch bound across `j ≤ k` for `classicalKaczmarzSeq`
driven by `harmonicRegressor q` and `oscillatingSignal q θ_star`. -/
theorem harmonicRegressor_classicalKaczmarzSeq_mismatch_norm_sq_le {h : ℕ}
    (q : Fin (h + 1) → ℝ) (θ₀ θ_star : Fin (2 * (h + 1)) → ℝ) {j k : ℕ} (hjk : j ≤ k) :
    let θ := classicalKaczmarzSeq (harmonicRegressor q) (oscillatingSignal q θ_star) θ₀
    (θ k - θ_star) ⬝ᵥ (θ k - θ_star) ≤ (θ j - θ_star) ⬝ᵥ (θ j - θ_star) :=
  classicalKaczmarzSeq_mismatch_norm_sq_le_of_le (harmonicRegressor q)
    (oscillatingSignal q θ_star) θ₀ θ_star hjk
    (fun i _ _ ↦ harmonicRegressor_ne_zero q i)
    (fun i _ _ ↦ (oscillatingSignal_def q θ_star i).symm)

/-- Unconditional monotone Lyapunov mismatch bound relative to `θ₀ - θ_star` for
`classicalKaczmarzSeq` driven by `harmonicRegressor q` and `oscillatingSignal q θ_star`. -/
theorem harmonicRegressor_classicalKaczmarzSeq_mismatch_norm_sq_le_init {h : ℕ}
    (q : Fin (h + 1) → ℝ) (θ₀ θ_star : Fin (2 * (h + 1)) → ℝ) (k : ℕ) :
    let θ := classicalKaczmarzSeq (harmonicRegressor q) (oscillatingSignal q θ_star) θ₀
    (θ k - θ_star) ⬝ᵥ (θ k - θ_star) ≤ (θ₀ - θ_star) ⬝ᵥ (θ₀ - θ_star) := by
  simpa only [classicalKaczmarzSeq_zero] using
    harmonicRegressor_classicalKaczmarzSeq_mismatch_norm_sq_le q θ₀ θ_star (Nat.zero_le k)

/-- Antitonicity of the squared parameter-mismatch Lyapunov functional along
`classicalKaczmarzSeq` driven by `harmonicRegressor q` and `oscillatingSignal q θ_star`. -/
theorem antitone_harmonicRegressor_classicalKaczmarzSeq_mismatch_norm_sq {h : ℕ}
    (q : Fin (h + 1) → ℝ) (θ₀ θ_star : Fin (2 * (h + 1)) → ℝ) :
    Antitone (fun k ↦
      (classicalKaczmarzSeq (harmonicRegressor q) (oscillatingSignal q θ_star) θ₀ k - θ_star) ⬝ᵥ
        (classicalKaczmarzSeq (harmonicRegressor q) (oscillatingSignal q θ_star) θ₀ k - θ_star)) :=
  fun _ _ hjk ↦ harmonicRegressor_classicalKaczmarzSeq_mismatch_norm_sq_le q θ₀ θ_star hjk

/-- Exact `k`-step energy-dissipation identity for `classicalKaczmarzSeq` driven by
`harmonicRegressor q` and `oscillatingSignal q θ_star`. -/
theorem harmonicRegressor_classicalKaczmarzSeq_mismatch_energy_eq {h : ℕ}
    (q : Fin (h + 1) → ℝ) (θ₀ θ_star : Fin (2 * (h + 1)) → ℝ) (k : ℕ) :
    let θ := classicalKaczmarzSeq (harmonicRegressor q) (oscillatingSignal q θ_star) θ₀
    (θ k - θ_star) ⬝ᵥ (θ k - θ_star) +
        (∑ i ∈ Finset.range k,
          (harmonicRegressor q (i + 1) ⬝ᵥ θ i - oscillatingSignal q θ_star (i + 1)) ^ 2) /
          ((h : ℝ) + 1) =
      (θ₀ - θ_star) ⬝ᵥ (θ₀ - θ_star) := by
  intro θ
  induction k with
  | zero => simp [θ]
  | succ k ih =>
      have hstep := harmonicRegressor_mismatch_norm_sq_eq q (k + 1) (θ k) θ_star
      change (θ k - θ_star) ⬝ᵥ (θ k - θ_star) =
          (θ (k + 1) - θ_star) ⬝ᵥ (θ (k + 1) - θ_star) +
            (harmonicRegressor q (k + 1) ⬝ᵥ θ k - oscillatingSignal q θ_star (k + 1)) ^ 2 /
              ((h : ℝ) + 1) at hstep
      rw [Finset.sum_range_succ, add_div]
      linarith

end ClassicalKaczmarzSeq

/-! ### 5. Concrete Two-Frequency Witness -/

section Witnesses

/-- Concrete two-frequency (`h = 1`, `ℝ^4`) witness verifying the interleaved harmonic regressor,
constant squared length `2`, exact model output matching, parameter-mismatch orthogonality, and
strict Lyapunov error reduction across `classicalKaczmarzSeq`. -/
theorem harmonicRegressor_classicalKaczmarzSeq_fin_four_witness :
    let q : Fin 2 → ℝ := ![Real.pi, Real.pi / 2]
    let θ₀ : Fin 4 → ℝ := 0
    let θ_star : Fin 4 → ℝ := ![1, 2, 3, 4]
    let θ := classicalKaczmarzSeq (harmonicRegressor q) (oscillatingSignal q θ_star) θ₀
    harmonicRegressor q 1 = ![-1, 0, 0, 1] ∧
      harmonicRegressor q 1 ⬝ᵥ harmonicRegressor q 1 = 2 ∧
      oscillatingSignal q θ_star 1 = 3 ∧
      harmonicRegressor q 1 ⬝ᵥ θ 1 = oscillatingSignal q θ_star 1 ∧
      harmonicRegressor q 1 ⬝ᵥ (θ 1 - θ_star) = 0 ∧
      (θ 1 - θ_star) ⬝ᵥ (θ 1 - θ_star) < (θ₀ - θ_star) ⬝ᵥ (θ₀ - θ_star) := by
  intro q θ₀ θ_star θ
  have hphi : harmonicRegressor q 1 = ![-1, 0, 0, 1] := by
    ext i
    fin_cases i
    · simpa [q] using harmonicRegressor_even q 1 0 (by decide)
    · simpa [q] using harmonicRegressor_odd q 1 0 (by decide)
    · simpa [q] using harmonicRegressor_even q 1 1 (by decide)
    · simpa [q] using harmonicRegressor_odd q 1 1 (by decide)
  have hnorm : harmonicRegressor q 1 ⬝ᵥ harmonicRegressor q 1 = 2 := by
    rw [harmonicRegressor_dotProduct_self]
    norm_num
  have hsig : oscillatingSignal q θ_star 1 = 3 := by
    rw [oscillatingSignal_def, hphi, dotProduct]
    change (∑ x : Fin 4, ![-1, 0, 0, 1] x * θ_star x) = 3
    rw [Fin.sum_univ_four]
    simp only [θ_star, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val]
    norm_num
  have hne : harmonicRegressor q 1 ⬝ᵥ θ₀ ≠ oscillatingSignal q θ_star 1 := by
    rw [hsig]
    simp [θ₀]
  have hlt : (θ 1 - θ_star) ⬝ᵥ (θ 1 - θ_star) < (θ₀ - θ_star) ⬝ᵥ (θ₀ - θ_star) := by
    simpa [θ, classicalKaczmarzSeq_succ, classicalKaczmarzSeq_zero] using
      harmonicRegressor_mismatch_norm_sq_lt q 1 hne
  exact ⟨hphi, hnorm, hsig,
    harmonicRegressor_dotProduct_classicalKaczmarzSeq q (oscillatingSignal q θ_star) θ₀
      (by decide),
    harmonicRegressor_dotProduct_classicalKaczmarzSeq_sub_eq_zero q θ₀ θ_star (by decide),
    hlt⟩

end Witnesses

end Papers.arxiv_2405_16903
