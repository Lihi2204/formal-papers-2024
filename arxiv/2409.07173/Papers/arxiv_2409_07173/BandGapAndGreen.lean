module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R. G. Edge, E. Paul, K. H. Madine, D. J.
   Colquitt, T. A. Starkey, G. J. Chaplain, "Discrete Euler-Bernoulli Beam Lattices with Beyond
   Nearest Connections", arXiv:2409.07173 (v1), https://arxiv.org/abs/2409.07173. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_2409_07173.Dispersion
import Mathlib.Tactic.FieldSimp

/-!
# Brillouin Zone Band-Edge Frequencies, Band-Gap Ordering, and Green's Function

This module formalizes the Brillouin zone boundary (`k = π`) analysis, exact band-edge squared
frequencies `ω₁²` and `ω₂²`, the critical rotational inertia `μ_c(P)` governing band-gap closure
and branch inversion, and the reciprocal-space dynamic Green's function `U = G⁻¹ f` in the
inhomogeneous forced problem.

## Main declarations

- `Papers.«arxiv-2409.07173».bandEdgeFreqSqOne`, `Papers.«arxiv-2409.07173».bandEdgeFreqSqTwo`:
  exact squared frequencies `ω₁²` (translational standing wave) and `ω₂²` (rotational standing
  wave) at the first Brillouin zone boundary `k = π`.
- `Papers.«arxiv-2409.07173».criticalRotationalInertia`: critical rotational inertia `μ_c(P)`
  where the band gap at `k = π` closes (`ω₁² = ω₂²`).
- `Papers.«arxiv-2409.07173».bandEdge_lt_iff_mu_lt`,
  `Papers.«arxiv-2409.07173».bandEdge_eq_iff_mu_eq`,
  `Papers.«arxiv-2409.07173».bandEdge_gt_iff_mu_gt`: equivalence between `μ < μ_c(P)` (resp. `=`,
  `>`) and `ω₁² < ω₂²` (resp. `=`, `>`).
- `Papers.«arxiv-2409.07173».greensMatrix`, `Papers.«arxiv-2409.07173».greensFunction`:
  reciprocal-space dynamic Green's function `G(P, μ, ω, k)⁻¹ f` for frequencies outside the
  dispersion curves (`σ(P, μ, ω, k) ≠ 0`).

## Source correspondence

- `ArXiv.tex` (`arXiv:2409.07173v1`), Section III
  (`\label{Sec: Results}`), Eqs. (15)–(17) (`\label{Eq: Band gap}`).

## Formalization notes

- In Eq. (16) (`\label{Eq: Band gap}`, `ArXiv.tex:280`), the denominator was printed as
  `12 (1 + ∑_{p > 1, odd} p⁻¹)` instead of `12 (1 + ∑_{p > 1, odd} p⁻³)` (the factor arising
  from `ω₁²`). `criticalRotationalInertia` implements the exact threshold with `p⁻³`; see
  `README.md#formalization-notes` and `ErrataCounterexamples.lean`.
-/

public section

namespace Papers.arxiv_2409_07173

open Complex Matrix

/-- At the Brillouin zone boundary `k = π`, `γ̃(π) = 0`. -/
@[simp]
theorem latticeGammaReal_pi (P : Finset ℕ) :
    latticeGammaReal P Real.pi = 0 := by
  rw [latticeGammaReal_def]
  refine Finset.sum_eq_zero fun p _ ↦ ?_
  have hs : Real.sin (Real.pi * (p : ℝ)) = 0 := by
    rw [mul_comm]
    exact Real.sin_nat_mul_pi p
  rw [hs, mul_zero]

/-- At the Brillouin zone boundary `k = π`, `γ(π) = 0`. -/
@[simp]
theorem latticeGamma_pi (P : Finset ℕ) :
    latticeGamma P Real.pi = 0 := by
  rw [latticeGamma_def, latticeGammaReal_pi]
  simp

private lemma cos_pi_mul_nat (p : ℕ) :
    Real.cos (Real.pi * (p : ℝ)) = (-1 : ℝ) ^ p := by
  rw [mul_comm]
  exact Real.cos_nat_mul_pi p

private lemma finset_split_one_odd_even {P : Finset ℕ} (hP : ∀ p ∈ P, 0 < p) (h1 : 1 ∈ P)
    (f : ℕ → ℝ) :
    ∑ p ∈ P, f p =
      f 1 + (∑ p ∈ P.filter (fun p ↦ 1 < p ∧ Odd p), f p) +
        (∑ p ∈ P.filter (fun p ↦ 1 < p ∧ Even p), f p) := by
  have hdisj1 : Disjoint ({1} : Finset ℕ)
      (P.filter (fun p ↦ 1 < p ∧ Odd p) ∪ P.filter (fun p ↦ 1 < p ∧ Even p)) := by
    rw [Finset.disjoint_singleton_left, Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
    omega
  have hdisj2 : Disjoint (P.filter (fun p ↦ 1 < p ∧ Odd p))
      (P.filter (fun p ↦ 1 < p ∧ Even p)) := by
    rw [Finset.disjoint_filter]
    intro p _ hodd heven
    exact (Nat.not_even_iff_odd.mpr hodd.2) heven.2
  have hunion : P = {1} ∪
      (P.filter (fun p ↦ 1 < p ∧ Odd p) ∪ P.filter (fun p ↦ 1 < p ∧ Even p)) := by
    ext p
    simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_filter]
    constructor
    · intro hp
      have hp0 := hP p hp
      rcases Nat.even_or_odd p with hev | hodd
      · right; right
        refine ⟨hp, ?_, hev⟩
        rcases hev with ⟨r, rfl⟩
        omega
      · by_cases hp1 : p = 1
        · left; exact hp1
        · right; left; exact ⟨hp, Nat.one_lt_iff_ne_zero_and_ne_one.mpr ⟨hp0.ne', hp1⟩, hodd⟩
    · rintro (rfl | ⟨hp, _⟩ | ⟨hp, _⟩) <;> assumption
  conv_lhs => rw [hunion]
  rw [Finset.sum_union hdisj1, Finset.sum_singleton, Finset.sum_union hdisj2, add_assoc]

/-- Exact Brillouin zone boundary sum `α(π) = 2 (1 + ∑_{p ∈ P, p > 1, odd} p⁻³)`. -/
theorem latticeAlpha_pi {P : Finset ℕ} (hP : ∀ p ∈ P, 0 < p) (h1 : 1 ∈ P) :
    latticeAlpha P Real.pi =
      2 * (1 + ∑ p ∈ P.filter (fun p ↦ 1 < p ∧ Odd p), (p : ℝ)⁻¹ ^ 3) := by
  rw [latticeAlpha_def, finset_split_one_odd_even hP h1]
  have hterm1 : ((1 : ℕ) : ℝ)⁻¹ ^ 3 * (1 - Real.cos (Real.pi * ((1 : ℕ) : ℝ))) = 2 := by
    rw [cos_pi_mul_nat]
    norm_num
  have hodd : ∑ p ∈ P.filter (fun p ↦ 1 < p ∧ Odd p),
      (p : ℝ)⁻¹ ^ 3 * (1 - Real.cos (Real.pi * (p : ℝ))) =
      2 * ∑ p ∈ P.filter (fun p ↦ 1 < p ∧ Odd p), (p : ℝ)⁻¹ ^ 3 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    have hpodd : Odd p := (Finset.mem_filter.mp hp).2.2
    rw [cos_pi_mul_nat, hpodd.neg_one_pow]
    ring
  have heven : ∑ p ∈ P.filter (fun p ↦ 1 < p ∧ Even p),
      (p : ℝ)⁻¹ ^ 3 * (1 - Real.cos (Real.pi * (p : ℝ))) = 0 := by
    refine Finset.sum_eq_zero fun p hp ↦ ?_
    have hpeven : Even p := (Finset.mem_filter.mp hp).2.2
    rw [cos_pi_mul_nat, hpeven.neg_one_pow]
    ring
  rw [hterm1, hodd, heven]
  ring

/-- Exact Brillouin zone boundary sum
`β(π) = 4 (1 + ∑_{p ∈ P, p > 1, odd} p⁻¹ + ∑_{p ∈ P, p > 1, even} 3 p⁻¹)`. -/
theorem latticeBeta_pi {P : Finset ℕ} (hP : ∀ p ∈ P, 0 < p) (h1 : 1 ∈ P) :
    latticeBeta P Real.pi =
      4 * (1 + (∑ p ∈ P.filter (fun p ↦ 1 < p ∧ Odd p), (p : ℝ)⁻¹) +
        ∑ p ∈ P.filter (fun p ↦ 1 < p ∧ Even p), 3 * (p : ℝ)⁻¹) := by
  rw [latticeBeta_def, finset_split_one_odd_even hP h1]
  have hterm1 : ((1 : ℕ) : ℝ)⁻¹ * (8 + 4 * Real.cos (Real.pi * ((1 : ℕ) : ℝ))) = 4 := by
    rw [cos_pi_mul_nat]
    norm_num
  have hodd : ∑ p ∈ P.filter (fun p ↦ 1 < p ∧ Odd p),
      (p : ℝ)⁻¹ * (8 + 4 * Real.cos (Real.pi * (p : ℝ))) =
      4 * ∑ p ∈ P.filter (fun p ↦ 1 < p ∧ Odd p), (p : ℝ)⁻¹ := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    have hpodd : Odd p := (Finset.mem_filter.mp hp).2.2
    rw [cos_pi_mul_nat, hpodd.neg_one_pow]
    ring
  have heven : ∑ p ∈ P.filter (fun p ↦ 1 < p ∧ Even p),
      (p : ℝ)⁻¹ * (8 + 4 * Real.cos (Real.pi * (p : ℝ))) =
      4 * ∑ p ∈ P.filter (fun p ↦ 1 < p ∧ Even p), 3 * (p : ℝ)⁻¹ := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    have hpeven : Even p := (Finset.mem_filter.mp hp).2.2
    rw [cos_pi_mul_nat, hpeven.neg_one_pow]
    ring
  rw [hterm1, hodd, heven]
  ring

/-- Translational band-edge squared frequency `ω₁² = 48 (1 + ∑_{p > 1, odd} p⁻³)` at `k = π`. -/
noncomputable def bandEdgeFreqSqOne (P : Finset ℕ) : ℝ :=
  48 * (1 + ∑ p ∈ P.filter (fun p ↦ 1 < p ∧ Odd p), (p : ℝ)⁻¹ ^ 3)

theorem bandEdgeFreqSqOne_def (P : Finset ℕ) :
    bandEdgeFreqSqOne P =
      48 * (1 + ∑ p ∈ P.filter (fun p ↦ 1 < p ∧ Odd p), (p : ℝ)⁻¹ ^ 3) := by
  rw [bandEdgeFreqSqOne]

/-- Rotational band-edge squared frequency
`ω₂² = (4 / μ) (1 + ∑_{p > 1, odd} p⁻¹ + ∑_{p > 1, even} 3 p⁻¹)` at `k = π`. -/
noncomputable def bandEdgeFreqSqTwo (P : Finset ℕ) (μ : ℝ) : ℝ :=
  (4 / μ) * (1 + (∑ p ∈ P.filter (fun p ↦ 1 < p ∧ Odd p), (p : ℝ)⁻¹) +
    ∑ p ∈ P.filter (fun p ↦ 1 < p ∧ Even p), 3 * (p : ℝ)⁻¹)

theorem bandEdgeFreqSqTwo_def (P : Finset ℕ) (μ : ℝ) :
    bandEdgeFreqSqTwo P μ =
      (4 / μ) * (1 + (∑ p ∈ P.filter (fun p ↦ 1 < p ∧ Odd p), (p : ℝ)⁻¹) +
        ∑ p ∈ P.filter (fun p ↦ 1 < p ∧ Even p), 3 * (p : ℝ)⁻¹) := by
  rw [bandEdgeFreqSqTwo]

theorem bandEdgeFreqSqOne_pos (P : Finset ℕ) :
    0 < bandEdgeFreqSqOne P := by
  rw [bandEdgeFreqSqOne_def]
  have hsum : 0 ≤ ∑ p ∈ P.filter (fun p ↦ 1 < p ∧ Odd p), (p : ℝ)⁻¹ ^ 3 :=
    Finset.sum_nonneg fun _ _ ↦ by positivity
  linarith

theorem bandEdgeFreqSqTwo_pos (P : Finset ℕ) {μ : ℝ} (hμ : 0 < μ) :
    0 < bandEdgeFreqSqTwo P μ := by
  rw [bandEdgeFreqSqTwo_def]
  have hodd : 0 ≤ ∑ p ∈ P.filter (fun p ↦ 1 < p ∧ Odd p), (p : ℝ)⁻¹ :=
    Finset.sum_nonneg fun _ _ ↦ by positivity
  have heven : 0 ≤ ∑ p ∈ P.filter (fun p ↦ 1 < p ∧ Even p), 3 * (p : ℝ)⁻¹ :=
    Finset.sum_nonneg fun _ _ ↦ by positivity
  have h4 : 0 < 4 / μ := div_pos (by norm_num) hμ
  nlinarith

/-- Factorization of `σ(P, μ, ω, π)` into `(ω² - ω₁²)(ω² - ω₂²)` at the Brillouin zone edge. -/
theorem dispersionPoly_pi_eq {P : Finset ℕ} (hP : ∀ p ∈ P, 0 < p) (h1 : 1 ∈ P)
    {μ : ℝ} (hμ : 0 < μ) (ω : ℝ) :
    dispersionPoly P μ ω Real.pi =
      μ * (ω ^ 2 - bandEdgeFreqSqOne P) * (ω ^ 2 - bandEdgeFreqSqTwo P μ) := by
  have hμ0 : μ ≠ 0 := hμ.ne'
  rw [dispersionPoly_def, latticeGammaReal_pi, latticeAlpha_pi hP h1, latticeBeta_pi hP h1,
    bandEdgeFreqSqOne_def, bandEdgeFreqSqTwo_def]
  field_simp
  ring

/-- At `ω² = ω₁²` and `k = π`, the purely translational standing wave `[1, 0]ᵀ` is an exact
eigenmode of `G(P, μ, ω, π)`. -/
theorem dynamicMatrix_pi_translational_mode {P : Finset ℕ} (hP : ∀ p ∈ P, 0 < p) (h1 : 1 ∈ P)
    (μ ω : ℝ) (hω : ω ^ 2 = bandEdgeFreqSqOne P) :
    dynamicMatrix P μ ω Real.pi *ᵥ (![1, 0] : Fin 2 → ℂ) = 0 := by
  ext i
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      dynamicMatrix_apply, ↓reduceIte, Matrix.cons_val, mul_one, mul_zero,
      add_zero, Pi.zero_apply]
    rw [← Complex.ofReal_pow, hω, latticeAlpha_pi hP h1, bandEdgeFreqSqOne_def]
    push_cast
    ring
  · simp only [Fin.mk_one, Fin.isValue, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      dynamicMatrix_apply, one_ne_zero, ↓reduceIte, latticeGamma_pi, Matrix.cons_val,
      zero_mul, mul_zero, add_zero, Pi.zero_apply]

/-- At `ω² = ω₂²` and `k = π`, the purely rotational standing wave `[0, 1]ᵀ` is an exact
eigenmode of `G(P, μ, ω, π)`. -/
theorem dynamicMatrix_pi_rotational_mode {P : Finset ℕ} (hP : ∀ p ∈ P, 0 < p) (h1 : 1 ∈ P)
    {μ : ℝ} (hμ : 0 < μ) (ω : ℝ) (hω : ω ^ 2 = bandEdgeFreqSqTwo P μ) :
    dynamicMatrix P μ ω Real.pi *ᵥ (![0, 1] : Fin 2 → ℂ) = 0 := by
  have hμ0 : (μ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hμ.ne'
  ext i
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      dynamicMatrix_apply, ↓reduceIte, one_ne_zero, latticeGamma_pi, neg_zero,
      Matrix.cons_val, mul_zero, zero_mul, add_zero, Pi.zero_apply]
  · simp only [Fin.mk_one, Fin.isValue, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      dynamicMatrix_apply, one_ne_zero, ↓reduceIte, Matrix.cons_val, mul_zero, zero_add,
      mul_one, Pi.zero_apply]
    rw [← Complex.ofReal_pow, hω, latticeBeta_pi hP h1, bandEdgeFreqSqTwo_def]
    push_cast
    field_simp
    ring

/-- Critical rotational inertia `μ_c(P)` where the band gap at `k = π` closes (`ω₁² = ω₂²`),
repairing the `p⁻¹` vs `p⁻³` denominator exponent in Eq. (16). -/
noncomputable def criticalRotationalInertia (P : Finset ℕ) : ℝ :=
  (1 + (∑ p ∈ P.filter (fun p ↦ 1 < p ∧ Odd p), (p : ℝ)⁻¹) +
      ∑ p ∈ P.filter (fun p ↦ 1 < p ∧ Even p), 3 * (p : ℝ)⁻¹) /
    (12 * (1 + ∑ p ∈ P.filter (fun p ↦ 1 < p ∧ Odd p), (p : ℝ)⁻¹ ^ 3))

theorem criticalRotationalInertia_def (P : Finset ℕ) :
    criticalRotationalInertia P =
      (1 + (∑ p ∈ P.filter (fun p ↦ 1 < p ∧ Odd p), (p : ℝ)⁻¹) +
          ∑ p ∈ P.filter (fun p ↦ 1 < p ∧ Even p), 3 * (p : ℝ)⁻¹) /
        (12 * (1 + ∑ p ∈ P.filter (fun p ↦ 1 < p ∧ Odd p), (p : ℝ)⁻¹ ^ 3)) := by
  rw [criticalRotationalInertia]

theorem criticalRotationalInertia_pos (P : Finset ℕ) :
    0 < criticalRotationalInertia P := by
  rw [criticalRotationalInertia_def]
  have hodd1 : 0 ≤ ∑ p ∈ P.filter (fun p ↦ 1 < p ∧ Odd p), (p : ℝ)⁻¹ :=
    Finset.sum_nonneg fun _ _ ↦ by positivity
  have heven1 : 0 ≤ ∑ p ∈ P.filter (fun p ↦ 1 < p ∧ Even p), 3 * (p : ℝ)⁻¹ :=
    Finset.sum_nonneg fun _ _ ↦ by positivity
  have hodd3 : 0 ≤ ∑ p ∈ P.filter (fun p ↦ 1 < p ∧ Odd p), (p : ℝ)⁻¹ ^ 3 :=
    Finset.sum_nonneg fun _ _ ↦ by positivity
  exact div_pos (by linarith) (by linarith)

/-- Band-gap ordering condition: `ω₁² < ω₂²` at `k = π` holds if and only if `μ < μ_c(P)`. -/
theorem bandEdge_lt_iff_mu_lt (P : Finset ℕ) {μ : ℝ} (hμ : 0 < μ) :
    bandEdgeFreqSqOne P < bandEdgeFreqSqTwo P μ ↔ μ < criticalRotationalInertia P := by
  rw [bandEdgeFreqSqOne_def, bandEdgeFreqSqTwo_def, criticalRotationalInertia_def]
  have hden : 0 < 1 + ∑ p ∈ P.filter (fun p ↦ 1 < p ∧ Odd p), (p : ℝ)⁻¹ ^ 3 := by
    have : 0 ≤ ∑ p ∈ P.filter (fun p ↦ 1 < p ∧ Odd p), (p : ℝ)⁻¹ ^ 3 :=
      Finset.sum_nonneg fun _ _ ↦ by positivity
    linarith
  rw [lt_div_iff₀ (by positivity)]
  constructor
  · intro h
    have hm := mul_lt_mul_of_pos_right h hμ
    rw [div_mul_eq_mul_div, div_mul_cancel₀ _ hμ.ne'] at hm
    linarith
  · intro h
    rw [div_mul_eq_mul_div, lt_div_iff₀ hμ]
    linarith

/-- Band-gap closure condition: `ω₁² = ω₂²` at `k = π` holds if and only if `μ = μ_c(P)`. -/
theorem bandEdge_eq_iff_mu_eq (P : Finset ℕ) {μ : ℝ} (hμ : 0 < μ) :
    bandEdgeFreqSqOne P = bandEdgeFreqSqTwo P μ ↔ μ = criticalRotationalInertia P := by
  rw [bandEdgeFreqSqOne_def, bandEdgeFreqSqTwo_def, criticalRotationalInertia_def]
  have hden : 0 < 1 + ∑ p ∈ P.filter (fun p ↦ 1 < p ∧ Odd p), (p : ℝ)⁻¹ ^ 3 := by
    have : 0 ≤ ∑ p ∈ P.filter (fun p ↦ 1 < p ∧ Odd p), (p : ℝ)⁻¹ ^ 3 :=
      Finset.sum_nonneg fun _ _ ↦ by positivity
    linarith
  have hden12 : 12 * (1 + ∑ p ∈ P.filter (fun p ↦ 1 < p ∧ Odd p), (p : ℝ)⁻¹ ^ 3) ≠ 0 :=
    by positivity
  have hμ0 : μ ≠ 0 := hμ.ne'
  rw [eq_div_iff hden12]
  constructor
  · intro h
    have hm := congr_arg (· * μ) h
    rw [div_mul_eq_mul_div, div_mul_cancel₀ _ hμ0] at hm
    linarith
  · intro h
    rw [div_mul_eq_mul_div, eq_div_iff hμ0]
    linarith

/-- Band-edge branch inversion: `ω₂² < ω₁²` at `k = π` holds if and only if `μ_c(P) < μ`. -/
theorem bandEdge_gt_iff_mu_gt (P : Finset ℕ) {μ : ℝ} (hμ : 0 < μ) :
    bandEdgeFreqSqTwo P μ < bandEdgeFreqSqOne P ↔ criticalRotationalInertia P < μ := by
  have hlt := bandEdge_lt_iff_mu_lt P hμ
  have heq := bandEdge_eq_iff_mu_eq P hμ
  constructor
  · intro h
    rcases lt_trichotomy μ (criticalRotationalInertia P) with h1 | h2 | h3
    · linarith [hlt.mpr h1]
    · linarith [heq.mpr h2]
    · exact h3
  · intro h
    rcases lt_trichotomy (bandEdgeFreqSqTwo P μ) (bandEdgeFreqSqOne P) with h1 | h2 | h3
    · exact h1
    · linarith [heq.mp h2.symm]
    · linarith [hlt.mp h3]

/-- Reciprocal-space dynamic Green's matrix `G(P, μ, ω, k)⁻¹`. -/
noncomputable def greensMatrix (P : Finset ℕ) (μ ω k : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  ((dispersionPoly P μ ω k : ℂ)⁻¹) •
    Matrix.of fun i j ↦
      if i = 0 then
        (if j = 0 then (μ : ℂ) * (ω : ℂ) ^ 2 - (latticeBeta P k : ℂ) else latticeGamma P k)
      else
        (if j = 0 then -latticeGamma P k else (ω : ℂ) ^ 2 - 24 * (latticeAlpha P k : ℂ))

/-- Reciprocal-space dynamic Green's function `U = G(P, μ, ω, k)⁻¹ f` for applied point
generalised forcing `f = [f_w, f_θ]ᵀ`. -/
noncomputable def greensFunction (P : Finset ℕ) (μ ω k : ℝ) (f : Fin 2 → ℂ) : Fin 2 → ℂ :=
  greensMatrix P μ ω k *ᵥ f

theorem greensFunction_def (P : Finset ℕ) (μ ω k : ℝ) (f : Fin 2 → ℂ) :
    greensFunction P μ ω k f = greensMatrix P μ ω k *ᵥ f := by
  rw [greensFunction]

/-- Right inverse identity `G(P, μ, ω, k) G(P, μ, ω, k)⁻¹ = I` whenever `σ(P, μ, ω, k) ≠ 0`. -/
theorem dynamicMatrix_mul_greensMatrix {P : Finset ℕ} {μ ω k : ℝ}
    (hσ : dispersionPoly P μ ω k ≠ 0) :
    dynamicMatrix P μ ω k * greensMatrix P μ ω k = 1 := by
  have hσc : (dispersionPoly P μ ω k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hσ
  ext i j
  rw [greensMatrix]
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.mul_apply, Matrix.smul_apply,
      Matrix.of_apply, Matrix.one_apply, Fin.sum_univ_two, dynamicMatrix_apply,
      ↓reduceIte, zero_ne_one, one_ne_zero, smul_eq_mul]
  · have hdet :
        ((ω : ℂ) ^ 2 - 24 * (latticeAlpha P k : ℂ)) *
            ((μ : ℂ) * (ω : ℂ) ^ 2 - (latticeBeta P k : ℂ)) +
          -latticeGamma P k * -latticeGamma P k = (dispersionPoly P μ ω k : ℂ) := by
      rw [dispersionPoly_def]
      have hsq : -latticeGamma P k * -latticeGamma P k = -((latticeGammaReal P k : ℂ) ^ 2) := by
        calc
          -latticeGamma P k * -latticeGamma P k = latticeGamma P k ^ 2 := by ring
          _ = -((latticeGammaReal P k : ℂ) ^ 2) := latticeGamma_sq P k
      rw [hsq]
      push_cast
      ring
    calc
      ((ω : ℂ) ^ 2 - 24 * (latticeAlpha P k : ℂ)) *
            ((dispersionPoly P μ ω k : ℂ)⁻¹ * ((μ : ℂ) * (ω : ℂ) ^ 2 - (latticeBeta P k : ℂ))) +
          -latticeGamma P k * ((dispersionPoly P μ ω k : ℂ)⁻¹ * -latticeGamma P k)
        = (dispersionPoly P μ ω k : ℂ)⁻¹ *
            (((ω : ℂ) ^ 2 - 24 * (latticeAlpha P k : ℂ)) *
                ((μ : ℂ) * (ω : ℂ) ^ 2 - (latticeBeta P k : ℂ)) +
              -latticeGamma P k * -latticeGamma P k) := by ring
      _ = (dispersionPoly P μ ω k : ℂ)⁻¹ * (dispersionPoly P μ ω k : ℂ) := by rw [hdet]
      _ = 1 := inv_mul_cancel₀ hσc
  · ring
  · ring
  · have hdet :
        latticeGamma P k * latticeGamma P k +
            ((μ : ℂ) * (ω : ℂ) ^ 2 - (latticeBeta P k : ℂ)) *
              ((ω : ℂ) ^ 2 - 24 * (latticeAlpha P k : ℂ)) =
          (dispersionPoly P μ ω k : ℂ) := by
      rw [dispersionPoly_def]
      have hsq : latticeGamma P k * latticeGamma P k = -((latticeGammaReal P k : ℂ) ^ 2) := by
        rw [← sq, latticeGamma_sq]
      rw [hsq]
      push_cast
      ring
    calc
      latticeGamma P k * ((dispersionPoly P μ ω k : ℂ)⁻¹ * latticeGamma P k) +
          ((μ : ℂ) * (ω : ℂ) ^ 2 - (latticeBeta P k : ℂ)) *
            ((dispersionPoly P μ ω k : ℂ)⁻¹ * ((ω : ℂ) ^ 2 - 24 * (latticeAlpha P k : ℂ)))
        = (dispersionPoly P μ ω k : ℂ)⁻¹ *
            (latticeGamma P k * latticeGamma P k +
              ((μ : ℂ) * (ω : ℂ) ^ 2 - (latticeBeta P k : ℂ)) *
                ((ω : ℂ) ^ 2 - 24 * (latticeAlpha P k : ℂ))) := by ring
      _ = (dispersionPoly P μ ω k : ℂ)⁻¹ * (dispersionPoly P μ ω k : ℂ) := by rw [hdet]
      _ = 1 := inv_mul_cancel₀ hσc

/-- For any frequency/wavenumber pair outside the dispersion curves (`σ(P, μ, ω, k) ≠ 0`),
the Green's function `U = G⁻¹ f` solves `G U = f` (Eq. 17). -/
theorem dynamicMatrix_mulVec_greensFunction {P : Finset ℕ} {μ ω k : ℝ}
    (hσ : dispersionPoly P μ ω k ≠ 0) (f : Fin 2 → ℂ) :
    dynamicMatrix P μ ω k *ᵥ greensFunction P μ ω k f = f := by
  rw [greensFunction_def, Matrix.mulVec_mulVec, dynamicMatrix_mul_greensMatrix hσ,
    Matrix.one_mulVec]

/-- Benchmark check for the `p = 3` lattice (`P = {1, 3}`) with `μ = 0.06` and excitation
frequency `ω = 8` (Fig. 3): `ω₁² = 448/9 < 64 < 800/9 = ω₂²`, so `ω = 8` lies strictly inside
the first Brillouin zone band gap at `k = π`. -/
theorem benchmark_p3_bandGap_excitation :
    bandEdgeFreqSqOne ({1, 3} : Finset ℕ) < (8 : ℝ) ^ 2 ∧
      (8 : ℝ) ^ 2 < bandEdgeFreqSqTwo ({1, 3} : Finset ℕ) (6 / 100) := by
  have hodd : ({1, 3} : Finset ℕ).filter (fun p ↦ 1 < p ∧ Odd p) = {3} := by decide
  have heven : ({1, 3} : Finset ℕ).filter (fun p ↦ 1 < p ∧ Even p) = ∅ := by decide
  rw [bandEdgeFreqSqOne_def, bandEdgeFreqSqTwo_def, hodd, heven]
  simp only [Finset.sum_singleton, Finset.sum_empty, Nat.cast_ofNat]
  norm_num

end Papers.arxiv_2409_07173
